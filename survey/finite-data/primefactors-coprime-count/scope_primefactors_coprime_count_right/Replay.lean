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
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
= 374 4
imp 840 10
all 841
imp 842 10
imp 378 514
imp 843 844
all 845
imp 410 514
imp 378 847
imp 846 848
all 849
all 850
all 851
imp 852 10
imp 839 853
imp 854 10
imp 855 10
imp 680 856
imp 857 10
imp 858 10
imp 625 859
imp 860 10
imp 861 10
imp 614 862
imp 863 10
imp 864 10
imp 525 865
imp 866 10
imp 867 10
imp 507 868
imp 869 10
imp 870 10
imp 472 871
imp 872 10
imp 873 10
imp 435 874
imp 875 10
imp 876 10
imp 416 877
imp 878 10
imp 879 10
imp 391 880
imp 881 10
imp 882 10
imp 283 883
imp 884 10
imp 885 10
imp 81 886
imp 887 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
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
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
imp 527 1830
all 2783
imp 2784 1812
all 2785
all 2786
all 2787
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 89
imp 2125 2792
imp 2793 89
imp 2794 89
imp 1951 2795
imp 2796 89
imp 2797 89
imp 1945 2798
imp 2799 89
imp 2800 89
imp 1463 2801
imp 2802 89
imp 2803 89
imp 1442 2804
imp 2805 89
imp 2806 89
imp 1200 2807
imp 2808 89
imp 2809 89
imp 1150 2810
imp 2811 89
imp 2812 89
imp 1131 2813
imp 2814 89
imp 2815 89
imp 1110 2816
imp 2817 89
imp 2818 89
imp 1013 2819
imp 2820 89
hyp
mp 746 2822 2822
mp 1013 2822 2822
mp 1110 2822 2822
mp 1131 2822 2822
mp 1150 2822 2822
mp 1200 2822 2822
mp 1442 2822 2822
mp 1463 2822 2822
mp 1945 2822 2822
mp 1951 2822 2822
mp 2125 2822 2822
mp 2782 2822 2822
mp 2788 2834 2822
intro 2835
mp 2791 2833 2836
intro 2837
mp 2794 2832 2838
intro 2839
mp 2797 2831 2840
intro 2841
mp 2800 2830 2842
intro 2843
mp 2803 2829 2844
intro 2845
mp 2806 2828 2846
intro 2847
mp 2809 2827 2848
intro 2849
mp 2812 2826 2850
intro 2851
mp 2815 2825 2852
intro 2853
mp 2818 2824 2854
intro 2855
mp 2821 2823 2856
intro 2857
intro 2858
spec 2783 1 2822
mp 446 2860 2822
mp 298 2861 2822
intro 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
mp 2788 2859 2868
intro 2869
imp 2673 89
= 25 142
imp 2872 89
all 2873
imp 2874 89
= 2518 5
imp 2876 89
all 2877
imp 2878 89
= 8 394
imp 2880 89
all 2881
imp 2882 89
= 142 1
imp 2883 2884
imp 2879 2885
spec 229 127 2822
spec 2886 5 2887
imp 2706 1777
all 2889
imp 2890 2503
imp 2503 2890
imp 2892 89
imp 2891 2893
imp 2751 2752
all 2895
= 846 549
imp 2897 89
all 2898
imp 2899 89
= 394 0
imp 2901 89
* 5 956
s 2903
+ 2904 1
= 2905 1976
imp 2906 89
all 2907
imp 2908 89
+ 1981 2903
= 142 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 355 2917
imp 2368 2918
all 2919
all 2920
imp 2921 2540
imp 2922 89
imp 2923 89
imp 1966 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
= 64 542
imp 2932 2933
all 2934
* 549 1
= 2936 5
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
= 184 903
imp 2942 89
all 2943
imp 2944 89
imp 2945 2918
all 2946
all 2947
s 720
* 2949 5
s 2950
= 695 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 127
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 89
imp 2948 2965
imp 2966 89
imp 2967 89
imp 1966 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
= 59 549
imp 2977 89
all 2978
imp 2979 89
imp 2976 2980
all 2981
= 2518 127
imp 2983 89
all 2984
imp 2985 89
imp 2982 2986
imp 2986 2982
imp 2988 89
imp 2987 2989
imp 2990 89
imp 2941 2991
imp 2935 2992
imp 2902 2993
imp 2900 2994
= 846 720
imp 2996 89
all 2997
imp 2998 89
= 542 0
imp 3000 89
v n13
* 5 3002
s 3003
+ 3004 1
= 3005 1976
imp 3006 89
all 3007
imp 3008 89
+ 1981 3003
= 142 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 355 3017
imp 2199 3018
all 3019
all 3020
imp 3021 2234
imp 3022 89
imp 3023 89
imp 1966 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
= 64 549
imp 3032 3033
all 3034
* 720 1
= 3036 5
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
= 184 949
imp 3042 89
all 3043
imp 3044 89
imp 3045 3018
all 3046
all 3047
s 896
* 3049 5
s 3050
= 695 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 127
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3048 3065
imp 3066 89
imp 3067 89
imp 1966 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
= 59 720
imp 3077 89
all 3078
imp 3079 89
imp 3076 3080
all 3081
= 2669 17
imp 3083 89
all 3084
imp 3085 89
imp 3082 3086
imp 3086 3082
imp 3088 89
imp 3087 3089
imp 3090 89
imp 3041 3091
imp 3035 3092
imp 3001 3093
imp 2999 3094
all 3095
= 846 896
imp 3097 89
all 3098
imp 3099 89
v n14
* 5 3101
s 3102
+ 3103 1
= 3104 1976
imp 3105 89
all 3106
imp 3107 89
+ 1981 3102
= 142 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 355 3116
imp 2199 3117
all 3118
all 3119
imp 3120 2234
imp 3121 89
imp 3122 89
imp 1966 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 2455
all 3132
* 896 1
= 3134 5
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
= 184 956
imp 3140 89
all 3141
imp 3142 89
imp 3143 3117
all 3144
all 3145
s 903
* 3147 5
s 3148
= 695 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 127
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3146 3163
imp 3164 89
imp 3165 89
imp 1966 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 527
all 3175
+ 549 1
= 3177 17
imp 3178 89
all 3179
imp 3180 89
imp 3176 3181
imp 3181 3176
imp 3183 89
imp 3182 3184
imp 3185 89
imp 3139 3186
imp 3133 3187
imp 1760 3188
imp 3100 3189
all 3190
all 3191
= 846 903
imp 3193 89
all 3194
imp 3195 89
v n15
* 5 3197
s 3198
+ 3199 1
= 3200 1976
imp 3201 89
all 3202
imp 3203 89
+ 1981 3198
= 142 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 355 3212
imp 2199 3213
all 3214
all 3215
imp 3216 2234
imp 3217 89
imp 3218 89
imp 1966 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 2455
all 3228
* 903 1
= 3230 5
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 2466 3213
all 3236
all 3237
imp 3238 2486
imp 3239 89
imp 3240 89
imp 1966 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 527
all 3250
imp 3251 2503
imp 2503 3251
imp 3253 89
imp 3252 3254
imp 3255 89
imp 3235 3256
imp 3229 3257
imp 1760 3258
imp 3196 3259
all 3260
all 3261
all 3262
spec 2516 394 2822
spec 3263 127 3264
spec 3192 142 3265
spec 3096 5 3266
spec 2995 1 3267
= 3177 5
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
= 7 549
imp 3274 89
all 3275
imp 3276 89
imp 3273 3277
spec 589 394 2822
spec 3278 51 3279
mp 2871 3280 2822
mp 2717 3268 3281
mp 2718 3282 2822
= 3177 51
imp 3284 89
all 3285
imp 3286 89
imp 3287 780
imp 2901 780
imp 2933 89
imp 2932 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 2902 2941
imp 2900 3296
imp 3297 89
imp 3295 3298
imp 3299 89
imp 3300 89
imp 3289 3301
imp 3302 89
imp 3303 89
imp 3288 3304
imp 3305 89
imp 3306 2935
+ 720 1
= 3308 51
imp 3309 89
all 3310
imp 3311 89
imp 3312 781
imp 3000 781
imp 3033 89
imp 3032 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3001 3041
imp 2999 3321
imp 3322 89
imp 3320 3323
imp 3324 89
imp 3325 89
imp 3314 3326
imp 3327 89
imp 3328 89
imp 3313 3329
imp 3330 89
imp 3331 3035
all 3332
+ 896 1
= 3334 51
imp 3335 89
all 3336
imp 3337 89
imp 3338 781
imp 3131 2589
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 1760 3139
imp 3100 3345
imp 3346 89
imp 3344 3347
imp 3348 89
imp 3349 89
imp 782 3350
imp 3351 89
imp 3352 89
imp 3339 3353
imp 3354 89
imp 3355 3133
all 3356
all 3357
spec 2619 394 2822
spec 3358 142 3359
spec 3333 5 3360
spec 3307 1 3361
mp 2774 3362 2822
mp 2896 3283 3363
imp 3306 3297
imp 3331 3322
all 3366
imp 3355 3346
all 3368
all 3369
spec 2624 394 2822
spec 3370 142 3371
spec 3367 5 3372
spec 3365 1 3373
mp 2774 3374 2822
mp 2717 3375 3281
mp 2718 3376 2822
mp 2763 3364 3377
mp 2891 2822 2822
intro 3379
intro 3380
mp 2894 3378 3381
intro 3382
dne 3383
imp 3287 2675
imp 2901 2675
imp 2976 3290
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 3298
imp 3392 89
imp 3393 89
imp 3386 3394
imp 3395 89
imp 3396 89
imp 3385 3397
imp 3398 89
imp 3399 2982
imp 3032 3080
all 3401
imp 3331 3402
all 3403
imp 3131 527
all 3405
imp 3355 3406
all 3407
all 3408
spec 2631 394 2822
spec 3409 142 3410
spec 3404 127 3411
spec 3400 17 3412
mp 2735 3413 2822
mp 2890 3384 3414
mp 2503 2888 3415
imp 2751 1777
all 3417
imp 3418 2875
imp 2875 3418
imp 3420 89
imp 3419 3421
imp 2706 2707
all 3423
imp 2976 2933
all 3425
imp 2932 2980
all 3427
= 128 394
imp 3429 89
all 3430
imp 3431 89
imp 3428 3432
imp 3432 3428
imp 3434 89
imp 3433 3435
imp 3436 89
imp 2941 3437
imp 3426 3438
imp 2902 3439
imp 2900 3440
imp 2466 3018
all 3442
all 3443
imp 3444 2486
imp 3445 89
imp 3446 89
imp 1966 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 3080
all 3456
imp 3457 2503
imp 2503 3457
imp 3459 89
imp 3458 3460
imp 3461 89
imp 3041 3462
imp 3035 3463
imp 3001 3464
imp 2999 3465
all 3466
imp 2945 3117
all 3468
all 3469
imp 3470 2965
imp 3471 89
imp 3472 89
imp 1966 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 527
all 3482
= 2518 17
imp 3484 89
all 3485
imp 3486 89
imp 3483 3487
imp 3487 3483
imp 3489 89
imp 3488 3490
imp 3491 89
imp 3139 3492
imp 3133 3493
imp 1760 3494
imp 3100 3495
all 3496
all 3497
spec 3263 5 3264
spec 3498 142 3499
spec 3467 127 3500
spec 3441 17 3501
mp 2717 3502 3281
mp 2718 3503 2822
imp 3399 3426
spec 3333 127 3360
spec 3505 17 3506
mp 2735 3507 2822
mp 3424 3504 3508
imp 3399 3297
spec 3367 127 3372
spec 3510 17 3511
mp 2735 3512 2822
mp 2717 3513 3281
mp 2718 3514 2822
mp 2724 3509 3515
mp 3419 2822 2822
intro 3517
intro 3518
mp 3422 3516 3519
intro 3520
dne 3521
imp 3306 3428
spec 3404 5 3411
spec 3523 1 3524
mp 2774 3525 2822
mp 3418 3522 3526
mp 2875 3416 3527
mp 767 2822 3528
intro 3529
imp 2751 2641
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 2647 2763
imp 2717 3536
imp 3537 89
imp 3535 3538
imp 3539 89
imp 3540 89
imp 2639 3541
imp 3542 89
imp 3543 89
imp 2736 3544
imp 3545 89
imp 2638 780
imp 2932 2641
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 2647 2941
imp 2900 3553
imp 3554 89
imp 3552 3555
imp 3556 89
imp 3557 89
imp 3547 3558
imp 3559 89
imp 3560 89
imp 3288 3561
imp 3562 89
imp 3563 780
imp 3032 2641
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 2647 3041
imp 2999 3570
imp 3571 89
imp 3569 3572
imp 3573 89
imp 3574 89
imp 2639 3575
imp 3576 89
imp 3577 89
imp 3313 3578
imp 3579 89
imp 3580 781
all 3581
spec 2662 394 2822
spec 3582 5 3583
spec 3564 1 3584
imp 206 780
= 2552 5
imp 3587 89
imp 2932 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 2936 17
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 207 3598
imp 2900 3599
imp 3600 89
imp 3593 3601
imp 3602 89
imp 3603 89
imp 3586 3604
imp 3605 89
imp 3606 89
imp 3288 3607
imp 3608 89
subst 3609 142 0 2822 2822
mp 3546 3585 3610
refl 5
law 3612
subst 1399 5 0 3611 3613
imp 2638 1713
= 2246 0
imp 3616 89
imp 2706 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 2647 2724
imp 2717 3623
imp 3624 89
imp 3622 3625
imp 3626 89
imp 3627 89
imp 3615 3628
imp 3629 89
imp 3630 89
imp 2674 3631
imp 3632 89
imp 2638 2675
imp 2976 2641
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 3555
imp 3640 89
imp 3641 89
imp 3634 3642
imp 3643 89
imp 3644 89
imp 3385 3645
imp 3646 89
imp 3647 2675
spec 3582 127 3583
spec 3648 17 3649
imp 206 2675
* 1 142
= 3652 5
imp 3653 89
imp 2976 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 2936 142
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 207 3664
imp 2900 3665
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3669 89
imp 3651 3670
imp 3671 89
imp 3672 89
imp 3385 3673
imp 3674 89
subst 3675 142 0 2822 2822
mp 3633 3650 3676
subst 2884 0 5 3614 3677
mp 767 2822 3678
intro 3679
mp 2718 3530 3680
intro 3681
dne 3682
mp 767 2822 3683
intro 3684
imp 3306 3288
imp 3331 3313
all 3687
imp 3355 3339
all 3689
all 3690
spec 2667 394 2822
spec 3691 142 3692
spec 3688 5 3693
spec 3686 1 3694
mp 2774 3695 2822
mp 2673 3696 2822
subst 1399 5 0 3697 3613
imp 3399 3385
spec 3688 127 3693
spec 3699 17 3700
mp 2735 3701 2822
mp 2673 3702 2822
subst 2884 0 5 3698 3703
mp 767 2822 3704
intro 3705
mp 2871 3685 3706
intro 3707
dne 3708
intro 3709
intro 3710
gen 3711
gen 3712
gen 3713
gen 3714
gen 3715
gen 3716
mp 2782 2870 3717
intro 3718
mp 2587 2822 2822
intro 3720
mp 2605 2822 2822
intro 3722
intro 3723
mp 2607 2822 3724
intro 3725
dne 3726
mp 2605 3721 3727
intro 3728
mp 2594 2822 2822
intro 3730
intro 3731
mp 2607 2822 3732
intro 3733
dne 3734
mp 2594 3729 3735
intro 3736
mp 2608 2822 2822
intro 3738
intro 3739
mp 2610 2822 3740
intro 3741
dne 3742
mp 2608 3737 3743
intro 3744
mp 782 2822 2822
intro 3746
intro 3747
mp 2610 2822 3748
intro 3749
dne 3750
mp 782 3745 3751
intro 3752
mp 2611 2822 2822
intro 3754
intro 3755
mp 2613 2822 3756
intro 3757
dne 3758
mp 2611 3753 3759
intro 3760
mp 2588 2822 2822
intro 3762
intro 3763
mp 2613 2822 3764
intro 3765
dne 3766
mp 2588 3761 3767
intro 3768
mp 2614 3769 2822
intro 3770
intro 3771
gen 3772
gen 3773
gen 3774
gen 3775
mp 2668 3719 3776
intro 3777
refl 0
law 3779
mp 2638 2822 3780
intro 3781
mp 2650 2822 2822
intro 3783
intro 3784
mp 2652 2822 3785
intro 3786
dne 3787
mp 2650 3782 3788
intro 3789
mp 2646 2822 2822
intro 3791
intro 3792
mp 2652 2822 3793
intro 3794
dne 3795
mp 2646 3790 3796
intro 3797
mp 2653 2822 2822
intro 3799
intro 3800
mp 2655 2822 3801
intro 3802
dne 3803
mp 2653 3798 3804
intro 3805
mp 2639 2822 2822
intro 3807
intro 3808
mp 2655 2822 3809
intro 3810
dne 3811
mp 2639 3806 3812
intro 3813
mp 2656 2822 2822
intro 3815
intro 3816
mp 2658 2822 3817
intro 3818
dne 3819
mp 2656 3814 3820
intro 3821
mp 2637 2822 2822
intro 3823
intro 3824
mp 2658 2822 3825
intro 3826
dne 3827
mp 2637 3822 3828
intro 3829
mp 2659 3830 2822
intro 3831
gen 3832
gen 3833
gen 3834
mp 2663 3778 3835
intro 3836
spec 525 5 2822
imp 2551 2553
imp 2735 3839
= 2552 542
imp 3841 89
imp 2976 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 2902 3598
imp 2900 3848
imp 3849 89
imp 3847 3850
imp 3851 89
imp 3852 89
imp 3386 3853
imp 3854 89
imp 3855 89
imp 3385 3856
imp 3857 89
imp 2706 2752
imp 3858 3859
all 3860
imp 3312 780
imp 3000 780
imp 2368 3018
all 3864
all 3865
imp 3866 2540
imp 3867 89
imp 3868 89
imp 1966 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 2552 549
imp 3878 89
imp 3877 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
= 3036 17
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3001 3889
imp 2999 3890
imp 3891 89
imp 3884 3892
imp 3893 89
imp 3894 89
imp 3863 3895
imp 3896 89
imp 3897 89
imp 3862 3898
imp 3899 89
imp 2199 2918
all 3901
all 3902
imp 3903 2234
imp 3904 89
imp 3905 89
imp 1966 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 2933
imp 3900 3915
all 3916
all 3917
imp 3338 780
imp 2368 3117
all 3920
all 3921
imp 3922 2540
imp 3923 89
imp 3924 89
imp 1966 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 2554
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
= 3134 17
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 2560 3943
imp 3100 3944
imp 3945 89
imp 3938 3946
imp 3947 89
imp 3948 89
imp 2524 3949
imp 3950 89
imp 3951 89
imp 3919 3952
imp 3953 89
imp 3032 2455
imp 3954 3955
all 3956
all 3957
all 3958
spec 2582 142 2822
spec 3959 127 3960
spec 3918 17 3961
spec 3861 5 3962
spec 3840 1 3963
mp 2576 3964 2822
mp 2412 3965 2822
mp 2455 3838 3966
intro 3967
intro 3968
gen 3969
intro 3970
gen 3971
gen 3972
gen 3973
gen 3974
mp 2632 3837 3975
intro 3976
mp 2598 2822 2822
mp 1760 3978 2822
intro 3979
mp 2605 3980 3727
intro 3981
mp 2594 3982 3735
intro 3983
mp 2608 3984 3743
intro 3985
mp 782 3986 3751
intro 3987
mp 2611 3988 3759
intro 3989
mp 2588 3990 3767
intro 3991
mp 2614 3992 2822
intro 3993
intro 3994
intro 3995
gen 3996
gen 3997
gen 3998
gen 3999
mp 2625 3977 4000
intro 4001
intro 3966
gen 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 2620 4002 4009
intro 4010
= 1069 142
imp 2527 2387
imp 4013 89
imp 4014 89
imp 1966 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 592 2472
imp 4024 89
all 4025
imp 4026 89
+ 2477 142
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 89
imp 2695 4036
imp 4037 89
imp 4038 89
imp 1966 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 2706 119
imp 4047 4048
= 592 2951
imp 4050 89
all 4051
imp 4052 89
+ 2956 142
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 2948 4062
imp 4063 89
imp 4064 89
imp 1966 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 2976 119
imp 4073 4074
all 4075
imp 3021 2270
imp 4077 89
imp 4078 89
imp 1966 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 3032 119
imp 4087 4088
all 4089
all 4090
spec 2286 394 2822
spec 4091 127 4092
spec 4076 1 4093
spec 4049 5 4094
mp 2551 4095 2822
mp 4023 4096 2822
subst 2707 1 5 4097 2822
intro 4098
mp 2553 2822 2822
intro 4100
intro 4101
mp 2555 2822 4102
intro 4103
dne 4104
mp 2553 4099 4105
intro 4106
mp 2551 2822 2822
intro 4108
intro 4109
mp 2555 2822 4110
intro 4111
dne 4112
mp 2551 4107 4113
intro 4114
mp 2556 4115 2822
mp 4012 2822 4116
intro 4117
gen 4118
mp 2558 2822 4119
intro 4120
dne 4121
intro 4122
mp 2567 2822 2822
intro 4124
intro 4125
mp 2569 2822 4126
intro 4127
dne 4128
mp 2567 4123 4129
intro 4130
mp 2559 2822 2822
intro 4132
intro 4133
mp 2569 2822 4134
intro 4135
dne 4136
mp 2559 4131 4137
intro 4138
mp 2570 2822 2822
intro 4140
intro 4141
mp 2572 2822 4142
intro 4143
dne 4144
mp 2570 4139 4145
intro 4146
mp 2524 2822 2822
intro 4148
intro 4149
mp 2572 2822 4150
intro 4151
dne 4152
mp 2524 4147 4153
intro 4154
mp 2573 2822 2822
intro 4156
intro 4157
mp 2575 2822 4158
intro 4159
dne 4160
mp 2573 4155 4161
intro 4162
mp 2523 2822 2822
intro 4164
intro 4165
mp 2575 2822 4166
intro 4167
dne 4168
mp 2523 4163 4169
intro 4170
mp 2576 4171 2822
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
gen 4177
gen 4178
mp 2583 4011 4179
intro 4180
imp 2454 89
all 4182
imp 713 2692
all 4184
all 4185
imp 4186 2066
imp 4187 89
imp 4188 89
imp 1966 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
spec 2124 142 2822
spec 4200 5 4201
imp 2945 2692
all 4203
all 4204
imp 4205 2965
imp 4206 89
imp 4207 89
imp 1966 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 713 2918
all 4219
all 4220
imp 4221 2066
imp 4222 89
imp 4223 89
imp 1966 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
spec 2124 394 2822
spec 4235 142 4236
* 17 549
* 4238 1
= 4239 394
imp 4240 89
all 4241
imp 4242 89
= 2936 127
imp 4244 89
all 4245
imp 4246 89
= 4239 929
imp 4248 89
all 4249
imp 4250 89
* 127 720
* 4252 1
= 4253 163
imp 4254 89
all 4255
imp 4256 89
imp 4257 3040
imp 1760 4258
* 161 1
= 4260 761
imp 4261 89
all 4262
imp 4263 89
imp 4264 944
imp 2560 4265
all 4266
spec 1764 5 2822
spec 4267 542 4268
spec 4259 17 4269
= 394 1
subst 1399 5 0 2822 3613
spec 49 17 2822
subst 3616 0 5 4272 4273
= 1 929
refl 1069
law 4276
subst 4275 1069 142 2822 4277
subst 4271 1069 0 4274 4278
mp 2675 2822 4279
intro 4280
mp 1340 4270 4281
= 4253 5
imp 4283 89
all 4284
imp 4285 89
subst 4286 142 1069 4278 2822
mp 4251 4282 4287
mp 4247 2822 4288
intro 4289
= 4239 5
imp 4291 89
all 4292
imp 4293 89
= 4253 17
imp 4295 89
all 4296
imp 4297 89
imp 944 4286
imp 4298 4299
* 142 896
* 4301 1
= 4302 17
imp 4303 89
all 4304
imp 4305 89
= 4302 5
imp 4307 89
all 4308
imp 4309 89
imp 944 4310
imp 4306 4311
all 4312
spec 1158 2126 2822
spec 4313 1 4314
spec 4300 142 4315
= 184 2949
imp 4317 89
all 4318
imp 4319 89
imp 4320 2692
all 4321
all 4322
s 4301
+ 4324 1
s 2078
* 4326 5
s 4327
= 4325 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 4301
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 89
imp 4323 4342
imp 4343 89
imp 4344 89
imp 1966 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
= 592 542
imp 4354 89
all 4355
imp 4356 89
+ 593 1
= 4358 549
imp 4359 89
all 4360
imp 4361 89
= 184 3049
imp 4363 89
all 4364
imp 4365 89
imp 4366 2918
all 4367
all 4368
* 394 903
s 4370
+ 4371 1
s 2470
* 4373 5
s 4374
= 4372 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 4370
= 17 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
imp 4388 89
imp 4369 4389
imp 4390 89
imp 4391 89
imp 1966 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 3045 2918
all 4401
all 4402
imp 4403 3065
imp 4404 89
imp 4405 89
imp 1966 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 4286
imp 4400 4415
imp 4362 4416
+ 2078 1
= 4418 720
imp 4419 89
all 4420
imp 4421 89
= 184 3147
imp 4423 89
all 4424
imp 4425 89
imp 4426 3018
all 4427
all 4428
s 2949
* 4430 5
s 4431
= 592 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 142
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4445 89
imp 4429 4446
imp 4447 89
imp 4448 89
imp 1966 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 3143 3018
all 4458
all 4459
imp 4460 3163
imp 4461 89
imp 4462 89
imp 1966 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 944
imp 4457 4472
imp 4422 4473
all 4474
+ 2470 1
= 4476 127
imp 4477 89
all 4478
imp 4479 89
s 949
= 184 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 3117
all 4486
all 4487
s 3049
* 4489 5
s 4490
= 592 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 142
= 17 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
imp 4504 89
imp 4488 4505
imp 4506 89
imp 4507 89
imp 1966 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 3131 944
imp 4516 4517
imp 4480 4518
all 4519
all 4520
imp 2368 3213
all 4522
all 4523
imp 4524 2387
imp 4525 89
imp 4526 89
imp 1966 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 3227 944
imp 4535 4536
imp 147 4537
all 4538
all 4539
all 4540
spec 2419 542 2822
spec 4541 313 4542
spec 4521 394 4543
spec 4475 2126 4544
spec 4417 1 4545
= 2669 142
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
spec 3278 127 3279
mp 4551 4552 2822
mp 4357 4546 4553
imp 2368 2692
all 4555
all 4556
imp 4557 2387
imp 4558 89
imp 4559 89
imp 1966 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 2466 2918
all 4569
all 4570
imp 4571 2486
imp 4572 89
imp 4573 89
imp 1966 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
* 127 903
s 4583
+ 4584 1
= 4585 4375
imp 4586 89
all 4587
imp 4588 89
+ 4380 4583
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 4597 89
imp 4369 4598
imp 4599 89
imp 4600 89
imp 1966 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4582 4609
imp 713 3018
all 4611
all 4612
imp 4613 2066
imp 4614 89
imp 4615 89
imp 1966 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 2082 3018
all 4625
all 4626
* 127 949
s 4628
+ 4629 1
= 4630 2091
imp 4631 89
all 4632
imp 4633 89
+ 2096 4628
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4642 89
imp 4627 4643
imp 4644 89
imp 4645 89
imp 1966 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4624 4654
all 4655
spec 2119 542 2822
spec 4656 127 4657
spec 4610 5 4658
mp 4568 4659 2822
mp 4353 4554 4660
mp 4216 4661 2822
mp 4294 4316 4662
imp 4414 1777
spec 4664 1 2822
mp 4216 4665 2822
mp 398 4663 4666
mp 4243 4290 4667
intro 4668
imp 4582 2707
spec 4670 5 2822
mp 4568 4671 2822
mp 4012 4669 4672
mp 89 2822 4673
intro 4674
gen 4675
mp 4218 4237 4676
intro 4677
dne 4678
mp 89 2822 4679
intro 4680
gen 4681
mp 4183 4202 4682
intro 4683
dne 4684
intro 4685
dne 4686
intro 4687
mp 2504 2822 4688
imp 4557 2540
imp 4690 89
imp 4691 89
imp 1966 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
spec 4235 17 4236
= 70 394
imp 4704 89
all 4705
imp 4706 89
= 1620 17
imp 4708 89
all 4709
imp 4710 89
imp 944 2602
imp 4711 4712
all 4713
spec 1158 5 2822
spec 4714 1 4715
spec 1156 142 4716
imp 4205 4062
imp 4718 89
imp 4719 89
imp 1966 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
= 3177 394
imp 4729 89
all 4730
imp 4731 89
= 4358 3051
imp 4733 89
all 4734
imp 4735 89
+ 3056 394
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 4403 4745
imp 4746 89
imp 4747 89
imp 1966 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4582 1154
imp 4756 4757
imp 4732 4758
= 3308 542
imp 4760 89
all 4761
imp 4762 89
= 592 3149
imp 4764 89
all 4765
imp 4766 89
+ 3154 142
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4775 89
imp 4460 4776
imp 4777 89
imp 4778 89
imp 1966 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 2945 3018
all 4788
all 4789
imp 4790 2965
imp 4791 89
imp 4792 89
imp 1966 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 944
imp 4787 4802
imp 4763 4803
all 4804
= 3334 127
imp 4806 89
all 4807
imp 4808 89
= 184 3002
imp 4810 89
all 4811
imp 4812 89
imp 4813 3117
all 4814
all 4815
* 4481 5
s 4817
= 592 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 142
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 4831 89
imp 4816 4832
imp 4833 89
imp 4834 89
imp 1966 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 4517
imp 4809 4844
all 4845
all 4846
spec 4541 394 4542
spec 4847 127 4848
spec 4805 5 4849
spec 4759 1 4850
mp 4550 4851 2822
mp 4728 4852 2822
mp 4700 4853 2822
mp 944 4717 4854
spec 396 17 2822
spec 4670 1 2822
mp 4700 4857 2822
mp 2553 4856 4858
intro 4859
mp 398 4855 4860
mp 4707 2822 4861
intro 4862
gen 4863
mp 4702 4703 4864
intro 4865
dne 4866
intro 4867
gen 4868
intro 4869
mp 2505 4689 4870
intro 4871
intro 4872
intro 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
gen 4880
mp 2517 4181 4881
intro 4882
spec 4235 1 4236
= 4358 2472
imp 4885 89
all 4886
imp 4887 89
+ 2477 394
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
imp 4896 89
imp 2695 4897
imp 4898 89
imp 4899 89
imp 1966 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
* 542 127
s 4909
+ 4910 1
= 4911 2472
imp 4912 89
all 4913
imp 4914 89
+ 2477 4909
= 17 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 89
imp 2695 4924
imp 4925 89
imp 4926 89
imp 1966 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
* 549 142
s 4936
+ 4937 1
= 4938 2951
imp 4939 89
all 4940
imp 4941 89
+ 2956 4936
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
imp 4950 89
imp 2948 4951
imp 4952 89
imp 4953 89
imp 1966 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
= 761 1
imp 2976 4963
imp 4962 4964
= 592 3051
imp 4966 89
all 4967
imp 4968 89
+ 3056 142
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
imp 3048 4978
imp 4979 89
imp 4980 89
imp 1966 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 3076 119
imp 4989 4990
all 4991
imp 3120 2270
imp 4993 89
imp 4994 89
imp 1966 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 3131 119
imp 5003 5004
all 5005
all 5006
spec 2286 542 2822
spec 5007 142 5008
spec 4992 268 5009
spec 4965 17 5010
imp 541 2918
all 5012
all 5013
* 313 5
s 5015
= 4938 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 4936
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5014 5030
imp 5031 89
imp 5032 89
imp 1966 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
+ 949 549
= 184 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 2918
all 5047
all 5048
* 549 127
s 5050
+ 5051 1
+ 896 394
s 5053
* 5054 5
s 5055
= 5052 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 5050
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5049 5070
imp 5071 89
imp 5072 89
imp 1966 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 3914 5081
+ 956 542
= 184 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 3018
all 5088
all 5089
* 720 127
s 5091
+ 5092 1
+ 903 142
s 5094
* 5095 5
s 5096
= 5093 5097
imp 5098 89
all 5099
imp 5100 89
* 1 5097
+ 5102 5091
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5101 5108
imp 5109 89
imp 5110 89
imp 5090 5111
imp 5112 89
imp 5113 89
imp 1966 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 4624 5122
all 5123
= 4418 2951
imp 5125 89
all 5126
imp 5127 89
+ 2956 542
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 4205 5137
imp 5138 89
imp 5139 89
imp 1966 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 713 3117
all 5149
all 5150
imp 5151 2066
imp 5152 89
imp 5153 89
imp 1966 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
+ 3002 542
= 184 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 3117
all 5168
all 5169
+ 949 142
s 5171
* 5172 5
s 5173
= 2328 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 2326
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
imp 5187 89
imp 5170 5188
imp 5189 89
imp 5190 89
imp 1966 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5162 5199
all 5200
all 5201
imp 4414 5202
imp 713 3213
all 5204
all 5205
imp 5206 2066
imp 5207 89
imp 5208 89
imp 1966 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 2322 3213
all 5218
all 5219
imp 5220 2346
imp 5221 89
imp 5222 89
imp 1966 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5217 5231
all 5232
all 5233
imp 4624 5234
all 5235
spec 2363 542 2822
spec 5236 394 5237
spec 5203 127 5238
mp 5148 5239 2822
spec 5124 5 5240
spec 5082 1 5241
mp 4197 5242 2822
subst 5041 505 142 2822 5243
mp 4935 5011 5244
mp 4908 5245 2822
= 268 268
= 1620 761
imp 5248 89
spec 5249 1 2822
refl 268
law 5251
mp 5247 5250 5252
intro 5253
subst 2461 268 17 5246 5254
mp 1645 2822 5255
intro 5256
gen 5257
mp 4199 4884 5258
intro 5259
dne 5260
mp 272 2822 5261
intro 5262
gen 5263
mp 146 2822 5264
intro 5265
dne 5266
intro 5267
intro 5268
intro 5269
gen 5270
gen 5271
gen 5272
gen 5273
gen 5274
mp 2420 4883 5275
intro 5276
imp 2082 2303
all 5278
all 5279
imp 5280 2184
imp 5281 89
imp 5282 89
imp 1966 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
+ 720 2078
= 184 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 2303
all 5297
all 5298
+ 542 591
s 5300
* 5301 5
s 5302
= 2328 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 2326
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5299 5317
imp 5318 89
imp 5319 89
imp 1966 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5291 5328
all 5329
imp 2359 5330
all 5331
imp 1970 2215
all 5333
all 5334
imp 5335 2157
imp 5336 89
imp 5337 89
imp 1966 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
+ 549 0
= 184 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 2215
all 5352
all 5353
s 751
+ 5355 1
+ 394 0
s 5357
* 5358 5
s 5359
= 5356 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 751
= 17 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 89
imp 5354 5374
imp 5375 89
imp 5376 89
imp 1966 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5346 5385
all 5386
ind 2359
+ 720 0
= 184 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 2303
all 5394
all 5395
+ 542 0
s 5397
* 5398 5
s 5399
= 695 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 127
= 17 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
imp 5413 89
imp 5396 5414
imp 5415 89
imp 5416 89
imp 1966 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 1 69
imp 1970 2303
all 5427
all 5428
imp 5429 2157
imp 5430 89
imp 5431 89
imp 1966 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 1203
spec 2170 127 2822
spec 5441 1 5442
mp 5346 5443 2822
refl 1
law 5445
subst 1205 1 51 5444 5446
spec 53 5 2822
subst 1424 51 1 5447 5448
refl 59
law 5450
subst 5426 59 5 5449 5451
imp 541 2303
all 5453
all 5454
= 4358 5016
imp 5456 89
all 5457
imp 5458 89
+ 5021 394
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 5455 5468
imp 5469 89
imp 5470 89
imp 1966 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
+ 17 0
+ 127 0
= 1 5481
add0 17
law 5483
refl 5480
law 5485
subst 5482 5480 17 5484 5486
subst 5479 17 5480 5487 2822
subst 5425 5 59 5452 5488
intro 5489
gen 5490
mp 5387 5388 5491
* 1 394
= 5 5493
imp 5494 89
imp 2454 5495
imp 5496 89
imp 5497 89
all 5498
= 184 2470
imp 5500 89
all 5501
imp 5502 89
imp 5503 2440
all 5504
all 5505
* 948 5
s 5507
= 695 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 127
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
imp 5521 89
imp 5506 5522
imp 5523 89
imp 5524 89
imp 1966 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 1 542
= 5 5534
imp 5535 89
imp 4700 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5533 5541
imp 2082 2692
all 5543
all 5544
imp 5545 2184
imp 5546 89
imp 5547 89
imp 1966 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
* 1 549
= 5 5557
imp 5558 89
imp 3914 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5556 5564
all 5565
spec 2256 142 2822
spec 5566 5 5567
spec 5542 1 5568
mp 5291 5569 2822
+ 896 2470
= 184 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 2440
all 5576
all 5577
* 542 142
s 5579
+ 5580 1
+ 549 593
s 5582
* 5583 5
s 5584
= 5581 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 5579
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
imp 5598 89
imp 5578 5599
imp 5600 89
imp 5601 89
imp 1966 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
+ 903 2949
= 184 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 2692
all 5616
all 5617
s 5292
* 5619 5
s 5620
= 695 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 127
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
imp 5618 5635
imp 5636 89
imp 5637 89
imp 1966 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
* 268 394
* 761 542
= 5648 1
* 127 5493
* 142 2126
= 5651 1620
subst 1399 5 5493 2822 3613
refl 5650
law 5654
subst 5652 5493 5 5653 5655
* 1 2086
= 1 5651
= 5651 1
* 2246 394
* 5 142
* 5661 1
* 5 1620
= 5662 5663
spec 86 1 2822
spec 85 127 5665
spec 5664 394 5666
= 5648 5534
= 1620 3652
spec 66 127 2822
spec 5669 1 5670
refl 5647
law 5672
subst 5668 268 2246 5671 5673
= 1 5648
* 761 1
* 142 59
= 5676 5677
* 1586 1
* 394 59
= 5679 5680
all 5681
spec 86 127 2822
spec 5682 1 5683
spec 5678 394 5684
subst 5675 5647 5650 5685 5673
subst 5659 5647 5660 5674 5686
subst 5659 5660 5657 5667 5687
subst 5658 5650 5657 5688 5655
subst 5649 5660 5657 5667 5674
subst 5649 5657 5650 5689 5690
subst 5649 5650 163 5656 5691
imp 541 2692
all 5693
all 5694
* 4936 896
s 5696
+ 5697 1
= 5698 5016
imp 5699 89
all 5700
imp 5701 89
+ 5021 5696
= 17 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5702 5708
imp 5709 89
imp 5710 89
imp 5695 5711
imp 5712 89
imp 5713 89
imp 1966 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
s 148
+ 142 183
+ 394 127
s 5725
= 5726 1
+ 17 142
+ 51 5728
+ 394 313
= 1 5730
= 5730 1
+ 51 17
+ 142 5733
+ 51 127
+ 394 5735
= 5736 1
+ 51 148
+ 51 5725
= 5739 246
+ 1 394
= 2518 5741
spec 15 142 2822
spec 5742 17 5743
refl 5738
law 5745
subst 5740 148 5728 5744 5746
+ 394 246
+ 51 2518
= 5748 5749
+ 542 8
+ 5 2669
= 5751 5752
all 5753
spec 34 142 2822
spec 5754 51 5755
spec 5750 17 5756
subst 5737 5738 5729 5747 5757
= 5730 2518
= 313 1
+ 17 51
+ 1 127
= 128 5762
spec 15 17 2822
spec 5763 51 5764
+ 127 51
= 1 5766
= 5766 1
s 5480
s 5481
= 5770 208
refl 5769
law 5772
subst 5771 5480 17 5484 5773
addS 17 0
law 5775
subst 5768 5769 183 5774 5776
refl 5761
law 5778
subst 5767 5761 183 5777 5779
subst 5760 5761 5733 5765 5780
refl 5724
law 5782
subst 5759 183 5733 5781 5783
subst 5732 5734 5729 5758 5784
subst 5731 5724 5729 5785 5783
+ 5728 51
+ 127 394
+ 5788 51
= 5789 1
+ 51 142
+ 17 5791
+ 127 246
+ 51 128
= 5793 5794
+ 142 8
+ 5 143
= 5796 5797
all 5798
spec 34 17 2822
spec 5799 51 5800
spec 5795 142 5801
+ 142 51
+ 17 5803
+ 394 51
+ 127 5805
= 5806 128
spec 5742 51 5743
refl 5804
law 5809
subst 5807 5803 5791 5808 5810
+ 5788 1
+ 127 2518
= 5812 5813
+ 142 5
+ 5815 1
= 5816 5796
all 5817
spec 23 17 2822
spec 5818 142 5819
spec 5814 51 5820
subst 5790 5804 5792 5811 5821
subst 5790 5792 5729 5802 5822
s 5728
= 1 5789
+ 5728 0
s 5826
+ 5788 0
s 5828
= 5829 208
add0 5728
law 5831
refl 5827
law 5833
subst 5830 5826 5728 5832 5834
addS 5728 0
law 5836
subst 5790 5827 5824 5835 5837
refl 5787
law 5839
subst 5825 5787 5824 5838 5840
= 5726 208
refl 5723
law 5843
subst 5842 148 5728 5744 5844
subst 5727 5824 5787 5841 5845
subst 5727 5787 5729 5823 5846
subst 5727 5729 5724 5786 5847
+ 896 549
= 184 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 2440
all 5854
all 5855
+ 549 394
s 5857
* 5858 5
s 5859
= 4911 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 4909
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 89
imp 5856 5874
imp 5875 89
imp 5876 89
imp 1966 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
+ 903 720
= 184 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 2692
all 5891
all 5892
s 2318
* 5894 5
s 5895
= 695 5896
imp 5897 89
all 5898
imp 5899 89
* 1 5896
+ 5901 127
= 17 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5900 5907
imp 5908 89
imp 5909 89
imp 5893 5910
imp 5911 89
imp 5912 89
imp 1966 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
s 5886
= 184 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 2692
all 5927
all 5928
* 127 896
s 5930
+ 5931 1
s 5894
* 5933 5
s 5934
= 5932 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 5930
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
imp 5929 5949
imp 5950 89
imp 5951 89
imp 1966 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5921 5960
imp 2082 2918
all 5962
all 5963
= 4585 2091
imp 5965 89
all 5966
imp 5967 89
+ 2096 4583
= 17 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
imp 5976 89
imp 5964 5977
imp 5978 89
imp 5979 89
imp 1966 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 4232 5988
all 5989
spec 2119 394 2822
spec 5990 148 5991
spec 5961 268 5992
= 5052 5896
imp 5994 89
all 5995
imp 5996 89
+ 5901 5050
= 17 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5997 6003
imp 6004 89
imp 6005 89
imp 5893 6006
imp 6007 89
imp 6008 89
imp 1966 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 4700 6017
spec 6018 1 2822
mp 2454 6019 2822
mp 5885 5993 6020
subst 5722 5723 5724 5848 6021
subst 5646 5647 163 5692 6022
intro 6023
mp 5494 2822 2822
intro 6025
intro 6026
mp 5496 2822 6027
intro 6028
dne 6029
mp 5494 6024 6030
intro 6031
mp 2454 2822 2822
intro 6033
intro 6034
mp 5496 2822 6035
intro 6036
dne 6037
mp 2454 6032 6038
intro 6039
mp 5497 6040 2822
mp 5610 2822 6041
intro 6042
gen 6043
mp 5499 5570 6044
intro 6045
dne 6046
intro 6047
gen 6048
intro 6049
gen 6050
mp 5332 5492 6051
intro 6052
gen 6053
gen 6054
gen 6055
mp 2364 5277 6056
intro 6057
imp 5503 2215
all 6059
all 6060
= 592 5508
imp 6062 89
all 6063
imp 6064 89
+ 5513 142
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 6061 6074
imp 6075 89
imp 6076 89
imp 1966 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6061 5522
imp 6086 89
imp 6087 89
imp 1966 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 119
imp 6085 6097
all 6098
all 6099
imp 2285 6100
all 6101
imp 1970 2062
all 6103
all 6104
= 592 1953
imp 6106 89
all 6107
imp 6108 89
+ 1958 142
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
imp 6117 89
imp 6105 6118
imp 6119 89
imp 6120 89
imp 1966 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6105 2157
imp 6130 89
imp 6131 89
imp 1966 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 119
imp 6129 6141
all 6142
all 6143
ind 2285
imp 5346 1203
spec 2170 17 2822
spec 6146 1 6147
mp 6140 6148 2822
subst 1205 1 51 6149 5446
spec 6146 5 6147
mp 6129 6151 2822
subst 768 51 1 6150 6152
intro 6153
intro 6154
gen 6155
gen 6156
mp 6144 6145 6157
imp 2371 2540
imp 6159 89
imp 6160 89
imp 1966 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
= 17 3652
imp 6170 89
imp 6169 6171
imp 6172 89
imp 6173 89
all 6174
imp 4320 2303
all 6176
all 6177
= 695 4328
imp 6179 89
all 6180
imp 6181 89
+ 4333 127
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 6178 6191
imp 6192 89
imp 6193 89
imp 1966 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 2497 5495
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6202 6207
imp 2082 2440
all 6209
all 6210
imp 6211 2184
imp 6212 89
imp 6213 89
imp 1966 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 2751 5536
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6222 6227
all 6228
spec 2256 127 2822
spec 6229 17 6230
spec 6208 5 6231
mp 6085 6232 2822
= 17 5493
imp 6234 89
imp 2497 6235
imp 6236 89
imp 6237 89
all 6238
= 592 4328
imp 6240 89
all 6241
imp 6242 89
+ 4333 142
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 6178 6252
imp 6253 89
imp 6254 89
imp 1966 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 4366 2440
all 6264
all 6265
= 695 4375
imp 6267 89
all 6268
imp 6269 89
+ 4380 127
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 6278 89
imp 6266 6279
imp 6280 89
imp 6281 89
imp 1966 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 4216 5536
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6290 6295
spec 5566 127 5567
spec 6296 5 6297
mp 6263 6298 2822
= 127 17
* 17 542
= 6301 1
mp 6234 2822 2822
intro 6303
intro 6304
mp 6236 2822 6305
intro 6306
dne 6307
refl 17
law 6309
subst 1501 17 5493 6308 6310
= 6301 5534
imp 2469 4036
imp 6313 89
imp 6314 89
imp 1966 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
= 4358 2951
imp 6324 89
all 6325
imp 6326 89
+ 2956 394
= 17 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6327 6333
imp 6334 89
imp 6335 89
imp 4205 6336
imp 6337 89
imp 6338 89
imp 1966 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 4216 768
imp 6347 6348
imp 4403 4978
imp 6350 89
imp 6351 89
imp 1966 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 4414 119
imp 6360 6361
all 6362
spec 6363 5 2822
spec 6349 1 6364
= 127 1971
imp 6366 89
imp 6323 6367
mp 6323 2822 2822
intro 6369
intro 6370
mp 6368 2822 6371
intro 6372
dne 6373
mp 6323 6365 6374
mp 2497 2822 2822
intro 6376
intro 6377
mp 6236 2822 6378
intro 6379
dne 6380
mp 2497 6375 6381
refl 1971
law 6383
subst 6312 5 1 6382 6384
subst 6302 5493 17 6311 6385
mp 6366 2822 2822
intro 6387
intro 6388
mp 6368 2822 6389
intro 6390
dne 6391
subst 2884 1971 17 6386 6392
mp 6300 2822 6393
intro 6394
gen 6395
mp 6239 6299 6396
intro 6397
dne 6398
mp 37 2822 6399
intro 6400
gen 6401
mp 6175 6233 6402
intro 6403
dne 6404
intro 6405
intro 6406
gen 6407
gen 6408
intro 6409
gen 6410
mp 6102 6158 6411
gen 6412
mp 2287 6058 6413
intro 6414
imp 6175 89
= 127 5493
imp 6417 89
imp 2497 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
* 593 17
s 6424
= 7 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 5
= 127 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
imp 6438 89
all 6439
= 394 348
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 337 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
all 6450
spec 365 5 2822
spec 6451 1 6452
spec 363 127 6453
= 142 5534
imp 6455 89
imp 4216 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
spec 6459 1 2822
= 142 1959
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 1957 6467
imp 6468 89
= 542 348
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 337 6474
imp 6475 89
= 542 2295
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 2294 6481
imp 6482 89
imp 6476 6483
imp 2368 6484
all 6485
all 6486
= 184 2373
imp 6488 89
all 6489
imp 6490 89
+ 2378 17
= 142 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
imp 6487 6500
imp 6501 89
imp 6502 89
imp 6469 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
spec 2495 17 2822
* 51 17
s 6510
= 846 6511
imp 6512 89
all 6513
imp 6514 89
* 1 6511
+ 6516 51
= 127 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6515 6522
imp 6523 89
* 1974 142
s 6525
= 2202 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 2200
= 394 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
imp 2036 6539
imp 2199 6540
all 6541
all 6542
imp 6543 6439
imp 6544 89
imp 6545 89
imp 6524 6546
imp 6547 89
spec 6506 5 2822
mp 6524 2822 2822
= 695 2949
imp 6551 89
all 6552
imp 6553 89
= 7 414
imp 6555 89
all 6556
imp 6557 89
* 1 414
+ 6559 5
= 542 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6558 6565
imp 6566 89
* 1072 394
s 6568
= 2290 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 2288
= 542 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6567 6582
imp 6554 6583
* 1974 542
s 6585
= 2427 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 2425
= 549 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 558 6599
imp 4366 6600
all 6601
spec 6602 5 2822
spec 6584 1 6603
= 3177 2470
imp 6605 89
all 6606
imp 6607 89
= 695 720
imp 6609 89
all 6610
imp 6611 89
= 3308 5
imp 6613 89
all 6614
imp 6615 89
= 695 5
imp 6617 89
all 6618
imp 6619 89
imp 6616 6620
imp 6612 6621
= 592 17
imp 6623 89
all 6624
imp 6625 89
= 592 5
imp 6627 89
all 6628
imp 6629 89
imp 123 6630
imp 6626 6631
all 6632
spec 140 6 2822
spec 6633 542 6634
spec 6622 2078 6635
mp 2199 6636 2822
spec 117 542 2822
mp 6608 6637 6638
mp 5503 6604 6639
mp 2036 6640 2822
intro 6641
intro 6642
gen 6643
gen 6644
mp 6543 2822 6645
mp 6438 6646 2822
intro 6647
mp 6545 6550 6648
intro 6649
mp 6548 6549 6650
intro 6651
mp 6508 6509 6652
intro 6653
mp 2497 2822 6654
* 948 17
s 6656
= 2128 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 2126
= 127 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
= 592 6657
imp 6671 89
all 6672
imp 6673 89
+ 6662 142
= 127 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
* 4326 127
s 6683
= 4358 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 394
= 142 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
= 7 6684
imp 6698 89
all 6699
imp 6700 89
+ 6689 5
= 142 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 2884
imp 6697 6710
* 4373 142
s 6712
= 184 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 17
= 394 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
= 7 6713
imp 6727 89
all 6728
imp 6729 89
+ 6718 5
= 394 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 119
imp 6726 6739
all 6740
= 184 414
imp 6742 89
all 6743
imp 6744 89
+ 6559 17
= 542 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6745 6751
imp 6752 89
imp 6567 119
imp 6753 6754
all 6755
all 6756
= 549 492
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 490 6762
imp 6763 89
= 549 647
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 646 6769
imp 6770 89
imp 6771 119
imp 6764 6772
all 6773
all 6774
all 6775
spec 660 17 2822
spec 6776 5 6777
spec 6757 591 6778
spec 6741 127 6779
spec 6711 5493 6780
mp 6682 6781 2822
= 4358 593
imp 6783 89
all 6784
imp 6785 89
= 4418 2078
imp 6787 89
all 6788
imp 6789 89
* 2078 127
s 6791
= 7 6792
imp 6793 89
all 6794
imp 6795 89
* 1 6792
+ 6797 5
= 142 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6796 6803
imp 6804 89
= 2049 6684
imp 6806 89
all 6807
imp 6808 89
+ 6689 2047
= 142 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
imp 6805 6817
imp 6790 6818
imp 5503 6540
all 6820
spec 6821 142 2822
spec 6819 1 6822
spec 107 591 2822
mp 6786 6823 6824
mp 6438 6825 2822
mp 6670 6782 6826
mp 6417 6655 6827
intro 6828
mp 6420 6462 6829
intro 6830
mp 6461 2822 6831
intro 6832
gen 6833
mp 6440 6454 6834
intro 6835
dne 6836
intro 6837
mp 2183 2822 2822
intro 6839
intro 6840
mp 2185 2822 6841
intro 6842
dne 6843
mp 2183 6838 6844
intro 6845
mp 2085 2822 2822
intro 6847
intro 6848
mp 2185 2822 6849
intro 6850
dne 6851
mp 2085 6846 6852
intro 6853
mp 2186 2822 2822
intro 6855
intro 6856
mp 2188 2822 6857
intro 6858
dne 6859
mp 2186 6854 6860
intro 6861
mp 1966 2822 2822
intro 6863
intro 6864
mp 2188 2822 6865
intro 6866
dne 6867
mp 1966 6862 6868
intro 6869
mp 2189 6870 2822
mp 6423 2822 6871
intro 6872
gen 6873
mp 2191 2822 6874
intro 6875
dne 6876
mp 6416 2822 6877
intro 6878
gen 6879
mp 2194 2822 6880
intro 6881
dne 6882
intro 6883
gen 6884
gen 6885
gen 6886
mp 2257 6415 6887
intro 6888
= 17 51
= 592 6511
imp 6891 89
all 6892
imp 6893 89
+ 6516 142
= 127 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
= 7 6511
imp 6903 89
all 6904
imp 6905 89
+ 6516 5
= 127 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
= 127 1
imp 6914 6915
imp 6902 6916
* 51 127
s 6918
= 184 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 17
= 142 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 7 6919
imp 6933 89
all 6934
imp 6935 89
+ 6924 5
= 142 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6944 119
imp 6932 6945
all 6946
= 542 492
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 490 6952
imp 6953 89
= 542 647
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 646 6959
imp 6960 89
imp 6961 119
imp 6954 6962
all 6963
all 6964
all 6965
spec 660 5 2822
spec 6966 1 6967
spec 658 0 6968
spec 6947 17 6969
spec 6917 51 6970
mp 2156 6971 2822
mp 1966 6972 2822
intro 6973
mp 2156 2822 2822
intro 6975
intro 6976
mp 2158 2822 6977
intro 6978
dne 6979
mp 2156 6974 6980
intro 6981
mp 2144 2822 2822
intro 6983
intro 6984
mp 2158 2822 6985
intro 6986
dne 6987
mp 2144 6982 6988
intro 6989
mp 2159 2822 2822
intro 6991
intro 6992
mp 2161 2822 6993
intro 6994
dne 6995
mp 2159 6990 6996
intro 6997
mp 2161 2822 6865
intro 6999
dne 7000
mp 1966 6998 7001
intro 7002
mp 2162 7003 2822
mp 6890 2822 7004
intro 7005
gen 7006
mp 2164 2822 7007
intro 7008
dne 7009
mp 1201 2822 7010
intro 7011
gen 7012
mp 2167 2822 7013
intro 7014
dne 7015
intro 7016
gen 7017
gen 7018
mp 2171 6889 7019
intro 7020
imp 2195 89
all 7022
imp 7023 89
imp 2123 7024
all 7025
imp 2168 89
all 7027
imp 7028 89
ind 2123
spec 7027 51 2822
spec 2005 1 2822
mp 2005 7031 7032
intro 7033
mp 7029 7030 7034
imp 6096 89
all 7036
imp 7037 89
spec 7036 2552 2822
* 127 542
s 7040
+ 7041 1
= 7042 5508
imp 7043 89
all 7044
imp 7045 89
+ 5513 7040
= 17 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
imp 7054 89
imp 6061 7055
imp 7056 89
imp 7057 89
imp 1966 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 2245 7066
* 127 549
s 7068
+ 7069 1
= 7070 2091
imp 7071 89
all 7072
imp 7073 89
+ 2096 7068
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 89
imp 5280 7083
imp 7084 89
imp 7085 89
imp 1966 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 2317 7094
all 7095
spec 2119 17 2822
spec 7096 5 7097
spec 7067 1 7098
mp 2077 7099 2822
mp 2116 7039 7100
intro 7101
mp 7038 2822 7102
intro 7103
gen 7104
mp 2122 2822 7105
intro 7106
dne 7107
intro 7108
gen 7109
mp 7026 7035 7110
gen 7111
mp 2125 7021 7112
intro 7113
* 142 542
s 7115
+ 7116 1
= 7117 5508
imp 7118 89
all 7119
imp 7120 89
+ 5513 7115
= 17 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 89
imp 6061 7130
imp 7131 89
imp 7132 89
imp 1966 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
* 394 549
s 7142
+ 7143 1
= 7144 4328
imp 7145 89
all 7146
imp 7147 89
+ 4333 7142
= 17 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7156 89
imp 6178 7157
imp 7158 89
imp 7159 89
imp 1966 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 1041 355
imp 4320 7169
all 7170
all 7171
imp 7172 89
imp 7156 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 558 355
imp 4366 7181
all 7182
all 7183
imp 7184 89
imp 6278 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
= 896 722
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 719 7198
imp 7199 89
imp 7200 355
imp 713 7201
all 7202
all 7203
imp 7204 89
imp 709 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
all 7213
all 7214
spec 745 5 2822
spec 7215 1 7216
spec 743 313 7217
spec 7193 945 7218
* 542 720
s 7220
+ 7221 1
= 7222 4375
imp 7223 89
all 7224
imp 7225 89
+ 4380 7220
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 89
imp 6266 7235
imp 7236 89
imp 7237 89
imp 1966 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 4426 2692
all 7247
all 7248
* 549 896
s 7250
+ 7251 1
= 7252 4432
imp 7253 89
all 7254
imp 7255 89
+ 4437 7250
= 17 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 89
imp 7249 7265
imp 7266 89
imp 7267 89
imp 1966 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
= 127 1959
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 1957 7281
imp 7282 89
= 394 2432
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 2431 7288
imp 7289 89
imp 6447 7290
imp 4366 7291
all 7292
all 7293
= 127 7227
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7226 7299
imp 7300 89
imp 7301 89
imp 7294 7302
imp 7303 89
imp 7304 89
imp 7283 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
spec 7274 5 2822
spec 7308 1 2822
= 846 6919
imp 7313 89
all 7314
imp 7315 89
+ 6924 51
= 142 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7316 7322
imp 7323 89
= 246 2078
imp 7325 89
all 7326
imp 7327 89
= 246 2470
imp 7329 89
all 7330
imp 7331 89
= 7 863
imp 7333 89
all 7334
imp 7335 89
+ 868 5
= 394 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
imp 7344 6914
imp 7332 7345
spec 7171 0 2822
spec 7346 51 7347
spec 250 394 2822
mp 7328 7348 7349
mp 7324 7350 2822
mp 1966 2822 7351
= 5 549
imp 7353 89
* 1974 394
s 7355
= 2290 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 2288
= 542 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
+ 1974 1
= 7370 2949
imp 7371 89
all 7372
imp 7373 89
= 1273 3049
imp 7375 89
all 7376
imp 7377 89
* 1072 542
s 7379
= 7 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 5
= 549 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
* 1072 142
s 7394
= 7 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 5
= 394 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
imp 7393 7408
imp 7378 7409
* 1 720
imp 729 1041
imp 4426 7412
all 7413
spec 7414 6 2822
spec 7410 7411 7415
= 1273 6
imp 7417 89
all 7418
imp 7419 89
imp 6620 7420
spec 190 6 2822
spec 7421 549 7422
mp 2368 7423 2822
mp 7374 7416 7424
= 695 896
imp 7426 89
all 7427
imp 7428 89
= 2427 7380
imp 7430 89
all 7431
imp 7432 89
+ 7385 2425
= 549 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 1068 7441
imp 7429 7442
* 1974 549
s 7444
= 2679 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 2677
= 720 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 729 7458
imp 2945 7459
all 7460
spec 7461 5 2822
spec 7443 1 7462
mp 2368 7463 2822
all 7414
imp 4485 2022
all 7466
all 7467
= 695 3049
imp 7469 89
all 7470
imp 7471 89
imp 654 1068
imp 7472 7473
imp 7468 7474
s 956
= 184 7476
imp 7477 89
all 7478
imp 7479 89
* 183 896
s 7481
= 7 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 5
= 903 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7495 729
imp 7480 7496
all 7497
all 7498
imp 1041 729
imp 4426 7500
imp 7499 7501
all 7502
* 183 903
s 7504
= 7 7505
imp 7506 89
all 7507
imp 7508 89
* 1 7505
+ 7510 5
= 949 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
imp 7518 2021
imp 541 7519
all 7520
all 7521
imp 558 2021
imp 2029 7523
imp 7522 7524
all 7525
all 7526
* 183 949
s 7528
= 7 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 5
= 956 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
= 903 551
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 548 7547
imp 7548 89
imp 7542 7549
imp 541 7550
all 7551
all 7552
= 720 673
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 671 7558
imp 7559 89
imp 7560 7495
imp 2029 7561
imp 7553 7562
all 7563
all 7564
all 7565
* 183 956
s 7567
= 7 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 5
= 3002 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
imp 7581 558
imp 541 7582
all 7583
all 7584
imp 2036 7518
imp 2029 7586
imp 7585 7587
all 7588
all 7589
all 7590
all 7591
= 3101 2014
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 2012 7597
imp 7598 89
imp 7599 558
imp 541 7600
all 7601
all 7602
= 956 551
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 548 7608
imp 7609 89
imp 2036 7610
imp 2029 7611
imp 7603 7612
all 7613
all 7614
all 7615
all 7616
all 7617
spec 2045 394 2822
spec 7618 142 7619
spec 7592 127 7620
spec 7566 17 7621
spec 7527 2470 7622
spec 7503 5 7623
spec 7475 1 7624
mp 7465 7625 2822
mp 4320 7626 2822
mp 355 7627 2822
mp 1041 7464 7628
mp 7369 7425 7629
intro 7630
= 25 720
imp 7632 89
all 7633
imp 7634 89
imp 769 6620
imp 136 7636
spec 225 5 2822
spec 7637 549 7638
= 695 6
imp 7640 89
all 7641
imp 7642 89
imp 7643 136
spec 282 5 2822
spec 7644 549 7645
mp 4320 7646 2822
mp 7635 7639 7647
mp 7354 7648 2822
mp 2368 7631 7649
mp 2302 2822 7650
intro 7651
* 17 903
s 7653
+ 7654 1
s 6
* 7656 142
s 7657
= 7655 7658
imp 7659 89
all 7660
imp 7661 89
* 1 7658
+ 7663 7653
= 394 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7662 7669
imp 7670 89
subst 1399 5 549 2822 3613
* 4489 142
s 7673
= 2427 7674
imp 7675 89
all 7676
imp 7677 89
* 1 7674
+ 7679 2425
= 394 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7678 7685
imp 7686 89
* 2949 127
s 7688
= 7 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 5
= 142 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
= 4476 7689
imp 7703 89
all 7704
imp 7705 89
+ 7694 549
= 142 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
+ 2949 1
* 3049 142
s 7716
= 7715 7717
imp 7718 89
all 7719
imp 7720 89
* 1 7717
+ 7722 720
= 394 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7721 7728
imp 7729 89
= 7 7717
imp 7731 89
all 7732
imp 7733 89
+ 7722 5
= 394 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
= 549 1
imp 7742 7743
imp 7730 7744
* 3147 394
s 7746
= 184 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 17
= 542 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
= 7 7747
imp 7761 89
all 7762
imp 7763 89
+ 7752 5
= 542 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 119
imp 7760 7773
all 7774
imp 1068 119
imp 891 7776
all 7777
all 7778
= 720 492
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 490 7784
imp 7785 89
= 720 647
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 646 7791
imp 7792 89
imp 7793 119
imp 7786 7794
all 7795
all 7796
all 7797
spec 660 127 2822
spec 7798 17 7799
spec 7779 549 7800
spec 7775 542 7801
spec 7745 1 7802
* 2949 394
s 7804
= 4476 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 549
= 542 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
= 7715 2949
imp 7819 89
all 7820
imp 7821 89
+ 3049 1
= 7823 3049
imp 7824 89
all 7825
imp 7826 89
* 3049 542
s 7828
= 7 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 5
= 549 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
imp 7842 7742
imp 7827 7843
spec 7414 549 2822
spec 7844 542 7845
spec 107 2470 2822
mp 7822 7846 7847
mp 7818 7848 2822
mp 7714 7803 7849
= 184 455
imp 7851 89
all 7852
imp 7853 89
* 1 455
+ 7855 17
= 394 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
subst 7863 5 549 2822 2822
mp 7702 7850 7864
subst 7687 542 1 7865 2822
subst 7671 549 5 7672 7866
mp 2302 2822 7867
intro 7868
mp 7354 7652 7869
intro 7870
dne 7871
intro 7872
intro 7873
gen 7874
gen 7875
mp 6178 2822 7876
mp 7156 7877 2822
intro 7878
mp 7159 7352 7879
intro 7880
mp 7162 7312 7881
intro 7882
mp 7310 7311 7883
intro 7884
intro 7885
mp 7172 2822 2822
intro 7887
intro 7888
mp 7174 2822 7889
intro 7890
dne 7891
mp 7172 7886 7892
intro 7893
mp 7156 2822 2822
intro 7895
intro 7896
mp 7174 2822 7897
intro 7898
dne 7899
mp 7156 7894 7900
intro 7901
mp 7175 7902 2822
mp 7276 2822 7903
intro 7904
gen 7905
mp 7177 2822 7906
intro 7907
dne 7908
mp 7246 2822 7909
intro 7910
gen 7911
mp 7180 7219 7912
intro 7913
dne 7914
intro 7915
mp 709 2822 2822
intro 7917
intro 7918
mp 2067 2822 7919
intro 7920
dne 7921
mp 709 7916 7922
intro 7923
mp 2065 2822 2822
intro 7925
intro 7926
mp 2067 2822 7927
intro 7928
dne 7929
mp 2065 7924 7930
intro 7931
mp 2068 2822 2822
intro 7933
intro 7934
mp 2070 2822 7935
intro 7936
dne 7937
mp 2068 7932 7938
intro 7939
mp 2070 2822 6865
intro 7941
dne 7942
mp 1966 7940 7943
intro 7944
mp 2071 7945 2822
mp 7168 2822 7946
intro 7947
gen 7948
mp 2073 2822 7949
intro 7950
dne 7951
mp 7141 2822 7952
intro 7953
gen 7954
mp 2076 2822 7955
intro 7956
dne 7957
intro 7958
gen 7959
gen 7960
gen 7961
mp 2120 7114 7962
intro 7963
imp 927 89
all 7965
imp 2021 89
all 7967
imp 7968 89
= 903 348
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 337 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
all 7979
spec 365 542 2822
spec 7980 394 7981
spec 7969 5 7982
= 184 914
imp 7984 89
all 7985
imp 7986 89
+ 919 17
= 720 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7987 7993
imp 7994 89
* 591 720
s 7996
= 7 7997
imp 7998 89
all 7999
imp 8000 89
* 1 7997
+ 8002 5
= 896 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8001 8008
imp 8009 89
* 591 542
s 8011
= 184 8012
imp 8013 89
all 8014
imp 8015 89
* 1 8012
+ 8017 17
= 549 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
= 7 8012
imp 8026 89
all 8027
imp 8028 89
+ 8017 5
= 549 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 8037 119
imp 8025 8038
* 593 549
s 8040
= 184 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 17
= 720 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
= 7 8041
imp 8055 89
all 8056
imp 8057 89
+ 8046 5
= 720 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8058 8064
imp 8065 89
imp 8066 119
imp 8054 8067
all 8068
= 7 1043
imp 8070 89
all 8071
imp 8072 89
+ 1048 5
= 896 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8073 8079
imp 8080 89
imp 8081 119
imp 1056 8082
all 8083
all 8084
= 903 492
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 490 8090
imp 8091 89
= 903 647
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 646 8097
imp 8098 89
imp 8099 119
imp 8092 8100
all 8101
all 8102
all 8103
spec 660 394 2822
spec 8104 142 8105
spec 8085 17 8106
spec 8069 1 8107
spec 8039 5 8108
= 695 142
imp 8110 89
all 8111
imp 8112 89
= 592 394
imp 8114 89
all 8115
imp 8116 89
imp 8010 8037
imp 8117 8118
imp 713 7496
all 8120
spec 8121 17 2822
spec 8119 1 8122
mp 8113 8123 2822
mp 927 8124 2822
mp 6567 8109 8125
mp 6753 8126 2822
subst 8010 1 5 8127 2822
mp 7995 2822 8128
intro 8129
gen 8130
mp 7966 7983 8131
intro 8132
dne 8133
intro 8134
intro 8135
intro 8136
gen 8137
gen 8138
gen 8139
gen 8140
gen 8141
gen 8142
gen 8143
mp 2046 7964 8144
intro 8145
= 51 1959
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 1957 8151
imp 8152 89
= 51 348
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 337 8158
imp 8159 89
s 5661
+ 8161 1
= 8162 1976
imp 8163 89
all 8164
imp 8165 89
+ 1981 5661
= 51 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8160 8174
imp 1970 8175
all 8176
all 8177
imp 8153 89
imp 8178 8179
imp 8180 89
imp 8181 89
imp 8153 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
spec 2003 51 2822
s 1233
= 846 8189
imp 8190 89
all 8191
imp 8192 89
* 1 8189
+ 8194 51
= 51 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8193 8200
imp 8201 89
* 183 51
s 8203
= 7 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 5
= 51 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
* 5 127
s 8218
+ 8219 1
* 1974 51
s 8221
= 8220 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 8218
= 51 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8217 8235
imp 1970 8236
all 8237
all 8238
imp 8202 89
imp 8239 8240
imp 8241 89
imp 8242 89
imp 8202 8243
imp 8244 89
spec 8185 51 2822
+ 845 0
= 8247 8189
spec 8191 0 2822
= 8247 1
+ 51 51
= 1 8189
= 8189 1
= 1 8251
= 8251 1
+ 51 0
s 8256
= 8257 208
add0 51
law 8259
refl 8257
law 8261
subst 8258 8256 51 8260 8262
addS 51 0
law 8264
subst 8255 8257 845 8263 8265
refl 8251
law 8267
subst 8254 8251 845 8266 8268
= 8189 208
spec 56 51 2822
refl 8189
law 8272
subst 8270 1233 51 8271 8273
subst 8253 845 8251 8269 8274
subst 8252 8189 8251 8275 8273
+ 8251 0
add0 8251
law 8278
+ 1 0
= 8247 8280
refl 8247
law 8282
subst 8281 845 8251 8269 8283
subst 8250 8277 8251 8279 8284
subst 8250 8251 8189 8276 8285
mp 8248 8249 8286
intro 8287
mp 8193 2822 8288
* 0 8189
+ 8290 51
= 51 8291
spec 8197 0 2822
= 1 8291
= 8291 1
+ 0 51
spec 3 51 2822
+ 1 51
= 8291 8298
= 8290 1
* 0 8251
spec 49 8251 2822
= 8290 48
refl 8290
law 8304
subst 8303 8189 8251 8275 8305
subst 8300 8301 0 8302 8306
refl 8291
law 8308
subst 8299 8290 0 8307 8309
subst 8295 8296 51 8297 8310
subst 8294 8291 51 8311 8309
mp 8292 8293 8312
intro 8313
mp 8199 8289 8314
intro 8315
mp 8202 2822 8316
= 184 17
imp 8318 89
all 8319
imp 8320 89
spec 196 5 2822
= 2 17
imp 8323 89
all 8324
imp 8325 89
= 695 0
imp 8327 89
all 8328
imp 8329 89
imp 112 6620
imp 8330 8331
spec 6633 0 6634
spec 8332 5 8333
mp 1970 8334 2822
spec 112 5 2822
mp 8326 8335 8336
mp 8321 8322 8337
intro 8338
dne 8339
intro 8340
intro 8341
gen 8342
gen 8343
mp 8239 2822 8344
mp 8202 8345 8316
intro 8346
mp 8242 8317 8347
intro 8348
mp 8245 8246 8349
intro 8350
mp 8187 8188 8351
intro 8352
gen 8353
mp 2006 8146 8354
intro 8355
= 127 208
imp 8357 89
all 8358
spec 213 17 2822
= 0 17
= 0 1
imp 8362 89
imp 259 8363
spec 204 0 2822
spec 8364 17 8365
mp 523 8366 2822
subst 1501 17 0 2822 6310
mp 8361 8367 8368
intro 8369
mp 1760 8360 8370
* 127 208
= 8372 235
imp 8373 6300
* 142 208
= 8375 236
= 142 5
imp 8376 8377
all 8378
spec 244 17 2822
spec 8379 5 8380
spec 8374 1 8381
= 268 70
* 127 142
= 8384 1
= 751 1
spec 5669 5 5670
subst 8386 163 8218 8387 2822
= 1 751
spec 5669 17 5670
refl 378
law 8391
subst 8389 378 929 8390 8392
subst 8385 378 8218 8388 8393
subst 8383 127 208 2822 8394
mp 237 8382 8395
mp 37 2822 8396
intro 8397
gen 8398
mp 8359 8371 8399
intro 8400
dne 8401
intro 8402
intro 8403
gen 8404
gen 8405
gen 8406
mp 1951 8356 8407
intro 8408
* 6 549
s 8410
= 4358 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 394
= 720 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
imp 8424 89
imp 453 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 2602 8430
imp 2021 8431
all 8432
imp 393 8433
all 8434
* 591 549
s 8436
= 7 8437
imp 8438 89
all 8439
imp 8440 89
* 1 8437
+ 8442 5
= 720 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8441 8448
imp 8449 89
* 6 542
s 8451
= 592 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 142
= 549 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8465 89
imp 760 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 1154 8471
imp 8450 8472
= 128 127
imp 8474 89
all 8475
imp 8476 89
spec 8434 17 2822
spec 107 17 2822
mp 8477 8478 8479
spec 8473 1 8480
mp 1068 8481 2822
mp 944 8482 2822
intro 8483
* 1974 720
s 8485
= 7 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 5
= 896 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
imp 317 8425
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 2602 8504
imp 8499 8505
all 8506
imp 786 8507
imp 8434 8508
all 8509
= 2 127
imp 8511 89
all 8512
imp 8513 89
* 51 549
s 8515
= 7 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 5
= 720 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
= 7 0
imp 8530 89
all 8531
imp 8532 89
imp 8533 8466
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 1154 8538
imp 8529 8539
all 8540
imp 8514 8541
ind 8434
= 268 51
imp 8544 89
all 8545
imp 8546 89
spec 1475 17 2822
mp 1867 8548 2822
= 846 8516
imp 8550 89
all 8551
imp 8552 89
+ 8521 51
= 720 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
* 51 720
s 8562
= 184 8563
imp 8564 89
all 8565
imp 8566 89
* 1 8563
+ 8568 17
= 896 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
= 7 8563
imp 8577 89
all 8578
imp 8579 89
+ 8568 5
= 896 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 119
imp 8576 8589
* 51 896
s 8591
= 184 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 17
= 903 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
= 7 8592
imp 8606 89
all 8607
imp 8608 89
+ 8597 5
= 903 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 119
imp 8605 8618
all 8619
* 313 903
s 8621
= 184 8622
imp 8623 89
all 8624
imp 8625 89
* 1 8622
+ 8627 17
= 949 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8626 8633
imp 8634 89
= 7 8622
imp 8636 89
all 8637
imp 8638 89
+ 8627 5
= 949 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
imp 8647 119
imp 8635 8648
all 8649
all 8650
= 956 492
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 490 8656
imp 8657 89
= 956 647
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 646 8663
imp 8664 89
imp 8665 119
imp 8658 8666
all 8667
all 8668
all 8669
spec 660 549 2822
spec 8670 542 8671
spec 8651 0 8672
spec 8620 1 8673
spec 8590 51 8674
mp 8529 8675 2822
mp 8561 8676 2822
subst 2602 1 51 8677 2822
mp 8547 8549 8678
intro 8679
dne 8680
intro 8681
intro 8682
gen 8683
intro 8684
mp 8542 8543 8685
= 7 898
imp 8687 89
all 8688
imp 8689 89
+ 904 5
= 903 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
imp 8698 89
all 8699
imp 7518 89
all 8701
imp 8702 89
= 956 348
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 337 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
all 8713
spec 365 720 2822
spec 8714 549 8715
spec 8703 5 8716
= 7 591
imp 8718 89
all 8719
imp 8720 89
* 6 720
s 8722
= 4418 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 542
= 896 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 89
imp 8721 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8010 89
all 8743
imp 7495 89
all 8745
imp 8746 89
= 949 348
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 337 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
all 8757
spec 365 549 2822
spec 8758 542 8759
spec 8747 17 8760
= 7 593
imp 8762 89
all 8763
imp 8764 89
* 6 896
s 8766
= 4476 8767
imp 8768 89
all 8769
imp 8770 89
* 1 8767
+ 8772 549
= 903 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8771 8778
imp 8779 89
imp 8780 89
imp 8765 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 760 8781
imp 8787 89
imp 8788 89
all 8789
= 2719 17
imp 8791 89
all 8792
imp 8793 89
* 591 903
s 8795
= 184 8796
imp 8797 89
all 8798
imp 8799 89
* 1 8796
+ 8801 17
= 949 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
* 593 949
s 8810
= 7 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 5
= 956 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
= 7 542
imp 8825 89
all 8826
imp 8827 89
* 6 903
s 8829
= 7715 8830
imp 8831 89
all 8832
imp 8833 89
* 1 8830
+ 8835 720
= 949 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 8828 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 2940 8849
imp 8824 8850
= 143 549
imp 8852 89
all 8853
imp 8854 89
= 592 549
imp 8856 89
all 8857
imp 8858 89
= 143 591
imp 8860 89
all 8861
imp 8862 89
= 2518 593
imp 8864 89
all 8865
imp 8866 89
= 4358 5
imp 8868 89
all 8869
imp 8870 89
imp 8871 2879
imp 8867 8872
= 2669 5
imp 8874 89
all 8875
imp 8876 89
imp 123 8877
imp 3086 8878
all 8879
spec 140 127 2822
spec 8880 313 8881
spec 8873 542 8882
spec 117 127 2822
mp 8863 8883 8884
mp 8859 8885 2822
mp 8855 2822 8886
spec 8851 5 8887
mp 8809 8888 2822
= 2719 1069
imp 8890 89
all 8891
imp 8892 89
imp 2763 8794
imp 8893 8894
imp 8894 8893
imp 8896 89
imp 8895 8897
= 1 542
imp 1204 8899
imp 2980 8900
all 8901
imp 8902 89
imp 2717 8903
imp 8904 89
= 1 549
imp 1204 8906
imp 3080 8907
all 8908
imp 8909 89
imp 2900 8910
imp 8911 89
= 2936 69
imp 8913 89
all 8914
imp 8915 89
imp 3598 2940
imp 8916 8917
imp 8917 8916
imp 8919 89
imp 8918 8920
imp 8921 89
imp 8912 8922
= 59 896
imp 8924 89
all 8925
imp 8926 89
= 1 720
imp 1204 8928
imp 8927 8929
all 8930
imp 8931 89
imp 2999 8932
imp 8933 89
= 3036 69
imp 8935 89
all 8936
imp 8937 89
imp 3889 3040
imp 8938 8939
imp 8939 8938
imp 8941 89
imp 8940 8942
imp 8943 89
imp 8934 8944
all 8945
spec 1877 394 2822
spec 8946 1 8947
spec 8923 5 8948
mp 8905 8949 2822
mp 8895 2822 2822
intro 8951
intro 8952
mp 8898 8950 8953
intro 8954
dne 8955
= 1 1069
* 2089 903
s 8958
= 695 8959
imp 8960 89
all 8961
imp 8962 89
* 1 8959
+ 8964 127
= 949 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8963 8970
imp 8971 89
= 1071 8959
imp 8973 89
all 8974
imp 8975 89
+ 8964 1069
= 949 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8976 8982
imp 8983 89
s 929
+ 8985 1
= 8986 951
imp 8987 89
all 8988
imp 8989 89
+ 957 929
= 956 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8990 8996
imp 8997 89
= 7 951
imp 8999 89
all 9000
imp 9001 89
+ 957 5
= 956 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9002 9008
imp 9009 89
= 1069 1
imp 9010 9011
imp 8998 9012
* 4326 956
s 9014
= 184 9015
imp 9016 89
all 9017
imp 9018 89
* 1 9015
+ 9020 17
= 3002 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9019 9026
imp 9027 89
= 7 9015
imp 9029 89
all 9030
imp 9031 89
+ 9020 5
= 3002 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9032 9038
imp 9039 89
imp 9040 119
imp 9028 9041
all 9042
* 313 3002
s 9044
= 184 9045
imp 9046 89
all 9047
imp 9048 89
* 1 9045
+ 9050 17
= 3101 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9049 9056
imp 9057 89
= 7 9045
imp 9059 89
all 9060
imp 9061 89
+ 9050 5
= 3101 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9062 9068
imp 9069 89
imp 9070 119
imp 9058 9071
all 9072
all 9073
= 3197 492
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 490 9079
imp 9080 89
= 3197 647
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 646 9086
imp 9087 89
imp 9088 119
imp 9081 9089
all 9090
all 9091
all 9092
spec 660 903 2822
spec 9093 896 9094
spec 9074 313 9095
spec 9043 64 9096
spec 9013 17 9097
= 4358 720
imp 9099 89
all 9100
imp 9101 89
= 695 8811
imp 9103 89
all 9104
imp 9105 89
+ 8816 127
= 956 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
* 593 896
s 9115
= 7 9116
imp 9117 89
all 9118
imp 9119 89
* 1 9116
+ 9121 5
= 903 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9120 9127
imp 9128 89
= 8220 951
imp 9130 89
all 9131
imp 9132 89
+ 957 8218
= 956 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
imp 9129 9141
imp 9114 9142
imp 9102 9143
= 4418 896
imp 9145 89
all 9146
imp 9147 89
* 2078 956
s 9149
= 184 9150
imp 9151 89
all 9152
imp 9153 89
* 1 9150
+ 9155 17
= 3002 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9154 9161
imp 9162 89
* 2078 903
s 9164
= 7 9165
imp 9166 89
all 9167
imp 9168 89
* 1 9165
+ 9170 5
= 949 9171
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 9169 9176
imp 9177 89
= 1071 9015
imp 9179 89
all 9180
imp 9181 89
+ 9020 1069
= 3002 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9182 9188
imp 9189 89
imp 9178 9190
imp 9163 9191
imp 9148 9192
all 9193
= 695 903
imp 9195 89
all 9196
imp 9197 89
* 313 949
s 9199
= 7 9200
imp 9201 89
all 9202
imp 9203 89
* 1 9200
+ 9205 5
= 956 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9204 9211
imp 9212 89
* 1072 3002
s 9214
= 1071 9215
imp 9216 89
all 9217
imp 9218 89
* 1 9215
+ 9220 1069
= 3101 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9219 9226
imp 9227 89
imp 9213 9228
imp 9058 9229
imp 9198 9230
all 9231
all 9232
spec 9233 127 2822
spec 9194 5 9234
spec 9144 1 9235
mp 8859 9236 2822
mp 8809 9237 2822
mp 8010 9238 2822
mp 8984 9098 9239
mp 8972 9240 2822
refl 64
law 9242
subst 8957 64 17 9241 9243
subst 2940 17 64 9244 2822
mp 8893 8956 9245
mp 2763 9246 2822
mp 8794 8889 9247
= 7 2078
imp 9249 89
all 9250
imp 9251 89
imp 9252 8844
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
spec 9255 1 2822
imp 8877 201
imp 713 9259
= 695 17
imp 9261 89
all 9262
imp 9263 89
imp 123 6620
imp 9264 9265
all 9266
spec 140 208 2822
spec 9267 142 9268
spec 9260 591 9269
mp 760 9270 2822
spec 117 142 2822
mp 8867 9271 9272
mp 8765 2822 9273
mp 8780 9274 2822
intro 9275
mp 8783 9258 9276
intro 9277
intro 9278
mp 8780 2822 2822
intro 9280
intro 9281
mp 8787 2822 9282
intro 9283
dne 9284
mp 8780 9279 9285
intro 9286
mp 760 2822 2822
intro 9288
intro 9289
mp 8787 2822 9290
intro 9291
dne 9292
mp 760 9287 9293
intro 9294
mp 8788 9295 2822
mp 9257 2822 9296
intro 9297
gen 9298
mp 8790 9248 9299
intro 9300
dne 9301
mp 8786 2822 9302
intro 9303
= 592 591
imp 9305 89
all 9306
imp 9307 89
= 4418 7997
imp 9309 89
all 9310
imp 9311 89
+ 8002 542
= 896 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 9320 89
imp 9308 9321
imp 9322 89
spec 8784 127 2822
spec 107 313 2822
mp 9308 2822 9325
imp 2762 4271
imp 4271 2762
imp 9328 89
imp 9327 9329
= 542 1
imp 2940 9331
imp 9331 2940
imp 9333 89
imp 9332 9334
imp 9335 89
imp 1211 9336
imp 8912 9337
spec 1885 394 2822
spec 9338 1 9339
mp 8905 9340 2822
imp 9129 1211
imp 9102 9342
imp 7518 1211
imp 2466 9344
all 9345
spec 9346 127 2822
spec 9343 1 9347
mp 8859 9348 2822
mp 8010 9349 2822
mp 1211 9341 9350
mp 9327 2822 2822
intro 9352
intro 9353
mp 9330 9351 9354
intro 9355
dne 9356
mp 2762 9357 2822
refl 394
law 9359
subst 8899 394 1 9358 9360
subst 9129 1 394 9361 2822
mp 9320 9326 9362
intro 9363
mp 9323 9324 9364
intro 9365
mp 8786 2822 9366
intro 9367
mp 2763 9304 9368
intro 9369
dne 9370
mp 8786 2822 9371
intro 9372
gen 9373
mp 8744 8761 9374
intro 9375
dne 9376
mp 8742 2822 9377
intro 9378
gen 9379
mp 8700 8717 9380
intro 9381
dne 9382
intro 9383
intro 9384
gen 9385
intro 9386
intro 9387
gen 9388
mp 8510 8686 9389
mp 8435 8484 9390
intro 9391
intro 9392
intro 9393
intro 9394
intro 9395
intro 9396
gen 9397
gen 9398
gen 9399
gen 9400
gen 9401
gen 9402
gen 9403
mp 1945 8409 9404
intro 9405
mp 1208 2822 2822
intro 9407
intro 9408
mp 1210 2822 9409
intro 9410
dne 9411
spec 1207 5 9412
mp 944 9413 2822
= 51 5
= 51 1
imp 9416 89
imp 1120 9417
spec 204 51 2822
spec 9418 5 9419
mp 1221 2822 2822
intro 9421
intro 9422
mp 1404 2822 9423
intro 9424
dne 9425
mp 1221 9420 9426
subst 1399 5 51 2822 3613
mp 9415 9427 9428
intro 9429
mp 1202 9414 9430
intro 9431
mp 1879 2822 9432
spec 92 5 2822
subst 1154 5 1 2822 9434
intro 9435
mp 1808 9433 9436
intro 9437
intro 9438
intro 9439
gen 9440
gen 9441
mp 1886 9406 9442
intro 9443
imp 276 1154
imp 1154 276
imp 9446 89
imp 9445 9447
imp 398 1203
imp 298 9449
all 9450
= 59 161
imp 9452 89
all 9453
imp 9454 89
imp 9455 298
imp 298 9455
imp 9457 89
imp 9456 9458
imp 9459 89
imp 9451 9460
all 9461
spec 1856 5 2822
spec 9462 1 9463
spec 1854 17 9464
= 1 142
imp 1204 9466
imp 398 9467
all 9468
imp 9469 89
imp 2598 9470
mp 9469 2822 2822
intro 9472
intro 9473
mp 9471 2822 9474
intro 9475
dne 9476
spec 9468 1 9477
mp 527 9478 2822
mp 1204 9479 2822
subst 527 1 127 9480 2822
mp 1645 2822 9481
intro 9482
dne 9483
intro 9484
intro 9485
gen 9486
mp 2784 9465 9487
mp 9445 2822 2822
intro 9489
intro 9490
mp 9448 9488 9491
intro 9492
dne 9493
mp 276 9494 2822
intro 9495
intro 9496
mp 1870 2822 9497
= 70 2552
spec 66 5 2822
spec 9499 1 9500
subst 5426 59 64 9501 5451
= 1620 69
imp 9503 89
all 9504
imp 9505 89
imp 4711 9506
= 1588 69
imp 9508 89
all 9509
imp 9510 89
imp 2564 9511
all 9512
spec 279 17 2822
spec 9513 1 9514
spec 9507 5 9515
mp 1868 2822 2822
mp 1154 9516 9517
subst 2602 64 59 9502 9518
mp 276 2822 9519
intro 9520
= 1620 163
imp 9522 89
all 9523
imp 9524 89
imp 1645 9525
spec 9513 5 9514
spec 9526 1 9527
mp 272 9528 2822
mp 276 2822 9529
intro 9530
mp 1868 9521 9531
intro 9532
dne 9533
intro 9534
mp 1871 9498 9535
intro 9536
intro 9537
gen 9538
gen 9539
gen 9540
mp 1878 9444 9541
intro 9542
imp 1799 298
imp 298 1799
imp 9545 89
imp 9544 9546
= 59 8384
imp 9548 89
all 9549
imp 9550 89
imp 9551 446
imp 446 9551
imp 9553 89
imp 9552 9554
imp 9555 89
imp 9451 9556
imp 9455 527
imp 527 9455
imp 9559 89
imp 9558 9560
imp 9561 89
imp 1832 9562
all 9563
spec 1844 5 2822
spec 9564 17 9565
spec 9557 1 9566
mp 1848 9567 2822
mp 9544 2822 2822
intro 9569
intro 9570
mp 9547 9568 9571
intro 9572
dne 9573
= 268 2246
spec 66 17 2822
spec 9575 5 9576
subst 944 69 1069 9577 2822
mp 1799 9574 9578
intro 9579
mp 1849 2822 9580
= 1 378
refl 69
law 9583
subst 9582 69 1069 9577 9584
= 70 127
imp 9586 89
all 9587
imp 9588 89
= 70 163
imp 9590 89
all 9591
imp 9592 89
imp 9589 9593
spec 279 1 2822
spec 278 5 9595
spec 9594 17 9596
mp 298 9597 2822
subst 944 1069 69 9585 9598
intro 9599
mp 1850 9581 9600
intro 9601
intro 9602
gen 9603
gen 9604
gen 9605
mp 1857 9543 9606
intro 9607
* 17 51
spec 53 17 2822
= 59 163
imp 9611 89
all 9612
imp 9613 89
imp 446 1471
imp 298 9615
all 9616
imp 9617 89
imp 1817 9618
imp 9619 89
imp 9620 89
imp 97 9621
imp 9622 89
= 55 127
imp 9624 89
all 9625
imp 9626 89
imp 527 1471
imp 446 9628
all 9629
imp 9630 89
imp 9627 9631
imp 9632 89
imp 9633 89
imp 1817 9634
imp 9635 89
= 59 751
imp 9637 89
all 9638
imp 9639 89
* 142 51
= 59 9641
imp 9642 89
all 9643
imp 9644 89
imp 9640 9645
imp 9455 9646
imp 9636 9647
= 55 142
imp 9649 89
all 9650
imp 9651 89
imp 398 1471
imp 527 9653
all 9654
imp 9655 89
imp 9652 9656
imp 9657 89
imp 9658 89
imp 9627 9659
imp 9660 89
= 59 9609
imp 9662 89
all 9663
imp 9664 89
imp 1795 9665
imp 1799 9666
imp 9661 9667
all 9668
imp 1777 527
imp 398 9670
all 9671
imp 9672 89
imp 1769 9673
imp 9674 89
imp 9675 89
imp 1773 9676
imp 9677 89
imp 1791 1799
imp 1795 9679
imp 9678 9680
all 9681
all 9682
spec 1806 1 2822
spec 1805 5 9684
spec 9683 51 9685
spec 9669 17 9686
spec 9648 1 9687
spec 1828 1 2822
spec 1827 5 9689
mp 1832 9690 2822
mp 9623 9688 9691
= 2552 70
spec 9612 17 2822
= 1 163
spec 9575 1 9576
refl 70
law 9697
subst 9695 70 2552 9696 9698
mp 9693 9694 9699
intro 9700
mp 9614 9692 9701
mp 1836 9702 2822
subst 944 9609 17 9610 9703
intro 9704
mp 1837 2822 9705
= 70 142
imp 9707 89
all 9708
imp 9709 89
= 70 761
imp 9711 89
all 9712
imp 9713 89
imp 9710 9714
spec 278 17 9595
spec 9715 5 9716
mp 446 9717 2822
intro 9718
mp 1838 9706 9719
intro 9720
intro 9721
gen 9722
gen 9723
gen 9724
mp 1845 9608 9725
intro 9726
spec 97 5 2822
mp 1817 2822 9728
spec 97 1 2822
mp 97 2822 9730
spec 1809 1 2822
spec 1808 51 9732
mp 1203 9733 2862
intro 9734
intro 9735
gen 9736
mp 1820 9731 9737
intro 9738
mp 1823 9729 9739
intro 9740
intro 9741
gen 9742
gen 9743
mp 1829 9727 9744
intro 9745
gen 9436
gen 9747
mp 1810 9746 9748
intro 9749
= 59 7040
imp 9751 89
all 9752
imp 9753 89
= 59 2086
imp 9755 89
all 9756
imp 9757 89
* 142 549
= 59 9759
imp 9760 89
all 9761
imp 9762 89
= 59 7115
imp 9764 89
all 9765
imp 9766 89
imp 9767 298
imp 9763 9768
all 9769
imp 9770 89
imp 9758 9771
imp 9772 89
imp 9773 89
imp 9754 9774
imp 9775 89
imp 9776 89
all 9777
* 394 720
= 59 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 1538
all 9784
imp 9785 89
imp 298 9786
imp 9787 89
imp 9788 89
imp 9763 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
spec 1749 5661 2822
spec 9794 8218 9795
= 70 8384
imp 9797 89
all 9798
imp 9799 89
= 268 2086
imp 9801 89
all 9802
imp 9803 89
= 268 7040
imp 9805 89
all 9806
imp 9807 89
mp 9773 2822 2822
intro 9809
intro 9810
mp 9775 2822 9811
intro 9812
dne 9813
mp 9770 2822 2822
intro 9815
intro 9816
mp 9772 9814 9817
intro 9818
dne 9819
spec 9769 17 9820
= 1787 1787
spec 9806 394 2822
refl 1787
law 9824
mp 9822 9823 9825
intro 9826
mp 9808 9821 9827
= 945 945
spec 9802 142 2822
refl 945
law 9831
mp 9829 9830 9832
intro 9833
mp 9804 9828 9834
* 142 394
= 268 9836
imp 9837 89
all 9838
imp 9839 89
= 70 9836
imp 9841 89
all 9842
imp 9843 89
imp 1154 2602
imp 1645 9845
imp 944 2461
imp 2564 9847
all 9848
spec 1158 17 2822
spec 9849 5 9850
spec 9846 8384 9851
= 268 7115
imp 9853 89
all 9854
imp 9855 89
= 268 9759
imp 9857 89
all 9858
imp 9859 89
= 59 7142
imp 9861 89
all 9862
imp 9863 89
imp 9864 446
imp 9783 9865
= 70 7115
imp 9867 89
all 9868
imp 9869 89
all 9866
imp 9871 89
imp 9870 9872
= 70 9759
imp 9874 89
all 9875
imp 9876 89
imp 9873 89
imp 9878 89
imp 9877 9879
mp 9878 2822 2822
intro 9881
intro 9882
mp 9880 2822 9883
intro 9884
dne 9885
mp 9871 2822 2822
intro 9887
intro 9888
mp 9873 9886 9889
intro 9890
dne 9891
spec 9866 17 9892
mp 9860 9893 2822
mp 9856 9894 2822
mp 272 9852 9895
* 394 542
= 59 9897
imp 9898 89
all 9899
imp 9900 89
* 394 17
* 9902 1
= 9903 1586
imp 9904 89
all 9905
imp 9906 89
imp 944 9907
* 542 17
* 9909 1
* 542 5
= 9910 9911
imp 9912 89
all 9913
imp 9914 89
imp 944 9915
all 9916
spec 1758 127 2822
spec 9917 1 9918
spec 9908 142 9919
imp 2980 1777
imp 3080 9921
= 1588 542
imp 9923 89
all 9924
imp 9925 89
all 9922
imp 9927 89
imp 9926 9928
= 1588 549
imp 9930 89
all 9931
imp 9932 89
imp 9929 89
imp 9934 89
imp 9933 9935
mp 9934 2822 2822
intro 9937
intro 9938
mp 9936 2822 9939
intro 9940
dne 9941
mp 9927 2822 2822
intro 9943
intro 9944
mp 9929 9942 9945
intro 9946
dne 9947
spec 9922 1 9948
= 5676 9759
imp 9950 89
all 9951
imp 9952 89
imp 9907 944
imp 2718 9954
imp 9915 944
imp 2902 9956
all 9957
spec 1764 127 2822
spec 9958 1 9959
spec 9955 542 9960
mp 2560 9961 2822
= 1 761
subst 9963 268 5 2822 5252
mp 9877 2822 2822
intro 9965
intro 9966
mp 9880 2822 9967
intro 9968
dne 9969
subst 9783 5 268 9964 9970
mp 9953 9962 9971
mp 2980 9949 9972
= 5676 7115
imp 9974 89
all 9975
imp 9976 89
spec 9955 394 9960
mp 2560 9978 2822
mp 9870 2822 2822
intro 9980
intro 9981
mp 9873 9886 9982
intro 9983
dne 9984
subst 9864 5 268 9964 9985
mp 9977 9979 9986
mp 1777 9973 9987
mp 398 9920 9988
subst 9901 268 5 2822 9989
mp 9844 9896 9990
mp 9840 2822 9991
intro 9992
gen 9993
mp 1153 9835 9994
intro 9995
dne 9996
mp 9800 2822 9997
intro 9998
gen 9999
mp 9778 9796 10000
intro 10001
dne 10002
mp 1799 2822 10003
intro 10004
subst 4275 1069 0 4274 4277
spec 102 1 2822
subst 944 0 1069 10006 10007
mp 1799 2822 10008
intro 10009
mp 1340 10005 10010
intro 10011
dne 10012
intro 10013
intro 10014
intro 10015
gen 10016
gen 10017
gen 10018
gen 10019
gen 10020
mp 1807 9750 10021
intro 10022
spec 270 1 2822
= 142 208
imp 10025 89
all 10026
spec 213 127 2822
mp 2560 10028 2822
= 163 17
* 163 208
= 10031 235
* 161 208
= 10033 8372
= 161 127
imp 10034 10035
* 2326 208
= 10037 236
= 2326 5
imp 10038 10039
all 10040
spec 244 163 2822
spec 10041 17 10042
spec 10036 1 10043
= 4260 268
* 161 394
= 10046 1
* 751 5
* 394 142
* 10049 17
= 10050 1
= 1588 5493
spec 66 142 2822
spec 10052 17 10053
subst 10051 161 945 10054 2822
* 5 8384
= 1 10050
* 8384 5
* 9836 17
= 10059 1
* 127 5661
* 142 1787
= 10062 1
* 8218 142
* 945 1
* 17 1620
= 10065 10066
* 163 1
* 127 59
= 10068 10069
all 10070
spec 86 5 2822
spec 10071 127 10072
spec 10067 142 10073
* 163 142
= 10046 5493
refl 10075
law 10077
subst 10076 163 8218 8387 10078
= 1 10046
* 142 70
= 4260 10081
spec 5682 5 5683
spec 10082 142 10083
subst 10080 10075 10061 10084 10078
subst 10063 10075 10064 10079 10085
subst 10063 10064 10056 10074 10086
* 127 761
* 142 9902
= 10089 1620
spec 10052 5 10053
refl 10088
law 10092
subst 10090 761 5661 10091 10093
* 9836 1
* 142 1588
= 10095 10096
spec 5682 142 5683
spec 10097 5 10098
subst 10060 10088 10061 10094 10099
subst 10060 10061 10056 10087 10100
= 10050 2552
spec 10052 127 10053
refl 10048
law 10104
subst 10102 751 8384 10103 10105
subst 10051 10058 10056 10101 10106
subst 10057 10048 10056 10107 10105
subst 10047 10064 10056 10074 10079
subst 10047 10056 10048 10108 10109
subst 10047 10048 945 10055 10110
subst 10045 142 208 2822 10111
mp 10032 10044 10112
mp 10030 2822 10113
intro 10114
gen 10115
mp 10027 10029 10116
intro 10117
dne 10118
mp 839 10024 10119
intro 10120
mp 272 2822 10121
intro 10122
gen 10123
mp 1754 2822 10124
intro 10125
dne 10126
intro 10127
intro 10128
gen 10129
gen 10130
gen 10131
mp 1765 10023 10132
intro 10133
* 751 1
= 10135 161
imp 10136 89
all 10137
imp 10138 89
spec 10137 1 2822
= 10048 1
* 127 70
* 142 163
= 10143 1620
refl 10142
law 10145
subst 10144 70 5 2822 10146
* 1 929
= 1 10143
= 10143 1
* 127 2552
* 142 8218
= 10152 1
* 1 378
* 5 751
= 10155 59
refl 10154
law 10157
subst 10156 378 929 8390 10158
* 2246 17
spec 5664 17 5666
* 268 17
* 761 127
= 10163 2246
refl 10162
law 10165
subst 10164 268 2246 5671 10166
= 1 10163
spec 5678 17 5684
subst 10168 10162 10151 10169 10166
subst 10153 10162 10160 10167 10170
subst 10153 10160 10154 10161 10171
subst 10153 10154 10148 10159 10172
subst 10144 70 2552 9696 10146
subst 10150 10151 10148 10173 10174
subst 10149 10142 10148 10175 10146
* 929 1
= 10058 1
* 17 2246
= 10061 1
* 2552 127
* 8218 1
* 5 268
= 10182 10183
spec 85 17 5665
spec 10184 127 10185
* 70 127
= 10075 3652
refl 10187
law 10189
subst 10188 70 2552 9696 10190
= 1 10075
all 5678
spec 86 17 2822
spec 10193 1 10194
spec 10070 127 10195
subst 10192 10187 10179 10196 10190
subst 10180 10187 10181 10191 10197
subst 10180 10181 10148 10186 10198
* 17 268
= 10088 268
refl 10200
law 10202
subst 10201 268 2246 5671 10203
* 8384 1
* 127 1620
= 10205 10206
spec 10193 127 10194
spec 10207 1 10208
subst 10178 10200 10179 10204 10209
subst 10178 10179 10148 10199 10210
= 10048 64
refl 1751
law 10213
subst 10212 378 929 8390 10214
subst 10141 10177 10148 10211 10215
subst 10141 10148 10142 10176 10216
subst 10141 10142 163 10147 10217
mp 1752 10140 10218
intro 10219
mp 10139 2822 10220
intro 10221
gen 10222
mp 943 2822 10223
intro 10224
dne 10225
intro 10226
gen 10227
gen 10228
gen 10229
mp 1759 10134 10230
intro 10231
= 25 17
imp 10233 89
all 10234
imp 10235 89
imp 398 1538
all 10237
imp 10238 89
imp 298 10239
imp 10240 89
imp 10241 89
imp 527 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 8477 10247
imp 2875 1744
all 10249
spec 1747 5 2822
spec 10250 5 10251
spec 10248 1 10252
spec 107 5 2822
mp 10236 10253 10254
gen 10255
gen 10256
mp 1750 10232 10257
intro 10258
= 25 313
imp 10260 89
all 10261
imp 10262 89
imp 10263 1744
all 10264
all 10265
imp 1747 10266
all 10267
= 25 0
imp 10269 89
all 10270
imp 10271 89
imp 10272 1744
all 10273
all 10274
ind 1747
imp 446 1482
all 10277
imp 10278 89
imp 92 10279
imp 10280 89
imp 10281 89
imp 298 10282
imp 10283 89
spec 1742 1 2822
imp 446 446
imp 298 10286
all 10287
imp 10288 89
imp 1427 10289
imp 10290 89
imp 10291 89
imp 944 10292
imp 10293 89
spec 1480 5 2822
mp 10272 10295 2822
subst 1399 5 0 10296 3613
spec 1490 1 2822
subst 10294 0 5 10297 10298
mp 10284 10285 10299
intro 10300
intro 10301
gen 10302
gen 10303
mp 10275 10276 10304
imp 780 1205
= 1503 17
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 453 10311
imp 10312 89
imp 523 10313
imp 10314 89
imp 10306 10315
imp 10316 89
imp 10317 89
all 10318
spec 1536 1 2822
spec 1535 5 10320
imp 1735 89
all 10322
imp 10323 89
imp 1671 89
all 10325
= 25 394
imp 10327 89
all 10328
imp 10329 89
imp 10330 1744
= 25 542
imp 10332 89
all 10333
imp 10334 89
imp 10335 1744
all 10336
spec 10337 1 2822
spec 10331 17 10338
spec 282 1 2822
spec 281 127 10340
= 128 591
imp 10342 89
all 10343
imp 10344 89
imp 665 201
imp 1097 10346
spec 9267 17 9268
spec 10347 313 10348
mp 10314 2822 2822
intro 10350
intro 10351
mp 10316 2822 10352
intro 10353
dne 10354
imp 8361 89
imp 8363 259
imp 112 10357
spec 225 0 2822
spec 10358 17 10359
spec 112 17 2822
mp 8514 10360 10361
subst 206 0 17 2822 3780
mp 780 2822 10363
intro 10364
mp 10356 10362 10365
mp 523 10355 10366
mp 453 2822 2822
intro 10368
intro 10369
mp 10312 10367 10370
intro 10371
dne 10372
mp 453 10349 10373
mp 10345 10374 2822
mp 8721 10341 10375
mp 393 10339 10376
imp 1777 1655
all 10378
imp 10379 89
imp 527 10380
imp 10381 89
imp 10382 89
imp 398 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
spec 10386 1 2822
= 17 127
imp 2675 10390
= 246 394
imp 10392 89
all 10393
imp 10394 89
+ 1588 127
= 10396 142
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 750 10401
imp 10402 89
imp 10395 10403
imp 10404 89
imp 10391 10405
imp 10406 89
imp 1777 298
imp 527 10408
all 10409
imp 10410 89
imp 398 10411
imp 10412 89
imp 10413 89
imp 446 10414
imp 10415 89
imp 10416 10385
imp 10407 10417
= 5 142
imp 2901 10419
= 246 542
imp 10421 89
all 10422
imp 10423 89
+ 2719 17
= 10425 394
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 713 10430
imp 10431 89
imp 10424 10432
imp 10433 89
imp 10420 10434
imp 10435 89
imp 2980 298
imp 446 10437
all 10438
imp 10439 89
imp 1777 10440
imp 10441 89
imp 10442 89
imp 298 10443
imp 10444 89
imp 2980 10408
all 10446
imp 10447 89
imp 398 10448
imp 10449 89
imp 10450 89
imp 1777 10451
imp 10452 89
imp 10445 10453
imp 10436 10454
all 10455
imp 3000 1714
= 246 549
imp 10458 89
all 10459
imp 10460 89
+ 2936 17
= 10462 127
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 2199 10467
imp 10468 89
imp 10461 10469
imp 10470 89
imp 10457 10471
imp 10472 89
imp 3080 298
imp 446 10474
all 10475
imp 10476 89
imp 2980 10477
imp 10478 89
imp 10479 89
imp 298 10480
imp 10481 89
imp 3080 1547
all 10483
imp 10484 89
imp 446 10485
imp 10486 89
imp 10487 89
imp 2980 10488
imp 10489 89
imp 10482 10490
imp 10473 10491
all 10492
all 10493
spec 1740 127 2822
spec 10494 17 10495
spec 10456 5 10496
spec 10418 1 10497
mp 1727 10498 2822
mp 1671 10499 2822
mp 1735 10389 10500
intro 10501
mp 10388 2822 10502
intro 10503
gen 10504
mp 10326 10377 10505
intro 10506
dne 10507
mp 10324 2822 10508
intro 10509
gen 10510
mp 10319 10321 10511
intro 10512
dne 10513
mp 1744 2822 10514
intro 10515
subst 10294 0 5 4272 10298
mp 10284 10285 10517
intro 10518
mp 1744 2822 10519
intro 10520
mp 1340 10516 10521
intro 10522
dne 10523
intro 10524
gen 10525
gen 10526
intro 10527
gen 10528
mp 10268 10305 10529
mp 1748 10259 10530
intro 10531
imp 398 10408
all 10533
imp 10534 89
imp 398 10535
imp 10536 89
imp 10537 89
imp 527 10538
imp 10539 89
imp 10540 10385
imp 1777 1538
all 10542
imp 10543 89
imp 298 10544
imp 10545 89
imp 10546 89
imp 398 10547
imp 10548 89
imp 446 10408
all 10550
imp 10551 89
imp 398 10552
imp 10553 89
imp 10554 89
imp 298 10555
imp 10556 89
imp 10549 10557
all 10558
spec 1558 17 2822
spec 10559 127 10560
spec 10541 1 10561
+ 142 1588
= 1597 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
+ 142 9911
+ 394 2719
= 10571 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10416 10540
imp 10579 10580
* 549 5
+ 394 10582
+ 127 2936
= 10583 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 398 10437
all 10592
imp 10593 89
imp 1777 10594
imp 10595 89
imp 10596 89
imp 527 10597
imp 10598 89
imp 10599 10445
imp 10591 10600
all 10601
* 720 5
+ 142 10603
+ 127 3036
= 10604 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 527 10474
all 10613
imp 10614 89
imp 2980 10615
imp 10616 89
imp 10617 89
imp 446 10618
imp 10619 89
imp 10620 10482
imp 10612 10621
all 10622
all 10623
spec 1676 127 2822
spec 10624 5 10625
spec 10602 17 10626
spec 10581 1 10627
imp 2675 1501
+ 1588 5
= 10630 142
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 760 10635
imp 10636 89
imp 10395 10637
imp 10638 89
imp 10629 10639
imp 10640 89
+ 17 9911
= 10642 10572
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10641 10649
imp 781 9466
= 1521 394
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 409 10656
imp 10657 89
imp 255 10658
imp 10659 89
imp 10651 10660
imp 10661 89
+ 542 268
= 1574 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10662 10670
all 10671
spec 1711 17 2822
spec 10672 127 10673
spec 10650 5 10674
mp 1727 10675 2822
mp 10570 10628 10676
mp 1671 10677 2822
mp 1663 10562 10678
intro 10679
intro 10680
gen 10681
gen 10682
gen 10683
gen 10684
mp 1741 10532 10685
intro 10686
imp 811 89
all 10688
= 818 394
imp 10690 89
imp 453 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 255 10696
imp 10697 89
imp 1678 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
spec 1686 17 2822
spec 10703 5 10704
+ 394 1620
= 1619 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
spec 10711 1 2822
+ 5 70
* 17 0
+ 127 10716
= 10715 10717
spec 1703 0 2822
= 1574 1
+ 163 17
= 10721 1
* 127 0
+ 142 10723
= 1 10724
= 10724 1
add0 127
law 10727
= 10724 143
mul0 17
law 10730
refl 10717
law 10732
subst 10729 10716 0 10731 10733
subst 10726 5481 127 10728 10734
subst 10725 10717 127 10735 10733
= 5 127
imp 780 10737
+ 268 17
= 10739 142
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 2029 10744
imp 10745 89
imp 523 10746
imp 10747 89
imp 10738 10748
imp 10749 89
imp 1713 781
= 162 394
imp 10752 89
imp 760 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 389 10758
imp 10759 89
imp 10751 10760
imp 10761 89
imp 1713 9466
+ 1620 5
= 10764 394
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 786 10769
imp 10770 89
imp 389 10771
imp 10772 89
imp 10763 10773
imp 10774 89
imp 10775 801
imp 10762 10776
+ 9902 1
= 10778 542
imp 10779 89
imp 8828 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10395 10785
imp 10786 89
imp 2737 10787
imp 10788 89
= 1 394
imp 2675 10790
= 10630 542
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 760 10796
imp 10797 89
imp 10395 10798
imp 10799 89
imp 10791 10800
imp 10801 89
imp 10802 763
imp 10789 10803
all 10804
= 787 549
imp 10806 89
imp 786 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 523 10812
imp 10813 89
imp 782 10814
imp 10815 89
imp 780 8899
= 1503 549
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 453 10822
imp 10823 89
imp 523 10824
imp 10825 89
imp 10817 10826
imp 10827 89
= 818 542
imp 10828 10829
imp 10816 10830
all 10831
all 10832
spec 1699 127 2822
spec 10833 17 10834
spec 10805 1 10835
spec 10777 5 10836
mp 811 10837 2822
mp 10750 10838 2822
subst 10722 127 10717 10736 10839
+ 2552 5
= 1 10721
= 10721 42
refl 1521
law 10844
subst 10843 70 2552 9696 10845
subst 10842 1521 10841 10846 10845
+ 5 2552
= 25 42
spec 15 5 2822
spec 10849 2552 10850
= 1574 25
refl 10715
law 10853
subst 10852 70 2552 9696 10854
subst 10720 10848 10841 10851 10855
subst 10720 10841 1521 10847 10856
subst 10720 1521 10717 10840 10857
mp 10718 10719 10858
intro 10859
mp 1705 10714 10860
intro 10861
mp 10713 2822 10862
intro 10863
gen 10864
mp 10689 10705 10865
intro 10866
dne 10867
intro 10868
gen 10869
gen 10870
gen 10871
mp 1712 10687 10872
intro 10873
+ 751 1
= 10875 394
imp 10876 89
imp 760 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 389 10882
imp 10883 89
imp 2524 10884
imp 10885 89
imp 10775 791
imp 10886 10887
imp 389 10888
imp 10802 766
imp 10789 10890
imp 10395 10891
all 10892
imp 10829 89
imp 453 10894
imp 10895 89
imp 10828 10896
imp 10816 10897
imp 523 10898
all 10899
all 10900
spec 1693 127 2822
spec 10901 17 10902
spec 10893 5 10903
spec 10889 1 10904
mp 523 10905 10366
mp 798 10906 2822
mp 1514 10907 2822
mp 819 2822 2822
intro 10909
intro 10910
mp 821 10908 10911
intro 10912
dne 10913
mp 819 2822 10914
intro 10915
= 475 1
mp 1502 2822 2822
intro 10918
intro 10919
mp 1513 2822 10920
intro 10921
dne 10922
mp 780 10923 2822
spec 3 1 2822
= 475 13
= 378 1
* 0 5
spec 49 5 2822
= 378 2552
subst 10930 17 0 2822 9584
subst 10927 10928 0 10929 10931
refl 818
law 10933
subst 10926 69 0 10932 10934
subst 10917 2 1 10925 10935
subst 10917 1 127 10924 10936
mp 819 2822 10937
intro 10938
mp 1760 10916 10939
intro 10940
dne 10941
intro 10942
intro 10943
gen 10944
gen 10945
gen 10946
gen 10947
mp 1700 10874 10948
intro 10949
mp 795 2822 2822
intro 10951
intro 10952
mp 797 2822 10953
intro 10954
dne 10955
mp 523 10956 2822
= 475 142
imp 10958 89
imp 1097 10959
imp 10960 89
= 1716 394
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 1097 10966
imp 10967 89
imp 750 10963
imp 10969 89
+ 10049 1
= 10971 542
imp 10972 89
imp 8828 10973
imp 10974 89
imp 1714 89
imp 6915 10976
+ 751 5
= 10978 394
imp 10979 89
imp 541 10980
imp 10981 89
+ 10049 17
= 10983 542
imp 10984 89
imp 895 10985
imp 10986 89
+ 1586 1
= 10988 542
imp 10989 89
imp 8828 10990
imp 10991 89
imp 8377 769
imp 10993 89
imp 10992 10994
imp 10987 10995
* 542 394
+ 10997 127
= 10998 549
imp 10999 89
imp 8859 11000
imp 11001 89
+ 9911 1
= 11003 549
imp 11004 89
imp 3277 11005
imp 11006 89
= 394 5
imp 6915 89
imp 11008 11009
imp 11010 89
imp 11007 11011
imp 11002 11012
all 11013
* 549 542
+ 11015 17
= 11016 720
imp 11017 89
imp 6612 11018
imp 11019 89
= 7 720
imp 11021 89
all 11022
imp 11023 89
+ 10582 1
= 11025 720
imp 11026 89
imp 11024 11027
imp 11028 89
= 542 5
imp 11030 769
imp 11031 89
imp 11029 11032
imp 11020 11033
all 11034
all 11035
+ 5091 17
= 11037 896
imp 11038 89
imp 7429 11039
imp 11040 89
= 7 896
imp 11042 89
all 11043
imp 11044 89
+ 10603 1
= 11046 896
imp 11047 89
imp 11045 11048
imp 11049 89
imp 11050 771
imp 11041 11051
all 11052
all 11053
all 11054
= 752 903
imp 11056 89
imp 750 11057
imp 11058 89
= 762 903
imp 11060 89
imp 760 11061
imp 11062 89
imp 11063 771
imp 11059 11064
all 11065
all 11066
all 11067
all 11068
spec 778 394 2822
spec 11069 142 11070
spec 11055 127 11071
spec 11036 5 11072
spec 11014 1 11073
spec 10996 17 11074
mp 10982 11075 2822
mp 10970 11076 2822
mp 1714 2822 2822
intro 11078
intro 11079
mp 10977 11077 11080
intro 11081
dne 11082
subst 10975 5 17 11083 2822
intro 11084
mp 750 2822 2822
mp 10962 11086 2822
intro 11087
mp 10970 11085 11088
mp 756 2822 11089
intro 11090
gen 11091
mp 10964 2822 11092
intro 11093
dne 11094
intro 11095
mp 10965 2822 2822
intro 11097
intro 11098
mp 10967 2822 11099
intro 11100
dne 11101
mp 10965 11096 11102
intro 11103
mp 1097 2822 2822
intro 11105
intro 11106
mp 10967 2822 11107
intro 11108
dne 11109
mp 1097 11104 11110
intro 11111
imp 1713 10419
imp 389 10968
imp 11114 89
imp 11113 11115
mp 11114 2822 2822
intro 11117
intro 11118
mp 11116 2822 11119
intro 11120
dne 11121
mp 389 11122 2822
mp 10968 11112 11123
intro 11124
mp 788 2822 2822
intro 11126
intro 11127
mp 790 2822 11128
intro 11129
dne 11130
mp 788 11125 11131
intro 11132
mp 786 2822 2822
intro 11134
intro 11135
mp 790 2822 11136
intro 11137
dne 11138
mp 786 11133 11139
intro 11140
mp 791 11141 2822
mp 10961 2822 11142
intro 11143
gen 11144
mp 793 10957 11145
intro 11146
dne 11147
intro 11148
intro 11149
intro 11150
gen 11151
gen 11152
gen 11153
gen 11154
mp 1694 10950 11155
intro 11156
= 818 142
imp 11158 89
imp 453 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 259 11167
spec 1499 5 2822
spec 11168 1 11169
spec 10358 1 10359
spec 112 1 2822
mp 112 11171 11172
subst 206 0 1 2822 3780
mp 206 2822 11174
intro 11175
mp 8363 11173 11176
mp 259 11170 11177
imp 10689 89
imp 1713 206
imp 766 89
all 11181
imp 11182 89
imp 389 11183
imp 11184 89
imp 11180 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
spec 11188 5 2822
imp 791 10886
imp 766 10789
all 11193
imp 10896 10816
all 11195
all 11196
spec 826 127 2822
spec 11197 17 11198
spec 11194 5 11199
spec 11192 1 11200
mp 822 11201 2822
mp 798 11191 11202
intro 11203
mp 11190 2822 11204
intro 11205
gen 11206
mp 1493 2822 11207
intro 11208
dne 11209
mp 11179 2822 11210
intro 11211
gen 11212
mp 1496 11178 11213
intro 11214
dne 11215
mp 1685 2822 11216
intro 11217
imp 206 2638
* 5 0
+ 11220 1
= 11221 17
imp 11222 89
imp 409 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 259 11228
imp 11229 89
imp 11219 11230
imp 11231 89
spec 1683 0 2822
intro 3780
mp 11219 2822 11234
spec 8364 1 8365
mp 259 11236 2822
subst 1205 1 0 2822 5446
mp 8362 11237 11238
intro 11239
dne 11240
intro 11241
mp 11229 11235 11242
intro 11243
mp 11232 11233 11244
intro 11245
mp 1685 2822 11246
intro 11247
mp 207 11218 11248
intro 11249
dne 11250
gen 11251
gen 11252
mp 1687 11157 11253
intro 11254
+ 127 69
+ 0 70
= 11256 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
spec 1584 1 2822
spec 1583 5 11265
+ 142 69
= 11267 11257
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
+ 142 70
= 11256 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
+ 142 163
+ 394 268
= 11283 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
+ 394 163
+ 17 268
= 11292 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
= 11283 11293
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11300 11307
imp 11291 11308
+ 394 761
= 11310 1630
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
= 11310 1621
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 1628 11324
imp 11317 11325
all 11326
spec 1617 1 2822
spec 1616 5 11328
spec 11327 17 11329
spec 11309 0 11330
+ 127 70
= 11267 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 1574 11284
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11300 11346
spec 1640 1 2822
spec 1639 17 11348
spec 11347 5 11349
+ 394 9911
+ 17 2719
= 11351 11352
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 11300
imp 4707 11360
= 268 542
imp 11362 89
all 11363
imp 11364 89
+ 127 10582
+ 17 2936
= 11366 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 1628
imp 11365 11375
all 11376
spec 1650 1 2822
spec 1649 127 11378
spec 11377 17 11379
spec 11361 5 11380
mp 1660 2822 2822
intro 11382
intro 11383
mp 1662 2822 11384
intro 11385
dne 11386
mp 527 2822 2822
intro 11388
intro 11389
mp 1659 11387 11390
intro 11391
dne 11392
mp 527 11381 11393
mp 1596 11394 2822
mp 11339 11350 11395
mp 11282 11331 11396
spec 1653 1 2822
spec 1652 17 11398
mp 446 2822 2822
intro 11400
intro 11401
mp 1662 2822 11402
intro 11403
dne 11404
mp 446 11399 11405
mp 11274 11397 11406
mp 11264 11266 11407
mp 298 2822 11408
mp 527 2822 11393
imp 1777 446
imp 398 11411
all 11412
imp 11413 89
imp 4707 11414
imp 11415 89
imp 11416 89
imp 9710 11417
mp 11416 2822 2822
intro 11419
intro 11420
mp 11418 2822 11421
intro 11422
dne 11423
mp 11413 2822 2822
intro 11425
intro 11426
mp 11415 11424 11427
intro 11428
dne 11429
spec 11412 1 11430
+ 394 69
= 11432 11257
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
spec 1583 127 11265
= 11432 11275
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
+ 542 163
= 11448 11284
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
= 11448 11293
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11300 11462
imp 11455 11463
+ 549 761
= 11465 1630
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 11465 1621
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 1628 11479
imp 11472 11480
all 11481
spec 1616 127 11328
spec 11482 17 11483
spec 11464 0 11484
+ 394 70
= 11267 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
spec 11347 127 11349
= 70 542
imp 11495 89
all 11496
imp 11497 89
= 10583 11367
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 11300
imp 11498 11506
= 268 549
imp 11508 89
all 11509
imp 11510 89
+ 127 10603
+ 17 3036
= 11512 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 1628
imp 11511 11521
all 11522
spec 1649 142 11378
spec 11523 17 11524
spec 11507 127 11525
mp 398 11526 2822
+ 142 2719
= 11351 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
+ 542 10582
= 11536 11367
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
+ 17 10582
+ 542 2936
= 11544 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11543 11552
+ 17 10603
= 11554 10605
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11520 11561
all 11562
spec 1640 142 2822
spec 11563 127 11564
spec 11553 17 11565
mp 11535 11566 2822
mp 10579 11527 11567
mp 11493 11494 11568
mp 11447 11485 11569
mp 446 11399 2822
mp 11274 11570 11571
mp 11439 11440 11572
mp 527 11431 11573
mp 398 11574 2822
intro 11575
intro 11576
gen 11577
mp 1665 11410 11578
intro 11579
mp 1668 11409 11580
intro 11581
intro 11582
intro 11583
gen 11584
gen 11585
gen 11586
gen 11587
mp 1677 11255 11588
intro 11589
+ 0 1620
= 1619 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
+ 17 10723
= 11599 1575
imp 11600 89
all 11601
imp 11602 89
spec 11596 0 2822
+ 5 10716
= 11605 11257
spec 11601 1 2822
= 11599 1
= 163 1
+ 0 163
= 1 11610
= 11610 1
+ 0 2552
spec 3 2552 2822
= 11610 2
refl 11257
law 11616
subst 11615 70 2552 9696 11617
subst 11612 11613 2552 11614 11618
subst 11611 11257 2552 11619 11617
subst 11609 2552 11257 11620 9696
subst 9695 70 5 2822 9698
subst 768 70 11257 11621 11622
+ 5 0
add0 5
law 11625
= 11599 25
refl 11605
law 11628
subst 11627 10716 0 10731 11629
subst 11608 11624 5 11626 11630
subst 11608 5 11257 11623 11631
mp 11606 11607 11632
intro 11633
mp 11603 11604 11634
intro 11635
mp 11598 2822 11636
intro 11637
gen 11638
mp 943 2822 11639
intro 11640
dne 11641
intro 11642
gen 11643
gen 11644
mp 1654 11590 11645
intro 11646
+ 127 2719
= 10571 11648
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
+ 142 2936
= 10583 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
+ 542 10603
+ 394 3036
= 11664 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
* 549 378
+ 394 11673
= 11674 11656
imp 11675 89
all 11676
imp 11677 89
spec 11670 69 2822
* 542 69
+ 142 11680
* 542 70
+ 127 11682
= 11681 11683
spec 11676 70 2822
= 11674 1
* 9909 5
+ 142 11687
* 5050 17
+ 394 11689
= 11690 1
+ 394 9909
= 11692 1
= 10571 1
+ 127 9910
* 5050 5
+ 142 11696
= 11697 1
* 1 6301
+ 11699 127
* 549 163
+ 142 11701
= 1 11702
= 11702 1
+ 127 11699
+ 1 142
= 143 11706
spec 15 127 2822
spec 11707 11699 11708
= 11702 143
= 11701 1
* 542 2552
* 549 8218
= 11713 1
* 1 9909
* 5 5050
= 11716 59
= 2936 5557
spec 66 542 2822
spec 11718 17 11719
refl 11715
law 11721
subst 11717 9909 6301 11720 11722
* 5534 17
* 2047 1
* 5 2936
= 11725 11726
spec 85 542 5665
spec 11727 17 11728
* 2719 17
* 10582 127
= 11731 2246
spec 11718 1 11719
refl 11730
law 11734
subst 11732 2719 5534 11733 11735
= 1 11731
* 10582 1
* 549 59
= 11738 11739
* 10603 1
* 720 59
= 11741 11742
all 11743
spec 86 542 2822
spec 11744 1 11745
spec 11740 17 11746
subst 11737 11730 11712 11747 11735
subst 11714 11730 11724 11736 11748
subst 11714 11724 11715 11729 11749
subst 11714 11715 11699 11723 11750
= 11701 2936
refl 11682
law 11753
subst 11752 70 2552 9696 11754
subst 11711 11712 11699 11751 11755
refl 11683
law 11757
subst 11710 11682 11699 11756 11758
subst 11704 11705 11700 11709 11759
subst 11703 11683 11700 11760 11758
= 11697 143
= 11696 1
* 6301 1
* 7068 5
= 11765 1
* 17 5534
* 127 2047
= 11768 1
* 2552 542
spec 10184 542 10185
* 70 542
* 163 549
= 11773 5557
refl 11772
law 11775
subst 11774 70 2552 9696 11776
= 1 11773
spec 10070 542 10195
subst 11778 11772 11767 11779 11776
subst 11769 11772 11770 11777 11780
subst 11769 11770 11699 11771 11781
* 17 2719
* 127 10582
= 11784 268
refl 11783
law 11786
subst 11785 2719 5534 11733 11787
* 7068 1
* 127 2936
= 11789 11790
spec 10193 542 10194
spec 11791 1 11792
subst 11766 11783 11767 11788 11793
subst 11766 11767 11699 11782 11794
= 11696 64
refl 9910
law 11797
subst 11796 9909 6301 11720 11798
subst 11763 11764 11699 11795 11799
refl 11695
law 11801
subst 11762 9910 11699 11800 11802
subst 11698 11705 11700 11709 11803
subst 11698 11700 11683 11761 11804
+ 142 64
= 10571 11806
= 1 5050
refl 9909
law 11809
subst 11808 9909 394 2822 11810
refl 1589
law 11812
subst 11807 394 9909 11811 11813
subst 11694 11695 11683 11805 11814
subst 11693 1589 11683 11815 2822
+ 394 2552
= 11690 11817
refl 11688
law 11819
subst 11818 9909 394 2822 11820
subst 11691 1587 11683 11816 11821
* 5 6301
+ 11823 142
= 1 11690
+ 142 11823
spec 5742 11823 5743
= 11690 2518
= 11689 1
* 6301 5
* 7068 17
= 11831 1
* 17 2126
* 127 4238
= 11834 1
* 1069 542
= 10177 10200
spec 10071 17 10072
spec 11837 542 11838
* 69 542
* 378 549
= 11841 5557
refl 11840
law 11843
subst 11842 69 1069 9577 11844
= 1 11841
= 1751 10142
spec 10193 5 10194
spec 11847 542 11848
subst 11846 11840 11833 11849 11844
subst 11835 11840 11836 11845 11850
subst 11835 11836 11823 11839 11851
* 17 9911
* 549 17
* 127 11854
= 11855 268
spec 11718 5 11719
refl 11853
law 11858
subst 11856 9911 2126 11857 11859
spec 11791 5 11792
subst 11832 11853 11833 11860 11861
subst 11832 11833 11823 11852 11862
= 11689 2552
refl 11687
law 11865
subst 11864 9909 6301 11720 11866
subst 11829 11830 11823 11863 11867
subst 11828 11687 11823 11868 11820
subst 11691 11826 11824 11827 11869
subst 11825 11688 11824 11870 11820
= 11674 2518
= 11673 1
* 542 1069
* 549 929
= 11875 1
* 5 9909
* 17 5050
= 11878 70
refl 11877
law 11880
subst 11879 9909 6301 11720 11881
* 2126 17
* 17 2936
= 4239 11884
spec 10071 542 10072
spec 11885 17 11886
* 9911 17
* 11854 127
= 11889 2246
refl 11888
law 11891
subst 11890 9911 2126 11857 11892
= 1 11889
* 11854 1
* 549 70
= 11895 11896
spec 11744 5 11745
spec 11897 17 11898
subst 11894 11888 11874 11899 11892
subst 11876 11888 11883 11893 11900
subst 11876 11883 11877 11887 11901
subst 11876 11877 11823 11882 11902
= 11673 2936
refl 11680
law 11905
subst 11904 69 1069 9577 11906
subst 11873 11874 11823 11903 11907
refl 11681
law 11909
subst 11872 11680 11823 11908 11910
subst 11686 11826 11824 11827 11911
subst 11686 11824 11688 11871 11912
subst 11686 11688 11683 11822 11913
mp 11684 11685 11914
intro 11915
mp 11678 11679 11916
intro 11917
mp 11672 2822 11918
intro 11919
gen 11920
mp 1592 2822 11921
intro 11922
dne 11923
mp 11663 2822 11924
intro 11925
gen 11926
mp 1595 2822 11927
intro 11928
dne 11929
mp 11655 2822 11930
intro 11931
gen 11932
mp 1644 2822 11933
intro 11934
dne 11935
intro 11936
intro 11937
gen 11938
gen 11939
gen 11940
gen 11941
mp 1651 11647 11942
intro 11943
spec 10577 1 2822
= 1621 1619
spec 10565 5 2822
+ 142 9902
= 1 11948
refl 1619
law 11950
subst 11949 1619 1621 2822 11951
mp 11946 11947 11952
intro 11953
mp 10567 11945 11954
intro 11955
mp 10579 2822 11956
intro 11957
gen 11958
mp 1624 2822 11959
intro 11960
dne 11961
mp 10570 2822 11962
intro 11963
gen 11964
mp 1627 2822 11965
intro 11966
dne 11967
intro 11968
gen 11969
gen 11970
gen 11971
mp 1641 11944 11972
intro 11973
= 11351 11648
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
= 11536 11656
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
+ 549 10603
= 11989 11665
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
* 896 5
+ 720 11997
+ 542 3134
= 11998 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
* 720 148
+ 549 12007
= 12008 11665
imp 12009 89
all 12010
imp 12011 89
spec 12004 150 2822
* 549 150
+ 542 12014
* 549 25
+ 142 12016
= 12015 12017
spec 12010 25 2822
= 12008 1
+ 542 5050
+ 12021 10582
* 720 142
+ 549 12023
* 720 17
+ 12024 12025
= 12026 1
+ 394 11854
+ 12028 10582
+ 542 5091
+ 12030 12025
= 12031 1
+ 10583 11854
+ 542 12025
+ 12034 5091
= 12035 1
+ 11656 11854
+ 394 10603
+ 12038 5091
= 12039 1
+ 4238 142
+ 5557 12041
* 720 150
+ 394 12043
= 1 12044
= 12044 1
+ 5557 4238
+ 142 12047
+ 2200 4252
+ 394 12049
= 12050 1
+ 142 4238
+ 5557 12052
+ 394 4252
+ 2200 12054
+ 2200 1
= 12055 12056
spec 5742 4238 5743
refl 12053
law 12059
subst 12057 12052 12041 12058 12060
+ 394 12056
+ 2200 2518
= 12062 12063
spec 5754 5557 5755
spec 12064 4238 12065
subst 12051 12053 12042 12061 12066
= 12044 2518
= 12043 1
* 549 42
+ 5 127
* 720 12071
= 12072 1
+ 2936 11854
+ 10603 5091
= 12075 1
+ 5557 11854
+ 2200 5091
= 12078 12056
= 3036 7411
spec 66 549 2822
spec 12080 17 12081
refl 12077
law 12083
subst 12079 11854 4238 12082 12084
+ 1 5091
= 12075 12086
spec 12080 1 12081
refl 12074
law 12089
subst 12087 2936 5557 12088 12090
subst 12076 12077 12047 12085 12091
* 720 8
+ 10603 3036
= 12093 12094
* 896 8
+ 11997 3134
= 12096 12097
all 12098
spec 74 549 2822
spec 12099 1 12100
spec 12095 17 12101
subst 12073 12074 12047 12092 12102
= 12043 3036
spec 5763 1 5764
refl 12016
law 12106
subst 12104 25 42 12105 12107
subst 12069 12070 12047 12103 12108
refl 12017
law 12110
subst 12068 12016 12047 12109 12111
subst 12046 12048 12042 12067 12112
subst 12045 12017 12042 12113 12111
+ 5557 142
+ 12115 4238
+ 2200 394
+ 12117 4252
= 12118 1
+ 12117 1
= 12120 12063
* 17 896
+ 12122 5
+ 12123 1
+ 12122 8
= 12124 12125
all 12126
spec 23 5557 2822
spec 12127 142 12128
spec 12121 4238 12129
subst 12119 12053 12042 12061 12130
+ 12115 11854
+ 12117 5091
= 12133 12120
refl 12132
law 12135
subst 12134 11854 4238 12082 12136
= 12039 12086
= 12038 1
+ 142 5557
spec 5742 5557 5743
= 12038 2518
refl 11656
law 12143
subst 12142 2936 5557 12088 12144
subst 12139 12140 12115 12141 12145
refl 12037
law 12147
subst 12138 11656 12115 12146 12148
subst 12040 12132 12116 12137 12149
subst 12040 12116 12042 12131 12150
subst 12040 12042 12017 12114 12151
= 12035 12086
refl 12033
law 12154
subst 12153 10583 11656 2822 12155
subst 12036 12037 12017 12152 12156
+ 4238 394
+ 2047 12158
= 1 12035
+ 2047 394
+ 12161 4238
* 17 720
+ 12163 542
+ 12164 4252
= 12165 1
+ 394 4238
+ 2047 12167
+ 542 4252
+ 12163 12169
+ 12163 1
= 12170 12171
+ 1 542
= 2669 12173
spec 15 394 2822
spec 12174 4238 12175
refl 12168
law 12177
subst 12172 12167 12158 12176 12178
+ 12164 1
+ 12163 2669
= 12180 12181
+ 5930 5
+ 12183 1
+ 5930 8
= 12184 12185
all 12186
spec 23 2047 2822
spec 12187 394 12188
spec 12182 4238 12189
subst 12166 12168 12159 12179 12190
+ 12161 11854
+ 12164 5091
= 12193 12180
refl 12192
law 12195
subst 12194 11854 4238 12082 12196
= 12034 1
+ 394 2047
spec 12174 2047 12175
= 12034 2669
spec 12080 5 12081
refl 10583
law 12203
subst 12201 10582 2047 12202 12204
subst 12198 12199 12161 12200 12205
subst 12153 10583 12161 12206 12155
subst 12036 12192 12162 12197 12207
subst 12036 12162 12159 12191 12208
subst 12160 12033 12159 12209 12155
+ 12158 2047
+ 4252 542
+ 12212 12163
= 12213 1
+ 4238 12161
+ 4252 12171
+ 4252 1
+ 12163 12217
= 12216 12218
+ 4301 8
+ 4301 1
+ 5 12221
= 12220 12222
all 12223
spec 34 4238 2822
spec 12224 2047 12225
spec 12219 394 12226
+ 4238 12199
+ 542 12163
+ 4252 12229
= 12230 12217
refl 12228
law 12232
subst 12231 12199 12161 12200 12233
+ 12212 1
+ 4252 2669
= 12235 12236
+ 4301 5
+ 12238 1
= 12239 12220
all 12240
spec 23 4238 2822
spec 12241 394 12242
spec 12237 2047 12243
subst 12214 12228 12215 12234 12244
subst 12214 12215 12159 12227 12245
+ 12158 10582
+ 12212 12025
= 12248 12235
refl 12247
law 12250
subst 12249 10582 2047 12202 12251
+ 1 12025
= 12031 12253
= 12030 1
= 12030 2669
refl 12028
law 12257
subst 12256 11854 4238 12082 12258
subst 12255 12167 12158 12176 12259
refl 12029
law 12261
subst 12254 12028 12158 12260 12262
subst 12032 12247 12211 12252 12263
subst 12032 12211 12159 12246 12264
subst 12032 12159 12033 12210 12265
subst 12032 12033 12017 12157 12266
= 12026 12253
refl 12022
law 12269
subst 12268 12021 12028 2822 12270
subst 12027 12029 12017 12267 12271
+ 7068 542
+ 2047 12273
= 1 12026
+ 12273 2047
* 142 720
+ 12277 549
+ 12278 12163
= 12279 1
+ 2047 542
+ 7068 12281
+ 12277 12171
+ 12277 1
+ 12163 12284
= 12283 12285
* 394 896
+ 12287 8
+ 12287 1
+ 5 12289
= 12288 12290
all 12291
spec 34 7068 2822
spec 12292 2047 12293
spec 12286 542 12294
+ 542 2047
+ 7068 12296
+ 549 12163
+ 12277 12298
= 12299 12284
+ 1 549
= 3177 12301
spec 15 542 2822
spec 12302 2047 12303
refl 12297
law 12305
subst 12300 12296 12281 12304 12306
+ 12278 1
+ 12277 3177
= 12308 12309
+ 12287 5
+ 12311 1
= 12312 12288
all 12313
spec 23 7068 2822
spec 12314 542 12315
spec 12310 2047 12316
subst 12280 12297 12282 12307 12317
subst 12280 12282 12274 12295 12318
+ 12273 10582
+ 12278 12025
= 12321 12308
refl 12320
law 12323
subst 12322 10582 2047 12202 12324
= 12024 1
+ 542 7068
spec 12302 7068 12303
= 12024 3177
spec 12080 127 12081
refl 12021
law 12331
subst 12329 5050 7068 12330 12332
subst 12326 12327 12273 12328 12333
subst 12268 12021 12273 12334 12270
subst 12027 12320 12276 12325 12335
subst 12027 12276 12274 12319 12336
subst 12275 12022 12274 12337 12270
+ 2047 7068
+ 542 12339
+ 12163 12277
+ 549 12341
= 12342 1
+ 2047 12327
+ 549 12277
+ 12163 12345
= 12346 12171
refl 12344
law 12348
subst 12347 12327 12273 12328 12349
+ 549 12171
+ 12163 3177
= 12351 12352
+ 720 8
+ 5 3308
= 12354 12355
all 12356
spec 34 542 2822
spec 12357 2047 12358
spec 12353 7068 12359
subst 12343 12344 12274 12350 12360
= 12008 3177
= 12007 1
* 549 12071
* 720 5728
= 12365 1
+ 10582 5050
+ 12025 12023
= 12368 1
+ 2047 5050
+ 12163 12023
= 12371 12171
refl 12370
law 12373
subst 12372 5050 7068 12330 12374
+ 1 12023
= 12368 12376
refl 12367
law 12378
subst 12377 10582 2047 12202 12379
subst 12369 12370 12339 12375 12380
* 720 25
+ 12025 3036
= 12382 12383
spec 12099 5 12100
spec 12384 127 12385
subst 12366 12367 12339 12381 12386
= 12007 3036
spec 11707 5 11708
refl 12014
law 12390
subst 12388 150 12071 12389 12391
subst 12363 12364 12339 12387 12392
refl 12015
law 12394
subst 12362 12014 12339 12393 12395
subst 12020 12340 12274 12361 12396
subst 12020 12274 12022 12338 12397
subst 12020 12022 12017 12272 12398
mp 12018 12019 12399
intro 12400
mp 12012 12013 12401
intro 12402
mp 12006 2822 12403
intro 12404
gen 12405
mp 11659 2822 12406
intro 12407
dne 12408
mp 11996 2822 12409
intro 12410
gen 12411
mp 11662 2822 12412
intro 12413
dne 12414
mp 11988 2822 12415
intro 12416
gen 12417
mp 1592 2822 12418
intro 12419
dne 12420
mp 11981 2822 12421
intro 12422
gen 12423
mp 1595 2822 12424
intro 12425
dne 12426
intro 12427
intro 12428
gen 12429
gen 12430
gen 12431
gen 12432
mp 1618 11974 12433
intro 12434
+ 127 161
= 1620 12436
imp 12437 89
all 12438
imp 12439 89
= 1620 161
imp 12441 89
all 12442
imp 12443 89
= 1588 5815
imp 12445 89
all 12446
imp 12447 89
= 1588 142
imp 12449 89
all 12450
imp 12451 89
imp 12448 12452
imp 2461 12453
= 2719 18
imp 12455 89
all 12456
imp 12457 89
imp 12458 8794
imp 2762 12459
all 12460
spec 1572 127 2822
spec 12461 17 12462
spec 12454 163 12463
= 163 163
spec 12442 5 2822
refl 163
law 12467
mp 12465 12466 12468
intro 12469
mp 12444 12464 12470
= 268 1574
spec 12438 1 2822
= 1 12436
refl 1574
law 12475
subst 12474 1574 1575 2822 12476
+ 0 761
= 1 12478
= 12478 1
+ 0 2246
spec 3 2246 2822
= 12478 2
refl 1575
law 12484
subst 12483 268 2246 5671 12485
subst 12480 12481 2246 12482 12486
subst 12479 1575 2246 12487 12485
subst 4963 2246 1575 12488 5671
subst 4963 1575 1574 12477 12489
mp 12472 12473 12490
intro 12491
mp 12440 12471 12492
mp 1645 2822 12493
intro 12494
gen 12495
mp 1578 2822 12496
intro 12497
dne 12498
mp 272 2822 12499
intro 12500
gen 12501
mp 1581 2822 12502
intro 12503
dne 12504
intro 12505
gen 12506
gen 12507
mp 1585 12435 12508
intro 12509
+ 5 17
= 268 12511
imp 12512 89
all 12513
imp 12514 89
= 1620 18
imp 12516 89
all 12517
imp 12518 89
imp 12519 2602
imp 4711 12520
= 1588 18
imp 12522 89
all 12523
imp 12524 89
imp 12525 2461
imp 2564 12526
all 12527
spec 1567 17 2822
spec 12528 1 12529
spec 12521 5 12530
mp 1154 12531 2822
spec 10849 1 10850
subst 2602 8 13 12533 2822
mp 12515 12532 12534
intro 12535
intro 12536
gen 12537
gen 12538
gen 12539
mp 1573 12510 12540
intro 12541
+ 127 17
= 1620 12543
imp 12544 89
all 12545
= 1588 127
imp 12547 89
all 12548
imp 12549 89
+ 142 127
+ 12551 1
= 12552 142
imp 12553 89
all 12554
imp 12555 89
spec 102 142 2822
subst 2762 0 17 8368 12557
intro 12558
= 128 0
imp 12560 89
all 12561
imp 12562 89
spec 1480 17 2822
+ 127 142
+ 12565 1
+ 0 142
= 12566 12567
imp 12568 89
all 12569
imp 12570 89
+ 0 5
= 5816 12572
imp 12573 89
all 12574
imp 12575 89
= 143 0
imp 12577 89
all 12578
imp 12579 89
imp 12576 12580
+ 505 1
= 12582 18
imp 12583 89
all 12584
imp 12585 89
imp 12586 3487
all 12587
spec 181 17 2822
spec 12588 0 12589
spec 12581 127 12590
= 12552 12567
imp 12592 89
all 12593
imp 12594 89
= 12566 12551
imp 12596 89
all 12597
imp 12598 89
+ 142 394
+ 12600 1
+ 394 142
= 12601 12602
imp 12603 89
all 12604
imp 12605 89
+ 12602 1
= 12607 5
imp 12608 89
all 12609
imp 12610 89
= 12601 5
imp 12612 89
all 12613
imp 12614 89
imp 12611 12615
imp 12606 12616
+ 0 127
+ 394 542
+ 12619 1
= 12620 17
imp 12621 89
all 12622
imp 12623 89
= 12620 5
imp 12625 89
all 12626
imp 12627 89
imp 123 12628
imp 12624 12629
all 12630
+ 17 127
spec 140 12632 2822
spec 12631 12543 12633
spec 12617 12618 12634
= 12632 12543
= 12565 1
imp 12637 12615
spec 125 12632 2822
spec 12638 12543 12639
= 1 12551
spec 11707 17 11708
refl 12543
law 12643
subst 12641 12543 12632 12642 12644
mp 12636 12640 12645
mp 12599 12635 12646
= 143 12567
imp 12648 89
all 12649
imp 12650 89
= 12607 394
imp 12652 89
all 12653
imp 12654 89
imp 2879 12611
imp 12655 12656
+ 542 394
+ 12658 1
= 12659 17
imp 12660 89
all 12661
imp 12662 89
= 12659 5
imp 12664 89
all 12665
imp 12666 89
imp 123 12667
imp 12663 12668
all 12669
spec 140 12543 2822
spec 12670 127 12671
spec 12657 12618 12672
mp 12556 12673 2822
= 127 12618
imp 2884 2879
spec 125 127 2822
spec 12676 12618 12677
= 1 12567
spec 3 127 2822
refl 12618
law 12681
subst 12679 12618 127 12680 12682
mp 12675 12678 12683
mp 12651 12674 12684
mp 12595 12647 12685
mp 12571 12591 12686
mp 12563 12564 12687
mp 780 12559 12688
intro 12689
= 10988 142
imp 12691 89
all 12692
imp 12693 89
= 12552 1586
imp 12695 89
all 12696
imp 12697 89
= 12607 9909
imp 12699 89
all 12700
imp 12701 89
+ 9909 1
= 12703 5
imp 12704 89
all 12705
imp 12706 89
imp 12707 12611
imp 12702 12708
spec 12670 1620 12671
spec 12709 127 12710
= 12543 1620
= 12551 1
imp 12713 12611
spec 125 12543 2822
spec 12714 1620 12715
= 1 1586
refl 1620
law 12718
subst 12717 1620 12543 2822 12719
mp 12712 12716 12720
mp 12698 12711 12721
= 10778 142
imp 12723 89
all 12724
imp 12725 89
= 10988 9902
imp 12727 89
all 12728
imp 12729 89
= 12703 4909
imp 12731 89
all 12732
imp 12733 89
+ 4909 1
= 12735 5
imp 12736 89
all 12737
imp 12738 89
imp 12739 12707
imp 12734 12740
+ 5050 1
= 12742 17
imp 12743 89
all 12744
imp 12745 89
= 12742 5
imp 12747 89
all 12748
imp 12749 89
imp 123 12750
imp 12746 12751
all 12752
spec 140 1620 2822
spec 12753 761 12754
spec 12741 127 12755
= 2518 394
imp 12757 89
all 12758
imp 12759 89
= 2669 542
imp 12761 89
all 12762
imp 12763 89
= 12703 9911
imp 12765 89
all 12766
imp 12767 89
imp 123 12768
imp 12764 12769
= 3177 549
imp 12771 89
all 12772
imp 12773 89
+ 11854 1
= 12775 10582
imp 12776 89
all 12777
imp 12778 89
imp 123 12779
imp 12774 12780
all 12781
= 3308 127
imp 12783 89
all 12784
imp 12785 89
+ 12025 1
= 12787 163
imp 12788 89
all 12789
imp 12790 89
imp 123 12791
imp 12786 12792
all 12793
all 12794
spec 172 142 2822
spec 12795 142 12796
spec 12782 1 12797
spec 12770 5 12798
spec 107 142 2822
mp 12760 12799 12800
imp 302 294
spec 221 5 2822
spec 12802 1 12803
mp 215 12804 2822
mp 219 12801 12805
mp 12730 12756 12806
= 761 127
= 9902 1
imp 12809 12739
spec 125 761 2822
spec 12810 127 12811
mp 12808 12812 2822
mp 12726 12807 12813
mp 12694 12722 12814
mp 12556 12690 12815
mp 12550 2822 12816
intro 12817
= 2719 142
imp 12819 89
all 12820
imp 12821 89
spec 12820 1 2822
= 10563 12551
+ 1 9911
= 12825 11706
= 9911 142
imp 12826 12827
+ 1 11854
= 12829 13
= 11854 5
imp 12830 12831
all 12832
spec 46 1588 2822
spec 12833 127 12834
spec 12828 142 12835
= 11351 1
+ 9902 1588
+ 4909 9911
= 12839 1
* 394 25
* 542 150
= 12842 1
= 12842 2719
refl 12841
law 12845
subst 12844 25 5 2822 12846
subst 12843 1586 12551 2822 12847
= 1 12842
* 542 128
+ 4909 2719
= 12850 12851
* 549 8
+ 10582 2936
= 12853 12854
all 12855
spec 74 394 2822
spec 12856 17 12857
spec 12852 1 12858
subst 12849 12841 12838 12859 12846
subst 12840 12841 12551 12848 12860
= 11351 12825
= 1 4909
refl 9902
law 12864
subst 12863 9902 142 2822 12865
refl 10563
law 12867
subst 12862 142 9902 12866 12868
subst 12837 12838 12551 12861 12869
mp 12824 12836 12870
mp 12547 12823 12871
intro 12872
mp 12822 2822 12873
intro 12874
gen 12875
mp 122 2822 12876
intro 12877
dne 12878
mp 12550 2822 12879
intro 12880
mp 215 12818 12881
intro 12882
dne 12883
mp 12550 2822 12884
intro 12885
gen 12886
mp 12546 2822 12887
intro 12888
dne 12889
mp 4711 2822 12890
intro 12891
gen 12892
mp 271 2822 12893
intro 12894
dne 12895
intro 12896
intro 12897
gen 12898
gen 12899
gen 12900
mp 1568 12542 12901
intro 12902
mp 1543 2822 2822
intro 12904
intro 12905
mp 1545 2822 12906
intro 12907
dne 12908
mp 298 2822 2822
intro 12910
intro 12911
mp 1542 12909 12912
intro 12913
dne 12914
mp 298 2822 12915
mp 1545 2822 11402
intro 12917
dne 12918
mp 446 2822 12919
imp 527 446
imp 398 12921
all 12922
imp 12923 89
imp 9589 12924
imp 12925 89
imp 12926 89
imp 9710 12927
mp 12926 2822 2822
intro 12929
intro 12930
mp 12928 2822 12931
intro 12932
dne 12933
mp 12923 2822 2822
intro 12935
intro 12936
mp 12925 12934 12937
intro 12938
dne 12939
spec 12922 1 12940
mp 527 12941 2822
mp 446 12942 2822
intro 12943
intro 12944
gen 12945
mp 1549 12920 12946
intro 12947
mp 1552 12916 12948
intro 12949
intro 12950
gen 12951
gen 12952
gen 12953
mp 1559 12903 12954
intro 12955
imp 1514 89
all 12957
imp 12958 89
imp 10775 89
all 12960
imp 12961 89
spec 12960 1 2822
imp 791 10775
imp 766 10802
all 12965
imp 10896 10828
all 12967
all 12968
spec 1518 127 2822
spec 12969 17 12970
spec 12966 5 12971
spec 12964 1 12972
mp 822 12973 2822
mp 1514 12963 12974
intro 12975
mp 12962 2822 12976
intro 12977
gen 12978
mp 1493 2822 12979
intro 12980
dne 12981
mp 12959 2822 12982
intro 12983
gen 12984
mp 1496 11178 12985
intro 12986
dne 12987
mp 1535 2822 12988
intro 12989
= 5 5
imp 206 12991
+ 59 17
= 12993 17
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 201 12998
imp 12999 89
imp 259 13000
imp 13001 89
imp 12992 13002
imp 13003 89
spec 1533 5 2822
intro 3613
mp 12992 2822 13006
mp 13001 13007 11242
intro 13008
mp 13004 13005 13009
intro 13010
mp 1535 2822 13011
intro 13012
mp 207 12990 13013
intro 13014
dne 13015
gen 13016
gen 13017
mp 1537 12956 13018
intro 13019
= 246 183
imp 13021 89
all 13022
imp 13023 89
imp 201 259
imp 13024 13025
imp 123 259
imp 255 13027
all 13028
spec 140 51 2822
spec 13029 208 13030
spec 13026 17 13031
imp 112 250
spec 190 0 2822
spec 13033 1 13034
mp 112 13035 11172
mp 250 13032 13036
mp 821 2822 10370
intro 13038
dne 13039
mp 453 13037 13040
mp 523 8366 13041
mp 8361 13042 8368
intro 13043
dne 13044
intro 13045
mp 1502 2822 13046
mp 453 2822 13040
spec 1505 5 2822
mp 821 2822 10911
intro 13050
dne 13051
mp 819 13049 13052
intro 13053
mp 1507 13048 13054
intro 13055
intro 13056
mp 1511 13047 13057
intro 13058
intro 13059
gen 13060
gen 13061
gen 13062
gen 13063
mp 1519 13020 13064
intro 13065
spec 367 1 2822
mp 259 13067 2822
imp 807 89
all 13069
imp 13070 89
imp 10696 89
all 13072
imp 13073 89
subst 1399 5 208 2822 3613
= 7 183
imp 13076 89
all 13077
imp 13078 89
* 183 1
+ 13080 5
= 13081 142
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13079 13086
imp 13087 89
imp 13088 89
all 13089
spec 330 1 2822
spec 329 17 13091
+ 5015 1
= 13093 394
imp 13094 89
imp 8721 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
+ 598 1
= 13104 542
imp 13105 89
imp 8765 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
spec 13112 1 2822
imp 616 13083
imp 13116 89
spec 13098 5 2822
mp 616 2822 2822
mp 13082 13119 2822
intro 13120
mp 13117 13118 13121
intro 13122
mp 13100 13115 13123
intro 13124
mp 13114 2822 13125
intro 13126
gen 13127
mp 13084 2822 13128
intro 13129
dne 13130
intro 13131
mp 13085 2822 2822
intro 13133
intro 13134
mp 13087 2822 13135
intro 13136
dne 13137
mp 13085 13132 13138
intro 13139
mp 13079 2822 2822
intro 13141
intro 13142
mp 13087 2822 13143
intro 13144
dne 13145
mp 13079 13140 13146
intro 13147
mp 13088 13148 2822
mp 13103 2822 13149
intro 13150
gen 13151
mp 13090 13092 13152
intro 13153
dne 13154
subst 13074 208 5 13075 13155
mp 13071 2822 13156
intro 13157
gen 13158
mp 211 13068 13159
intro 13160
dne 13161
intro 13162
gen 13163
gen 13164
mp 1500 13066 13165
intro 13166
mp 102 2822 10007
spec 92 1 2822
mp 92 2822 13169
intro 2822
intro 13171
gen 13172
mp 1484 13170 13173
intro 13174
mp 1487 13168 13175
intro 13176
gen 13177
mp 1491 13167 13178
intro 13179
spec 229 1 2822
spec 228 0 13181
mp 1479 13182 2822
mp 112 13183 11172
intro 13184
gen 13185
mp 1481 13180 13186
intro 13187
spec 9418 1 9419
mp 1120 2822 2822
intro 13190
intro 13191
mp 1210 2822 13192
intro 13193
dne 13194
mp 1120 13189 13195
subst 1205 1 51 2822 5446
mp 9416 13196 13197
intro 13198
spec 1472 1 2822
mp 1471 13200 2822
mp 1203 13199 13201
intro 13202
intro 13203
gen 13204
mp 1476 13188 13205
intro 13206
spec 1466 1 2822
spec 1465 51 13208
mp 1471 13209 2822
mp 97 13210 9730
intro 13211
gen 13212
mp 1473 13207 13213
intro 13214
imp 294 768
imp 136 13216
spec 229 5 2822
spec 13217 1 13218
imp 207 136
imp 1154 13220
spec 1347 5 2822
spec 13221 1 13222
mp 944 13223 2822
mp 207 13224 2822
mp 123 13219 13225
spec 1347 1 2822
spec 1346 5 13227
mp 298 13228 2822
mp 1340 13229 2822
mp 219 13226 13230
mp 119 2822 13231
intro 13232
subst 119 0 5 4272 2822
intro 13234
= 48 17
imp 13236 89
all 13237
imp 13238 89
spec 1338 5 2822
subst 446 1 0 2822 2822
mp 13239 13240 13241
mp 781 13235 13242
subst 1205 1 5 13243 5446
mp 119 2822 13244
intro 13245
mp 207 13233 13246
intro 13247
dne 13248
mp 119 2822 13249
intro 13250
subst 768 0 1 11238 2822
intro 13252
spec 1338 1 2822
subst 298 5 0 2822 2822
mp 1337 13254 13255
mp 206 13253 13256
mp 119 2822 13257
intro 13258
mp 1340 13251 13259
intro 13260
dne 13261
intro 13262
intro 13263
gen 13264
gen 13265
mp 1467 13215 13266
intro 13267
spec 1453 1 2822
mp 1450 2822 2822
intro 13270
intro 13271
mp 1452 13269 13272
intro 13273
dne 13274
imp 527 89
imp 453 13276
imp 1120 13277
spec 13278 1 2822
mp 1120 13279 2822
mp 409 13280 2822
imp 1154 944
imp 9589 13282
spec 1158 1 2822
spec 1157 5 13284
spec 13283 17 13285
mp 298 13286 2822
mp 9589 13287 2822
mp 446 13281 13288
intro 13289
intro 13290
intro 13291
gen 13292
mp 1445 13190 13293
intro 13294
mp 1448 13275 13295
intro 13296
mp 1417 2822 2822
intro 13298
intro 13299
mp 1456 2822 13300
intro 13301
dne 13302
mp 1417 13297 13303
intro 13304
mp 1456 2822 12912
intro 13306
dne 13307
mp 298 13305 13308
intro 13309
mp 1457 2822 2822
intro 13311
intro 13312
mp 1459 2822 13313
intro 13314
dne 13315
mp 1457 13310 13316
intro 13317
mp 1459 2822 13192
intro 13319
dne 13320
mp 1120 13318 13321
intro 13322
mp 1460 13323 2822
intro 13324
gen 13325
gen 13326
mp 1463 13268 13327
intro 13328
mp 1120 2822 13195
spec 1225 1 2822
spec 1224 5 13331
mp 298 13332 2822
mp 1120 13333 2822
mp 409 13334 2822
mp 1405 13335 2822
intro 13336
intro 13337
intro 13338
gen 13339
mp 1445 13330 13340
intro 13341
intro 13342
mp 1449 2822 13343
spec 1359 1 2822
mp 1120 13345 2822
mp 1212 13346 2822
spec 1429 1 2822
mp 1120 13348 2822
mp 409 13349 2822
mp 298 13350 2822
intro 13351
mp 409 2822 2822
intro 13353
intro 13354
mp 1350 2822 13355
intro 13356
dne 13357
mp 409 13352 13358
intro 13359
mp 1350 2822 13192
intro 13361
dne 13362
mp 1120 13360 13363
intro 13364
mp 1351 2822 2822
intro 13366
intro 13367
mp 1353 2822 13368
intro 13369
dne 13370
mp 1351 13365 13371
intro 13372
mp 1353 2822 12912
intro 13374
dne 13375
mp 298 13373 13376
intro 13377
mp 1354 13378 2822
mp 89 2822 13379
intro 13380
gen 13381
mp 1356 13347 13382
intro 13383
dne 13384
intro 13385
dne 13386
intro 13387
mp 1445 2822 2822
intro 13389
intro 13390
mp 1447 2822 13391
intro 13392
dne 13393
mp 1445 13388 13394
intro 13395
mp 1447 2822 13192
intro 13397
dne 13398
mp 1120 13396 13399
intro 13400
mp 1448 13401 2822
intro 13402
mp 1450 13344 13403
intro 13404
gen 13405
mp 1454 13329 13406
intro 13407
mp 1427 2822 9434
spec 1224 17 13331
mp 446 13410 2822
mp 1120 13411 2822
mp 453 13412 2822
all 13278
= 695 1361
imp 13415 89
all 13416
imp 13417 89
= 592 369
imp 13419 89
all 13420
imp 13421 89
imp 398 89
imp 409 13423
imp 1120 13424
all 13425
imp 9471 89
imp 13426 13427
imp 13422 13428
imp 1120 13429
imp 2598 13430
spec 1422 17 2822
spec 13431 5 13432
mp 1861 13433 2822
mp 1221 13434 2822
mp 13418 13435 2822
mp 13414 13436 2822
mp 1867 13413 13437
intro 13438
intro 13439
intro 13440
gen 13441
mp 1430 13409 13442
intro 13443
mp 1433 9421 13444
intro 13445
intro 13446
intro 13447
intro 13448
intro 13449
gen 13450
gen 13451
mp 1442 13408 13452
intro 13453
= 246 845
imp 13455 89
all 13456
imp 13457 89
imp 1120 259
imp 13458 13459
spec 13029 845 13030
spec 13460 1 13461
spec 117 51 2822
mp 13458 13462 13463
mp 1120 13464 2822
mp 259 13067 13465
imp 219 13276
imp 1120 13467
all 13468
= 592 1243
imp 13470 89
all 13471
imp 13472 89
imp 219 13423
imp 1120 13474
all 13475
imp 13476 13427
imp 13473 13477
imp 2598 13478
spec 1409 17 2822
spec 13479 1 13480
mp 1861 13481 2822
subst 13422 5 208 2822 2822
mp 1374 13482 13483
imp 786 13423
imp 1120 13485
spec 13486 1 2822
mp 1120 13487 2822
subst 1501 17 6 2822 6310
spec 190 1 2822
spec 189 5 13490
mp 219 13491 2822
subst 201 6 17 13489 13492
mp 453 13488 13493
intro 13494
intro 13495
gen 13496
mp 13469 13484 13497
mp 1867 2822 13498
intro 13499
gen 13500
mp 211 13466 13501
intro 13502
dne 13503
intro 13504
intro 13505
intro 13506
intro 13507
gen 13508
gen 13509
mp 1423 13454 13510
intro 13511
= 1249 142
imp 13513 89
all 13514
imp 13515 89
imp 13473 89
imp 13516 13517
imp 13518 89
imp 13519 123
all 13520
imp 13521 1170
imp 1120 13522
all 13523
imp 13524 89
imp 1221 13525
imp 13526 89
imp 1405 13527
imp 13527 1405
imp 13529 89
imp 13528 13530
spec 1394 5 2822
mp 13529 2822 2822
intro 13533
intro 13534
mp 13531 13532 13535
intro 13536
dne 13537
imp 294 13276
imp 1120 13539
spec 13540 1 2822
mp 1120 13541 2822
imp 6620 89
imp 13543 294
spec 1162 5 2822
spec 13544 1 13545
imp 13519 89
all 13547
spec 1289 17 2822
= 592 142
imp 13550 89
all 13551
imp 13552 89
spec 196 127 2822
* 313 313
+ 13555 1
= 13556 142
imp 13557 89
all 13558
imp 13559 89
= 592 13555
imp 13561 89
all 13562
imp 13563 89
* 591 591
= 4358 13565
imp 13566 89
all 13567
imp 13568 89
+ 13565 1
= 13570 5
imp 13571 89
all 13572
imp 13573 89
imp 13574 8871
imp 13569 13575
= 4418 17
imp 13577 89
all 13578
imp 13579 89
= 4418 5
imp 13581 89
all 13582
imp 13583 89
imp 123 13584
imp 13580 13585
all 13586
* 183 183
spec 140 313 2822
spec 13587 13588 13589
spec 13576 127 13590
mp 13564 13591 2822
= 13556 369
imp 13593 89
all 13594
imp 13595 89
= 13570 1361
imp 13597 89
all 13598
imp 13599 89
= 1362 5
imp 13601 89
all 13602
imp 13603 89
imp 13604 13574
imp 13600 13605
* 593 593
+ 13607 1
= 13608 17
imp 13609 89
all 13610
imp 13611 89
= 13608 5
imp 13613 89
all 13614
imp 13615 89
imp 123 13616
imp 13612 13617
all 13618
* 1 1
spec 140 13588 2822
spec 13619 13620 13621
spec 13606 127 13622
= 13570 69
imp 13624 89
all 13625
imp 13626 89
imp 6630 13627
imp 6626 13628
= 4358 127
imp 13630 89
all 13631
imp 13632 89
+ 6424 1
= 13634 163
imp 13635 89
all 13636
imp 13637 89
imp 123 13638
imp 13633 13639
all 13640
= 4418 127
imp 13642 89
all 13643
imp 13644 89
* 2078 17
+ 13646 1
= 13647 163
imp 13648 89
all 13649
imp 13650 89
imp 123 13651
imp 13645 13652
all 13653
all 13654
spec 172 183 2822
spec 13655 1 13656
spec 13641 183 13657
spec 13629 1 13658
imp 136 6630
imp 1294 13660
= 4358 17
imp 13662 89
all 13663
imp 13664 89
imp 123 8871
imp 13665 13666
all 13667
spec 140 183 2822
spec 13668 5 13669
spec 13661 1 13670
mp 9264 13671 2822
= 1249 394
imp 13673 89
all 13674
imp 13675 89
= 4358 1243
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13676 13681
imp 13682 89
imp 13683 136
spec 13684 1 2822
mp 13519 13685 2822
mp 123 13672 13686
mp 6620 13659 13687
mp 6620 13688 13687
mp 13596 13623 13689
mp 13516 2822 2822
intro 13691
intro 13692
mp 13518 2822 13693
intro 13694
dne 13695
mp 13516 13690 13696
mp 13560 13592 13697
mp 13553 13554 13698
mp 89 2822 13699
intro 13700
gen 13701
mp 13548 13549 13702
intro 13703
dne 13704
intro 13705
mp 1160 13546 13706
mp 219 13542 13707
mp 446 13708 2822
intro 13709
intro 13710
intro 13711
gen 13712
mp 13524 9421 13713
intro 13714
mp 13527 13538 13715
intro 13716
intro 13717
intro 13718
gen 13719
gen 13720
mp 1410 13512 13721
intro 13722
imp 1377 89
all 13724
spec 1289 5 2822
imp 6620 1212
imp 1861 13727
imp 1154 13728
spec 1225 5 2822
spec 13729 17 13730
mp 9589 13731 2822
mp 1221 13732 2822
= 695 183
imp 13734 89
all 13735
imp 13736 89
imp 201 6620
imp 13737 13738
spec 6633 208 6634
spec 13739 17 13740
imp 136 7643
spec 190 5 2822
spec 13742 1 13743
imp 13519 136
spec 13745 1 2822
mp 1377 13746 2822
mp 123 13744 13747
mp 188 13741 13748
imp 13519 786
spec 1319 17 2822
mp 1861 2822 2822
intro 13752
intro 13753
mp 1866 2822 13754
intro 13755
dne 13756
mp 1861 13751 13757
spec 13750 1 13758
mp 1377 13759 2822
mp 453 13749 13760
mp 2029 13733 13761
mp 1867 13762 2822
mp 89 2822 13763
intro 13764
gen 13765
mp 13725 13726 13766
intro 13767
dne 13768
intro 13769
intro 13770
intro 13771
gen 13772
mp 1386 13330 13773
intro 13774
intro 13775
mp 1390 2822 13776
imp 13683 123
all 13778
imp 13779 13276
imp 1120 13780
spec 13781 1 2822
imp 9417 1120
imp 259 13783
spec 225 51 2822
spec 13784 1 13785
spec 1343 1 2822
spec 1342 17 13787
= 64 17
spec 444 5 2822
subst 9011 59 17 2822 9502
mp 13789 13790 13791
intro 13792
mp 446 13788 13793
spec 13460 17 13461
mp 13458 13795 13463
mp 1861 13796 2822
mp 523 8366 13797
mp 8361 13798 8368
intro 13799
mp 1760 13794 13800
mp 206 13801 11174
intro 13802
mp 8363 11173 13803
mp 259 13786 13804
imp 6620 769
spec 204 5 2822
spec 13806 17 13807
mp 2029 13808 2822
subst 1424 51 1 13197 5448
subst 5426 59 5 13810 5451
subst 768 59 17 2822 13811
mp 1714 13809 13812
intro 13813
refl 51
law 13815
subst 1203 51 1 2822 13816
mp 1203 13814 13817
intro 13818
mp 9417 13805 13819
mp 1120 13782 13820
= 1362 142
imp 13822 89
all 13823
imp 13824 89
* 127 127
+ 13826 1
= 13827 394
imp 13828 89
all 13829
imp 13830 89
imp 13831 13684
= 1362 542
imp 13833 89
all 13834
imp 13835 89
= 1249 542
imp 13837 89
all 13838
imp 13839 89
= 4418 1243
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13840 13845
imp 13846 89
imp 13847 123
imp 13836 13848
all 13849
spec 1381 127 2822
spec 13850 5 13851
spec 13832 1 13852
all 789
imp 13854 89
= 1362 378
imp 13856 89
all 13857
imp 13858 89
= 13827 751
imp 13860 89
all 13861
imp 13862 89
= 10875 5
imp 13864 89
all 13865
imp 13866 89
= 13827 5
imp 13868 89
all 13869
imp 13870 89
imp 13867 13871
imp 13863 13872
* 142 142
+ 13874 1
= 13875 17
imp 13876 89
all 13877
imp 13878 89
= 13875 5
imp 13880 89
all 13881
imp 13882 89
imp 123 13883
imp 13879 13884
all 13885
spec 140 369 2822
spec 13886 69 13887
spec 13873 127 13888
= 128 142
imp 13890 89
all 13891
imp 13892 89
= 13827 761
imp 13894 89
all 13895
imp 13896 89
imp 136 13897
imp 13893 13898
= 143 394
imp 13900 89
all 13901
imp 13902 89
= 162 1586
imp 13904 89
all 13905
imp 13906 89
imp 123 13907
imp 13903 13908
all 13909
= 10778 163
imp 13911 89
all 13912
imp 13913 89
imp 123 13914
imp 2986 13915
all 13916
all 13917
spec 172 5 2822
spec 13918 17 13919
spec 13910 5 13920
spec 13899 5 13921
imp 132 89
imp 665 89
imp 13924 393
spec 221 17 2822
spec 13925 5 13926
mp 13923 13927 2822
mp 405 13922 13928
mp 10236 13929 10254
mp 13859 13889 13930
= 69 127
imp 10927 13867
spec 125 69 2822
spec 13933 127 13934
mp 13932 13935 2822
mp 13855 13931 13936
mp 13825 13853 13937
mp 13519 13938 2822
intro 13939
gen 13940
mp 13521 13821 13941
mp 446 13942 13793
mp 89 2822 13943
intro 13944
all 13745
spec 13781 5 2822
mp 1221 13947 2822
= 13827 142
imp 13949 89
all 13950
imp 13951 89
= 13875 394
imp 13953 89
all 13954
imp 13955 89
imp 13683 665
imp 13956 13957
spec 13850 17 13851
spec 13958 1 13959
= 13827 378
imp 13961 89
all 13962
imp 13963 89
= 13875 751
imp 13965 89
all 13966
imp 13967 89
imp 13867 13883
imp 13968 13969
* 394 394
+ 13971 1
= 13972 17
imp 13973 89
all 13974
imp 13975 89
= 13972 5
imp 13977 89
all 13978
imp 13979 89
imp 123 13980
imp 13976 13981
all 13982
spec 140 1361 2822
spec 13983 69 13984
spec 13970 127 13985
= 143 142
imp 13987 89
all 13988
imp 13989 89
= 13875 761
imp 13991 89
all 13992
imp 13993 89
imp 665 13994
imp 13990 13995
= 10778 1586
imp 13997 89
all 13998
imp 13999 89
imp 123 14000
imp 12760 14001
all 14002
= 2669 127
imp 14004 89
all 14005
imp 14006 89
= 12703 163
imp 14008 89
all 14009
imp 14010 89
imp 123 14011
imp 14007 14012
all 14013
all 14014
spec 172 17 2822
spec 14015 17 14016
spec 14003 17 14017
spec 13996 5 14018
mp 8477 14019 8479
mp 132 14020 2822
mp 13964 13986 14021
mp 13855 14022 13936
mp 13952 13960 14023
mp 13519 14024 2822
intro 14025
gen 14026
mp 13946 13948 14027
mp 9589 14028 2822
mp 89 2822 14029
intro 14030
mp 215 13945 14031
intro 14032
dne 14033
mp 89 2822 14034
intro 14035
gen 14036
mp 297 2822 14037
intro 14038
dne 14039
intro 14040
mp 409 14041 13358
intro 14042
mp 1120 14043 13363
intro 14044
mp 1351 14045 13371
intro 14046
mp 298 14047 13376
intro 14048
mp 1354 14049 2822
mp 89 2822 14050
intro 14051
gen 14052
mp 1356 13347 14053
intro 14054
dne 14055
intro 14056
dne 14057
intro 14058
mp 1386 2822 2822
intro 14060
intro 14061
mp 1388 2822 14062
intro 14063
dne 14064
mp 1386 14059 14065
intro 14066
mp 1388 2822 13192
intro 14068
dne 14069
mp 1120 14067 14070
intro 14071
mp 1389 14072 2822
intro 14073
mp 1391 13777 14074
intro 14075
gen 14076
mp 1395 13723 14077
intro 14078
spec 1162 1 2822
spec 1161 5 14080
= 695 127
imp 14082 89
all 14083
imp 14084 89
spec 196 17 2822
+ 1243 1
= 14087 127
imp 14088 89
all 14089
imp 14090 89
= 592 13588
imp 14092 89
all 14093
imp 14094 89
+ 13588 1
= 14096 5
imp 14097 89
all 14098
imp 14099 89
imp 14100 6630
imp 14095 14101
* 208 208
spec 13668 14103 13669
spec 14102 17 14104
mp 1374 2822 2822
intro 14106
intro 14107
mp 1376 2822 14108
intro 14109
dne 14110
mp 1374 14105 14111
= 14087 1361
imp 14113 89
all 14114
imp 14115 89
= 14096 13826
imp 14117 89
all 14118
imp 14119 89
imp 13871 14100
imp 14120 14121
= 13556 17
imp 14123 89
all 14124
imp 14125 89
= 13556 5
imp 14127 89
all 14128
imp 14129 89
imp 123 14130
imp 14126 14131
all 14132
spec 140 14103 2822
spec 14133 369 14134
spec 14122 17 14135
= 14096 163
imp 14137 89
all 14138
imp 14139 89
imp 201 14140
imp 2029 14141
* 313 17
+ 14143 1
= 14144 761
imp 14145 89
all 14146
imp 14147 89
imp 123 14148
imp 8113 14149
all 14150
* 591 17
+ 14152 1
= 14153 163
imp 14154 89
all 14155
imp 14156 89
imp 123 14157
imp 1294 14158
all 14159
all 14160
spec 172 208 2822
spec 14161 5 14162
spec 14151 208 14163
spec 14142 5 14164
mp 409 14165 2822
mp 409 14166 2822
mp 14116 14136 14167
mp 1366 14168 2822
mp 14091 14112 14169
mp 14085 14086 14170
intro 14171
mp 1349 14081 14172
intro 14173
intro 14174
gen 14175
gen 14176
gen 14177
mp 1382 14079 14178
intro 14179
spec 1332 1 2822
mp 1120 14181 2822
mp 1212 14182 2822
imp 453 89
imp 1120 14184
imp 14185 89
imp 14186 89
imp 446 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
spec 14190 1 2822
spec 1342 5 13787
mp 298 14194 2822
= 0 5
spec 8364 5 8365
spec 13460 5 13461
mp 13458 14198 13463
mp 1221 14199 2822
mp 255 14197 14200
mp 14196 14201 4272
intro 14202
mp 1340 14195 14203
mp 206 14204 11174
intro 14205
mp 8363 11173 14206
mp 259 13786 14207
mp 1203 2822 13817
intro 14209
mp 9417 14208 14210
mp 1120 2822 14211
spec 225 1 2822
spec 224 5 14213
mp 1340 13229 14203
mp 219 14214 14215
mp 1321 14216 2822
mp 409 14212 14217
intro 14218
mp 1351 12910 14219
intro 14220
mp 1354 14193 14221
intro 14222
intro 14223
mp 1321 2822 2822
intro 14225
intro 14226
mp 1323 2822 14227
intro 14228
dne 14229
mp 1321 14224 14230
intro 14231
mp 1204 2822 2822
intro 14233
intro 14234
mp 1323 2822 14235
intro 14236
dne 14237
mp 1204 14232 14238
intro 14239
mp 1324 2822 2822
intro 14241
intro 14242
mp 1326 2822 14243
intro 14244
dne 14245
mp 1324 14240 14246
intro 14247
mp 1326 2822 12912
intro 14249
dne 14250
mp 298 14248 14251
intro 14252
mp 1327 14253 2822
mp 14192 2822 14254
intro 14255
gen 14256
mp 1329 14183 14257
intro 14258
dne 14259
intro 14260
intro 14261
gen 14262
mp 1360 14180 14263
intro 14264
all 829
imp 14266 89
= 128 163
imp 14268 89
all 14269
imp 14270 89
= 143 161
imp 14272 89
all 14273
imp 14274 89
= 162 5
imp 14276 89
all 14277
imp 14278 89
imp 14279 665
imp 14275 14280
imp 123 2879
imp 3487 14282
all 14283
spec 140 17 2822
spec 14284 70 14285
spec 14281 5 14286
= 143 761
imp 14288 89
all 14289
imp 14290 89
imp 259 14291
spec 289 17 2822
spec 14292 1 14293
mp 259 14294 11177
mp 14271 14287 14295
imp 11609 14279
spec 125 70 2822
spec 14297 5 14298
mp 839 14299 2822
mp 14267 14296 14300
intro 14301
= 163 268
subst 14303 1 0 2822 9698
subst 11609 10716 0 10731 14304
subst 768 70 0 14305 11622
mp 781 2822 14306
intro 14307
mp 207 14302 14308
mp 132 2822 14309
intro 14310
gen 14311
mp 943 2822 14312
intro 14313
dne 14314
intro 14315
intro 14316
gen 14317
gen 14318
mp 1348 14265 14319
intro 14320
mp 206 2822 13256
intro 14322
intro 14323
intro 14324
gen 14325
gen 14326
mp 1344 14321 14327
intro 14328
spec 49 1 2822
= 1 10928
refl 48
law 14332
subst 14331 48 5 2822 14333
subst 768 48 0 14330 14334
mp 781 2822 14335
intro 14336
gen 14337
mp 1336 2822 14338
intro 14339
dne 14340
intro 14341
gen 14342
mp 1339 14329 14343
intro 14344
imp 1399 89
imp 14346 89
imp 1204 14347
imp 14348 89
imp 14349 89
imp 446 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
spec 14353 1 2822
mp 1321 14233 2822
intro 14357
mp 1324 12910 14358
intro 14359
mp 1327 14356 14360
intro 14361
mp 14355 2822 14362
intro 14363
dne 14364
intro 14365
intro 14366
gen 14367
mp 1208 13190 14368
intro 14369
mp 1211 2822 14370
intro 14371
dne 14372
intro 14373
intro 14374
gen 14375
mp 1333 14345 14376
intro 14377
imp 1377 453
imp 1861 14379
spec 1316 5 2822
spec 14380 1 14381
mp 1221 14382 2822
mp 1268 14383 2822
intro 14384
gen 14385
intro 14386
gen 14387
mp 1320 14378 14388
intro 14389
imp 302 453
spec 589 5 2822
spec 14391 1 14392
= 1362 17
imp 14394 89
all 14395
imp 14396 89
= 184 1361
imp 14398 89
all 14399
imp 14400 89
= 695 13826
imp 14402 89
all 14403
imp 14404 89
imp 13871 6620
imp 14405 14406
spec 6633 369 6634
spec 14407 5 14408
spec 1312 5 2822
mp 1221 14410 2822
mp 14401 14409 14411
= 1362 369
imp 14413 89
all 14414
imp 14415 89
= 13827 1361
imp 14417 89
all 14418
imp 14419 89
imp 13604 13871
imp 14420 14421
spec 13886 13620 13887
spec 14422 5 14423
= 13827 69
imp 14425 89
all 14426
imp 14427 89
imp 136 14428
imp 132 14429
spec 13918 1 13919
spec 170 5 14431
spec 14430 1 14432
mp 123 14433 2822
mp 123 14434 2822
mp 14416 14424 14435
mp 1261 2822 2822
intro 14437
intro 14438
mp 1267 2822 14439
intro 14440
dne 14441
mp 1261 14436 14442
mp 14397 14412 14443
mp 8321 8322 14444
intro 14445
mp 215 14393 14446
intro 14447
intro 14448
gen 14449
gen 14450
mp 1317 14390 14451
intro 14452
+ 1953 1
= 14454 369
imp 14455 89
all 14456
imp 14457 89
= 7 1953
imp 14459 89
all 14460
imp 14461 89
= 184 6511
imp 14463 89
all 14464
imp 14465 89
+ 6511 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
imp 14471 201
imp 14466 14472
s 55
spec 9267 14474 9268
spec 14473 13620 14475
= 208 14474
= 6 1
imp 14478 201
spec 125 208 2822
spec 14479 14474 14480
= 1 1953
= 1953 1
spec 15 1 2822
spec 14 51 14484
+ 5 51
= 1 14486
= 14486 1
s 8280
s 11624
= 14490 208
add0 1
law 14492
refl 14489
law 14494
subst 14491 8280 1 14493 14495
addS 1 0
law 14497
subst 14488 14489 208 14496 14498
refl 8298
law 14500
subst 14487 8298 208 14499 14501
= 1953 208
spec 56 1 2822
refl 14474
law 14505
subst 14503 55 1 14504 14506
subst 14483 208 8298 14502 14507
subst 14483 8298 246 14485 14508
subst 14482 14474 246 14509 14506
subst 14478 8298 246 14485 14502
subst 14478 246 14474 14510 14511
mp 14477 14481 14512
mp 14462 14476 14513
= 14467 1361
imp 14515 89
all 14516
imp 14517 89
imp 13604 14471
imp 14518 14519
+ 6919 1
= 14521 17
imp 14522 89
all 14523
imp 14524 89
= 14521 5
imp 14526 89
all 14527
imp 14528 89
imp 123 14529
imp 14525 14530
all 14531
spec 140 14474 2822
spec 14532 13620 14533
spec 14520 13620 14534
= 14467 69
imp 14536 89
all 14537
imp 14538 89
imp 123 14539
imp 255 14540
imp 1221 14541
= 14467 163
imp 14543 89
all 14544
imp 14545 89
imp 123 14546
imp 255 14547
imp 1861 14548
all 14549
all 14550
spec 1306 51 2822
spec 14551 1 14552
spec 14550 1 14553
spec 14542 1 14554
mp 1120 14555 2822
mp 259 14556 13465
spec 107 1 2822
mp 107 14557 14558
mp 14458 14535 14559
= 13620 13620
= 369 1
imp 14562 13604
spec 125 13620 2822
spec 14563 13620 14564
refl 13620
law 14566
mp 14561 14565 14567
mp 1253 14560 14568
mp 14458 14514 14569
intro 14570
gen 14571
mp 1313 14453 14572
intro 14573
= 1296 14152
imp 14575 89
all 14576
imp 14577 89
* 593 127
= 2328 14579
imp 14580 89
all 14581
imp 14582 89
+ 14579 1
= 14584 5
imp 14585 89
all 14586
imp 14587 89
= 2328 5
imp 14589 89
all 14590
imp 14591 89
imp 14588 14592
imp 14583 14593
= 5581 17
imp 14595 89
all 14596
imp 14597 89
= 5581 5
imp 14599 89
all 14600
imp 14601 89
imp 123 14602
imp 14598 14603
all 14604
s 163
spec 140 14606 2822
spec 14605 5015 14607
spec 14594 70 14608
+ 161 51
+ 14610 1
= 14611 14152
imp 14612 89
all 14613
imp 14614 89
= 1296 14610
imp 14616 89
all 14617
imp 14618 89
+ 2326 51
= 2328 14620
imp 14621 89
all 14622
imp 14623 89
+ 14620 1
= 14625 5
imp 14626 89
all 14627
imp 14628 89
imp 14629 14592
imp 14624 14630
+ 163 51
spec 14605 14632 14607
spec 14631 5015 14633
= 14606 14632
= 1295 1
imp 14636 14592
spec 125 14606 2822
spec 14637 14632 14638
+ 51 8218
= 1 14610
= 14610 1
+ 8218 51
+ 945 1
+ 1 945
= 14644 14645
spec 15 8218 2822
spec 14646 51 14647
= 14610 8298
refl 14632
law 14650
subst 14649 163 8218 8387 14651
subst 14642 14643 14640 14648 14652
subst 14641 14632 14640 14653 14651
+ 945 51
= 1 14655
= 14655 1
+ 8218 0
s 14658
+ 945 0
s 14660
= 14661 208
add0 8218
law 14663
refl 14659
law 14665
subst 14662 14658 8218 14664 14666
addS 8218 0
law 14668
subst 14657 14659 8219 14667 14669
refl 14643
law 14671
subst 14656 14643 8219 14670 14672
= 1295 208
refl 14606
law 14675
subst 14674 163 8218 8387 14676
subst 14636 8219 14643 14673 14677
subst 14636 14643 14640 14648 14678
subst 14636 14640 14632 14654 14679
mp 14635 14639 14680
mp 14619 14634 14681
+ 161 17
+ 14683 1
= 14684 14152
imp 14685 89
all 14686
imp 14687 89
= 14611 14683
imp 14689 89
all 14690
imp 14691 89
+ 2326 127
= 14625 14693
imp 14694 89
all 14695
imp 14696 89
+ 14693 1
= 14698 5
imp 14699 89
all 14700
imp 14701 89
imp 14702 14629
imp 14697 14703
+ 5579 51
+ 14705 1
= 14706 17
imp 14707 89
all 14708
imp 14709 89
= 14706 5
imp 14711 89
all 14712
imp 14713 89
imp 123 14714
imp 14710 14715
all 14716
+ 163 5
spec 140 14632 2822
spec 14717 14718 14719
spec 14704 5015 14720
= 162 161
imp 14722 89
all 14723
imp 14724 89
+ 2326 1
= 14726 2326
imp 14727 89
all 14728
imp 14729 89
+ 2326 5
= 14625 14731
imp 14732 89
all 14733
imp 14734 89
imp 259 14735
imp 14730 14736
+ 5579 1
= 14738 5579
imp 14739 89
all 14740
imp 14741 89
+ 5579 17
+ 14743 1
+ 5579 5
= 14744 14745
imp 14746 89
all 14747
imp 14748 89
imp 123 14749
imp 14742 14750
all 14751
* 549 394
+ 14753 1
= 14754 127
imp 14755 89
all 14756
imp 14757 89
+ 14753 17
+ 14759 1
= 14760 150
imp 14761 89
all 14762
imp 14763 89
imp 123 14764
imp 14758 14765
all 14766
all 14767
spec 159 163 2822
spec 14768 163 14769
spec 14752 51 14770
spec 14737 5 14771
spec 107 163 2822
mp 14725 14772 14773
mp 255 14774 2822
mp 14692 14721 14775
= 14718 5015
= 14683 1
imp 14778 14702
spec 125 14718 2822
spec 14779 5015 14780
+ 5 8218
= 1 14152
= 14152 1
* 5735 5
* 5791 17
= 14786 1
+ 1952 163
+ 6510 161
= 14789 1
+ 5 163
+ 17 161
= 14792 25
refl 14791
law 14794
subst 14793 163 8218 8387 14795
+ 1 161
= 14789 14797
spec 56 5 2822
refl 14788
law 14800
subst 14798 1952 5 14799 14801
subst 14790 14791 14782 14796 14802
* 5791 1
+ 55 1620
= 14804 14805
+ 51 5
* 14807 1
+ 55 59
= 14808 14809
all 14810
spec 80 51 2822
spec 14811 127 14812
spec 14806 5 14813
subst 14787 14788 14782 14803 14814
= 14152 2552
= 591 1
spec 11707 51 11708
= 1 5803
= 5803 1
+ 142 0
s 14821
= 14822 208
refl 5770
law 14824
subst 14823 5481 127 10728 14825
addS 127 0
law 14827
subst 14820 5770 313 14826 14828
refl 5766
law 14830
subst 14819 5766 313 14829 14831
subst 14817 5766 5735 14818 14832
refl 5015
law 14834
subst 14816 313 5735 14833 14835
subst 14784 14785 14782 14815 14836
subst 14783 5015 14782 14837 14835
+ 8218 5
spec 14646 5 14647
= 14683 42
refl 14718
law 14842
subst 14841 163 8218 8387 14843
subst 14778 14839 14782 14840 14844
subst 14778 14782 5015 14838 14845
mp 14777 14781 14846
mp 14688 14776 14847
mp 14615 14682 14848
mp 14578 14609 14849
= 4358 142
imp 14851 89
all 14852
imp 14853 89
= 14584 761
imp 14855 89
all 14856
imp 14857 89
imp 136 14858
imp 14854 14859
= 4418 394
imp 14861 89
all 14862
imp 14863 89
= 13647 1586
imp 14865 89
all 14866
imp 14867 89
imp 123 14868
imp 14864 14869
all 14870
* 2470 17
+ 14872 1
= 14873 163
imp 14874 89
all 14875
imp 14876 89
imp 123 14877
imp 4480 14878
all 14879
all 14880
spec 172 313 2822
spec 14881 17 14882
spec 14871 5 14883
spec 14860 1 14884
mp 1294 14885 2822
mp 123 14886 2822
mp 14157 14850 14887
intro 14888
intro 14889
intro 14890
gen 14891
gen 14892
gen 14893
gen 14894
mp 1307 14574 14895
intro 14896
= 1249 183
imp 14898 89
all 14899
imp 14900 89
= 7370 1243
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14901 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 1289 14911
all 14912
= 1249 0
imp 14914 89
all 14915
imp 14916 89
= 246 1243
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14917 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
ind 1289
spec 14925 0 2822
mp 1240 14929 2822
intro 14930
mp 14927 14928 14931
= 1249 591
imp 14933 89
all 14934
imp 14935 89
+ 2089 1
= 14937 1243
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14936 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 1377 14947
spec 1285 5 2822
spec 14948 1 14949
mp 1268 14950 2822
mp 1283 2822 14951
intro 14952
gen 14953
mp 1288 2822 14954
intro 14955
dne 14956
intro 14957
gen 14958
mp 14913 14932 14959
mp 1290 14897 14960
intro 14961
= 14087 183
imp 14963 89
all 14964
imp 14965 89
* 7656 7656
= 7370 14967
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 14966 14972
imp 14973 89
spec 1281 208 2822
* 1974 1974
= 7 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14100 14981
imp 14982 89
= 8 13588
imp 14984 89
all 14985
imp 14986 89
= 1243 1
imp 14987 14988
imp 14100 14989
spec 229 14103 2822
spec 14990 6 14991
= 1273 5
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
= 8 313
imp 14998 89
all 14999
imp 15000 89
imp 14997 15001
spec 1162 6 2822
spec 15002 14103 15003
mp 14906 15004 2822
mp 14966 14992 15005
mp 1265 2822 2822
intro 15007
intro 15008
mp 1267 2822 15009
intro 15010
dne 15011
mp 1265 15006 15012
spec 1256 208 2822
subst 14983 14103 6 15013 15014
mp 14974 14975 15015
intro 15016
mp 1283 2822 15017
intro 15018
spec 1281 1 2822
= 25 183
imp 15021 89
all 15022
imp 15023 89
imp 136 13604
imp 1366 15025
= 13827 17
imp 15027 89
all 15028
imp 15029 89
imp 123 13871
imp 15030 15031
all 15032
spec 140 13620 2822
spec 15033 5 15034
spec 15026 6 15035
mp 1261 15036 14442
spec 117 5 2822
mp 15024 15037 15038
mp 14901 2822 15039
mp 14905 15040 2822
intro 15041
mp 14908 15020 15042
intro 15043
mp 1283 2822 15044
intro 15045
mp 14906 15019 15046
intro 15047
dne 15048
intro 15049
gen 15050
gen 15051
mp 1286 14962 15052
intro 15053
spec 107 13620 2822
mp 1253 2822 15055
spec 1247 1 2822
mp 1247 15056 15057
intro 15058
gen 15059
mp 1257 15054 15060
intro 15061
s 13620
+ 1 1
+ 15063 15064
= 15065 14103
spec 1245 15064 2822
+ 5 5
+ 1241 15068
= 15069 1
+ 1 13620
+ 1 15071
+ 51 15072
= 1 1243
* 246 246
* 14807 14807
= 15076 1
+ 246 15071
+ 14807 1
+ 51 8
= 15079 15080
all 15081
spec 23 51 2822
spec 15082 1 15083
spec 15081 15071 15084
* 51 246
* 1 246
+ 15086 15087
* 51 14807
* 5 14807
+ 15089 15090
= 15091 1
+ 246 15087
+ 14807 15090
= 15094 15079
= 15090 1
+ 52 13620
* 5 51
+ 15098 369
+ 1 369
= 15099 15100
spec 53 1 2822
refl 15097
law 15103
subst 15101 52 1 15102 15104
* 5 246
+ 15098 59
= 15106 15107
spec 74 1 2822
spec 73 51 15109
spec 15108 1 15110
subst 15096 15097 15071 15105 15111
refl 15093
law 15113
subst 15095 15087 15071 15112 15114
+ 1 15090
= 15091 15116
= 15089 1
+ 1233 55
+ 1233 1952
= 15120 1
+ 51 55
+ 51 1952
= 15123 246
refl 15122
law 15125
subst 15124 55 1 14504 15126
+ 1 1952
= 15120 15128
refl 15119
law 15130
subst 15129 1233 51 8271 15131
subst 15121 15122 246 15127 15132
= 15086 15119
* 51 8
+ 1952 55
= 15135 15136
all 15137
spec 74 51 2822
spec 15138 51 15139
spec 15134 1 15140
subst 15118 15119 246 15133 15141
refl 15088
law 15143
subst 15117 15086 246 15142 15144
subst 15092 15093 15078 15115 15145
spec 14811 1 14812
spec 14810 246 15147
subst 15077 15088 15078 15146 15148
subst 15077 15078 15073 15085 15149
* 246 208
* 14807 6
= 15152 14808
refl 15151
law 15154
subst 15153 208 246 14511 15155
* 1 6
= 1243 15157
refl 14103
law 15159
subst 15158 208 246 14511 15160
subst 14988 15151 15075 15156 15161
subst 14988 15075 15073 15150 15162
subst 15074 14103 15073 15163 15160
+ 51 13620
+ 15165 15064
+ 51 369
+ 15167 15068
= 15168 1
+ 13620 15064
+ 51 15170
+ 369 15068
+ 51 15172
= 15173 246
= 15172 1
+ 13620 1
+ 1 15176
+ 369 5
+ 5 15178
= 15179 8
= 1249 15100
spec 15 13620 2822
spec 15181 1 15182
refl 15177
law 15184
subst 15180 15176 15071 15183 15185
+ 369 8
+ 5 1249
= 15187 15188
+ 1361 8
+ 5 1362
= 15190 15191
all 15192
spec 34 13620 2822
spec 15193 1 15194
spec 15189 1 15195
subst 15175 15177 15072 15186 15196
refl 15171
law 15198
subst 15174 15170 15072 15197 15199
+ 15167 1
+ 51 1249
= 15201 15202
spec 15082 13620 15083
spec 15203 15064 15204
subst 15169 15171 15073 15200 15205
+ 1 15068
= 15069 15207
= 1241 1
+ 13620 51
spec 15181 51 15182
+ 369 51
= 1 15212
= 15212 1
+ 13620 0
s 15215
+ 369 0
s 15217
= 15218 208
add0 13620
law 15220
refl 15216
law 15222
subst 15219 15215 13620 15221 15223
addS 13620 0
law 15225
subst 15214 15216 15063 15224 15226
refl 15210
law 15228
subst 15213 15210 15063 15227 15229
subst 15209 15210 15165 15211 15230
refl 15065
law 15232
subst 15208 15063 15165 15231 15233
subst 15070 15166 15073 15206 15234
subst 15070 15073 14103 15164 15235
mp 15066 15067 15236
intro 15237
gen 15238
mp 1248 15062 15239
intro 15240
+ 1227 0
= 15242 0
spec 1230 0 2822
= 15242 1
+ 0 0
add0 0
law 15247
= 15242 8280
mul0 0
law 15250
refl 15242
law 15252
subst 15249 1227 0 15251 15253
subst 15245 15246 0 15248 15254
mp 15243 15244 15255
intro 15256
mp 1232 2822 15257
= 8256 1233
spec 1235 0 2822
= 8256 1
= 1 1233
refl 1233
law 15263
subst 15262 1233 51 8271 15264
subst 15261 51 1233 15265 8260
mp 15259 15260 15266
intro 15267
mp 1237 15258 15268
intro 15269
mp 1240 15241 15270
intro 15271
imp 6890 89
imp 769 1212
imp 15273 15274
imp 1154 15275
spec 1216 5 2822
spec 15276 1 15277
mp 944 15278 2822
mp 1221 9420 2822
mp 9415 15280 9428
intro 15281
mp 1202 15279 15282
spec 13806 1 13807
mp 201 15284 2822
mp 202 15283 15285
intro 15286
intro 15287
intro 15288
gen 15289
gen 15290
mp 1226 15272 15291
intro 15292
mp 1202 9414 2822
mp 119 2822 15294
intro 15295
intro 15296
intro 15297
intro 15298
gen 15299
gen 15300
mp 1217 15293 15301
intro 15302
imp 1169 89
= 1 1175
imp 15305 89
= 1111 127
imp 15307 89
all 15308
imp 15309 89
imp 944 1115
imp 1185 15311
all 15312
spec 1158 845 2822
spec 15313 1 15314
spec 15312 17 15315
* 845 6
= 15317 1
spec 1113 6 2822
* 845 183
= 15320 1
s 1175
+ 1187 1
= 15323 5
imp 15324 89
all 15325
imp 15326 89
= 8 1187
imp 15328 89
all 15329
imp 15330 89
spec 228 15322 13181
spec 281 15322 10340
mp 1192 15333 2822
mp 15331 15332 15334
= 1175 1
imp 15336 89
+ 1165 1
= 15338 5
imp 15339 89
all 15340
imp 15341 89
* 845 127
+ 15343 51
+ 15344 1
= 15345 5
imp 15346 89
all 15347
imp 15348 89
= 1165 1
imp 15350 89
s 15344
+ 15352 1
= 15353 5
imp 15354 89
all 15355
imp 15356 89
imp 15351 15357
imp 15349 15358
spec 225 1175 2822
spec 15359 1 15360
spec 1161 1175 14080
mp 15304 15362 2822
mp 15342 15361 15363
= 1 1165
refl 1175
law 15366
subst 15365 1175 1 2822 15367
mp 15305 2822 15368
intro 15369
mp 15337 15364 15370
mp 15327 15335 15371
subst 1205 1 15322 15372 5446
+ 51 15068
+ 51 15374
= 1 1187
= 1187 1
+ 15374 51
+ 17 17
+ 51 15379
+ 15380 51
= 15381 1
+ 15068 51
+ 51 15383
+ 15379 51
+ 51 15385
= 15386 246
= 15385 1
+ 5 14807
+ 17 246
+ 51 25
= 15390 15391
+ 127 8
+ 5 128
= 15393 15394
all 15395
spec 34 5 2822
spec 15396 51 15397
spec 15392 5 15398
+ 5 14486
+ 17 5761
= 15401 25
spec 10849 51 10850
refl 15400
law 15404
subst 15402 14486 14807 15403 15405
+ 15379 1
+ 17 25
= 15407 15408
= 174 15393
all 15410
spec 23 5 2822
spec 15411 5 15412
spec 15409 51 15413
subst 15388 15400 15389 15406 15414
subst 15388 15389 15374 15399 15415
refl 15384
law 15417
subst 15387 15383 15374 15416 15418
+ 15380 1
+ 51 15407
= 15420 15421
spec 15082 15068 15083
spec 15422 51 15423
subst 15382 15384 15375 15419 15424
s 15374
= 1 15381
+ 15374 0
s 15428
+ 15380 0
s 15430
= 15431 208
add0 15374
law 15433
refl 15429
law 15435
subst 15432 15428 15374 15434 15436
addS 15374 0
law 15438
subst 15382 15429 15426 15437 15439
refl 15378
law 15441
subst 15427 15378 15426 15440 15442
= 1187 208
= 1165 8298
= 1164 1
* 8251 5
* 8251 17
= 15448 1
+ 1952 1952
+ 6510 6510
= 15451 1
+ 5 1952
+ 17 6510
= 15454 25
refl 15453
law 15456
subst 15455 1952 5 14799 15457
+ 1 6510
= 15451 15459
refl 15450
law 15461
subst 15460 1952 5 14799 15462
subst 15452 15453 15068 15458 15463
* 8251 1
+ 55 55
= 15465 15466
spec 14811 51 14812
spec 15467 5 15468
subst 15449 15450 15068 15464 15469
= 1164 2552
refl 1174
law 15472
subst 15471 845 8251 8269 15473
subst 15446 15447 15068 15470 15474
subst 15445 1174 15068 15475 15367
subst 15350 15383 15374 15416 15476
refl 15322
law 15478
subst 15444 1175 15374 15477 15479
subst 15377 15426 15378 15443 15480
subst 15377 15378 15375 15425 15481
subst 15376 15322 15375 15482 15479
* 8251 14807
* 8251 5733
= 15485 1
+ 14807 14807
+ 5733 5733
= 15488 1
+ 51 15389
+ 17 5733
+ 51 15491
= 15492 246
refl 15490
law 15494
subst 15493 15389 15374 15399 15495
+ 5733 1
= 15497 15391
spec 15082 5 15083
spec 15498 14807 15499
subst 15489 15490 15375 15496 15500
+ 15089 15089
* 51 5733
+ 15503 15503
= 15504 1
+ 14807 15089
+ 5733 15503
= 15507 15497
= 15503 1
+ 1233 6510
= 15510 1
+ 51 6510
= 15512 246
refl 15123
law 15514
subst 15513 1952 5 14799 15515
= 15510 15459
refl 15120
law 15518
subst 15517 1233 51 8271 15519
subst 15511 15123 14807 15516 15520
spec 15134 5 15140
subst 15509 15120 14807 15521 15522
refl 15506
law 15524
subst 15508 15089 14807 15523 15525
+ 1 15503
= 15504 15527
refl 15502
law 15529
subst 15528 15089 14807 15523 15530
subst 15505 15506 15487 15526 15531
spec 15467 14807 15468
subst 15486 15502 15487 15532 15533
subst 15486 15487 15375 15501 15534
* 8251 6
* 8251 183
= 15537 15465
= 183 1
= 1 5761
= 5761 1
= 5769 208
refl 14490
law 15543
subst 15542 11624 5 11626 15544
addS 5 0
law 15546
subst 15541 14490 6 15545 15547
refl 14486
law 15549
subst 15540 14486 6 15548 15550
subst 15539 14486 14807 15403 15551
refl 15536
law 15553
subst 15538 6 14807 15552 15554
* 1 183
= 15320 15556
refl 15317
law 15558
subst 15557 845 8251 8269 15559
subst 15321 15536 15484 15555 15560
subst 15321 15484 15375 15535 15561
subst 15321 15375 15322 15483 15562
subst 15321 15322 1 15373 15563
mp 15318 15319 15564
intro 15565
mp 1115 15316 15566
mp 446 15567 2822
mp 15310 2822 15568
intro 15569
mp 1170 2822 15570
intro 15571
subst 1205 1 1175 2822 5446
subst 13276 1175 1 15573 2822
mp 1170 2822 15574
intro 15575
mp 15306 15572 15576
intro 15577
dne 15578
mp 1170 2822 15579
intro 15580
= 7 15344
imp 15582 89
all 15583
imp 15584 89
imp 15585 13276
imp 1120 15586
spec 15587 1 2822
mp 1120 15588 2822
mp 1169 15589 2822
mp 1170 2822 15590
intro 15591
mp 15304 15581 15592
intro 15593
dne 15594
intro 15595
intro 15596
gen 15597
intro 15598
intro 15599
intro 15600
gen 15601
gen 15602
mp 1200 15303 15603
intro 15604
imp 219 89
spec 589 1 2822
spec 588 5 15607
mp 15606 15608 2822
mp 201 2822 15609
intro 15610
dne 15611
intro 15612
gen 15613
gen 15614
mp 1163 15605 15615
intro 15616
= 5677 17
spec 12548 59 2822
* 394 69
= 15620 1
* 9902 5
= 15622 1
= 15622 64
refl 5676
law 15625
subst 15624 761 127 2822 15626
subst 15623 268 17 2822 15627
= 1 15622
* 394 70
= 9903 15630
* 9911 1
* 542 59
= 15632 15633
all 15634
spec 86 142 2822
spec 15635 5 15636
spec 15631 1 15637
subst 15629 5676 5677 15638 15626
subst 15621 5676 17 15628 15639
mp 15618 15619 15640
intro 15641
mp 12550 2822 15642
intro 15643
gen 15644
mp 271 2822 15645
intro 15646
dne 15647
mp 4711 2822 15648
intro 15649
gen 15650
mp 271 2822 15651
intro 15652
dne 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
mp 1159 15617 15659
intro 15660
spec 107 845 2822
mp 1135 2822 15662
mp 1115 2822 2822
spec 196 1 2822
= 184 845
imp 15666 89
all 15667
imp 15668 89
imp 1120 201
imp 15669 15670
spec 9267 845 9268
spec 15671 1 15672
mp 1139 15673 2822
mp 1120 15674 2822
mp 195 15665 15675
intro 15676
dne 15677
intro 15678
intro 15679
gen 15680
mp 1142 15664 15681
intro 15682
mp 1145 15663 15683
intro 15684
intro 15685
gen 15686
mp 1150 15661 15687
intro 15688
= 8 845
imp 15690 89
all 15691
imp 15692 89
spec 228 845 13181
spec 281 845 10340
mp 1125 15695 2822
mp 15693 15694 15696
mp 1120 15697 2822
subst 1205 1 845 15698 5446
subst 1170 845 1 15699 2822
intro 15700
intro 15701
gen 15702
intro 15703
gen 15704
mp 1131 15689 15705
intro 15706
imp 729 446
imp 1097 15708
all 15709
all 15710
imp 729 15711
all 15712
imp 294 15713
all 15714
imp 558 446
imp 541 15716
all 15717
all 15718
imp 1068 15719
spec 15714 5 2822
mp 10236 15721 10254
spec 15720 1 15722
mp 1041 15723 2822
intro 15724
= 7 7445
imp 15726 89
all 15727
imp 15728 89
+ 7450 5
= 720 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15729 15735
imp 15736 89
= 184 591
imp 15738 89
all 15739
imp 15740 89
imp 15741 15708
all 15742
all 15743
imp 15737 15744
all 15745
imp 453 15746
imp 15714 15747
all 15748
= 7 848
imp 15750 89
all 15751
imp 15752 89
+ 853 5
= 549 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15753 15759
imp 15760 89
imp 1970 15716
all 15762
all 15763
imp 15761 15764
all 15765
imp 8326 15766
ind 15714
intro 8344
gen 15769
intro 15770
mp 15767 15768 15771
* 593 903
s 15773
= 7 15774
imp 15775 89
all 15776
imp 15777 89
* 1 15774
+ 15779 5
= 949 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15778 15785
imp 15786 89
imp 15787 89
all 15788
imp 7542 89
all 15790
imp 15791 89
= 3002 348
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 337 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
all 15802
spec 365 896 2822
spec 15803 720 15804
spec 15792 127 15805
* 2078 896
s 15807
= 7 15808
imp 15809 89
all 15810
imp 15811 89
* 1 15808
+ 15813 5
= 903 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15812 15819
imp 15820 89
imp 15821 89
all 15822
spec 8703 142 8716
= 127 394
imp 15825 89
* 4326 949
s 15827
= 4358 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 394
= 956 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
= 1071 15828
imp 15842 89
all 15843
imp 15844 89
+ 15833 1069
= 956 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
* 4373 956
s 15854
= 8986 15855
imp 15856 89
all 15857
imp 15858 89
* 1 15855
+ 15860 929
= 3002 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15859 15866
imp 15867 89
= 7 15855
imp 15869 89
all 15870
imp 15871 89
+ 15860 5
= 3002 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15872 15878
imp 15879 89
imp 15880 9011
imp 15868 15881
* 4430 3002
s 15883
= 184 15884
imp 15885 89
all 15886
imp 15887 89
* 1 15884
+ 15889 17
= 3101 15890
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15888 15895
imp 15896 89
= 7 15884
imp 15898 89
all 15899
imp 15900 89
+ 15889 5
= 3101 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15901 15907
imp 15908 89
imp 15909 119
imp 15897 15910
all 15911
* 313 3101
s 15913
= 184 15914
imp 15915 89
all 15916
imp 15917 89
* 1 15914
+ 15919 17
= 3197 15920
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 15918 15925
imp 15926 89
= 7 15914
imp 15928 89
all 15929
imp 15930 89
+ 15919 5
= 3197 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15931 15937
imp 15938 89
imp 15939 119
imp 15927 15940
all 15941
all 15942
v n16
= 15944 492
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 490 15949
imp 15950 89
= 15944 647
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
imp 646 15956
imp 15957 89
imp 15958 119
imp 15951 15959
all 15960
all 15961
all 15962
spec 660 949 2822
spec 15963 903 15964
spec 15943 593 15965
spec 15912 64 15966
spec 15882 142 15967
* 2078 949
s 15969
= 184 15970
imp 15971 89
all 15972
imp 15973 89
* 1 15970
+ 15975 17
= 956 15976
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 15974 15981
imp 15982 89
= 4476 896
imp 15984 89
all 15985
imp 15986 89
* 2470 956
s 15988
= 695 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 127
= 3002 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
* 2470 903
s 16003
= 7 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 5
= 949 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
= 8220 15855
imp 16018 89
all 16019
imp 16020 89
+ 15860 8218
= 3002 16022
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 16021 16027
imp 16028 89
imp 16017 16029
imp 16002 16030
imp 15987 16031
= 7715 903
imp 16033 89
all 16034
imp 16035 89
* 2949 3002
s 16037
= 184 16038
imp 16039 89
all 16040
imp 16041 89
* 1 16038
+ 16043 17
= 3101 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16042 16049
imp 16050 89
* 2949 949
s 16052
= 7 16053
imp 16054 89
all 16055
imp 16056 89
* 1 16053
+ 16058 5
= 956 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16057 16064
imp 16065 89
= 1071 15884
imp 16067 89
all 16068
imp 16069 89
+ 15889 1069
= 3101 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 16070 16076
imp 16077 89
imp 16066 16078
imp 16051 16079
imp 16036 16080
all 16081
= 695 949
imp 16083 89
all 16084
imp 16085 89
* 313 956
s 16087
= 7 16088
imp 16089 89
all 16090
imp 16091 89
* 1 16088
+ 16093 5
= 3002 16094
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 16092 16099
imp 16100 89
* 1072 3101
s 16102
= 1071 16103
imp 16104 89
all 16105
imp 16106 89
* 1 16103
+ 16108 1069
= 3197 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16107 16114
imp 16115 89
imp 16101 16116
imp 15927 16117
imp 16086 16118
all 16119
all 16120
spec 16121 394 2822
spec 16082 5 16122
spec 16032 1 16123
mp 4422 16124 2822
mp 15983 16125 2822
mp 15821 16126 2822
mp 15853 15968 16127
mp 15841 16128 2822
* 591 896
s 16130
= 695 16131
imp 16132 89
all 16133
imp 16134 89
* 1 16131
+ 16136 127
= 903 16137
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 16135 16142
imp 16143 89
imp 15787 446
imp 4362 16145
imp 7542 527
imp 2368 16147
all 16148
= 7 15989
imp 16150 89
all 16151
imp 16152 89
+ 15994 5
= 3002 16154
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 16153 16159
imp 16160 89
imp 7581 446
imp 2466 16162
all 16163
all 16164
imp 16161 16165
= 2669 720
imp 16167 89
all 16168
imp 16169 89
= 2669 2078
imp 16171 89
all 16172
imp 16173 89
= 4476 5
imp 16175 89
all 16176
imp 16177 89
imp 16178 3272
imp 6608 16179
= 3308 17
imp 16181 89
all 16182
imp 16183 89
imp 123 6616
imp 16184 16185
all 16186
spec 140 394 2822
spec 16187 593 16188
spec 16180 549 16189
spec 117 394 2822
mp 16174 16190 16191
mp 4422 16192 2822
mp 16170 2822 16193
spec 16166 5 16194
mp 15983 16195 2822
spec 16149 127 16196
spec 16146 17 16197
= 143 542
imp 16199 89
all 16200
imp 16201 89
imp 2884 89
imp 16203 8871
imp 2879 16204
spec 225 127 2822
spec 16205 394 16206
= 592 2078
imp 16208 89
all 16209
imp 16210 89
= 4358 6
imp 16212 89
all 16213
imp 16214 89
imp 16215 2879
spec 282 127 2822
spec 16216 394 16217
mp 16211 16218 2822
mp 16202 16207 16219
mp 15826 16220 2822
mp 4357 16198 16221
mp 16144 16222 2822
mp 272 9528 16223
subst 2602 59 64 9501 16224
subst 2602 64 142 16129 16225
mp 1769 2822 16226
intro 16227
= 695 15808
imp 16229 89
all 16230
imp 16231 89
+ 15813 127
= 903 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16232 16238
imp 16239 89
= 592 16004
imp 16241 89
all 16242
imp 16243 89
+ 16009 142
= 949 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16244 16250
imp 16251 89
imp 16017 6915
imp 16252 16253
= 184 16053
imp 16255 89
all 16256
imp 16257 89
+ 16058 17
= 956 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16066 119
imp 16266 16267
all 16268
= 184 16088
imp 16270 89
all 16271
imp 16272 89
+ 16093 17
= 3002 16274
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 16273 16279
imp 16280 89
imp 16101 119
imp 16281 16282
all 16283
all 16284
= 3101 492
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 490 16290
imp 16291 89
= 3101 647
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 646 16297
imp 16298 89
imp 16299 119
imp 16292 16300
all 16301
all 16302
all 16303
spec 660 896 2822
spec 16304 720 16305
spec 16285 394 16306
spec 16269 17 16307
spec 16254 1 16308
= 592 8830
imp 16310 89
all 16311
imp 16312 89
+ 8835 142
= 949 16314
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
imp 16313 16319
imp 16320 89
subst 16321 127 394 2822 2822
mp 16240 16309 16322
mp 15821 16323 2822
subst 1501 17 1 16324 6310
= 64 64
= 59 1069
imp 16327 89
spec 16328 5 2822
mp 16326 16329 9243
intro 16330
subst 944 64 142 16129 16331
subst 1777 1 17 16325 16332
mp 1769 2822 16333
intro 16334
mp 15826 16228 16335
intro 16336
dne 16337
mp 1769 2822 16338
intro 16339
gen 16340
mp 15823 15824 16341
intro 16342
dne 16343
mp 9710 2822 16344
intro 16345
gen 16346
mp 15789 15806 16347
intro 16348
dne 16349
intro 16350
intro 16351
gen 16352
gen 16353
intro 16354
gen 16355
intro 16356
intro 16357
gen 16358
mp 15749 15772 16359
mp 15715 15725 16360
intro 16361
intro 16362
intro 16363
gen 16364
gen 16365
gen 16366
gen 16367
gen 16368
gen 16369
mp 1110 15707 16370
intro 16371
imp 927 119
imp 912 16373
all 16374
all 16375
imp 393 16376
all 16377
= 695 8437
imp 16379 89
all 16380
imp 16381 89
+ 8442 127
= 720 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16382 16388
imp 16389 89
* 591 394
s 16391
= 7 16392
imp 16393 89
all 16394
imp 16395 89
* 1 16392
+ 16397 5
= 542 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16396 16403
imp 16404 89
imp 16405 768
imp 16390 16406
* 593 720
s 16408
= 184 16409
imp 16410 89
all 16411
imp 16412 89
* 1 16409
+ 16414 17
= 896 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16413 16420
imp 16421 89
* 593 542
s 16423
= 7 16424
imp 16425 89
all 16426
imp 16427 89
* 1 16424
+ 16429 5
= 549 16430
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
imp 16428 16435
imp 16436 89
imp 16437 119
imp 16422 16438
all 16439
spec 16377 17 2822
mp 8477 16441 8479
spec 16440 5 16442
spec 16407 1 16443
mp 891 16444 2822
mp 654 16445 2822
intro 16446
= 184 1888
imp 16448 89
all 16449
imp 16450 89
+ 1893 17
= 903 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16451 16457
imp 16458 89
* 1072 549
s 16460
= 7 16461
imp 16462 89
all 16463
imp 16464 89
* 1 16461
+ 16466 5
= 720 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16465 16472
imp 16473 89
imp 16474 119
imp 16459 16475
all 16476
all 16477
imp 786 16478
imp 16377 16479
all 16480
imp 15761 119
imp 8576 16482
all 16483
all 16484
imp 8514 16485
ind 16377
= 184 8516
imp 16488 89
all 16489
imp 16490 89
+ 8521 17
= 720 16492
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 16491 16497
imp 16498 89
imp 8529 119
imp 16499 16500
all 8590
imp 8698 119
imp 912 16503
all 16504
all 16505
= 949 492
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 490 16511
imp 16512 89
= 949 647
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 646 16518
imp 16519 89
imp 16520 119
imp 16513 16521
all 16522
all 16523
all 16524
spec 660 542 2822
spec 16525 394 16526
spec 16506 0 16527
spec 16502 1 16528
spec 16501 51 16529
mp 15761 16530 2822
mp 861 16531 2822
subst 1205 1 51 16532 5446
= 846 8563
imp 16534 89
all 16535
imp 16536 89
+ 8568 51
= 896 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16537 16543
imp 16544 89
= 695 8592
imp 16546 89
all 16547
imp 16548 89
+ 8597 127
= 903 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16549 16555
imp 16556 89
imp 8617 768
imp 16557 16558
* 51 903
s 16560
= 184 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 17
= 949 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
= 7 16561
imp 16575 89
all 16576
imp 16577 89
+ 16566 5
= 949 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16578 16584
imp 16585 89
imp 16586 119
imp 16574 16587
all 16588
= 184 9200
imp 16590 89
all 16591
imp 16592 89
+ 9205 17
= 956 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16593 16599
imp 16600 89
imp 9213 119
imp 16601 16602
all 16603
all 16604
= 3002 492
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 490 16610
imp 16611 89
= 3002 647
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 646 16617
imp 16618 89
imp 16619 119
imp 16612 16620
all 16621
all 16622
all 16623
spec 660 720 2822
spec 16624 549 16625
spec 16605 0 16626
spec 16589 5 16627
spec 16559 51 16628
mp 8576 16629 2822
mp 16545 16630 2822
subst 768 51 1 16533 16631
intro 16632
intro 16633
gen 16634
gen 16635
intro 16636
mp 16486 16487 16637
= 7 8796
imp 16639 89
all 16640
imp 16641 89
+ 8801 5
= 949 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
imp 16650 89
all 16651
spec 15792 17 15805
imp 9129 89
all 16654
spec 8703 127 8716
* 4373 3002
s 16657
= 947 16658
imp 16659 89
all 16660
imp 16661 89
* 1 16658
+ 16663 945
= 3101 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16662 16669
imp 16670 89
* 4373 949
s 16672
= 7 16673
imp 16674 89
all 16675
imp 16676 89
* 1 16673
+ 16678 5
= 956 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16677 16684
imp 16685 89
imp 16686 89
imp 16671 16687
imp 16688 89
imp 16689 89
imp 944 16690
imp 16691 89
imp 16692 89
imp 941 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
= 184 8811
imp 16701 89
all 16702
imp 16703 89
+ 8816 17
= 956 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16704 16710
imp 16711 89
= 695 9150
imp 16713 89
all 16714
imp 16715 89
+ 9155 127
= 3002 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
s 1787
+ 16725 1
* 4430 3101
s 16727
= 16726 16728
imp 16729 89
all 16730
imp 16731 89
* 1 16728
+ 16733 1787
= 3197 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16732 16739
imp 16740 89
* 4430 956
s 16742
= 7 16743
imp 16744 89
all 16745
imp 16746 89
* 1 16743
+ 16748 5
= 3002 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16747 16754
imp 16755 89
imp 16756 89
imp 16741 16757
imp 16758 89
imp 16759 89
imp 944 16760
imp 16761 89
imp 16762 89
imp 941 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 9178 16771
imp 16724 16772
imp 9148 16773
= 4476 903
imp 16775 89
all 16776
imp 16777 89
* 2470 3002
s 16779
= 184 16780
imp 16781 89
all 16782
imp 16783 89
* 1 16780
+ 16785 17
= 3101 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16784 16791
imp 16792 89
* 2470 949
s 16794
= 7 16795
imp 16796 89
all 16797
imp 16798 89
* 1 16795
+ 16800 5
= 956 16801
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 16799 16806
imp 16807 89
* 4489 3197
s 16809
= 947 16810
imp 16811 89
all 16812
imp 16813 89
* 1 16810
+ 16815 945
= 15944 16816
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 16814 16821
imp 16822 89
* 4489 3002
s 16824
= 7 16825
imp 16826 89
all 16827
imp 16828 89
* 1 16825
+ 16830 5
= 3101 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16829 16836
imp 16837 89
imp 16838 89
imp 16823 16839
imp 16840 89
imp 16841 89
imp 944 16842
imp 16843 89
imp 16844 89
imp 941 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16808 16853
imp 16793 16854
imp 16778 16855
all 16856
* 948 15944
s 16858
= 947 16859
imp 16860 89
all 16861
imp 16862 89
v n17
* 1 16859
+ 16865 945
= 16864 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16863 16871
imp 16872 89
* 948 3101
s 16874
= 7 16875
imp 16876 89
all 16877
imp 16878 89
* 1 16875
+ 16880 5
= 3197 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 16879 16886
imp 16887 89
imp 16888 89
imp 16873 16889
imp 16890 89
imp 16891 89
imp 944 16892
imp 16893 89
imp 16894 89
imp 941 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16101 16903
imp 15927 16904
imp 16086 16905
all 16906
all 16907
spec 16908 142 2822
spec 16857 5 16909
spec 16774 1 16910
mp 9102 16911 2822
mp 16712 16912 2822
mp 9129 16913 2822
= 142 127
= 394 142
= 945 1
= 929 1
= 4358 16673
imp 16919 89
all 16920
imp 16921 89
+ 16678 394
= 956 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16922 16928
imp 16929 89
= 184 16743
imp 16931 89
all 16932
imp 16933 89
+ 16748 17
= 3002 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16934 16940
imp 16941 89
imp 16756 119
imp 16942 16943
= 184 16825
imp 16945 89
all 16946
imp 16947 89
+ 16830 17
= 3101 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16948 16954
imp 16955 89
imp 16838 119
imp 16956 16957
all 16958
spec 15943 2078 15965
spec 16959 1 16960
spec 16944 142 16961
mp 16686 16962 2822
mp 16930 16963 2822
= 762 17
imp 16965 89
imp 760 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 389 16971
imp 16972 89
imp 11180 16973
imp 16974 89
imp 16975 1151
imp 4711 16976
all 16977
spec 843 5 2822
spec 16978 1 16979
spec 841 17 16980
mp 944 16981 2822
mp 941 16982 2822
subst 16918 1 142 16964 16983
= 70 929
= 695 16795
imp 16986 89
all 16987
imp 16988 89
+ 16800 127
= 956 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
= 592 16780
imp 16998 89
all 16999
imp 17000 89
+ 16785 142
= 3101 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17001 17007
imp 17008 89
* 2949 3101
s 17010
= 4358 17011
imp 17012 89
all 17013
imp 17014 89
* 1 17011
+ 17016 394
= 3197 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17015 17022
imp 17023 89
* 2949 956
s 17025
= 7 17026
imp 17027 89
all 17028
imp 17029 89
* 1 17026
+ 17031 5
= 3002 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17030 17037
imp 17038 89
imp 17039 2884
imp 17024 17040
* 3049 3197
s 17042
= 184 17043
imp 17044 89
all 17045
imp 17046 89
* 1 17043
+ 17048 17
= 15944 17049
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 17047 17054
imp 17055 89
* 3049 3002
s 17057
= 7 17058
imp 17059 89
all 17060
imp 17061 89
* 1 17058
+ 17063 5
= 3101 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17062 17069
imp 17070 89
imp 17071 119
imp 17056 17072
all 17073
= 3177 903
imp 17075 89
all 17076
imp 17077 89
= 3308 2949
imp 17079 89
all 17080
imp 17081 89
= 7715 5
imp 17083 89
all 17084
imp 17085 89
imp 17086 6616
imp 17082 17087
= 3334 17
imp 17089 89
all 17090
imp 17091 89
= 3334 5
imp 17093 89
all 17094
imp 17095 89
imp 123 17096
imp 17092 17097
all 17098
spec 140 542 2822
spec 17099 2078 17100
spec 17088 896 17101
mp 6608 17102 6638
mp 16778 17103 2822
mp 17078 2822 17104
spec 17074 127 17105
spec 17041 17 17106
mp 17009 17107 2822
mp 16997 17108 2822
refl 127
law 17110
subst 9466 127 17 17109 17111
subst 16985 17 127 17112 4277
subst 16917 1069 142 16984 17113
= 4418 16658
imp 17115 89
all 17116
imp 17117 89
+ 16663 542
= 3101 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17118 17124
imp 17125 89
= 4476 16728
imp 17127 89
all 17128
imp 17129 89
+ 16733 549
= 3197 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17130 17136
imp 17137 89
= 7 16728
imp 17139 89
all 17140
imp 17141 89
+ 16733 5
= 3197 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17142 17148
imp 17149 89
imp 17150 9331
imp 17138 17151
= 184 16810
imp 17153 89
all 17154
imp 17155 89
+ 16815 17
= 15944 17157
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
imp 17156 17162
imp 17163 89
= 7 16810
imp 17165 89
all 17166
imp 17167 89
+ 16815 5
= 15944 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17168 17174
imp 17175 89
imp 17176 119
imp 17164 17177
all 17178
* 313 15944
s 17180
= 184 17181
imp 17182 89
all 17183
imp 17184 89
* 1 17181
+ 17186 17
= 16864 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17185 17192
imp 17193 89
= 7 17181
imp 17195 89
all 17196
imp 17197 89
+ 17186 5
= 16864 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 17198 17204
imp 17205 89
imp 17206 119
imp 17194 17207
all 17208
all 17209
v n18
= 17211 492
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 490 17216
imp 17217 89
= 17211 647
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 646 17223
imp 17224 89
imp 17225 119
imp 17218 17226
all 17227
all 17228
all 17229
spec 660 3002 2822
spec 17230 956 17231
spec 17210 2078 17232
spec 17179 394 17233
spec 17152 8218 17234
mp 17126 17235 2822
mp 16671 17236 2822
subst 9331 8218 142 17114 17237
intro 17238
mp 16686 2822 2822
intro 17240
intro 17241
mp 16688 2822 17242
intro 17243
dne 17244
mp 16686 17239 17245
intro 17246
mp 16671 2822 2822
intro 17248
intro 17249
mp 16688 2822 17250
intro 17251
dne 17252
mp 16671 17247 17253
intro 17254
mp 16689 2822 2822
intro 17256
intro 17257
mp 16691 2822 17258
intro 17259
dne 17260
mp 16689 17255 17261
intro 17262
mp 944 2822 2822
intro 17264
intro 17265
mp 16691 2822 17266
intro 17267
dne 17268
mp 944 17263 17269
intro 17270
mp 16692 2822 2822
intro 17272
intro 17273
mp 16694 2822 17274
intro 17275
dne 17276
mp 16692 17271 17277
intro 17278
mp 941 2822 2822
intro 17280
intro 17281
mp 16694 2822 17282
intro 17283
dne 17284
mp 941 17279 17285
intro 17286
mp 16695 17287 2822
mp 16916 2822 17288
intro 17289
gen 17290
mp 16697 2822 17291
intro 17292
dne 17293
mp 16915 2822 17294
intro 17295
gen 17296
mp 16700 16914 17297
intro 17298
dne 17299
mp 6300 2822 17300
intro 17301
gen 17302
mp 16655 16656 17303
intro 17304
dne 17305
mp 37 2822 17306
intro 17307
gen 17308
mp 16652 16653 17309
intro 17310
dne 17311
intro 17312
intro 17313
gen 17314
gen 17315
intro 17316
intro 17317
gen 17318
mp 16481 16638 17319
mp 16378 16447 17320
intro 17321
intro 17322
intro 17323
intro 17324
intro 17325
gen 17326
gen 17327
gen 17328
gen 17329
gen 17330
gen 17331
gen 17332
mp 1013 16372 17333
intro 17334
= 161 1
= 161 1620
= 762 127
imp 17338 89
imp 760 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 389 17344
imp 17345 89
imp 11180 17346
imp 17347 89
= 162 127
imp 17349 89
imp 760 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 389 17355
imp 17356 89
imp 10751 17357
imp 17358 89
imp 2675 780
= 14726 142
imp 17361 89
imp 8828 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 10395 17367
imp 17368 89
imp 17360 17369
imp 17370 89
imp 2675 206
imp 8828 12692
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 10395 17377
imp 17378 89
imp 17372 17379
imp 17380 89
imp 17381 768
imp 17371 17382
imp 2901 781
= 12703 394
imp 17385 89
imp 3277 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 10424 17391
imp 17392 89
imp 17384 17393
imp 17394 89
imp 2901 206
= 11003 394
imp 17397 89
imp 3277 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 10424 17403
imp 17404 89
imp 17396 17405
imp 17406 89
imp 17407 119
imp 17395 17408
all 17409
= 787 542
imp 17411 89
imp 786 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 523 17417
imp 17418 89
imp 782 17419
imp 17420 89
= 800 542
imp 17422 89
imp 786 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 523 17428
imp 17429 89
imp 799 17430
imp 17431 89
imp 17432 119
imp 17421 17433
all 17434
all 17435
spec 816 17 2822
spec 17436 127 17437
spec 17410 5 17438
spec 17383 1 17439
mp 17359 17440 2822
+ 268 0
= 17442 17
imp 17443 89
imp 389 17444
imp 17445 89
imp 8828 12724
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 10395 17451
imp 17452 89
imp 2737 17453
imp 17454 89
imp 17341 17455
imp 17374 17395
all 17457
imp 10693 17421
all 17459
all 17460
spec 826 17 2822
spec 17461 127 17462
spec 17458 1 17463
spec 17456 0 17464
= 0 127
imp 17466 89
= 2 142
imp 17468 89
all 17469
imp 17470 89
spec 10358 127 10359
spec 112 127 2822
mp 17471 17472 17473
subst 206 0 127 2822 3780
mp 1713 2822 17475
intro 17476
mp 17467 17474 17477
mp 389 2822 17478
+ 761 0
= 17480 1
subst 9963 268 2246 5671 5252
+ 2246 0
add0 2246
law 17484
= 17480 8280
refl 17442
law 17487
subst 17486 268 2246 5671 17488
subst 17481 17483 2246 17485 17489
subst 17481 2246 268 17482 17490
subst 17481 268 17 2822 17491
mp 17443 17479 17492
intro 17493
mp 17446 17465 17494
mp 17348 17441 17495
subst 17337 5 1 17496 12468
subst 17336 268 17 2822 17497
mp 10030 2822 17498
intro 17499
* 0 17
= 17501 1
= 10928 1
= 10928 64
subst 9466 127 0 2822 17111
subst 17504 0 127 17505 14333
subst 17503 268 17 2822 17506
subst 14331 48 0 14330 14333
subst 17502 0 48 17508 10929
subst 17502 48 17 17507 17509
= 161 2552
subst 17511 127 0 2822 12468
subst 17336 10928 17 17510 17512
mp 10030 2822 17513
intro 17514
mp 2560 17500 17515
intro 17516
dne 17517
mp 10030 2822 17518
intro 17519
gen 17520
mp 271 2822 17521
intro 17522
dne 17523
intro 17524
intro 17525
gen 17526
gen 17527
gen 17528
mp 844 17335 17529
intro 17530
mp 782 2822 13046
spec 792 1 2822
mp 822 17533 2822
intro 17534
intro 17535
mp 795 17532 17536
intro 17537
intro 17538
gen 17539
gen 17540
gen 17541
gen 17542
mp 827 17531 17543
intro 17544
mp 523 10956 10366
mp 10759 2822 2822
intro 17547
intro 17548
mp 10761 2822 17549
intro 17550
dne 17551
mp 389 17552 17478
imp 6300 202
= 14726 542
imp 17555 89
imp 8828 17556
imp 17557 89
imp 16915 769
imp 17559 89
imp 17558 17560
imp 10987 17561
spec 11014 17 11073
spec 17562 1 17563
mp 10982 17564 2822
mp 10755 17565 2822
mp 6300 2822 2822
intro 17567
intro 17568
mp 17554 17566 17569
intro 17570
dne 17571
intro 17572
mp 10752 2822 2822
intro 17574
intro 17575
mp 10754 2822 17576
intro 17577
dne 17578
mp 10752 17573 17579
intro 17580
mp 10754 2822 9290
intro 17582
dne 17583
mp 760 17581 17584
intro 17585
mp 10755 17586 2822
mp 6300 2822 17587
intro 17588
gen 17589
mp 10757 17553 17590
intro 17591
dne 17592
intro 17593
mp 788 17594 11131
intro 17595
mp 786 17596 11139
intro 17597
mp 791 17598 2822
mp 37 2822 17599
intro 17600
gen 17601
mp 793 17546 17602
intro 17603
dne 17604
mp 119 2822 17605
intro 17606
mp 799 2822 2822
intro 17608
intro 17609
mp 810 2822 17610
intro 17611
dne 17612
mp 780 17613 2822
subst 1205 1 0 17614 5446
mp 797 2822 3748
intro 17616
dne 17617
mp 780 17618 2822
subst 768 0 1 17615 17619
mp 119 2822 17620
intro 17621
mp 1760 17607 17622
intro 17623
dne 17624
intro 17625
intro 17626
gen 17627
gen 17628
gen 17629
gen 17630
mp 817 17545 17631
intro 17632
= 394 208
imp 17634 89
all 17635
spec 367 142 2822
= 246 313
imp 17638 89
all 17639
imp 17640 89
= 246 591
imp 17642 89
all 17643
imp 17644 89
imp 6630 259
imp 17645 17646
spec 13029 183 13030
spec 17647 142 17648
spec 13033 17 13034
mp 8514 17650 10361
mp 17641 17649 17651
intro 11086
intro 17653
mp 755 2822 17654
intro 17655
dne 17656
mp 750 17652 17657
mp 10395 17637 17658
= 142 17
imp 767 89
imp 17660 17661
imp 17662 89
= 592 6
imp 17664 89
all 17665
imp 17666 89
* 208 142
+ 17668 127
= 17669 542
imp 17670 89
imp 17667 17671
imp 17672 89
* 208 17
+ 17674 5
= 17675 542
imp 17676 89
imp 188 17677
imp 17678 89
= 8 542
imp 17680 89
all 17681
imp 17682 89
imp 17683 4271
imp 8877 17684
spec 229 142 2822
spec 17685 17 17686
* 6 127
+ 17688 17
= 17689 549
+ 58 142
= 17691 549
imp 17692 393
imp 17690 17693
imp 13737 17694
= 592 313
imp 17696 89
all 17697
imp 17698 89
* 183 5
+ 17700 127
= 17701 720
+ 13080 394
= 17703 720
imp 17704 219
imp 17702 17705
imp 17699 17706
all 17707
= 4358 591
imp 17709 89
all 17710
imp 17711 89
+ 5015 142
= 17713 896
= 617 896
imp 17715 219
imp 17714 17716
imp 17712 17717
all 17718
all 17719
= 599 903
= 602 903
imp 17722 219
imp 17721 17723
imp 597 17724
all 17725
all 17726
all 17727
= 599 949
= 602 949
imp 17730 219
imp 17729 17731
imp 597 17732
all 17733
all 17734
all 17735
all 17736
spec 611 542 2822
spec 17737 1 17738
spec 17728 5 17739
spec 17720 127 17740
spec 17708 17 17741
spec 17695 142 17742
mp 188 17743 2822
mp 17676 17744 2822
mp 17670 17745 2822
mp 2986 17687 17746
= 4358 183
imp 17748 89
all 17749
imp 17750 89
+ 1912 142
= 17752 549
+ 58 17
= 17754 549
imp 17755 17683
imp 17753 17756
imp 17751 17757
= 4418 313
imp 17759 89
all 17760
imp 17761 89
+ 17700 394
= 17763 720
+ 13080 127
= 17765 720
imp 17766 219
imp 17764 17767
imp 17762 17768
all 17769
= 4476 591
imp 17771 89
all 17772
imp 17773 89
+ 5015 542
= 17775 896
imp 17776 17716
imp 17774 17777
all 17778
all 17779
spec 17728 127 17739
spec 17780 5 17781
spec 17770 142 17782
spec 17758 17 17783
mp 17667 17784 2822
mp 17670 17785 2822
mp 17676 17786 2822
mp 3432 17747 17787
mp 17660 2822 17788
+ 17668 5
= 17669 17790
= 11706 42
imp 17792 17660
= 5741 13
imp 17794 11008
all 17795
spec 46 127 2822
spec 17796 5 17797
spec 17793 17668 17798
= 17752 1
= 17689 17754
refl 142
law 17802
subst 10790 142 17 17788 17803
refl 17675
law 17805
subst 17801 17 142 17804 17806
= 1 17689
subst 17808 17675 542 2822 17806
subst 7743 17675 17790 17807 17809
subst 17800 542 17790 17810 2822
mp 17791 17799 17811
mp 767 17789 17812
intro 17813
intro 17814
mp 17676 2822 2822
intro 17816
intro 17817
mp 17678 2822 17818
intro 17819
dne 17820
mp 17676 17815 17821
intro 17822
mp 188 2822 2822
intro 17824
intro 17825
mp 17678 2822 17826
intro 17827
dne 17828
mp 188 17823 17829
intro 17830
+ 2246 17
= 17832 549
imp 17833 89
imp 6620 17834
imp 17835 89
subst 17836 394 208 2822 2822
mp 17679 17831 17837
intro 17838
mp 17670 2822 2822
intro 17840
intro 17841
mp 17672 2822 17842
intro 17843
dne 17844
mp 17670 17839 17845
intro 17846
mp 17667 2822 2822
intro 17848
intro 17849
mp 17672 2822 17850
intro 17851
dne 17852
mp 17667 17847 17853
intro 17854
+ 5493 142
= 17856 549
imp 17857 89
imp 8871 17858
imp 17859 89
subst 17860 394 208 2822 2822
mp 17673 17855 17861
mp 17663 2822 17862
intro 17863
gen 17864
mp 17636 17659 17865
intro 17866
dne 17867
intro 17868
intro 17869
gen 17870
gen 17871
gen 17872
gen 17873
gen 17874
gen 17875
mp 779 17633 17876
intro 17877
imp 393 298
imp 259 17879
all 17880
+ 394 17
+ 17882 1
= 17883 5
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 17881 17888
imp 17889 89
imp 17890 89
imp 259 17891
imp 17892 89
imp 17893 89
all 17894
+ 542 127
+ 17896 1
= 17897 5
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
imp 301 17902
imp 17903 89
imp 17904 89
imp 259 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
spec 311 128 2822
spec 17910 5 17911
imp 2021 355
imp 2199 17913
all 17914
all 17915
imp 17916 89
imp 2269 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 729 680
imp 713 17926
all 17927
all 17928
imp 17929 89
all 17930
imp 2883 298
imp 259 17932
all 17933
imp 2021 680
imp 2199 17935
all 17936
all 17937
imp 17938 89
all 17939
imp 17940 89
imp 8877 17941
imp 17934 17942
imp 259 17943
imp 7495 680
imp 541 17945
all 17946
all 17947
imp 17948 89
all 17949
imp 17950 89
imp 3272 17951
imp 301 17952
imp 259 17953
all 17954
= 949 551
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 548 17960
imp 17961 89
imp 17962 680
imp 541 17963
all 17964
all 17965
imp 17966 89
all 17967
imp 17968 89
imp 6616 17969
imp 301 17970
imp 259 17971
all 17972
all 17973
spec 693 142 2822
spec 17974 127 17975
spec 17955 17 17976
spec 17944 1 17977
mp 259 17978 2822
mp 17881 17979 2822
= 2518 17882
imp 17981 89
all 17982
imp 17983 89
= 2669 17896
imp 17985 89
all 17986
imp 17987 89
imp 17901 8877
imp 17988 17989
imp 123 3272
imp 3181 17991
all 17992
spec 140 142 2822
spec 17993 5815 17994
spec 17990 1 17995
= 5815 5815
spec 17982 5 2822
refl 5815
law 17999
mp 17997 17998 18000
intro 18001
mp 17984 17996 18002
mp 17887 18003 2822
mp 2879 17980 18004
= 4358 2373
imp 18006 89
all 18007
imp 18008 89
+ 2378 394
= 17 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18009 18015
imp 18016 89
imp 7495 355
imp 2368 18018
all 18019
all 18020
imp 18021 89
imp 18017 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
s 14579
= 592 18031
imp 18032 89
all 18033
imp 18034 89
* 1 18031
+ 18036 142
= 5 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18035 18042
imp 18043 89
= 142 1034
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 1032 18049
imp 18050 89
= 127 1034
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 1032 18056
imp 18057 89
imp 18051 18058
imp 2199 18059
all 18060
all 18061
imp 18062 89
imp 18044 18063
imp 18064 89
imp 18065 89
all 18066
imp 2883 446
imp 259 18068
all 18069
imp 17683 527
imp 259 18071
all 18072
* 2078 142
s 18074
= 184 18075
imp 18076 89
all 18077
imp 18078 89
* 1 18075
+ 18080 17
= 5 18081
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 18079 18086
imp 18087 89
= 394 551
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 548 18093
imp 18094 89
imp 18095 565
imp 2368 18096
all 18097
all 18098
imp 18099 89
imp 18088 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 294 18105
imp 18073 18106
imp 523 18107
imp 294 398
imp 259 18109
all 18110
= 5 6746
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 6745 18116
imp 18117 89
= 542 722
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 719 18123
imp 18124 89
= 127 722
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 719 18130
imp 18131 89
imp 18125 18132
imp 541 18133
all 18134
all 18135
imp 18136 89
imp 18118 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 393 18142
imp 18111 18143
imp 389 18144
all 18145
spec 581 1 2822
spec 580 5 18147
spec 18146 127 18148
spec 18108 17 18149
mp 255 18150 2822
mp 18070 18151 2822
= 17897 17
imp 18153 89
all 18154
imp 18155 89
= 128 17896
imp 18157 89
all 18158
imp 18159 89
+ 549 142
= 143 18161
imp 18162 89
all 18163
imp 18164 89
+ 18161 1
= 18166 5
imp 18167 89
all 18168
imp 18169 89
imp 18170 665
imp 18165 18171
spec 14284 17882 14285
spec 18172 5 18173
+ 17 394
= 18175 17882
spec 18158 394 2822
spec 5763 394 5764
mp 18176 18177 18178
intro 18179
mp 18160 18174 18180
mp 18156 18181 2822
mp 132 18152 18182
= 4418 2472
imp 18184 89
all 18185
imp 18186 89
+ 2477 542
= 17 18188
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 18187 18193
imp 18194 89
imp 7518 355
imp 2466 18196
all 18197
all 18198
imp 18199 89
imp 18195 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
spec 18206 1 2822
imp 2021 18058
imp 2199 18210
all 18211
all 18212
imp 18213 89
imp 18044 18214
imp 18215 89
spec 18025 17 2822
mp 18044 2822 2822
= 394 1061
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 1060 18223
imp 18224 89
= 142 1061
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 1060 18230
imp 18231 89
imp 18225 18232
imp 6612 18233
= 394 722
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 719 18239
imp 18240 89
imp 18125 18241
imp 2466 18242
all 18243
spec 18244 5 2822
spec 18234 1 18245
mp 2199 18246 2822
imp 8698 18225
imp 6612 18248
imp 7518 18125
imp 2466 18250
all 18251
spec 18252 5 2822
spec 18249 1 18253
mp 2199 18254 2822
mp 2021 18255 2822
mp 18051 18247 18256
intro 18257
intro 18258
gen 18259
gen 18260
mp 18213 18218 18261
intro 18262
mp 18216 18217 18263
intro 18264
mp 18027 18209 18265
intro 18266
intro 18267
mp 18062 2822 2822
intro 18269
intro 18270
mp 18064 2822 18271
intro 18272
dne 18273
mp 18062 18268 18274
intro 18275
intro 18218
intro 18277
mp 18064 2822 18278
intro 18279
dne 18280
mp 18044 18276 18281
intro 18282
mp 18065 18283 2822
mp 18208 2822 18284
intro 18285
gen 18286
mp 18067 18183 18287
intro 18288
dne 18289
mp 18030 2822 18290
intro 18291
gen 18292
mp 17931 18005 18293
intro 18294
dne 18295
intro 18296
mp 17887 2822 2822
intro 18298
intro 18299
mp 17889 2822 18300
intro 18301
dne 18302
mp 17887 18297 18303
intro 18304
mp 17881 2822 2822
intro 18306
intro 18307
mp 17889 2822 18308
intro 18309
dne 18310
mp 17881 18305 18311
intro 18312
mp 17890 2822 2822
intro 18314
intro 18315
mp 17892 2822 18316
intro 18317
dne 18318
mp 17890 18313 18319
intro 18320
mp 259 2822 2822
intro 18322
intro 18323
mp 17892 2822 18324
intro 18325
dne 18326
mp 259 18321 18327
intro 18328
mp 17893 18329 2822
mp 17925 2822 18330
intro 18331
gen 18332
mp 17895 17912 18333
intro 18334
dne 18335
gen 18336
gen 18337
gen 18338
gen 18339
mp 746 17878 18340
intro 18341
imp 729 18058
imp 1097 18343
all 18344
all 18345
imp 18346 89
all 18347
imp 18348 89
imp 294 18349
all 18350
spec 18350 5 2822
mp 10236 18352 10254
intro 18353
imp 15741 18343
all 18355
all 18356
imp 18357 89
all 18358
imp 18359 89
imp 453 18360
imp 18350 18361
all 18362
imp 1970 681
all 18364
all 18365
imp 18366 89
all 18367
imp 18368 89
imp 8326 18369
ind 18350
= 0 348
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 337 18376
imp 18377 89
imp 1041 18378
imp 1970 18379
all 18380
all 18381
spec 18367 0 2822
mp 18382 18383 8344
intro 18384
intro 18385
mp 18370 18371 18386
mp 294 2822 2822
= 184 593
imp 18389 89
all 18390
imp 18391 89
imp 2021 565
imp 18392 18393
all 18394
all 18395
imp 18396 89
all 18397
imp 18398 89
imp 1068 89
all 18400
imp 729 89
all 18402
imp 18403 89
= 896 348
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
imp 337 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
all 18414
spec 365 394 2822
spec 18415 142 18416
spec 18404 5 18417
imp 7495 18132
imp 2082 18419
all 18420
all 18421
imp 18422 89
all 18423
imp 18424 89
= 184 16392
imp 18426 89
all 18427
imp 18428 89
+ 16397 17
= 5 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18429 18435
imp 18436 89
imp 18241 18132
imp 713 18438
all 18439
all 18440
imp 18441 89
imp 18437 18442
imp 18443 89
imp 18444 89
all 18445
imp 2883 1777
imp 259 18447
all 18448
= 184 16424
imp 18450 89
all 18451
imp 18452 89
+ 16429 17
= 5 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18453 18459
imp 18460 89
= 542 2014
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 2012 18466
imp 18467 89
= 127 2014
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 2012 18473
imp 18474 89
imp 18468 18475
imp 2199 18476
all 18477
all 18478
imp 18479 89
imp 18461 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 2883 18485
imp 18449 18486
imp 10395 18487
imp 294 2980
imp 259 18489
all 18490
= 5 7988
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 7987 18496
imp 18497 89
= 549 7488
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 7486 18503
imp 18504 89
= 127 7488
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
imp 7486 18510
imp 18511 89
imp 18505 18512
imp 541 18513
all 18514
all 18515
imp 18516 89
imp 18498 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 17683 18522
imp 18491 18523
imp 10424 18524
all 18525
= 720 551
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 548 18531
imp 18532 89
imp 18533 565
imp 541 18534
all 18535
all 18536
imp 18537 89
imp 537 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 294 18543
imp 530 18544
imp 523 18545
all 18546
all 18547
spec 581 5 2822
spec 18548 127 18549
spec 18526 17 18550
spec 18488 1 18551
mp 389 18552 2822
= 8 549
imp 18554 89
all 18555
imp 18556 89
imp 18557 1777
imp 259 18558
spec 18559 1 2822
mp 259 18560 2822
imp 2879 123
imp 10330 18562
spec 140 1 2822
spec 139 127 18564
spec 18563 394 18565
mp 393 18566 2822
mp 16202 18567 2822
mp 17683 18561 18568
intro 18569
intro 18570
gen 18571
mp 401 18553 18572
= 3177 142
imp 18574 89
all 18575
imp 18576 89
imp 6616 123
imp 7635 18578
spec 139 542 18564
spec 18579 127 18580
= 8 720
imp 18582 89
all 18583
imp 18584 89
imp 8450 18585
= 8 896
imp 18587 89
all 18588
imp 18589 89
imp 2021 18590
all 18591
= 8 903
imp 18593 89
all 18594
imp 18595 89
imp 7976 18596
all 18597
all 18598
spec 586 542 2822
spec 18599 394 18600
spec 18592 17 18601
spec 18586 1 18602
mp 1068 18603 2822
mp 18557 18581 18604
mp 18577 18605 2822
mp 393 18573 18606
imp 7518 18475
imp 5503 18608
all 18609
all 18610
imp 18611 89
all 18612
imp 18613 89
spec 18612 1 2822
= 5 394
imp 18616 89
= 695 549
imp 18618 89
all 18619
imp 18620 89
= 542 8074
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
imp 8073 18626
imp 18627 89
= 142 8074
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
imp 8073 18633
imp 18634 89
imp 18628 18635
imp 18621 18636
= 394 7488
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 7486 18642
imp 18643 89
imp 18505 18644
imp 2368 18645
all 18646
spec 18647 5 2822
spec 18637 1 18648
mp 713 18649 2822
imp 8647 18628
imp 18621 18651
imp 7542 18505
imp 2368 18653
all 18654
spec 18655 5 2822
spec 18652 1 18656
mp 713 18657 2822
mp 7495 18658 2822
mp 18241 18650 18659
intro 18660
spec 7637 394 7638
spec 7644 394 7645
mp 2082 18663 2822
mp 10335 18662 18664
mp 18617 18665 2822
mp 713 18661 18666
mp 18132 2822 18667
intro 18668
= 184 8723
imp 18670 89
all 18671
imp 18672 89
+ 8728 17
= 142 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18673 18679
imp 18680 89
subst 1399 5 394 2822 3613
* 2470 720
s 18683
= 7 18684
imp 18685 89
all 18686
imp 18687 89
* 1 18684
+ 18689 5
= 142 18690
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
imp 18688 18695
imp 18696 89
= 592 15808
imp 18698 89
all 18699
imp 18700 89
+ 15813 142
= 903 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 18701 18707
imp 18708 89
= 4358 16004
imp 18710 89
all 18711
imp 18712 89
+ 16009 394
= 949 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 18713 18719
imp 18720 89
imp 16017 2884
imp 18721 18722
spec 16269 127 16307
spec 18723 1 18724
mp 18709 18725 2822
mp 15821 18726 2822
subst 18697 127 1 18727 2822
intro 18728
= 184 8830
imp 18730 89
all 18731
imp 18732 89
+ 8835 17
= 949 18734
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 18733 18739
imp 18740 89
subst 8899 394 5 18682 9360
subst 18741 5 394 18742 2822
mp 15821 18729 18743
subst 18681 394 5 18682 18744
mp 18132 2822 18745
intro 18746
mp 18617 18669 18747
intro 18748
dne 18749
intro 18750
intro 18751
gen 18752
gen 18753
mp 18422 18615 18754
intro 18755
intro 18756
mp 18441 2822 2822
intro 18758
intro 18759
mp 18443 2822 18760
intro 18761
dne 18762
mp 18441 18757 18763
intro 18764
mp 18437 2822 2822
intro 18766
intro 18767
mp 18443 2822 18768
intro 18769
dne 18770
mp 18437 18765 18771
intro 18772
mp 18444 18773 2822
mp 18614 2822 18774
intro 18775
gen 18776
mp 18446 18607 18777
intro 18778
dne 18779
mp 18425 2822 18780
intro 18781
gen 18782
mp 18401 18418 18783
intro 18784
dne 18785
mp 18399 2822 18786
intro 18787
gen 18788
mp 18348 18388 18789
intro 18790
dne 18791
intro 18792
imp 201 123
imp 15024 18794
spec 139 208 18564
spec 18795 17 18796
spec 117 1 2822
mp 117 18797 18798
mp 453 18799 2822
mp 294 18793 18800
intro 18801
intro 18802
gen 18803
mp 18363 18387 18804
mp 18351 18354 18805
intro 18806
intro 18807
intro 18808
gen 18809
gen 18810
gen 18811
gen 18812
mp 694 18342 18813
intro 18814
+ 500 5
= 18816 394
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 646 18821
imp 18822 89
+ 500 17
= 18824 394
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
imp 490 18829
imp 18830 89
= 695 16392
imp 18832 89
all 18833
imp 18834 89
* 16392 1
+ 18836 127
= 18837 542
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
imp 18835 18842
imp 18843 89
+ 18836 5
= 18845 542
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 16396 18850
imp 18851 89
imp 18852 768
imp 18844 18853
* 16424 1
+ 18855 17
= 18856 549
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 18453 18861
imp 18862 89
+ 18855 5
= 18864 549
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
imp 16428 18869
imp 18870 89
imp 18871 119
imp 18863 18872
all 18873
= 617 720
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 616 18879
imp 18880 89
= 319 720
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 317 18886
imp 18887 89
imp 18888 119
imp 18881 18889
all 18890
all 18891
spec 636 142 2822
spec 18892 332 18893
spec 18874 5 18894
spec 18854 1 18895
imp 16405 18852
* 544 1
+ 18898 5
= 18899 549
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 548 18904
imp 18905 89
imp 558 18906
all 18907
= 720 348
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 337 18913
imp 18914 89
= 339 720
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 337 18920
imp 18921 89
imp 18915 18922
all 18923
all 18924
spec 641 142 2822
spec 18925 127 18926
spec 18908 17 18927
spec 18897 5 18928
mp 499 18929 2822
mp 18831 18896 18930
spec 18897 1 18928
mp 654 18932 2822
mp 18823 18931 18933
intro 18934
intro 18935
gen 18936
gen 18937
gen 18938
gen 18939
gen 18940
mp 661 18815 18941
intro 18942
mp 337 2822 2822
intro 18944
intro 18945
mp 354 2822 18946
intro 18947
dne 18948
mp 337 2822 18949
mp 352 2822 2822
intro 18951
intro 18952
mp 354 2822 18953
intro 18954
dne 18955
spec 18826 1 2822
* 458 5
+ 18958 17
= 18959 1
subst 10790 142 348 2822 17803
= 18959 42
= 500 491
spec 66 333 2822
spec 18963 1 18964
refl 339
law 18966
subst 18962 338 347 18965 18967
subst 18960 348 142 18961 18968
mp 340 18957 18969
intro 18970
mp 18828 2822 18971
intro 18972
gen 18973
mp 351 18956 18974
intro 18975
dne 18976
mp 343 18950 18977
intro 18978
intro 18979
gen 18980
gen 18981
gen 18982
gen 18983
mp 642 18943 18984
intro 18985
imp 603 89
all 18987
+ 598 17
= 599 18989
= 11706 5762
imp 18991 16915
spec 17796 17 17797
spec 18992 598 18993
+ 6424 142
= 18995 1
* 593 1
+ 18997 127
+ 6424 127
= 18998 18999
= 695 593
imp 19001 89
all 19002
imp 19003 89
+ 2219 127
= 19005 542
+ 18997 142
= 19007 542
imp 19008 219
imp 19006 19009
imp 16211 19010
= 4358 2470
imp 19012 89
all 19013
imp 19014 89
+ 2372 142
= 19016 549
* 2078 1
+ 19018 394
= 19019 549
imp 19020 219
imp 19017 19021
imp 19015 19022
all 19023
= 4418 2949
imp 19025 89
all 19026
imp 19027 89
+ 2471 394
= 19029 720
* 2470 1
+ 19031 17
= 19032 720
imp 19033 219
imp 19030 19034
imp 19028 19035
all 19036
all 19037
= 592 3049
imp 19039 89
all 19040
imp 19041 89
+ 2950 127
= 19043 896
* 2949 1
+ 19045 17
= 19046 896
imp 19047 219
imp 19044 19048
imp 19042 19049
all 19050
all 19051
all 19052
all 17728
spec 611 394 2822
spec 19054 142 19055
spec 19053 17 19056
spec 19038 127 19057
spec 19024 1 19058
spec 19011 5 19059
mp 19004 19060 2822
mp 603 19061 2822
mp 600 19062 2822
mp 123 13219 19063
= 4358 2078
imp 19065 89
all 19066
imp 19067 89
= 18995 542
= 18998 542
imp 19070 294
imp 19069 19071
imp 19068 19072
= 4418 2470
imp 19074 89
all 19075
imp 19076 89
+ 2372 394
= 19078 549
+ 19018 142
= 19080 549
imp 19081 219
imp 19079 19082
imp 19077 19083
all 19084
= 4476 2949
imp 19086 89
all 19087
imp 19088 89
+ 2471 542
= 19090 720
imp 19091 19034
imp 19089 19092
all 19093
all 19094
spec 19053 127 19056
spec 19095 17 19096
spec 19085 5 19097
spec 19073 1 19098
mp 597 19099 2822
mp 600 19100 2822
mp 603 19101 2822
mp 219 19064 19102
subst 1399 5 1 19103 3613
subst 1205 1 5 19104 5446
refl 18989
law 19106
subst 19000 5 1 19105 19107
= 1 19005
refl 602
law 19110
subst 19109 602 394 2822 19111
subst 9331 602 18989 19108 19112
subst 18996 394 18989 19113 2822
mp 18990 18994 19114
mp 6300 2822 19115
intro 19116
gen 19117
mp 18988 2822 19118
intro 19119
dne 19120
mp 37 2822 19121
intro 19122
gen 19123
mp 620 2822 19124
intro 19125
dne 19126
intro 19127
mp 628 2822 2822
intro 19129
intro 19130
mp 630 2822 19131
intro 19132
dne 19133
mp 628 19128 19134
intro 19135
mp 317 2822 2822
intro 19137
intro 19138
mp 630 2822 19139
intro 19140
dne 19141
mp 317 19136 19142
intro 19143
mp 631 19144 2822
intro 19145
mp 621 2822 2822
intro 19147
intro 19148
mp 623 2822 19149
intro 19150
dne 19151
mp 621 19146 19152
intro 19153
intro 13119
intro 19155
mp 623 2822 19156
intro 19157
dne 19158
mp 616 19154 19159
intro 19160
mp 624 19161 2822
intro 19162
intro 19163
gen 19164
gen 19165
gen 19166
gen 19167
mp 637 18986 19168
intro 19169
s 18995
+ 19171 1
= 19172 18995
imp 19173 89
all 19174
imp 19175 89
spec 196 599 2822
+ 19005 1
= 19178 18995
imp 19179 89
all 19180
imp 19181 89
= 19172 19005
imp 19183 89
all 19184
imp 19185 89
+ 6791 394
s 19187
+ 19188 1
+ 13646 142
= 19189 19190
imp 19191 89
all 19192
imp 19193 89
+ 19190 1
= 19195 5
imp 19196 89
all 19197
imp 19198 89
= 19189 5
imp 19200 89
all 19201
imp 19202 89
imp 19199 19203
imp 19194 19204
* 2470 142
+ 19206 542
s 19207
+ 19208 1
= 19209 17
imp 19210 89
all 19211
imp 19212 89
= 19209 5
imp 19214 89
all 19215
imp 19216 89
imp 123 19217
imp 19213 19218
all 19219
s 599
spec 140 19221 2822
spec 19220 602 19222
spec 19205 599 19223
+ 6424 593
+ 19225 1
= 19226 19005
imp 19227 89
all 19228
imp 19229 89
= 19172 19225
imp 19231 89
all 19232
imp 19233 89
+ 6791 2078
= 19189 19235
imp 19236 89
all 19237
imp 19238 89
+ 19235 1
= 19240 5
imp 19241 89
all 19242
imp 19243 89
imp 19244 19203
imp 19239 19245
+ 598 591
spec 19220 19247 19222
spec 19246 602 19248
+ 6424 591
+ 19250 1
= 19251 19225
imp 19252 89
all 19253
imp 19254 89
= 19172 19250
imp 19256 89
all 19257
imp 19258 89
+ 6791 593
= 19189 19260
imp 19261 89
all 19262
imp 19263 89
+ 19260 1
= 19265 5
imp 19266 89
all 19267
imp 19268 89
imp 19269 19203
imp 19264 19270
+ 598 313
spec 19220 19272 19222
spec 19271 19247 19273
= 19221 19272
= 19171 1
imp 19276 19203
spec 125 19221 2822
spec 19277 19272 19278
= 1 19250
addS 598 127
law 19281
refl 19272
law 19283
subst 19280 19272 19221 19282 19284
mp 19275 19279 19285
mp 19259 19274 19286
= 13634 6424
imp 19288 89
all 19289
imp 19290 89
+ 6791 1
= 19292 6791
imp 19293 89
all 19294
imp 19295 89
+ 6791 5
= 19265 19297
imp 19298 89
all 19299
imp 19300 89
imp 8871 19301
imp 19296 19302
+ 19206 1
= 19304 19206
imp 19305 89
all 19306
imp 19307 89
+ 19206 17
+ 19309 1
+ 19206 5
= 19310 19311
imp 19312 89
all 19313
imp 19314 89
imp 123 19315
imp 19308 19316
all 19317
+ 7804 1
= 19319 127
imp 19320 89
all 19321
imp 19322 89
+ 7804 17
+ 19324 1
= 19325 150
imp 19326 89
all 19327
imp 19328 89
imp 123 19329
imp 19323 19330
all 19331
all 19332
spec 159 598 2822
spec 19333 598 19334
spec 19318 313 19335
spec 19303 591 19336
spec 107 598 2822
mp 19291 19337 19338
mp 597 19339 2822
mp 19255 19287 19340
mp 19234 19249 19341
+ 2219 1
= 19343 19005
imp 19344 89
all 19345
imp 19346 89
= 19226 2219
imp 19348 89
all 19349
imp 19350 89
= 19240 13646
imp 19352 89
all 19353
imp 19354 89
= 13647 5
imp 19356 89
all 19357
imp 19358 89
imp 19359 19244
imp 19355 19360
+ 19206 2470
+ 19362 1
= 19363 17
imp 19364 89
all 19365
imp 19366 89
= 19363 5
imp 19368 89
all 19369
imp 19370 89
imp 123 19371
imp 19367 19372
all 19373
spec 140 19247 2822
spec 19374 601 19375
spec 19361 602 19376
* 593 183
+ 19378 1
= 19379 2219
imp 19380 89
all 19381
imp 19382 89
= 19226 19378
imp 19384 89
all 19385
imp 19386 89
* 2078 313
= 19240 19388
imp 19389 89
all 19390
imp 19391 89
+ 19388 1
= 19393 5
imp 19394 89
all 19395
imp 19396 89
imp 19397 19244
imp 19392 19398
* 591 6
spec 19374 19400 19375
spec 19399 601 19401
= 19247 19400
= 19225 1
imp 19404 19244
spec 125 19247 2822
spec 19405 19400 19406
= 1 19378
mulS 591 5
law 19409
refl 19400
law 19411
subst 19408 19400 19247 19410 19412
mp 19403 19407 19413
mp 19387 19402 19414
= 19393 2372
imp 19416 89
all 19417
imp 19418 89
imp 6620 19419
imp 6790 19420
= 4476 2470
imp 19422 89
all 19423
imp 19424 89
= 14873 2471
imp 19426 89
all 19427
imp 19428 89
imp 123 19429
imp 19425 19430
all 19431
= 7715 127
imp 19433 89
all 19434
imp 19435 89
* 2949 17
+ 19437 1
= 19438 163
imp 19439 89
all 19440
imp 19441 89
imp 123 19442
imp 19436 19443
all 19444
all 19445
spec 172 591 2822
spec 19446 591 19447
spec 19432 6 19448
spec 19421 1 19449
mp 6786 19450 6824
mp 201 19451 2822
mp 19383 19415 19452
mp 19351 19377 19453
= 602 602
spec 19345 17 2822
mp 19455 19456 19111
intro 19457
mp 19347 19454 19458
mp 19230 19342 19459
mp 19186 19224 19460
= 602 599
= 19005 1
imp 19463 19199
spec 125 602 2822
spec 19464 599 19465
= 1 18995
refl 599
law 19468
subst 19467 599 394 2822 19469
subst 19463 394 599 19470 2822
mp 19462 19466 19471
mp 19182 19461 19472
mp 19176 19177 19473
intro 19474
mp 201 19475 15609
intro 19476
dne 19477
intro 19478
intro 19479
intro 19480
gen 19481
gen 19482
gen 19483
gen 19484
gen 19485
gen 19486
mp 612 19170 19487
intro 19488
mp 219 14214 12805
imp 768 136
spec 125 5 2822
spec 19491 1 19492
subst 1205 1 5 2822 5446
mp 119 19493 19494
mp 123 2822 19495
intro 19496
mp 1321 19490 19497
intro 19498
gen 19499
gen 19500
mp 590 19489 19501
intro 19502
+ 5 347
= 19504 142
spec 10328 347 2822
* 5 458
+ 17 19507
= 19508 1
spec 10849 347 10850
subst 19509 348 142 18961 19510
mp 19505 19506 19511
intro 19512
mp 10330 2822 19513
intro 19514
gen 19515
mp 351 18956 19516
intro 19517
dne 19518
intro 19519
gen 19520
gen 19521
gen 19522
gen 19523
mp 587 19503 19524
intro 19525
* 1913 1
* 16392 17
s 19528
= 19527 19529
imp 19530 89
all 19531
imp 19532 89
imp 786 19533
all 19534
imp 19535 89
all 19536
imp 219 398
imp 259 19538
all 19539
* 8452 1
* 878 17
s 19542
= 19541 19543
imp 19544 89
all 19545
imp 19546 89
imp 453 19547
all 19548
imp 19549 89
all 19550
imp 19551 89
imp 19540 19552
imp 389 19553
spec 472 17 2822
spec 19554 5 19555
mp 523 19556 2822
mp 530 19557 2822
+ 16397 127
= 5 19559
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 18835 19564
imp 19565 89
imp 729 18132
imp 713 19567
all 19568
all 19569
imp 19570 89
imp 19566 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
s 18958
* 457 394
+ 19578 17
* 19577 19579
+ 394 19580
= 19581 492
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 490 19586
imp 19587 89
* 16424 127
s 19589
* 16423 549
+ 19591 142
* 19590 19592
+ 549 19593
= 19594 551
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 548 19599
imp 19600 89
imp 558 19601
imp 541 19602
all 19603
all 19604
imp 19605 89
imp 19588 19606
imp 19607 89
s 338
* 332 142
+ 19610 5
* 19609 19611
+ 142 19612
spec 19574 19613 2822
= 25 457
imp 19615 89
all 19616
imp 19617 89
spec 13742 332 13743
= 143 457
imp 19620 89
all 19621
imp 19622 89
imp 2879 136
imp 3432 19624
imp 123 665
imp 2503 19626
all 19627
spec 140 5 2822
spec 19628 127 19629
spec 19625 332 19630
mp 2875 19631 2822
+ 862 1
= 19633 457
imp 19634 89
all 19635
imp 19636 89
= 143 862
imp 19638 89
all 19639
imp 19640 89
= 2518 1014
imp 19642 89
all 19643
imp 19644 89
+ 1014 1
= 19646 5
imp 19647 89
all 19648
imp 19649 89
imp 19650 2879
imp 19645 19651
spec 8880 6918 8881
spec 19652 332 19653
= 127 6918
spec 12676 6918 12677
= 1 862
spec 56 127 2822
refl 6918
law 19659
subst 19657 6918 127 19658 19660
mp 19655 19656 19661
mp 19641 19654 19662
= 19646 598
imp 19664 89
all 19665
imp 19666 89
imp 2879 19667
imp 17645 19668
= 246 593
imp 19670 89
all 19671
imp 19672 89
+ 6510 1
= 19674 2219
imp 19675 89
all 19676
imp 19677 89
imp 123 19678
imp 19673 19679
all 19680
= 19674 163
imp 19682 89
all 19683
imp 19684 89
imp 123 19685
imp 523 19686
all 19687
all 19688
spec 172 51 2822
spec 19689 183 19690
spec 19681 127 19691
spec 19669 127 19692
spec 250 17 2822
mp 17641 19693 19694
spec 107 127 2822
mp 13990 19695 19696
mp 19637 19663 19697
mp 19623 19632 19698
mp 19618 19619 19699
mp 490 2822 19700
* 1 19611
+ 19702 142
* 19703 333
+ 19704 5
= 19613 19705
spec 19583 19703 2822
s 500
* 19708 19579
+ 394 19709
* 1 19579
+ 19711 394
* 19712 458
+ 19713 17
= 19710 19714
s 18836
* 16391 542
+ 19717 5
* 19716 19718
+ 542 19719
* 1 19718
+ 19721 542
* 19722 16392
+ 19723 5
= 19720 19724
all 19725
s 18855
* 16423 17
+ 19728 5
* 19727 19729
+ 17 19730
* 1 19729
+ 19732 17
* 19733 16424
+ 19734 5
= 19731 19735
all 19736
all 19737
spec 485 332 2822
spec 19738 142 19739
spec 19726 5 19740
spec 19715 1 19741
mp 19706 19707 19742
intro 19743
mp 19585 19701 19744
intro 19745
mp 19588 2822 19746
= 18898 19593
imp 19748 89
all 19749
imp 19750 89
* 914 1
= 19752 5
imp 19753 89
all 19754
imp 19755 89
+ 720 5
= 19757 7988
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
imp 7987 19762
imp 19763 89
imp 19756 19764
imp 7995 19765
+ 19717 127
* 19529 19767
= 184 7997
imp 19769 89
all 19770
imp 19771 89
+ 8002 17
= 896 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19772 19778
imp 19779 89
* 7997 1
= 19781 5
imp 19782 89
all 19783
imp 19784 89
+ 896 5
= 19786 19773
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 19772 19791
imp 19792 89
imp 19785 19793
imp 19780 19794
all 19795
* 898 1
= 19797 5
imp 19798 89
all 19799
imp 19800 89
+ 903 5
= 19802 905
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 902 19807
imp 19808 89
imp 19801 19809
imp 912 19810
all 19811
all 19812
+ 949 5
= 19814 492
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 490 19819
imp 19820 89
imp 504 19821
imp 16513 19822
all 19823
all 19824
all 19825
spec 518 542 2822
spec 19826 394 19827
spec 19813 5 19828
spec 19796 1 19829
spec 19766 19768 19830
mp 558 19831 2822
= 18898 19590
imp 19833 89
all 19834
imp 19835 89
* 2078 549
s 19837
* 19838 142
s 19839
= 19752 19840
imp 19841 89
all 19842
imp 19843 89
* 19840 5
= 19752 19845
imp 19846 89
all 19847
imp 19848 89
imp 19844 19849
= 19781 17
imp 19851 89
all 19852
imp 19853 89
= 19781 69
imp 19855 89
all 19856
imp 19857 89
imp 19854 19858
all 19859
spec 279 1913 2822
spec 19860 19529 19861
spec 19850 19767 19862
* 8411 1
= 19864 19840
imp 19865 89
all 19866
imp 19867 89
imp 8828 19868
spec 19869 5 2822
mp 541 19870 2822
mp 19836 19863 19871
mp 19751 19832 19872
intro 19873
intro 19874
gen 19875
gen 19876
mp 19605 19747 19877
intro 19878
mp 19608 19614 19879
intro 19880
mp 19576 2822 19881
intro 19882
gen 19883
mp 19537 19558 19884
intro 19885
dne 19886
intro 19887
intro 19888
intro 19889
gen 19890
gen 19891
gen 19892
gen 19893
mp 582 19526 19894
intro 19895
mp 490 2822 2822
intro 19897
intro 19898
mp 498 2822 19899
intro 19900
dne 19901
mp 490 2822 19902
mp 496 2822 2822
intro 19904
intro 19905
mp 498 2822 19906
intro 19907
dne 19908
+ 542 17
= 19910 19559
imp 19911 89
all 19912
imp 19913 89
= 18836 17
imp 19915 89
all 19916
+ 549 127
+ 16429 142
= 19918 19919
imp 19920 89
all 19921
imp 19922 89
* 8 16392
+ 19924 127
= 19910 19925
spec 19921 8 2822
* 18 16424
+ 19928 142
= 5762 19929
* 5 16392
+ 19931 127
refl 542
law 19933
subst 8906 542 19932 2822 19934
* 17 16424
+ 19936 142
+ 19937 1
= 19938 19929
* 16424 5
= 1 19940
refl 18836
law 19942
subst 19941 18836 17 2822 19943
subst 1501 17 18836 19944 6310
+ 19937 19940
= 19946 1
* 1 9836
* 5 9836
+ 1971 127
+ 19949 19950
+ 5 19951
+ 5493 19952
+ 19948 19953
+ 1 19954
= 1 19929
= 19929 1
+ 19949 1971
+ 5 19958
+ 5493 19959
+ 19948 19960
+ 1 19961
+ 19962 127
* 5 9897
* 17 9897
+ 19965 6301
+ 17 19966
+ 2126 19967
+ 19964 19968
+ 5 19969
+ 19970 142
= 19971 1
+ 19961 127
+ 1 19973
+ 19969 142
+ 5 19975
= 19976 8
= 19975 1
+ 19960 127
+ 19948 19979
+ 19968 142
+ 19964 19981
+ 19964 1
= 19982 19983
= 19981 1
+ 19959 127
+ 5493 19986
+ 19967 142
+ 2126 19988
+ 2126 1
= 19989 19990
= 19988 1
+ 19958 127
+ 5 19993
+ 19966 142
+ 17 19995
= 19996 25
+ 19966 1
+ 6301 1
+ 19965 19999
= 19998 20000
* 542 549
* 127 20002
+ 20003 5
+ 20004 1
+ 20003 8
= 20005 20006
all 20007
spec 23 19949 2822
spec 20008 1971 20009
spec 20001 127 20010
refl 19994
law 20012
subst 19997 19993 19951 20011 20013
+ 19967 1
+ 17 19998
= 20015 20016
spec 15411 19958 15412
spec 20017 127 20018
subst 19992 19994 19952 20014 20019
refl 19987
law 20021
subst 19991 19986 19952 20020 20022
+ 19968 1
+ 2126 20015
= 20024 20025
+ 4238 5
+ 20027 1
+ 4238 8
= 20028 20029
all 20030
spec 23 5493 2822
spec 20031 19959 20032
spec 20026 127 20033
subst 19985 19987 19953 20023 20034
refl 19980
law 20036
subst 19984 19979 19953 20035 20037
+ 19969 1
+ 19964 20024
= 20039 20040
* 17 20002
+ 20042 5
+ 20043 1
+ 20042 8
= 20044 20045
all 20046
spec 23 19948 2822
spec 20047 19960 20048
spec 20041 127 20049
subst 19978 19980 19954 20038 20050
refl 19974
law 20052
subst 19977 19973 19954 20051 20053
+ 19970 1
+ 5 20039
= 20055 20056
spec 23 1 2822
spec 22 19961 20058
spec 20057 127 20059
subst 19972 19974 19955 20054 20060
= 19929 11706
= 19928 1
+ 9836 394
+ 51 20064
* 13 20065
+ 9897 542
+ 51 20067
* 12511 20068
= 20069 1
+ 19948 5493
+ 1 20071
+ 20072 19959
+ 19964 2126
+ 5 20074
+ 20075 19967
= 20076 1
+ 20071 19959
+ 1 20078
+ 20074 19967
+ 5 20080
= 20081 8
+ 20074 1
+ 19964 19990
= 20083 20084
spec 20047 5493 20048
spec 20085 19959 20086
refl 20079
law 20088
subst 20082 20078 19961 20087 20089
+ 20075 1
+ 5 20083
= 20091 20092
spec 22 20071 20058
spec 20093 19959 20094
subst 20077 20079 19962 20090 20095
* 1 20065
* 5 20065
+ 20097 20098
* 5 20068
* 17 20068
+ 20100 20101
= 20102 1
+ 20072 20098
+ 20075 20101
= 20105 20091
= 20101 1
* 5 20064
+ 15098 20108
* 17 20067
+ 9609 20110
= 20111 1
+ 5 20108
+ 17 20110
= 20114 25
+ 9897 1
* 17 20116
+ 19965 70
= 20117 20118
* 127 8
+ 163 268
= 20120 20121
all 20122
spec 74 5 2822
spec 20123 9836 20124
spec 20119 394 20125
refl 20113
law 20127
subst 20115 20108 19958 20126 20128
+ 1 20110
= 20111 20130
refl 20109
law 20132
subst 20131 15098 5 5448 20133
subst 20112 20113 19959 20129 20134
* 17 246
+ 9609 70
= 20136 20137
spec 20123 51 20124
spec 20138 20064 20139
subst 20107 20109 19959 20135 20140
refl 20104
law 20142
subst 20106 20098 19959 20141 20143
+ 1 20101
= 20102 20145
= 20100 1
* 1 20064
+ 52 20148
* 5 20067
+ 15098 20150
= 20151 1
+ 1 20148
+ 5 20150
= 20154 8
* 5 20116
+ 19964 59
= 20156 20157
spec 73 9836 15109
spec 20158 394 20159
refl 20153
law 20161
subst 20155 20148 20071 20160 20162
+ 1 20150
= 20151 20164
refl 20149
law 20166
subst 20165 52 1 15102 20167
subst 20152 20153 20072 20163 20168
spec 15108 20064 15110
subst 20147 20149 20072 20169 20170
refl 20099
law 20172
subst 20146 20097 20072 20171 20173
subst 20103 20104 20073 20144 20174
* 12511 1
+ 59 70
= 20176 20177
spec 80 1 2822
spec 79 5 20179
spec 20178 20065 20180
subst 20070 20099 20073 20175 20181
subst 20070 20073 19962 20096 20182
* 13 16392
* 12511 16424
= 20185 20176
= 16424 1
+ 20064 51
+ 20067 51
= 20189 1
+ 51 394
+ 9836 20191
+ 9897 246
+ 51 20116
= 20193 20194
+ 20002 8
+ 20002 1
+ 5 20197
= 20196 20198
all 20199
spec 34 9836 2822
spec 20200 51 20201
spec 20195 394 20202
+ 9836 5805
+ 542 51
+ 9897 20205
= 20206 20116
spec 12174 51 12175
refl 20204
law 20209
subst 20207 5805 20191 20208 20210
+ 20067 1
+ 9897 2669
= 20212 20213
+ 20002 5
+ 20215 1
= 20216 20196
all 20217
spec 23 9836 2822
spec 20218 394 20219
spec 20214 51 20220
subst 20190 20204 20192 20211 20221
subst 20190 20192 20065 20203 20222
s 20064
= 1 20189
+ 20064 0
s 20226
+ 20067 0
s 20228
= 20229 208
add0 20064
law 20231
refl 20227
law 20233
subst 20230 20226 20064 20232 20234
addS 20064 0
law 20236
subst 20190 20227 20224 20235 20237
refl 20188
law 20239
subst 20225 20188 20224 20238 20240
= 16424 208
= 16423 1
* 5791 394
* 20191 542
= 20245 1
+ 394 9836
spec 12174 9836 12175
+ 1014 9836
+ 847 9897
+ 1 9897
= 20250 20251
spec 56 394 2822
refl 20249
law 20254
subst 20252 1014 394 20253 20255
* 20191 1
+ 55 1588
= 20257 20258
spec 14811 142 14812
spec 20259 394 20260
subst 20246 20249 20247 20256 20261
subst 20246 20247 20064 20248 20262
= 16423 5534
= 593 1
= 1 5805
= 5805 1
= 5358 208
add0 142
law 20269
refl 14822
law 20271
subst 20268 14821 142 20270 20272
addS 142 0
law 20274
subst 20267 14822 591 20273 20275
refl 5803
law 20277
subst 20266 5803 591 20276 20278
subst 20265 5803 5791 5808 20279
refl 16391
law 20281
subst 20264 591 5791 20280 20282
subst 20243 20244 20064 20263 20283
refl 16392
law 20285
subst 20242 16391 20064 20284 20286
subst 20187 20224 20188 20241 20287
subst 20187 20188 20065 20223 20288
refl 20184
law 20290
subst 20186 16392 20065 20289 20291
= 19928 16429
refl 19924
law 20294
subst 20293 8 13 12533 20295
subst 20063 20184 20066 20292 20296
subst 20063 20066 19962 20183 20297
refl 19925
law 20299
subst 20062 19924 19962 20298 20300
subst 19957 19963 19955 20061 20301
subst 19956 19925 19955 20302 20300
+ 19952 20072
+ 6301 142
+ 19965 20305
+ 17 20306
+ 20307 20075
= 20308 1
+ 5493 19951
+ 19948 20310
+ 1 20311
+ 5 20312
+ 2126 20306
+ 19964 20314
+ 5 20315
+ 17 20316
= 20317 1
+ 5 20311
+ 1 20319
+ 17 20315
+ 5 20321
= 20322 8
= 20321 1
+ 5 20310
+ 19948 20325
+ 17 20314
+ 19964 20327
= 20328 19983
+ 17 19990
+ 2126 25
= 20330 20331
spec 15396 5493 15397
spec 20332 19951 20333
refl 20326
law 20335
subst 20329 20325 19953 20334 20336
+ 17 19983
+ 19964 25
= 20338 20339
spec 15396 19948 15397
spec 20340 20310 20341
subst 20324 20326 19954 20337 20342
refl 20320
law 20344
subst 20323 20319 19954 20343 20345
spec 15396 1 15397
spec 32 20311 20347
subst 20318 20320 19955 20346 20348
+ 19951 20072
+ 5 20350
+ 20306 20075
+ 17 20352
= 20353 25
= 20352 1
+ 5493 19950
+ 19948 20356
+ 1 20357
+ 19949 20358
+ 2126 20305
+ 19964 20360
+ 5 20361
+ 19965 20362
= 20363 1
+ 19949 20357
+ 1 20365
+ 19965 20361
+ 5 20367
= 20368 8
= 20367 1
+ 19949 20356
+ 19948 20371
+ 19965 20360
+ 19964 20373
= 20374 19983
+ 19965 19990
+ 19965 1
+ 2126 20377
= 20376 20378
+ 20003 1
+ 5 20380
= 20006 20381
all 20382
spec 34 19949 2822
spec 20383 5493 20384
spec 20379 19950 20385
refl 20372
law 20387
subst 20375 20371 20310 20386 20388
+ 19965 19983
+ 19964 20377
= 20390 20391
spec 20383 19948 20384
spec 20392 20356 20393
subst 20370 20372 20311 20389 20394
refl 20366
law 20396
subst 20369 20365 20311 20395 20397
+ 19965 8
+ 5 20377
= 20399 20400
spec 20383 1 20384
spec 20401 20357 20402
subst 20364 20366 20312 20398 20403
+ 19950 20072
+ 19949 20405
+ 20305 20075
+ 19965 20407
= 20408 20377
= 20407 1
+ 5493 127
+ 19948 20411
+ 1 20412
+ 1971 20413
+ 2126 142
+ 19964 20415
+ 5 20416
+ 6301 20417
= 20418 1
+ 1971 20412
+ 1 20420
+ 6301 20416
+ 5 20422
= 20423 8
= 20422 1
+ 1971 20411
+ 19948 20426
+ 6301 20415
+ 19964 20428
= 20429 19983
+ 6301 19990
+ 2126 19999
= 20431 20432
+ 7068 8
+ 7068 1
+ 5 20435
= 20434 20436
all 20437
spec 34 1971 2822
spec 20438 5493 20439
spec 20433 127 20440
refl 20427
law 20442
subst 20430 20426 20356 20441 20443
+ 6301 19983
+ 19964 19999
= 20445 20446
spec 20438 19948 20439
spec 20447 20411 20448
subst 20425 20427 20357 20444 20449
refl 20421
law 20451
subst 20424 20420 20357 20450 20452
+ 6301 8
+ 5 19999
= 20454 20455
spec 20438 1 20439
spec 20456 20412 20457
subst 20419 20421 20358 20453 20458
+ 127 20072
+ 1971 20460
+ 142 20075
+ 6301 20462
= 20463 19999
= 20462 1
+ 127 20071
+ 1 20466
+ 142 20074
+ 5 20468
= 20469 8
= 20468 1
+ 127 5493
+ 19948 20472
+ 142 2126
+ 19964 20474
= 20475 19983
spec 11707 5493 11708
refl 20473
law 20478
subst 20476 20472 20411 20477 20479
+ 142 19983
+ 19964 143
= 20481 20482
+ 394 8
+ 5 2518
= 20484 20485
all 20486
spec 34 127 2822
spec 20487 19948 20488
spec 20483 5493 20489
subst 20471 20473 20412 20480 20490
refl 20467
law 20492
subst 20470 20466 20412 20491 20493
spec 20487 1 20488
spec 5798 20071 20495
subst 20465 20467 20413 20494 20496
refl 20461
law 20498
subst 20464 20460 20413 20497 20499
+ 20305 1
+ 6301 143
= 20501 20502
+ 7068 5
+ 20504 1
= 20505 20434
all 20506
spec 23 1971 2822
spec 20507 127 20508
spec 20503 20072 20509
subst 20410 20461 20414 20500 20510
subst 20410 20414 20358 20459 20511
refl 20406
law 20513
subst 20409 20405 20358 20512 20514
+ 20306 1
+ 19965 20501
= 20516 20517
spec 20008 19950 20009
spec 20518 20072 20519
subst 20355 20406 20359 20515 20520
subst 20355 20359 20312 20404 20521
refl 20351
law 20523
subst 20354 20350 20312 20522 20524
+ 20307 1
+ 17 20516
= 20526 20527
spec 15411 19951 15412
spec 20528 20072 20529
subst 20309 20351 20313 20525 20530
subst 20309 20313 19955 20349 20531
+ 19952 18836
+ 20307 19940
= 20534 20526
= 19940 1
* 20065 1
* 20068 5
= 20538 1
* 20064 1
+ 55 20540
* 20067 5
+ 1952 20542
= 20543 1
+ 1 20540
+ 5 20542
= 20546 8
= 20542 1
+ 10095 1588
* 9897 5
+ 20550 9911
= 20551 1
+ 19948 1588
+ 19964 9911
= 20554 19983
= 2719 5534
spec 66 394 2822
spec 20556 1 20557
refl 20553
law 20559
subst 20555 1588 5493 20558 20560
= 20551 12825
= 20550 1
* 142 5493
* 394 2126
= 20565 1
* 3652 394
* 1971 1
* 5 1588
= 20568 20569
spec 85 142 5665
spec 20570 394 20571
* 1620 394
* 1586 542
= 20574 5534
spec 10052 1 10053
refl 20573
law 20577
subst 20575 1620 3652 20576 20578
= 1 20574
spec 15635 1 15636
spec 5681 394 20581
subst 20580 20573 20564 20582 20578
subst 20566 20573 20567 20579 20583
subst 20566 20567 19948 20572 20584
* 394 9911
= 20586 1588
refl 10096
law 20588
subst 20587 1588 5493 20558 20589
* 9897 1
* 394 2719
= 20591 20592
spec 15635 394 15636
spec 20593 1 20594
subst 20563 10096 20564 20590 20595
subst 20563 20564 19948 20585 20596
refl 20549
law 20598
subst 20562 10095 19948 20597 20599
subst 20552 20553 20071 20561 20600
* 20067 1
+ 20591 2719
= 20602 20603
* 20215 1
* 20002 1
+ 20606 59
= 20605 20607
all 20608
spec 80 9836 2822
spec 20609 394 20610
spec 20604 1 20611
subst 20548 20549 20071 20601 20612
refl 20545
law 20614
subst 20547 20540 20071 20613 20615
+ 1 20542
= 20543 20617
refl 20541
law 20619
subst 20618 55 1 14504 20620
subst 20544 20545 20072 20616 20621
* 20068 1
+ 55 20602
= 20623 20624
spec 14811 20064 14812
spec 20625 1 20626
subst 20539 20541 20072 20622 20627
= 19940 64
subst 20629 16392 20065 20289 19943
subst 20536 20537 20072 20628 20630
refl 20533
law 20632
subst 20535 18836 20072 20631 20633
+ 1 19940
= 19946 20635
= 19937 1
= 19937 11706
= 19936 1
= 19936 70
refl 19931
law 20641
subst 20640 16392 20065 20289 20642
subst 20639 20098 19959 20141 20643
refl 19932
law 20645
subst 20638 19931 19959 20644 20646
subst 20637 19986 19952 20020 20647
+ 19932 18836
refl 20649
law 20650
subst 20636 19932 19952 20648 20651
subst 19947 20533 20304 20634 20652
subst 19947 20304 19955 20532 20653
subst 19947 19955 19925 20303 20654
subst 19939 18836 17 19945 20655
subst 19930 19932 542 19935 20656
mp 19926 19927 20657
intro 20658
mp 19923 2822 20659
intro 20660
gen 20661
mp 19917 2822 20662
intro 20663
dne 20664
mp 19914 2822 20665
intro 20666
gen 20667
mp 495 19909 20668
intro 20669
dne 20670
mp 509 19903 20671
intro 20672
intro 20673
intro 20674
gen 20675
gen 20676
gen 20677
gen 20678
gen 20679
mp 519 19896 20680
intro 20681
* 696 752
+ 127 20683
= 20684 1
* 1 8218
* 17 13826
* 1 20687
+ 17 929
+ 5 20689
+ 20688 20690
+ 10148 20691
+ 20686 20692
+ 64 20693
* 5 752
+ 20695 127
* 20696 591
+ 20697 17
= 1 20698
= 20698 1
+ 20688 20689
+ 10148 20701
+ 20686 20702
+ 64 20703
+ 20704 5
* 5 945
* 127 13874
* 5 20707
+ 127 8384
+ 20708 20709
+ 10056 20710
+ 20706 20711
+ 1069 20712
+ 20713 17
= 20714 1
+ 20703 5
+ 64 20716
+ 20712 17
+ 1069 20718
+ 1069 1
= 20719 20720
= 20718 1
+ 20702 5
+ 20686 20723
+ 20711 17
+ 20706 20725
+ 20706 1
= 20726 20727
= 20725 1
+ 20701 5
+ 10148 20730
+ 20710 17
+ 10056 20732
+ 10056 1
= 20733 20734
= 20732 1
+ 20689 5
+ 20688 20737
+ 20709 17
+ 20708 20739
+ 20708 1
= 20740 20741
= 20739 1
+ 5 929
+ 17 20744
+ 127 25
+ 17 128
= 20746 20747
spec 5799 5 5800
spec 20748 929 20749
+ 929 5
+ 17 20751
+ 8384 17
+ 127 20753
= 20754 128
+ 8384 1
+ 1 8384
= 20756 20757
spec 15 929 2822
spec 20758 5 20759
refl 20752
law 20761
subst 20755 20751 20744 20760 20762
+ 20709 1
+ 127 20756
= 20764 20765
spec 5818 929 5819
spec 20766 5 20767
subst 20743 20752 20745 20763 20768
subst 20743 20745 20690 20750 20769
refl 20738
law 20771
subst 20742 20737 20690 20770 20772
+ 20710 1
+ 20708 20764
= 20774 20775
* 142 13971
* 17 20777
+ 20778 5
+ 20779 1
+ 20778 8
= 20780 20781
all 20782
spec 23 20688 2822
spec 20783 20689 20784
spec 20776 5 20785
subst 20736 20738 20691 20773 20786
refl 20731
law 20788
subst 20735 20730 20691 20787 20789
+ 20711 1
+ 10056 20774
= 20791 20792
* 17 9836
+ 20794 5
+ 20795 1
+ 20794 8
= 20796 20797
all 20798
spec 23 10148 2822
spec 20799 20701 20800
spec 20793 5 20801
subst 20729 20731 20692 20790 20802
refl 20724
law 20804
subst 20728 20723 20692 20803 20805
+ 20712 1
+ 20706 20791
= 20807 20808
* 17 2086
+ 20810 5
+ 20811 1
+ 20810 8
= 20812 20813
all 20814
spec 23 20686 2822
spec 20815 20702 20816
spec 20809 5 20817
subst 20722 20724 20693 20806 20818
refl 20717
law 20820
subst 20721 20716 20693 20819 20821
+ 20713 1
+ 1069 20807
= 20823 20824
+ 20751 1
+ 929 8
= 20826 20827
all 20828
spec 23 64 2822
spec 20829 20703 20830
spec 20825 5 20831
subst 20715 20717 20694 20822 20832
= 20698 42
= 20697 1
+ 10148 17
+ 64 20836
* 20837 5735
+ 10056 127
+ 1069 20839
* 20840 5791
= 20841 1
+ 64 20686
+ 20843 20702
+ 1069 20706
+ 20845 1
+ 1069 20727
= 20846 20847
spec 20829 20686 20830
spec 20848 20702 20849
* 64 5735
* 20836 5735
+ 20851 20852
* 1069 5791
* 20839 5791
+ 20854 20855
= 20856 1
+ 20843 20852
+ 20845 20855
= 20859 20846
= 20855 1
+ 10148 20688
+ 20862 20689
+ 10056 20708
+ 20864 1
+ 10056 20741
= 20865 20866
spec 20799 20688 20800
spec 20867 20689 20868
* 10148 5735
* 17 5735
+ 20870 20871
* 10056 5791
* 127 5791
+ 20873 20874
= 20875 1
+ 20862 20871
+ 20864 20874
= 20878 20865
= 20874 1
+ 9609 929
* 127 51
+ 20882 8384
= 20883 20757
refl 20881
law 20885
subst 20884 9609 17 9610 20886
* 127 246
+ 20882 268
= 20888 20889
* 142 8
+ 761 1620
= 20891 20892
all 20893
spec 74 17 2822
spec 20894 51 20895
spec 20890 127 20896
subst 20880 20881 20689 20887 20897
refl 20877
law 20899
subst 20879 20871 20689 20898 20900
+ 1 20874
= 20875 20902
= 20873 1
* 10148 51
* 10148 127
+ 20905 20906
* 10056 51
* 10056 142
+ 20908 20909
= 20910 1
+ 10148 20906
+ 10056 20909
= 20913 20734
= 20909 1
* 929 127
* 1 20916
* 8384 142
* 5 20918
= 20919 59
spec 10207 127 10208
refl 20917
law 20922
subst 20920 20916 20687 20921 20923
* 10056 1
* 5 10205
= 20925 20926
spec 85 929 5665
spec 20927 127 20928
subst 20915 20917 20688 20924 20929
refl 20912
law 20931
subst 20914 20906 20688 20930 20932
+ 1 20909
= 20910 20934
spec 53 10148 2822
refl 20907
law 20937
subst 20935 20905 10148 20936 20938
subst 20911 20912 20862 20933 20939
* 10056 246
+ 20908 20925
= 20941 20942
* 20794 8
* 20794 5
* 20794 1
+ 20945 20946
= 20944 20947
all 20948
spec 74 10148 2822
spec 20949 51 20950
spec 20943 127 20951
subst 20904 20907 20862 20940 20952
refl 20872
law 20954
subst 20903 20870 20862 20953 20955
subst 20876 20877 20863 20901 20956
* 20839 1
+ 20925 268
= 20958 20959
* 20795 1
+ 20946 59
= 20961 20962
all 20963
spec 80 10148 2822
spec 20964 17 20965
spec 20960 5735 20966
subst 20861 20872 20863 20957 20967
subst 20861 20863 20702 20869 20968
refl 20858
law 20970
subst 20860 20852 20702 20969 20971
+ 1 20855
= 20856 20973
= 20854 1
* 64 51
* 64 127
+ 20976 20977
* 1069 51
* 1069 142
+ 20979 20980
= 20981 1
+ 64 20977
+ 1069 20980
= 20984 20720
* 1069 1
* 5 70
= 20986 20987
spec 85 5 5665
spec 20988 127 20989
refl 20983
law 20991
subst 20985 20977 20686 20990 20992
+ 1 20980
= 20981 20994
spec 53 64 2822
refl 20978
law 20997
subst 20995 20976 64 20996 20998
subst 20982 20983 20843 20993 20999
* 1069 246
+ 20979 20986
= 21001 21002
* 929 8
* 929 5
+ 21005 10177
= 21004 21006
all 21007
spec 74 64 2822
spec 21008 51 21009
spec 21003 127 21010
subst 20975 20978 20843 21000 21011
refl 20853
law 21013
subst 20974 20851 20843 21012 21014
subst 20857 20858 20844 20972 21015
* 20840 1
+ 20986 20958
= 21017 21018
* 20751 1
+ 10177 59
= 21020 21021
all 21022
spec 80 64 2822
spec 21023 20836 21024
spec 21019 5735 21025
subst 20842 20853 20844 21016 21026
subst 20842 20844 20704 20850 21027
* 20837 313
* 20840 591
= 21030 21017
refl 21029
law 21032
subst 21031 313 5735 14833 21033
* 1 591
= 20697 21035
= 20696 1
+ 64 10148
+ 21038 17
+ 1069 10056
+ 21040 1
+ 1069 20734
= 21041 21042
spec 20829 10148 20830
spec 21043 17 21044
= 20696 5762
= 20695 1
* 1 20744
* 5 25
+ 1069 59
= 21049 21050
spec 73 5 15109
spec 21051 929 21052
= 20695 59
= 752 1
= 752 42
refl 475
law 21057
subst 21056 378 929 8390 21058
subst 21055 20751 20744 20760 21059
refl 478
law 21061
subst 21054 475 20744 21060 21062
subst 21047 21048 21038 21053 21063
refl 479
law 21065
subst 21046 478 21038 21064 21066
subst 21037 21039 20837 21045 21067
refl 480
law 21069
subst 21036 479 20837 21068 21070
subst 20835 21029 20838 21034 21071
subst 20835 20838 20704 21028 21072
refl 481
law 21074
subst 20834 480 20704 21073 21075
subst 20700 20705 20694 20833 21076
subst 20699 481 20694 21077 21075
+ 20688 20744
+ 10148 21079
+ 20686 21080
+ 64 21081
+ 17 21082
+ 17 8384
+ 20708 21084
+ 10056 21085
+ 20706 21086
+ 1069 21087
+ 127 21088
= 21089 1
+ 17 21081
+ 64 21091
+ 127 21087
+ 1069 21093
= 21094 20720
= 21093 1
+ 17 21080
+ 20686 21097
+ 127 21086
+ 20706 21099
= 21100 20727
= 21099 1
+ 17 21079
+ 10148 21103
+ 127 21085
+ 10056 21105
= 21106 20734
= 21105 1
+ 20688 20745
+ 127 21084
+ 20708 21110
= 21111 20741
refl 21109
law 21113
subst 21112 20745 20690 20750 21114
+ 127 20741
+ 20708 128
= 21116 21117
spec 5799 20688 5800
spec 21118 20744 21119
subst 21108 21109 20691 21115 21120
refl 21104
law 21122
subst 21107 21103 20691 21121 21123
+ 127 20734
+ 10056 128
= 21125 21126
spec 5799 10148 5800
spec 21127 21079 21128
subst 21102 21104 20692 21124 21129
refl 21098
law 21131
subst 21101 21097 20692 21130 21132
+ 127 20727
+ 20706 128
= 21134 21135
spec 5799 20686 5800
spec 21136 21080 21137
subst 21096 21098 20693 21133 21138
refl 21092
law 21140
subst 21095 21091 20693 21139 21141
+ 127 20720
+ 1069 128
= 21143 21144
spec 5799 64 5800
spec 21145 21081 21146
subst 21090 21092 20694 21142 21147
= 20684 128
= 20683 1
+ 1 2246
+ 51 21151
* 21152 20744
+ 5 5661
+ 51 21154
* 21155 21084
= 21156 1
+ 20686 20862
+ 64 21158
+ 20744 21159
+ 20706 20864
+ 1069 21161
+ 21084 21162
= 21163 1
+ 20688 929
+ 10148 21165
+ 20686 21166
+ 64 21167
+ 5 21168
+ 20708 8384
+ 10056 21170
+ 20706 21171
+ 1069 21172
+ 17 21173
= 21174 1
+ 5 21167
+ 64 21176
+ 17 21172
+ 1069 21178
= 21179 20720
= 21178 1
+ 5 21166
+ 20686 21182
+ 17 21171
+ 20706 21184
= 21185 20727
= 21184 1
+ 5 21165
+ 10148 21188
+ 17 21170
+ 10056 21190
= 21191 20734
+ 17 20741
+ 20708 25
= 21193 21194
spec 15396 20688 15397
spec 21195 929 21196
refl 21189
law 21198
subst 21192 21188 21079 21197 21199
+ 17 20734
+ 10056 25
= 21201 21202
spec 15396 10148 15397
spec 21203 21165 21204
subst 21187 21189 21080 21200 21205
refl 21183
law 21207
subst 21186 21182 21080 21206 21208
+ 17 20727
+ 20706 25
= 21210 21211
spec 15396 20686 15397
spec 21212 21166 21213
subst 21181 21183 21081 21209 21214
refl 21177
law 21216
subst 21180 21176 21081 21215 21217
+ 17 20720
+ 1069 25
= 21219 21220
spec 15396 64 15397
spec 21221 21167 21222
subst 21175 21177 21082 21218 21223
+ 929 21159
+ 5 21225
+ 8384 21162
+ 17 21227
= 21228 25
= 21227 1
+ 929 21158
+ 64 21231
+ 8384 21161
+ 1069 21233
= 21234 20720
= 21233 1
+ 929 20862
+ 20686 21237
+ 8384 20864
+ 20706 21239
= 21240 20727
= 21239 1
+ 929 20688
+ 10148 21243
+ 8384 20708
+ 10056 21245
= 21246 20734
spec 20758 20688 20759
refl 21244
law 21249
subst 21247 21243 21165 21248 21250
+ 8384 20734
+ 10056 20756
= 21252 21253
+ 9836 8
+ 9836 1
+ 5 21256
= 21255 21257
all 21258
spec 34 929 2822
spec 21259 10148 21260
spec 21254 20688 21261
subst 21242 21244 21166 21251 21262
refl 21238
law 21264
subst 21241 21237 21166 21263 21265
+ 8384 20727
+ 20706 20756
= 21267 21268
spec 21259 20686 21260
spec 21269 20862 21270
subst 21236 21238 21167 21266 21271
refl 21232
law 21273
subst 21235 21231 21167 21272 21274
+ 8384 20720
+ 1069 20756
= 21276 21277
spec 21259 64 21260
spec 21278 21158 21279
subst 21230 21232 21168 21275 21280
refl 21226
law 21282
subst 21229 21225 21168 21281 21283
+ 21084 1
+ 17 20756
= 21285 21286
spec 15411 929 15412
spec 21287 21159 21288
subst 21164 21226 21169 21284 21289
subst 21164 21169 21082 21224 21290
* 51 20744
* 21151 20744
+ 21292 21293
* 51 21084
* 21154 21084
+ 21295 21296
= 21297 1
+ 20744 21293
+ 21084 21296
= 21300 21285
= 21296 1
+ 20686 20688
+ 21038 21303
+ 20706 20708
+ 21040 21305
= 21306 1
+ 10148 21303
+ 64 21308
+ 10056 21305
+ 1069 21310
= 21311 20720
+ 10056 20727
+ 20706 20734
= 21313 21314
+ 20794 1
+ 5 21316
= 20797 21317
all 21318
spec 34 10148 2822
spec 21319 20686 21320
spec 21315 20688 21321
refl 21309
law 21323
subst 21312 21308 21158 21322 21324
spec 21043 21303 21044
subst 21307 21309 21159 21325 21326
* 2246 20744
+ 21048 21328
* 5 21084
* 5661 21084
+ 21330 21331
= 21332 1
+ 21038 21328
+ 21040 21331
= 21335 21041
= 21331 1
* 2246 5
* 2246 929
+ 21338 21339
* 5661 17
* 5661 8384
+ 21341 21342
= 21343 1
+ 20686 21339
+ 20706 21342
= 21346 20727
= 21342 1
* 127 929
* 1 21349
* 142 8384
* 5 21351
= 21352 59
= 21351 1
* 378 127
* 751 142
= 21356 3652
refl 21355
law 21358
subst 21357 378 929 8390 21359
= 1 21356
* 142 268
= 10135 21362
spec 5682 17 5683
spec 21363 127 21364
subst 21361 21355 21349 21365 21359
subst 21354 21355 20916 21360 21366
subst 21354 20916 20687 20921 21367
refl 21350
law 21369
subst 21353 21349 20687 21368 21370
spec 5664 929 5666
subst 21348 21350 20688 21371 21372
refl 21345
law 21374
subst 21347 21339 20688 21373 21375
+ 1 21342
= 21343 21377
= 21341 1
* 1 163
* 5 161
= 21381 59
refl 21380
law 21383
subst 21382 163 8218 8387 21384
spec 5664 5 5666
subst 21379 21380 20686 21385 21386
refl 21340
law 21388
subst 21378 21338 20686 21387 21389
subst 21344 21345 21303 21376 21390
* 5661 25
+ 21341 5662
= 21392 21393
* 1787 8
* 1787 5
* 1787 1
+ 21396 21397
= 21395 21398
all 21399
spec 74 2246 2822
spec 21400 5 21401
spec 21394 929 21402
subst 21337 21340 21303 21391 21403
refl 21334
law 21405
subst 21336 21328 21303 21404 21406
+ 1 21331
= 21332 21408
refl 21329
law 21410
subst 21409 21048 21038 21053 21411
subst 21333 21334 21304 21407 21412
* 21154 1
+ 59 5662
= 21414 21415
spec 79 2246 20179
spec 21416 20744 21417
subst 21302 21329 21304 21413 21418
subst 21302 21304 21159 21327 21419
refl 21299
law 21421
subst 21301 21293 21159 21420 21422
+ 1 21296
= 21297 21424
= 21295 1
* 51 929
+ 1952 21427
* 51 8384
+ 6510 21429
= 21430 1
+ 5 21427
+ 17 21429
= 21433 25
spec 56 929 2822
refl 21432
law 21436
subst 21434 21427 929 21435 21437
+ 1 21429
= 21430 21439
refl 21428
law 21441
subst 21440 1952 5 14799 21442
subst 21431 21432 20744 21438 21443
* 51 25
+ 6510 55
= 21445 21446
spec 15138 5 15139
spec 21447 929 21448
subst 21426 21428 20744 21444 21449
refl 21294
law 21451
subst 21425 21292 20744 21450 21452
subst 21298 21299 21160 21423 21453
* 21155 1
+ 55 21414
= 21455 21456
spec 14811 21151 14812
spec 21457 20744 21458
subst 21157 21294 21160 21454 21459
subst 21157 21160 21082 21291 21460
* 21152 475
* 21155 752
= 21463 21455
refl 21462
law 21465
subst 21464 475 20744 21060 21466
* 1 752
= 20683 21468
= 696 1
+ 21151 51
+ 21154 51
= 21472 1
+ 51 2246
+ 1 21474
+ 5 246
= 21476 15080
spec 34 1 2822
spec 33 51 21478
spec 21477 2246 21479
+ 2246 51
+ 1 21481
+ 5661 51
+ 5 21483
= 21484 8
+ 5661 1
+ 1 5661
= 21486 21487
spec 15 2246 2822
spec 21488 51 21489
refl 21482
law 21491
subst 21485 21481 21474 21490 21492
+ 21154 1
+ 5 21486
= 21494 21495
spec 22 2246 20058
spec 21496 51 21497
subst 21473 21482 21475 21493 21498
subst 21473 21475 21152 21480 21499
s 21151
= 1 21472
+ 21151 0
s 21503
+ 21154 0
s 21505
= 21506 208
add0 21151
law 21508
refl 21504
law 21510
subst 21507 21503 21151 21509 21511
addS 21151 0
law 21513
subst 21473 21504 21501 21512 21514
refl 21471
law 21516
subst 21502 21471 21501 21515 21517
= 696 208
= 598 1
* 5735 1
* 5791 5
= 21522 1
+ 55 268
+ 1952 761
= 21525 1
+ 1 268
+ 5 761
= 21528 8
refl 21527
law 21530
subst 21529 268 2246 5671 21531
+ 1 761
= 21525 21533
refl 21524
law 21535
subst 21534 55 1 14504 21536
subst 21526 21527 21151 21532 21537
spec 14806 1 14813
subst 21523 21524 21151 21538 21539
= 598 64
refl 318
law 21542
subst 21541 313 5735 14833 21543
subst 21520 21521 21151 21540 21544
refl 474
law 21546
subst 21519 318 21151 21545 21547
subst 21470 21501 21471 21518 21548
subst 21470 21471 21152 21500 21549
refl 476
law 21551
subst 21469 474 21152 21550 21552
subst 21150 21462 21153 21467 21553
subst 21150 21153 21082 21461 21554
refl 477
law 21556
subst 21149 476 21082 21555 21557
subst 20685 21083 20694 21148 21558
subst 20685 20694 481 21078 21559
gen 21560
gen 21561
gen 21562
gen 21563
mp 486 20682 21564
intro 21565
imp 453 19533
all 21567
imp 21568 89
all 21569
imp 21570 89
imp 219 21571
all 21572
spec 21572 1 2822
mp 107 21574 14558
intro 21575
imp 317 19533
all 21577
imp 21578 89
all 21579
imp 21580 89
imp 409 21581
imp 21572 21582
all 21583
imp 8533 464
all 21585
imp 21586 89
all 21587
imp 21588 89
imp 112 21589
ind 21572
s 17688
* 21592 1
* 333 0
s 21594
= 21593 21595
imp 21596 89
all 21597
imp 21598 89
imp 8533 21599
all 21600
spec 21587 0 2822
imp 112 201
imp 1970 21603
spec 9267 0 9268
spec 21604 1 21605
mp 8533 21606 2822
mp 112 21607 11172
mp 195 15665 21608
intro 21609
dne 21610
intro 21611
gen 21612
mp 21601 21602 21613
intro 21614
intro 21615
mp 21590 21591 21616
spec 18795 5 18796
mp 117 21618 18798
mp 409 21619 2822
mp 219 2822 21620
* 16424 17
s 21622
= 19541 21623
imp 21624 89
all 21625
imp 21626 89
imp 8721 21627
all 21628
imp 21629 89
all 21630
imp 21631 89
* 414 5
= 21633 19716
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
all 21638
* 544 5
= 21640 19727
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 786 21647
imp 13990 21648
imp 18449 21649
imp 10395 21650
imp 17683 2980
imp 259 21652
all 21653
* 715 5
s 19752
= 21655 21656
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 409 21663
imp 10330 21664
imp 21654 21665
imp 10424 21666
all 21667
imp 393 3080
imp 259 21669
all 21670
* 2008 5
* 1043 1
s 21673
= 21672 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 409 21681
imp 405 21682
imp 21671 21683
imp 10461 21684
all 21685
all 21686
spec 430 127 2822
spec 21687 17 21688
spec 21668 17 21689
spec 21651 5 21690
mp 389 21691 2822
mp 401 21692 2822
mp 8477 21693 8479
mp 2029 21694 2822
* 19838 17
s 21696
= 19864 21697
imp 21698 89
all 21699
imp 21700 89
imp 8765 21701
all 21702
imp 21703 89
all 21704
imp 21705 89
* 8723 1
* 18684 17
s 21708
= 21707 21709
imp 21710 89
all 21711
imp 21712 89
imp 9252 21713
all 21714
imp 21715 89
all 21716
imp 21717 89
* 142 21697
+ 21719 17
* 19838 21720
s 21721
= 19864 21722
imp 21723 89
all 21724
imp 21725 89
imp 8765 21726
all 21727
* 17 19716
+ 21729 1
spec 21716 21730 2822
* 2008 1
= 21732 5
imp 21733 89
all 21734
imp 21735 89
s 19940
* 19590 21737
* 127 21737
+ 21739 5
* 16424 21740
s 21741
= 1 21722
* 19838 1
s 21744
* 142 21745
+ 21746 1
* 19838 21747
s 21748
* 19840 21745
= 21749 21750
* 18684 1
s 21752
* 5 21753
+ 21754 1
* 18684 21755
s 21756
* 18684 5
s 21758
* 21759 21753
= 21757 21760
all 21761
spec 441 16424 2822
spec 21762 127 21763
spec 21751 5 21764
refl 21742
law 21766
subst 21743 21742 21738 21765 21767
imp 9466 89
* 19840 21697
= 19864 21770
imp 21771 89
all 21772
imp 21773 89
* 18684 394
s 21775
= 21732 21776
imp 21777 89
all 21778
imp 21779 89
* 21776 5
= 21732 21781
imp 21782 89
all 21783
imp 21784 89
imp 21780 21785
= 19797 17
imp 21787 89
all 21788
imp 21789 89
= 19797 69
imp 21791 89
all 21792
imp 21793 89
imp 21790 21794
all 21795
* 208 542
s 21797
spec 279 21798 2822
spec 21796 19590 21799
spec 21786 21737 21800
= 21707 21776
imp 21802 89
all 21803
imp 21804 89
imp 8828 21805
spec 21806 1 2822
spec 224 142 14213
spec 281 142 10340
mp 8765 21809 2822
mp 2883 21808 21810
mp 21769 21811 2822
mp 760 21807 21812
mp 19868 21801 21813
mp 21774 2822 21814
intro 21815
* 18684 127
s 21817
* 21776 21818
= 21707 21819
imp 21820 89
all 21821
imp 21822 89
subst 1205 1 142 2822 5446
* 2078 720
s 21825
* 21826 1
= 21827 5
imp 21828 89
all 21829
imp 21830 89
* 21737 19590
= 1 21770
* 19840 1
* 1 19840
= 21834 21835
spec 66 19590 2822
spec 21836 21737 21837
refl 21738
law 21839
subst 21833 21738 21832 21838 21840
* 8041 1
= 21842 21697
imp 21843 89
all 21844
imp 21845 89
= 21827 21818
imp 21847 89
all 21848
imp 21849 89
* 21818 5
= 21827 21851
imp 21852 89
all 21853
imp 21854 89
imp 21850 21855
* 2470 896
s 21857
* 21858 1
= 21859 17
imp 21860 89
all 21861
imp 21862 89
= 21859 69
imp 21864 89
all 21865
imp 21866 89
imp 21863 21867
all 21868
spec 279 8012 2822
spec 21869 21737 21870
spec 21856 19590 21871
* 8012 17
= 21873 21737
spec 21844 17 2822
mp 21874 21875 2822
intro 21876
mp 21846 21872 21877
subst 21831 21832 21738 21841 21878
subst 21823 142 1 21824 21879
mp 21774 2822 21880
intro 21881
mp 21769 21816 21882
intro 21883
dne 21884
subst 21736 21738 21742 21768 21885
intro 21886
gen 21887
mp 21728 21731 21888
intro 21889
mp 21718 2822 21890
intro 21891
gen 21892
mp 21636 2822 21893
intro 21894
dne 21895
mp 21706 2822 21896
intro 21897
gen 21898
mp 21639 21695 21899
intro 21900
dne 21901
mp 21632 2822 21902
intro 21903
gen 21904
mp 21570 21621 21905
intro 21906
dne 21907
intro 21908
intro 21909
gen 21910
mp 21584 21617 21911
mp 21573 21576 21912
intro 21913
intro 21914
gen 21915
gen 21916
mp 473 21566 21917
intro 21918
* 17 14606
+ 21920 5
* 127 21921
s 21922
= 21923 1
* 5 1361
* 1 21925
+ 2552 1069
+ 21926 21927
+ 51 21928
s 378
* 21930 14606
= 1 21931
= 21931 1
+ 51 1069
+ 51 2552
* 21934 21935
+ 51 929
* 21937 14640
= 21938 1
+ 21926 1069
+ 21935 21940
* 5 20687
+ 21942 929
+ 14640 21943
= 21944 1
+ 2552 21940
+ 51 21946
+ 8218 21943
+ 51 21948
= 21949 246
+ 21942 1
+ 8218 21951
+ 8218 1
+ 21942 21953
= 21952 21954
+ 945 8
+ 5 14644
= 21956 21957
all 21958
spec 34 2552 2822
spec 21959 21926 21960
spec 21955 1069 21961
refl 21947
law 21963
subst 21950 21946 21928 21962 21964
+ 14640 1
+ 51 21953
= 21966 21967
spec 15082 2552 15083
spec 21968 21940 21969
subst 21945 21947 21929 21965 21970
* 51 21935
* 1069 21935
+ 21972 21973
* 51 14640
* 929 14640
+ 21975 21976
= 21977 1
+ 21935 21973
+ 14640 21976
= 21980 21966
= 21976 1
+ 1069 21926
+ 1 929
= 930 21984
spec 15 1069 2822
spec 21985 21926 21986
* 1069 2552
+ 20979 21988
* 929 51
* 929 8218
+ 21990 21991
= 21992 1
+ 1069 21988
+ 929 21991
= 21995 930
= 21991 1
* 1 1361
* 5 21998
* 5 13826
* 17 22000
= 22001 1
* 64 1361
spec 20988 1361 20989
* 59 1361
* 69 13826
* 1 13826
= 22006 22007
refl 22005
law 22009
subst 22008 59 64 9501 22010
= 1 22006
spec 10071 1 10072
spec 84 1361 22013
subst 22012 22005 21999 22014 22010
subst 22002 22005 22003 22011 22015
subst 22002 22003 21926 22004 22016
* 17 2552
* 5 22018
* 127 8218
* 17 22020
= 22021 70
= 22020 1
* 2552 17
spec 10184 17 10185
* 70 17
* 163 127
= 22027 2246
refl 22026
law 22029
subst 22028 70 2552 9696 22030
= 1 22027
spec 10070 17 10195
subst 22032 22026 22018 22033 22030
subst 22023 22026 22024 22031 22034
subst 22023 22024 21998 22025 22035
refl 22019
law 22037
subst 22022 22018 21998 22036 22038
spec 11837 2552 11838
subst 21997 22019 21999 22039 22040
subst 21997 21999 21926 22017 22041
refl 21994
law 22043
subst 21996 21988 21926 22042 22044
+ 1 21991
= 21992 22046
spec 53 1069 2822
refl 21989
law 22049
subst 22047 20979 1069 22048 22050
subst 21993 21994 21983 22045 22051
* 929 246
+ 21990 10177
= 22053 22054
* 8384 8
+ 10058 10205
= 22056 22057
all 22058
spec 74 1069 2822
spec 22059 51 22060
spec 22055 2552 22061
subst 21982 21989 21983 22052 22062
subst 21982 21983 21940 21987 22063
refl 21979
law 22065
subst 21981 21973 21940 22064 22066
+ 1 21976
= 21977 22068
= 21975 1
* 51 2552
+ 1233 22071
* 51 8218
+ 1233 22073
= 22074 1
+ 51 22071
+ 51 22073
= 22077 246
spec 56 2552 2822
refl 22076
law 22080
subst 22078 22071 2552 22079 22081
+ 1 22073
= 22074 22083
refl 22072
law 22085
subst 22084 1233 51 8271 22086
subst 22075 22076 21935 22082 22087
spec 15134 2552 15140
subst 22070 22072 21935 22088 22089
refl 21974
law 22091
subst 22069 21972 21935 22090 22092
subst 21978 21979 21941 22067 22093
* 21937 1
+ 55 10177
= 22095 22096
spec 14811 1069 14812
spec 22097 21935 22098
subst 21939 21974 21941 22094 22099
subst 21939 21941 21929 21971 22100
* 21934 432
* 21937 14606
= 22103 22095
= 14606 1
+ 2552 51
+ 1 8218
= 21953 22107
spec 15 2552 2822
spec 22108 51 22109
s 2552
= 1 14643
= 14643 1
+ 2552 0
s 22114
= 14659 208
add0 2552
law 22117
refl 22115
law 22119
subst 22116 22114 2552 22118 22120
addS 2552 0
law 22122
subst 22113 22115 22111 22121 22123
refl 22106
law 22125
subst 22112 22106 22111 22124 22126
= 14606 208
refl 432
law 22129
subst 22128 70 2552 9696 22130
subst 22105 22111 22106 22127 22131
subst 22105 22106 21935 22110 22132
refl 22102
law 22134
subst 22104 432 21935 22133 22135
* 1 14606
= 21931 22137
= 21930 1
+ 1069 51
spec 21985 51 21986
+ 929 51
= 1 22142
= 22142 1
+ 1069 0
s 22145
+ 929 0
s 22147
= 22148 208
add0 1069
law 22150
refl 22146
law 22152
subst 22149 22145 1069 22151 22153
addS 1069 0
law 22155
subst 22144 22146 1070 22154 22156
refl 22140
law 22158
subst 22143 22140 1070 22157 22159
= 21930 208
refl 437
law 22162
subst 22161 69 1069 9577 22163
subst 22139 1070 22140 22160 22164
subst 22139 22140 21934 22141 22165
refl 438
law 22167
subst 22138 437 21934 22166 22168
subst 21933 22102 21936 22136 22169
subst 21933 21936 21929 22101 22170
subst 21932 438 21929 22171 22168
+ 21928 51
+ 8218 929
+ 21942 22174
+ 22175 51
= 22176 1
+ 51 21927
+ 21926 22178
+ 21942 246
+ 51 21951
= 22180 22181
* 17 20707
+ 22183 8
+ 22183 1
+ 5 22185
= 22184 22186
all 22187
spec 34 21926 2822
spec 22188 51 22189
spec 22182 21927 22190
+ 21927 51
+ 21926 22192
+ 22174 51
+ 21942 22194
= 22195 21951
= 22194 1
+ 2552 21934
+ 8218 246
= 22199 21967
spec 21959 51 21960
spec 22200 1069 22201
+ 2552 22140
+ 8218 22142
= 22204 21953
refl 22203
law 22206
subst 22205 22140 21934 22141 22207
+ 22174 1
+ 8218 930
= 22209 22210
+ 945 5
+ 22212 1
= 22213 21956
all 22214
spec 23 2552 2822
spec 22215 1069 22216
spec 22211 51 22217
subst 22197 22203 22198 22208 22218
subst 22197 22198 22178 22202 22219
refl 22193
law 22221
subst 22196 22192 22178 22220 22222
+ 22175 1
+ 21942 22209
= 22224 22225
+ 22183 5
+ 22227 1
= 22228 22184
all 22229
spec 23 21926 2822
spec 22230 21927 22231
spec 22226 51 22232
subst 22177 22193 22179 22223 22233
subst 22177 22179 21929 22191 22234
s 21928
= 1 22176
+ 21928 0
s 22238
+ 22175 0
s 22240
= 22241 208
add0 21928
law 22243
refl 22239
law 22245
subst 22242 22238 21928 22244 22246
addS 21928 0
law 22248
subst 22177 22239 22236 22247 22249
refl 22173
law 22251
subst 22237 22173 22236 22250 22252
= 21923 208
= 21922 1
* 1 1069
+ 22256 5
+ 1 22257
* 17 22258
* 5 929
+ 22260 17
+ 5 22261
* 127 22262
= 22263 1
* 17 22257
+ 70 22265
* 127 22261
+ 163 22267
= 22268 1
+ 2552 22265
+ 8218 22267
= 22271 21953
= 22267 1
* 17 22256
+ 22274 69
* 127 22260
+ 22276 378
= 22277 1
+ 21926 69
+ 21942 378
= 22280 21951
refl 22279
law 22282
subst 22281 69 1069 9577 22283
+ 1 378
= 22277 22285
= 22276 1
* 17 1069
* 1 22288
* 5 21349
= 22290 59
= 21349 1
* 1069 17
spec 11837 17 11838
* 69 17
= 21355 2246
refl 22295
law 22297
subst 22296 69 1069 9577 22298
= 1 21355
spec 11847 17 11848
subst 22300 22295 22288 22301 22298
subst 22292 22295 22293 22299 22302
subst 22292 22293 21925 22294 22303
refl 22289
law 22305
subst 22291 22288 21925 22304 22306
* 2552 1069
spec 10184 1069 10185
* 70 1069
* 163 929
= 22311 10148
refl 22310
law 22313
subst 22312 70 2552 9696 22314
= 1 22311
spec 10070 1069 10195
subst 22316 22310 22274 22317 22314
subst 22287 22310 22308 22315 22318
subst 22287 22308 22289 22309 22319
subst 22287 22289 21926 22307 22320
refl 22275
law 22322
subst 22286 22274 21926 22321 22323
subst 22278 22279 21940 22284 22324
+ 22260 1
* 127 22326
+ 22276 268
= 22327 22328
spec 20894 22256 20895
spec 22329 5 22330
subst 22273 22275 21940 22325 22331
refl 22270
law 22333
subst 22272 22265 21940 22332 22334
+ 1 22267
= 22268 22336
refl 22266
law 22338
subst 22337 70 2552 9696 22339
subst 22269 22270 21946 22335 22340
spec 20894 1 20895
spec 20122 22257 22342
subst 22264 22266 21946 22341 22343
subst 22264 21946 21928 21962 22344
= 21922 268
= 21921 1
+ 22257 1
+ 22261 5
= 22349 1
+ 22256 13
+ 22260 8
+ 5 22326
= 22352 22353
* 17 8384
+ 22355 8
+ 22355 1
+ 5 22357
= 22356 22358
all 22359
spec 34 22256 2822
spec 22360 1 22361
spec 22354 5 22362
+ 22256 8
+ 22260 18
= 22365 22326
refl 22364
law 22367
subst 22366 8 13 12533 22368
+ 22261 1
+ 22260 25
= 22370 22371
+ 22355 5
+ 22373 1
= 22374 22356
all 22375
spec 23 22256 2822
spec 22376 5 22377
spec 22372 1 22378
subst 22350 22364 22351 22369 22379
subst 22350 22351 22258 22363 22380
= 21921 13
= 21920 1
* 5 21935
* 17 14640
= 22385 1
+ 5 22256
spec 10849 22256 10850
* 5 2552
+ 15098 22389
* 17 8218
+ 9609 22391
= 22392 1
+ 5 22389
+ 17 22391
= 22395 25
= 22391 1
* 64 17
spec 20988 17 20989
* 59 17
* 69 127
= 22401 2246
refl 22400
law 22403
subst 22402 59 64 9501 22404
= 1 22401
spec 84 17 22013
subst 22406 22400 22389 22407 22404
subst 22397 22400 22398 22405 22408
subst 22397 22398 22256 22399 22409
refl 22394
law 22411
subst 22396 22389 22256 22410 22412
+ 1 22391
= 22392 22414
refl 22390
law 22416
subst 22415 15098 5 5448 22417
subst 22393 22394 22387 22413 22418
spec 20138 2552 20139
subst 22386 22390 22387 22419 22420
subst 22386 22387 22257 22388 22421
= 21920 70
refl 433
law 22424
subst 22423 432 21935 22133 22425
subst 22383 22384 22257 22422 22426
refl 434
law 22428
subst 22382 433 22257 22427 22429
subst 22347 22348 22258 22381 22430
refl 435
law 22432
subst 22346 434 22258 22431 22433
subst 22255 22259 21928 22345 22434
refl 436
law 22436
subst 22254 435 21928 22435 22437
subst 21924 22236 22173 22253 22438
subst 21924 22173 21929 22235 22439
subst 21924 21929 438 22172 22440
gen 22441
gen 22442
gen 22443
mp 442 21919 22444
intro 22445
* 878 5
* 8012 1
s 22448
= 22447 22449
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
= 58 394
imp 22457 89
all 22458
spec 18448 208 2822
spec 250 1 2822
mp 250 22460 22461
spec 10347 127 10348
+ 208 5
= 22464 17
spec 451 5 2822
+ 6 17
= 22467 1
+ 51 13
+ 183 5
= 1 22470
= 22470 1
+ 5733 5
= 22473 1
+ 51 18
= 22475 246
refl 15080
law 22477
subst 22476 8 13 12533 22478
spec 15498 1 15499
subst 22474 15080 22469 22479 22480
= 22470 13
refl 7
law 22483
subst 22482 6 14807 15552 22484
subst 22472 15079 22469 22481 22485
subst 22471 7 22469 22486 22484
+ 246 5
spec 15081 5 15084
= 22467 42
refl 22464
law 22491
subst 22490 208 246 14511 22492
subst 22468 22488 22469 22489 22493
subst 22468 22469 7 22487 22494
subst 22468 7 17 2822 22495
mp 22465 22466 22496
intro 22497
mp 453 22463 22498
mp 13893 22499 2822
mp 786 22462 22500
* 8437 5
s 21842
= 22502 22503
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
* 878 1
* 877 877
* 877 22512
s 22513
= 22511 22514
imp 22515 89
all 22516
= 246 877
imp 22518 89
all 22519
imp 22520 89
spec 376 410 2822
= 246 598
imp 22523 89
all 22524
imp 22525 89
imp 259 22526
imp 17645 22527
spec 266 183 2822
spec 22528 394 22529
mp 17641 22530 19694
mp 10424 22531 2822
mp 22521 22522 22532
* 16409 5
s 21827
= 22534 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
* 591 8436
* 14152 22543
+ 22544 5
* 8437 22545
= 22546 22503
imp 22547 89
all 22548
imp 22549 89
* 313 877
* 5015 22551
+ 22552 1
spec 22540 22553 2822
* 878 22553
* 8012 22552
s 22556
= 22555 22557
spec 22548 22552 2822
= 22546 1
* 878 22552
+ 22561 22511
* 8437 22544
+ 22563 22502
= 22564 1
+ 22561 22514
* 8436 8436
* 8436 22567
s 22568
+ 22563 22569
= 22570 1
* 543 22552
s 22572
+ 22561 22573
* 913 22544
s 22575
+ 22563 22576
= 22577 1
+ 878 543
* 22579 22552
s 22580
+ 8437 913
* 22582 22544
s 22583
* 1 22544
s 22585
= 22584 22586
= 1 8041
= 8041 1
+ 313 183
* 22590 542
s 22591
+ 591 313
* 22593 549
s 22594
= 22595 1
+ 877 543
s 22597
= 1 22582
+ 8437 1
+ 8436 1
s 22601
= 22600 22602
spec 11 877 2822
spec 22603 543 22604
refl 22579
law 22606
subst 22599 22579 22598 22605 22607
= 22595 208
* 22593 1
+ 601 318
= 22610 22611
+ 593 5
* 22613 1
+ 18997 59
= 22614 22615
all 22616
spec 80 313 2822
spec 22617 183 22618
spec 22612 542 22619
refl 22592
law 22621
subst 22609 22591 22597 22620 22622
subst 22596 22598 22579 22608 22623
s 5557
= 8041 22625
+ 313 17
s 22627
= 1 22593
addS 313 17
law 22630
refl 22590
law 22632
subst 22629 22590 22628 22631 22633
= 593 208
+ 591 127
= 1 22636
refl 22627
law 22638
subst 22637 22627 142 2822 22639
refl 591
law 22641
subst 22635 142 22627 22640 22642
subst 20265 22628 22590 22634 22643
refl 8012
law 22645
subst 22626 591 22590 22644 22646
subst 22589 22592 22579 22624 22647
subst 22588 8012 22579 22648 22646
refl 22581
law 22650
subst 22587 22579 8012 22649 22651
+ 22561 22572
s 22653
+ 22563 22575
s 22655
= 22656 208
= 1 22583
* 22582 1
* 8437 1
* 913 1
+ 22660 22661
= 22659 22662
+ 16409 5
* 22664 1
* 16409 1
+ 22666 59
= 22665 22667
all 22668
spec 80 878 2822
spec 22669 543 22670
spec 22663 22552 22671
refl 22580
law 22673
subst 22658 22580 22653 22672 22674
refl 22654
law 22676
subst 22657 22653 22580 22675 22677
addS 22561 22572
law 22679
subst 22578 22654 22581 22678 22680
subst 22578 22581 22557 22652 22681
+ 22563 208
= 22570 22683
= 1 22575
= 22575 1
* 183 5015
* 542 22551
* 22687 22688
* 549 22543
* 1 22690
= 22691 22568
* 313 14152
= 1 22693
= 22693 1
* 313 17700
* 591 14143
= 22697 601
refl 22696
law 22699
subst 22698 17700 542 2822 22700
+ 22260 8218
+ 1069 22702
+ 5 22703
= 1 22697
= 22697 1
+ 5 1069
* 5735 22707
* 5791 20689
= 22709 1
+ 22707 22702
+ 20689 1
+ 17 930
= 22712 22713
spec 15411 1069 15412
spec 22714 22702 22715
* 51 22707
* 127 22707
+ 22717 22718
* 51 20689
* 142 20689
+ 22720 22721
= 22722 1
+ 22707 22718
+ 20689 22721
= 22725 22712
= 22721 1
+ 8218 22260
spec 14646 22260 14647
* 127 1069
+ 163 22730
* 142 929
+ 161 22732
= 22733 1
+ 8218 22730
+ 945 22732
= 22736 14644
= 22732 1
* 5 378
* 17 751
= 22740 70
refl 22739
law 22742
subst 22741 378 929 8390 22743
* 8218 17
spec 10067 17 10073
* 163 17
* 161 127
= 22748 2246
refl 22747
law 22750
subst 22749 163 8218 8387 22751
= 1 22748
spec 10082 17 10083
subst 22753 22747 22730 22754 22751
subst 22738 22747 22745 22752 22755
subst 22738 22745 22739 22746 22756
subst 22738 22739 22260 22744 22757
refl 22735
law 22759
subst 22737 22730 22260 22758 22760
+ 1 22732
= 22733 22762
refl 22731
law 22764
subst 22763 163 8218 8387 22765
subst 22734 22735 22728 22761 22766
* 142 25
+ 161 1620
= 22768 22769
* 394 8
+ 1586 1588
= 22771 22772
all 22773
spec 74 127 2822
spec 22774 5 22775
spec 22770 1069 22776
subst 22727 22731 22728 22767 22777
subst 22727 22728 22702 22729 22778
refl 22724
law 22780
subst 22726 22718 22702 22779 22781
+ 1 22721
= 22722 22783
= 22720 1
* 51 1069
+ 1952 22786
+ 6510 21427
= 22788 1
+ 5 22786
+ 17 21427
= 22791 25
spec 56 1069 2822
refl 22790
law 22794
subst 22792 22786 1069 22793 22795
+ 1 21427
= 22788 22797
refl 22787
law 22799
subst 22798 1952 5 14799 22800
subst 22789 22790 22707 22796 22801
spec 21447 1069 21448
subst 22785 22787 22707 22802 22803
refl 22719
law 22805
subst 22784 22717 22707 22804 22806
subst 22723 22724 22711 22782 22807
spec 14806 22707 14813
subst 22710 22719 22711 22808 22809
subst 22710 22711 22704 22716 22810
* 5735 17700
* 5791 14143
= 22813 14804
= 14143 1
* 5733 5
* 5735 17
= 22817 1
+ 1952 69
+ 6510 378
= 22820 1
+ 5 69
+ 17 378
= 22823 25
refl 22822
law 22825
subst 22824 69 1069 9577 22826
= 22820 22285
refl 22819
law 22829
subst 22828 1952 5 14799 22830
subst 22821 22822 22707 22827 22831
= 21521 21524
spec 14811 17 14812
spec 22833 5 22834
subst 22818 22819 22707 22832 22835
= 14143 2552
refl 17700
law 22838
subst 22837 183 5733 5781 22839
subst 22815 22816 22707 22836 22840
refl 22812
law 22842
subst 22814 17700 22707 22841 22843
* 1 14143
= 22697 22845
subst 22846 313 5735 14833 22700
subst 22706 22812 22708 22844 22847
subst 22706 22708 22704 22811 22848
subst 22705 22696 22704 22849 22700
* 5733 14782
+ 17 945
* 5735 22852
= 22853 1
+ 1069 22260
+ 14782 22855
+ 929 22355
+ 22852 22857
= 22858 1
+ 8218 22855
+ 5 22860
+ 945 22857
+ 17 22862
= 22863 25
= 22862 1
+ 1069 22728
+ 945 22355
+ 929 22867
= 22868 930
refl 22866
law 22870
subst 22869 22728 22702 22729 22871
+ 945 930
+ 929 14644
= 22873 22874
+ 2086 8
+ 2086 1
+ 5 22877
= 22876 22878
all 22879
spec 34 8218 2822
spec 22880 1069 22881
spec 22875 22260 22882
subst 22865 22866 22703 22872 22883
refl 22861
law 22885
subst 22864 22860 22703 22884 22886
+ 22852 1
+ 17 14644
= 22888 22889
spec 15411 8218 15412
spec 22890 22855 22891
subst 22859 22861 22704 22887 22892
* 51 14782
* 17 14782
+ 22894 22895
* 51 22852
* 127 22852
+ 22897 22898
= 22899 1
+ 14782 22895
+ 22852 22898
= 22902 22888
= 22898 1
+ 69 22391
* 127 945
+ 378 22906
= 22907 1
+ 1069 22391
+ 929 22906
= 22910 930
= 22906 1
* 1069 127
spec 11837 127 11838
* 378 142
= 22915 3652
refl 22401
law 22917
subst 22916 69 1069 9577 22918
= 1 22915
spec 11847 127 11848
subst 22920 22401 22391 22921 22918
subst 22912 22401 22913 22919 22922
subst 22912 22913 22260 22914 22923
refl 22909
law 22925
subst 22911 22391 22260 22924 22926
+ 1 22906
= 22907 22928
refl 22905
law 22930
subst 22929 69 1069 9577 22931
subst 22908 22909 22855 22927 22932
* 127 25
+ 378 268
= 22934 22935
spec 20894 5 20895
spec 22936 8218 22937
subst 22904 22905 22855 22933 22938
refl 22901
law 22940
subst 22903 22895 22855 22939 22941
+ 1 22898
= 22899 22943
= 22897 1
+ 1952 22073
* 51 945
+ 6510 22947
= 22948 1
+ 5 22073
+ 17 22947
= 22951 25
spec 56 8218 2822
refl 22950
law 22954
subst 22952 22073 8218 22953 22955
+ 1 22947
= 22948 22957
refl 22946
law 22959
subst 22958 1952 5 14799 22960
subst 22949 22950 14782 22956 22961
spec 21447 8218 21448
subst 22945 22946 14782 22962 22963
refl 22896
law 22965
subst 22944 22894 14782 22964 22966
subst 22900 22901 22856 22942 22967
spec 22833 14782 22834
subst 22854 22896 22856 22968 22969
subst 22854 22856 22704 22893 22970
* 5733 5015
* 5735 14152
= 22973 21521
refl 22972
law 22975
subst 22974 5015 14782 14837 22976
* 1 14152
= 22693 22978
refl 22687
law 22980
subst 22979 183 5733 5781 22981
subst 22695 22972 22851 22977 22982
subst 22695 22851 22704 22971 22983
subst 22695 22704 22696 22850 22984
subst 22695 22696 877 22701 22985
subst 22694 22687 877 22986 22981
* 8436 1
= 22988 22568
= 1 22690
= 22690 1
* 542 313
* 22992 877
* 549 591
* 22994 8436
* 1 8436
= 22995 22996
spec 11718 313 11719
refl 22993
law 22999
subst 22997 22992 877 22998 23000
= 1 22995
* 22994 1
* 549 601
= 23003 23004
spec 11744 313 11745
spec 23005 877 23006
subst 23002 22993 22688 23007 23000
subst 22991 22993 22512 23001 23008
refl 22688
law 23010
subst 22990 22688 22512 23009 23011
refl 22513
law 23013
subst 22989 22512 22688 23012 23014
subst 22692 877 22687 22987 23015
* 14152 1
* 913 23017
* 22693 2936
= 23018 23019
* 7996 59
* 598 3036
= 23021 23022
all 23023
* 6424 59
* 2219 70
= 23025 23026
all 23027
all 23028
spec 384 183 2822
spec 23029 542 23030
spec 23024 5015 23031
spec 23020 22551 23032
subst 22686 22689 22513 23016 23033
refl 22572
law 23035
subst 22685 22572 22513 23034 23036
refl 22566
law 23038
subst 22684 22513 22572 23037 23039
subst 22571 22574 22557 22682 23040
+ 22563 1
= 22564 23042
refl 22562
law 23044
subst 23043 22511 22514 2822 23045
subst 22565 22566 22557 23041 23046
+ 22544 1
* 8437 23048
+ 22563 22660
= 23049 23050
* 16409 8
+ 22534 22666
= 23052 23053
all 23054
spec 74 878 2822
spec 23055 22552 23056
spec 23051 1 23057
subst 22560 22562 22557 23047 23058
mp 22558 22559 23059
intro 23060
mp 22550 22554 23061
intro 23062
mp 22542 2822 23063
intro 23064
gen 23065
mp 22517 22533 23066
intro 23067
dne 23068
mp 22510 2822 23069
intro 23070
gen 23071
mp 22459 22501 23072
intro 23073
dne 23074
mp 22456 2822 23075
intro 23076
gen 23077
mp 408 2822 23078
intro 23079
dne 23080
intro 23081
intro 23082
intro 23083
intro 23084
gen 23085
gen 23086
gen 23087
gen 23088
mp 431 22446 23089
intro 23090
* 751 69
= 23092 1
* 127 83
* 127 69
* 142 23095
= 23096 1
* 127 20987
* 161 163
= 1 23099
spec 10082 70 10083
refl 380
law 23102
subst 23100 380 23098 23101 23103
= 23096 1620
= 23095 1
* 17 163
= 1 23107
= 23107 1
= 23107 70
refl 20987
law 23111
subst 23110 70 2552 9696 23112
subst 23109 22389 22256 22410 23113
subst 23108 20987 22256 23114 23112
* 17 64
= 22730 1
* 1 69
= 22739 59
refl 23118
law 23120
subst 23119 69 1069 9577 23121
* 2552 5
spec 10184 5 10185
* 70 5
= 22747 2552
refl 23125
law 23127
subst 23126 70 2552 9696 23128
= 1 22747
spec 10070 5 10195
subst 23130 23125 23116 23131 23128
subst 23117 23125 23123 23129 23132
subst 23117 23123 23118 23124 23133
subst 23117 23118 22256 23122 23134
= 23095 268
refl 83
law 23137
subst 23136 59 64 9501 23138
subst 23106 23116 22256 23135 23139
subst 23106 22256 20987 23115 23140
refl 23094
law 23142
subst 23105 83 20987 23141 23143
subst 23097 23098 380 23104 23144
spec 21363 59 21364
subst 23093 23094 380 23145 23146
gen 23147
gen 23148
gen 23149
gen 23150
mp 385 23091 23151
intro 23152
* 17 1361
s 23154
= 13080 23155
imp 23156 89
all 23157
imp 23158 89
s 59
* 6 23160
= 23161 371
spec 23157 23160 2822
s 64
* 208 23164
* 1 13620
s 23166
= 23165 23167
* 6 5
s 23169
* 7656 23170
= 23171 1
+ 13620 23166
+ 13620 23173
+ 13620 23174
+ 1 23175
+ 1 23176
+ 1 23177
+ 51 23178
+ 51 23179
* 208 14103
s 23181
* 6 1243
s 23183
= 1 23184
= 23184 1
+ 23179 51
+ 369 370
+ 369 23188
+ 369 23189
+ 5 23190
+ 5 23191
+ 5 23192
+ 51 23193
+ 23194 51
= 23195 1
+ 23178 51
+ 51 23197
+ 23193 51
+ 51 23199
= 23200 246
= 23199 1
+ 51 23177
+ 1 23203
spec 21477 23177 21479
+ 23177 51
+ 1 23206
+ 23192 51
+ 5 23208
= 23209 8
= 23208 1
+ 51 23176
+ 1 23212
spec 21477 23176 21479
+ 23176 51
+ 1 23215
+ 23191 51
+ 5 23217
= 23218 8
= 23217 1
+ 51 23175
+ 1 23221
spec 21477 23175 21479
+ 23175 51
+ 1 23224
+ 23190 51
+ 5 23226
= 23227 8
= 23226 1
+ 51 23174
+ 13620 23230
+ 369 246
= 23232 15202
spec 15193 51 15194
spec 23233 23174 23234
+ 23174 51
+ 13620 23236
+ 23189 51
+ 369 23238
= 23239 1249
= 23238 1
+ 51 23173
+ 13620 23242
spec 23233 23173 23234
+ 23173 51
+ 13620 23245
+ 23188 51
+ 369 23247
= 23248 1249
= 23247 1
+ 51 23166
+ 13620 23251
spec 23233 23166 23234
+ 23166 51
+ 13620 23254
+ 370 51
+ 369 23256
= 23257 1249
+ 370 1
+ 1 370
= 23259 23260
spec 15 23166 2822
spec 23261 51 23262
refl 23255
law 23264
subst 23258 23254 23251 23263 23265
+ 23188 1
+ 369 23259
= 23267 23268
+ 1361 5
+ 23270 1
= 23271 15190
all 23272
spec 23 13620 2822
spec 23273 23166 23274
spec 23269 51 23275
subst 23250 23255 23252 23266 23276
subst 23250 23252 23242 23253 23277
refl 23246
law 23279
subst 23249 23245 23242 23278 23280
+ 23189 1
+ 369 23267
= 23282 23283
spec 23273 23173 23274
spec 23284 51 23285
subst 23241 23246 23243 23281 23286
subst 23241 23243 23230 23244 23287
refl 23237
law 23289
subst 23240 23236 23230 23288 23290
+ 23190 1
+ 369 23282
= 23292 23293
spec 23273 23174 23274
spec 23294 51 23295
subst 23229 23237 23231 23291 23296
subst 23229 23231 23221 23235 23297
refl 23225
law 23299
subst 23228 23224 23221 23298 23300
+ 23191 1
+ 5 23292
= 23302 23303
spec 22 23175 20058
spec 23304 51 23305
subst 23220 23225 23222 23301 23306
subst 23220 23222 23212 23223 23307
refl 23216
law 23309
subst 23219 23215 23212 23308 23310
+ 23192 1
+ 5 23302
= 23312 23313
spec 22 23176 20058
spec 23314 51 23315
subst 23211 23216 23213 23311 23316
subst 23211 23213 23203 23214 23317
refl 23207
law 23319
subst 23210 23206 23203 23318 23320
+ 23193 1
+ 5 23312
= 23322 23323
spec 22 23177 20058
spec 23324 51 23325
subst 23202 23207 23204 23321 23326
subst 23202 23204 23179 23205 23327
refl 23198
law 23329
subst 23201 23197 23179 23328 23330
+ 23194 1
+ 51 23322
= 23332 23333
spec 15082 23178 15083
spec 23334 51 23335
subst 23196 23198 23180 23331 23336
s 23179
= 1 23195
+ 23179 0
s 23340
+ 23194 0
s 23342
= 23343 208
add0 23179
law 23345
refl 23341
law 23347
subst 23344 23340 23179 23346 23348
addS 23179 0
law 23350
subst 23196 23341 23338 23349 23351
refl 23187
law 23353
subst 23339 23187 23338 23352 23354
= 23184 208
= 23183 1
* 246 15073
+ 5 369
+ 5 23359
+ 51 23360
* 14807 23361
= 23362 1
+ 1 23174
+ 15073 23364
+ 5 23189
+ 23361 23366
= 23367 1
+ 15072 23364
+ 51 23369
+ 23360 23366
+ 51 23371
= 23372 246
= 23371 1
+ 15071 23364
+ 1 23375
+ 23359 23366
+ 5 23377
= 23378 8
= 23377 1
+ 13620 23364
+ 1 23381
+ 369 23366
+ 5 23383
= 23384 8
spec 15189 23174 15195
refl 23382
law 23387
subst 23385 23381 23176 23386 23388
+ 23359 1
= 23390 15188
spec 22 13620 20058
spec 23391 23364 23392
subst 23380 23382 23177 23389 23393
refl 23376
law 23395
subst 23379 23375 23177 23394 23396
+ 23360 1
+ 5 23390
= 23398 23399
spec 22 15071 20058
spec 23400 23364 23401
subst 23374 23376 23178 23397 23402
refl 23370
law 23404
subst 23373 23369 23178 23403 23405
+ 23361 1
+ 51 23398
= 23407 23408
spec 15082 15072 15083
spec 23409 23364 23410
subst 23368 23370 23179 23406 23411
* 51 15073
* 1 15073
+ 23413 23414
* 51 23361
* 5 23361
+ 23416 23417
= 23418 1
+ 15073 23414
+ 23361 23417
= 23421 23407
= 23417 1
* 1 15072
+ 52 23424
* 5 23360
+ 15098 23426
= 23427 1
+ 1 23424
+ 5 23426
= 23430 8
= 23426 1
* 1 15071
+ 13620 23433
* 5 23359
+ 369 23435
= 23436 1249
* 5 8
+ 369 59
= 23438 23439
spec 73 1 15109
spec 23440 13620 23441
refl 23434
law 23443
subst 23437 23433 23173 23442 23444
spec 23440 15071 23441
subst 23432 23434 23174 23445 23446
refl 23429
law 23448
subst 23431 23424 23174 23447 23449
+ 1 23426
= 23427 23451
refl 23425
law 23453
subst 23452 52 1 15102 23454
subst 23428 23429 23364 23450 23455
spec 15108 15072 15110
subst 23423 23425 23364 23456 23457
refl 23420
law 23459
subst 23422 23414 23364 23458 23460
+ 1 23417
= 23418 23462
= 23416 1
* 51 15072
+ 1233 23465
* 51 23360
+ 1233 23467
= 23468 1
+ 51 23465
+ 51 23467
= 23471 246
= 23467 1
* 51 15071
+ 55 23474
* 51 23359
+ 1952 23476
= 23477 1
+ 1 23474
+ 5 23476
= 23480 8
= 23476 1
* 51 13620
+ 55 23483
* 51 369
+ 1952 23485
= 23486 1
+ 1 23483
+ 5 23485
= 23489 8
spec 56 13620 2822
refl 23488
law 23492
subst 23490 23483 13620 23491 23493
+ 1 23485
= 23486 23495
refl 23484
law 23497
subst 23496 55 1 14504 23498
subst 23487 23488 15071 23494 23499
spec 15138 1 15139
spec 15137 13620 23501
subst 23482 23484 15071 23500 23502
refl 23479
law 23504
subst 23481 23474 15071 23503 23505
+ 1 23476
= 23477 23507
refl 23475
law 23509
subst 23508 55 1 14504 23510
subst 23478 23479 15072 23506 23511
spec 15137 15071 23501
subst 23473 23475 15072 23512 23513
refl 23470
law 23515
subst 23472 23465 15072 23514 23516
+ 1 23467
= 23468 23518
refl 23466
law 23520
subst 23519 1233 51 8271 23521
subst 23469 23470 15073 23517 23522
spec 15134 15072 15140
subst 23464 23466 15073 23523 23524
refl 23415
law 23526
subst 23463 23413 15073 23525 23527
subst 23419 23420 23365 23461 23528
spec 14810 15073 15147
subst 23363 23415 23365 23529 23530
subst 23363 23365 23179 23412 23531
* 246 14103
* 14807 1243
= 23534 14808
refl 23533
law 23536
subst 23535 14103 15073 15163 23537
* 1 1243
= 23183 23539
refl 23181
law 23541
subst 23540 208 246 14511 23542
subst 23357 23533 23358 23538 23543
subst 23357 23358 23179 23532 23544
refl 23182
law 23546
subst 23356 23181 23179 23545 23547
subst 23186 23338 23187 23355 23548
subst 23186 23187 23180 23337 23549
subst 23185 23182 23180 23550 23547
+ 51 246
+ 51 15071
* 23552 23553
+ 51 14807
+ 51 23359
* 23555 23556
= 23557 1
+ 1 23364
+ 51 23559
+ 23553 23560
+ 5 23366
+ 51 23562
+ 23556 23563
= 23564 1
+ 15071 23560
+ 51 23566
+ 23359 23563
+ 51 23568
= 23569 246
= 23568 1
+ 13620 23560
+ 1 23572
+ 369 23563
+ 5 23574
= 23575 8
= 23574 1
+ 13620 23559
+ 51 23578
+ 369 23562
+ 51 23580
= 23581 246
= 23580 1
spec 15189 23364 15195
subst 23583 23382 23177 23389 23584
refl 23579
law 23586
subst 23582 23578 23177 23585 23587
spec 23233 23559 23234
subst 23577 23579 23203 23588 23589
refl 23573
law 23591
subst 23576 23572 23203 23590 23592
spec 23391 23560 23392
subst 23571 23573 23204 23593 23594
subst 23571 23204 23179 23205 23595
refl 23567
law 23597
subst 23570 23566 23179 23596 23598
+ 23556 1
+ 51 23390
= 23600 23601
spec 15082 15071 15083
spec 23602 23560 23603
subst 23565 23567 23180 23599 23604
* 51 23553
* 246 23553
+ 23606 23607
* 51 23556
* 14807 23556
+ 23609 23610
= 23611 1
+ 23553 23607
+ 23556 23610
= 23614 23600
= 23610 1
+ 1 23173
+ 23553 23617
+ 5 23188
+ 23556 23619
= 23620 1
+ 15071 23617
+ 51 23622
+ 23359 23619
+ 51 23624
= 23625 246
= 23624 1
+ 13620 23617
+ 1 23628
+ 369 23619
+ 5 23630
= 23631 8
spec 15189 23173 15195
refl 23629
law 23634
subst 23632 23628 23364 23633 23635
spec 23391 23617 23392
subst 23627 23629 23559 23636 23637
refl 23623
law 23639
subst 23626 23622 23559 23638 23640
spec 23602 23617 23603
subst 23621 23623 23560 23641 23642
* 1 23553
+ 23606 23644
* 5 23556
+ 23609 23646
= 23647 1
+ 23553 23644
+ 23556 23646
= 23650 23600
= 23646 1
+ 52 23433
+ 15098 23435
= 23654 1
+ 1 23433
+ 5 23435
= 23657 8
refl 23656
law 23659
subst 23658 23433 23173 23442 23660
+ 1 23435
= 23654 23662
refl 23653
law 23664
subst 23663 52 1 15102 23665
subst 23655 23656 23617 23661 23666
spec 15108 15071 15110
subst 23652 23653 23617 23667 23668
refl 23649
law 23670
subst 23651 23644 23617 23669 23671
+ 1 23646
= 23647 23673
= 23609 1
+ 1233 23474
+ 1233 23476
= 23677 1
+ 51 23474
+ 51 23476
= 23680 246
refl 23679
law 23682
subst 23681 23474 15071 23503 23683
= 23677 23507
refl 23676
law 23686
subst 23685 1233 51 8271 23687
subst 23678 23679 23553 23684 23688
spec 15134 15071 15140
subst 23675 23676 23553 23689 23690
refl 23645
law 23692
subst 23674 23606 23553 23691 23693
subst 23648 23649 23618 23672 23694
spec 14810 23553 15147
subst 23616 23645 23618 23695 23696
subst 23616 23618 23560 23643 23697
refl 23613
law 23699
subst 23615 23607 23560 23698 23700
+ 1 23610
= 23611 23702
refl 23608
law 23704
subst 23703 23606 23553 23691 23705
subst 23612 23613 23561 23701 23706
* 23555 1
+ 55 14808
= 23708 23709
spec 14811 246 14812
spec 23710 23553 23711
subst 23558 23608 23561 23707 23712
subst 23558 23561 23180 23605 23713
* 208 1
s 23715
* 23552 23716
* 23555 23170
= 23718 23708
= 23170 1
+ 15071 51
+ 23359 51
= 23722 1
+ 1 15165
spec 21477 13620 21479
+ 1 15210
+ 5 15212
= 23727 8
refl 23726
law 23729
subst 23728 15210 15165 15211 23730
spec 23391 51 23392
subst 23723 23726 23724 23731 23732
subst 23723 23724 23553 23725 23733
s 15071
= 1 23722
+ 15071 0
s 23737
+ 23359 0
s 23739
= 23740 208
add0 15071
law 23742
refl 23738
law 23744
subst 23741 23737 15071 23743 23745
addS 15071 0
law 23747
subst 23723 23738 23735 23746 23748
refl 23721
law 23750
subst 23736 23721 23735 23749 23751
= 23170 208
= 23169 1
* 246 1
* 14807 5
= 23756 1
+ 55 13620
+ 1952 369
= 23759 15100
refl 23758
law 23761
subst 23760 55 1 14504 23762
spec 14810 1 15147
subst 23757 23758 15071 23763 23764
= 23169 64
refl 23715
law 23767
subst 23766 208 246 14511 23768
subst 23754 23755 15071 23765 23769
refl 23716
law 23771
subst 23753 23715 15071 23770 23772
subst 23720 23735 23721 23752 23773
subst 23720 23721 23553 23734 23774
refl 23717
law 23776
subst 23719 23716 23553 23775 23777
* 1 23170
= 23171 23779
s 208
= 7656 1
+ 246 51
+ 14807 51
= 23784 1
+ 51 8298
+ 51 14486
= 23787 246
refl 23786
law 23789
subst 23788 8298 246 14485 23790
spec 15081 51 15084
subst 23785 23786 23552 23791 23792
s 246
= 1 23784
+ 246 0
s 23796
+ 14807 0
s 23798
= 23799 208
add0 246
law 23801
refl 23797
law 23803
subst 23800 23796 246 23802 23804
addS 246 0
law 23806
subst 23785 23797 23794 23805 23807
refl 23783
law 23809
subst 23795 23783 23794 23808 23810
= 7656 208
refl 23781
law 23813
subst 23812 208 246 14511 23814
subst 23782 23794 23783 23811 23815
subst 23782 23783 23552 23793 23816
* 23781 23716
refl 23818
law 23819
subst 23780 23781 23552 23817 23820
subst 23172 23717 23554 23778 23821
subst 23172 23554 23180 23714 23822
subst 23172 23180 23182 23551 23823
subst 23168 208 5 13075 23824
mp 23162 23163 23825
intro 23826
mp 23159 2822 23827
intro 23828
gen 23829
mp 211 13068 23830
intro 23831
dne 23832
intro 23833
gen 23834
mp 377 23153 23835
intro 23836
spec 213 1 2822
mp 207 23838 11240
intro 23839
gen 23840
mp 368 23837 23841
intro 23842
imp 346 89
all 23844
= 18816 17
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 646 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
* 208 5
spec 330 23856 2822
spec 23855 17 23857
imp 654 89
all 23859
imp 23860 89
spec 23859 1 2822
imp 18823 654
* 411 1
+ 23864 5
= 23865 542
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
imp 1032 23870
imp 23871 89
imp 23872 1041
all 23873
= 339 549
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 337 23879
imp 23880 89
= 549 348
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
imp 337 23886
imp 23887 89
imp 23881 23888
all 23889
all 23890
spec 359 127 2822
spec 23891 17 23892
spec 23874 5 23893
spec 23863 1 23894
mp 346 23895 2822
mp 355 23862 23896
intro 23897
mp 23861 2822 23898
intro 23899
gen 23900
mp 23845 23858 23901
intro 23902
dne 23903
gen 23904
gen 23905
gen 23906
mp 366 23843 23907
intro 23908
mp 345 2822 18946
intro 23910
dne 23911
mp 337 2822 23912
mp 343 2822 2822
intro 23914
intro 23915
mp 345 2822 23916
intro 23917
dne 23918
spec 494 1 2822
= 1 18959
subst 23921 339 142 2822 18967
subst 4271 339 348 18968 23922
mp 349 23920 23923
intro 23924
mp 496 2822 23925
intro 23926
gen 23927
mp 342 23919 23928
intro 23929
dne 23930
mp 352 23913 23931
intro 23932
intro 23933
gen 23934
gen 23935
gen 23936
gen 23937
mp 360 23909 23938
intro 23939
= 319 183
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
imp 317 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 329 23950
all 23951
= 13081 0
imp 23953 89
all 23954
imp 23955 89
imp 23956 89
imp 13079 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
ind 329
+ 58 0
= 23964 0
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
imp 250 23969
imp 23970 89
spec 23960 0 2822
mp 250 2822 22461
* 208 0
+ 23974 0
= 23975 0
spec 23966 0 2822
* 6 0
+ 23978 0
= 23979 1
mul0 208
law 23981
add0 23974
law 23983
subst 23980 23974 0 23982 23984
mp 23976 23977 23985
intro 23986
mp 23968 23973 23987
intro 23988
mp 23971 23972 23989
intro 23990
mp 23962 23963 23991
+ 601 5
= 23993 313
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
imp 8721 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
mp 323 2822 2822
intro 24004
intro 24005
mp 325 2822 24006
intro 24007
dne 24008
+ 18997 5
= 24010 591
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
imp 8765 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
= 6 313
imp 24021 89
= 7370 591
imp 24023 89
all 24024
imp 24025 89
+ 601 183
= 24027 313
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
imp 24026 24032
imp 24033 89
spec 24018 6 2822
imp 15539 89
imp 24036 14996
imp 6620 24037
spec 225 6 2822
spec 24038 313 24039
mp 15741 24040 2822
mp 24022 24041 2822
mp 24026 2822 24042
+ 318 6
= 24044 183
spec 24029 1 2822
+ 598 183
= 24047 1
s 319
s 18989
= 24050 208
refl 24049
law 24052
subst 24051 319 17 2822 24053
addS 318 5
law 24055
subst 24048 24049 183 24054 24056
mp 24045 24046 24057
intro 24058
mp 24031 24043 24059
intro 24060
mp 24034 24035 24061
intro 24062
mp 24020 2822 24063
intro 24064
+ 601 0
= 24066 313
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 17645 24071
imp 24072 89
spec 24018 0 2822
spec 250 127 2822
mp 17645 2822 24075
* 313 208
+ 24077 0
= 24078 183
spec 24068 208 2822
+ 19400 0
= 24081 1
+ 318 313
= 19247 1
+ 64 1
+ 64 183
= 24085 24086
= 1 591
= 1 183
refl 6
law 24090
subst 24089 6 313 2822 24091
refl 313
law 24093
subst 24088 313 6 24092 24094
+ 58 6
refl 24096
law 24097
subst 24087 6 313 24095 24098
subst 24084 24044 183 24057 24099
mulS 313 1
law 24101
add0 24077
law 24103
subst 24082 24077 24083 24102 24104
subst 24082 24083 183 24100 24105
mp 24079 24080 24106
intro 24107
mp 24070 24076 24108
intro 24109
mp 24073 24074 24110
intro 24111
mp 24020 2822 24112
intro 24113
mp 24022 24065 24114
intro 24115
dne 24116
mp 24020 2822 24117
intro 24118
gen 24119
mp 322 24009 24120
intro 24121
dne 24122
intro 24123
mp 325 2822 19139
intro 24125
dne 24126
mp 317 24124 24127
mp 24003 2822 24128
intro 24129
gen 24130
mp 328 2822 24131
intro 24132
dne 24133
intro 24134
gen 24135
mp 23952 23992 24136
gen 24137
mp 331 23940 24138
intro 24139
imp 15001 298
imp 259 24141
all 24142
imp 24143 302
imp 24144 89
imp 24145 89
imp 259 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 310 24151
all 24152
imp 1479 298
imp 259 24154
all 24155
imp 24156 215
imp 24157 89
imp 24158 89
imp 259 24159
imp 24160 89
imp 24161 89
all 24162
imp 24163 89
ind 310
= 59 183
imp 24166 89
all 24167
imp 24168 89
imp 1479 24169
imp 259 24170
all 24171
imp 117 89
imp 24172 24173
imp 24174 89
imp 24175 89
imp 250 24176
imp 24177 89
spec 24162 208 2822
= 246 0
imp 24180 89
all 24181
imp 24182 89
spec 196 0 2822
spec 13029 1 13030
spec 13028 0 24185
mp 259 24186 2822
mp 1479 24187 2822
mp 24183 24184 24188
intro 24189
dne 24190
intro 24191
intro 24192
gen 24193
mp 24172 2822 24194
mp 117 24195 18798
intro 24196
mp 24175 23973 24197
intro 24198
mp 24178 24179 24199
intro 24200
mp 24164 24165 24201
= 8 591
imp 24203 89
all 24204
imp 24205 89
imp 24206 298
imp 259 24207
all 24208
imp 24209 13924
imp 24210 89
imp 24211 89
imp 259 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
* 5 183
= 246 24218
imp 24219 89
all 24220
imp 24221 89
* 17 313
= 59 24223
imp 24224 89
all 24225
imp 24226 89
imp 15001 24227
imp 259 24228
all 24229
= 128 24218
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
imp 24230 24235
imp 24236 89
imp 24237 89
imp 24222 24238
imp 24239 89
spec 24215 15157 2822
spec 266 1 2822
spec 265 6 24242
mp 259 24243 2822
spec 250 5 2822
mp 13024 24244 24245
mp 24222 2822 24246
imp 24089 89
spec 9594 183 9596
imp 393 446
imp 259 24250
spec 24251 1 2822
mp 259 24252 2822
spec 281 17 10340
spec 224 183 14213
mp 15001 24255 2822
mp 24248 24256 2822
mp 317 24254 24257
mp 294 24253 24258
mp 298 24249 24259
mp 24227 2822 24260
intro 24261
= 64 24218
spec 24225 5 2822
= 2552 24223
subst 1205 1 183 2822 5446
* 1 313
= 318 24267
spec 66 183 2822
spec 24268 5 24269
subst 24265 183 1 24266 24270
mp 24263 24264 24271
intro 24272
mp 24227 2822 24273
intro 24274
mp 24248 24262 24275
intro 24276
dne 24277
intro 24278
intro 24279
gen 24280
mp 24230 2822 24281
= 8 24218
imp 24283 89
all 24284
imp 24285 89
spec 14284 1 14285
spec 19627 15157 24287
mp 136 24288 2822
spec 289 1 2822
spec 288 6 24290
mp 13024 24291 24245
mp 24286 24289 24292
mp 24234 24282 24293
intro 24294
mp 24237 24247 24295
intro 24296
mp 24240 24241 24297
intro 24298
intro 24299
mp 136 2822 2822
intro 24301
intro 24302
mp 303 2822 24303
intro 24304
dne 24305
mp 136 24300 24306
intro 24307
mp 301 2822 2822
intro 24309
intro 24310
mp 303 2822 24311
intro 24312
dne 24313
mp 301 24308 24314
intro 24315
mp 304 2822 2822
intro 24317
intro 24318
mp 306 2822 24319
intro 24320
dne 24321
mp 304 24316 24322
intro 24323
mp 306 2822 18324
intro 24325
dne 24326
mp 259 24324 24327
intro 24328
mp 307 24329 2822
mp 24217 2822 24330
intro 24331
gen 24332
mp 309 2822 24333
intro 24334
dne 24335
intro 24336
gen 24337
mp 24153 24202 24338
gen 24339
mp 312 24140 24340
intro 24341
+ 9609 1
= 24343 69
imp 24344 89
all 24345
imp 24346 89
= 25 9609
imp 24348 89
all 24349
imp 24350 89
= 128 20882
imp 24352 89
all 24353
imp 24354 89
+ 20882 1
= 24356 5
imp 24357 89
all 24358
imp 24359 89
imp 24360 136
imp 24355 24361
spec 19628 15098 19629
spec 24362 59 24363
= 5 15098
spec 19491 15098 19492
= 1 9609
refl 15098
law 24368
subst 24367 15098 5 5448 24369
mp 24365 24366 24370
mp 24351 24364 24371
= 24356 163
imp 24373 89
all 24374
imp 24375 89
imp 259 24376
imp 8477 24377
= 162 761
imp 24379 89
all 24380
imp 24381 89
imp 123 24382
imp 13990 24383
all 24384
spec 13918 5 13919
spec 24385 51 24386
spec 24378 1 24387
mp 10236 24388 10254
mp 259 24389 2822
mp 24347 24372 24390
intro 24391
gen 24392
gen 24393
mp 290 24342 24394
intro 24395
+ 5761 1
= 24397 14486
imp 24398 89
all 24399
imp 24400 89
= 5816 18
imp 24402 89
all 24403
imp 24404 89
imp 24405 2503
all 24406
spec 181 5 2822
spec 24407 1 24408
spec 179 51 24409
= 184 14486
imp 24411 89
all 24412
imp 24413 89
= 24397 183
imp 24415 89
all 24416
imp 24417 89
+ 5766 1
= 24419 313
imp 24420 89
all 24421
imp 24422 89
= 24419 5
imp 24424 89
all 24425
imp 24426 89
imp 6620 24427
imp 24423 24428
+ 5803 1
= 24430 17
imp 24431 89
all 24432
imp 24433 89
= 24430 5
imp 24435 89
all 24436
imp 24437 89
imp 123 24438
imp 24434 24439
all 24440
spec 140 14486 2822
spec 24441 6 24442
spec 24429 8298 24443
= 14486 6
imp 15541 24427
spec 125 14486 2822
spec 24446 6 24447
subst 24089 6 14807 15552 24091
subst 15541 14807 6 24449 15403
mp 24445 24448 24450
mp 24418 24444 24451
= 7 14486
imp 24453 89
all 24454
imp 24455 89
spec 13739 8298 13740
mp 188 24457 2822
= 208 8298
spec 14479 8298 14480
subst 14487 8298 246 14485 14501
subst 14478 246 8298 24461 14511
mp 24459 24460 24462
mp 24456 24458 24463
mp 24414 24452 24464
mp 24401 24410 24465
intro 24466
gen 24467
gen 24468
mp 283 24396 24469
intro 24470
= 1620 378
imp 24472 89
all 24473
imp 24474 89
* 127 64
= 24476 69
spec 24473 64 2822
* 142 1069
= 24479 1
* 268 5
* 761 17
= 24482 2552
refl 24481
law 24484
subst 24483 268 17 2822 24485
= 1 24482
spec 5678 5 5684
subst 24487 24481 24476 24488 24485
subst 24480 24481 69 24486 24489
mp 24477 24478 24490
intro 24491
mp 24475 2822 24492
intro 24493
gen 24494
mp 271 2822 24495
intro 24496
dne 24497
intro 24498
gen 24499
gen 24500
gen 24501
mp 280 24471 24502
intro 24503
+ 1233 1
= 24505 69
imp 24506 89
all 24507
imp 24508 89
= 24505 5
imp 24510 89
all 24511
imp 24512 89
imp 24513 259
imp 1237 24514
spec 13029 1233 13030
spec 24515 59 24516
= 51 1233
imp 9416 259
spec 125 51 2822
spec 24519 1233 24520
mp 24518 24521 15265
mp 1237 24517 24522
= 24505 163
imp 24524 89
all 24525
imp 24526 89
imp 259 24527
imp 523 24528
= 19674 761
imp 24530 89
all 24531
imp 24532 89
imp 123 24533
imp 389 24534
all 24535
spec 19689 5 19690
spec 24536 51 24537
spec 24529 1 24538
mp 255 24539 2822
mp 259 24540 2822
mp 24509 24523 24541
intro 24542
intro 24543
gen 24544
gen 24545
mp 267 24504 24546
intro 24547
gen 13036
mp 251 24548 24549
intro 24550
= 236 235
= 235 8372
imp 24553 10390
imp 13893 24554
= 8372 236
imp 24556 767
imp 2503 24557
all 24558
spec 241 5 2822
spec 24559 17 24560
spec 24555 1 24561
mp 405 24562 13928
* 127 6
= 1 24564
refl 235
law 24566
subst 24565 235 236 2822 24567
mp 24552 24563 24568
subst 1399 5 17 24569 3613
mp 37 2822 24570
intro 24571
imp 147 8374
imp 3487 8378
all 24574
spec 241 17 2822
spec 24575 5 24576
spec 24573 1 24577
mp 132 24578 2822
mp 237 24579 2822
mp 37 2822 24580
intro 24581
mp 13923 24572 24582
intro 24583
dne 24584
intro 24585
gen 24586
gen 24587
gen 24588
mp 245 24551 24589
intro 24590
= 15157 0
= 142 143
= 1 14821
refl 5481
law 24595
subst 24594 5481 127 10728 24596
subst 24593 0 1 11238 24597
subst 2884 128 17 2822 24598
intro 24599
= 24085 0
= 20720 0
imp 24602 206
spec 233 64 2822
spec 24603 1 24604
+ 1069 5
= 24606 1
= 1 24218
mulS 1 5
law 24609
refl 15157
law 24611
subst 24608 15157 24085 24610 24612
subst 24607 15157 0 2822 24613
mp 24601 24605 24614
mp 206 24600 24615
intro 24616
+ 24564 15157
+ 24564 0
= 24618 24619
+ 1 24218
= 24621 8280
= 24218 0
imp 24622 24623
+ 1 24223
= 24625 13
= 24223 5
imp 24626 24627
all 24628
spec 46 15157 2822
spec 24629 0 24630
spec 24624 24564 24631
* 142 183
+ 24633 24218
= 24634 1
* 128 6
* 5815 183
= 24637 1
* 17 6
* 127 183
= 24640 1
+ 24633 0
= 1 24642
add0 24564
law 24644
refl 24619
law 24646
subst 24643 24619 24564 24645 24647
= 1 24633
refl 24564
law 24650
subst 24649 24564 24639 2822 24651
subst 24641 24564 24619 24648 24652
= 24637 15556
refl 24636
law 24655
subst 24654 128 17 2822 24656
subst 24638 24639 24619 24653 24657
+ 8218 127
+ 64 24659
+ 1 24660
= 1 24637
* 5762 14807
+ 5 142
* 24664 5733
= 24665 1
+ 1 64
+ 24667 24659
+ 22707 1
+ 5 20720
= 24669 24670
spec 22 64 20058
spec 24671 24659 24672
* 1 14807
* 127 14807
+ 24674 24675
* 5 5733
* 142 5733
+ 24677 24678
= 24679 1
+ 24667 24675
+ 22707 24678
= 24682 24669
= 24678 1
+ 127 8218
spec 11707 8218 11708
+ 20882 163
+ 9641 161
= 24688 1
+ 127 163
+ 142 161
= 24691 143
refl 24690
law 24693
subst 24692 163 8218 8387 24694
= 24688 14797
spec 53 127 2822
refl 24687
law 24698
subst 24696 20882 127 24697 24699
subst 24689 24690 24685 24695 24700
* 142 246
+ 9641 1620
= 24702 24703
spec 22774 51 22775
spec 24704 5 24705
subst 24684 24687 24685 24701 24706
subst 24684 24685 24659 24686 24707
refl 24681
law 24709
subst 24683 24675 24659 24708 24710
+ 1 24678
= 24679 24712
= 24677 1
+ 52 64
+ 15098 1069
+ 1 1069
= 24716 24717
refl 24715
law 24719
subst 24718 52 1 15102 24720
spec 15108 5 15110
subst 24714 24715 24667 24721 24722
refl 24676
law 24724
subst 24713 24674 24667 24723 24725
subst 24680 24681 24668 24711 24726
* 24664 1
+ 59 1620
= 24728 24729
spec 79 127 20179
spec 24730 14807 24731
subst 24666 24676 24668 24727 24732
subst 24666 24668 24661 24673 24733
* 5762 6
* 24664 183
= 24736 24728
refl 24735
law 24738
subst 24737 6 14807 15552 24739
spec 11707 1 11708
subst 24654 128 5762 24741 24656
subst 24638 24735 24663 24740 24742
subst 24638 24663 24661 24734 24743
subst 24662 24636 24661 24744 24656
+ 24659 24667
+ 945 142
+ 24747 22707
= 24748 1
+ 64 127
+ 1 24750
+ 8218 24751
+ 1069 142
+ 5 24753
+ 945 24754
= 24755 1
+ 8218 24750
+ 1 24757
+ 945 24753
+ 5 24759
= 24760 8
+ 945 20720
+ 1069 14644
= 24762 24763
spec 22880 64 22881
spec 24764 127 24765
refl 24758
law 24767
subst 24761 24757 24660 24766 24768
spec 22880 1 22881
spec 21958 24750 24770
subst 24756 24758 24661 24769 24771
+ 127 24667
+ 8218 24773
+ 142 22707
+ 945 24775
= 24776 14644
= 24775 1
+ 127 64
+ 1 24779
+ 142 1069
+ 5 24781
= 24782 8
spec 11707 64 11708
refl 24780
law 24785
subst 24783 24779 24750 24784 24786
spec 5798 64 20495
subst 24778 24780 24751 24787 24788
refl 24774
law 24790
subst 24777 24773 24751 24789 24791
+ 24747 1
+ 945 143
= 24793 24794
+ 2086 5
+ 24796 1
= 24797 22876
all 24798
spec 23 8218 2822
spec 24799 127 24800
spec 24795 24667 24801
subst 24749 24774 24752 24792 24802
subst 24749 24752 24661 24772 24803
+ 24659 15157
+ 24747 24218
= 24806 24793
= 24218 1
= 24218 59
subst 24809 6 14807 15552 24612
subst 24808 24674 24667 24723 24810
refl 24805
law 24812
subst 24807 15157 24667 24811 24813
= 24634 24621
= 24633 1
= 24633 1620
subst 24817 6 14807 15552 24651
subst 24816 24675 24659 24708 24818
refl 24618
law 24820
subst 24815 24564 24659 24819 24821
subst 24635 24805 24746 24814 24822
subst 24635 24746 24661 24804 24823
subst 24635 24661 24636 24745 24824
subst 24635 24636 24619 24658 24825
mp 24620 24632 24826
mp 24592 24617 24827
mp 6300 2822 24828
intro 24829
gen 24830
mp 131 2822 24831
intro 24832
dne 24833
intro 24834
intro 24835
gen 24836
gen 24837
gen 24838
mp 242 24591 24839
intro 24840
+ 5 208
= 24842 0
= 208 0
imp 24843 24844
imp 232 24845
all 24846
= 8280 0
imp 24848 2638
ind 232
mp 24849 24850 11234
= 9 0
nz 8
law 24853
s 18
= 24855 1
+ 17 6
= 1 24857
addS 5 1
law 24859
refl 24842
law 24861
subst 24858 24842 9 24860 24862
subst 24856 24842 0 2822 24863
mp 24852 24854 24864
intro 24865
dne 24866
intro 24867
intro 24868
gen 24869
mp 24847 24851 24870
gen 24871
mp 234 24841 24872
intro 24873
spec 6633 1 6634
spec 9266 5 24875
spec 7637 1 7638
mp 123 24877 2822
mp 202 24878 2822
mp 201 24876 24879
mp 219 24880 2822
mp 8321 8322 24881
intro 24882
dne 24883
intro 24884
intro 24885
gen 24886
gen 24887
mp 230 24874 24888
intro 24889
mp 207 23838 2822
spec 1292 1 2822
+ 591 5
= 24893 1
= 1 148
refl 150
law 24896
subst 24895 150 17 2822 24897
subst 1501 17 150 24898 6310
= 24893 143
+ 51 5762
+ 127 208
+ 142 6
= 1 24903
= 24903 1
+ 142 14807
= 24906 1
+ 51 5815
= 24908 246
refl 5794
law 24910
subst 24909 128 5762 24741 24911
+ 142 246
+ 51 143
= 24913 24914
spec 20487 51 20488
spec 24915 1 24916
subst 24907 5794 24901 24912 24917
= 24903 143
refl 24902
law 24920
subst 24919 208 246 14511 24921
subst 24905 5793 24901 24918 24922
subst 24904 24902 24901 24923 24921
+ 5735 1
+ 5791 5
= 24926 1
+ 5791 1
= 24928 24914
spec 15082 127 15083
spec 24929 1 24930
subst 24927 5794 24901 24912 24931
= 24893 13
refl 695
law 24934
subst 24933 313 5735 14833 24935
subst 24894 24925 24901 24932 24936
subst 24894 24901 24902 24924 24937
subst 24900 208 5 13075 24938
subst 24894 150 17 24899 24939
mp 9261 24892 24940
intro 24941
mp 1294 2822 24942
intro 24943
gen 24944
mp 211 24891 24945
intro 24946
dne 24947
mp 9264 2822 24948
intro 24949
= 127 128
subst 24951 0 1 11238 5487
subst 6915 25 5 2822 24952
mp 37 2822 24953
intro 24954
dne 24955
mp 9264 2822 24956
intro 24957
mp 207 24950 24958
intro 24959
dne 24960
mp 9264 2822 24961
intro 24962
gen 24963
mp 122 2822 24964
intro 24965
dne 24966
intro 24967
intro 24968
gen 24969
gen 24970
mp 226 24890 24971
intro 24972
= 8 183
imp 24974 89
all 24975
imp 24976 89
imp 1160 24977
all 24978
imp 221 24979
all 24980
imp 112 89
imp 24982 1479
all 24983
ind 221
mp 112 2822 11172
intro 24986
dne 24987
intro 24988
gen 24989
mp 24984 24985 24990
spec 189 17 13490
spec 13925 1 2822
imp 665 17667
spec 190 17 2822
spec 24994 1 24995
mp 136 24996 2822
subst 6630 208 5 13075 24997
mp 9264 2822 24998
intro 24999
mp 302 24993 25000
mp 294 24992 25001
subst 24206 208 5 13075 25002
mp 10263 2822 25003
intro 25004
gen 25005
mp 211 24891 25006
intro 25007
dne 25008
mp 24977 2822 25009
intro 25010
spec 112 6 2822
subst 15001 0 1 11238 25012
mp 24977 2822 25013
intro 25014
mp 207 25011 25015
intro 25016
dne 25017
intro 25018
gen 25019
intro 25020
gen 25021
mp 24981 24991 25022
mp 222 24973 25023
intro 25024
imp 24844 89
= 6 208
imp 25027 89
all 25028
imp 25029 89
imp 25026 25030
imp 213 25031
all 25032
= 0 208
imp 25034 89
all 25035
imp 25036 89
imp 2647 25037
ind 213
dne 3782
intro 25040
mp 25038 25039 25041
= 208 208
spec 25028 1 2822
refl 208
law 25045
mp 25043 25044 25046
intro 25047
intro 25048
intro 25049
gen 25050
mp 25033 25042 25051
mp 214 25025 25052
intro 25053
mp 201 24876 2822
spec 125 1 2822
spec 124 5 25056
subst 1399 5 1 2822 3613
mp 1205 25057 25058
mp 219 25055 25059
mp 8321 8322 25060
intro 25061
intro 25062
gen 25063
gen 25064
mp 205 25054 25065
intro 25066
nz 1
law 25068
= 24842 11624
+ 1 6
= 25071 8280
= 6 0
imp 25072 25073
+ 1 183
= 25075 13
= 183 5
imp 25076 25077
all 25078
spec 46 208 2822
spec 25079 0 25080
spec 25074 5 25081
= 24857 1
= 1 5480
refl 11624
law 25085
subst 25084 11624 5 11626 25086
subst 22472 5 11624 25087 2822
+ 17 14807
= 25089 1
spec 15392 1 15398
subst 25090 15080 22469 22479 25091
= 24857 25
subst 25093 208 246 14511 24862
subst 25083 21476 22469 25092 25094
subst 25083 22469 7 22487 25095
subst 25083 7 11624 25088 25096
mp 25070 25082 25097
mp 24844 25069 25098
mp 89 2822 25099
intro 25100
gen 25101
mp 194 2822 25102
intro 25103
dne 25104
intro 25105
gen 25106
mp 197 25067 25107
intro 25108
spec 13735 1 2822
+ 313 5
= 25111 208
= 1 150
refl 25
law 25114
subst 25113 25 5 2822 25115
subst 1399 5 25 25116 3613
= 25111 1
+ 51 42
s 25
s 150
= 1 25121
= 25121 1
+ 42 51
+ 12071 51
= 25125 1
+ 1 5733
spec 21477 17 21479
+ 1 5761
+ 5 5766
= 25130 8
refl 25129
law 25132
subst 25131 5761 5733 5765 25133
+ 12071 1
= 25135 15394
spec 22 17 20058
spec 25136 51 25137
subst 25126 25129 25127 25134 25138
subst 25126 25127 25119 25128 25139
s 42
= 1 25125
+ 42 0
s 25143
+ 12071 0
s 25145
= 25146 208
add0 42
law 25148
refl 25144
law 25150
subst 25147 25143 42 25149 25151
addS 42 0
law 25153
subst 25126 25144 25141 25152 25154
refl 25124
law 25156
subst 25142 25124 25141 25155 25157
= 25121 208
refl 25120
law 25160
subst 25159 25 42 12105 25161
subst 25123 25141 25124 25158 25162
subst 25123 25124 25119 25140 25163
subst 25122 25120 25119 25164 25161
+ 5735 5
= 25166 1
+ 51 150
= 25168 246
refl 15391
law 25170
subst 25169 25 42 12105 25171
= 24925 5794
spec 15082 17 15083
spec 25173 1 25174
subst 25167 15391 25119 25172 25175
= 25111 13
refl 184
law 25178
subst 25177 183 5733 5781 25179
subst 25118 15497 25119 25176 25180
subst 25118 25119 25120 25165 25181
subst 25112 25 5 25117 25182
mp 185 25110 25183
intro 25184
mp 13737 2822 25185
intro 25186
gen 25187
mp 122 2822 25188
intro 25189
dne 25190
intro 25191
gen 25192
gen 25193
mp 191 25109 25194
intro 25195
spec 145 1 2822
+ 128 5
= 25198 18
= 5816 128
= 5815 127
imp 25200 25201
= 17883 8
= 17882 5
imp 25203 25204
all 25205
spec 40 128 2822
spec 25206 17 25207
spec 25202 5 25208
+ 5815 17
= 25210 1
+ 1 12071
+ 148 5
= 1 25213
= 25213 1
+ 5728 5
= 25216 1
+ 5 5762
spec 32 127 20347
+ 17 5815
= 25220 25
refl 15394
law 25222
subst 25221 128 5762 24741 25223
+ 5728 1
+ 17 143
= 25225 25226
spec 15411 127 15412
spec 25227 1 25228
subst 25217 15394 25218 25224 25229
subst 25217 25218 25212 25219 25230
= 25213 13
refl 174
law 25233
subst 25232 150 12071 12389 25234
subst 25215 25135 25212 25231 25235
subst 25214 174 25212 25236 25234
+ 5762 5
+ 24664 17
= 25239 1
+ 1 150
+ 5 148
= 25242 8
refl 25241
law 25244
subst 25243 150 12071 12389 25245
+ 24664 1
= 25247 5797
spec 22 127 20058
spec 25248 5 25249
subst 25240 25241 25212 25246 25250
= 25210 42
refl 25198
law 25253
subst 25252 128 5762 24741 25254
subst 25211 25238 25212 25251 25255
subst 25211 25212 174 25237 25256
subst 25211 174 18 2822 25257
mp 25199 25209 25258
mp 129 25197 25259
intro 25260
mp 147 2822 25261
intro 25262
gen 25263
mp 177 2822 25264
intro 25265
dne 25266
intro 25267
gen 25268
gen 25269
gen 25270
mp 182 25196 25271
intro 25272
= 14726 161
imp 25274 89
all 25275
imp 25276 89
= 14738 2326
imp 25278 89
all 25279
imp 25280 89
+ 8218 1620
+ 2326 25282
= 25283 161
spec 25279 25282 2822
+ 945 64
+ 5579 25286
= 25287 2246
= 1 19910
refl 505
law 25290
subst 25289 505 142 2822 25291
subst 10790 142 505 25292 17803
* 19910 5
+ 945 25294
+ 5579 25295
* 19910 1
= 25296 25297
= 1 5815
refl 128
law 25300
subst 25299 128 17 2822 25301
subst 1501 17 128 25302 6310
= 25296 1
+ 8218 2086
+ 5493 25305
+ 64 25306
* 505 128
* 19910 5815
= 1 25309
= 25309 1
+ 5 394
* 25312 5762
+ 17 542
* 25314 24664
= 25315 1
+ 64 8218
+ 5493 2086
+ 25317 25318
+ 1069 945
+ 2126 7115
+ 25320 25321
= 25322 1
+ 8218 25318
+ 64 25324
+ 945 25321
+ 1069 25326
= 25327 20720
+ 945 19990
+ 2126 14644
= 25329 25330
spec 22880 5493 22881
spec 25331 2086 25332
refl 25325
law 25334
subst 25328 25324 25306 25333 25335
+ 25320 1
= 25337 24763
spec 20829 8218 20830
spec 25338 25318 25339
subst 25323 25325 25307 25336 25340
* 5 5762
* 394 5762
+ 25342 25343
* 17 24664
* 542 24664
+ 25345 25346
= 25347 1
+ 25317 25343
+ 25320 25346
= 25350 25337
= 25346 1
+ 1588 2326
+ 9911 5579
= 25354 1
+ 5493 2326
+ 2126 5579
= 25357 19990
spec 20556 127 20557
refl 25356
law 25360
subst 25358 2326 2086 25359 25361
+ 1 5579
= 25354 25363
refl 25353
law 25365
subst 25364 1588 5493 20558 25366
subst 25355 25356 25318 25362 25367
* 542 8
+ 9911 2719
= 25369 25370
spec 12856 1 12857
spec 25371 127 25372
subst 25352 25353 25318 25368 25373
refl 25349
law 25375
subst 25351 25343 25318 25374 25376
+ 1 25346
= 25347 25378
= 25345 1
+ 59 8218
+ 69 945
= 25382 14645
refl 25381
law 25384
subst 25383 59 64 9501 25385
spec 20123 1 20124
spec 72 127 25387
subst 25380 25381 25317 25386 25388
refl 25344
law 25390
subst 25379 25342 25317 25389 25391
subst 25348 25349 25319 25377 25392
* 25314 1
+ 70 2719
= 25394 25395
* 150 1
+ 268 59
= 25397 25398
all 25399
spec 80 5 2822
spec 25400 394 25401
spec 25396 5762 25402
subst 25316 25344 25319 25393 25403
subst 25316 25319 25307 25341 25404
* 25312 128
* 25314 5815
= 25407 25394
refl 25406
law 25409
subst 25408 128 5762 24741 25410
* 1 5815
= 25309 25412
spec 12174 5 12175
refl 25308
law 25415
subst 25413 505 25312 25414 25416
subst 25311 25406 25313 25411 25417
subst 25311 25313 25307 25405 25418
subst 25310 25308 25307 25419 25416
+ 5493 8218
+ 64 25421
+ 2086 25422
+ 2126 945
+ 1069 25424
+ 7115 25425
= 25426 1
+ 2086 25421
+ 64 25428
+ 7115 25424
+ 1069 25430
= 25431 20720
= 25430 1
+ 2086 8218
+ 5493 25434
+ 7115 945
+ 2126 25436
= 25437 19990
+ 7115 1
+ 1 7115
= 25439 25440
spec 15 2086 2822
spec 25441 8218 25442
refl 25435
law 25444
subst 25438 25434 25305 25443 25445
+ 7115 19990
+ 2126 25439
= 25447 25448
+ 7142 8
+ 7142 1
+ 5 25451
= 25450 25452
all 25453
spec 34 2086 2822
spec 25454 5493 25455
spec 25449 8218 25456
subst 25433 25435 25306 25446 25457
refl 25429
law 25459
subst 25432 25428 25306 25458 25460
+ 7115 20720
+ 1069 25439
= 25462 25463
spec 25454 64 25455
spec 25464 25421 25465
subst 25427 25429 25307 25461 25466
* 505 1
+ 8218 25468
+ 2086 25469
+ 7115 25295
= 25471 25439
= 25295 1
+ 64 5493
+ 8218 25474
+ 1069 2126
+ 945 25476
= 25477 1
+ 8218 5493
+ 64 25479
+ 945 2126
+ 1069 25481
= 25482 20720
spec 14646 5493 14647
refl 25480
law 25485
subst 25483 25479 25421 25484 25486
spec 24764 5493 24765
subst 25478 25480 25422 25487 25488
= 25295 14644
= 25294 1
* 25312 1
* 25314 5
= 25493 1
+ 59 1588
+ 69 9911
= 25496 1
+ 64 1588
+ 1069 9911
= 25499 20720
refl 25498
law 25501
subst 25500 1588 5493 20558 25502
= 25496 12825
refl 25495
law 25505
subst 25504 59 64 9501 25506
subst 25497 25498 25474 25503 25507
spec 25396 1 25402
subst 25494 25495 25474 25508 25509
= 25294 64
refl 25468
law 25512
subst 25511 505 25312 25414 25513
subst 25491 25492 25474 25510 25514
refl 25469
law 25516
subst 25490 25468 25474 25515 25517
subst 25473 25475 25422 25489 25518
refl 25470
law 25520
subst 25472 25469 25422 25519 25521
+ 1 25295
= 25296 25523
+ 2326 25469
refl 25525
law 25526
subst 25524 2326 2086 25359 25527
subst 25304 25470 25423 25522 25528
subst 25304 25423 25307 25467 25529
subst 25304 25307 25308 25420 25530
subst 25298 128 17 25303 25531
subst 25288 505 142 25293 25532
mp 25284 25285 25533
intro 25534
mp 25281 2822 25535
intro 25536
gen 25537
mp 131 2822 25538
intro 25539
dne 25540
mp 25277 2822 25541
intro 25542
gen 25543
mp 146 2822 25544
intro 25545
dne 25546
intro 25547
intro 25548
gen 25549
gen 25550
gen 25551
gen 25552
mp 173 25273 25553
intro 25554
+ 5725 1
= 25556 148
imp 25557 89
all 25558
imp 25559 89
+ 2329 1
= 25561 5725
imp 25562 89
all 25563
imp 25564 89
+ 5725 8
= 25566 148
spec 25563 8 2822
+ 2329 18
= 25569 5762
+ 19910 1
= 25569 25571
= 25569 1
+ 5 5788
+ 1 25574
+ 505 128
+ 19910 5815
= 1 25577
= 25577 1
+ 25312 5762
+ 25314 24664
= 25581 1
+ 1 5788
+ 5 25583
spec 32 5788 20347
+ 394 5762
+ 5 25586
+ 542 24664
+ 17 25588
= 25589 25
= 25588 1
+ 1 5725
+ 5 2329
= 25593 8
spec 12174 127 12175
refl 25592
law 25596
subst 25594 5725 5788 25595 25597
+ 549 8
+ 5 3177
= 25599 25600
all 25601
spec 34 394 2822
spec 25602 1 25603
spec 5753 127 25604
subst 25591 25592 25583 25598 25605
refl 25587
law 25607
subst 25590 25586 25583 25606 25608
+ 25314 1
+ 17 2669
= 25610 25611
spec 15411 394 15412
spec 25612 5762 25613
subst 25582 25587 25584 25609 25614
subst 25582 25584 25575 25585 25615
+ 25312 128
+ 25314 5815
= 25618 25610
refl 25617
law 25620
subst 25619 128 5762 24741 25621
+ 1 5815
= 25577 25623
refl 25576
law 25625
subst 25624 505 25312 25414 25626
subst 25579 25617 25580 25622 25627
subst 25579 25580 25575 25616 25628
subst 25578 25576 25575 25629 25626
+ 5788 13
+ 142 542
+ 25632 12511
= 25633 1
+ 1 25312
+ 127 25635
+ 5 25314
+ 142 25637
= 25638 1
+ 127 25312
+ 1 25640
+ 142 25314
+ 5 25642
= 25643 8
+ 142 25
= 25645 25226
spec 20487 5 20488
spec 25646 394 25647
refl 25641
law 25649
subst 25644 25640 25574 25648 25650
spec 5798 25312 20495
subst 25639 25641 25575 25651 25652
+ 394 13
+ 127 25654
+ 542 12511
+ 142 25656
= 25657 143
= 25656 1
+ 1 505
+ 5 19910
= 25661 8
refl 25660
law 25663
subst 25662 505 25312 25414 25664
spec 5753 5 25604
subst 25659 25660 25635 25665 25666
refl 25655
law 25668
subst 25658 25654 25635 25667 25669
+ 25632 1
+ 142 2669
= 25671 25672
= 12582 20484
all 25674
spec 23 127 2822
spec 25675 394 25676
spec 25673 13 25677
subst 25634 25655 25636 25670 25678
subst 25634 25636 25575 25653 25679
+ 5788 8
+ 25632 18
= 25682 25671
refl 25681
law 25684
subst 25683 8 13 12533 25685
+ 1 18
= 25569 25687
refl 25566
law 25689
subst 25688 5725 5788 25595 25690
subst 25573 25681 25631 25686 25691
subst 25573 25631 25575 25680 25692
subst 25573 25575 25576 25630 25693
subst 25572 128 17 25303 25694
subst 25570 505 142 25293 25695
mp 25567 25568 25696
intro 25697
mp 25565 2822 25698
intro 25699
gen 25700
mp 131 2822 25701
intro 25702
dne 25703
mp 25560 2822 25704
intro 25705
gen 25706
mp 146 2822 25707
intro 25708
dne 25709
intro 25710
intro 25711
gen 25712
gen 25713
gen 25714
gen 25715
mp 160 25555 25716
intro 25717
= 5796 17
spec 2984 8 2822
+ 394 18
= 25721 1
= 25721 13
= 1 17882
subst 25724 5815 127 2822 18000
subst 9466 127 5815 25725 17111
+ 1 24664
+ 17882 5
= 1 25728
= 25728 1
+ 18175 5
= 25731 1
+ 5 11706
spec 32 142 20347
+ 17 505
= 25735 25
spec 5742 1 5743
refl 5797
law 25738
subst 25736 143 11706 25737 25739
+ 18175 1
+ 17 2518
= 25741 25742
spec 15411 142 15412
spec 25743 1 25744
subst 25732 5797 25733 25740 25745
subst 25732 25733 25727 25734 25746
= 25728 13
spec 5742 5 5743
refl 5816
law 25750
subst 25748 5815 24664 25749 25751
subst 25730 25247 25727 25747 25752
subst 25729 5816 25727 25753 25751
+ 142 13
+ 394 12511
= 25756 1
+ 5 17882
= 25758 8
refl 25623
law 25760
subst 25759 5815 24664 25749 25761
spec 5754 1 5755
spec 20486 5 25763
subst 25757 25623 25727 25762 25764
= 25721 2518
refl 5796
law 25767
subst 25766 8 13 12533 25768
subst 25722 25755 25727 25765 25769
subst 25722 25727 5816 25754 25770
subst 25723 5815 127 25726 25771
subst 25722 128 17 25303 25772
mp 25719 25720 25773
intro 25774
mp 2986 2822 25775
intro 25776
gen 25777
mp 131 2822 25778
intro 25779
dne 25780
mp 2503 2822 25781
intro 25782
gen 25783
mp 131 2822 25784
intro 25785
dne 25786
intro 25787
intro 25788
gen 25789
gen 25790
gen 25791
mp 141 25718 25792
intro 25793
= 11624 1
spec 121 0 2822
= 5480 1
subst 25797 5 1 2822 11626
mp 25795 25796 25798
intro 25799
intro 25800
gen 25801
gen 25802
mp 126 25794 25803
intro 25804
= 8298 208
spec 115 51 2822
= 1 6
subst 25808 208 246 14511 25046
subst 14488 246 208 25809 14485
mp 25806 25807 25810
intro 25811
gen 25812
mp 118 25805 25813
intro 25814
spec 110 1 2822
mp 3 25816 10925
intro 25817
gen 25818
mp 113 25815 25819
intro 25820
= 8280 1
spec 105 0 2822
mp 25822 25823 14493
intro 25824
gen 25825
mp 108 25821 25826
intro 25827
* 1 0
= 25829 0
spec 100 0 2822
mul0 1
law 25832
mp 25830 25831 25833
intro 25834
gen 25835
mp 103 25828 25836
intro 25837
spec 95 1 2822
mp 56 25839 14504
intro 25840
gen 25841
mp 98 25838 25842
intro 25843
spec 90 51 2822
mp 53 25845 15102
intro 25846
gen 25847
mp 93 25844 25848
intro 25849
* 69 208
* 17 236
= 25851 25852
imp 84 25853
all 25854
* 59 0
* 5 25829
= 25856 25857
ind 84
* 69 0
= 25860 1
= 10716 70
= 1 11220
refl 25829
law 25864
subst 25863 25829 0 25833 25865
refl 11220
law 25867
subst 25862 0 25829 25866 25868
= 1 10716
mul0 5
law 25871
subst 25870 11220 0 25872 25868
subst 8362 11220 25857 25869 25873
mul0 59
law 25875
subst 25861 0 25857 25874 25876
mp 25858 25859 25877
* 378 6
= 25879 1
+ 82 69
* 378 5
+ 25882 378
= 25883 1
+ 83 69
+ 23095 378
= 25886 1
+ 59 5
* 17 25888
+ 69 17
* 127 25890
= 25891 268
= 1 24639
mulS 5 1
law 25894
refl 236
law 25896
subst 25893 236 25888 25895 25897
refl 25889
law 25899
subst 25892 25888 236 25898 25900
= 1 25891
* 127 818
+ 23095 268
= 25903 25904
spec 20894 59 20895
spec 25905 5 25906
subst 25902 25889 25885 25907 25900
subst 25887 25889 25852 25901 25908
= 25883 22285
refl 25881
law 25911
subst 25910 82 83 2822 25912
subst 25884 25885 25852 25909 25913
mulS 69 1
law 25915
subst 25880 25881 25852 25914 25916
intro 25917
gen 25918
mp 25855 25878 25919
gen 25920
gen 25921
mp 87 25850 25922
intro 25923
* 12543 5
= 25925 1
* 1 18
* 5 12543
= 25928 1
+ 2552 64
+ 8218 1069
= 25931 1
+ 70 64
+ 163 1069
= 25934 800
spec 66 1 2822
spec 65 5 25936
refl 25933
law 25938
subst 25935 64 59 25937 25939
= 25931 24717
spec 65 17 25936
refl 25930
law 25943
subst 25941 2552 70 25942 25944
subst 25932 25933 77 25940 25945
* 5 128
+ 8218 59
= 25947 25948
spec 73 17 15109
spec 25949 5 25950
subst 25929 25930 77 25946 25951
* 12543 1
* 1 12543
= 25953 25954
spec 66 18 2822
spec 25955 1 25956
subst 25926 25927 77 25952 25957
gen 25958
gen 25959
gen 25960
mp 81 25924 25961
intro 25962
* 17 24842
+ 69 235
= 25964 25965
imp 72 25966
all 25967
* 5 8280
+ 59 11220
= 25969 25970
ind 72
* 17 11624
= 25973 1
= 69 1
+ 59 0
+ 69 0
= 25977 818
refl 25976
law 25979
subst 25978 0 11220 25873 25980
= 1 25977
add0 59
law 25983
subst 25982 25976 59 25984 25980
subst 25975 25976 25970 25981 25985
= 25973 70
refl 25969
law 25988
subst 25987 8280 1 14493 25989
subst 25974 59 25970 25986 25990
mp 25971 25972 25991
* 127 24857
= 25993 1
* 17 9
* 127 24855
= 25996 1
+ 68 17
* 127 18
+ 25999 127
= 26000 1
+ 71 17
+ 378 163
+ 26003 127
= 26004 1
+ 70 17
+ 69 26006
+ 163 127
+ 378 26008
= 26009 787
mulS 17 1
law 26011
subst 24565 235 26006 26012 24567
refl 26007
law 26014
subst 26010 26006 235 26013 26015
+ 26003 1
+ 378 800
= 26017 26018
+ 10978 1
+ 751 8
= 26020 26021
all 26022
spec 23 69 2822
spec 26023 70 26024
spec 26019 17 26025
subst 26005 26007 25965 26016 26026
= 26000 5762
refl 25998
law 26029
subst 26028 68 71 2822 26030
subst 26001 26002 25965 26027 26031
mulS 17 8
law 26033
subst 25997 25998 25965 26032 26034
= 25993 268
refl 25964
law 26037
subst 26036 24842 9 24860 26038
subst 25994 25995 25965 26035 26039
intro 26040
gen 26041
mp 25968 25992 26042
gen 26043
gen 26044
mp 75 25963 26045
intro 26046
= 236 23856
imp 65 26048
all 26049
= 25829 48
ind 65
= 11220 1
subst 26053 0 48 17508 25833
mp 26051 26052 26054
= 24639 1
= 25890 1
+ 64 5
* 6 17
= 1 26059
spec 62 1 2822
spec 61 5 26061
refl 23856
law 26063
subst 26060 23856 26058 26062 26064
= 25890 42
refl 25888
law 26067
subst 26066 59 64 2822 26068
subst 26057 26058 23856 26065 26069
subst 26056 25888 23856 26070 25895
intro 26071
gen 26072
mp 26050 26055 26073
gen 26074
mp 67 26047 26075
intro 26076
* 6 208
+ 236 208
= 26078 26079
imp 61 26080
all 26081
+ 25829 0
= 23974 26083
ind 61
= 23978 1
+ 11220 0
= 1 26087
add0 25829
law 26089
refl 26083
law 26091
subst 26088 26083 25829 26090 26092
subst 8362 25829 26083 26093 25866
subst 26086 0 26083 26094 23982
mp 26084 26085 26095
* 183 6
= 26097 1
+ 17700 183
= 26099 1
+ 60 6
+ 69 5
+ 26102 183
= 26103 1
+ 60 5
s 26105
+ 26102 17
s 26107
= 26108 1
+ 25888 1
s 26110
+ 25890 5
s 26112
= 26113 1
+ 25888 208
+ 25890 6
= 26116 25071
refl 26115
law 26118
subst 26117 25888 236 25898 26119
= 1 26116
addS 25888 1
law 26122
subst 26121 26115 26111 26123 26119
subst 26114 26115 26079 26120 26124
= 26108 208
+ 26102 1
+ 818 5
= 26127 26128
+ 475 1
+ 787 5
= 26130 26131
all 26132
spec 29 59 2822
spec 26133 1 26134
spec 26129 5 26135
refl 26106
law 26137
subst 26126 26105 26110 26136 26138
subst 26109 26111 26079 26125 26139
addS 60 5
law 26141
subst 26104 26106 26079 26140 26142
= 26099 25075
subst 26144 58 60 2822 24098
subst 26100 26101 26079 26143 26145
mulS 6 1
law 26147
subst 26098 24096 26079 26146 26148
intro 26149
gen 26150
mp 26082 26096 26151
gen 26152
mp 63 26077 26153
intro 26154
* 51 208
= 26156 208
imp 56 26157
all 26158
* 51 0
= 26160 0
ind 56
mul0 51
law 26163
mp 26161 26162 26164
* 51 6
= 26166 1
+ 55 51
+ 1952 51
= 26169 1
+ 55 0
s 26171
+ 1952 0
s 26173
= 26174 1
subst 14503 55 1 2822 14506
= 26174 208
add0 55
law 26178
refl 26172
law 26180
subst 26177 26171 55 26179 26181
subst 26175 14474 208 26176 26182
addS 55 0
law 26184
subst 26170 26172 208 26183 26185
mulS 51 1
law 26187
subst 26167 26168 208 26186 26188
intro 26189
gen 26190
mp 26159 26165 26191
mp 57 26155 26192
intro 26193
= 15098 1
+ 25829 1
+ 11220 5
= 26197 1
= 26197 13
refl 26196
law 26200
subst 26199 25829 0 25833 26201
subst 26198 2 1 10925 26202
mulS 1 0
law 26204
subst 26195 26196 1 26203 26205
gen 26206
mp 54 26194 26207
intro 26208
* 0 208
= 26210 0
imp 49 26211
all 26212
= 1227 0
ind 49
mp 26214 26215 15251
* 0 6
= 26217 1
+ 48 0
+ 10928 0
= 26220 1
add0 48
law 26222
subst 26221 48 0 2822 26223
mulS 0 1
law 26225
subst 26218 26219 0 26224 26226
intro 26227
gen 26228
mp 26213 26216 26229
mp 50 26209 26230
intro 26231
= 128 25
imp 26233 6300
= 143 8
imp 26235 8377
all 26236
spec 40 17 2822
spec 26237 5 26238
spec 26234 1 26239
= 150 1
= 12071 1
spec 14 5 14484
subst 26242 13 8 26243 2822
subst 26241 42 8 26244 12105
mp 36 26240 26245
intro 26246
gen 26247
gen 26248
gen 26249
mp 47 26232 26250
intro 26251
+ 17 208
= 26253 24842
imp 26254 37
imp 38 26255
all 26256
= 11624 8280
imp 26258 119
ind 38
subst 25797 8280 1 14493 2822
subst 768 11624 1 26261 25087
intro 26262
mp 26259 26260 26263
= 25120 9
inj 25 8
law 26266
+ 127 6
= 26268 1
subst 26269 24842 9 24860 2822
= 1 26268
addS 17 1
law 26272
refl 26253
law 26274
subst 26271 26253 25120 26273 26275
subst 25123 26253 9 26270 26276
mp 26265 26267 26277
mp 36 2822 26278
intro 26279
intro 26280
gen 26281
mp 26257 26264 26282
gen 26283
gen 26284
mp 41 26252 26285
intro 26286
+ 127 18
= 26288 1
+ 12543 5
= 26290 1
+ 12511 1
+ 12632 1
= 26293 20747
spec 15411 17 15412
spec 26294 1 26295
= 26290 13
spec 5763 5 5764
refl 19
law 26299
subst 26297 18 12511 26298 26300
subst 26291 26292 31 26296 26301
= 1 26290
+ 12543 1
= 26304 20746
spec 5818 5 5819
spec 26305 1 26306
subst 26303 19 20 26307 26300
subst 26289 19 31 26302 26308
gen 26309
gen 26310
gen 26311
mp 35 26287 26312
intro 26313
+ 17 13
+ 150 17
= 1 26316
spec 5818 1 5819
spec 15410 5 26318
refl 26
law 26320
subst 26317 26 26315 26319 26321
= 26288 128
refl 20
law 26324
subst 26323 8 13 12533 26325
subst 26289 26315 26 26322 26326
subst 26291 20 26 26327 26307
gen 26328
gen 26329
gen 26330
mp 30 26314 26331
intro 26332
+ 18 208
+ 17 24842
= 26334 26335
imp 21 26336
all 26337
+ 8 0
+ 5 8280
= 26339 26340
ind 21
+ 18 0
= 26343 1
= 18 25
= 1 11624
refl 8280
law 26347
subst 26346 8280 1 14493 26348
refl 8
law 26350
subst 26345 1 8280 26349 26351
add0 8
law 26353
subst 26344 8 26340 26352 26354
mp 26341 26342 26355
+ 12543 6
= 26357 1
s 19
s 26290
= 26360 1
s 20
s 26288
= 26363 1
+ 17 9
+ 127 24855
= 26366 128
refl 26365
law 26368
subst 26367 9 24842 24863 26369
= 1 26366
addS 17 8
law 26372
subst 26371 26365 26362 26373 26369
subst 26364 26365 26335 26370 26374
= 26360 208
refl 26359
law 26377
subst 26376 19 20 2822 26378
subst 26361 26362 26335 26375 26379
addS 18 1
law 26381
subst 26358 26359 26335 26380 26382
intro 26383
gen 26384
mp 26338 26356 26385
gen 26386
gen 26387
mp 24 26333 26388
intro 26389
= 24842 22464
imp 14 26391
all 26392
= 8280 2
ind 14
= 1 12572
refl 2
law 26397
subst 26396 2 1 10925 26398
subst 25795 1 2 26399 14493
mp 26394 26395 26400
s 13
= 1 22467
spec 11 1 2822
spec 10 5 26404
subst 26403 22464 26402 26405 22492
= 24855 208
refl 9
law 26408
subst 26407 8 13 2822 26409
subst 24856 26402 22464 26406 26410
subst 25083 9 22464 26411 24860
intro 26412
gen 26413
mp 26393 26401 26414
gen 26415
mp 16 26390 26416
intro 26417
+ 6 208
s 24842
= 26419 26420
imp 10 26421
all 26422
+ 208 0
= 26424 14489
ind 10
+ 6 0
= 26427 1
subst 25027 1 8280 26349 25046
add0 208
law 26430
subst 26428 208 14489 26429 26431
mp 26425 26426 26432
+ 183 6
= 26434 1
s 7
s 22470
= 26437 1
s 9
s 24855
= 26440 208
refl 26439
law 26442
subst 26441 9 24842 24863 26443
= 26437 208
refl 26436
law 26446
subst 26445 7 9 2822 26447
subst 26438 26439 26420 26444 26448
addS 6 1
law 26450
subst 26435 26436 26420 26449 26451
intro 26452
gen 26453
mp 26423 26433 26454
gen 26455
mp 12 26418 26456
intro 26457
+ 0 208
= 26459 208
imp 3 26460
all 26461
= 15246 0
ind 3
mp 26463 26464 15248
+ 0 6
= 26466 1
s 2
s 12572
= 26469 208
refl 26468
law 26471
subst 26470 2 1 2822 26472
addS 0 1
law 26474
subst 26467 26468 208 26473 26475
intro 26476
gen 26477
mp 26462 26465 26478
mp 4 26458 26479"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 13 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))))))))))))))) :=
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
