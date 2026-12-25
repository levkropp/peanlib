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
= 85 82
imp 626 10
all 627
imp 628 10
imp 629 10
= 85 83
imp 631 10
all 632
imp 633 10
imp 634 10
= 85 0
imp 636 10
all 637
imp 638 10
= 2 82
imp 183 640
+ 619 2
= 642 0
imp 643 10
imp 194 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 190 649
imp 650 10
imp 641 651
imp 652 10
imp 653 194
imp 476 654
imp 639 655
all 656
all 657
all 658
= 2 2
all 660
= 208 4
imp 662 10
all 663
imp 664 10
= 374 107
imp 666 10
all 667
imp 668 10
imp 669 10
imp 194 670
imp 401 671
all 672
imp 673 10
imp 665 674
imp 675 10
imp 676 10
imp 476 677
imp 678 10
= 374 4
imp 680 10
all 681
imp 682 10
imp 683 10
imp 485 684
imp 401 685
all 686
imp 687 10
imp 378 688
imp 689 10
imp 690 10
imp 401 691
imp 692 10
= 196 4
imp 694 10
imp 194 695
imp 696 10
imp 697 10
all 698
imp 699 10
imp 190 700
imp 701 10
imp 185 702
imp 703 10
+ 14 2
= 705 6
imp 706 10
all 707
imp 708 10
imp 704 709
imp 693 710
imp 679 711
all 712
all 713
all 714
all 715
+ 5 2
= 717 0
imp 718 10
all 719
imp 720 10
* 5 26
s 722
= 25 723
imp 724 10
all 725
imp 726 10
* 2 723
+ 728 14
= 33 729
imp 730 10
all 731
imp 732 10
imp 733 10
imp 727 734
imp 735 10
+ 348 2
= 737 40
imp 738 10
all 739
imp 740 10
= 32 534
imp 742 10
all 743
imp 744 10
+ 539 6
= 158 746
imp 747 10
all 748
imp 749 10
imp 750 10
imp 745 751
imp 752 10
imp 753 709
imp 167 754
imp 741 755
all 756
all 757
all 758
imp 759 709
imp 344 760
imp 736 761
imp 317 762
imp 721 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
imp 378 514
imp 683 772
all 773
imp 410 514
imp 378 775
imp 774 776
all 777
all 778
all 779
imp 780 10
imp 771 781
imp 782 10
imp 783 10
imp 716 784
imp 785 10
imp 786 10
imp 661 787
imp 788 10
imp 789 10
imp 659 790
imp 791 10
imp 792 10
imp 635 793
imp 794 10
imp 795 10
imp 630 796
imp 797 10
imp 798 10
imp 625 799
imp 800 10
imp 801 10
imp 614 802
imp 803 10
imp 804 10
imp 525 805
imp 806 10
imp 807 10
imp 507 808
imp 809 10
imp 810 10
imp 472 811
imp 812 10
imp 813 10
imp 435 814
imp 815 10
imp 816 10
imp 416 817
imp 818 10
imp 819 10
imp 391 820
imp 821 10
imp 822 10
imp 283 823
imp 824 10
imp 825 10
imp 81 826
imp 827 10"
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
= 846 0
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
= 846 51
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 820
imp 1962 89
imp 1682 1963
all 1964
all 1965
all 1966
imp 1682 453
imp 1221 1968
imp 1861 1969
all 1970
all 1971
all 1972
= 1 1
all 1974
= 70 127
imp 1976 89
all 1977
imp 1978 89
imp 527 89
imp 453 1980
imp 1120 1981
all 1982
imp 1983 89
imp 1979 1984
imp 1985 89
imp 1986 89
imp 1221 1987
imp 1988 89
imp 446 123
imp 1120 1990
imp 1989 1991
all 1992
all 1993
all 1994
= 70 142
imp 1996 89
all 1997
imp 1998 89
imp 398 89
imp 453 2000
imp 1120 2001
all 2002
imp 2003 89
imp 1999 2004
imp 2005 89
imp 2006 89
imp 1221 2007
imp 2008 89
imp 409 1980
imp 1120 2010
all 2011
imp 2012 89
imp 446 2013
imp 2014 89
imp 2015 89
imp 1120 2016
imp 2017 89
= 930 142
imp 2019 89
imp 453 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 255 2025
imp 2026 89
imp 928 2027
imp 2028 89
imp 2029 123
imp 2018 2030
imp 2009 2031
all 2032
all 2033
all 2034
all 2035
* 591 542
s 2037
= 184 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 17
= 549 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
= 1273 720
imp 2052 89
all 2053
imp 2054 89
= 7 1888
imp 2056 89
all 2057
imp 2058 89
+ 1893 5
= 903 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 123
imp 912 2068
imp 2055 2069
all 2070
all 2071
all 2072
imp 2073 123
imp 1068 2074
imp 2051 2075
imp 750 2076
imp 1294 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
imp 527 1830
all 2086
imp 2087 1812
all 2088
all 2089
all 2090
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2036 2095
imp 2096 89
imp 2097 89
imp 1975 2098
imp 2099 89
imp 2100 89
imp 1973 2101
imp 2102 89
imp 2103 89
imp 1961 2104
imp 2105 89
imp 2106 89
imp 1956 2107
imp 2108 89
imp 2109 89
imp 1951 2110
imp 2111 89
imp 2112 89
imp 1945 2113
imp 2114 89
imp 2115 89
imp 1463 2116
imp 2117 89
imp 2118 89
imp 1442 2119
imp 2120 89
imp 2121 89
imp 1200 2122
imp 2123 89
imp 2124 89
imp 1150 2125
imp 2126 89
imp 2127 89
imp 1131 2128
imp 2129 89
imp 2130 89
imp 1110 2131
imp 2132 89
imp 2133 89
imp 1013 2134
imp 2135 89
hyp
mp 746 2137 2137
mp 1013 2137 2137
mp 1110 2137 2137
mp 1131 2137 2137
mp 1150 2137 2137
mp 1200 2137 2137
mp 1442 2137 2137
mp 1463 2137 2137
mp 1945 2137 2137
mp 1951 2137 2137
mp 1956 2137 2137
mp 1961 2137 2137
mp 1973 2137 2137
mp 1975 2137 2137
mp 2036 2137 2137
mp 2085 2137 2137
mp 2091 2153 2137
intro 2154
mp 2094 2152 2155
intro 2156
mp 2097 2151 2157
intro 2158
mp 2100 2150 2159
intro 2160
mp 2103 2149 2161
intro 2162
mp 2106 2148 2163
intro 2164
mp 2109 2147 2165
intro 2166
mp 2112 2146 2167
intro 2168
mp 2115 2145 2169
intro 2170
mp 2118 2144 2171
intro 2172
mp 2121 2143 2173
intro 2174
mp 2124 2142 2175
intro 2176
mp 2127 2141 2177
intro 2178
mp 2130 2140 2179
intro 2180
mp 2133 2139 2181
intro 2182
mp 2136 2138 2183
intro 2184
intro 2185
spec 2086 1 2137
mp 446 2187 2137
mp 298 2188 2137
intro 2189
intro 2190
intro 2191
gen 2192
gen 2193
gen 2194
mp 2091 2186 2195
intro 2196
= 7 542
imp 2198 89
all 2199
imp 2200 89
= 695 142
imp 2202 89
all 2203
imp 2204 89
* 313 903
s 2206
= 184 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 17
= 949 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
* 591 903
s 2221
= 7 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 5
= 949 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
imp 2235 123
imp 2220 2236
imp 2205 2237
all 2238
all 2239
all 2240
imp 2201 2241
all 2242
+ 593 1
= 2244 142
imp 2245 89
all 2246
imp 2247 89
* 593 549
s 2249
= 695 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 127
= 720 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
* 591 549
s 2264
= 7 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 5
= 720 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 136
imp 2263 2279
imp 2248 2280
s 542
+ 2282 1
= 2283 394
imp 2284 89
all 2285
imp 2286 89
* 2282 720
s 2288
= 184 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 17
= 896 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
* 593 720
s 2303
= 7 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 5
= 896 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
imp 2317 123
imp 2302 2318
imp 2287 2319
all 2320
* 2282 896
s 2322
= 7 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 5
= 903 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 2336 123
imp 912 2337
imp 895 2338
all 2339
all 2340
spec 2242 17 2137
mp 750 2342 2137
spec 2341 127 2343
spec 2321 5 2344
spec 2281 1 2345
mp 1294 2346 2137
mp 2051 2347 2137
mp 1068 2348 2137
intro 2349
s 6
+ 2351 1
= 2352 542
imp 2353 89
all 2354
imp 2355 89
= 695 591
imp 2357 89
all 2358
imp 2359 89
s 591
* 2361 903
s 2362
= 7 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 5
= 949 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
imp 2376 123
imp 2220 2377
imp 2360 2378
all 2379
all 2380
all 2381
imp 2356 2382
imp 2242 2383
all 2384
= 246 394
imp 2386 89
all 2387
imp 2388 89
= 695 0
imp 2390 89
all 2391
imp 2392 89
* 51 896
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 903 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 123
imp 912 2409
imp 2393 2410
all 2411
all 2412
all 2413
imp 2389 2414
ind 2242
= 695 127
imp 2417 89
all 2418
imp 2419 89
spec 196 17 2137
= 2 127
imp 2422 89
all 2423
imp 2424 89
= 592 0
imp 2426 89
all 2427
imp 2428 89
= 592 5
imp 2430 89
all 2431
imp 2432 89
imp 112 2433
imp 2429 2434
= 2244 17
imp 2436 89
all 2437
imp 2438 89
= 2244 5
imp 2440 89
all 2441
imp 2442 89
imp 123 2443
imp 2439 2444
all 2445
spec 140 183 2137
spec 2446 0 2447
spec 2435 17 2448
mp 2393 2449 2137
spec 112 17 2137
mp 2425 2450 2451
mp 2420 2421 2452
intro 2453
dne 2454
intro 2455
intro 2456
intro 2457
gen 2458
gen 2459
gen 2460
intro 2461
mp 2415 2416 2462
* 593 949
s 2464
= 7 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 5
= 956 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
imp 2478 89
all 2479
* 183 956
s 2481
= 7 2482
imp 2483 89
all 2484
imp 2485 89
v n13
* 1 2482
+ 2488 5
= 2487 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2486 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
v n14
= 2500 348
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 337 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
all 2510
spec 365 903 2137
spec 2511 896 2512
spec 2499 127 2513
= 127 142
imp 2515 89
= 143 17
imp 2517 89
all 2518
imp 2519 89
imp 123 665
imp 2520 2521
+ 394 1
= 2523 17
imp 2524 89
all 2525
imp 2526 89
= 2523 5
imp 2528 89
all 2529
imp 2530 89
imp 123 2531
imp 2527 2532
all 2533
spec 140 17 2137
spec 2534 1 2535
spec 2522 5 2536
* 591 949
s 2538
= 695 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 127
= 956 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 592 394
imp 2553 89
all 2554
imp 2555 89
= 2244 542
imp 2557 89
all 2558
imp 2559 89
* 593 956
s 2561
= 592 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 142
= 2487 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
* 2282 956
s 2576
= 7 2577
imp 2578 89
all 2579
imp 2580 89
* 1 2577
+ 2582 5
= 2487 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
imp 2590 665
imp 2575 2591
imp 2560 2592
= 2283 549
imp 2594 89
all 2595
imp 2596 89
* 2282 2487
s 2598
= 184 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 17
= 2500 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
s 549
* 2613 2487
s 2614
= 7 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 5
= 2500 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
imp 2628 123
imp 2612 2629
imp 2597 2630
all 2631
= 695 720
imp 2633 89
all 2634
imp 2635 89
* 313 2500
s 2637
= 184 2638
imp 2639 89
all 2640
imp 2641 89
v n15
* 1 2638
+ 2644 17
= 2643 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2642 2650
imp 2651 89
s 720
* 2653 2500
s 2654
= 7 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 5
= 2643 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 123
imp 2652 2669
imp 2636 2670
all 2671
all 2672
= 2244 903
imp 2674 89
all 2675
imp 2676 89
= 2244 593
imp 2678 89
all 2679
imp 2680 89
= 2283 2282
imp 2682 89
all 2683
imp 2684 89
= 2283 5
imp 2686 89
all 2687
imp 2688 89
imp 2689 2689
imp 2685 2690
+ 2613 1
= 2692 17
imp 2693 89
all 2694
imp 2695 89
= 2692 5
imp 2697 89
all 2698
imp 2699 89
imp 123 2700
imp 2696 2701
all 2702
spec 140 591 2137
spec 2703 591 2704
spec 2691 896 2705
spec 107 591 2137
mp 2681 2706 2707
+ 948 1
= 2709 903
imp 2710 89
all 2711
imp 2712 89
= 2244 948
imp 2714 89
all 2715
imp 2716 89
s 2282
= 2283 2718
imp 2719 89
all 2720
imp 2721 89
+ 2718 1
= 2723 5
imp 2724 89
all 2725
imp 2726 89
imp 2727 2689
imp 2722 2728
spec 2703 2361 2704
spec 2729 896 2730
spec 117 591 2137
mp 2717 2731 2732
mp 2713 2733 2137
mp 2677 2708 2734
mp 2677 2137 2735
spec 2673 127 2736
spec 2632 17 2737
spec 2593 1 2738
= 143 394
imp 2740 89
all 2741
imp 2742 89
= 142 1
imp 2744 89
imp 2745 2443
imp 2531 2746
spec 225 127 2137
spec 2747 142 2748
= 2244 6
imp 2750 89
all 2751
imp 2752 89
imp 2753 2531
spec 282 127 2137
spec 2754 142 2755
mp 597 2756 2137
mp 2743 2749 2757
mp 2516 2758 2137
mp 2556 2739 2759
mp 2552 2760 2137
mp 2478 2761 2137
mp 136 2537 2762
= 184 951
imp 2764 89
all 2765
imp 2766 89
+ 957 17
= 956 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
= 2723 949
imp 2776 89
all 2777
imp 2778 89
= 184 2577
imp 2780 89
all 2781
imp 2782 89
+ 2582 17
= 2487 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
* 2718 956
s 2792
= 7 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 5
= 2487 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2806 123
imp 2791 2807
imp 2779 2808
s 2613
+ 2810 1
= 2811 956
imp 2812 89
all 2813
imp 2814 89
= 184 2615
imp 2816 89
all 2817
imp 2818 89
+ 2620 17
= 2500 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
* 2810 2487
s 2828
= 7 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 5
= 2500 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 123
imp 2827 2843
imp 2815 2844
all 2845
= 1273 2487
imp 2847 89
all 2848
imp 2849 89
* 1072 2500
s 2851
= 7 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 5
= 2643 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 123
imp 2652 2866
imp 2850 2867
all 2868
all 2869
spec 2870 142 2137
spec 2846 1 2871
spec 2809 5 2872
mp 2713 2873 2137
mp 2478 2874 2137
mp 2775 2875 2137
mp 219 2763 2876
mp 132 2137 2877
intro 2878
= 695 2465
imp 2880 89
all 2881
imp 2882 89
+ 2470 127
= 956 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2883 2889
imp 2890 89
= 592 2577
imp 2892 89
all 2893
imp 2894 89
+ 2582 142
= 2487 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
= 127 1
imp 2590 2904
imp 2903 2905
imp 2628 119
imp 2827 2907
all 2908
= 7 2638
imp 2910 89
all 2911
imp 2912 89
+ 2644 5
= 2643 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 119
imp 2652 2922
all 2923
all 2924
v n16
= 2926 492
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 490 2931
imp 2932 89
= 2926 647
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 646 2938
imp 2939 89
imp 2940 119
imp 2933 2941
all 2942
all 2943
all 2944
spec 660 949 2137
spec 2945 903 2946
spec 2925 142 2947
spec 2909 17 2948
spec 2906 1 2949
* 6 956
s 2951
= 592 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 142
= 2487 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
subst 2965 127 142 2137 2137
mp 2891 2950 2966
mp 2478 2967 2137
refl 17
law 2969
subst 1501 17 1 2968 2970
subst 294 1 17 2971 2876
mp 132 2137 2972
intro 2973
mp 2516 2879 2974
intro 2975
dne 2976
mp 132 2137 2977
intro 2978
gen 2979
mp 2480 2514 2980
intro 2981
dne 2982
intro 2983
intro 2984
intro 2985
gen 2986
gen 2987
gen 2988
intro 2989
intro 2990
gen 2991
mp 2385 2463 2992
mp 2243 2350 2993
intro 2994
intro 2995
intro 2996
intro 2997
intro 2998
gen 2999
gen 3000
gen 3001
gen 3002
gen 3003
gen 3004
gen 3005
mp 2085 2197 3006
intro 3007
imp 1777 89
imp 786 3009
imp 1120 3010
all 3011
imp 3012 89
imp 1769 3013
imp 3014 89
imp 3015 89
imp 1861 3016
imp 3017 89
imp 398 136
imp 1120 3019
imp 3018 3020
= 70 542
imp 3022 89
all 3023
imp 3024 89
= 59 549
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 453 3030
imp 1120 3031
all 3032
imp 3033 89
imp 3025 3034
imp 3035 89
imp 3036 89
imp 1221 3037
imp 3038 89
imp 1777 123
imp 1120 3040
imp 3039 3041
all 3042
spec 1994 127 2137
spec 3043 5 3044
spec 3021 1 3045
mp 2009 3046 2137
mp 1120 3047 2137
= 1620 5
imp 3049 89
all 3050
imp 3051 89
imp 3052 944
imp 1999 3053
spec 1158 1 2137
spec 1157 17 3055
spec 3054 127 3056
mp 446 3057 2137
= 69 127
spec 1771 5 2137
= 378 1
= 800 394
imp 3062 89
imp 786 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 523 3068
imp 3069 89
imp 799 3070
imp 3071 89
imp 3072 1996
imp 1769 3073
= 1620 17
imp 3075 89
all 3076
imp 3077 89
imp 1713 206
= 762 17
imp 3080 89
imp 760 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 389 3086
imp 3087 89
imp 3079 3088
imp 3089 89
imp 3090 1151
imp 3078 3091
all 3092
spec 843 5 2137
spec 3093 127 3094
spec 3074 17 3095
mp 1999 3096 2137
mp 2029 3097 2137
* 1 127
= 268 3099
spec 66 17 2137
spec 3100 5 3101
subst 3061 1069 127 3098 3102
mp 3059 3060 3103
intro 3104
mp 1773 3058 3105
mp 527 3048 3106
intro 3107
mp 2012 2137 2137
intro 3109
intro 3110
mp 2014 2137 3111
intro 3112
dne 3113
mp 2012 3108 3114
intro 3115
mp 446 2137 2137
intro 3117
intro 3118
mp 2014 2137 3119
intro 3120
dne 3121
mp 446 3116 3122
intro 3123
mp 2015 2137 2137
intro 3125
intro 3126
mp 2017 2137 3127
intro 3128
dne 3129
mp 2015 3124 3130
intro 3131
mp 1120 2137 2137
intro 3133
intro 3134
mp 2017 2137 3135
intro 3136
dne 3137
mp 1120 3132 3138
intro 3139
mp 2018 3140 2137
intro 3141
mp 2003 2137 2137
intro 3143
intro 3144
mp 2005 2137 3145
intro 3146
dne 3147
mp 2003 3142 3148
intro 3149
mp 1999 2137 2137
intro 3151
intro 3152
mp 2005 2137 3153
intro 3154
dne 3155
mp 1999 3150 3156
intro 3157
mp 2006 2137 2137
intro 3159
intro 3160
mp 2008 2137 3161
intro 3162
dne 3163
mp 2006 3158 3164
intro 3165
mp 1221 2137 2137
intro 3167
intro 3168
mp 2008 2137 3169
intro 3170
dne 3171
mp 1221 3166 3172
intro 3173
mp 2009 3174 2137
intro 3175
intro 3176
intro 3177
gen 3178
gen 3179
gen 3180
gen 3181
mp 2036 3008 3182
intro 3183
spec 1162 1 2137
spec 1161 5 3185
spec 1982 1 2137
mp 1120 3187 2137
mp 409 3188 2137
mp 446 3189 2137
intro 3190
mp 1349 3186 3191
intro 3192
mp 1983 2137 2137
intro 3194
intro 3195
mp 1985 2137 3196
intro 3197
dne 3198
mp 1983 3193 3199
intro 3200
mp 1979 2137 2137
intro 3202
intro 3203
mp 1985 2137 3204
intro 3205
dne 3206
mp 1979 3201 3207
intro 3208
mp 1986 2137 2137
intro 3210
intro 3211
mp 1988 2137 3212
intro 3213
dne 3214
mp 1986 3209 3215
intro 3216
mp 1988 2137 3169
intro 3218
dne 3219
mp 1221 3217 3220
intro 3221
mp 1989 3222 2137
intro 3223
intro 3224
intro 3225
gen 3226
gen 3227
gen 3228
mp 1995 3184 3229
intro 3230
refl 1
law 3232
gen 3233
mp 1975 3231 3234
intro 3235
imp 665 89
imp 3237 786
spec 589 17 2137
spec 3238 1 3239
= 695 69
imp 3241 89
all 3242
imp 3243 89
= 592 378
imp 3245 89
all 3246
imp 3247 89
= 787 5
imp 3249 89
all 3250
imp 3251 89
imp 3252 2433
imp 3248 3253
spec 2446 59 2447
spec 3254 17 3255
* 51 127
s 3257
+ 3258 1
= 3259 69
imp 3260 89
all 3261
imp 3262 89
= 695 3258
imp 3264 89
all 3265
imp 3266 89
= 592 863
imp 3268 89
all 3269
imp 3270 89
+ 863 1
= 3272 5
imp 3273 89
all 3274
imp 3275 89
imp 3276 2433
imp 3271 3277
* 51 17
s 3279
spec 2446 3280 2447
spec 3278 59 3281
= 183 3280
= 313 1
imp 3284 2433
spec 125 183 2137
spec 3285 3280 3286
+ 51 17
= 1 3258
= 3258 1
+ 17 51
+ 1 127
= 128 3292
spec 15 17 2137
spec 3293 51 3294
+ 127 51
= 1 3296
= 3296 1
+ 17 0
s 3299
+ 127 0
s 3301
= 3302 208
add0 17
law 3304
refl 3300
law 3306
subst 3303 3299 17 3305 3307
addS 17 0
law 3309
subst 3298 3300 183 3308 3310
refl 3291
law 3312
subst 3297 3291 183 3311 3313
= 3258 208
spec 56 17 2137
refl 3280
law 3317
subst 3315 3279 17 3316 3318
subst 3290 183 3291 3314 3319
subst 3290 3291 3288 3295 3320
subst 3289 3280 3288 3321 3318
subst 3284 3291 3288 3295 3314
subst 3284 3288 3280 3322 3323
mp 3283 3287 3324
mp 3267 3282 3325
= 818 69
imp 3327 89
all 3328
imp 3329 89
= 3272 378
imp 3331 89
all 3332
imp 3333 89
imp 3252 3276
imp 3334 3335
+ 1015 1
= 3337 17
imp 3338 89
all 3339
imp 3340 89
= 3337 5
imp 3342 89
all 3343
imp 3344 89
imp 123 3345
imp 3341 3346
all 3347
spec 140 3280 2137
spec 3348 59 3349
spec 3336 59 3350
= 3272 163
imp 3352 89
all 3353
imp 3354 89
imp 665 3355
imp 389 3356
imp 1861 3357
= 846 142
imp 3359 89
all 3360
imp 3361 89
+ 3280 1
= 3363 761
imp 3364 89
all 3365
imp 3366 89
imp 123 3367
imp 255 3368
imp 3362 3369
all 3370
= 3363 163
imp 3372 89
all 3373
imp 3374 89
imp 123 3375
imp 255 3376
imp 1861 3377
all 3378
all 3379
spec 1306 51 2137
spec 3380 5 3381
spec 3371 17 3382
spec 3358 1 3383
mp 1221 3384 2137
= 246 51
imp 3386 89
all 3387
imp 3388 89
imp 259 259
imp 3389 3390
imp 123 259
imp 255 3392
all 3393
spec 140 51 2137
spec 3394 51 3395
spec 3391 17 3396
spec 107 51 2137
mp 3389 3397 3398
= 246 845
imp 3400 89
all 3401
imp 3402 89
imp 1120 259
imp 3403 3404
spec 3394 845 3395
spec 3405 17 3406
spec 117 51 2137
mp 3403 3407 3408
mp 1861 3409 2137
mp 523 3399 3410
mp 523 3385 3411
mp 136 3412 2137
mp 3263 3351 3413
= 59 59
= 69 1
imp 3416 3252
spec 125 59 2137
spec 3417 59 3418
refl 59
law 3420
mp 3415 3419 3421
mp 3330 3414 3422
mp 3263 3326 3423
mp 3244 3256 3424
all 802
imp 3426 89
imp 811 3427
= 818 394
imp 3429 89
imp 453 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 255 3435
imp 3436 89
imp 1678 3437
imp 3438 89
all 3430
imp 3440 89
imp 3439 3441
all 3442
spec 1966 17 2137
spec 3443 5 3444
spec 3428 1 3445
mp 1682 3446 2137
mp 1963 3425 3447
mp 2420 2421 3448
intro 3449
mp 302 3240 3450
intro 3451
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
mp 1973 3236 3457
intro 3458
imp 1514 89
all 3460
= 1 142
imp 781 3462
= 1521 394
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 409 3468
imp 3469 89
imp 255 3470
imp 3471 89
imp 3463 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
spec 1536 17 2137
spec 3477 5 3478
all 789
imp 3480 89
spec 789 1 2137
imp 1713 780
+ 751 1
= 3484 394
imp 3485 89
imp 760 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 389 3491
imp 3492 89
imp 3483 3493
imp 3494 89
imp 1713 3462
+ 1620 5
= 3497 394
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 786 3502
imp 3503 89
imp 389 3504
imp 3505 89
imp 3496 3506
imp 3507 89
imp 3508 788
imp 3495 3509
= 142 0
imp 3511 781
* 394 17
+ 3513 1
= 3514 542
imp 3515 89
imp 2201 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 2389 3521
imp 3522 89
imp 3512 3523
imp 3524 89
= 1 394
imp 3511 3526
+ 1588 5
= 3528 542
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 760 3533
imp 3534 89
imp 2389 3535
imp 3536 89
imp 3527 3537
imp 3538 89
imp 3539 763
imp 3525 3540
all 3541
= 787 549
imp 3543 89
imp 786 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 523 3549
imp 3550 89
imp 782 3551
imp 3552 89
= 1 542
imp 780 3554
= 1503 549
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 453 3560
imp 3561 89
imp 523 3562
imp 3563 89
imp 3555 3564
imp 3565 89
= 818 542
imp 3566 3567
imp 3553 3568
all 3569
all 3570
spec 1699 127 2137
spec 3571 17 3572
spec 3542 5 3573
spec 3510 1 3574
mp 798 3575 2137
mp 1514 3576 2137
mp 819 3482 3577
intro 3578
mp 3481 2137 3579
intro 3580
gen 3581
mp 3461 3479 3582
intro 3583
dne 3584
intro 3585
gen 3586
gen 3587
gen 3588
mp 1967 3459 3589
intro 3590
spec 196 51 2137
mp 1960 3592 2137
intro 3593
mp 1961 3591 3594
intro 3595
= 2 51
imp 3597 89
all 3598
imp 3599 89
imp 112 1120
imp 1955 3601
imp 123 1120
imp 1221 3603
all 3604
spec 140 845 2137
spec 3605 0 3606
spec 3602 51 3607
mp 1955 3608 2137
spec 112 51 2137
mp 3600 3609 3610
mp 1960 3592 3611
intro 3612
mp 1956 3596 3613
intro 3614
= 127 208
imp 3616 89
all 3617
spec 213 17 2137
= 0 17
= 0 1
imp 3621 89
imp 259 3622
spec 204 0 2137
spec 3623 17 3624
mp 523 3625 2137
subst 1501 17 0 2137 2970
mp 3620 3626 3627
intro 3628
mp 1760 3619 3629
* 127 208
= 3631 235
= 127 17
imp 3632 3633
* 142 208
= 3635 236
= 142 5
imp 3636 3637
all 3638
spec 244 17 2137
spec 3639 5 3640
spec 3634 1 3641
= 268 70
* 127 142
= 3644 1
* 5 127
= 751 1
* 1 142
= 1620 3648
spec 66 127 2137
spec 3649 5 3650
subst 3647 163 3646 3651 2137
= 1 751
spec 3649 17 3650
refl 378
law 3655
subst 3653 378 929 3654 3656
subst 3645 378 3646 3652 3657
subst 3643 127 208 2137 3658
mp 237 3642 3659
mp 37 2137 3660
intro 3661
gen 3662
mp 3618 3630 3663
intro 3664
dne 3665
intro 3666
intro 3667
gen 3668
gen 3669
gen 3670
mp 1951 3615 3671
intro 3672
* 183 720
s 3674
= 7 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 5
= 896 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
* 6 549
s 3689
= 2244 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 394
= 720 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3703 89
imp 453 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3052 3709
imp 3688 3710
all 3711
imp 393 3712
all 3713
* 6 542
s 3715
= 592 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 142
= 549 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 760 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 1154 3735
imp 2278 3736
= 128 127
imp 3738 89
all 3739
imp 3740 89
spec 3713 17 2137
spec 107 17 2137
mp 3741 3742 3743
spec 3737 1 3744
mp 1068 3745 2137
mp 944 3746 2137
intro 3747
s 183
* 3749 720
s 3750
= 7 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 5
= 896 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 317 3704
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3052 3769
imp 3764 3770
all 3771
imp 786 3772
imp 3713 3773
all 3774
* 51 549
s 3776
= 7 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 5
= 720 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
= 7 0
imp 3791 89
all 3792
imp 3793 89
imp 3794 3730
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 1154 3799
imp 3790 3800
all 3801
imp 2425 3802
ind 3713
= 268 51
imp 3805 89
all 3806
imp 3807 89
spec 1475 17 2137
mp 1867 3809 2137
= 846 3777
imp 3811 89
all 3812
imp 3813 89
+ 3782 51
= 720 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
* 51 720
s 3823
= 184 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 17
= 896 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
= 7 3824
imp 3838 89
all 3839
imp 3840 89
+ 3829 5
= 896 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 119
imp 3837 3850
= 184 2395
imp 3852 89
all 3853
imp 3854 89
+ 2400 17
= 903 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
imp 2408 119
imp 3863 3864
all 3865
= 7 2207
imp 3867 89
all 3868
imp 3869 89
+ 2212 5
= 949 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3878 119
imp 2220 3879
all 3880
all 3881
= 956 492
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 490 3887
imp 3888 89
= 956 647
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 646 3894
imp 3895 89
imp 3896 119
imp 3889 3897
all 3898
all 3899
all 3900
spec 660 549 2137
spec 3901 542 3902
spec 3882 0 3903
spec 3866 1 3904
spec 3851 51 3905
mp 3790 3906 2137
mp 3822 3907 2137
subst 3052 1 51 3908 2137
mp 3808 3810 3909
intro 3910
dne 3911
intro 3912
intro 3913
gen 3914
intro 3915
mp 3803 3804 3916
= 7 898
imp 3918 89
all 3919
imp 3920 89
+ 904 5
= 903 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
imp 3929 89
all 3930
* 183 903
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 949 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
= 956 348
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 337 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
all 3959
spec 365 720 2137
spec 3960 549 3961
spec 3949 5 3962
= 7 591
imp 3964 89
all 3965
imp 3966 89
* 6 720
s 3968
= 2283 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 542
= 896 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
imp 3982 89
imp 3967 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
* 591 720
s 3989
= 7 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 5
= 896 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 89
all 4004
* 183 896
s 4006
= 7 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 5
= 903 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 949 348
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 337 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
all 4033
spec 365 549 2137
spec 4034 542 4035
spec 4023 17 4036
= 7 593
imp 4038 89
all 4039
imp 4040 89
* 6 896
s 4042
= 2692 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 549
= 903 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
imp 4056 89
imp 4041 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
* 542 1
= 4063 5
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 760 4057
imp 4069 89
imp 4070 89
all 4071
= 4063 17
imp 4073 89
all 4074
imp 4075 89
= 184 2222
imp 4077 89
all 4078
imp 4079 89
+ 2227 17
= 949 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
* 549 1
= 4089 5
imp 4090 89
all 4091
imp 4092 89
+ 2653 1
* 6 903
s 4095
= 4094 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 720
= 949 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
imp 4109 89
imp 2201 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4093 4115
imp 2478 4116
= 143 549
imp 4118 89
all 4119
imp 4120 89
= 592 549
imp 4122 89
all 4123
imp 4124 89
= 143 591
imp 4126 89
all 4127
imp 4128 89
= 2523 593
imp 4130 89
all 4131
imp 4132 89
imp 2443 2531
imp 4133 4134
+ 542 1
= 4136 17
imp 4137 89
all 4138
imp 4139 89
= 4136 5
imp 4141 89
all 4142
imp 4143 89
imp 123 4144
imp 4140 4145
all 4146
spec 140 127 2137
spec 4147 313 4148
spec 4135 542 4149
spec 117 127 2137
mp 4129 4150 4151
mp 4125 4152 2137
mp 4121 2137 4153
spec 4117 5 4154
mp 4088 4155 2137
= 4063 1069
imp 4157 89
all 4158
imp 4159 89
imp 4068 4076
imp 4160 4161
imp 4161 4160
imp 4163 89
imp 4162 4164
= 846 542
imp 4166 89
all 4167
imp 4168 89
imp 1204 3554
imp 3029 4170
all 4171
imp 4172 89
imp 4169 4173
imp 4174 89
= 846 549
imp 4176 89
all 4177
imp 4178 89
= 59 720
imp 4180 89
all 4181
imp 4182 89
= 1 549
imp 1204 4184
imp 4183 4185
all 4186
imp 4187 89
imp 4179 4188
imp 4189 89
= 4089 69
imp 4191 89
all 4192
imp 4193 89
= 4089 17
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4199 4093
imp 4194 4200
imp 4200 4194
imp 4202 89
imp 4201 4203
imp 4204 89
imp 4190 4205
= 846 720
imp 4207 89
all 4208
imp 4209 89
= 59 896
imp 4211 89
all 4212
imp 4213 89
= 1 720
imp 1204 4215
imp 4214 4216
all 4217
imp 4218 89
imp 4210 4219
imp 4220 89
* 720 1
= 4222 69
imp 4223 89
all 4224
imp 4225 89
= 4222 17
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
= 4222 5
imp 4232 89
all 4233
imp 4234 89
imp 4231 4235
imp 4226 4236
imp 4236 4226
imp 4238 89
imp 4237 4239
imp 4240 89
imp 4221 4241
all 4242
spec 1877 394 2137
spec 4243 1 4244
spec 4206 5 4245
mp 4175 4246 2137
mp 4162 2137 2137
intro 4248
intro 4249
mp 4165 4247 4250
intro 4251
dne 4252
= 1 1069
= 695 2363
imp 4255 89
all 4256
imp 4257 89
+ 2368 127
= 949 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
= 1071 2363
imp 4267 89
all 4268
imp 4269 89
+ 2368 1069
= 949 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
s 929
+ 4279 1
= 4280 951
imp 4281 89
all 4282
imp 4283 89
+ 957 929
= 956 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
= 7 951
imp 4293 89
all 4294
imp 4295 89
+ 957 5
= 956 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
= 1069 1
imp 4304 4305
imp 4292 4306
= 184 2793
imp 4308 89
all 4309
imp 4310 89
+ 2798 17
= 2487 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 2806 119
imp 4319 4320
all 4321
* 313 2487
s 4323
= 184 4324
imp 4325 89
all 4326
imp 4327 89
* 1 4324
+ 4329 17
= 2500 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
= 7 4324
imp 4338 89
all 4339
imp 4340 89
+ 4329 5
= 2500 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 4349 119
imp 4337 4350
all 4351
all 4352
= 2643 492
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 490 4358
imp 4359 89
= 2643 647
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 646 4365
imp 4366 89
imp 4367 119
imp 4360 4368
all 4369
all 4370
all 4371
spec 660 903 2137
spec 4372 896 4373
spec 4353 313 4374
spec 4322 64 4375
spec 4307 17 4376
= 2244 720
imp 4378 89
all 4379
imp 4380 89
* 593 896
s 4382
= 7 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 5
= 903 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
s 3646
+ 4397 1
= 4398 951
imp 4399 89
all 4400
imp 4401 89
+ 957 3646
= 956 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
imp 4396 4410
imp 2891 4411
imp 4381 4412
= 2283 896
imp 4414 89
all 4415
imp 4416 89
* 2282 903
s 4418
= 7 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 5
= 949 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
= 1071 2793
imp 4433 89
all 4434
imp 4435 89
+ 2798 1069
= 2487 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4432 4444
imp 2791 4445
imp 4417 4446
all 4447
= 695 903
imp 4449 89
all 4450
imp 4451 89
* 313 949
s 4453
= 7 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 5
= 956 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
* 1072 2487
s 4468
= 1071 4469
imp 4470 89
all 4471
imp 4472 89
* 1 4469
+ 4474 1069
= 2500 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4473 4480
imp 4481 89
imp 4467 4482
imp 4337 4483
imp 4452 4484
all 4485
all 4486
spec 4487 127 2137
spec 4448 5 4488
spec 4413 1 4489
mp 4125 4490 2137
mp 4088 4491 2137
mp 4003 4492 2137
mp 4278 4377 4493
mp 4266 4494 2137
refl 64
law 4496
subst 4254 64 17 4495 4497
subst 4093 17 64 4498 2137
mp 4160 4253 4499
mp 4068 4500 2137
mp 4076 4156 4501
= 7 2282
imp 4503 89
all 4504
imp 4505 89
imp 4506 4110
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
spec 4509 1 2137
imp 4144 201
imp 713 4513
= 695 17
imp 4515 89
all 4516
imp 4517 89
= 695 5
imp 4519 89
all 4520
imp 4521 89
imp 123 4522
imp 4518 4523
all 4524
spec 140 208 2137
spec 4525 142 4526
spec 4514 591 4527
mp 760 4528 2137
spec 117 142 2137
mp 4133 4529 4530
mp 4041 2137 4531
mp 4056 4532 2137
intro 4533
mp 4059 4512 4534
intro 4535
intro 4536
mp 4056 2137 2137
intro 4538
intro 4539
mp 4069 2137 4540
intro 4541
dne 4542
mp 4056 4537 4543
intro 4544
mp 760 2137 2137
intro 4546
intro 4547
mp 4069 2137 4548
intro 4549
dne 4550
mp 760 4545 4551
intro 4552
mp 4070 4553 2137
mp 4511 2137 4554
intro 4555
gen 4556
mp 4072 4502 4557
intro 4558
dne 4559
mp 4062 2137 4560
intro 4561
= 592 591
imp 4563 89
all 4564
imp 4565 89
= 2283 3990
imp 4567 89
all 4568
imp 4569 89
+ 3995 542
= 896 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4578 89
imp 4566 4579
imp 4580 89
spec 4060 127 2137
spec 107 313 2137
mp 4566 2137 4583
= 394 1
imp 4067 4585
imp 4585 4067
imp 4587 89
imp 4586 4588
= 542 1
imp 4093 4590
imp 4590 4093
imp 4592 89
imp 4591 4593
imp 4594 89
imp 1211 4595
imp 4190 4596
spec 1885 394 2137
spec 4597 1 4598
mp 4175 4599 2137
imp 4396 1211
imp 4381 4601
= 184 896
imp 4603 89
all 4604
imp 4605 89
imp 3946 1211
imp 4606 4607
all 4608
spec 4609 127 2137
spec 4602 1 4610
mp 4125 4611 2137
mp 4003 4612 2137
mp 1211 4600 4613
mp 4586 2137 2137
intro 4615
intro 4616
mp 4589 4614 4617
intro 4618
dne 4619
mp 4067 4620 2137
refl 394
law 4622
subst 3554 394 1 4621 4623
subst 4396 1 394 4624 2137
mp 4578 4584 4625
intro 4626
mp 4581 4582 4627
intro 4628
mp 4062 2137 4629
intro 4630
mp 4068 4562 4631
intro 4632
dne 4633
mp 4062 2137 4634
intro 4635
gen 4636
mp 4005 4037 4637
intro 4638
dne 4639
mp 3988 2137 4640
intro 4641
gen 4642
mp 3931 3963 4643
intro 4644
dne 4645
intro 4646
intro 4647
gen 4648
intro 4649
intro 4650
gen 4651
mp 3775 3917 4652
mp 3714 3748 4653
intro 4654
intro 4655
intro 4656
intro 4657
intro 4658
intro 4659
gen 4660
gen 4661
gen 4662
gen 4663
gen 4664
gen 4665
gen 4666
mp 1945 3673 4667
intro 4668
mp 1208 2137 2137
intro 4670
intro 4671
mp 1210 2137 4672
intro 4673
dne 4674
spec 1207 5 4675
mp 944 4676 2137
= 51 5
= 51 1
imp 4679 89
imp 1120 4680
spec 204 51 2137
spec 4681 5 4682
mp 1404 2137 3169
intro 4684
dne 4685
mp 1221 4683 4686
refl 5
law 4688
subst 1399 5 51 2137 4689
mp 4678 4687 4690
intro 4691
mp 1202 4677 4692
intro 4693
mp 1879 2137 4694
spec 92 5 2137
subst 1154 5 1 2137 4696
intro 4697
mp 1808 4695 4698
intro 4699
intro 4700
intro 4701
gen 4702
gen 4703
mp 1886 4669 4704
intro 4705
imp 276 1154
imp 1154 276
imp 4708 89
imp 4707 4709
imp 398 1203
imp 298 4711
all 4712
= 59 161
imp 4714 89
all 4715
imp 4716 89
imp 4717 298
imp 298 4717
imp 4719 89
imp 4718 4720
imp 4721 89
imp 4713 4722
all 4723
spec 1856 5 2137
spec 4724 1 4725
spec 1854 17 4726
imp 1204 3462
imp 398 4728
all 4729
imp 4730 89
imp 3362 4731
mp 4730 2137 2137
intro 4733
intro 4734
mp 4732 2137 4735
intro 4736
dne 4737
spec 4729 1 4738
mp 527 4739 2137
mp 1204 4740 2137
subst 527 1 127 4741 2137
mp 1645 2137 4742
intro 4743
dne 4744
intro 4745
intro 4746
gen 4747
mp 2087 4727 4748
mp 4707 2137 2137
intro 4750
intro 4751
mp 4710 4749 4752
intro 4753
dne 4754
mp 276 4755 2137
intro 4756
intro 4757
mp 1870 2137 4758
= 1 69
* 1 17
= 70 4761
spec 66 5 2137
spec 4762 1 4763
subst 4760 59 64 4764 3421
= 1620 69
imp 4766 89
all 4767
imp 4768 89
imp 3078 4769
= 1588 17
imp 4771 89
all 4772
imp 4773 89
= 1588 69
imp 4775 89
all 4776
imp 4777 89
imp 4774 4778
all 4779
spec 279 17 2137
spec 4780 1 4781
spec 4770 5 4782
mp 1868 2137 2137
mp 1154 4783 4784
subst 3052 64 59 4765 4785
mp 276 2137 4786
intro 4787
= 1620 163
imp 4789 89
all 4790
imp 4791 89
imp 1645 4792
spec 4780 5 4781
spec 4793 1 4794
mp 272 4795 2137
mp 276 2137 4796
intro 4797
mp 1868 4788 4798
intro 4799
dne 4800
intro 4801
mp 1871 4759 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
mp 1878 4706 4808
intro 4809
imp 1799 298
imp 298 1799
imp 4812 89
imp 4811 4813
= 59 3644
imp 4815 89
all 4816
imp 4817 89
imp 4818 446
imp 446 4818
imp 4820 89
imp 4819 4821
imp 4822 89
imp 4713 4823
imp 4717 527
imp 527 4717
imp 4826 89
imp 4825 4827
imp 4828 89
imp 1832 4829
all 4830
spec 1844 5 2137
spec 4831 17 4832
spec 4824 1 4833
mp 1848 4834 2137
mp 4811 2137 2137
intro 4836
intro 4837
mp 4814 4835 4838
intro 4839
dne 4840
subst 944 69 1069 3102 2137
mp 1799 4841 4842
intro 4843
mp 1849 2137 4844
= 1 378
refl 69
law 4847
subst 4846 69 1069 3102 4848
= 70 163
imp 4850 89
all 4851
imp 4852 89
imp 1979 4853
spec 279 1 2137
spec 278 5 4855
spec 4854 17 4856
mp 298 4857 2137
subst 944 1069 69 4849 4858
intro 4859
mp 1850 4845 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
mp 1857 4810 4866
intro 4867
* 17 51
spec 53 17 2137
= 59 163
imp 4871 89
all 4872
imp 4873 89
imp 446 1471
imp 298 4875
all 4876
imp 4877 89
imp 1817 4878
imp 4879 89
imp 4880 89
imp 97 4881
imp 4882 89
= 55 127
imp 4884 89
all 4885
imp 4886 89
imp 527 1471
imp 446 4888
all 4889
imp 4890 89
imp 4887 4891
imp 4892 89
imp 4893 89
imp 1817 4894
imp 4895 89
= 59 751
imp 4897 89
all 4898
imp 4899 89
* 142 51
= 59 4901
imp 4902 89
all 4903
imp 4904 89
imp 4900 4905
imp 4717 4906
imp 4896 4907
= 55 142
imp 4909 89
all 4910
imp 4911 89
imp 398 1471
imp 527 4913
all 4914
imp 4915 89
imp 4912 4916
imp 4917 89
imp 4918 89
imp 4887 4919
imp 4920 89
= 59 4869
imp 4922 89
all 4923
imp 4924 89
imp 1795 4925
imp 1799 4926
imp 4921 4927
all 4928
imp 1777 527
imp 398 4930
all 4931
imp 4932 89
imp 1769 4933
imp 4934 89
imp 4935 89
imp 1773 4936
imp 4937 89
imp 1791 1799
imp 1795 4939
imp 4938 4940
all 4941
all 4942
spec 1806 1 2137
spec 1805 5 4944
spec 4943 51 4945
spec 4929 17 4946
spec 4908 1 4947
spec 1828 1 2137
spec 1827 5 4949
mp 1832 4950 2137
mp 4883 4948 4951
= 4761 70
spec 4872 17 2137
= 1 163
spec 3100 1 3101
refl 70
law 4957
subst 4955 70 4761 4956 4958
mp 4953 4954 4959
intro 4960
mp 4874 4952 4961
mp 1836 4962 2137
subst 944 4869 17 4870 4963
intro 4964
mp 1837 2137 4965
= 70 761
imp 4967 89
all 4968
imp 4969 89
imp 1999 4970
spec 278 17 4855
spec 4971 5 4972
mp 446 4973 2137
intro 4974
mp 1838 4966 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
mp 1845 4868 4981
intro 4982
spec 97 5 2137
mp 1817 2137 4984
spec 97 1 2137
mp 97 2137 4986
spec 1809 1 2137
spec 1808 51 4988
mp 1203 4989 2189
intro 4990
intro 4991
gen 4992
mp 1820 4987 4993
intro 4994
mp 1823 4985 4995
intro 4996
intro 4997
gen 4998
gen 4999
mp 1829 4983 5000
intro 5001
gen 4698
gen 5003
mp 1810 5002 5004
intro 5005
* 127 542
= 59 5007
imp 5008 89
all 5009
imp 5010 89
* 127 394
= 59 5012
imp 5013 89
all 5014
imp 5015 89
* 142 549
= 59 5017
imp 5018 89
all 5019
imp 5020 89
* 142 542
= 59 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 298
imp 5021 5027
all 5028
imp 5029 89
imp 5016 5030
imp 5031 89
imp 5032 89
imp 5011 5033
imp 5034 89
imp 5035 89
all 5036
* 394 720
= 59 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 1538
all 5043
imp 5044 89
imp 298 5045
imp 5046 89
imp 5047 89
imp 5021 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
* 5 142
spec 1749 5054 2137
spec 5053 3646 5055
= 70 3644
imp 5057 89
all 5058
imp 5059 89
= 268 5012
imp 5061 89
all 5062
imp 5063 89
= 268 5007
imp 5065 89
all 5066
imp 5067 89
mp 5032 2137 2137
intro 5069
intro 5070
mp 5034 2137 5071
intro 5072
dne 5073
mp 5029 2137 2137
intro 5075
intro 5076
mp 5031 5074 5077
intro 5078
dne 5079
spec 5028 17 5080
= 1787 1787
spec 5066 394 2137
refl 1787
law 5084
mp 5082 5083 5085
intro 5086
mp 5068 5081 5087
= 945 945
spec 5062 142 2137
refl 945
law 5091
mp 5089 5090 5092
intro 5093
mp 5064 5088 5094
* 142 394
= 268 5096
imp 5097 89
all 5098
imp 5099 89
= 70 5096
imp 5101 89
all 5102
imp 5103 89
imp 1154 3052
imp 1645 5105
= 1588 5
imp 5107 89
all 5108
imp 5109 89
imp 944 5110
imp 4774 5111
all 5112
spec 1158 17 2137
spec 5113 5 5114
spec 5106 3644 5115
= 268 5022
imp 5117 89
all 5118
imp 5119 89
= 268 5017
imp 5121 89
all 5122
imp 5123 89
* 394 549
= 59 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 446
imp 5042 5130
= 70 5022
imp 5132 89
all 5133
imp 5134 89
all 5131
imp 5136 89
imp 5135 5137
= 70 5017
imp 5139 89
all 5140
imp 5141 89
imp 5138 89
imp 5143 89
imp 5142 5144
mp 5143 2137 2137
intro 5146
intro 5147
mp 5145 2137 5148
intro 5149
dne 5150
mp 5136 2137 2137
intro 5152
intro 5153
mp 5138 5151 5154
intro 5155
dne 5156
spec 5131 17 5157
mp 5124 5158 2137
mp 5120 5159 2137
mp 272 5116 5160
* 394 542
= 59 5162
imp 5163 89
all 5164
imp 5165 89
* 3513 1
= 5167 1586
imp 5168 89
all 5169
imp 5170 89
imp 944 5171
* 542 17
* 5173 1
* 542 5
= 5174 5175
imp 5176 89
all 5177
imp 5178 89
imp 944 5179
all 5180
spec 1758 127 2137
spec 5181 1 5182
spec 5172 142 5183
imp 3029 1777
imp 4183 5185
= 1588 542
imp 5187 89
all 5188
imp 5189 89
all 5186
imp 5191 89
imp 5190 5192
= 1588 549
imp 5194 89
all 5195
imp 5196 89
imp 5193 89
imp 5198 89
imp 5197 5199
mp 5198 2137 2137
intro 5201
intro 5202
mp 5200 2137 5203
intro 5204
dne 5205
mp 5191 2137 2137
intro 5207
intro 5208
mp 5193 5206 5209
intro 5210
dne 5211
spec 5186 1 5212
* 761 1
= 5214 5017
imp 5215 89
all 5216
imp 5217 89
imp 1713 89
imp 3511 89
imp 5171 944
imp 5220 5221
= 394 0
imp 5223 89
imp 5179 944
imp 5224 5225
all 5226
spec 1764 127 2137
spec 5227 1 5228
spec 5222 542 5229
mp 5219 5230 2137
= 1 761
refl 268
law 5233
subst 5232 268 5 2137 5234
mp 5142 2137 2137
intro 5236
intro 5237
mp 5145 2137 5238
intro 5239
dne 5240
subst 5042 5 268 5235 5241
mp 5218 5231 5242
mp 3029 5213 5243
= 5214 5022
imp 5245 89
all 5246
imp 5247 89
spec 5222 394 5229
mp 5219 5249 2137
mp 5135 2137 2137
intro 5251
intro 5252
mp 5138 5151 5253
intro 5254
dne 5255
subst 5129 5 268 5235 5256
mp 5248 5250 5257
mp 1777 5244 5258
mp 398 5184 5259
subst 5166 268 5 2137 5260
mp 5104 5161 5261
mp 5100 2137 5262
intro 5263
gen 5264
mp 1153 5095 5265
intro 5266
dne 5267
mp 5060 2137 5268
intro 5269
gen 5270
mp 5037 5056 5271
intro 5272
dne 5273
mp 1799 2137 5274
intro 5275
= 1 929
= 3099 0
subst 1399 5 0 2137 4689
spec 49 17 2137
subst 5278 0 5 5279 5280
refl 1069
law 5282
subst 5277 1069 0 5281 5283
spec 102 1 2137
subst 944 0 1069 5284 5285
mp 1799 2137 5286
intro 5287
mp 1340 5276 5288
intro 5289
dne 5290
intro 5291
intro 5292
intro 5293
gen 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 1807 5006 5299
intro 5300
spec 270 1 2137
= 142 208
imp 5303 89
all 5304
spec 213 127 2137
mp 5219 5306 2137
= 163 17
* 163 208
= 5309 235
* 161 208
= 5311 3631
= 161 127
imp 5312 5313
* 394 127
* 5315 208
= 5316 236
= 5315 5
imp 5317 5318
all 5319
spec 244 163 2137
spec 5320 17 5321
spec 5314 1 5322
* 161 1
= 5324 268
* 161 394
= 5326 1
* 751 5
* 394 142
* 5329 17
= 5330 1
* 1 394
= 1588 5332
spec 66 142 2137
spec 5333 17 5334
subst 5331 161 945 5335 2137
* 5 3644
= 1 5330
* 3644 5
* 5096 17
= 5340 1
* 127 5054
* 142 1787
= 5343 1
* 3646 142
* 945 1
* 17 1620
= 5346 5347
* 163 1
* 127 59
= 5349 5350
all 5351
spec 86 5 2137
spec 5352 127 5353
spec 5348 142 5354
* 163 142
= 5326 5332
refl 5356
law 5358
subst 5357 163 3646 3651 5359
= 1 5326
* 142 70
= 5324 5362
* 1586 1
* 394 59
= 5364 5365
all 5366
spec 86 127 2137
spec 5367 5 5368
spec 5363 142 5369
subst 5361 5356 5342 5370 5359
subst 5344 5356 5345 5360 5371
subst 5344 5345 5337 5355 5372
* 127 761
* 142 3513
= 5375 1620
spec 5333 5 5334
refl 5374
law 5378
subst 5376 761 5054 5377 5379
* 5096 1
* 142 1588
= 5381 5382
spec 5367 142 5368
spec 5383 5 5384
subst 5341 5374 5342 5380 5385
subst 5341 5342 5337 5373 5386
= 5330 4761
spec 5333 127 5334
refl 5328
law 5390
subst 5388 751 3644 5389 5391
subst 5331 5339 5337 5387 5392
subst 5338 5328 5337 5393 5391
subst 5327 5345 5337 5355 5360
subst 5327 5337 5328 5394 5395
subst 5327 5328 945 5336 5396
subst 5325 142 208 2137 5397
mp 5310 5323 5398
mp 5308 2137 5399
intro 5400
gen 5401
mp 5305 5307 5402
intro 5403
dne 5404
mp 839 5302 5405
intro 5406
mp 272 2137 5407
intro 5408
gen 5409
mp 1754 2137 5410
intro 5411
dne 5412
intro 5413
intro 5414
gen 5415
gen 5416
gen 5417
mp 1765 5301 5418
intro 5419
* 751 1
= 5421 161
imp 5422 89
all 5423
imp 5424 89
spec 5423 1 2137
= 5328 1
* 127 70
* 142 163
= 5429 1620
refl 5428
law 5431
subst 5430 70 5 2137 5432
* 1 929
= 1 5429
= 5429 1
* 127 4761
* 142 3646
= 5438 1
* 1 378
* 5 751
= 5441 59
refl 5440
law 5443
subst 5442 378 929 3654 5444
* 3099 17
* 5054 1
* 5 1620
= 5447 5448
spec 86 1 2137
spec 85 127 5450
spec 5449 17 5451
* 268 17
* 761 127
= 5454 3099
spec 3649 1 3650
refl 5453
law 5457
subst 5455 268 3099 5456 5458
= 1 5454
* 142 59
= 5214 5461
spec 5367 1 5368
spec 5462 17 5463
subst 5460 5453 5437 5464 5458
subst 5439 5453 5446 5459 5465
subst 5439 5446 5440 5452 5466
subst 5439 5440 5434 5445 5467
subst 5430 70 4761 4956 5432
subst 5436 5437 5434 5468 5469
subst 5435 5428 5434 5470 5432
* 929 1
= 5339 1
* 17 3099
= 5342 1
* 4761 127
* 3646 1
* 5 268
= 5477 5478
spec 85 17 5450
spec 5479 127 5480
* 70 127
= 5356 3648
refl 5482
law 5484
subst 5483 70 4761 4956 5485
= 1 5356
all 5462
spec 86 17 2137
spec 5488 1 5489
spec 5351 127 5490
subst 5487 5482 5474 5491 5485
subst 5475 5482 5476 5486 5492
subst 5475 5476 5434 5481 5493
* 17 268
= 5374 268
refl 5495
law 5497
subst 5496 268 3099 5456 5498
* 3644 1
* 127 1620
= 5500 5501
spec 5488 127 5489
spec 5502 1 5503
subst 5473 5495 5474 5499 5504
subst 5473 5474 5434 5494 5505
= 5328 64
refl 1751
law 5508
subst 5507 378 929 3654 5509
subst 5427 5472 5434 5506 5510
subst 5427 5434 5428 5471 5511
subst 5427 5428 163 5433 5512
mp 1752 5426 5513
intro 5514
mp 5425 2137 5515
intro 5516
gen 5517
mp 943 2137 5518
intro 5519
dne 5520
intro 5521
gen 5522
gen 5523
gen 5524
mp 1759 5420 5525
intro 5526
= 25 17
imp 5528 89
all 5529
imp 5530 89
imp 398 1538
all 5532
imp 5533 89
imp 298 5534
imp 5535 89
imp 5536 89
imp 527 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 3741 5542
= 25 142
imp 5544 89
all 5545
imp 5546 89
imp 5547 1744
all 5548
spec 1747 5 2137
spec 5549 5 5550
spec 5543 1 5551
spec 107 5 2137
mp 5531 5552 5553
gen 5554
gen 5555
mp 1750 5527 5556
intro 5557
= 25 313
imp 5559 89
all 5560
imp 5561 89
imp 5562 1744
all 5563
all 5564
imp 1747 5565
all 5566
= 25 0
imp 5568 89
all 5569
imp 5570 89
imp 5571 1744
all 5572
all 5573
ind 1747
imp 446 1482
all 5576
imp 5577 89
imp 92 5578
imp 5579 89
imp 5580 89
imp 298 5581
imp 5582 89
spec 1742 1 2137
imp 446 446
imp 298 5585
all 5586
imp 5587 89
imp 1427 5588
imp 5589 89
imp 5590 89
imp 944 5591
imp 5592 89
spec 1480 5 2137
mp 5571 5594 2137
subst 1399 5 0 5595 4689
spec 1490 1 2137
subst 5593 0 5 5596 5597
mp 5583 5584 5598
intro 5599
intro 5600
gen 5601
gen 5602
mp 5574 5575 5603
imp 780 1205
= 1503 17
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 453 5610
imp 5611 89
imp 523 5612
imp 5613 89
imp 5605 5614
imp 5615 89
imp 5616 89
all 5617
spec 1536 1 2137
spec 1535 5 5619
imp 1735 89
all 5621
imp 5622 89
imp 1671 89
all 5624
= 25 394
imp 5626 89
all 5627
imp 5628 89
imp 5629 1744
= 25 542
imp 5631 89
all 5632
imp 5633 89
imp 5634 1744
all 5635
spec 5636 1 2137
spec 5630 17 5637
spec 282 1 2137
spec 281 127 5639
= 128 591
imp 5641 89
all 5642
imp 5643 89
imp 665 201
imp 1097 5645
spec 4525 17 4526
spec 5646 313 5647
mp 5613 2137 2137
intro 5649
intro 5650
mp 5615 2137 5651
intro 5652
dne 5653
imp 3620 89
imp 3622 259
imp 112 5656
spec 225 0 2137
spec 5657 17 5658
mp 2425 5659 2451
refl 0
law 5661
subst 206 0 17 2137 5662
mp 780 2137 5663
intro 5664
mp 5655 5660 5665
mp 523 5654 5666
mp 453 2137 2137
intro 5668
intro 5669
mp 5611 5667 5670
intro 5671
dne 5672
mp 453 5648 5673
mp 5644 5674 2137
mp 3967 5640 5675
mp 393 5638 5676
imp 1777 1655
all 5678
imp 5679 89
imp 527 5680
imp 5681 89
imp 5682 89
imp 398 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
spec 5686 1 2137
= 17 127
imp 3511 5690
+ 1588 127
= 5692 142
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 750 5697
imp 5698 89
imp 2389 5699
imp 5700 89
imp 5691 5701
imp 5702 89
imp 1777 298
imp 527 5704
all 5705
imp 5706 89
imp 398 5707
imp 5708 89
imp 5709 89
imp 446 5710
imp 5711 89
imp 5712 5685
imp 5703 5713
= 5 142
imp 5223 5715
= 246 542
imp 5717 89
all 5718
imp 5719 89
+ 4063 17
= 5721 394
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 713 5726
imp 5727 89
imp 5720 5728
imp 5729 89
imp 5716 5730
imp 5731 89
imp 3029 298
imp 446 5733
all 5734
imp 5735 89
imp 1777 5736
imp 5737 89
imp 5738 89
imp 298 5739
imp 5740 89
imp 3029 5704
all 5742
imp 5743 89
imp 398 5744
imp 5745 89
imp 5746 89
imp 1777 5747
imp 5748 89
imp 5741 5749
imp 5732 5750
all 5751
= 542 0
imp 5753 1714
= 246 549
imp 5755 89
all 5756
imp 5757 89
= 184 549
imp 5759 89
all 5760
imp 5761 89
+ 4089 17
= 5763 127
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
imp 5758 5770
imp 5771 89
imp 5754 5772
imp 5773 89
imp 4183 298
imp 446 5775
all 5776
imp 5777 89
imp 3029 5778
imp 5779 89
imp 5780 89
imp 298 5781
imp 5782 89
imp 4183 1547
all 5784
imp 5785 89
imp 446 5786
imp 5787 89
imp 5788 89
imp 3029 5789
imp 5790 89
imp 5783 5791
imp 5774 5792
all 5793
all 5794
spec 1740 127 2137
spec 5795 17 5796
spec 5752 5 5797
spec 5714 1 5798
mp 1727 5799 2137
mp 1671 5800 2137
mp 1735 5689 5801
intro 5802
mp 5688 2137 5803
intro 5804
gen 5805
mp 5625 5677 5806
intro 5807
dne 5808
mp 5623 2137 5809
intro 5810
gen 5811
mp 5618 5620 5812
intro 5813
dne 5814
mp 1744 2137 5815
intro 5816
subst 5593 0 5 5279 5597
mp 5583 5584 5818
intro 5819
mp 1744 2137 5820
intro 5821
mp 1340 5817 5822
intro 5823
dne 5824
intro 5825
gen 5826
gen 5827
intro 5828
gen 5829
mp 5567 5604 5830
mp 1748 5558 5831
intro 5832
imp 398 5704
all 5834
imp 5835 89
imp 398 5836
imp 5837 89
imp 5838 89
imp 527 5839
imp 5840 89
imp 5841 5685
imp 1777 1538
all 5843
imp 5844 89
imp 298 5845
imp 5846 89
imp 5847 89
imp 398 5848
imp 5849 89
imp 446 5704
all 5851
imp 5852 89
imp 398 5853
imp 5854 89
imp 5855 89
imp 298 5856
imp 5857 89
imp 5850 5858
all 5859
spec 1558 17 2137
spec 5860 127 5861
spec 5842 1 5862
+ 142 1588
= 1597 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 142 5175
+ 394 4063
= 5872 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5712 5841
imp 5880 5881
* 549 5
+ 394 5883
+ 127 4089
= 5884 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 398 5733
all 5893
imp 5894 89
imp 1777 5895
imp 5896 89
imp 5897 89
imp 527 5898
imp 5899 89
imp 5900 5741
imp 5892 5901
all 5902
* 720 5
+ 142 5904
+ 127 4222
= 5905 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 527 5775
all 5914
imp 5915 89
imp 3029 5916
imp 5917 89
imp 5918 89
imp 446 5919
imp 5920 89
imp 5921 5783
imp 5913 5922
all 5923
all 5924
spec 1676 127 2137
spec 5925 5 5926
spec 5903 17 5927
spec 5882 1 5928
imp 3511 1501
= 3528 142
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 760 5935
imp 5936 89
imp 2389 5937
imp 5938 89
imp 5930 5939
imp 5940 89
+ 17 5175
= 5942 5873
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5941 5949
+ 542 268
= 1574 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 3474 5958
all 5959
spec 1711 17 2137
spec 5960 127 5961
spec 5950 5 5962
mp 1727 5963 2137
mp 5871 5929 5964
mp 1671 5965 2137
mp 1663 5863 5966
intro 5967
intro 5968
gen 5969
gen 5970
gen 5971
gen 5972
mp 1741 5833 5973
intro 5974
imp 811 89
all 5976
imp 3439 89
all 5978
imp 5979 89
spec 1686 17 2137
spec 5980 5 5981
+ 394 1620
= 1619 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
spec 5988 1 2137
+ 5 70
* 17 0
+ 127 5993
= 5992 5994
spec 1703 0 2137
= 1574 1
+ 163 17
= 5998 1
* 127 0
+ 142 6000
= 1 6001
= 6001 1
add0 127
law 6004
= 6001 143
mul0 17
law 6007
refl 5994
law 6009
subst 6006 5993 0 6008 6010
subst 6003 3301 127 6005 6011
subst 6002 5994 127 6012 6010
= 5 127
imp 780 6014
= 184 127
imp 6016 89
all 6017
imp 6018 89
+ 268 17
= 6020 142
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6019 6025
imp 6026 89
imp 523 6027
imp 6028 89
imp 6015 6029
imp 6030 89
imp 1713 781
= 162 394
imp 6033 89
imp 760 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 389 6039
imp 6040 89
imp 6032 6041
imp 6042 89
imp 3508 801
imp 6043 6044
spec 3542 1 3573
spec 6045 5 6046
mp 811 6047 2137
mp 6031 6048 2137
subst 5999 127 5994 6013 6049
+ 4761 5
= 1 5998
= 5998 42
refl 1521
law 6054
subst 6053 70 4761 4956 6055
subst 6052 1521 6051 6056 6055
+ 5 4761
= 25 42
spec 15 5 2137
spec 6059 4761 6060
= 1574 25
refl 5992
law 6063
subst 6062 70 4761 4956 6064
subst 5997 6058 6051 6061 6065
subst 5997 6051 1521 6057 6066
subst 5997 1521 5994 6050 6067
mp 5995 5996 6068
intro 6069
mp 1705 5991 6070
intro 6071
mp 5990 2137 6072
intro 6073
gen 6074
mp 5977 5982 6075
intro 6076
dne 6077
intro 6078
gen 6079
gen 6080
gen 6081
mp 1712 5975 6082
intro 6083
imp 3508 791
imp 3495 6085
imp 389 6086
imp 3539 766
imp 3525 6088
imp 2389 6089
all 6090
imp 3567 89
imp 453 6092
imp 6093 89
imp 3566 6094
imp 3553 6095
imp 523 6096
all 6097
all 6098
spec 1693 127 2137
spec 6099 17 6100
spec 6091 5 6101
spec 6087 1 6102
mp 523 6103 5666
mp 798 6104 2137
mp 1514 6105 2137
mp 819 2137 2137
intro 6107
intro 6108
mp 821 6106 6109
intro 6110
dne 6111
mp 819 2137 6112
intro 6113
= 475 1
mp 1502 2137 2137
intro 6116
intro 6117
mp 1513 2137 6118
intro 6119
dne 6120
mp 780 6121 2137
spec 3 1 2137
= 475 13
* 0 5
spec 49 5 2137
= 378 4761
subst 6127 17 0 2137 4848
subst 3061 6125 0 6126 6128
refl 818
law 6130
subst 6124 69 0 6129 6131
subst 6115 2 1 6123 6132
subst 6115 1 127 6122 6133
mp 819 2137 6134
intro 6135
mp 1760 6114 6136
intro 6137
dne 6138
intro 6139
intro 6140
gen 6141
gen 6142
gen 6143
gen 6144
mp 1700 6084 6145
intro 6146
mp 795 2137 2137
intro 6148
intro 6149
mp 797 2137 6150
intro 6151
dne 6152
mp 523 6153 2137
= 475 142
imp 6155 89
imp 1097 6156
imp 6157 89
= 1716 394
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 1097 6163
imp 6164 89
imp 750 6160
imp 6166 89
+ 5329 1
= 6168 542
imp 6169 89
imp 2201 6170
imp 6171 89
imp 1714 89
imp 2904 6173
+ 751 5
= 6175 394
imp 6176 89
imp 541 6177
imp 6178 89
+ 5329 17
= 6180 542
imp 6181 89
imp 895 6182
imp 6183 89
+ 1586 1
= 6185 542
imp 6186 89
imp 2201 6187
imp 6188 89
imp 3637 769
imp 6190 89
imp 6189 6191
imp 6184 6192
* 542 394
+ 6194 127
= 6195 549
imp 6196 89
imp 4125 6197
imp 6198 89
= 7 549
imp 6200 89
all 6201
imp 6202 89
+ 5175 1
= 6204 549
imp 6205 89
imp 6203 6206
imp 6207 89
= 394 5
imp 2904 89
imp 6209 6210
imp 6211 89
imp 6208 6212
imp 6199 6213
all 6214
* 549 542
+ 6216 17
= 6217 720
imp 6218 89
imp 2636 6219
imp 6220 89
= 7 720
imp 6222 89
all 6223
imp 6224 89
+ 5883 1
= 6226 720
imp 6227 89
imp 6225 6228
imp 6229 89
= 542 5
imp 6231 769
imp 6232 89
imp 6230 6233
imp 6221 6234
all 6235
all 6236
= 695 896
imp 6238 89
all 6239
imp 6240 89
* 720 127
+ 6242 17
= 6243 896
imp 6244 89
imp 6241 6245
imp 6246 89
= 7 896
imp 6248 89
all 6249
imp 6250 89
+ 5904 1
= 6252 896
imp 6253 89
imp 6251 6254
imp 6255 89
imp 6256 771
imp 6247 6257
all 6258
all 6259
all 6260
= 752 903
imp 6262 89
imp 750 6263
imp 6264 89
= 762 903
imp 6266 89
imp 760 6267
imp 6268 89
imp 6269 771
imp 6265 6270
all 6271
all 6272
all 6273
all 6274
spec 778 394 2137
spec 6275 142 6276
spec 6261 127 6277
spec 6237 5 6278
spec 6215 1 6279
spec 6193 17 6280
mp 6179 6281 2137
mp 6167 6282 2137
mp 1714 2137 2137
intro 6284
intro 6285
mp 6174 6283 6286
intro 6287
dne 6288
subst 6172 5 17 6289 2137
intro 6290
mp 750 2137 2137
mp 6159 6292 2137
intro 6293
mp 6167 6291 6294
mp 756 2137 6295
intro 6296
gen 6297
mp 6161 2137 6298
intro 6299
dne 6300
intro 6301
mp 6162 2137 2137
intro 6303
intro 6304
mp 6164 2137 6305
intro 6306
dne 6307
mp 6162 6302 6308
intro 6309
mp 1097 2137 2137
intro 6311
intro 6312
mp 6164 2137 6313
intro 6314
dne 6315
mp 1097 6310 6316
intro 6317
imp 1713 5715
imp 389 6165
imp 6320 89
imp 6319 6321
mp 6320 2137 2137
intro 6323
intro 6324
mp 6322 2137 6325
intro 6326
dne 6327
mp 389 6328 2137
mp 6165 6318 6329
intro 6330
mp 788 2137 2137
intro 6332
intro 6333
mp 790 2137 6334
intro 6335
dne 6336
mp 788 6331 6337
intro 6338
mp 786 2137 2137
intro 6340
intro 6341
mp 790 2137 6342
intro 6343
dne 6344
mp 786 6339 6345
intro 6346
mp 791 6347 2137
mp 6158 2137 6348
intro 6349
gen 6350
mp 793 6154 6351
intro 6352
dne 6353
intro 6354
intro 6355
intro 6356
gen 6357
gen 6358
gen 6359
gen 6360
mp 1694 6147 6361
intro 6362
= 818 142
imp 6364 89
imp 453 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 259 6373
spec 1499 5 2137
spec 6374 1 6375
spec 5657 1 5658
spec 112 1 2137
mp 112 6377 6378
subst 206 0 1 2137 5662
mp 206 2137 6380
intro 6381
mp 3622 6379 6382
mp 259 6376 6383
imp 5977 89
imp 766 89
all 6386
imp 6387 89
imp 389 6388
imp 6389 89
imp 3079 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
spec 6393 5 2137
imp 791 3495
imp 766 3525
all 6398
imp 6094 3553
all 6400
all 6401
spec 826 127 2137
spec 6402 17 6403
spec 6399 5 6404
spec 6397 1 6405
mp 822 6406 2137
mp 798 6396 6407
intro 6408
mp 6395 2137 6409
intro 6410
gen 6411
mp 1493 2137 6412
intro 6413
dne 6414
mp 6385 2137 6415
intro 6416
gen 6417
mp 1496 6384 6418
intro 6419
dne 6420
mp 1685 2137 6421
intro 6422
= 0 0
imp 206 6424
* 5 0
+ 6426 1
= 6427 17
imp 6428 89
imp 409 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 259 6434
imp 6435 89
imp 6425 6436
imp 6437 89
spec 1683 0 2137
intro 5662
mp 6425 2137 6440
spec 3623 1 3624
mp 259 6442 2137
subst 1205 1 0 2137 3233
mp 3621 6443 6444
intro 6445
dne 6446
intro 6447
mp 6435 6441 6448
intro 6449
mp 6438 6439 6450
intro 6451
mp 1685 2137 6452
intro 6453
mp 207 6423 6454
intro 6455
dne 6456
gen 6457
gen 6458
mp 1687 6363 6459
intro 6460
+ 127 69
+ 0 70
= 6462 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
spec 1584 1 2137
spec 1583 5 6471
+ 142 69
= 6473 6463
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
+ 142 70
= 6462 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
+ 142 163
+ 394 268
= 6489 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
+ 394 163
+ 17 268
= 6498 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
= 6489 6499
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6506 6513
imp 6497 6514
+ 394 761
= 6516 1630
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
= 6516 1621
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 1628 6530
imp 6523 6531
all 6532
spec 1617 1 2137
spec 1616 5 6534
spec 6533 17 6535
spec 6515 0 6536
+ 127 70
= 6473 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
= 1574 6490
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6506 6552
spec 1640 1 2137
spec 1639 17 6554
spec 6553 5 6555
= 70 394
imp 6557 89
all 6558
imp 6559 89
+ 394 5175
+ 17 4063
= 6561 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 6506
imp 6560 6570
= 268 542
imp 6572 89
all 6573
imp 6574 89
+ 127 5883
+ 17 4089
= 6576 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 1628
imp 6575 6585
all 6586
spec 1650 1 2137
spec 1649 127 6588
spec 6587 17 6589
spec 6571 5 6590
mp 1660 2137 2137
intro 6592
intro 6593
mp 1662 2137 6594
intro 6595
dne 6596
mp 527 2137 2137
intro 6598
intro 6599
mp 1659 6597 6600
intro 6601
dne 6602
mp 527 6591 6603
mp 1596 6604 2137
mp 6545 6556 6605
mp 6488 6537 6606
spec 1653 1 2137
spec 1652 17 6608
mp 1662 2137 3119
intro 6610
dne 6611
mp 446 6609 6612
mp 6480 6607 6613
mp 6470 6472 6614
mp 298 2137 6615
mp 527 2137 6603
imp 1777 446
imp 398 6618
all 6619
imp 6620 89
imp 6560 6621
imp 6622 89
imp 6623 89
imp 1999 6624
mp 6623 2137 2137
intro 6626
intro 6627
mp 6625 2137 6628
intro 6629
dne 6630
mp 6620 2137 2137
intro 6632
intro 6633
mp 6622 6631 6634
intro 6635
dne 6636
spec 6619 1 6637
+ 394 69
= 6639 6463
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
spec 1583 127 6471
= 6639 6481
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
+ 542 163
= 6655 6490
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
= 6655 6499
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6506 6669
imp 6662 6670
+ 549 761
= 6672 1630
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
= 6672 1621
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 1628 6686
imp 6679 6687
all 6688
spec 1616 127 6534
spec 6689 17 6690
spec 6671 0 6691
+ 394 70
= 6473 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
spec 6553 127 6555
= 5884 6577
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 6506
imp 3025 6709
= 268 549
imp 6711 89
all 6712
imp 6713 89
+ 127 5904
+ 17 4222
= 6715 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 1628
imp 6714 6724
all 6725
spec 1649 142 6588
spec 6726 17 6727
spec 6710 127 6728
mp 398 6729 2137
+ 142 4063
= 6561 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
+ 542 5883
= 6739 6577
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
+ 17 5883
+ 542 4089
= 6747 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6746 6755
+ 17 5904
= 6757 5906
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6723 6764
all 6765
spec 1640 142 2137
spec 6766 127 6767
spec 6756 17 6768
mp 6738 6769 2137
mp 5880 6730 6770
mp 6700 6701 6771
mp 6654 6692 6772
mp 446 6609 2137
mp 6480 6773 6774
mp 6646 6647 6775
mp 527 6638 6776
mp 398 6777 2137
intro 6778
intro 6779
gen 6780
mp 1665 6617 6781
intro 6782
mp 1668 6616 6783
intro 6784
intro 6785
intro 6786
gen 6787
gen 6788
gen 6789
gen 6790
mp 1677 6461 6791
intro 6792
+ 0 1620
= 1619 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
+ 17 6000
= 6802 1575
imp 6803 89
all 6804
imp 6805 89
spec 6799 0 2137
+ 5 5993
= 6808 6463
spec 6804 1 2137
= 6802 1
= 163 1
+ 0 163
= 1 6813
= 6813 1
+ 0 4761
spec 3 4761 2137
= 6813 2
refl 6463
law 6819
subst 6818 70 4761 4956 6820
subst 6815 6816 4761 6817 6821
subst 6814 6463 4761 6822 6820
subst 6812 4761 6463 6823 4956
subst 4955 70 5 2137 4958
subst 768 70 6463 6824 6825
+ 5 0
add0 5
law 6828
= 6802 25
refl 6808
law 6831
subst 6830 5993 0 6008 6832
subst 6811 6827 5 6829 6833
subst 6811 5 6463 6826 6834
mp 6809 6810 6835
intro 6836
mp 6806 6807 6837
intro 6838
mp 6801 2137 6839
intro 6840
gen 6841
mp 943 2137 6842
intro 6843
dne 6844
intro 6845
gen 6846
gen 6847
mp 1654 6793 6848
intro 6849
+ 127 4063
= 5872 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
+ 142 4089
= 5884 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
+ 542 5904
+ 394 4222
= 6867 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
* 549 378
+ 394 6876
= 6877 6859
imp 6878 89
all 6879
imp 6880 89
spec 6873 69 2137
* 542 69
+ 142 6883
* 542 70
+ 127 6885
= 6884 6886
spec 6879 70 2137
= 6877 1
* 5173 5
+ 142 6890
* 549 127
* 6892 17
+ 394 6893
= 6894 1
+ 394 5173
= 6896 1
= 5872 1
+ 127 5174
* 6892 5
+ 142 6900
= 6901 1
* 17 542
* 1 6903
+ 6904 127
* 549 163
+ 142 6906
= 1 6907
= 6907 1
+ 127 6904
+ 1 142
= 143 6911
spec 15 127 2137
spec 6912 6904 6913
= 6907 143
= 6906 1
* 542 4761
* 549 3646
= 6918 1
* 1 5173
* 5 6892
= 6921 59
* 1 549
= 4089 6923
spec 66 542 2137
spec 6924 17 6925
refl 6920
law 6927
subst 6922 5173 6903 6926 6928
* 1 542
* 6930 17
* 5 549
* 6932 1
* 5 4089
= 6933 6934
spec 85 542 5450
spec 6935 17 6936
* 4063 17
* 5883 127
= 6939 3099
spec 6924 1 6925
refl 6938
law 6942
subst 6940 4063 6930 6941 6943
= 1 6939
* 5883 1
* 549 59
= 6946 6947
* 5904 1
* 720 59
= 6949 6950
all 6951
spec 86 542 2137
spec 6952 1 6953
spec 6948 17 6954
subst 6945 6938 6917 6955 6943
subst 6919 6938 6931 6944 6956
subst 6919 6931 6920 6937 6957
subst 6919 6920 6904 6929 6958
= 6906 4089
refl 6885
law 6961
subst 6960 70 4761 4956 6962
subst 6916 6917 6904 6959 6963
refl 6886
law 6965
subst 6915 6885 6904 6964 6966
subst 6909 6910 6905 6914 6967
subst 6908 6886 6905 6968 6966
= 6901 143
= 6900 1
* 6903 1
* 127 549
* 6973 5
= 6974 1
* 17 6930
* 127 6932
= 6977 1
* 4761 542
spec 5479 542 5480
* 70 542
* 163 549
= 6982 6923
refl 6981
law 6984
subst 6983 70 4761 4956 6985
= 1 6982
spec 5351 542 5490
subst 6987 6981 6976 6988 6985
subst 6978 6981 6979 6986 6989
subst 6978 6979 6904 6980 6990
* 17 4063
* 127 5883
= 6993 268
refl 6992
law 6995
subst 6994 4063 6930 6941 6996
* 6973 1
* 127 4089
= 6998 6999
spec 5488 542 5489
spec 7000 1 7001
subst 6975 6992 6976 6997 7002
subst 6975 6976 6904 6991 7003
= 6900 64
refl 5174
law 7006
subst 7005 5173 6903 6926 7007
subst 6971 6972 6904 7004 7008
refl 6899
law 7010
subst 6970 5174 6904 7009 7011
subst 6902 6910 6905 6914 7012
subst 6902 6905 6886 6969 7013
+ 142 64
= 5872 7015
= 1 6892
refl 5173
law 7018
subst 7017 5173 394 2137 7019
refl 1589
law 7021
subst 7016 394 5173 7020 7022
subst 6898 6899 6886 7014 7023
subst 6897 1589 6886 7024 2137
+ 394 4761
= 6894 7026
refl 6891
law 7028
subst 7027 5173 394 2137 7029
subst 6895 1587 6886 7025 7030
* 5 6903
+ 7032 142
= 1 6894
+ 142 7032
+ 1 394
= 2523 7036
spec 15 142 2137
spec 7037 7032 7038
= 6894 2523
= 6893 1
* 6903 5
* 6973 17
= 7043 1
* 5 542
* 17 7045
* 17 549
* 127 7047
= 7048 1
* 1069 542
= 5472 5495
spec 5352 17 5353
spec 7051 542 7052
* 69 542
* 378 549
= 7055 6923
refl 7054
law 7057
subst 7056 69 1069 3102 7058
= 1 7055
= 1751 5428
spec 5488 5 5489
spec 7061 542 7062
subst 7060 7054 7046 7063 7058
subst 7049 7054 7050 7059 7064
subst 7049 7050 7032 7053 7065
* 17 5175
* 549 17
* 127 7068
= 7069 268
spec 6924 5 6925
refl 7067
law 7072
subst 7070 5175 7045 7071 7073
spec 7000 5 7001
subst 7044 7067 7046 7074 7075
subst 7044 7046 7032 7066 7076
= 6893 4761
refl 6890
law 7079
subst 7078 5173 6903 6926 7080
subst 7041 7042 7032 7077 7081
subst 7040 6890 7032 7082 7029
subst 6895 7035 7033 7039 7083
subst 7034 6891 7033 7084 7029
= 6877 2523
= 6876 1
* 542 1069
* 549 929
= 7089 1
* 5 5173
* 17 6892
= 7092 70
refl 7091
law 7094
subst 7093 5173 6903 6926 7095
* 7045 17
* 7047 1
* 17 4089
= 7098 7099
spec 5352 542 5353
spec 7100 17 7101
* 5175 17
* 7068 127
= 7104 3099
refl 7103
law 7106
subst 7105 5175 7045 7071 7107
= 1 7104
* 7068 1
* 549 70
= 7110 7111
spec 6952 5 6953
spec 7112 17 7113
subst 7109 7103 7088 7114 7107
subst 7090 7103 7097 7108 7115
subst 7090 7097 7091 7102 7116
subst 7090 7091 7032 7096 7117
= 6876 4089
refl 6883
law 7120
subst 7119 69 1069 3102 7121
subst 7087 7088 7032 7118 7122
refl 6884
law 7124
subst 7086 6883 7032 7123 7125
subst 6889 7035 7033 7039 7126
subst 6889 7033 6891 7085 7127
subst 6889 6891 6886 7031 7128
mp 6887 6888 7129
intro 7130
mp 6881 6882 7131
intro 7132
mp 6875 2137 7133
intro 7134
gen 7135
mp 1592 2137 7136
intro 7137
dne 7138
mp 6866 2137 7139
intro 7140
gen 7141
mp 1595 2137 7142
intro 7143
dne 7144
mp 6858 2137 7145
intro 7146
gen 7147
mp 1644 2137 7148
intro 7149
dne 7150
intro 7151
intro 7152
gen 7153
gen 7154
gen 7155
gen 7156
mp 1651 6850 7157
intro 7158
spec 5878 1 2137
= 1621 1619
spec 5866 5 2137
+ 142 3513
= 1 7163
refl 1619
law 7165
subst 7164 1619 1621 2137 7166
mp 7161 7162 7167
intro 7168
mp 5868 7160 7169
intro 7170
mp 5880 2137 7171
intro 7172
gen 7173
mp 1624 2137 7174
intro 7175
dne 7176
mp 5871 2137 7177
intro 7178
gen 7179
mp 1627 2137 7180
intro 7181
dne 7182
intro 7183
gen 7184
gen 7185
gen 7186
mp 1641 7159 7187
intro 7188
= 6561 6851
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
= 6739 6859
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
+ 549 5904
= 7204 6868
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
* 896 5
+ 720 7212
* 896 1
+ 542 7214
= 7213 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
* 720 148
+ 549 7223
= 7224 6868
imp 7225 89
all 7226
imp 7227 89
spec 7220 150 2137
* 549 150
+ 542 7230
* 549 25
+ 142 7232
= 7231 7233
spec 7226 25 2137
= 7224 1
+ 542 6892
+ 7237 5883
* 720 142
+ 549 7239
* 720 17
+ 7240 7241
= 7242 1
+ 394 7068
+ 7244 5883
+ 542 6242
+ 7246 7241
= 7247 1
+ 5884 7068
+ 542 7241
+ 7250 6242
= 7251 1
+ 6859 7068
+ 394 5904
+ 7254 6242
= 7255 1
+ 7047 142
+ 6923 7257
* 720 150
+ 394 7259
= 1 7260
= 7260 1
+ 6923 7047
+ 142 7263
* 5 720
* 127 720
+ 7265 7266
+ 394 7267
= 7268 1
+ 142 7047
+ 6923 7270
+ 394 7266
+ 7265 7272
+ 7265 1
= 7273 7274
spec 7037 7047 7038
refl 7271
law 7277
subst 7275 7270 7257 7276 7278
+ 394 7274
+ 7265 2523
= 7280 7281
+ 542 8
+ 5 4136
= 7283 7284
all 7285
spec 34 142 2137
spec 7286 6923 7287
spec 7282 7047 7288
subst 7269 7271 7258 7279 7289
= 7260 2523
= 7259 1
* 549 42
+ 5 127
* 720 7294
= 7295 1
+ 4089 7068
+ 5904 6242
= 7298 1
+ 6923 7068
+ 7265 6242
= 7301 7274
* 1 720
= 4222 7303
spec 66 549 2137
spec 7304 17 7305
refl 7300
law 7307
subst 7302 7068 7047 7306 7308
+ 1 6242
= 7298 7310
spec 7304 1 7305
refl 7297
law 7313
subst 7311 4089 6923 7312 7314
subst 7299 7300 7263 7309 7315
* 720 8
+ 5904 4222
= 7317 7318
* 896 8
+ 7212 7214
= 7320 7321
all 7322
spec 74 549 2137
spec 7323 1 7324
spec 7319 17 7325
subst 7296 7297 7263 7316 7326
= 7259 4222
spec 3293 1 3294
refl 7232
law 7330
subst 7328 25 42 7329 7331
subst 7292 7293 7263 7327 7332
refl 7233
law 7334
subst 7291 7232 7263 7333 7335
subst 7262 7264 7258 7290 7336
subst 7261 7233 7258 7337 7335
+ 6923 142
+ 7339 7047
+ 7265 394
+ 7341 7266
= 7342 1
+ 7341 1
= 7344 7281
* 17 896
+ 7346 5
+ 7347 1
+ 7346 8
= 7348 7349
all 7350
spec 23 6923 2137
spec 7351 142 7352
spec 7345 7047 7353
subst 7343 7271 7258 7279 7354
+ 7339 7068
+ 7341 6242
= 7357 7344
refl 7356
law 7359
subst 7358 7068 7047 7306 7360
= 7255 7310
= 7254 1
+ 142 6923
spec 7037 6923 7038
= 7254 2523
refl 6859
law 7367
subst 7366 4089 6923 7312 7368
subst 7363 7364 7339 7365 7369
refl 7253
law 7371
subst 7362 6859 7339 7370 7372
subst 7256 7356 7340 7361 7373
subst 7256 7340 7258 7355 7374
subst 7256 7258 7233 7338 7375
= 7251 7310
refl 7249
law 7378
subst 7377 5884 6859 2137 7379
subst 7252 7253 7233 7376 7380
+ 7047 394
+ 6932 7382
= 1 7251
+ 6932 394
+ 7385 7047
* 17 720
+ 7387 542
+ 7388 7266
= 7389 1
+ 394 7047
+ 6932 7391
+ 542 7266
+ 7387 7393
+ 7387 1
= 7394 7395
+ 1 542
= 4136 7397
spec 15 394 2137
spec 7398 7047 7399
refl 7392
law 7401
subst 7396 7391 7382 7400 7402
+ 7388 1
+ 7387 4136
= 7404 7405
* 127 896
+ 7407 5
+ 7408 1
+ 7407 8
= 7409 7410
all 7411
spec 23 6932 2137
spec 7412 394 7413
spec 7406 7047 7414
subst 7390 7392 7383 7403 7415
+ 7385 7068
+ 7388 6242
= 7418 7404
refl 7417
law 7420
subst 7419 7068 7047 7306 7421
= 7250 1
+ 394 6932
spec 7398 6932 7399
= 7250 4136
spec 7304 5 7305
refl 5884
law 7428
subst 7426 5883 6932 7427 7429
subst 7423 7424 7385 7425 7430
subst 7377 5884 7385 7431 7379
subst 7252 7417 7386 7422 7432
subst 7252 7386 7383 7416 7433
subst 7384 7249 7383 7434 7379
+ 7382 6932
+ 7266 542
+ 7437 7387
= 7438 1
+ 7047 7385
+ 7266 7395
+ 7266 1
+ 7387 7442
= 7441 7443
* 142 896
+ 7445 8
+ 7445 1
+ 5 7447
= 7446 7448
all 7449
spec 34 7047 2137
spec 7450 6932 7451
spec 7444 394 7452
+ 7047 7424
+ 542 7387
+ 7266 7455
= 7456 7442
refl 7454
law 7458
subst 7457 7424 7385 7425 7459
+ 7437 1
+ 7266 4136
= 7461 7462
+ 7445 5
+ 7464 1
= 7465 7446
all 7466
spec 23 7047 2137
spec 7467 394 7468
spec 7463 6932 7469
subst 7439 7454 7440 7460 7470
subst 7439 7440 7383 7453 7471
+ 7382 5883
+ 7437 7241
= 7474 7461
refl 7473
law 7476
subst 7475 5883 6932 7427 7477
+ 1 7241
= 7247 7479
= 7246 1
= 7246 4136
refl 7244
law 7483
subst 7482 7068 7047 7306 7484
subst 7481 7391 7382 7400 7485
refl 7245
law 7487
subst 7480 7244 7382 7486 7488
subst 7248 7473 7436 7478 7489
subst 7248 7436 7383 7472 7490
subst 7248 7383 7249 7435 7491
subst 7248 7249 7233 7381 7492
= 7242 7479
refl 7238
law 7495
subst 7494 7237 7244 2137 7496
subst 7243 7245 7233 7493 7497
+ 6973 542
+ 6932 7499
= 1 7242
+ 7499 6932
* 142 720
+ 7503 549
+ 7504 7387
= 7505 1
+ 6932 542
+ 6973 7507
+ 7503 7395
+ 7503 1
+ 7387 7510
= 7509 7511
* 394 896
+ 7513 8
+ 7513 1
+ 5 7515
= 7514 7516
all 7517
spec 34 6973 2137
spec 7518 6932 7519
spec 7512 542 7520
+ 542 6932
+ 6973 7522
+ 549 7387
+ 7503 7524
= 7525 7510
+ 549 1
+ 1 549
= 7527 7528
spec 15 542 2137
spec 7529 6932 7530
refl 7523
law 7532
subst 7526 7522 7507 7531 7533
+ 7504 1
+ 7503 7527
= 7535 7536
+ 7513 5
+ 7538 1
= 7539 7514
all 7540
spec 23 6973 2137
spec 7541 542 7542
spec 7537 6932 7543
subst 7506 7523 7508 7534 7544
subst 7506 7508 7500 7521 7545
+ 7499 5883
+ 7504 7241
= 7548 7535
refl 7547
law 7550
subst 7549 5883 6932 7427 7551
= 7240 1
+ 542 6973
spec 7529 6973 7530
= 7240 7527
spec 7304 127 7305
refl 7237
law 7558
subst 7556 6892 6973 7557 7559
subst 7553 7554 7499 7555 7560
subst 7494 7237 7499 7561 7496
subst 7243 7547 7502 7552 7562
subst 7243 7502 7500 7546 7563
subst 7501 7238 7500 7564 7496
+ 6932 6973
+ 542 7566
+ 7387 7503
+ 549 7568
= 7569 1
+ 6932 7554
+ 549 7503
+ 7387 7572
= 7573 7395
refl 7571
law 7575
subst 7574 7554 7499 7555 7576
+ 549 7395
+ 7387 7527
= 7578 7579
+ 720 8
+ 720 1
+ 5 7582
= 7581 7583
all 7584
spec 34 542 2137
spec 7585 6932 7586
spec 7580 6973 7587
subst 7570 7571 7500 7577 7588
= 7224 7527
= 7223 1
* 549 7294
+ 17 142
* 720 7593
= 7594 1
+ 5883 6892
+ 7241 7239
= 7597 1
+ 6932 6892
+ 7387 7239
= 7600 7395
refl 7599
law 7602
subst 7601 6892 6973 7557 7603
+ 1 7239
= 7597 7605
refl 7596
law 7607
subst 7606 5883 6932 7427 7608
subst 7598 7599 7566 7604 7609
* 720 25
+ 7241 4222
= 7611 7612
spec 7323 5 7324
spec 7613 127 7614
subst 7595 7596 7566 7610 7615
= 7223 4222
spec 6912 5 6913
refl 7230
law 7619
subst 7617 150 7294 7618 7620
subst 7591 7592 7566 7616 7621
refl 7231
law 7623
subst 7590 7230 7566 7622 7624
subst 7236 7567 7500 7589 7625
subst 7236 7500 7238 7565 7626
subst 7236 7238 7233 7498 7627
mp 7234 7235 7628
intro 7629
mp 7228 7229 7630
intro 7631
mp 7222 2137 7632
intro 7633
gen 7634
mp 6862 2137 7635
intro 7636
dne 7637
mp 7211 2137 7638
intro 7639
gen 7640
mp 6865 2137 7641
intro 7642
dne 7643
mp 7203 2137 7644
intro 7645
gen 7646
mp 1592 2137 7647
intro 7648
dne 7649
mp 7196 2137 7650
intro 7651
gen 7652
mp 1595 2137 7653
intro 7654
dne 7655
intro 7656
intro 7657
gen 7658
gen 7659
gen 7660
gen 7661
mp 1618 7189 7662
intro 7663
+ 127 161
= 1620 7665
imp 7666 89
all 7667
imp 7668 89
= 1620 161
imp 7670 89
all 7671
imp 7672 89
+ 142 5
= 1588 7674
imp 7675 89
all 7676
imp 7677 89
= 1588 142
imp 7679 89
all 7680
imp 7681 89
imp 7678 7682
imp 5110 7683
= 4063 18
imp 7685 89
all 7686
imp 7687 89
imp 7688 4076
imp 4067 7689
all 7690
spec 1572 127 2137
spec 7691 17 7692
spec 7684 163 7693
= 163 163
spec 7671 5 2137
refl 163
law 7697
mp 7695 7696 7698
intro 7699
mp 7673 7694 7700
= 268 1574
spec 7667 1 2137
= 761 1
= 1 7665
refl 1574
law 7706
subst 7705 1574 1575 2137 7707
+ 0 761
= 1 7709
= 7709 1
+ 0 3099
spec 3 3099 2137
= 7709 2
refl 1575
law 7715
subst 7714 268 3099 5456 7716
subst 7711 7712 3099 7713 7717
subst 7710 1575 3099 7718 7716
subst 7704 3099 1575 7719 5456
subst 7704 1575 1574 7708 7720
mp 7702 7703 7721
intro 7722
mp 7669 7701 7723
mp 1645 2137 7724
intro 7725
gen 7726
mp 1578 2137 7727
intro 7728
dne 7729
mp 272 2137 7730
intro 7731
gen 7732
mp 1581 2137 7733
intro 7734
dne 7735
intro 7736
gen 7737
gen 7738
mp 1585 7664 7739
intro 7740
+ 5 17
= 268 7742
imp 7743 89
all 7744
imp 7745 89
= 1620 18
imp 7747 89
all 7748
imp 7749 89
imp 7750 3052
imp 3078 7751
= 1588 18
imp 7753 89
all 7754
imp 7755 89
imp 7756 5110
imp 4774 7757
all 7758
spec 1567 17 2137
spec 7759 1 7760
spec 7752 5 7761
mp 1154 7762 2137
spec 6059 1 6060
subst 3052 8 13 7764 2137
mp 7746 7763 7765
intro 7766
intro 7767
gen 7768
gen 7769
gen 7770
mp 1573 7741 7771
intro 7772
+ 127 17
= 1620 7774
imp 7775 89
all 7776
= 1588 127
imp 7778 89
all 7779
imp 7780 89
+ 142 127
+ 7782 1
= 7783 142
imp 7784 89
all 7785
imp 7786 89
spec 102 142 2137
subst 4067 0 17 3627 7788
intro 7789
= 128 0
imp 7791 89
all 7792
imp 7793 89
spec 1480 17 2137
+ 127 142
+ 7796 1
+ 0 142
= 7797 7798
imp 7799 89
all 7800
imp 7801 89
+ 7674 1
+ 0 5
= 7803 7804
imp 7805 89
all 7806
imp 7807 89
= 143 0
imp 7809 89
all 7810
imp 7811 89
imp 7808 7812
+ 505 1
= 7814 18
imp 7815 89
all 7816
imp 7817 89
imp 7818 2527
all 7819
spec 181 17 2137
spec 7820 0 7821
spec 7813 127 7822
= 7783 7798
imp 7824 89
all 7825
imp 7826 89
= 7797 7782
imp 7828 89
all 7829
imp 7830 89
+ 142 394
+ 7832 1
+ 394 142
= 7833 7834
imp 7835 89
all 7836
imp 7837 89
+ 7834 1
= 7839 5
imp 7840 89
all 7841
imp 7842 89
= 7833 5
imp 7844 89
all 7845
imp 7846 89
imp 7843 7847
imp 7838 7848
+ 0 127
+ 394 542
+ 7851 1
= 7852 17
imp 7853 89
all 7854
imp 7855 89
= 7852 5
imp 7857 89
all 7858
imp 7859 89
imp 123 7860
imp 7856 7861
all 7862
+ 17 127
spec 140 7864 2137
spec 7863 7774 7865
spec 7849 7850 7866
= 7864 7774
= 7796 1
imp 7869 7847
spec 125 7864 2137
spec 7870 7774 7871
= 1 7782
spec 6912 17 6913
refl 7774
law 7875
subst 7873 7774 7864 7874 7876
mp 7868 7872 7877
mp 7831 7867 7878
= 143 7798
imp 7880 89
all 7881
imp 7882 89
= 7839 394
imp 7884 89
all 7885
imp 7886 89
imp 2531 7843
imp 7887 7888
+ 542 394
+ 7890 1
= 7891 17
imp 7892 89
all 7893
imp 7894 89
= 7891 5
imp 7896 89
all 7897
imp 7898 89
imp 123 7899
imp 7895 7900
all 7901
spec 140 7774 2137
spec 7902 127 7903
spec 7889 7850 7904
mp 7787 7905 2137
= 127 7850
imp 2744 2531
spec 125 127 2137
spec 7908 7850 7909
= 1 7798
spec 3 127 2137
refl 7850
law 7913
subst 7911 7850 127 7912 7914
mp 7907 7910 7915
mp 7883 7906 7916
mp 7827 7879 7917
mp 7802 7823 7918
mp 7794 7795 7919
mp 780 7790 7920
intro 7921
= 6185 142
imp 7923 89
all 7924
imp 7925 89
= 7783 1586
imp 7927 89
all 7928
imp 7929 89
= 7839 5173
imp 7931 89
all 7932
imp 7933 89
+ 5173 1
= 7935 5
imp 7936 89
all 7937
imp 7938 89
imp 7939 7843
imp 7934 7940
spec 7902 1620 7903
spec 7941 127 7942
= 7774 1620
= 7782 1
imp 7945 7843
spec 125 7774 2137
spec 7946 1620 7947
= 1 1586
refl 1620
law 7950
subst 7949 1620 7774 2137 7951
mp 7944 7948 7952
mp 7930 7943 7953
= 3514 142
imp 7955 89
all 7956
imp 7957 89
= 6185 3513
imp 7959 89
all 7960
imp 7961 89
* 542 127
= 7935 7963
imp 7964 89
all 7965
imp 7966 89
+ 7963 1
= 7968 5
imp 7969 89
all 7970
imp 7971 89
imp 7972 7939
imp 7967 7973
+ 6892 1
= 7975 17
imp 7976 89
all 7977
imp 7978 89
= 7975 5
imp 7980 89
all 7981
imp 7982 89
imp 123 7983
imp 7979 7984
all 7985
spec 140 1620 2137
spec 7986 761 7987
spec 7974 127 7988
= 2523 394
imp 7990 89
all 7991
imp 7992 89
= 4136 542
imp 7994 89
all 7995
imp 7996 89
= 7935 5175
imp 7998 89
all 7999
imp 8000 89
imp 123 8001
imp 7997 8002
= 7527 549
imp 8004 89
all 8005
imp 8006 89
+ 7068 1
= 8008 5883
imp 8009 89
all 8010
imp 8011 89
imp 123 8012
imp 8007 8013
all 8014
= 7582 127
imp 8016 89
all 8017
imp 8018 89
+ 7241 1
= 8020 163
imp 8021 89
all 8022
imp 8023 89
imp 123 8024
imp 8019 8025
all 8026
all 8027
spec 172 142 2137
spec 8028 142 8029
spec 8015 1 8030
spec 8003 5 8031
spec 107 142 2137
mp 7993 8032 8033
imp 302 294
spec 221 5 2137
spec 8035 1 8036
mp 215 8037 2137
mp 219 8034 8038
mp 7962 7989 8039
= 761 127
= 3513 1
imp 8042 7972
spec 125 761 2137
spec 8043 127 8044
mp 8041 8045 2137
mp 7958 8040 8046
mp 7926 7954 8047
mp 7787 7922 8048
mp 7781 2137 8049
intro 8050
= 4063 142
imp 8052 89
all 8053
imp 8054 89
spec 8053 1 2137
= 5864 7782
+ 1 5175
= 8058 6911
= 5175 142
imp 8059 8060
+ 1 7068
= 8062 13
= 7068 5
imp 8063 8064
all 8065
spec 46 1588 2137
spec 8066 127 8067
spec 8061 142 8068
= 6561 1
+ 3513 1588
+ 7963 5175
= 8072 1
* 394 25
* 542 150
= 8075 1
= 8075 4063
refl 8074
law 8078
subst 8077 25 5 2137 8079
subst 8076 1586 7782 2137 8080
= 1 8075
* 542 128
+ 7963 4063
= 8083 8084
* 549 8
+ 5883 4089
= 8086 8087
all 8088
spec 74 394 2137
spec 8089 17 8090
spec 8085 1 8091
subst 8082 8074 8071 8092 8079
subst 8073 8074 7782 8081 8093
= 6561 8058
= 1 7963
refl 3513
law 8097
subst 8096 3513 142 2137 8098
refl 5864
law 8100
subst 8095 142 3513 8099 8101
subst 8070 8071 7782 8094 8102
mp 8057 8069 8103
mp 7778 8056 8104
intro 8105
mp 8055 2137 8106
intro 8107
gen 8108
mp 122 2137 8109
intro 8110
dne 8111
mp 7781 2137 8112
intro 8113
mp 215 8051 8114
intro 8115
dne 8116
mp 7781 2137 8117
intro 8118
gen 8119
mp 7777 2137 8120
intro 8121
dne 8122
mp 3078 2137 8123
intro 8124
gen 8125
mp 271 2137 8126
intro 8127
dne 8128
intro 8129
intro 8130
gen 8131
gen 8132
gen 8133
mp 1568 7773 8134
intro 8135
mp 1543 2137 2137
intro 8137
intro 8138
mp 1545 2137 8139
intro 8140
dne 8141
mp 298 2137 2137
intro 8143
intro 8144
mp 1542 8142 8145
intro 8146
dne 8147
mp 298 2137 8148
mp 1545 2137 3119
intro 8150
dne 8151
mp 446 2137 8152
imp 527 446
imp 398 8154
all 8155
imp 8156 89
imp 1979 8157
imp 8158 89
imp 8159 89
imp 1999 8160
mp 8159 2137 2137
intro 8162
intro 8163
mp 8161 2137 8164
intro 8165
dne 8166
mp 8156 2137 2137
intro 8168
intro 8169
mp 8158 8167 8170
intro 8171
dne 8172
spec 8155 1 8173
mp 527 8174 2137
mp 446 8175 2137
intro 8176
intro 8177
gen 8178
mp 1549 8153 8179
intro 8180
mp 1552 8149 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
mp 1559 8136 8187
intro 8188
imp 3461 89
imp 3508 89
all 8191
imp 8192 89
spec 8191 1 2137
imp 791 3508
imp 766 3539
all 8196
imp 6094 3566
all 8198
all 8199
spec 1518 127 2137
spec 8200 17 8201
spec 8197 5 8202
spec 8195 1 8203
mp 822 8204 2137
mp 1514 8194 8205
intro 8206
mp 8193 2137 8207
intro 8208
gen 8209
mp 1493 2137 8210
intro 8211
dne 8212
mp 8190 2137 8213
intro 8214
gen 8215
mp 1496 6384 8216
intro 8217
dne 8218
mp 1535 2137 8219
intro 8220
= 5 5
imp 206 8222
+ 59 17
= 8224 17
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 201 8229
imp 8230 89
imp 259 8231
imp 8232 89
imp 8223 8233
imp 8234 89
spec 1533 5 2137
intro 4689
mp 8223 2137 8237
mp 8232 8238 6448
intro 8239
mp 8235 8236 8240
intro 8241
mp 1535 2137 8242
intro 8243
mp 207 8221 8244
intro 8245
dne 8246
gen 8247
gen 8248
mp 1537 8189 8249
intro 8250
= 246 183
imp 8252 89
all 8253
imp 8254 89
imp 201 259
imp 8255 8256
spec 3394 208 3395
spec 8257 17 8258
imp 112 250
spec 190 0 2137
spec 8260 1 8261
mp 112 8262 6378
mp 250 8259 8263
mp 821 2137 5670
intro 8265
dne 8266
mp 453 8264 8267
mp 523 3625 8268
mp 3620 8269 3627
intro 8270
dne 8271
intro 8272
mp 1502 2137 8273
mp 453 2137 8267
spec 1505 5 2137
mp 821 2137 6109
intro 8277
dne 8278
mp 819 8276 8279
intro 8280
mp 1507 8275 8281
intro 8282
intro 8283
mp 1511 8274 8284
intro 8285
intro 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 1519 8251 8291
intro 8292
spec 367 1 2137
mp 259 8294 2137
imp 807 89
all 8296
imp 8297 89
imp 3435 89
all 8299
imp 8300 89
subst 1399 5 208 2137 4689
= 7 183
imp 8303 89
all 8304
imp 8305 89
* 183 1
+ 8307 5
= 8308 142
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
imp 8315 89
all 8316
spec 330 1 2137
spec 329 17 8318
* 313 5
+ 8320 1
= 8321 394
imp 8322 89
imp 3967 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
+ 598 1
= 8332 542
imp 8333 89
imp 4041 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
spec 8340 1 2137
imp 616 8310
imp 8344 89
spec 8326 5 2137
mp 616 2137 2137
mp 8309 8347 2137
intro 8348
mp 8345 8346 8349
intro 8350
mp 8328 8343 8351
intro 8352
mp 8342 2137 8353
intro 8354
gen 8355
mp 8311 2137 8356
intro 8357
dne 8358
intro 8359
mp 8312 2137 2137
intro 8361
intro 8362
mp 8314 2137 8363
intro 8364
dne 8365
mp 8312 8360 8366
intro 8367
mp 8306 2137 2137
intro 8369
intro 8370
mp 8314 2137 8371
intro 8372
dne 8373
mp 8306 8368 8374
intro 8375
mp 8315 8376 2137
mp 8331 2137 8377
intro 8378
gen 8379
mp 8317 8319 8380
intro 8381
dne 8382
subst 8301 208 5 8302 8383
mp 8298 2137 8384
intro 8385
gen 8386
mp 211 8295 8387
intro 8388
dne 8389
intro 8390
gen 8391
gen 8392
mp 1500 8293 8393
intro 8394
mp 102 2137 5285
spec 92 1 2137
mp 92 2137 8397
intro 2137
intro 8399
gen 8400
mp 1484 8398 8401
intro 8402
mp 1487 8396 8403
intro 8404
gen 8405
mp 1491 8395 8406
intro 8407
spec 229 1 2137
spec 228 0 8409
mp 1479 8410 2137
mp 112 8411 6378
intro 8412
gen 8413
mp 1481 8408 8414
intro 8415
spec 4681 1 4682
mp 1210 2137 3135
intro 8418
dne 8419
mp 1120 8417 8420
subst 1205 1 51 2137 3233
mp 4679 8421 8422
intro 8423
spec 1472 1 2137
mp 1471 8425 2137
mp 1203 8424 8426
intro 8427
intro 8428
gen 8429
mp 1476 8416 8430
intro 8431
spec 1466 1 2137
spec 1465 51 8433
mp 1471 8434 2137
mp 97 8435 4986
intro 8436
gen 8437
mp 1473 8432 8438
intro 8439
imp 294 768
imp 136 8441
spec 229 5 2137
spec 8442 1 8443
imp 207 136
imp 1154 8445
spec 1347 5 2137
spec 8446 1 8447
mp 944 8448 2137
mp 207 8449 2137
mp 123 8444 8450
spec 1347 1 2137
spec 1346 5 8452
mp 298 8453 2137
mp 1340 8454 2137
mp 219 8451 8455
mp 119 2137 8456
intro 8457
subst 119 0 5 5279 2137
intro 8459
= 48 17
imp 8461 89
all 8462
imp 8463 89
spec 1338 5 2137
subst 446 1 0 2137 2137
mp 8464 8465 8466
mp 781 8460 8467
subst 1205 1 5 8468 3233
mp 119 2137 8469
intro 8470
mp 207 8458 8471
intro 8472
dne 8473
mp 119 2137 8474
intro 8475
subst 768 0 1 6444 2137
intro 8477
spec 1338 1 2137
subst 298 5 0 2137 2137
mp 1337 8479 8480
mp 206 8478 8481
mp 119 2137 8482
intro 8483
mp 1340 8476 8484
intro 8485
dne 8486
intro 8487
intro 8488
gen 8489
gen 8490
mp 1467 8440 8491
intro 8492
spec 1453 1 2137
mp 1450 2137 2137
intro 8495
intro 8496
mp 1452 8494 8497
intro 8498
dne 8499
imp 1154 944
imp 1979 8501
spec 1157 5 3055
spec 8502 17 8503
mp 298 8504 2137
mp 1979 8505 2137
mp 446 3189 8506
intro 8507
intro 8508
intro 8509
gen 8510
mp 1445 3133 8511
intro 8512
mp 1448 8500 8513
intro 8514
mp 1417 2137 2137
intro 8516
intro 8517
mp 1456 2137 8518
intro 8519
dne 8520
mp 1417 8515 8521
intro 8522
mp 1456 2137 8145
intro 8524
dne 8525
mp 298 8523 8526
intro 8527
mp 1457 2137 2137
intro 8529
intro 8530
mp 1459 2137 8531
intro 8532
dne 8533
mp 1457 8528 8534
intro 8535
mp 1459 2137 3135
intro 8537
dne 8538
mp 1120 8536 8539
intro 8540
mp 1460 8541 2137
intro 8542
gen 8543
gen 8544
mp 1463 8493 8545
intro 8546
mp 1120 2137 8420
spec 1225 1 2137
spec 1224 5 8549
mp 298 8550 2137
mp 1120 8551 2137
mp 409 8552 2137
mp 1405 8553 2137
intro 8554
intro 8555
intro 8556
gen 8557
mp 1445 8548 8558
intro 8559
intro 8560
mp 1449 2137 8561
spec 1359 1 2137
mp 1120 8563 2137
mp 1212 8564 2137
spec 1429 1 2137
mp 1120 8566 2137
mp 409 8567 2137
mp 298 8568 2137
intro 8569
mp 409 2137 2137
intro 8571
intro 8572
mp 1350 2137 8573
intro 8574
dne 8575
mp 409 8570 8576
intro 8577
mp 1350 2137 3135
intro 8579
dne 8580
mp 1120 8578 8581
intro 8582
mp 1351 2137 2137
intro 8584
intro 8585
mp 1353 2137 8586
intro 8587
dne 8588
mp 1351 8583 8589
intro 8590
mp 1353 2137 8145
intro 8592
dne 8593
mp 298 8591 8594
intro 8595
mp 1354 8596 2137
mp 89 2137 8597
intro 8598
gen 8599
mp 1356 8565 8600
intro 8601
dne 8602
intro 8603
dne 8604
intro 8605
mp 1445 2137 2137
intro 8607
intro 8608
mp 1447 2137 8609
intro 8610
dne 8611
mp 1445 8606 8612
intro 8613
mp 1447 2137 3135
intro 8615
dne 8616
mp 1120 8614 8617
intro 8618
mp 1448 8619 2137
intro 8620
mp 1450 8562 8621
intro 8622
gen 8623
mp 1454 8547 8624
intro 8625
mp 1427 2137 4696
spec 1224 17 8549
mp 446 8628 2137
mp 1120 8629 2137
mp 453 8630 2137
= 695 1361
imp 8632 89
all 8633
imp 8634 89
= 592 369
imp 8636 89
all 8637
imp 8638 89
imp 409 2000
imp 1120 8640
all 8641
imp 4732 89
imp 8642 8643
imp 8639 8644
imp 1120 8645
imp 3362 8646
spec 1422 17 2137
spec 8647 5 8648
mp 1861 8649 2137
mp 1221 8650 2137
mp 8635 8651 2137
mp 1983 8652 2137
mp 1867 8631 8653
intro 8654
intro 8655
intro 8656
gen 8657
mp 1430 8627 8658
intro 8659
mp 1433 3167 8660
intro 8661
intro 8662
intro 8663
intro 8664
intro 8665
gen 8666
gen 8667
mp 1442 8626 8668
intro 8669
spec 3405 1 3406
mp 3403 8671 3408
mp 1120 8672 2137
mp 259 8294 8673
imp 219 1980
imp 1120 8675
all 8676
= 592 1243
imp 8678 89
all 8679
imp 8680 89
imp 219 2000
imp 1120 8682
all 8683
imp 8684 8643
imp 8681 8685
imp 3362 8686
spec 1409 17 2137
spec 8687 1 8688
mp 1861 8689 2137
subst 8639 5 208 2137 2137
mp 1374 8690 8691
imp 786 2000
imp 1120 8693
spec 8694 1 2137
mp 1120 8695 2137
subst 1501 17 6 2137 2970
spec 190 1 2137
spec 189 5 8698
mp 219 8699 2137
subst 201 6 17 8697 8700
mp 453 8696 8701
intro 8702
intro 8703
gen 8704
mp 8677 8692 8705
mp 1867 2137 8706
intro 8707
gen 8708
mp 211 8674 8709
intro 8710
dne 8711
intro 8712
intro 8713
intro 8714
intro 8715
gen 8716
gen 8717
mp 1423 8670 8718
intro 8719
= 1249 142
imp 8721 89
all 8722
imp 8723 89
imp 8681 89
imp 8724 8725
imp 8726 89
imp 8727 123
all 8728
imp 8729 1170
imp 1120 8730
all 8731
imp 8732 89
imp 1221 8733
imp 8734 89
imp 1405 8735
imp 8735 1405
imp 8737 89
imp 8736 8738
spec 1394 5 2137
mp 8737 2137 2137
intro 8741
intro 8742
mp 8739 8740 8743
intro 8744
dne 8745
imp 294 1980
imp 1120 8747
spec 8748 1 2137
mp 1120 8749 2137
imp 4522 89
imp 8751 294
spec 1162 5 2137
spec 8752 1 8753
imp 8727 89
all 8755
spec 1289 17 2137
= 592 142
imp 8758 89
all 8759
imp 8760 89
spec 196 127 2137
* 313 313
+ 8763 1
= 8764 142
imp 8765 89
all 8766
imp 8767 89
= 592 8763
imp 8769 89
all 8770
imp 8771 89
* 591 591
= 2244 8773
imp 8774 89
all 8775
imp 8776 89
+ 8773 1
= 8778 5
imp 8779 89
all 8780
imp 8781 89
imp 8782 2443
imp 8777 8783
= 2283 17
imp 8785 89
all 8786
imp 8787 89
imp 123 2689
imp 8788 8789
all 8790
* 183 183
spec 140 313 2137
spec 8791 8792 8793
spec 8784 127 8794
mp 8772 8795 2137
= 8764 369
imp 8797 89
all 8798
imp 8799 89
= 8778 1361
imp 8801 89
all 8802
imp 8803 89
= 1362 5
imp 8805 89
all 8806
imp 8807 89
imp 8808 8782
imp 8804 8809
* 593 593
+ 8811 1
= 8812 17
imp 8813 89
all 8814
imp 8815 89
= 8812 5
imp 8817 89
all 8818
imp 8819 89
imp 123 8820
imp 8816 8821
all 8822
* 1 1
spec 140 8792 2137
spec 8823 8824 8825
spec 8810 127 8826
= 592 17
imp 8828 89
all 8829
imp 8830 89
= 8778 69
imp 8832 89
all 8833
imp 8834 89
imp 2433 8835
imp 8831 8836
= 2244 127
imp 8838 89
all 8839
imp 8840 89
* 593 17
+ 8842 1
= 8843 163
imp 8844 89
all 8845
imp 8846 89
imp 123 8847
imp 8841 8848
all 8849
= 2283 127
imp 8851 89
all 8852
imp 8853 89
* 2282 17
+ 8855 1
= 8856 163
imp 8857 89
all 8858
imp 8859 89
imp 123 8860
imp 8854 8861
all 8862
all 8863
spec 172 183 2137
spec 8864 1 8865
spec 8850 183 8866
spec 8837 1 8867
imp 136 2433
imp 1294 8869
spec 2446 5 2447
spec 8870 1 8871
mp 4518 8872 2137
= 1249 394
imp 8874 89
all 8875
imp 8876 89
= 2244 1243
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8877 8882
imp 8883 89
imp 8884 136
spec 8885 1 2137
mp 8727 8886 2137
mp 123 8873 8887
mp 4522 8868 8888
mp 4522 8889 8888
mp 8800 8827 8890
mp 8724 2137 2137
intro 8892
intro 8893
mp 8726 2137 8894
intro 8895
dne 8896
mp 8724 8891 8897
mp 8768 8796 8898
mp 8761 8762 8899
mp 89 2137 8900
intro 8901
gen 8902
mp 8756 8757 8903
intro 8904
dne 8905
intro 8906
mp 1160 8754 8907
mp 219 8750 8908
mp 446 8909 2137
intro 8910
intro 8911
intro 8912
gen 8913
mp 8732 3167 8914
intro 8915
mp 8735 8746 8916
intro 8917
intro 8918
intro 8919
gen 8920
gen 8921
mp 1410 8720 8922
intro 8923
imp 1377 89
all 8925
spec 1289 5 2137
imp 4522 1212
imp 1861 8928
imp 1154 8929
spec 1225 5 2137
spec 8930 17 8931
mp 1979 8932 2137
mp 1221 8933 2137
= 695 183
imp 8935 89
all 8936
imp 8937 89
imp 201 4522
imp 8938 8939
imp 123 2433
imp 8831 8941
all 8942
spec 140 6 2137
spec 8943 208 8944
spec 8940 17 8945
= 695 6
imp 8947 89
all 8948
imp 8949 89
imp 136 8950
spec 190 5 2137
spec 8951 1 8952
imp 8727 136
spec 8954 1 2137
mp 1377 8955 2137
mp 123 8953 8956
mp 188 8946 8957
imp 8727 786
spec 1319 17 2137
mp 1861 2137 2137
intro 8961
intro 8962
mp 1866 2137 8963
intro 8964
dne 8965
mp 1861 8960 8966
spec 8959 1 8967
mp 1377 8968 2137
mp 453 8958 8969
mp 6019 8934 8970
mp 1867 8971 2137
mp 89 2137 8972
intro 8973
gen 8974
mp 8926 8927 8975
intro 8976
dne 8977
intro 8978
intro 8979
intro 8980
gen 8981
mp 1386 8548 8982
intro 8983
intro 8984
mp 1390 2137 8985
imp 8884 123
all 8987
imp 8988 1980
imp 1120 8989
spec 8990 1 2137
imp 4680 1120
imp 259 8992
spec 225 51 2137
spec 8993 1 8994
spec 1343 1 2137
spec 1342 17 8996
= 64 17
spec 444 5 2137
subst 4305 59 17 2137 4765
mp 8998 8999 9000
intro 9001
mp 446 8997 9002
mp 523 3625 3410
mp 3620 9004 3627
intro 9005
mp 1760 9003 9006
mp 206 9007 6380
intro 9008
mp 3622 6379 9009
mp 259 8995 9010
imp 4522 769
spec 204 5 2137
spec 9012 17 9013
mp 6019 9014 2137
spec 53 5 2137
subst 1424 51 1 8422 9016
subst 4760 59 5 9017 3421
subst 768 59 17 2137 9018
mp 1714 9015 9019
intro 9020
refl 51
law 9022
subst 1203 51 1 2137 9023
mp 1203 9021 9024
intro 9025
mp 4680 9011 9026
mp 1120 8991 9027
= 1362 142
imp 9029 89
all 9030
imp 9031 89
* 127 127
+ 9033 1
= 9034 394
imp 9035 89
all 9036
imp 9037 89
imp 9038 8885
= 1362 542
imp 9040 89
all 9041
imp 9042 89
= 1249 542
imp 9044 89
all 9045
imp 9046 89
= 2283 1243
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9047 9052
imp 9053 89
imp 9054 123
imp 9043 9055
all 9056
spec 1381 127 2137
spec 9057 5 9058
spec 9039 1 9059
= 1362 378
imp 9061 89
all 9062
imp 9063 89
= 9034 751
imp 9065 89
all 9066
imp 9067 89
= 3484 5
imp 9069 89
all 9070
imp 9071 89
= 9034 5
imp 9073 89
all 9074
imp 9075 89
imp 9072 9076
imp 9068 9077
* 142 142
+ 9079 1
= 9080 17
imp 9081 89
all 9082
imp 9083 89
= 9080 5
imp 9085 89
all 9086
imp 9087 89
imp 123 9088
imp 9084 9089
all 9090
spec 140 369 2137
spec 9091 69 9092
spec 9078 127 9093
= 128 142
imp 9095 89
all 9096
imp 9097 89
= 9034 761
imp 9099 89
all 9100
imp 9101 89
imp 136 9102
imp 9098 9103
= 162 1586
imp 9105 89
all 9106
imp 9107 89
imp 123 9108
imp 2743 9109
all 9110
= 2523 127
imp 9112 89
all 9113
imp 9114 89
= 3514 163
imp 9116 89
all 9117
imp 9118 89
imp 123 9119
imp 9115 9120
all 9121
all 9122
spec 172 5 2137
spec 9123 17 9124
spec 9111 5 9125
spec 9104 5 9126
imp 132 89
imp 3237 393
spec 221 17 2137
spec 9129 5 9130
mp 9128 9131 2137
mp 405 9127 9132
mp 5531 9133 5553
mp 9064 9094 9134
imp 3061 9072
spec 125 69 2137
spec 9136 127 9137
mp 3059 9138 2137
mp 3481 9135 9139
mp 9032 9060 9140
mp 8727 9141 2137
intro 9142
gen 9143
mp 8729 9028 9144
mp 446 9145 9002
mp 89 2137 9146
intro 9147
all 8954
spec 8990 5 2137
mp 1221 9150 2137
= 9034 142
imp 9152 89
all 9153
imp 9154 89
= 9080 394
imp 9156 89
all 9157
imp 9158 89
imp 8884 665
imp 9159 9160
spec 9057 17 9058
spec 9161 1 9162
= 9034 378
imp 9164 89
all 9165
imp 9166 89
= 9080 751
imp 9168 89
all 9169
imp 9170 89
imp 9072 9088
imp 9171 9172
* 394 394
+ 9174 1
= 9175 17
imp 9176 89
all 9177
imp 9178 89
= 9175 5
imp 9180 89
all 9181
imp 9182 89
imp 123 9183
imp 9179 9184
all 9185
spec 140 1361 2137
spec 9186 69 9187
spec 9173 127 9188
= 143 142
imp 9190 89
all 9191
imp 9192 89
= 9080 761
imp 9194 89
all 9195
imp 9196 89
imp 665 9197
imp 9193 9198
= 3514 1586
imp 9200 89
all 9201
imp 9202 89
imp 123 9203
imp 7993 9204
all 9205
= 4136 127
imp 9207 89
all 9208
imp 9209 89
= 7935 163
imp 9211 89
all 9212
imp 9213 89
imp 123 9214
imp 9210 9215
all 9216
all 9217
spec 172 17 2137
spec 9218 17 9219
spec 9206 17 9220
spec 9199 5 9221
mp 3741 9222 3743
mp 132 9223 2137
mp 9167 9189 9224
mp 3481 9225 9139
mp 9155 9163 9226
mp 8727 9227 2137
intro 9228
gen 9229
mp 9149 9151 9230
mp 1979 9231 2137
mp 89 2137 9232
intro 9233
mp 215 9148 9234
intro 9235
dne 9236
mp 89 2137 9237
intro 9238
gen 9239
mp 297 2137 9240
intro 9241
dne 9242
intro 9243
mp 409 9244 8576
intro 9245
mp 1120 9246 8581
intro 9247
mp 1351 9248 8589
intro 9249
mp 298 9250 8594
intro 9251
mp 1354 9252 2137
mp 89 2137 9253
intro 9254
gen 9255
mp 1356 8565 9256
intro 9257
dne 9258
intro 9259
dne 9260
intro 9261
mp 1386 2137 2137
intro 9263
intro 9264
mp 1388 2137 9265
intro 9266
dne 9267
mp 1386 9262 9268
intro 9269
mp 1388 2137 3135
intro 9271
dne 9272
mp 1120 9270 9273
intro 9274
mp 1389 9275 2137
intro 9276
mp 1391 8986 9277
intro 9278
gen 9279
mp 1395 8924 9280
intro 9281
+ 1243 1
= 9283 127
imp 9284 89
all 9285
imp 9286 89
= 592 8792
imp 9288 89
all 9289
imp 9290 89
+ 8792 1
= 9292 5
imp 9293 89
all 9294
imp 9295 89
imp 9296 2433
imp 9291 9297
* 208 208
spec 2446 9299 2447
spec 9298 17 9300
mp 1374 2137 2137
intro 9302
intro 9303
mp 1376 2137 9304
intro 9305
dne 9306
mp 1374 9301 9307
= 9283 1361
imp 9309 89
all 9310
imp 9311 89
= 9292 9033
imp 9313 89
all 9314
imp 9315 89
imp 9076 9296
imp 9316 9317
= 8764 17
imp 9319 89
all 9320
imp 9321 89
= 8764 5
imp 9323 89
all 9324
imp 9325 89
imp 123 9326
imp 9322 9327
all 9328
spec 140 9299 2137
spec 9329 369 9330
spec 9318 17 9331
= 9292 163
imp 9333 89
all 9334
imp 9335 89
imp 201 9336
imp 6019 9337
* 313 17
+ 9339 1
= 9340 761
imp 9341 89
all 9342
imp 9343 89
imp 123 9344
imp 2205 9345
all 9346
* 591 17
+ 9348 1
= 9349 163
imp 9350 89
all 9351
imp 9352 89
imp 123 9353
imp 1294 9354
all 9355
all 9356
spec 172 208 2137
spec 9357 5 9358
spec 9347 208 9359
spec 9338 5 9360
mp 409 9361 2137
mp 409 9362 2137
mp 9312 9332 9363
mp 1366 9364 2137
mp 9287 9308 9365
mp 2420 2421 9366
intro 9367
mp 1349 3186 9368
intro 9369
intro 9370
gen 9371
gen 9372
gen 9373
mp 1382 9282 9374
intro 9375
spec 1332 1 2137
mp 1120 9377 2137
mp 1212 9378 2137
imp 453 89
imp 1120 9380
imp 9381 89
imp 9382 89
imp 446 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
spec 9386 1 2137
spec 1342 5 8996
mp 298 9390 2137
= 0 5
spec 3623 5 3624
spec 3405 5 3406
mp 3403 9394 3408
mp 1221 9395 2137
mp 255 9393 9396
mp 9392 9397 5279
intro 9398
mp 1340 9391 9399
mp 206 9400 6380
intro 9401
mp 3622 6379 9402
mp 259 8995 9403
mp 1203 2137 9024
intro 9405
mp 4680 9404 9406
mp 1120 2137 9407
spec 225 1 2137
spec 224 5 9409
mp 1340 8454 9399
mp 219 9410 9411
mp 1321 9412 2137
mp 409 9408 9413
intro 9414
mp 1351 8143 9415
intro 9416
mp 1354 9389 9417
intro 9418
intro 9419
mp 1321 2137 2137
intro 9421
intro 9422
mp 1323 2137 9423
intro 9424
dne 9425
mp 1321 9420 9426
intro 9427
mp 1204 2137 2137
intro 9429
intro 9430
mp 1323 2137 9431
intro 9432
dne 9433
mp 1204 9428 9434
intro 9435
mp 1324 2137 2137
intro 9437
intro 9438
mp 1326 2137 9439
intro 9440
dne 9441
mp 1324 9436 9442
intro 9443
mp 1326 2137 8145
intro 9445
dne 9446
mp 298 9444 9447
intro 9448
mp 1327 9449 2137
mp 9388 2137 9450
intro 9451
gen 9452
mp 1329 9379 9453
intro 9454
dne 9455
intro 9456
intro 9457
gen 9458
mp 1360 9376 9459
intro 9460
all 829
imp 9462 89
= 128 163
imp 9464 89
all 9465
imp 9466 89
= 143 161
imp 9468 89
all 9469
imp 9470 89
= 162 5
imp 9472 89
all 9473
imp 9474 89
imp 9475 665
imp 9471 9476
spec 2534 70 2535
spec 9477 5 9478
= 143 761
imp 9480 89
all 9481
imp 9482 89
imp 259 9483
spec 289 17 2137
spec 9484 1 9485
mp 259 9486 6383
mp 9467 9479 9487
imp 6812 9475
spec 125 70 2137
spec 9489 5 9490
mp 839 9491 2137
mp 9463 9488 9492
intro 9493
= 163 268
subst 9495 1 0 2137 4958
subst 6812 5993 0 6008 9496
subst 768 70 0 9497 6825
mp 781 2137 9498
intro 9499
mp 207 9494 9500
mp 132 2137 9501
intro 9502
gen 9503
mp 943 2137 9504
intro 9505
dne 9506
intro 9507
intro 9508
gen 9509
gen 9510
mp 1348 9461 9511
intro 9512
mp 206 2137 8481
intro 9514
intro 9515
intro 9516
gen 9517
gen 9518
mp 1344 9513 9519
intro 9520
spec 49 1 2137
= 1 6125
refl 48
law 9524
subst 9523 48 5 2137 9525
subst 768 48 0 9522 9526
mp 781 2137 9527
intro 9528
gen 9529
mp 1336 2137 9530
intro 9531
dne 9532
intro 9533
gen 9534
mp 1339 9521 9535
intro 9536
imp 1399 89
imp 9538 89
imp 1204 9539
imp 9540 89
imp 9541 89
imp 446 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
spec 9545 1 2137
mp 1321 9429 2137
intro 9549
mp 1324 8143 9550
intro 9551
mp 1327 9548 9552
intro 9553
mp 9547 2137 9554
intro 9555
dne 9556
intro 9557
intro 9558
gen 9559
mp 1208 3133 9560
intro 9561
mp 1211 2137 9562
intro 9563
dne 9564
intro 9565
intro 9566
gen 9567
mp 1333 9537 9568
intro 9569
imp 1377 453
imp 1861 9571
spec 1316 5 2137
spec 9572 1 9573
mp 1221 9574 2137
mp 1268 9575 2137
intro 9576
gen 9577
intro 9578
gen 9579
mp 1320 9570 9580
intro 9581
imp 302 453
spec 589 5 2137
spec 9583 1 9584
= 184 17
imp 9586 89
all 9587
imp 9588 89
spec 196 5 2137
= 1362 17
imp 9591 89
all 9592
imp 9593 89
= 184 1361
imp 9595 89
all 9596
imp 9597 89
= 695 9033
imp 9599 89
all 9600
imp 9601 89
imp 9076 4522
imp 9602 9603
spec 8943 369 8944
spec 9604 5 9605
spec 1312 5 2137
mp 1221 9607 2137
mp 9598 9606 9608
= 1362 369
imp 9610 89
all 9611
imp 9612 89
= 9034 1361
imp 9614 89
all 9615
imp 9616 89
imp 8808 9076
imp 9617 9618
spec 9091 8824 9092
spec 9619 5 9620
= 9034 69
imp 9622 89
all 9623
imp 9624 89
imp 136 9625
imp 132 9626
spec 9123 1 9124
spec 170 5 9628
spec 9627 1 9629
mp 123 9630 2137
mp 123 9631 2137
mp 9613 9621 9632
mp 1261 2137 2137
intro 9634
intro 9635
mp 1267 2137 9636
intro 9637
dne 9638
mp 1261 9633 9639
mp 9594 9609 9640
mp 9589 9590 9641
intro 9642
mp 215 9585 9643
intro 9644
intro 9645
gen 9646
gen 9647
mp 1317 9582 9648
intro 9649
* 51 5
s 9651
+ 9652 1
= 9653 369
imp 9654 89
all 9655
imp 9656 89
= 7 9652
imp 9658 89
all 9659
imp 9660 89
= 184 3280
imp 9662 89
all 9663
imp 9664 89
= 3363 5
imp 9666 89
all 9667
imp 9668 89
imp 9669 201
imp 9665 9670
s 55
spec 4525 9672 4526
spec 9671 8824 9673
= 208 9672
= 6 1
imp 9676 201
spec 125 208 2137
spec 9677 9672 9678
= 1 9652
= 9652 1
+ 1 51
spec 15 1 2137
spec 14 51 9683
+ 5 51
= 1 9685
= 9685 1
+ 1 0
s 9688
s 6827
= 9690 208
add0 1
law 9692
refl 9689
law 9694
subst 9691 9688 1 9693 9695
addS 1 0
law 9697
subst 9687 9689 208 9696 9698
refl 9682
law 9700
subst 9686 9682 208 9699 9701
= 9652 208
spec 56 1 2137
refl 9672
law 9705
subst 9703 55 1 9704 9706
subst 9681 208 9682 9702 9707
subst 9681 9682 246 9684 9708
subst 9680 9672 246 9709 9706
subst 9676 9682 246 9684 9702
subst 9676 246 9672 9710 9711
mp 9675 9679 9712
mp 9661 9674 9713
= 3363 1361
imp 9715 89
all 9716
imp 9717 89
imp 8808 9669
imp 9718 9719
= 3259 17
imp 9721 89
all 9722
imp 9723 89
= 3259 5
imp 9725 89
all 9726
imp 9727 89
imp 123 9728
imp 9724 9729
all 9730
spec 140 9672 2137
spec 9731 8824 9732
spec 9720 8824 9733
= 3363 69
imp 9735 89
all 9736
imp 9737 89
imp 123 9738
imp 255 9739
imp 1221 9740
spec 3380 1 3381
spec 3379 1 9742
spec 9741 1 9743
mp 1120 9744 2137
mp 259 9745 8673
spec 107 1 2137
mp 107 9746 9747
mp 9657 9734 9748
= 8824 8824
= 369 1
imp 9751 8808
spec 125 8824 2137
spec 9752 8824 9753
refl 8824
law 9755
mp 9750 9754 9756
mp 1253 9749 9757
mp 9657 9714 9758
intro 9759
gen 9760
mp 1313 9650 9761
intro 9762
= 1296 9348
imp 9764 89
all 9765
imp 9766 89
s 5315
+ 9768 1
* 593 127
= 9769 9770
imp 9771 89
all 9772
imp 9773 89
+ 9770 1
= 9775 5
imp 9776 89
all 9777
imp 9778 89
= 9769 5
imp 9780 89
all 9781
imp 9782 89
imp 9779 9783
imp 9774 9784
* 542 142
s 9786
+ 9787 1
= 9788 17
imp 9789 89
all 9790
imp 9791 89
= 9788 5
imp 9793 89
all 9794
imp 9795 89
imp 123 9796
imp 9792 9797
all 9798
s 163
spec 140 9800 2137
spec 9799 8320 9801
spec 9785 70 9802
+ 161 51
+ 9804 1
= 9805 9348
imp 9806 89
all 9807
imp 9808 89
= 1296 9804
imp 9810 89
all 9811
imp 9812 89
+ 5315 51
= 9769 9814
imp 9815 89
all 9816
imp 9817 89
+ 9814 1
= 9819 5
imp 9820 89
all 9821
imp 9822 89
imp 9823 9783
imp 9818 9824
+ 163 51
spec 9799 9826 9801
spec 9825 8320 9827
= 9800 9826
= 1295 1
imp 9830 9783
spec 125 9800 2137
spec 9831 9826 9832
+ 51 3646
= 1 9804
= 9804 1
+ 3646 51
+ 945 1
+ 1 945
= 9838 9839
spec 15 3646 2137
spec 9840 51 9841
= 9804 9682
refl 9826
law 9844
subst 9843 163 3646 3651 9845
subst 9836 9837 9834 9842 9846
subst 9835 9826 9834 9847 9845
+ 945 51
= 1 9849
= 9849 1
+ 3646 0
s 9852
+ 945 0
s 9854
= 9855 208
add0 3646
law 9857
refl 9853
law 9859
subst 9856 9852 3646 9858 9860
addS 3646 0
law 9862
subst 9851 9853 4397 9861 9863
refl 9837
law 9865
subst 9850 9837 4397 9864 9866
= 1295 208
refl 9800
law 9869
subst 9868 163 3646 3651 9870
subst 9830 4397 9837 9867 9871
subst 9830 9837 9834 9842 9872
subst 9830 9834 9826 9848 9873
mp 9829 9833 9874
mp 9813 9828 9875
+ 161 17
+ 9877 1
= 9878 9348
imp 9879 89
all 9880
imp 9881 89
= 9805 9877
imp 9883 89
all 9884
imp 9885 89
+ 5315 127
= 9819 9887
imp 9888 89
all 9889
imp 9890 89
+ 9887 1
= 9892 5
imp 9893 89
all 9894
imp 9895 89
imp 9896 9823
imp 9891 9897
+ 9786 51
+ 9899 1
= 9900 17
imp 9901 89
all 9902
imp 9903 89
= 9900 5
imp 9905 89
all 9906
imp 9907 89
imp 123 9908
imp 9904 9909
all 9910
+ 163 5
spec 140 9826 2137
spec 9911 9912 9913
spec 9898 8320 9914
= 162 161
imp 9916 89
all 9917
imp 9918 89
+ 5315 1
= 9920 5315
imp 9921 89
all 9922
imp 9923 89
+ 5315 5
= 9819 9925
imp 9926 89
all 9927
imp 9928 89
imp 259 9929
imp 9924 9930
+ 9786 1
= 9932 9786
imp 9933 89
all 9934
imp 9935 89
+ 9786 17
+ 9937 1
+ 9786 5
= 9938 9939
imp 9940 89
all 9941
imp 9942 89
imp 123 9943
imp 9936 9944
all 9945
* 549 394
+ 9947 1
= 9948 127
imp 9949 89
all 9950
imp 9951 89
+ 9947 17
+ 9953 1
= 9954 150
imp 9955 89
all 9956
imp 9957 89
imp 123 9958
imp 9952 9959
all 9960
all 9961
spec 159 163 2137
spec 9962 163 9963
spec 9946 51 9964
spec 9931 5 9965
spec 107 163 2137
mp 9919 9966 9967
mp 255 9968 2137
mp 9886 9915 9969
= 9912 8320
= 9877 1
imp 9972 9896
spec 125 9912 2137
spec 9973 8320 9974
+ 5 3646
= 1 9348
= 9348 1
+ 51 127
* 9979 5
+ 51 142
* 9981 17
= 9982 1
+ 9651 163
+ 3279 161
= 9985 1
+ 5 163
+ 17 161
= 9988 25
refl 9987
law 9990
subst 9989 163 3646 3651 9991
+ 1 161
= 9985 9993
spec 56 5 2137
refl 9984
law 9996
subst 9994 9651 5 9995 9997
subst 9986 9987 9976 9992 9998
* 9981 1
+ 55 1620
= 10000 10001
+ 51 5
* 10003 1
+ 55 59
= 10004 10005
all 10006
spec 80 51 2137
spec 10007 127 10008
spec 10002 5 10009
subst 9983 9984 9976 9999 10010
= 9348 4761
= 591 1
spec 6912 51 6913
+ 142 51
= 1 10015
= 10015 1
+ 142 0
s 10018
= 10019 208
refl 3302
law 10021
subst 10020 3301 127 6005 10022
addS 127 0
law 10024
subst 10017 3302 313 10023 10025
refl 3296
law 10027
subst 10016 3296 313 10026 10028
subst 10013 3296 9979 10014 10029
refl 8320
law 10031
subst 10012 313 9979 10030 10032
subst 9978 9980 9976 10011 10033
subst 9977 8320 9976 10034 10032
+ 3646 5
spec 9840 5 9841
= 9877 42
refl 9912
law 10039
subst 10038 163 3646 3651 10040
subst 9972 10036 9976 10037 10041
subst 9972 9976 8320 10035 10042
mp 9971 9975 10043
mp 9882 9970 10044
mp 9809 9876 10045
mp 9767 9803 10046
= 9775 761
imp 10048 89
all 10049
imp 10050 89
imp 136 10051
imp 2248 10052
= 8856 1586
imp 10054 89
all 10055
imp 10056 89
imp 123 10057
imp 2287 10058
all 10059
= 2692 127
imp 10061 89
all 10062
imp 10063 89
* 2613 17
+ 10065 1
= 10066 163
imp 10067 89
all 10068
imp 10069 89
imp 123 10070
imp 10064 10071
all 10072
all 10073
spec 172 313 2137
spec 10074 17 10075
spec 10060 5 10076
spec 10053 1 10077
mp 1294 10078 2137
mp 123 10079 2137
mp 9353 10047 10080
intro 10081
intro 10082
intro 10083
gen 10084
gen 10085
gen 10086
gen 10087
mp 1307 9763 10088
intro 10089
= 1249 183
imp 10091 89
all 10092
imp 10093 89
+ 3749 1
= 10095 1243
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 1289 10105
all 10106
= 1249 0
imp 10108 89
all 10109
imp 10110 89
= 246 1243
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10111 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
ind 1289
spec 10119 0 2137
mp 1240 10123 2137
intro 10124
mp 10121 10122 10125
= 1249 591
imp 10127 89
all 10128
imp 10129 89
+ 2361 1
= 10131 1243
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 1377 10141
spec 1285 5 2137
spec 10142 1 10143
mp 1268 10144 2137
mp 1283 2137 10145
intro 10146
gen 10147
mp 1288 2137 10148
intro 10149
dne 10150
intro 10151
gen 10152
mp 10107 10126 10153
mp 1290 10090 10154
intro 10155
= 9283 183
imp 10157 89
all 10158
imp 10159 89
* 2351 2351
= 10095 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
spec 1281 208 2137
* 3749 3749
= 7 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 9296 10175
imp 10176 89
= 8 8792
imp 10178 89
all 10179
imp 10180 89
= 1243 1
imp 10181 10182
imp 9296 10183
spec 229 9299 2137
spec 10184 6 10185
= 1273 5
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
= 8 313
imp 10192 89
all 10193
imp 10194 89
imp 10191 10195
spec 1162 6 2137
spec 10196 9299 10197
mp 10100 10198 2137
mp 10160 10186 10199
mp 1265 2137 2137
intro 10201
intro 10202
mp 1267 2137 10203
intro 10204
dne 10205
mp 1265 10200 10206
spec 1256 208 2137
subst 10177 9299 6 10207 10208
mp 10168 10169 10209
intro 10210
mp 1283 2137 10211
intro 10212
spec 1281 1 2137
= 25 183
imp 10215 89
all 10216
imp 10217 89
imp 136 8808
imp 1366 10219
= 9034 17
imp 10221 89
all 10222
imp 10223 89
imp 123 9076
imp 10224 10225
all 10226
spec 140 8824 2137
spec 10227 5 10228
spec 10220 6 10229
mp 1261 10230 9639
spec 117 5 2137
mp 10218 10231 10232
mp 10094 2137 10233
mp 10099 10234 2137
intro 10235
mp 10102 10214 10236
intro 10237
mp 1283 2137 10238
intro 10239
mp 10100 10213 10240
intro 10241
dne 10242
intro 10243
gen 10244
gen 10245
mp 1286 10156 10246
intro 10247
spec 107 8824 2137
mp 1253 2137 10249
spec 1247 1 2137
mp 1247 10250 10251
intro 10252
gen 10253
mp 1257 10248 10254
intro 10255
s 8824
+ 1 1
+ 10257 10258
= 10259 9299
spec 1245 10258 2137
+ 5 5
+ 1241 10262
= 10263 1
+ 1 8824
+ 1 10265
+ 51 10266
= 1 1243
* 246 246
* 10003 10003
= 10270 1
+ 246 10265
+ 10003 1
+ 51 8
= 10273 10274
all 10275
spec 23 51 2137
spec 10276 1 10277
spec 10275 10265 10278
* 51 246
* 1 246
+ 10280 10281
* 51 10003
* 5 10003
+ 10283 10284
= 10285 1
+ 246 10281
+ 10003 10284
= 10288 10273
= 10284 1
+ 52 8824
* 5 51
+ 10292 369
+ 1 369
= 10293 10294
spec 53 1 2137
refl 10291
law 10297
subst 10295 52 1 10296 10298
* 5 246
+ 10292 59
= 10300 10301
spec 74 1 2137
spec 73 51 10303
spec 10302 1 10304
subst 10290 10291 10265 10299 10305
refl 10287
law 10307
subst 10289 10281 10265 10306 10308
+ 1 10284
= 10285 10310
= 10283 1
+ 1233 55
+ 1233 9651
= 10314 1
+ 51 55
+ 51 9651
= 10317 246
refl 10316
law 10319
subst 10318 55 1 9704 10320
+ 1 9651
= 10314 10322
spec 56 51 2137
refl 10313
law 10325
subst 10323 1233 51 10324 10326
subst 10315 10316 246 10321 10327
= 10280 10313
* 51 8
+ 9651 55
= 10330 10331
all 10332
spec 74 51 2137
spec 10333 51 10334
spec 10329 1 10335
subst 10312 10313 246 10328 10336
refl 10282
law 10338
subst 10311 10280 246 10337 10339
subst 10286 10287 10272 10309 10340
spec 10007 1 10008
spec 10006 246 10342
subst 10271 10282 10272 10341 10343
subst 10271 10272 10267 10279 10344
* 246 208
* 10003 6
= 10347 10004
refl 10346
law 10349
subst 10348 208 246 9711 10350
* 1 6
= 1243 10352
refl 9299
law 10354
subst 10353 208 246 9711 10355
subst 10182 10346 10269 10351 10356
subst 10182 10269 10267 10345 10357
subst 10268 9299 10267 10358 10355
+ 51 8824
+ 10360 10258
+ 51 369
+ 10362 10262
= 10363 1
+ 8824 10258
+ 51 10365
+ 369 10262
+ 51 10367
= 10368 246
= 10367 1
+ 8824 1
+ 1 10371
+ 369 5
+ 5 10373
= 10374 8
= 1249 10294
spec 15 8824 2137
spec 10376 1 10377
refl 10372
law 10379
subst 10375 10371 10265 10378 10380
+ 369 8
+ 5 1249
= 10382 10383
+ 1361 8
+ 5 1362
= 10385 10386
all 10387
spec 34 8824 2137
spec 10388 1 10389
spec 10384 1 10390
subst 10370 10372 10266 10381 10391
refl 10366
law 10393
subst 10369 10365 10266 10392 10394
+ 10362 1
+ 51 1249
= 10396 10397
spec 10276 8824 10277
spec 10398 10258 10399
subst 10364 10366 10267 10395 10400
+ 1 10262
= 10263 10402
= 1241 1
+ 8824 51
spec 10376 51 10377
+ 369 51
= 1 10407
= 10407 1
+ 8824 0
s 10410
+ 369 0
s 10412
= 10413 208
add0 8824
law 10415
refl 10411
law 10417
subst 10414 10410 8824 10416 10418
addS 8824 0
law 10420
subst 10409 10411 10257 10419 10421
refl 10405
law 10423
subst 10408 10405 10257 10422 10424
subst 10404 10405 10360 10406 10425
refl 10259
law 10427
subst 10403 10257 10360 10426 10428
subst 10264 10361 10267 10401 10429
subst 10264 10267 9299 10359 10430
mp 10260 10261 10431
intro 10432
gen 10433
mp 1248 10256 10434
intro 10435
+ 1227 0
= 10437 0
spec 1230 0 2137
= 10437 1
+ 0 0
add0 0
law 10442
= 10437 9688
mul0 0
law 10445
refl 10437
law 10447
subst 10444 1227 0 10446 10448
subst 10440 10441 0 10443 10449
mp 10438 10439 10450
intro 10451
mp 1232 2137 10452
+ 51 0
= 10454 1233
spec 1235 0 2137
= 10454 1
= 1 1233
refl 1233
law 10459
subst 10458 1233 51 10324 10460
add0 51
law 10462
subst 10457 51 1233 10461 10463
mp 10455 10456 10464
intro 10465
mp 1237 10453 10466
intro 10467
mp 1240 10436 10468
intro 10469
= 17 51
imp 10471 89
imp 769 1212
imp 10472 10473
imp 1154 10474
spec 1216 5 2137
spec 10475 1 10476
mp 944 10477 2137
mp 1221 4683 2137
mp 4678 10479 4690
intro 10480
mp 1202 10478 10481
spec 9012 1 9013
mp 201 10483 2137
mp 202 10482 10484
intro 10485
intro 10486
intro 10487
gen 10488
gen 10489
mp 1226 10470 10490
intro 10491
mp 1202 4677 2137
mp 119 2137 10493
intro 10494
intro 10495
intro 10496
intro 10497
gen 10498
gen 10499
mp 1217 10492 10500
intro 10501
imp 1169 89
= 1 1175
imp 10504 89
= 1111 127
imp 10506 89
all 10507
imp 10508 89
imp 944 1115
imp 1185 10510
all 10511
spec 1158 845 2137
spec 10512 1 10513
spec 10511 17 10514
* 845 6
= 10516 1
spec 1113 6 2137
* 845 183
= 10519 1
s 1175
+ 1187 1
= 10522 5
imp 10523 89
all 10524
imp 10525 89
= 8 1187
imp 10527 89
all 10528
imp 10529 89
spec 228 10521 8409
spec 281 10521 5639
mp 1192 10532 2137
mp 10530 10531 10533
= 1175 1
imp 10535 89
+ 1165 1
= 10537 5
imp 10538 89
all 10539
imp 10540 89
* 845 127
+ 10542 51
+ 10543 1
= 10544 5
imp 10545 89
all 10546
imp 10547 89
= 1165 1
imp 10549 89
s 10543
+ 10551 1
= 10552 5
imp 10553 89
all 10554
imp 10555 89
imp 10550 10556
imp 10548 10557
spec 225 1175 2137
spec 10558 1 10559
spec 1161 1175 3185
mp 10503 10561 2137
mp 10541 10560 10562
= 1 1165
refl 1175
law 10565
subst 10564 1175 1 2137 10566
mp 10504 2137 10567
intro 10568
mp 10536 10563 10569
mp 10526 10534 10570
subst 1205 1 10521 10571 3233
+ 51 10262
+ 51 10573
= 1 1187
= 1187 1
+ 10573 51
+ 17 17
+ 51 10578
+ 10579 51
= 10580 1
+ 10262 51
+ 51 10582
+ 10578 51
+ 51 10584
= 10585 246
= 10584 1
+ 5 10003
+ 17 246
+ 51 25
= 10589 10590
+ 127 8
+ 5 128
= 10592 10593
all 10594
spec 34 5 2137
spec 10595 51 10596
spec 10591 5 10597
+ 5 9685
+ 17 3291
= 10600 25
spec 6059 51 6060
refl 10599
law 10603
subst 10601 9685 10003 10602 10604
+ 10578 1
+ 17 25
= 10606 10607
= 174 10592
all 10609
spec 23 5 2137
spec 10610 5 10611
spec 10608 51 10612
subst 10587 10599 10588 10605 10613
subst 10587 10588 10573 10598 10614
refl 10583
law 10616
subst 10586 10582 10573 10615 10617
+ 10579 1
+ 51 10606
= 10619 10620
spec 10276 10262 10277
spec 10621 51 10622
subst 10581 10583 10574 10618 10623
s 10573
= 1 10580
+ 10573 0
s 10627
+ 10579 0
s 10629
= 10630 208
add0 10573
law 10632
refl 10628
law 10634
subst 10631 10627 10573 10633 10635
addS 10573 0
law 10637
subst 10581 10628 10625 10636 10638
refl 10577
law 10640
subst 10626 10577 10625 10639 10641
= 1187 208
= 1165 9682
= 1164 1
+ 51 51
* 10646 5
* 10646 17
= 10648 1
+ 9651 9651
+ 3279 3279
= 10651 1
+ 5 9651
+ 17 3279
= 10654 25
refl 10653
law 10656
subst 10655 9651 5 9995 10657
+ 1 3279
= 10651 10659
refl 10650
law 10661
subst 10660 9651 5 9995 10662
subst 10652 10653 10262 10658 10663
* 10646 1
+ 55 55
= 10665 10666
spec 10007 51 10008
spec 10667 5 10668
subst 10649 10650 10262 10664 10669
= 1164 4761
= 1 10646
= 10646 1
s 10454
= 10674 208
refl 10674
law 10676
subst 10675 10454 51 10463 10677
addS 51 0
law 10679
subst 10673 10674 845 10678 10680
refl 10646
law 10682
subst 10672 10646 845 10681 10683
refl 1174
law 10685
subst 10671 845 10646 10684 10686
subst 10645 10647 10262 10670 10687
subst 10644 1174 10262 10688 10566
subst 10549 10582 10573 10615 10689
refl 10521
law 10691
subst 10643 1175 10573 10690 10692
subst 10576 10625 10577 10642 10693
subst 10576 10577 10574 10624 10694
subst 10575 10521 10574 10695 10692
* 10646 10003
* 10646 3288
= 10698 1
+ 10003 10003
+ 3288 3288
= 10701 1
+ 51 10588
+ 17 3288
+ 51 10704
= 10705 246
refl 10703
law 10707
subst 10706 10588 10573 10598 10708
+ 3288 1
= 10710 10590
spec 10276 5 10277
spec 10711 10003 10712
subst 10702 10703 10574 10709 10713
+ 10283 10283
* 51 3288
+ 10716 10716
= 10717 1
+ 10003 10283
+ 3288 10716
= 10720 10710
= 10716 1
+ 1233 3279
= 10723 1
+ 51 3279
= 10725 246
refl 10317
law 10727
subst 10726 9651 5 9995 10728
= 10723 10659
refl 10314
law 10731
subst 10730 1233 51 10324 10732
subst 10724 10317 10003 10729 10733
spec 10329 5 10335
subst 10722 10314 10003 10734 10735
refl 10719
law 10737
subst 10721 10283 10003 10736 10738
+ 1 10716
= 10717 10740
refl 10715
law 10742
subst 10741 10283 10003 10736 10743
subst 10718 10719 10700 10739 10744
spec 10667 10003 10668
subst 10699 10715 10700 10745 10746
subst 10699 10700 10574 10714 10747
* 10646 6
* 10646 183
= 10750 10665
= 183 1
= 1 3291
= 3291 1
= 3300 208
refl 9690
law 10756
subst 10755 6827 5 6829 10757
addS 5 0
law 10759
subst 10754 9690 6 10758 10760
refl 9685
law 10762
subst 10753 9685 6 10761 10763
subst 10752 9685 10003 10602 10764
refl 10749
law 10766
subst 10751 6 10003 10765 10767
* 1 183
= 10519 10769
refl 10516
law 10771
subst 10770 845 10646 10684 10772
subst 10520 10749 10697 10768 10773
subst 10520 10697 10574 10748 10774
subst 10520 10574 10521 10696 10775
subst 10520 10521 1 10572 10776
mp 10517 10518 10777
intro 10778
mp 1115 10515 10779
mp 446 10780 2137
mp 10509 2137 10781
intro 10782
mp 1170 2137 10783
intro 10784
subst 1205 1 1175 2137 3233
subst 1980 1175 1 10786 2137
mp 1170 2137 10787
intro 10788
mp 10505 10785 10789
intro 10790
dne 10791
mp 1170 2137 10792
intro 10793
= 7 10543
imp 10795 89
all 10796
imp 10797 89
imp 10798 1980
imp 1120 10799
spec 10800 1 2137
mp 1120 10801 2137
mp 1169 10802 2137
mp 1170 2137 10803
intro 10804
mp 10503 10794 10805
intro 10806
dne 10807
intro 10808
intro 10809
gen 10810
intro 10811
intro 10812
intro 10813
gen 10814
gen 10815
mp 1200 10502 10816
intro 10817
imp 219 89
spec 589 1 2137
spec 588 5 10820
mp 10819 10821 2137
mp 201 2137 10822
intro 10823
dne 10824
intro 10825
gen 10826
gen 10827
mp 1163 10818 10828
intro 10829
= 5461 17
spec 7779 59 2137
* 394 69
= 10833 1
* 3513 5
= 10835 1
= 10835 64
refl 5214
law 10838
subst 10837 761 127 2137 10839
subst 10836 268 17 2137 10840
= 1 10835
* 394 70
= 5167 10843
* 5175 1
* 542 59
= 10845 10846
all 10847
spec 86 142 2137
spec 10848 5 10849
spec 10844 1 10850
subst 10842 5214 5461 10851 10839
subst 10834 5214 17 10841 10852
mp 10831 10832 10853
intro 10854
mp 7781 2137 10855
intro 10856
gen 10857
mp 271 2137 10858
intro 10859
dne 10860
mp 3078 2137 10861
intro 10862
gen 10863
mp 271 2137 10864
intro 10865
dne 10866
intro 10867
intro 10868
gen 10869
gen 10870
gen 10871
mp 1159 10830 10872
intro 10873
spec 107 845 2137
mp 1135 2137 10875
mp 1115 2137 2137
spec 196 1 2137
= 184 845
imp 10879 89
all 10880
imp 10881 89
imp 1120 201
imp 10882 10883
spec 4525 845 4526
spec 10884 1 10885
mp 1139 10886 2137
mp 1120 10887 2137
mp 195 10878 10888
intro 10889
dne 10890
intro 10891
intro 10892
gen 10893
mp 1142 10877 10894
intro 10895
mp 1145 10876 10896
intro 10897
intro 10898
gen 10899
mp 1150 10874 10900
intro 10901
= 8 845
imp 10903 89
all 10904
imp 10905 89
spec 228 845 8409
spec 281 845 5639
mp 1125 10908 2137
mp 10906 10907 10909
mp 1120 10910 2137
subst 1205 1 845 10911 3233
subst 1170 845 1 10912 2137
intro 10913
intro 10914
gen 10915
intro 10916
gen 10917
mp 1131 10902 10918
intro 10919
imp 729 446
imp 1097 10921
all 10922
all 10923
imp 729 10924
all 10925
imp 294 10926
all 10927
imp 558 446
imp 541 10929
all 10930
all 10931
imp 1068 10932
spec 10927 5 2137
mp 5531 10934 5553
spec 10933 1 10935
mp 1041 10936 2137
intro 10937
* 3749 549
s 10939
= 7 10940
imp 10941 89
all 10942
imp 10943 89
* 1 10940
+ 10945 5
= 720 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10944 10951
imp 10952 89
= 184 591
imp 10954 89
all 10955
imp 10956 89
imp 10957 10921
all 10958
all 10959
imp 10953 10960
all 10961
imp 453 10962
imp 10927 10963
all 10964
= 2 17
imp 10966 89
all 10967
imp 10968 89
= 7 848
imp 10970 89
all 10971
imp 10972 89
+ 853 5
= 549 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10973 10979
imp 10980 89
= 184 0
imp 10982 89
all 10983
imp 10984 89
imp 10985 10929
all 10986
all 10987
imp 10981 10988
all 10989
imp 10969 10990
ind 10927
imp 112 4522
imp 2393 10993
spec 8943 0 8944
spec 10994 5 10995
mp 10985 10996 2137
spec 112 5 2137
mp 10969 10997 10998
mp 9589 9590 10999
intro 11000
dne 11001
intro 11002
intro 11003
gen 11004
gen 11005
intro 11006
gen 11007
intro 11008
mp 10991 10992 11009
* 593 903
s 11011
= 7 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 5
= 949 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
imp 11025 89
all 11026
* 183 949
s 11028
= 7 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 5
= 956 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
= 2487 348
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 337 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
all 11055
spec 365 896 2137
spec 11056 720 11057
spec 11045 127 11058
imp 2336 89
all 11060
spec 3949 142 3962
= 127 394
imp 11063 89
* 2718 949
s 11065
= 2244 11066
imp 11067 89
all 11068
imp 11069 89
* 1 11066
+ 11071 394
= 956 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11070 11077
imp 11078 89
= 1071 11066
imp 11080 89
all 11081
imp 11082 89
+ 11071 1069
= 956 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11083 11089
imp 11090 89
* 2810 956
s 11092
= 4280 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 929
= 2487 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
= 7 11093
imp 11107 89
all 11108
imp 11109 89
+ 11098 5
= 2487 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11110 11116
imp 11117 89
imp 11118 4305
imp 11106 11119
s 2653
* 11121 2487
s 11122
= 184 11123
imp 11124 89
all 11125
imp 11126 89
* 1 11123
+ 11128 17
= 2500 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
= 7 11123
imp 11137 89
all 11138
imp 11139 89
+ 11128 5
= 2500 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11148 119
imp 11136 11149
all 11150
spec 2925 593 2947
spec 11151 64 11152
spec 11120 142 11153
* 2282 949
s 11155
= 184 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 17
= 956 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
= 2283 720
imp 11170 89
all 11171
imp 11172 89
= 2692 896
imp 11174 89
all 11175
imp 11176 89
* 2613 956
s 11178
= 695 11179
imp 11180 89
all 11181
imp 11182 89
* 1 11179
+ 11184 127
= 2487 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
* 2613 903
s 11193
= 7 11194
imp 11195 89
all 11196
imp 11197 89
* 1 11194
+ 11199 5
= 949 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11198 11205
imp 11206 89
= 4398 11093
imp 11208 89
all 11209
imp 11210 89
+ 11098 3646
= 2487 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11211 11217
imp 11218 89
imp 11207 11219
imp 11192 11220
imp 11177 11221
= 4094 903
imp 11223 89
all 11224
imp 11225 89
* 2653 2487
s 11227
= 184 11228
imp 11229 89
all 11230
imp 11231 89
* 1 11228
+ 11233 17
= 2500 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11232 11239
imp 11240 89
* 2653 949
s 11242
= 7 11243
imp 11244 89
all 11245
imp 11246 89
* 1 11243
+ 11248 5
= 956 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11247 11254
imp 11255 89
= 1071 11123
imp 11257 89
all 11258
imp 11259 89
+ 11128 1069
= 2500 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11260 11266
imp 11267 89
imp 11256 11268
imp 11241 11269
imp 11226 11270
all 11271
= 695 949
imp 11273 89
all 11274
imp 11275 89
* 313 956
s 11277
= 7 11278
imp 11279 89
all 11280
imp 11281 89
* 1 11278
+ 11283 5
= 2487 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11282 11289
imp 11290 89
= 1071 2852
imp 11292 89
all 11293
imp 11294 89
+ 2857 1069
= 2643 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 11295 11301
imp 11302 89
imp 11291 11303
imp 2652 11304
imp 11276 11305
all 11306
all 11307
spec 11308 394 2137
spec 11272 5 11309
spec 11222 1 11310
mp 11173 11311 2137
mp 11169 11312 2137
mp 2336 11313 2137
mp 11091 11154 11314
mp 11079 11315 2137
* 591 896
s 11317
= 695 11318
imp 11319 89
all 11320
imp 11321 89
* 1 11318
+ 11323 127
= 903 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11322 11329
imp 11330 89
= 592 542
imp 11332 89
all 11333
imp 11334 89
= 2244 549
imp 11336 89
all 11337
imp 11338 89
imp 11025 446
imp 11339 11340
= 184 720
imp 11342 89
all 11343
imp 11344 89
imp 11042 527
imp 11345 11346
all 11347
= 7 11179
imp 11349 89
all 11350
imp 11351 89
+ 11184 5
= 2487 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11352 11358
imp 11359 89
imp 2496 446
imp 4606 11361
all 11362
all 11363
imp 11360 11364
= 4136 720
imp 11366 89
all 11367
imp 11368 89
= 4136 2282
imp 11370 89
all 11371
imp 11372 89
= 7527 2613
imp 11374 89
all 11375
imp 11376 89
= 7527 5
imp 11378 89
all 11379
imp 11380 89
imp 2700 11381
imp 11377 11382
= 7582 17
imp 11384 89
all 11385
imp 11386 89
= 7582 5
imp 11388 89
all 11389
imp 11390 89
imp 123 11391
imp 11387 11392
all 11393
spec 140 394 2137
spec 11394 593 11395
spec 11383 549 11396
spec 117 394 2137
mp 11373 11397 11398
mp 11173 11399 2137
mp 11369 2137 11400
spec 11365 5 11401
mp 11169 11402 2137
spec 11348 127 11403
spec 11341 17 11404
= 143 542
imp 11406 89
all 11407
imp 11408 89
spec 2747 394 2748
= 592 2282
imp 11411 89
all 11412
imp 11413 89
spec 2754 394 2755
mp 11414 11415 2137
mp 11409 11410 11416
mp 11064 11417 2137
mp 11335 11405 11418
mp 11331 11419 2137
mp 272 4795 11420
subst 3052 59 64 4764 11421
subst 3052 64 142 11316 11422
mp 1769 2137 11423
intro 11424
= 695 2323
imp 11426 89
all 11427
imp 11428 89
+ 2328 127
= 903 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
= 592 11194
imp 11438 89
all 11439
imp 11440 89
+ 11199 142
= 949 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
imp 11207 2904
imp 11449 11450
= 184 11243
imp 11452 89
all 11453
imp 11454 89
+ 11248 17
= 956 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11256 119
imp 11463 11464
all 11465
= 184 11278
imp 11467 89
all 11468
imp 11469 89
+ 11283 17
= 2487 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11470 11476
imp 11477 89
imp 11291 119
imp 11478 11479
all 11480
all 11481
= 2500 492
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 490 11487
imp 11488 89
= 2500 647
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 646 11494
imp 11495 89
imp 11496 119
imp 11489 11497
all 11498
all 11499
all 11500
spec 660 896 2137
spec 11501 720 11502
spec 11482 394 11503
spec 11466 17 11504
spec 11451 1 11505
= 592 4096
imp 11507 89
all 11508
imp 11509 89
+ 4101 142
= 949 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
subst 11518 127 394 2137 2137
mp 11437 11506 11519
mp 2336 11520 2137
subst 1501 17 1 11521 2970
= 64 64
= 59 1069
imp 11524 89
spec 11525 5 2137
mp 11523 11526 4497
intro 11527
subst 944 64 142 11316 11528
subst 1777 1 17 11522 11529
mp 1769 2137 11530
intro 11531
mp 11064 11425 11532
intro 11533
dne 11534
mp 1769 2137 11535
intro 11536
gen 11537
mp 11061 11062 11538
intro 11539
dne 11540
mp 1999 2137 11541
intro 11542
gen 11543
mp 11027 11059 11544
intro 11545
dne 11546
intro 11547
intro 11548
gen 11549
gen 11550
intro 11551
gen 11552
intro 11553
intro 11554
gen 11555
mp 10965 11010 11556
mp 10928 10938 11557
intro 11558
intro 11559
intro 11560
gen 11561
gen 11562
gen 11563
gen 11564
gen 11565
gen 11566
mp 1110 10920 11567
intro 11568
imp 927 119
imp 912 11570
all 11571
all 11572
imp 393 11573
all 11574
= 695 2265
imp 11576 89
all 11577
imp 11578 89
+ 2270 127
= 720 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11579 11585
imp 11586 89
* 591 394
s 11588
= 7 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 5
= 542 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
imp 11602 768
imp 11587 11603
= 184 2304
imp 11605 89
all 11606
imp 11607 89
+ 2309 17
= 896 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11608 11614
imp 11615 89
* 593 542
s 11617
= 7 11618
imp 11619 89
all 11620
imp 11621 89
* 1 11618
+ 11623 5
= 549 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11622 11629
imp 11630 89
imp 11631 119
imp 11616 11632
all 11633
spec 11574 17 2137
mp 3741 11635 3743
spec 11634 5 11636
spec 11604 1 11637
mp 891 11638 2137
mp 654 11639 2137
intro 11640
= 184 1888
imp 11642 89
all 11643
imp 11644 89
+ 1893 17
= 903 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11645 11651
imp 11652 89
* 1072 549
s 11654
= 7 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 5
= 720 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
imp 11668 119
imp 11653 11669
all 11670
all 11671
imp 786 11672
imp 11574 11673
all 11674
imp 10981 119
imp 3837 11676
all 11677
all 11678
imp 2425 11679
ind 11574
= 184 3777
imp 11682 89
all 11683
imp 11684 89
+ 3782 17
= 720 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 3790 119
imp 11693 11694
all 3851
imp 3929 119
imp 912 11697
all 11698
all 11699
= 949 492
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 490 11705
imp 11706 89
= 949 647
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 646 11712
imp 11713 89
imp 11714 119
imp 11707 11715
all 11716
all 11717
all 11718
spec 660 542 2137
spec 11719 394 11720
spec 11700 0 11721
spec 11696 1 11722
spec 11695 51 11723
mp 10981 11724 2137
mp 861 11725 2137
subst 1205 1 51 11726 3233
= 846 3824
imp 11728 89
all 11729
imp 11730 89
+ 3829 51
= 896 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
= 695 2395
imp 11740 89
all 11741
imp 11742 89
+ 2400 127
= 903 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 11743 11749
imp 11750 89
imp 2408 768
imp 11751 11752
* 51 903
s 11754
= 184 11755
imp 11756 89
all 11757
imp 11758 89
* 1 11755
+ 11760 17
= 949 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11759 11766
imp 11767 89
= 7 11755
imp 11769 89
all 11770
imp 11771 89
+ 11760 5
= 949 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11772 11778
imp 11779 89
imp 11780 119
imp 11768 11781
all 11782
= 184 4454
imp 11784 89
all 11785
imp 11786 89
+ 4459 17
= 956 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11787 11793
imp 11794 89
imp 4467 119
imp 11795 11796
all 11797
all 11798
= 2487 492
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 490 11804
imp 11805 89
= 2487 647
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 646 11811
imp 11812 89
imp 11813 119
imp 11806 11814
all 11815
all 11816
all 11817
spec 660 720 2137
spec 11818 549 11819
spec 11799 0 11820
spec 11783 5 11821
spec 11753 51 11822
mp 3837 11823 2137
mp 11739 11824 2137
subst 768 51 1 11727 11825
intro 11826
intro 11827
gen 11828
gen 11829
intro 11830
mp 11680 11681 11831
imp 2235 89
all 11833
spec 11045 17 11058
imp 4396 89
all 11836
spec 3949 127 3962
= 947 2829
imp 11839 89
all 11840
imp 11841 89
+ 2834 945
= 2500 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
* 2810 949
s 11851
= 7 11852
imp 11853 89
all 11854
imp 11855 89
* 1 11852
+ 11857 5
= 956 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11856 11863
imp 11864 89
imp 11865 89
imp 11850 11866
imp 11867 89
imp 11868 89
imp 944 11869
imp 11870 89
imp 11871 89
imp 941 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
= 184 2465
imp 11880 89
all 11881
imp 11882 89
+ 2470 17
= 956 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11883 11889
imp 11890 89
= 695 2577
imp 11892 89
all 11893
imp 11894 89
+ 2582 127
= 2487 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
s 1787
+ 11904 1
* 11121 2500
s 11906
= 11905 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 1787
= 2643 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
* 11121 956
s 11921
= 7 11922
imp 11923 89
all 11924
imp 11925 89
* 1 11922
+ 11927 5
= 2487 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11926 11933
imp 11934 89
imp 11935 89
imp 11920 11936
imp 11937 89
imp 11938 89
imp 944 11939
imp 11940 89
imp 11941 89
imp 941 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 4432 11950
imp 11903 11951
imp 4417 11952
= 2692 903
imp 11954 89
all 11955
imp 11956 89
* 2613 949
s 11958
= 7 11959
imp 11960 89
all 11961
imp 11962 89
* 1 11959
+ 11964 5
= 956 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11963 11970
imp 11971 89
s 896
s 11973
* 11974 2643
s 11975
= 947 11976
imp 11977 89
all 11978
imp 11979 89
* 1 11976
+ 11981 945
= 2926 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11980 11987
imp 11988 89
* 11974 2487
s 11990
= 7 11991
imp 11992 89
all 11993
imp 11994 89
* 1 11991
+ 11996 5
= 2500 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11995 12002
imp 12003 89
imp 12004 89
imp 11989 12005
imp 12006 89
imp 12007 89
imp 944 12008
imp 12009 89
imp 12010 89
imp 941 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 11972 12019
imp 2827 12020
imp 11957 12021
all 12022
* 948 2926
s 12024
= 947 12025
imp 12026 89
all 12027
imp 12028 89
v n17
* 1 12025
+ 12031 945
= 12030 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12029 12037
imp 12038 89
* 948 2500
s 12040
= 7 12041
imp 12042 89
all 12043
imp 12044 89
* 1 12041
+ 12046 5
= 2643 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12045 12052
imp 12053 89
imp 12054 89
imp 12039 12055
imp 12056 89
imp 12057 89
imp 944 12058
imp 12059 89
imp 12060 89
imp 941 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 11291 12069
imp 2652 12070
imp 11276 12071
all 12072
all 12073
spec 12074 142 2137
spec 12023 5 12075
spec 11953 1 12076
mp 4381 12077 2137
mp 11891 12078 2137
mp 4396 12079 2137
= 142 127
= 394 142
= 945 1
= 929 1
= 2244 11852
imp 12085 89
all 12086
imp 12087 89
+ 11857 394
= 956 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12088 12094
imp 12095 89
= 184 11922
imp 12097 89
all 12098
imp 12099 89
+ 11927 17
= 2487 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
imp 11935 119
imp 12108 12109
= 184 11991
imp 12111 89
all 12112
imp 12113 89
+ 11996 17
= 2500 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
imp 12004 119
imp 12122 12123
all 12124
spec 2925 2282 2947
spec 12125 1 12126
spec 12110 142 12127
mp 11865 12128 2137
mp 12096 12129 2137
spec 3093 1 3094
spec 841 17 12131
mp 944 12132 2137
mp 941 12133 2137
subst 12084 1 142 12130 12134
= 70 929
= 695 11959
imp 12137 89
all 12138
imp 12139 89
+ 11964 127
= 956 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12140 12146
imp 12147 89
= 592 2615
imp 12149 89
all 12150
imp 12151 89
+ 2620 142
= 2500 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 12152 12158
imp 12159 89
= 2244 2655
imp 12161 89
all 12162
imp 12163 89
+ 2660 394
= 2643 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12164 12170
imp 12171 89
* 2653 956
s 12173
= 7 12174
imp 12175 89
all 12176
imp 12177 89
* 1 12174
+ 12179 5
= 2487 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12178 12185
imp 12186 89
imp 12187 2744
imp 12172 12188
* 11973 2643
s 12190
= 184 12191
imp 12192 89
all 12193
imp 12194 89
* 1 12191
+ 12196 17
= 2926 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12195 12202
imp 12203 89
* 11973 2487
s 12205
= 7 12206
imp 12207 89
all 12208
imp 12209 89
* 1 12206
+ 12211 5
= 2500 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12210 12217
imp 12218 89
imp 12219 119
imp 12204 12220
all 12221
= 7527 903
imp 12223 89
all 12224
imp 12225 89
= 7582 2653
imp 12227 89
all 12228
imp 12229 89
= 4094 5
imp 12231 89
all 12232
imp 12233 89
imp 12234 11391
imp 12230 12235
+ 896 1
= 12237 17
imp 12238 89
all 12239
imp 12240 89
= 12237 5
imp 12242 89
all 12243
imp 12244 89
imp 123 12245
imp 12241 12246
all 12247
spec 140 542 2137
spec 12248 2282 12249
spec 12236 896 12250
spec 117 542 2137
mp 11377 12251 12252
mp 11957 12253 2137
mp 12226 2137 12254
spec 12222 127 12255
spec 12189 17 12256
mp 12160 12257 2137
mp 12148 12258 2137
refl 127
law 12260
subst 3462 127 17 12259 12261
subst 12136 17 127 12262 5283
subst 12083 1069 142 12135 12263
= 2283 2829
imp 12265 89
all 12266
imp 12267 89
+ 2834 542
= 2500 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12268 12274
imp 12275 89
= 2692 11907
imp 12277 89
all 12278
imp 12279 89
+ 11912 549
= 2643 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12280 12286
imp 12287 89
= 7 11907
imp 12289 89
all 12290
imp 12291 89
+ 11912 5
= 2643 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 12292 12298
imp 12299 89
imp 12300 4590
imp 12288 12301
= 184 11976
imp 12303 89
all 12304
imp 12305 89
+ 11981 17
= 2926 12307
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 12306 12312
imp 12313 89
= 7 11976
imp 12315 89
all 12316
imp 12317 89
+ 11981 5
= 2926 12319
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12318 12324
imp 12325 89
imp 12326 119
imp 12314 12327
all 12328
* 313 2926
s 12330
= 184 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 17
= 12030 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
= 7 12331
imp 12345 89
all 12346
imp 12347 89
+ 12336 5
= 12030 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 119
imp 12344 12357
all 12358
all 12359
v n18
= 12361 492
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 490 12366
imp 12367 89
= 12361 647
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 646 12373
imp 12374 89
imp 12375 119
imp 12368 12376
all 12377
all 12378
all 12379
spec 660 2487 2137
spec 12380 956 12381
spec 12360 2282 12382
spec 12329 394 12383
spec 12302 3646 12384
mp 12276 12385 2137
mp 11850 12386 2137
subst 4590 3646 142 12264 12387
intro 12388
mp 11865 2137 2137
intro 12390
intro 12391
mp 11867 2137 12392
intro 12393
dne 12394
mp 11865 12389 12395
intro 12396
mp 11850 2137 2137
intro 12398
intro 12399
mp 11867 2137 12400
intro 12401
dne 12402
mp 11850 12397 12403
intro 12404
mp 11868 2137 2137
intro 12406
intro 12407
mp 11870 2137 12408
intro 12409
dne 12410
mp 11868 12405 12411
intro 12412
mp 944 2137 2137
intro 12414
intro 12415
mp 11870 2137 12416
intro 12417
dne 12418
mp 944 12413 12419
intro 12420
mp 11871 2137 2137
intro 12422
intro 12423
mp 11873 2137 12424
intro 12425
dne 12426
mp 11871 12421 12427
intro 12428
mp 941 2137 2137
intro 12430
intro 12431
mp 11873 2137 12432
intro 12433
dne 12434
mp 941 12429 12435
intro 12436
mp 11874 12437 2137
mp 12082 2137 12438
intro 12439
gen 12440
mp 11876 2137 12441
intro 12442
dne 12443
mp 12081 2137 12444
intro 12445
gen 12446
mp 11879 12080 12447
intro 12448
dne 12449
mp 3633 2137 12450
intro 12451
gen 12452
mp 11837 11838 12453
intro 12454
dne 12455
mp 37 2137 12456
intro 12457
gen 12458
mp 11834 11835 12459
intro 12460
dne 12461
intro 12462
intro 12463
gen 12464
gen 12465
intro 12466
intro 12467
gen 12468
mp 11675 11832 12469
mp 11575 11641 12470
intro 12471
intro 12472
intro 12473
intro 12474
intro 12475
gen 12476
gen 12477
gen 12478
gen 12479
gen 12480
gen 12481
gen 12482
mp 1013 11569 12483
intro 12484
= 161 1
= 161 1620
= 762 127
imp 12488 89
imp 760 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 389 12494
imp 12495 89
imp 3079 12496
imp 12497 89
= 162 127
imp 12499 89
imp 760 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 389 12505
imp 12506 89
imp 6032 12507
imp 12508 89
imp 3511 780
= 9920 142
imp 12511 89
imp 2201 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 2389 12517
imp 12518 89
imp 12510 12519
imp 12520 89
imp 3511 206
imp 2201 7924
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 2389 12527
imp 12528 89
imp 12522 12529
imp 12530 89
imp 12531 768
imp 12521 12532
imp 5223 781
= 7935 394
imp 12535 89
imp 6203 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 5720 12541
imp 12542 89
imp 12534 12543
imp 12544 89
imp 5223 206
= 6204 394
imp 12547 89
imp 6203 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 5720 12553
imp 12554 89
imp 12546 12555
imp 12556 89
imp 12557 119
imp 12545 12558
all 12559
= 787 542
imp 12561 89
imp 786 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 523 12567
imp 12568 89
imp 782 12569
imp 12570 89
= 800 542
imp 12572 89
imp 786 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 523 12578
imp 12579 89
imp 799 12580
imp 12581 89
imp 12582 119
imp 12571 12583
all 12584
all 12585
spec 816 17 2137
spec 12586 127 12587
spec 12560 5 12588
spec 12533 1 12589
mp 12509 12590 2137
+ 268 0
= 12592 17
imp 12593 89
imp 389 12594
imp 12595 89
imp 2201 7956
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 2389 12601
imp 12602 89
imp 3512 12603
imp 12604 89
imp 12491 12605
imp 12524 12545
all 12607
imp 3432 12571
all 12609
all 12610
spec 826 17 2137
spec 12611 127 12612
spec 12608 1 12613
spec 12606 0 12614
= 0 127
imp 12616 89
= 2 142
imp 12618 89
all 12619
imp 12620 89
spec 5657 127 5658
spec 112 127 2137
mp 12621 12622 12623
subst 206 0 127 2137 5662
mp 1713 2137 12625
intro 12626
mp 12617 12624 12627
mp 389 2137 12628
+ 761 0
= 12630 1
subst 5232 268 3099 5456 5234
+ 3099 0
add0 3099
law 12634
= 12630 9688
refl 12592
law 12637
subst 12636 268 3099 5456 12638
subst 12631 12633 3099 12635 12639
subst 12631 3099 268 12632 12640
subst 12631 268 17 2137 12641
mp 12593 12629 12642
intro 12643
mp 12596 12615 12644
mp 12498 12591 12645
subst 12487 5 1 12646 7698
subst 12486 268 17 2137 12647
mp 5308 2137 12648
intro 12649
* 0 17
= 12651 1
= 6125 1
= 6125 64
subst 3462 127 0 2137 12261
subst 12654 0 127 12655 9525
subst 12653 268 17 2137 12656
subst 9523 48 0 9522 9525
subst 12652 0 48 12658 6126
subst 12652 48 17 12657 12659
= 161 4761
subst 12661 127 0 2137 7698
subst 12486 6125 17 12660 12662
mp 5308 2137 12663
intro 12664
mp 5219 12650 12665
intro 12666
dne 12667
mp 5308 2137 12668
intro 12669
gen 12670
mp 271 2137 12671
intro 12672
dne 12673
intro 12674
intro 12675
gen 12676
gen 12677
gen 12678
mp 844 12485 12679
intro 12680
mp 782 2137 8273
spec 792 1 2137
mp 822 12683 2137
intro 12684
intro 12685
mp 795 12682 12686
intro 12687
intro 12688
gen 12689
gen 12690
gen 12691
gen 12692
mp 827 12681 12693
intro 12694
mp 523 6153 5666
mp 6040 2137 2137
intro 12697
intro 12698
mp 6042 2137 12699
intro 12700
dne 12701
mp 389 12702 12628
imp 3633 202
= 9920 542
imp 12705 89
imp 2201 12706
imp 12707 89
imp 12081 769
imp 12709 89
imp 12708 12710
imp 6184 12711
spec 6215 17 6279
spec 12712 1 12713
mp 6179 12714 2137
mp 6036 12715 2137
mp 3633 2137 2137
intro 12717
intro 12718
mp 12704 12716 12719
intro 12720
dne 12721
intro 12722
mp 6033 2137 2137
intro 12724
intro 12725
mp 6035 2137 12726
intro 12727
dne 12728
mp 6033 12723 12729
intro 12730
mp 6035 2137 4548
intro 12732
dne 12733
mp 760 12731 12734
intro 12735
mp 6036 12736 2137
mp 3633 2137 12737
intro 12738
gen 12739
mp 6038 12703 12740
intro 12741
dne 12742
intro 12743
mp 788 12744 6337
intro 12745
mp 786 12746 6345
intro 12747
mp 791 12748 2137
mp 37 2137 12749
intro 12750
gen 12751
mp 793 12696 12752
intro 12753
dne 12754
mp 119 2137 12755
intro 12756
mp 799 2137 2137
intro 12758
intro 12759
mp 810 2137 12760
intro 12761
dne 12762
mp 780 12763 2137
subst 1205 1 0 12764 3233
mp 782 2137 2137
intro 12766
intro 12767
mp 797 2137 12768
intro 12769
dne 12770
mp 780 12771 2137
subst 768 0 1 12765 12772
mp 119 2137 12773
intro 12774
mp 1760 12757 12775
intro 12776
dne 12777
intro 12778
intro 12779
gen 12780
gen 12781
gen 12782
gen 12783
mp 817 12695 12784
intro 12785
= 394 208
imp 12787 89
all 12788
spec 367 142 2137
= 246 313
imp 12791 89
all 12792
imp 12793 89
= 246 591
imp 12795 89
all 12796
imp 12797 89
imp 2433 259
imp 12798 12799
spec 3394 183 3395
spec 12800 142 12801
spec 8260 17 8261
mp 2425 12803 2451
mp 12794 12802 12804
intro 6292
intro 12806
mp 755 2137 12807
intro 12808
dne 12809
mp 750 12805 12810
mp 2389 12790 12811
= 142 17
imp 767 89
imp 12813 12814
imp 12815 89
= 592 6
imp 12817 89
all 12818
imp 12819 89
* 208 142
+ 12821 127
= 12822 542
imp 12823 89
imp 12820 12824
imp 12825 89
* 208 17
+ 12827 5
= 12828 542
imp 12829 89
imp 188 12830
imp 12831 89
= 128 394
imp 12833 89
all 12834
imp 12835 89
= 8 542
imp 12837 89
all 12838
imp 12839 89
imp 12840 4585
imp 4144 12841
spec 229 142 2137
spec 12842 17 12843
* 6 127
+ 12845 17
= 12846 549
+ 58 142
= 12848 549
imp 12849 393
imp 12847 12850
imp 8938 12851
= 592 313
imp 12853 89
all 12854
imp 12855 89
* 183 5
+ 12857 127
= 12858 720
+ 8307 394
= 12860 720
imp 12861 219
imp 12859 12862
imp 12856 12863
all 12864
= 2244 591
imp 12866 89
all 12867
imp 12868 89
+ 8320 142
= 12870 896
= 617 896
imp 12872 219
imp 12871 12873
imp 12869 12874
all 12875
all 12876
= 599 903
= 602 903
imp 12879 219
imp 12878 12880
imp 597 12881
all 12882
all 12883
all 12884
= 599 949
= 602 949
imp 12887 219
imp 12886 12888
imp 597 12889
all 12890
all 12891
all 12892
all 12893
spec 611 542 2137
spec 12894 1 12895
spec 12885 5 12896
spec 12877 127 12897
spec 12865 17 12898
spec 12852 142 12899
mp 188 12900 2137
mp 12829 12901 2137
mp 12823 12902 2137
mp 9115 12844 12903
= 2244 183
imp 12905 89
all 12906
imp 12907 89
+ 1912 142
= 12909 549
+ 58 17
= 12911 549
imp 12912 12840
imp 12910 12913
imp 12908 12914
= 2283 313
imp 12916 89
all 12917
imp 12918 89
+ 12857 394
= 12920 720
+ 8307 127
= 12922 720
imp 12923 219
imp 12921 12924
imp 12919 12925
all 12926
= 2692 591
imp 12928 89
all 12929
imp 12930 89
+ 8320 542
= 12932 896
imp 12933 12873
imp 12931 12934
all 12935
all 12936
spec 12885 127 12896
spec 12937 5 12938
spec 12927 142 12939
spec 12915 17 12940
mp 12820 12941 2137
mp 12823 12942 2137
mp 12829 12943 2137
mp 12836 12904 12944
mp 12813 2137 12945
+ 12821 5
= 12822 12947
= 6911 42
imp 12949 12813
= 7036 13
imp 12951 6209
all 12952
spec 46 127 2137
spec 12953 5 12954
spec 12950 12821 12955
= 12909 1
= 549 1
= 12846 12911
refl 142
law 12960
subst 3526 142 17 12945 12961
refl 12828
law 12963
subst 12959 17 142 12962 12964
= 1 12846
subst 12966 12828 542 2137 12964
subst 12958 12828 12947 12965 12967
subst 12957 542 12947 12968 2137
mp 12948 12956 12969
mp 767 12946 12970
intro 12971
intro 12972
mp 12829 2137 2137
intro 12974
intro 12975
mp 12831 2137 12976
intro 12977
dne 12978
mp 12829 12973 12979
intro 12980
mp 188 2137 2137
intro 12982
intro 12983
mp 12831 2137 12984
intro 12985
dne 12986
mp 188 12981 12987
intro 12988
+ 3099 17
= 12990 549
imp 12991 89
imp 4522 12992
imp 12993 89
subst 12994 394 208 2137 2137
mp 12832 12989 12995
intro 12996
mp 12823 2137 2137
intro 12998
intro 12999
mp 12825 2137 13000
intro 13001
dne 13002
mp 12823 12997 13003
intro 13004
mp 12820 2137 2137
intro 13006
intro 13007
mp 12825 2137 13008
intro 13009
dne 13010
mp 12820 13005 13011
intro 13012
+ 5332 142
= 13014 549
imp 13015 89
imp 2443 13016
imp 13017 89
subst 13018 394 208 2137 2137
mp 12826 13013 13019
mp 12816 2137 13020
intro 13021
gen 13022
mp 12789 12812 13023
intro 13024
dne 13025
intro 13026
intro 13027
gen 13028
gen 13029
gen 13030
gen 13031
gen 13032
gen 13033
mp 779 12786 13034
intro 13035
imp 393 298
imp 259 13037
all 13038
+ 394 17
+ 13040 1
= 13041 5
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 13039 13046
imp 13047 89
imp 13048 89
imp 259 13049
imp 13050 89
imp 13051 89
all 13052
+ 542 127
+ 13054 1
= 13055 5
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 301 13060
imp 13061 89
imp 13062 89
imp 259 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
spec 311 128 2137
spec 13068 5 13069
* 593 5
s 13071
= 592 13072
imp 13073 89
all 13074
imp 13075 89
* 1 13072
+ 13077 142
= 17 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
imp 3688 355
imp 5762 13086
all 13087
all 13088
imp 13089 89
imp 13085 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 729 680
imp 713 13099
all 13100
all 13101
imp 13102 89
all 13103
= 8 394
imp 13105 89
all 13106
imp 13107 89
imp 13108 298
imp 259 13109
all 13110
imp 3688 680
imp 5762 13112
all 13113
all 13114
imp 13115 89
all 13116
imp 13117 89
imp 4144 13118
imp 13111 13119
imp 259 13120
imp 4020 680
imp 541 13122
all 13123
all 13124
imp 13125 89
all 13126
imp 13127 89
imp 11381 13128
imp 301 13129
imp 259 13130
all 13131
= 949 551
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 548 13137
imp 13138 89
imp 13139 680
imp 541 13140
all 13141
all 13142
imp 13143 89
all 13144
imp 13145 89
imp 11391 13146
imp 301 13147
imp 259 13148
all 13149
all 13150
spec 693 142 2137
spec 13151 127 13152
spec 13132 17 13153
spec 13121 1 13154
mp 259 13155 2137
mp 13039 13156 2137
= 2523 13040
imp 13158 89
all 13159
imp 13160 89
= 4136 13054
imp 13162 89
all 13163
imp 13164 89
imp 13059 4144
imp 13165 13166
= 7527 17
imp 13168 89
all 13169
imp 13170 89
imp 123 11381
imp 13171 13172
all 13173
spec 140 142 2137
spec 13174 7674 13175
spec 13167 1 13176
= 7674 7674
spec 13159 5 2137
refl 7674
law 13180
mp 13178 13179 13181
intro 13182
mp 13161 13177 13183
mp 13045 13184 2137
mp 2531 13157 13185
* 2282 5
s 13187
= 2244 13188
imp 13189 89
all 13190
imp 13191 89
* 1 13188
+ 13193 394
= 17 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13192 13199
imp 13200 89
imp 4020 355
imp 11345 13202
all 13203
all 13204
imp 13205 89
imp 13201 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
s 9770
= 592 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 142
= 5 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
= 142 1034
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 1032 13233
imp 13234 89
= 127 1034
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 1032 13240
imp 13241 89
imp 13235 13242
imp 5762 13243
all 13244
all 13245
imp 13246 89
imp 13228 13247
imp 13248 89
imp 13249 89
all 13250
imp 13108 446
imp 259 13252
all 13253
imp 12840 527
imp 259 13255
all 13256
* 2282 142
s 13258
= 184 13259
imp 13260 89
all 13261
imp 13262 89
* 1 13259
+ 13264 17
= 5 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13263 13270
imp 13271 89
= 394 551
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 548 13277
imp 13278 89
imp 13279 565
imp 11345 13280
all 13281
all 13282
imp 13283 89
imp 13272 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 294 13289
imp 13257 13290
imp 523 13291
imp 294 398
imp 259 13293
all 13294
= 184 414
imp 13296 89
all 13297
imp 13298 89
* 1 414
+ 13300 17
= 5 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13299 13306
imp 13307 89
= 542 722
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 719 13313
imp 13314 89
= 127 722
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 719 13320
imp 13321 89
imp 13315 13322
imp 541 13323
all 13324
all 13325
imp 13326 89
imp 13308 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 393 13332
imp 13295 13333
imp 389 13334
all 13335
spec 581 1 2137
spec 580 5 13337
spec 13336 127 13338
spec 13292 17 13339
mp 255 13340 2137
mp 13254 13341 2137
= 13055 17
imp 13343 89
all 13344
imp 13345 89
= 128 13054
imp 13347 89
all 13348
imp 13349 89
+ 549 142
= 143 13351
imp 13352 89
all 13353
imp 13354 89
+ 13351 1
= 13356 5
imp 13357 89
all 13358
imp 13359 89
imp 13360 665
imp 13355 13361
spec 2534 13040 2535
spec 13362 5 13363
+ 17 394
= 13365 13040
spec 13348 394 2137
spec 3293 394 3294
mp 13366 13367 13368
intro 13369
mp 13350 13364 13370
mp 13346 13371 2137
mp 132 13342 13372
* 2613 5
s 13374
= 2283 13375
imp 13376 89
all 13377
imp 13378 89
* 1 13375
+ 13380 542
= 17 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13379 13386
imp 13387 89
imp 3946 355
imp 4606 13389
all 13390
all 13391
imp 13392 89
imp 13388 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
spec 13399 1 2137
imp 3688 13242
imp 5762 13403
all 13404
all 13405
imp 13406 89
imp 13228 13407
imp 13408 89
spec 13209 17 2137
mp 13228 2137 2137
= 394 1061
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 1060 13416
imp 13417 89
= 142 1061
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 1060 13423
imp 13424 89
imp 13418 13425
imp 2636 13426
= 394 722
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 719 13432
imp 13433 89
imp 13315 13434
imp 4606 13435
all 13436
spec 13437 5 2137
spec 13427 1 13438
mp 5762 13439 2137
imp 3929 13418
imp 2636 13441
imp 3946 13315
imp 4606 13443
all 13444
spec 13445 5 2137
spec 13442 1 13446
mp 5762 13447 2137
mp 3688 13448 2137
mp 13235 13440 13449
intro 13450
intro 13451
gen 13452
gen 13453
mp 13406 13411 13454
intro 13455
mp 13409 13410 13456
intro 13457
mp 13211 13402 13458
intro 13459
intro 13460
mp 13246 2137 2137
intro 13462
intro 13463
mp 13248 2137 13464
intro 13465
dne 13466
mp 13246 13461 13467
intro 13468
intro 13411
intro 13470
mp 13248 2137 13471
intro 13472
dne 13473
mp 13228 13469 13474
intro 13475
mp 13249 13476 2137
mp 13401 2137 13477
intro 13478
gen 13479
mp 13251 13373 13480
intro 13481
dne 13482
mp 13214 2137 13483
intro 13484
gen 13485
mp 13104 13186 13486
intro 13487
dne 13488
intro 13489
mp 13045 2137 2137
intro 13491
intro 13492
mp 13047 2137 13493
intro 13494
dne 13495
mp 13045 13490 13496
intro 13497
mp 13039 2137 2137
intro 13499
intro 13500
mp 13047 2137 13501
intro 13502
dne 13503
mp 13039 13498 13504
intro 13505
mp 13048 2137 2137
intro 13507
intro 13508
mp 13050 2137 13509
intro 13510
dne 13511
mp 13048 13506 13512
intro 13513
mp 259 2137 2137
intro 13515
intro 13516
mp 13050 2137 13517
intro 13518
dne 13519
mp 259 13514 13520
intro 13521
mp 13051 13522 2137
mp 13098 2137 13523
intro 13524
gen 13525
mp 13053 13070 13526
intro 13527
dne 13528
gen 13529
gen 13530
gen 13531
gen 13532
mp 746 13036 13533
intro 13534
imp 729 13242
imp 1097 13536
all 13537
all 13538
imp 13539 89
all 13540
imp 13541 89
imp 294 13542
all 13543
spec 13543 5 2137
mp 5531 13545 5553
intro 13546
imp 10957 13536
all 13548
all 13549
imp 13550 89
all 13551
imp 13552 89
imp 453 13553
imp 13543 13554
all 13555
imp 10985 681
all 13557
all 13558
imp 13559 89
all 13560
imp 13561 89
imp 10969 13562
ind 13543
= 0 348
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 337 13569
imp 13570 89
imp 1041 13571
imp 10985 13572
all 13573
all 13574
spec 13560 0 2137
mp 13575 13576 11006
intro 13577
intro 13578
mp 13563 13564 13579
mp 294 2137 2137
= 184 593
imp 13582 89
all 13583
imp 13584 89
imp 3688 565
imp 13585 13586
all 13587
all 13588
imp 13589 89
all 13590
imp 13591 89
imp 1068 89
all 13593
imp 729 89
all 13595
imp 13596 89
= 896 348
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 337 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
all 13607
spec 365 394 2137
spec 13608 142 13609
spec 13597 5 13610
= 184 2282
imp 13612 89
all 13613
imp 13614 89
imp 4020 13322
imp 13615 13616
all 13617
all 13618
imp 13619 89
all 13620
imp 13621 89
= 184 11589
imp 13623 89
all 13624
imp 13625 89
+ 11594 17
= 5 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13626 13632
imp 13633 89
imp 13434 13322
imp 713 13635
all 13636
all 13637
imp 13638 89
imp 13634 13639
imp 13640 89
imp 13641 89
all 13642
imp 13108 1777
imp 259 13644
all 13645
= 184 11618
imp 13647 89
all 13648
imp 13649 89
+ 11623 17
= 5 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13650 13656
imp 13657 89
= 542 3681
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 3679 13663
imp 13664 89
= 127 3681
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 3679 13670
imp 13671 89
imp 13665 13672
imp 5762 13673
all 13674
all 13675
imp 13676 89
imp 13658 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13108 13682
imp 13646 13683
imp 2389 13684
imp 294 3029
imp 259 13686
all 13687
= 184 914
imp 13689 89
all 13690
imp 13691 89
+ 919 17
= 5 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13692 13698
imp 13699 89
= 549 4013
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 4011 13705
imp 13706 89
= 127 4013
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 4011 13712
imp 13713 89
imp 13707 13714
imp 541 13715
all 13716
all 13717
imp 13718 89
imp 13700 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 12840 13724
imp 13688 13725
imp 5720 13726
all 13727
= 720 551
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 548 13733
imp 13734 89
imp 13735 565
imp 541 13736
all 13737
all 13738
imp 13739 89
imp 537 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 294 13745
imp 530 13746
imp 523 13747
all 13748
all 13749
spec 581 5 2137
spec 13750 127 13751
spec 13728 17 13752
spec 13685 1 13753
mp 389 13754 2137
= 8 549
imp 13756 89
all 13757
imp 13758 89
imp 13759 1777
imp 259 13760
spec 13761 1 2137
mp 259 13762 2137
imp 2531 123
imp 5629 13764
spec 140 1 2137
spec 139 127 13766
spec 13765 394 13767
mp 393 13768 2137
mp 11409 13769 2137
mp 12840 13763 13770
intro 13771
intro 13772
gen 13773
mp 401 13755 13774
= 7527 142
imp 13776 89
all 13777
imp 13778 89
= 25 720
imp 13780 89
all 13781
imp 13782 89
imp 11391 123
imp 13783 13784
spec 139 542 13766
spec 13785 127 13786
= 8 720
imp 13788 89
all 13789
imp 13790 89
imp 2278 13791
= 8 896
imp 13793 89
all 13794
imp 13795 89
imp 3688 13796
all 13797
= 903 348
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 337 13803
imp 13804 89
= 8 903
imp 13806 89
all 13807
imp 13808 89
imp 13805 13809
all 13810
all 13811
spec 586 542 2137
spec 13812 394 13813
spec 13798 17 13814
spec 13792 1 13815
mp 1068 13816 2137
mp 13759 13787 13817
mp 13779 13818 2137
mp 393 13775 13819
= 184 2613
imp 13821 89
all 13822
imp 13823 89
imp 3946 13672
imp 13824 13825
all 13826
all 13827
imp 13828 89
all 13829
imp 13830 89
spec 13829 1 2137
= 5 394
imp 13833 89
= 695 549
imp 13835 89
all 13836
imp 13837 89
= 7 1043
imp 13839 89
all 13840
imp 13841 89
+ 1048 5
= 542 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13842 13848
imp 13849 89
= 142 13843
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13842 13855
imp 13856 89
imp 13850 13857
imp 13838 13858
= 394 4013
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 4011 13864
imp 13865 89
imp 13707 13866
imp 11345 13867
all 13868
spec 13869 5 2137
spec 13859 1 13870
mp 713 13871 2137
imp 3878 13850
imp 13838 13873
imp 11042 13707
imp 11345 13875
all 13876
spec 13877 5 2137
spec 13874 1 13878
mp 713 13879 2137
mp 4020 13880 2137
mp 13434 13872 13881
intro 13882
imp 769 4522
imp 136 13884
spec 225 5 2137
spec 13885 394 13886
imp 8950 136
spec 282 5 2137
spec 13888 394 13889
mp 13615 13890 2137
mp 5634 13887 13891
mp 13834 13892 2137
mp 713 13883 13893
mp 13322 2137 13894
intro 13895
= 184 3969
imp 13897 89
all 13898
imp 13899 89
+ 3974 17
= 142 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13900 13906
imp 13907 89
subst 1399 5 394 2137 4689
* 2613 720
s 13910
= 7 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 5
= 142 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
= 592 2323
imp 13925 89
all 13926
imp 13927 89
+ 2328 142
= 903 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
= 2244 11194
imp 13937 89
all 13938
imp 13939 89
+ 11199 394
= 949 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13940 13946
imp 13947 89
imp 11207 2744
imp 13948 13949
spec 11466 127 11504
spec 13950 1 13951
mp 13936 13952 2137
mp 2336 13953 2137
subst 13924 127 1 13954 2137
intro 13955
= 184 4096
imp 13957 89
all 13958
imp 13959 89
+ 4101 17
= 949 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13960 13966
imp 13967 89
subst 3554 394 5 13909 4623
subst 13968 5 394 13969 2137
mp 2336 13956 13970
subst 13908 394 5 13909 13971
mp 13322 2137 13972
intro 13973
mp 13834 13896 13974
intro 13975
dne 13976
intro 13977
intro 13978
gen 13979
gen 13980
mp 13619 13832 13981
intro 13982
intro 13983
mp 13638 2137 2137
intro 13985
intro 13986
mp 13640 2137 13987
intro 13988
dne 13989
mp 13638 13984 13990
intro 13991
mp 13634 2137 2137
intro 13993
intro 13994
mp 13640 2137 13995
intro 13996
dne 13997
mp 13634 13992 13998
intro 13999
mp 13641 14000 2137
mp 13831 2137 14001
intro 14002
gen 14003
mp 13643 13820 14004
intro 14005
dne 14006
mp 13622 2137 14007
intro 14008
gen 14009
mp 13594 13611 14010
intro 14011
dne 14012
mp 13592 2137 14013
intro 14014
gen 14015
mp 13541 13581 14016
intro 14017
dne 14018
intro 14019
imp 201 123
imp 10218 14021
spec 139 208 13766
spec 14022 17 14023
spec 117 1 2137
mp 117 14024 14025
mp 453 14026 2137
mp 294 14020 14027
intro 14028
intro 14029
gen 14030
mp 13556 13580 14031
mp 13544 13547 14032
intro 14033
intro 14034
intro 14035
gen 14036
gen 14037
gen 14038
gen 14039
mp 694 13535 14040
intro 14041
+ 500 5
= 14043 394
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 646 14048
imp 14049 89
+ 500 17
= 14051 394
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 490 14056
imp 14057 89
= 695 11589
imp 14059 89
all 14060
imp 14061 89
* 11589 1
+ 14063 127
= 14064 542
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 14062 14069
imp 14070 89
+ 14063 5
= 14072 542
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 11593 14077
imp 14078 89
imp 14079 768
imp 14071 14080
* 11618 1
+ 14082 17
= 14083 549
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 13650 14088
imp 14089 89
+ 14082 5
= 14091 549
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 11622 14096
imp 14097 89
imp 14098 119
imp 14090 14099
all 14100
= 617 720
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 616 14106
imp 14107 89
= 319 720
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 317 14113
imp 14114 89
imp 14115 119
imp 14108 14116
all 14117
all 14118
spec 636 142 2137
spec 14119 332 14120
spec 14101 5 14121
spec 14081 1 14122
imp 11602 14079
* 544 1
+ 14125 5
= 14126 549
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 548 14131
imp 14132 89
imp 558 14133
all 14134
= 720 348
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 337 14140
imp 14141 89
= 339 720
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 337 14147
imp 14148 89
imp 14142 14149
all 14150
all 14151
spec 641 142 2137
spec 14152 127 14153
spec 14135 17 14154
spec 14124 5 14155
mp 499 14156 2137
mp 14058 14123 14157
spec 14124 1 14155
mp 654 14159 2137
mp 14050 14158 14160
intro 14161
intro 14162
gen 14163
gen 14164
gen 14165
gen 14166
gen 14167
mp 661 14042 14168
intro 14169
mp 337 2137 2137
intro 14171
intro 14172
mp 354 2137 14173
intro 14174
dne 14175
mp 337 2137 14176
mp 352 2137 2137
intro 14178
intro 14179
mp 354 2137 14180
intro 14181
dne 14182
spec 14053 1 2137
* 458 5
+ 14185 17
= 14186 1
subst 3526 142 348 2137 12961
= 14186 42
= 500 491
spec 66 333 2137
spec 14190 1 14191
refl 339
law 14193
subst 14189 338 347 14192 14194
subst 14187 348 142 14188 14195
mp 340 14184 14196
intro 14197
mp 14055 2137 14198
intro 14199
gen 14200
mp 351 14183 14201
intro 14202
dne 14203
mp 343 14177 14204
intro 14205
intro 14206
gen 14207
gen 14208
gen 14209
gen 14210
mp 642 14170 14211
intro 14212
imp 603 89
all 14214
+ 598 17
= 599 14216
= 6911 3292
imp 14218 12081
spec 12953 17 12954
spec 14219 598 14220
+ 8842 142
= 14222 1
* 593 1
+ 14224 127
+ 8842 127
= 14225 14226
= 695 593
imp 14228 89
all 14229
imp 14230 89
+ 13071 127
= 14232 542
+ 14224 142
= 14234 542
imp 14235 219
imp 14233 14236
imp 11414 14237
= 2244 2613
imp 14239 89
all 14240
imp 14241 89
+ 13187 142
= 14243 549
* 2282 1
+ 14245 394
= 14246 549
imp 14247 219
imp 14244 14248
imp 14242 14249
all 14250
= 2283 2653
imp 14252 89
all 14253
imp 14254 89
+ 13374 394
= 14256 720
* 2613 1
+ 14258 17
= 14259 720
imp 14260 219
imp 14257 14261
imp 14255 14262
all 14263
all 14264
= 592 11973
imp 14266 89
all 14267
imp 14268 89
* 2653 5
+ 14270 127
= 14271 896
* 2653 1
+ 14273 17
= 14274 896
imp 14275 219
imp 14272 14276
imp 14269 14277
all 14278
all 14279
all 14280
all 12885
spec 611 394 2137
spec 14282 142 14283
spec 14281 17 14284
spec 14265 127 14285
spec 14251 1 14286
spec 14238 5 14287
mp 14231 14288 2137
mp 603 14289 2137
mp 600 14290 2137
mp 123 8444 14291
= 2244 2282
imp 14293 89
all 14294
imp 14295 89
= 14222 542
= 14225 542
imp 14298 294
imp 14297 14299
imp 14296 14300
= 2283 2613
imp 14302 89
all 14303
imp 14304 89
+ 13187 394
= 14306 549
+ 14245 142
= 14308 549
imp 14309 219
imp 14307 14310
imp 14305 14311
all 14312
= 2692 2653
imp 14314 89
all 14315
imp 14316 89
+ 13374 542
= 14318 720
imp 14319 14261
imp 14317 14320
all 14321
all 14322
spec 14281 127 14284
spec 14323 17 14324
spec 14313 5 14325
spec 14301 1 14326
mp 597 14327 2137
mp 600 14328 2137
mp 603 14329 2137
mp 219 14292 14330
subst 1399 5 1 14331 4689
subst 1205 1 5 14332 3233
refl 14216
law 14334
subst 14227 5 1 14333 14335
= 1 14232
refl 602
law 14338
subst 14337 602 394 2137 14339
subst 4590 602 14216 14336 14340
subst 14223 394 14216 14341 2137
mp 14217 14221 14342
mp 3633 2137 14343
intro 14344
gen 14345
mp 14215 2137 14346
intro 14347
dne 14348
mp 37 2137 14349
intro 14350
gen 14351
mp 620 2137 14352
intro 14353
dne 14354
intro 14355
mp 628 2137 2137
intro 14357
intro 14358
mp 630 2137 14359
intro 14360
dne 14361
mp 628 14356 14362
intro 14363
mp 317 2137 2137
intro 14365
intro 14366
mp 630 2137 14367
intro 14368
dne 14369
mp 317 14364 14370
intro 14371
mp 631 14372 2137
intro 14373
mp 621 2137 2137
intro 14375
intro 14376
mp 623 2137 14377
intro 14378
dne 14379
mp 621 14374 14380
intro 14381
intro 8347
intro 14383
mp 623 2137 14384
intro 14385
dne 14386
mp 616 14382 14387
intro 14388
mp 624 14389 2137
intro 14390
intro 14391
gen 14392
gen 14393
gen 14394
gen 14395
mp 637 14213 14396
intro 14397
s 14222
+ 14399 1
= 14400 14222
imp 14401 89
all 14402
imp 14403 89
spec 196 599 2137
+ 14232 1
= 14406 14222
imp 14407 89
all 14408
imp 14409 89
= 14400 14232
imp 14411 89
all 14412
imp 14413 89
* 2282 127
+ 14415 394
s 14416
+ 14417 1
+ 8855 142
= 14418 14419
imp 14420 89
all 14421
imp 14422 89
+ 14419 1
= 14424 5
imp 14425 89
all 14426
imp 14427 89
= 14418 5
imp 14429 89
all 14430
imp 14431 89
imp 14428 14432
imp 14423 14433
* 2613 142
+ 14435 542
s 14436
+ 14437 1
= 14438 17
imp 14439 89
all 14440
imp 14441 89
= 14438 5
imp 14443 89
all 14444
imp 14445 89
imp 123 14446
imp 14442 14447
all 14448
s 599
spec 140 14450 2137
spec 14449 602 14451
spec 14434 599 14452
+ 8842 593
+ 14454 1
= 14455 14232
imp 14456 89
all 14457
imp 14458 89
= 14400 14454
imp 14460 89
all 14461
imp 14462 89
+ 14415 2282
= 14418 14464
imp 14465 89
all 14466
imp 14467 89
+ 14464 1
= 14469 5
imp 14470 89
all 14471
imp 14472 89
imp 14473 14432
imp 14468 14474
+ 598 591
spec 14449 14476 14451
spec 14475 602 14477
+ 8842 591
+ 14479 1
= 14480 14454
imp 14481 89
all 14482
imp 14483 89
= 14400 14479
imp 14485 89
all 14486
imp 14487 89
+ 14415 593
= 14418 14489
imp 14490 89
all 14491
imp 14492 89
+ 14489 1
= 14494 5
imp 14495 89
all 14496
imp 14497 89
imp 14498 14432
imp 14493 14499
+ 598 313
spec 14449 14501 14451
spec 14500 14476 14502
= 14450 14501
= 14399 1
imp 14505 14432
spec 125 14450 2137
spec 14506 14501 14507
= 1 14479
addS 598 127
law 14510
refl 14501
law 14512
subst 14509 14501 14450 14511 14513
mp 14504 14508 14514
mp 14488 14503 14515
= 8843 8842
imp 14517 89
all 14518
imp 14519 89
+ 14415 1
= 14521 14415
imp 14522 89
all 14523
imp 14524 89
+ 14415 5
= 14494 14526
imp 14527 89
all 14528
imp 14529 89
imp 2443 14530
imp 14525 14531
+ 14435 1
= 14533 14435
imp 14534 89
all 14535
imp 14536 89
+ 14435 17
+ 14538 1
+ 14435 5
= 14539 14540
imp 14541 89
all 14542
imp 14543 89
imp 123 14544
imp 14537 14545
all 14546
* 2653 394
+ 14548 1
= 14549 127
imp 14550 89
all 14551
imp 14552 89
+ 14548 17
+ 14554 1
= 14555 150
imp 14556 89
all 14557
imp 14558 89
imp 123 14559
imp 14553 14560
all 14561
all 14562
spec 159 598 2137
spec 14563 598 14564
spec 14547 313 14565
spec 14532 591 14566
spec 107 598 2137
mp 14520 14567 14568
mp 597 14569 2137
mp 14484 14516 14570
mp 14463 14478 14571
+ 13071 1
= 14573 14232
imp 14574 89
all 14575
imp 14576 89
= 14455 13071
imp 14578 89
all 14579
imp 14580 89
= 14469 8855
imp 14582 89
all 14583
imp 14584 89
= 8856 5
imp 14586 89
all 14587
imp 14588 89
imp 14589 14473
imp 14585 14590
+ 14435 2613
+ 14592 1
= 14593 17
imp 14594 89
all 14595
imp 14596 89
= 14593 5
imp 14598 89
all 14599
imp 14600 89
imp 123 14601
imp 14597 14602
all 14603
spec 140 14476 2137
spec 14604 601 14605
spec 14591 602 14606
* 593 183
+ 14608 1
= 14609 13071
imp 14610 89
all 14611
imp 14612 89
= 14455 14608
imp 14614 89
all 14615
imp 14616 89
* 2282 313
= 14469 14618
imp 14619 89
all 14620
imp 14621 89
+ 14618 1
= 14623 5
imp 14624 89
all 14625
imp 14626 89
imp 14627 14473
imp 14622 14628
* 591 6
spec 14604 14630 14605
spec 14629 601 14631
= 14476 14630
= 14454 1
imp 14634 14473
spec 125 14476 2137
spec 14635 14630 14636
= 1 14608
mulS 591 5
law 14639
refl 14630
law 14641
subst 14638 14630 14476 14640 14642
mp 14633 14637 14643
mp 14617 14632 14644
= 14623 13187
imp 14646 89
all 14647
imp 14648 89
imp 4522 14649
imp 2685 14650
= 2692 2613
imp 14652 89
all 14653
imp 14654 89
= 10066 13374
imp 14656 89
all 14657
imp 14658 89
imp 123 14659
imp 14655 14660
all 14661
= 4094 127
imp 14663 89
all 14664
imp 14665 89
* 2653 17
+ 14667 1
= 14668 163
imp 14669 89
all 14670
imp 14671 89
imp 123 14672
imp 14666 14673
all 14674
all 14675
spec 172 591 2137
spec 14676 591 14677
spec 14662 6 14678
spec 14651 1 14679
mp 2681 14680 2707
mp 201 14681 2137
mp 14613 14645 14682
mp 14581 14607 14683
= 602 602
spec 14575 17 2137
mp 14685 14686 14339
intro 14687
mp 14577 14684 14688
mp 14459 14572 14689
mp 14414 14453 14690
= 602 599
= 14232 1
imp 14693 14428
spec 125 602 2137
spec 14694 599 14695
= 1 14222
refl 599
law 14698
subst 14697 599 394 2137 14699
subst 14693 394 599 14700 2137
mp 14692 14696 14701
mp 14410 14691 14702
mp 14404 14405 14703
intro 14704
mp 201 14705 10822
intro 14706
dne 14707
intro 14708
intro 14709
intro 14710
gen 14711
gen 14712
gen 14713
gen 14714
gen 14715
gen 14716
mp 612 14398 14717
intro 14718
mp 219 9410 8038
imp 768 136
spec 125 5 2137
spec 14721 1 14722
subst 1205 1 5 2137 3233
mp 119 14723 14724
mp 123 2137 14725
intro 14726
mp 1321 14720 14727
intro 14728
gen 14729
gen 14730
mp 590 14719 14731
intro 14732
+ 5 347
= 14734 142
spec 5627 347 2137
* 5 458
+ 17 14737
= 14738 1
spec 6059 347 6060
subst 14739 348 142 14188 14740
mp 14735 14736 14741
intro 14742
mp 5629 2137 14743
intro 14744
gen 14745
mp 351 14183 14746
intro 14747
dne 14748
intro 14749
gen 14750
gen 14751
gen 14752
gen 14753
mp 587 14733 14754
intro 14755
* 1913 1
* 11589 17
s 14758
= 14757 14759
imp 14760 89
all 14761
imp 14762 89
imp 786 14763
all 14764
imp 14765 89
all 14766
imp 219 398
imp 259 14768
all 14769
* 3716 1
* 878 17
s 14772
= 14771 14773
imp 14774 89
all 14775
imp 14776 89
imp 453 14777
all 14778
imp 14779 89
all 14780
imp 14781 89
imp 14770 14782
imp 389 14783
spec 472 17 2137
spec 14784 5 14785
mp 523 14786 2137
mp 530 14787 2137
+ 11594 127
= 5 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14062 14794
imp 14795 89
imp 729 13322
imp 713 14797
all 14798
all 14799
imp 14800 89
imp 14796 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
s 14185
* 457 394
+ 14808 17
* 14807 14809
+ 394 14810
= 14811 492
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 490 14816
imp 14817 89
* 11618 127
s 14819
* 11617 549
+ 14821 142
* 14820 14822
+ 549 14823
= 14824 551
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 548 14829
imp 14830 89
imp 558 14831
imp 541 14832
all 14833
all 14834
imp 14835 89
imp 14818 14836
imp 14837 89
s 338
* 332 142
+ 14840 5
* 14839 14841
+ 142 14842
spec 14804 14843 2137
= 25 457
imp 14845 89
all 14846
imp 14847 89
spec 8951 332 8952
= 143 457
imp 14850 89
all 14851
imp 14852 89
imp 2531 136
imp 12836 14854
all 2522
spec 140 5 2137
spec 14856 127 14857
spec 14855 332 14858
mp 5547 14859 2137
+ 862 1
= 14861 457
imp 14862 89
all 14863
imp 14864 89
= 143 862
imp 14866 89
all 14867
imp 14868 89
= 2523 1014
imp 14870 89
all 14871
imp 14872 89
+ 1014 1
= 14874 5
imp 14875 89
all 14876
imp 14877 89
imp 14878 2531
imp 14873 14879
spec 4147 3257 4148
spec 14880 332 14881
= 127 3257
spec 7908 3257 7909
= 1 862
spec 56 127 2137
refl 3257
law 14887
subst 14885 3257 127 14886 14888
mp 14883 14884 14889
mp 14869 14882 14890
= 14874 598
imp 14892 89
all 14893
imp 14894 89
imp 2531 14895
imp 12798 14896
= 246 593
imp 14898 89
all 14899
imp 14900 89
+ 3279 1
= 14902 13071
imp 14903 89
all 14904
imp 14905 89
imp 123 14906
imp 14901 14907
all 14908
= 14902 163
imp 14910 89
all 14911
imp 14912 89
imp 123 14913
imp 523 14914
all 14915
all 14916
spec 172 51 2137
spec 14917 183 14918
spec 14909 127 14919
spec 14897 127 14920
spec 250 17 2137
mp 12794 14921 14922
spec 107 127 2137
mp 9193 14923 14924
mp 14865 14891 14925
mp 14853 14860 14926
mp 14848 14849 14927
mp 490 2137 14928
* 1 14841
+ 14930 142
* 14931 333
+ 14932 5
= 14843 14933
spec 14813 14931 2137
s 500
* 14936 14809
+ 394 14937
* 1 14809
+ 14939 394
* 14940 458
+ 14941 17
= 14938 14942
s 14063
* 11588 542
+ 14945 5
* 14944 14946
+ 542 14947
* 1 14946
+ 14949 542
* 14950 11589
+ 14951 5
= 14948 14952
all 14953
s 14082
* 11617 17
+ 14956 5
* 14955 14957
+ 17 14958
* 1 14957
+ 14960 17
* 14961 11618
+ 14962 5
= 14959 14963
all 14964
all 14965
spec 485 332 2137
spec 14966 142 14967
spec 14954 5 14968
spec 14943 1 14969
mp 14934 14935 14970
intro 14971
mp 14815 14929 14972
intro 14973
mp 14818 2137 14974
= 14125 14823
imp 14976 89
all 14977
imp 14978 89
= 720 13693
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 13692 14984
imp 14985 89
* 914 1
= 14987 5
imp 14988 89
all 14989
imp 14990 89
+ 720 5
= 14992 13693
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 13692 14997
imp 14998 89
imp 14991 14999
imp 14986 15000
+ 14945 127
* 14759 15002
= 184 3990
imp 15004 89
all 15005
imp 15006 89
+ 3995 17
= 896 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15007 15013
imp 15014 89
* 3990 1
= 15016 5
imp 15017 89
all 15018
imp 15019 89
+ 896 5
= 15021 15008
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15007 15026
imp 15027 89
imp 15020 15028
imp 15015 15029
all 15030
* 898 1
= 15032 5
imp 15033 89
all 15034
imp 15035 89
+ 903 5
= 15037 905
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 902 15042
imp 15043 89
imp 15036 15044
imp 912 15045
all 15046
all 15047
+ 949 5
= 15049 492
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 490 15054
imp 15055 89
imp 504 15056
imp 11707 15057
all 15058
all 15059
all 15060
spec 518 542 2137
spec 15061 394 15062
spec 15048 5 15063
spec 15031 1 15064
spec 15001 15003 15065
mp 558 15066 2137
= 14125 14820
imp 15068 89
all 15069
imp 15070 89
* 2282 549
s 15072
* 15073 142
s 15074
= 14987 15075
imp 15076 89
all 15077
imp 15078 89
* 15075 5
= 14987 15080
imp 15081 89
all 15082
imp 15083 89
imp 15079 15084
= 15016 17
imp 15086 89
all 15087
imp 15088 89
= 15016 69
imp 15090 89
all 15091
imp 15092 89
imp 15089 15093
all 15094
spec 279 1913 2137
spec 15095 14759 15096
spec 15085 15002 15097
* 3690 1
= 15099 15075
imp 15100 89
all 15101
imp 15102 89
imp 2201 15103
spec 15104 5 2137
mp 541 15105 2137
mp 15071 15098 15106
mp 14979 15067 15107
intro 15108
intro 15109
gen 15110
gen 15111
mp 14835 14975 15112
intro 15113
mp 14838 14844 15114
intro 15115
mp 14806 2137 15116
intro 15117
gen 15118
mp 14767 14788 15119
intro 15120
dne 15121
intro 15122
intro 15123
intro 15124
gen 15125
gen 15126
gen 15127
gen 15128
mp 582 14756 15129
intro 15130
mp 490 2137 2137
intro 15132
intro 15133
mp 498 2137 15134
intro 15135
dne 15136
mp 490 2137 15137
mp 496 2137 2137
intro 15139
intro 15140
mp 498 2137 15141
intro 15142
dne 15143
+ 542 17
= 15145 14789
imp 15146 89
all 15147
imp 15148 89
= 14063 17
imp 15150 89
all 15151
+ 549 127
+ 11623 142
= 15153 15154
imp 15155 89
all 15156
imp 15157 89
* 8 11589
+ 15159 127
= 15145 15160
spec 15156 8 2137
* 18 11618
+ 15163 142
= 3292 15164
* 5 11589
+ 15166 127
refl 542
law 15168
subst 4184 542 15167 2137 15169
* 17 11618
+ 15171 142
+ 15172 1
= 15173 15164
* 11618 5
= 1 15175
refl 14063
law 15177
subst 15176 14063 17 2137 15178
subst 1501 17 14063 15179 2970
+ 15172 15175
= 15181 1
* 1 5096
* 5 5096
* 5 394
+ 15185 127
+ 15184 15186
+ 5 15187
+ 5332 15188
+ 15183 15189
+ 1 15190
= 1 15164
= 15164 1
+ 15184 15185
+ 5 15194
+ 5332 15195
+ 15183 15196
+ 1 15197
+ 15198 127
* 5 5162
* 17 5162
+ 15201 6903
+ 17 15202
+ 7045 15203
+ 15200 15204
+ 5 15205
+ 15206 142
= 15207 1
+ 15197 127
+ 1 15209
+ 15205 142
+ 5 15211
= 15212 8
= 15211 1
+ 15196 127
+ 15183 15215
+ 15204 142
+ 15200 15217
+ 15200 1
= 15218 15219
= 15217 1
+ 15195 127
+ 5332 15222
+ 15203 142
+ 7045 15224
+ 7045 1
= 15225 15226
= 15224 1
+ 15194 127
+ 5 15229
+ 15202 142
+ 17 15231
= 15232 25
+ 15202 1
+ 6903 1
+ 15201 15235
= 15234 15236
* 542 549
* 127 15238
+ 15239 5
+ 15240 1
+ 15239 8
= 15241 15242
all 15243
spec 23 15184 2137
spec 15244 15185 15245
spec 15237 127 15246
refl 15230
law 15248
subst 15233 15229 15187 15247 15249
+ 15203 1
+ 17 15234
= 15251 15252
spec 10610 15194 10611
spec 15253 127 15254
subst 15228 15230 15188 15250 15255
refl 15223
law 15257
subst 15227 15222 15188 15256 15258
+ 15204 1
+ 7045 15251
= 15260 15261
+ 7047 5
+ 15263 1
+ 7047 8
= 15264 15265
all 15266
spec 23 5332 2137
spec 15267 15195 15268
spec 15262 127 15269
subst 15221 15223 15189 15259 15270
refl 15216
law 15272
subst 15220 15215 15189 15271 15273
+ 15205 1
+ 15200 15260
= 15275 15276
* 17 15238
+ 15278 5
+ 15279 1
+ 15278 8
= 15280 15281
all 15282
spec 23 15183 2137
spec 15283 15196 15284
spec 15277 127 15285
subst 15214 15216 15190 15274 15286
refl 15210
law 15288
subst 15213 15209 15190 15287 15289
+ 15206 1
+ 5 15275
= 15291 15292
spec 23 1 2137
spec 22 15197 15294
spec 15293 127 15295
subst 15208 15210 15191 15290 15296
= 15164 6911
= 15163 1
+ 5096 394
+ 51 15300
* 13 15301
+ 5162 542
+ 51 15303
* 7742 15304
= 15305 1
+ 15183 5332
+ 1 15307
+ 15308 15195
+ 15200 7045
+ 5 15310
+ 15311 15203
= 15312 1
+ 15307 15195
+ 1 15314
+ 15310 15203
+ 5 15316
= 15317 8
+ 15310 1
+ 15200 15226
= 15319 15320
spec 15283 5332 15284
spec 15321 15195 15322
refl 15315
law 15324
subst 15318 15314 15197 15323 15325
+ 15311 1
+ 5 15319
= 15327 15328
spec 22 15307 15294
spec 15329 15195 15330
subst 15313 15315 15198 15326 15331
* 1 15301
* 5 15301
+ 15333 15334
* 5 15304
* 17 15304
+ 15336 15337
= 15338 1
+ 15308 15334
+ 15311 15337
= 15341 15327
= 15337 1
* 5 15300
+ 10292 15344
* 17 15303
+ 4869 15346
= 15347 1
+ 5 15344
+ 17 15346
= 15350 25
+ 5162 1
* 17 15352
+ 15201 70
= 15353 15354
* 127 8
+ 163 268
= 15356 15357
all 15358
spec 74 5 2137
spec 15359 5096 15360
spec 15355 394 15361
refl 15349
law 15363
subst 15351 15344 15194 15362 15364
+ 1 15346
= 15347 15366
refl 15345
law 15368
subst 15367 10292 5 9016 15369
subst 15348 15349 15195 15365 15370
* 17 246
+ 4869 70
= 15372 15373
spec 15359 51 15360
spec 15374 15300 15375
subst 15343 15345 15195 15371 15376
refl 15340
law 15378
subst 15342 15334 15195 15377 15379
+ 1 15337
= 15338 15381
= 15336 1
* 1 15300
+ 52 15384
* 5 15303
+ 10292 15386
= 15387 1
+ 1 15384
+ 5 15386
= 15390 8
* 5 15352
+ 15200 59
= 15392 15393
spec 73 5096 10303
spec 15394 394 15395
refl 15389
law 15397
subst 15391 15384 15307 15396 15398
+ 1 15386
= 15387 15400
refl 15385
law 15402
subst 15401 52 1 10296 15403
subst 15388 15389 15308 15399 15404
spec 10302 15300 10304
subst 15383 15385 15308 15405 15406
refl 15335
law 15408
subst 15382 15333 15308 15407 15409
subst 15339 15340 15309 15380 15410
* 7742 1
+ 59 70
= 15412 15413
spec 80 1 2137
spec 79 5 15415
spec 15414 15301 15416
subst 15306 15335 15309 15411 15417
subst 15306 15309 15198 15332 15418
* 13 11589
* 7742 11618
= 15421 15412
= 11618 1
+ 15300 51
+ 15303 51
= 15425 1
+ 51 394
+ 5096 15427
+ 5162 246
+ 51 15352
= 15429 15430
+ 15238 8
+ 15238 1
+ 5 15433
= 15432 15434
all 15435
spec 34 5096 2137
spec 15436 51 15437
spec 15431 394 15438
+ 394 51
+ 5096 15440
+ 542 51
+ 5162 15442
= 15443 15352
spec 7398 51 7399
refl 15441
law 15446
subst 15444 15440 15427 15445 15447
+ 15303 1
+ 5162 4136
= 15449 15450
+ 15238 5
+ 15452 1
= 15453 15432
all 15454
spec 23 5096 2137
spec 15455 394 15456
spec 15451 51 15457
subst 15426 15441 15428 15448 15458
subst 15426 15428 15301 15439 15459
s 15300
= 1 15425
+ 15300 0
s 15463
+ 15303 0
s 15465
= 15466 208
add0 15300
law 15468
refl 15464
law 15470
subst 15467 15463 15300 15469 15471
addS 15300 0
law 15473
subst 15426 15464 15461 15472 15474
refl 15424
law 15476
subst 15462 15424 15461 15475 15477
= 11618 208
= 11617 1
* 9981 394
* 15427 542
= 15482 1
+ 394 5096
spec 7398 5096 7399
+ 1014 5096
+ 847 5162
+ 1 5162
= 15487 15488
spec 56 394 2137
refl 15486
law 15491
subst 15489 1014 394 15490 15492
* 15427 1
+ 55 1588
= 15494 15495
spec 10007 142 10008
spec 15496 394 15497
subst 15483 15486 15484 15493 15498
subst 15483 15484 15300 15485 15499
= 11617 6930
= 593 1
spec 7037 51 7038
= 1 15440
= 15440 1
+ 394 0
s 15506
= 15507 208
add0 142
law 15509
refl 10019
law 15511
subst 15508 10018 142 15510 15512
addS 142 0
law 15514
subst 15505 10019 591 15513 15515
refl 10015
law 15517
subst 15504 10015 591 15516 15518
subst 15502 10015 9981 15503 15519
refl 11588
law 15521
subst 15501 591 9981 15520 15522
subst 15480 15481 15300 15500 15523
refl 11589
law 15525
subst 15479 11588 15300 15524 15526
subst 15423 15461 15424 15478 15527
subst 15423 15424 15301 15460 15528
refl 15420
law 15530
subst 15422 11589 15301 15529 15531
= 15163 11623
refl 15159
law 15534
subst 15533 8 13 7764 15535
subst 15299 15420 15302 15532 15536
subst 15299 15302 15198 15419 15537
refl 15160
law 15539
subst 15298 15159 15198 15538 15540
subst 15193 15199 15191 15297 15541
subst 15192 15160 15191 15542 15540
+ 15188 15308
+ 6903 142
+ 15201 15545
+ 17 15546
+ 15547 15311
= 15548 1
+ 5332 15187
+ 15183 15550
+ 1 15551
+ 5 15552
+ 7045 15546
+ 15200 15554
+ 5 15555
+ 17 15556
= 15557 1
+ 5 15551
+ 1 15559
+ 17 15555
+ 5 15561
= 15562 8
= 15561 1
+ 5 15550
+ 15183 15565
+ 17 15554
+ 15200 15567
= 15568 15219
+ 17 15226
+ 7045 25
= 15570 15571
spec 10595 5332 10596
spec 15572 15187 15573
refl 15566
law 15575
subst 15569 15565 15189 15574 15576
+ 17 15219
+ 15200 25
= 15578 15579
spec 10595 15183 10596
spec 15580 15550 15581
subst 15564 15566 15190 15577 15582
refl 15560
law 15584
subst 15563 15559 15190 15583 15585
spec 10595 1 10596
spec 32 15551 15587
subst 15558 15560 15191 15586 15588
+ 15187 15308
+ 5 15590
+ 15546 15311
+ 17 15592
= 15593 25
= 15592 1
+ 5332 15186
+ 15183 15596
+ 1 15597
+ 15184 15598
+ 7045 15545
+ 15200 15600
+ 5 15601
+ 15201 15602
= 15603 1
+ 15184 15597
+ 1 15605
+ 15201 15601
+ 5 15607
= 15608 8
= 15607 1
+ 15184 15596
+ 15183 15611
+ 15201 15600
+ 15200 15613
= 15614 15219
+ 15201 15226
+ 15201 1
+ 7045 15617
= 15616 15618
+ 15239 1
+ 5 15620
= 15242 15621
all 15622
spec 34 15184 2137
spec 15623 5332 15624
spec 15619 15186 15625
refl 15612
law 15627
subst 15615 15611 15550 15626 15628
+ 15201 15219
+ 15200 15617
= 15630 15631
spec 15623 15183 15624
spec 15632 15596 15633
subst 15610 15612 15551 15629 15634
refl 15606
law 15636
subst 15609 15605 15551 15635 15637
+ 15201 8
+ 5 15617
= 15639 15640
spec 15623 1 15624
spec 15641 15597 15642
subst 15604 15606 15552 15638 15643
+ 15186 15308
+ 15184 15645
+ 15545 15311
+ 15201 15647
= 15648 15617
= 15647 1
+ 5332 127
+ 15183 15651
+ 1 15652
+ 15185 15653
+ 7045 142
+ 15200 15655
+ 5 15656
+ 6903 15657
= 15658 1
+ 15185 15652
+ 1 15660
+ 6903 15656
+ 5 15662
= 15663 8
= 15662 1
+ 15185 15651
+ 15183 15666
+ 6903 15655
+ 15200 15668
= 15669 15219
+ 6903 15226
+ 7045 15235
= 15671 15672
+ 6973 8
+ 6973 1
+ 5 15675
= 15674 15676
all 15677
spec 34 15185 2137
spec 15678 5332 15679
spec 15673 127 15680
refl 15667
law 15682
subst 15670 15666 15596 15681 15683
+ 6903 15219
+ 15200 15235
= 15685 15686
spec 15678 15183 15679
spec 15687 15651 15688
subst 15665 15667 15597 15684 15689
refl 15661
law 15691
subst 15664 15660 15597 15690 15692
+ 6903 8
+ 5 15235
= 15694 15695
spec 15678 1 15679
spec 15696 15652 15697
subst 15659 15661 15598 15693 15698
+ 127 15308
+ 15185 15700
+ 142 15311
+ 6903 15702
= 15703 15235
= 15702 1
+ 127 15307
+ 1 15706
+ 142 15310
+ 5 15708
= 15709 8
= 15708 1
+ 127 5332
+ 15183 15712
+ 142 7045
+ 15200 15714
= 15715 15219
spec 6912 5332 6913
refl 15713
law 15718
subst 15716 15712 15651 15717 15719
+ 142 15219
+ 15200 143
= 15721 15722
+ 394 8
+ 5 2523
= 15724 15725
all 15726
spec 34 127 2137
spec 15727 15183 15728
spec 15723 5332 15729
subst 15711 15713 15652 15720 15730
refl 15707
law 15732
subst 15710 15706 15652 15731 15733
+ 142 8
+ 5 143
= 15735 15736
spec 15727 1 15728
spec 15737 15307 15738
subst 15705 15707 15653 15734 15739
refl 15701
law 15741
subst 15704 15700 15653 15740 15742
+ 15545 1
+ 6903 143
= 15744 15745
+ 6973 5
+ 15747 1
= 15748 15674
all 15749
spec 23 15185 2137
spec 15750 127 15751
spec 15746 15308 15752
subst 15650 15701 15654 15743 15753
subst 15650 15654 15598 15699 15754
refl 15646
law 15756
subst 15649 15645 15598 15755 15757
+ 15546 1
+ 15201 15744
= 15759 15760
spec 15244 15186 15245
spec 15761 15308 15762
subst 15595 15646 15599 15758 15763
subst 15595 15599 15552 15644 15764
refl 15591
law 15766
subst 15594 15590 15552 15765 15767
+ 15547 1
+ 17 15759
= 15769 15770
spec 10610 15187 10611
spec 15771 15308 15772
subst 15549 15591 15553 15768 15773
subst 15549 15553 15191 15589 15774
+ 15188 14063
+ 15547 15175
= 15777 15769
= 15175 1
* 15301 1
* 15304 5
= 15781 1
* 15300 1
+ 55 15783
* 15303 5
+ 9651 15785
= 15786 1
+ 1 15783
+ 5 15785
= 15789 8
= 15785 1
+ 5381 1588
* 5162 5
+ 15793 5175
= 15794 1
+ 15183 1588
+ 15200 5175
= 15797 15219
= 4063 6930
spec 66 394 2137
spec 15799 1 15800
refl 15796
law 15802
subst 15798 1588 5332 15801 15803
= 15794 8058
= 15793 1
* 142 5332
* 394 7045
= 15808 1
* 3648 394
* 15185 1
* 5 1588
= 15811 15812
spec 85 142 5450
spec 15813 394 15814
* 1620 394
* 1586 542
= 15817 6930
spec 5333 1 5334
refl 15816
law 15820
subst 15818 1620 3648 15819 15821
= 1 15817
spec 10848 1 10849
spec 5366 394 15824
subst 15823 15816 15807 15825 15821
subst 15809 15816 15810 15822 15826
subst 15809 15810 15183 15815 15827
* 394 5175
= 15829 1588
refl 5382
law 15831
subst 15830 1588 5332 15801 15832
* 5162 1
* 394 4063
= 15834 15835
spec 10848 394 10849
spec 15836 1 15837
subst 15806 5382 15807 15833 15838
subst 15806 15807 15183 15828 15839
refl 15792
law 15841
subst 15805 5381 15183 15840 15842
subst 15795 15796 15307 15804 15843
* 15303 1
+ 15834 4063
= 15845 15846
* 15452 1
* 15238 1
+ 15849 59
= 15848 15850
all 15851
spec 80 5096 2137
spec 15852 394 15853
spec 15847 1 15854
subst 15791 15792 15307 15844 15855
refl 15788
law 15857
subst 15790 15783 15307 15856 15858
+ 1 15785
= 15786 15860
refl 15784
law 15862
subst 15861 55 1 9704 15863
subst 15787 15788 15308 15859 15864
* 15304 1
+ 55 15845
= 15866 15867
spec 10007 15300 10008
spec 15868 1 15869
subst 15782 15784 15308 15865 15870
= 15175 64
subst 15872 11589 15301 15529 15178
subst 15779 15780 15308 15871 15873
refl 15776
law 15875
subst 15778 14063 15308 15874 15876
+ 1 15175
= 15181 15878
= 15172 1
= 15172 6911
= 15171 1
= 15171 70
refl 15166
law 15884
subst 15883 11589 15301 15529 15885
subst 15882 15334 15195 15377 15886
refl 15167
law 15888
subst 15881 15166 15195 15887 15889
subst 15880 15222 15188 15256 15890
+ 15167 14063
refl 15892
law 15893
subst 15879 15167 15188 15891 15894
subst 15182 15776 15544 15877 15895
subst 15182 15544 15191 15775 15896
subst 15182 15191 15160 15543 15897
subst 15174 14063 17 15180 15898
subst 15165 15167 542 15170 15899
mp 15161 15162 15900
intro 15901
mp 15158 2137 15902
intro 15903
gen 15904
mp 15152 2137 15905
intro 15906
dne 15907
mp 15149 2137 15908
intro 15909
gen 15910
mp 495 15144 15911
intro 15912
dne 15913
mp 509 15138 15914
intro 15915
intro 15916
intro 15917
gen 15918
gen 15919
gen 15920
gen 15921
gen 15922
mp 519 15131 15923
intro 15924
* 696 752
+ 127 15926
= 15927 1
* 1 3646
* 17 9033
* 1 15930
+ 17 929
+ 5 15932
+ 15931 15933
+ 5434 15934
+ 15929 15935
+ 64 15936
* 5 752
+ 15938 127
* 15939 591
+ 15940 17
= 1 15941
= 15941 1
+ 15931 15932
+ 5434 15944
+ 15929 15945
+ 64 15946
+ 15947 5
* 5 945
* 127 9079
* 5 15950
+ 127 3644
+ 15951 15952
+ 5337 15953
+ 15949 15954
+ 1069 15955
+ 15956 17
= 15957 1
+ 15946 5
+ 64 15959
+ 15955 17
+ 1069 15961
+ 1069 1
= 15962 15963
= 15961 1
+ 15945 5
+ 15929 15966
+ 15954 17
+ 15949 15968
+ 15949 1
= 15969 15970
= 15968 1
+ 15944 5
+ 5434 15973
+ 15953 17
+ 5337 15975
+ 5337 1
= 15976 15977
= 15975 1
+ 15932 5
+ 15931 15980
+ 15952 17
+ 15951 15982
+ 15951 1
= 15983 15984
= 15982 1
+ 5 929
+ 17 15987
+ 127 25
+ 17 128
= 15989 15990
all 15737
spec 34 17 2137
spec 15992 5 15993
spec 15991 929 15994
+ 929 5
+ 17 15996
+ 3644 17
+ 127 15998
= 15999 128
+ 3644 1
+ 1 3644
= 16001 16002
spec 15 929 2137
spec 16003 5 16004
refl 15997
law 16006
subst 16000 15996 15987 16005 16007
+ 15952 1
+ 127 16001
= 16009 16010
= 7803 15735
all 16012
spec 23 17 2137
spec 16013 929 16014
spec 16011 5 16015
subst 15986 15997 15988 16008 16016
subst 15986 15988 15933 15995 16017
refl 15981
law 16019
subst 15985 15980 15933 16018 16020
+ 15953 1
+ 15951 16009
= 16022 16023
* 142 9174
* 17 16025
+ 16026 5
+ 16027 1
+ 16026 8
= 16028 16029
all 16030
spec 23 15931 2137
spec 16031 15932 16032
spec 16024 5 16033
subst 15979 15981 15934 16021 16034
refl 15974
law 16036
subst 15978 15973 15934 16035 16037
+ 15954 1
+ 5337 16022
= 16039 16040
* 17 5096
+ 16042 5
+ 16043 1
+ 16042 8
= 16044 16045
all 16046
spec 23 5434 2137
spec 16047 15944 16048
spec 16041 5 16049
subst 15972 15974 15935 16038 16050
refl 15967
law 16052
subst 15971 15966 15935 16051 16053
+ 15955 1
+ 15949 16039
= 16055 16056
* 17 5012
+ 16058 5
+ 16059 1
+ 16058 8
= 16060 16061
all 16062
spec 23 15929 2137
spec 16063 15945 16064
spec 16057 5 16065
subst 15965 15967 15936 16054 16066
refl 15960
law 16068
subst 15964 15959 15936 16067 16069
+ 15956 1
+ 1069 16055
= 16071 16072
+ 15996 1
+ 929 8
= 16074 16075
all 16076
spec 23 64 2137
spec 16077 15946 16078
spec 16073 5 16079
subst 15958 15960 15937 16070 16080
= 15941 42
= 15940 1
+ 5434 17
+ 64 16084
* 16085 9979
+ 5337 127
+ 1069 16087
* 16088 9981
= 16089 1
+ 64 15929
+ 16091 15945
+ 1069 15949
+ 16093 1
+ 1069 15970
= 16094 16095
spec 16077 15929 16078
spec 16096 15945 16097
* 64 9979
* 16084 9979
+ 16099 16100
* 1069 9981
* 16087 9981
+ 16102 16103
= 16104 1
+ 16091 16100
+ 16093 16103
= 16107 16094
= 16103 1
+ 5434 15931
+ 16110 15932
+ 5337 15951
+ 16112 1
+ 5337 15984
= 16113 16114
spec 16047 15931 16048
spec 16115 15932 16116
* 5434 9979
* 17 9979
+ 16118 16119
* 5337 9981
* 127 9981
+ 16121 16122
= 16123 1
+ 16110 16119
+ 16112 16122
= 16126 16113
= 16122 1
+ 4869 929
* 127 51
+ 16130 3644
= 16131 16002
refl 16129
law 16133
subst 16132 4869 17 4870 16134
* 127 246
+ 16130 268
= 16136 16137
* 142 8
+ 761 1620
= 16139 16140
all 16141
spec 74 17 2137
spec 16142 51 16143
spec 16138 127 16144
subst 16128 16129 15932 16135 16145
refl 16125
law 16147
subst 16127 16119 15932 16146 16148
+ 1 16122
= 16123 16150
= 16121 1
* 5434 51
* 5434 127
+ 16153 16154
* 5337 51
* 5337 142
+ 16156 16157
= 16158 1
+ 5434 16154
+ 5337 16157
= 16161 15977
= 16157 1
* 929 127
* 1 16164
* 3644 142
* 5 16166
= 16167 59
spec 5502 127 5503
refl 16165
law 16170
subst 16168 16164 15930 16169 16171
* 5337 1
* 5 5500
= 16173 16174
spec 85 929 5450
spec 16175 127 16176
subst 16163 16165 15931 16172 16177
refl 16160
law 16179
subst 16162 16154 15931 16178 16180
+ 1 16157
= 16158 16182
spec 53 5434 2137
refl 16155
law 16185
subst 16183 16153 5434 16184 16186
subst 16159 16160 16110 16181 16187
* 5337 246
+ 16156 16173
= 16189 16190
* 16042 8
* 16042 5
* 16042 1
+ 16193 16194
= 16192 16195
all 16196
spec 74 5434 2137
spec 16197 51 16198
spec 16191 127 16199
subst 16152 16155 16110 16188 16200
refl 16120
law 16202
subst 16151 16118 16110 16201 16203
subst 16124 16125 16111 16149 16204
* 16087 1
+ 16173 268
= 16206 16207
* 16043 1
+ 16194 59
= 16209 16210
all 16211
spec 80 5434 2137
spec 16212 17 16213
spec 16208 9979 16214
subst 16109 16120 16111 16205 16215
subst 16109 16111 15945 16117 16216
refl 16106
law 16218
subst 16108 16100 15945 16217 16219
+ 1 16103
= 16104 16221
= 16102 1
* 64 51
* 64 127
+ 16224 16225
* 1069 51
* 1069 142
+ 16227 16228
= 16229 1
+ 64 16225
+ 1069 16228
= 16232 15963
* 1069 1
* 5 70
= 16234 16235
spec 85 5 5450
spec 16236 127 16237
refl 16231
law 16239
subst 16233 16225 15929 16238 16240
+ 1 16228
= 16229 16242
spec 53 64 2137
refl 16226
law 16245
subst 16243 16224 64 16244 16246
subst 16230 16231 16091 16241 16247
* 1069 246
+ 16227 16234
= 16249 16250
* 929 8
* 929 5
+ 16253 5472
= 16252 16254
all 16255
spec 74 64 2137
spec 16256 51 16257
spec 16251 127 16258
subst 16223 16226 16091 16248 16259
refl 16101
law 16261
subst 16222 16099 16091 16260 16262
subst 16105 16106 16092 16220 16263
* 16088 1
+ 16234 16206
= 16265 16266
* 15996 1
+ 5472 59
= 16268 16269
all 16270
spec 80 64 2137
spec 16271 16084 16272
spec 16267 9979 16273
subst 16090 16101 16092 16264 16274
subst 16090 16092 15947 16098 16275
* 16085 313
* 16088 591
= 16278 16265
refl 16277
law 16280
subst 16279 313 9979 10030 16281
* 1 591
= 15940 16283
= 15939 1
+ 64 5434
+ 16286 17
+ 1069 5337
+ 16288 1
+ 1069 15977
= 16289 16290
spec 16077 5434 16078
spec 16291 17 16292
= 15939 3292
= 15938 1
* 1 15987
* 5 25
+ 1069 59
= 16297 16298
spec 73 5 10303
spec 16299 929 16300
= 15938 59
= 752 1
= 752 42
refl 475
law 16305
subst 16304 378 929 3654 16306
subst 16303 15996 15987 16005 16307
refl 478
law 16309
subst 16302 475 15987 16308 16310
subst 16295 16296 16286 16301 16311
refl 479
law 16313
subst 16294 478 16286 16312 16314
subst 16285 16287 16085 16293 16315
refl 480
law 16317
subst 16284 479 16085 16316 16318
subst 16083 16277 16086 16282 16319
subst 16083 16086 15947 16276 16320
refl 481
law 16322
subst 16082 480 15947 16321 16323
subst 15943 15948 15937 16081 16324
subst 15942 481 15937 16325 16323
+ 15931 15987
+ 5434 16327
+ 15929 16328
+ 64 16329
+ 17 16330
+ 17 3644
+ 15951 16332
+ 5337 16333
+ 15949 16334
+ 1069 16335
+ 127 16336
= 16337 1
+ 17 16329
+ 64 16339
+ 127 16335
+ 1069 16341
= 16342 15963
= 16341 1
+ 17 16328
+ 15929 16345
+ 127 16334
+ 15949 16347
= 16348 15970
= 16347 1
+ 17 16327
+ 5434 16351
+ 127 16333
+ 5337 16353
= 16354 15977
= 16353 1
+ 15931 15988
+ 127 16332
+ 15951 16358
= 16359 15984
refl 16357
law 16361
subst 16360 15988 15933 15995 16362
+ 127 15984
+ 15951 128
= 16364 16365
spec 15992 15931 15993
spec 16366 15987 16367
subst 16356 16357 15934 16363 16368
refl 16352
law 16370
subst 16355 16351 15934 16369 16371
+ 127 15977
+ 5337 128
= 16373 16374
spec 15992 5434 15993
spec 16375 16327 16376
subst 16350 16352 15935 16372 16377
refl 16346
law 16379
subst 16349 16345 15935 16378 16380
+ 127 15970
+ 15949 128
= 16382 16383
spec 15992 15929 15993
spec 16384 16328 16385
subst 16344 16346 15936 16381 16386
refl 16340
law 16388
subst 16343 16339 15936 16387 16389
+ 127 15963
+ 1069 128
= 16391 16392
spec 15992 64 15993
spec 16393 16329 16394
subst 16338 16340 15937 16390 16395
= 15927 128
= 15926 1
+ 1 3099
+ 51 16399
* 16400 15987
+ 5 5054
+ 51 16402
* 16403 16332
= 16404 1
+ 15929 16110
+ 64 16406
+ 15987 16407
+ 15949 16112
+ 1069 16409
+ 16332 16410
= 16411 1
+ 15931 929
+ 5434 16413
+ 15929 16414
+ 64 16415
+ 5 16416
+ 15951 3644
+ 5337 16418
+ 15949 16419
+ 1069 16420
+ 17 16421
= 16422 1
+ 5 16415
+ 64 16424
+ 17 16420
+ 1069 16426
= 16427 15963
= 16426 1
+ 5 16414
+ 15929 16430
+ 17 16419
+ 15949 16432
= 16433 15970
= 16432 1
+ 5 16413
+ 5434 16436
+ 17 16418
+ 5337 16438
= 16439 15977
+ 17 15984
+ 15951 25
= 16441 16442
spec 10595 15931 10596
spec 16443 929 16444
refl 16437
law 16446
subst 16440 16436 16327 16445 16447
+ 17 15977
+ 5337 25
= 16449 16450
spec 10595 5434 10596
spec 16451 16413 16452
subst 16435 16437 16328 16448 16453
refl 16431
law 16455
subst 16434 16430 16328 16454 16456
+ 17 15970
+ 15949 25
= 16458 16459
spec 10595 15929 10596
spec 16460 16414 16461
subst 16429 16431 16329 16457 16462
refl 16425
law 16464
subst 16428 16424 16329 16463 16465
+ 17 15963
+ 1069 25
= 16467 16468
spec 10595 64 10596
spec 16469 16415 16470
subst 16423 16425 16330 16466 16471
+ 929 16407
+ 5 16473
+ 3644 16410
+ 17 16475
= 16476 25
= 16475 1
+ 929 16406
+ 64 16479
+ 3644 16409
+ 1069 16481
= 16482 15963
= 16481 1
+ 929 16110
+ 15929 16485
+ 3644 16112
+ 15949 16487
= 16488 15970
= 16487 1
+ 929 15931
+ 5434 16491
+ 3644 15951
+ 5337 16493
= 16494 15977
spec 16003 15931 16004
refl 16492
law 16497
subst 16495 16491 16413 16496 16498
+ 3644 15977
+ 5337 16001
= 16500 16501
+ 5096 8
+ 5096 1
+ 5 16504
= 16503 16505
all 16506
spec 34 929 2137
spec 16507 5434 16508
spec 16502 15931 16509
subst 16490 16492 16414 16499 16510
refl 16486
law 16512
subst 16489 16485 16414 16511 16513
+ 3644 15970
+ 15949 16001
= 16515 16516
spec 16507 15929 16508
spec 16517 16110 16518
subst 16484 16486 16415 16514 16519
refl 16480
law 16521
subst 16483 16479 16415 16520 16522
+ 3644 15963
+ 1069 16001
= 16524 16525
spec 16507 64 16508
spec 16526 16406 16527
subst 16478 16480 16416 16523 16528
refl 16474
law 16530
subst 16477 16473 16416 16529 16531
+ 16332 1
+ 17 16001
= 16533 16534
spec 10610 929 10611
spec 16535 16407 16536
subst 16412 16474 16417 16532 16537
subst 16412 16417 16330 16472 16538
* 51 15987
* 16399 15987
+ 16540 16541
* 51 16332
* 16402 16332
+ 16543 16544
= 16545 1
+ 15987 16541
+ 16332 16544
= 16548 16533
= 16544 1
+ 15929 15931
+ 16286 16551
+ 15949 15951
+ 16288 16553
= 16554 1
+ 5434 16551
+ 64 16556
+ 5337 16553
+ 1069 16558
= 16559 15963
+ 5337 15970
+ 15949 15977
= 16561 16562
+ 16042 1
+ 5 16564
= 16045 16565
all 16566
spec 34 5434 2137
spec 16567 15929 16568
spec 16563 15931 16569
refl 16557
law 16571
subst 16560 16556 16406 16570 16572
spec 16291 16551 16292
subst 16555 16557 16407 16573 16574
* 3099 15987
+ 16296 16576
* 5 16332
* 5054 16332
+ 16578 16579
= 16580 1
+ 16286 16576
+ 16288 16579
= 16583 16289
= 16579 1
* 3099 5
* 3099 929
+ 16586 16587
* 5054 17
* 5054 3644
+ 16589 16590
= 16591 1
+ 15929 16587
+ 15949 16590
= 16594 15970
= 16590 1
* 127 929
* 1 16597
* 142 3644
* 5 16599
= 16600 59
= 16599 1
* 378 127
* 751 142
= 16604 3648
refl 16603
law 16606
subst 16605 378 929 3654 16607
= 1 16604
* 142 268
= 5421 16610
spec 5367 17 5368
spec 16611 127 16612
subst 16609 16603 16597 16613 16607
subst 16602 16603 16164 16608 16614
subst 16602 16164 15930 16169 16615
refl 16598
law 16617
subst 16601 16597 15930 16616 16618
spec 5449 929 5451
subst 16596 16598 15931 16619 16620
refl 16593
law 16622
subst 16595 16587 15931 16621 16623
+ 1 16590
= 16591 16625
= 16589 1
* 1 163
* 5 161
= 16629 59
refl 16628
law 16631
subst 16630 163 3646 3651 16632
spec 5449 5 5451
subst 16627 16628 15929 16633 16634
refl 16588
law 16636
subst 16626 16586 15929 16635 16637
subst 16592 16593 16551 16624 16638
* 5054 25
+ 16589 5447
= 16640 16641
* 1787 8
* 1787 5
* 1787 1
+ 16644 16645
= 16643 16646
all 16647
spec 74 3099 2137
spec 16648 5 16649
spec 16642 929 16650
subst 16585 16588 16551 16639 16651
refl 16582
law 16653
subst 16584 16576 16551 16652 16654
+ 1 16579
= 16580 16656
refl 16577
law 16658
subst 16657 16296 16286 16301 16659
subst 16581 16582 16552 16655 16660
* 16402 1
+ 59 5447
= 16662 16663
spec 79 3099 15415
spec 16664 15987 16665
subst 16550 16577 16552 16661 16666
subst 16550 16552 16407 16575 16667
refl 16547
law 16669
subst 16549 16541 16407 16668 16670
+ 1 16544
= 16545 16672
= 16543 1
* 51 929
+ 9651 16675
* 51 3644
+ 3279 16677
= 16678 1
+ 5 16675
+ 17 16677
= 16681 25
spec 56 929 2137
refl 16680
law 16684
subst 16682 16675 929 16683 16685
+ 1 16677
= 16678 16687
refl 16676
law 16689
subst 16688 9651 5 9995 16690
subst 16679 16680 15987 16686 16691
* 51 25
+ 3279 55
= 16693 16694
spec 10333 5 10334
spec 16695 929 16696
subst 16674 16676 15987 16692 16697
refl 16542
law 16699
subst 16673 16540 15987 16698 16700
subst 16546 16547 16408 16671 16701
* 16403 1
+ 55 16662
= 16703 16704
spec 10007 16399 10008
spec 16705 15987 16706
subst 16405 16542 16408 16702 16707
subst 16405 16408 16330 16539 16708
* 16400 475
* 16403 752
= 16711 16703
refl 16710
law 16713
subst 16712 475 15987 16308 16714
* 1 752
= 15926 16716
= 696 1
+ 16399 51
+ 16402 51
= 16720 1
+ 51 3099
+ 1 16722
+ 5 246
= 16724 10274
spec 34 1 2137
spec 33 51 16726
spec 16725 3099 16727
+ 3099 51
+ 1 16729
+ 5054 51
+ 5 16731
= 16732 8
+ 5054 1
+ 1 5054
= 16734 16735
spec 15 3099 2137
spec 16736 51 16737
refl 16730
law 16739
subst 16733 16729 16722 16738 16740
+ 16402 1
+ 5 16734
= 16742 16743
spec 22 3099 15294
spec 16744 51 16745
subst 16721 16730 16723 16741 16746
subst 16721 16723 16400 16728 16747
s 16399
= 1 16720
+ 16399 0
s 16751
+ 16402 0
s 16753
= 16754 208
add0 16399
law 16756
refl 16752
law 16758
subst 16755 16751 16399 16757 16759
addS 16399 0
law 16761
subst 16721 16752 16749 16760 16762
refl 16719
law 16764
subst 16750 16719 16749 16763 16765
= 696 208
= 598 1
* 9979 1
* 9981 5
= 16770 1
+ 55 268
+ 9651 761
= 16773 1
+ 1 268
+ 5 761
= 16776 8
refl 16775
law 16778
subst 16777 268 3099 5456 16779
+ 1 761
= 16773 16781
refl 16772
law 16783
subst 16782 55 1 9704 16784
subst 16774 16775 16399 16780 16785
spec 10002 1 10009
subst 16771 16772 16399 16786 16787
= 598 64
refl 318
law 16790
subst 16789 313 9979 10030 16791
subst 16768 16769 16399 16788 16792
refl 474
law 16794
subst 16767 318 16399 16793 16795
subst 16718 16749 16719 16766 16796
subst 16718 16719 16400 16748 16797
refl 476
law 16799
subst 16717 474 16400 16798 16800
subst 16398 16710 16401 16715 16801
subst 16398 16401 16330 16709 16802
refl 477
law 16804
subst 16397 476 16330 16803 16805
subst 15928 16331 15937 16396 16806
subst 15928 15937 481 16326 16807
gen 16808
gen 16809
gen 16810
gen 16811
mp 486 15925 16812
intro 16813
imp 453 14763
all 16815
imp 16816 89
all 16817
imp 16818 89
imp 219 16819
all 16820
spec 16820 1 2137
mp 107 16822 9747
intro 16823
imp 317 14763
all 16825
imp 16826 89
all 16827
imp 16828 89
imp 409 16829
imp 16820 16830
all 16831
imp 3794 464
all 16833
imp 16834 89
all 16835
imp 16836 89
imp 112 16837
ind 16820
s 12845
* 16840 1
* 333 0
s 16842
= 16841 16843
imp 16844 89
all 16845
imp 16846 89
imp 3794 16847
all 16848
spec 16835 0 2137
imp 112 201
imp 10985 16851
spec 4525 0 4526
spec 16852 1 16853
mp 3794 16854 2137
mp 112 16855 6378
mp 195 10878 16856
intro 16857
dne 16858
intro 16859
gen 16860
mp 16849 16850 16861
intro 16862
intro 16863
mp 16838 16839 16864
spec 14022 5 14023
mp 117 16866 14025
mp 409 16867 2137
mp 219 2137 16868
* 11618 17
s 16870
= 14771 16871
imp 16872 89
all 16873
imp 16874 89
imp 3967 16875
all 16876
imp 16877 89
all 16878
imp 16879 89
* 414 5
= 16881 14944
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
* 544 5
= 16888 14955
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 786 16895
imp 9193 16896
imp 13646 16897
imp 2389 16898
imp 12840 3029
imp 259 16900
all 16901
* 715 5
s 14987
= 16903 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 409 16911
imp 5629 16912
imp 16902 16913
imp 5720 16914
all 16915
imp 393 4183
imp 259 16917
all 16918
* 3675 5
* 1043 1
s 16921
= 16920 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 409 16929
imp 405 16930
imp 16919 16931
imp 5758 16932
all 16933
all 16934
spec 430 127 2137
spec 16935 17 16936
spec 16916 17 16937
spec 16899 5 16938
mp 389 16939 2137
mp 401 16940 2137
mp 3741 16941 3743
mp 6019 16942 2137
* 15073 17
s 16944
= 15099 16945
imp 16946 89
all 16947
imp 16948 89
imp 4041 16949
all 16950
imp 16951 89
all 16952
imp 16953 89
* 3969 1
* 13911 17
s 16956
= 16955 16957
imp 16958 89
all 16959
imp 16960 89
imp 4506 16961
all 16962
imp 16963 89
all 16964
imp 16965 89
* 142 16945
+ 16967 17
* 15073 16968
s 16969
= 15099 16970
imp 16971 89
all 16972
imp 16973 89
imp 4041 16974
all 16975
* 17 14944
+ 16977 1
spec 16964 16978 2137
* 3675 1
= 16980 5
imp 16981 89
all 16982
imp 16983 89
s 15175
* 14820 16985
* 127 16985
+ 16987 5
* 11618 16988
s 16989
= 1 16970
* 15073 1
s 16992
* 142 16993
+ 16994 1
* 15073 16995
s 16996
* 15075 16993
= 16997 16998
* 13911 1
s 17000
* 5 17001
+ 17002 1
* 13911 17003
s 17004
* 13911 5
s 17006
* 17007 17001
= 17005 17008
all 17009
spec 441 11618 2137
spec 17010 127 17011
spec 16999 5 17012
refl 16990
law 17014
subst 16991 16990 16986 17013 17015
imp 3462 89
* 15075 16945
= 15099 17018
imp 17019 89
all 17020
imp 17021 89
* 13911 394
s 17023
= 16980 17024
imp 17025 89
all 17026
imp 17027 89
* 17024 5
= 16980 17029
imp 17030 89
all 17031
imp 17032 89
imp 17028 17033
= 15032 17
imp 17035 89
all 17036
imp 17037 89
= 15032 69
imp 17039 89
all 17040
imp 17041 89
imp 17038 17042
all 17043
* 208 542
s 17045
spec 279 17046 2137
spec 17044 14820 17047
spec 17034 16985 17048
= 16955 17024
imp 17050 89
all 17051
imp 17052 89
imp 2201 17053
spec 17054 1 2137
spec 224 142 9409
spec 281 142 5639
mp 4041 17057 2137
mp 13108 17056 17058
mp 17017 17059 2137
mp 760 17055 17060
mp 15103 17049 17061
mp 17022 2137 17062
intro 17063
* 13911 127
s 17065
* 17024 17066
= 16955 17067
imp 17068 89
all 17069
imp 17070 89
subst 1205 1 142 2137 3233
* 2289 1
= 17073 5
imp 17074 89
all 17075
imp 17076 89
* 16985 14820
= 1 17018
* 15075 1
* 1 15075
= 17080 17081
spec 66 14820 2137
spec 17082 16985 17083
refl 16986
law 17085
subst 17079 16986 17078 17084 17086
* 2250 1
= 17088 16945
imp 17089 89
all 17090
imp 17091 89
= 17073 17066
imp 17093 89
all 17094
imp 17095 89
* 17066 5
= 17073 17097
imp 17098 89
all 17099
imp 17100 89
imp 17096 17101
* 2613 896
s 17103
* 17104 1
= 17105 17
imp 17106 89
all 17107
imp 17108 89
= 17105 69
imp 17110 89
all 17111
imp 17112 89
imp 17109 17113
all 17114
spec 279 2038 2137
spec 17115 16985 17116
spec 17102 14820 17117
* 2038 17
= 17119 16985
spec 17090 17 2137
mp 17120 17121 2137
intro 17122
mp 17092 17118 17123
subst 17077 17078 16986 17087 17124
subst 17071 142 1 17072 17125
mp 17022 2137 17126
intro 17127
mp 17017 17064 17128
intro 17129
dne 17130
subst 16984 16986 16990 17016 17131
intro 17132
gen 17133
mp 16976 16979 17134
intro 17135
mp 16966 2137 17136
intro 17137
gen 17138
mp 16884 2137 17139
intro 17140
dne 17141
mp 16954 2137 17142
intro 17143
gen 17144
mp 16887 16943 17145
intro 17146
dne 17147
mp 16880 2137 17148
intro 17149
gen 17150
mp 16818 16869 17151
intro 17152
dne 17153
intro 17154
intro 17155
gen 17156
mp 16832 16865 17157
mp 16821 16824 17158
intro 17159
intro 17160
gen 17161
gen 17162
mp 473 16814 17163
intro 17164
* 17 9800
+ 17166 5
* 127 17167
s 17168
= 17169 1
* 5 1361
* 1 17171
+ 4761 1069
+ 17172 17173
+ 51 17174
s 378
* 17176 9800
= 1 17177
= 17177 1
+ 51 1069
+ 51 4761
* 17180 17181
+ 51 929
* 17183 9834
= 17184 1
+ 17172 1069
+ 17181 17186
* 5 15930
+ 17188 929
+ 9834 17189
= 17190 1
+ 4761 17186
+ 51 17192
+ 3646 17189
+ 51 17194
= 17195 246
+ 17188 1
+ 3646 17197
+ 3646 1
+ 17188 17199
= 17198 17200
+ 945 8
+ 5 9838
= 17202 17203
all 17204
spec 34 4761 2137
spec 17205 17172 17206
spec 17201 1069 17207
refl 17193
law 17209
subst 17196 17192 17174 17208 17210
+ 9834 1
+ 51 17199
= 17212 17213
spec 10276 4761 10277
spec 17214 17186 17215
subst 17191 17193 17175 17211 17216
* 51 17181
* 1069 17181
+ 17218 17219
* 51 9834
* 929 9834
+ 17221 17222
= 17223 1
+ 17181 17219
+ 9834 17222
= 17226 17212
= 17222 1
+ 1069 17172
+ 1 929
= 930 17230
spec 15 1069 2137
spec 17231 17172 17232
* 1069 4761
+ 16227 17234
* 929 51
* 929 3646
+ 17236 17237
= 17238 1
+ 1069 17234
+ 929 17237
= 17241 930
= 17237 1
* 1 1361
* 5 17244
* 5 9033
* 17 17246
= 17247 1
* 64 1361
spec 16236 1361 16237
* 59 1361
* 69 9033
* 1 9033
= 17252 17253
refl 17251
law 17255
subst 17254 59 64 4764 17256
= 1 17252
spec 5352 1 5353
spec 84 1361 17259
subst 17258 17251 17245 17260 17256
subst 17248 17251 17249 17257 17261
subst 17248 17249 17172 17250 17262
* 17 4761
* 5 17264
* 127 3646
* 17 17266
= 17267 70
= 17266 1
* 4761 17
spec 5479 17 5480
* 70 17
* 163 127
= 17273 3099
refl 17272
law 17275
subst 17274 70 4761 4956 17276
= 1 17273
spec 5351 17 5490
subst 17278 17272 17264 17279 17276
subst 17269 17272 17270 17277 17280
subst 17269 17270 17244 17271 17281
refl 17265
law 17283
subst 17268 17264 17244 17282 17284
spec 7051 4761 7052
subst 17243 17265 17245 17285 17286
subst 17243 17245 17172 17263 17287
refl 17240
law 17289
subst 17242 17234 17172 17288 17290
+ 1 17237
= 17238 17292
spec 53 1069 2137
refl 17235
law 17295
subst 17293 16227 1069 17294 17296
subst 17239 17240 17229 17291 17297
* 929 246
+ 17236 5472
= 17299 17300
* 3644 8
+ 5339 5500
= 17302 17303
all 17304
spec 74 1069 2137
spec 17305 51 17306
spec 17301 4761 17307
subst 17228 17235 17229 17298 17308
subst 17228 17229 17186 17233 17309
refl 17225
law 17311
subst 17227 17219 17186 17310 17312
+ 1 17222
= 17223 17314
= 17221 1
* 51 4761
+ 1233 17317
* 51 3646
+ 1233 17319
= 17320 1
+ 51 17317
+ 51 17319
= 17323 246
spec 56 4761 2137
refl 17322
law 17326
subst 17324 17317 4761 17325 17327
+ 1 17319
= 17320 17329
refl 17318
law 17331
subst 17330 1233 51 10324 17332
subst 17321 17322 17181 17328 17333
spec 10329 4761 10335
subst 17316 17318 17181 17334 17335
refl 17220
law 17337
subst 17315 17218 17181 17336 17338
subst 17224 17225 17187 17313 17339
* 17183 1
+ 55 5472
= 17341 17342
spec 10007 1069 10008
spec 17343 17181 17344
subst 17185 17220 17187 17340 17345
subst 17185 17187 17175 17217 17346
* 17180 432
* 17183 9800
= 17349 17341
= 9800 1
+ 4761 51
+ 1 3646
= 17199 17353
spec 15 4761 2137
spec 17354 51 17355
s 4761
= 1 9837
= 9837 1
+ 4761 0
s 17360
= 9853 208
add0 4761
law 17363
refl 17361
law 17365
subst 17362 17360 4761 17364 17366
addS 4761 0
law 17368
subst 17359 17361 17357 17367 17369
refl 17352
law 17371
subst 17358 17352 17357 17370 17372
= 9800 208
refl 432
law 17375
subst 17374 70 4761 4956 17376
subst 17351 17357 17352 17373 17377
subst 17351 17352 17181 17356 17378
refl 17348
law 17380
subst 17350 432 17181 17379 17381
* 1 9800
= 17177 17383
= 17176 1
+ 1069 51
spec 17231 51 17232
+ 929 51
= 1 17388
= 17388 1
+ 1069 0
s 17391
+ 929 0
s 17393
= 17394 208
add0 1069
law 17396
refl 17392
law 17398
subst 17395 17391 1069 17397 17399
addS 1069 0
law 17401
subst 17390 17392 1070 17400 17402
refl 17386
law 17404
subst 17389 17386 1070 17403 17405
= 17176 208
refl 437
law 17408
subst 17407 69 1069 3102 17409
subst 17385 1070 17386 17406 17410
subst 17385 17386 17180 17387 17411
refl 438
law 17413
subst 17384 437 17180 17412 17414
subst 17179 17348 17182 17382 17415
subst 17179 17182 17175 17347 17416
subst 17178 438 17175 17417 17414
+ 17174 51
+ 3646 929
+ 17188 17420
+ 17421 51
= 17422 1
+ 51 17173
+ 17172 17424
+ 17188 246
+ 51 17197
= 17426 17427
* 17 15950
+ 17429 8
+ 17429 1
+ 5 17431
= 17430 17432
all 17433
spec 34 17172 2137
spec 17434 51 17435
spec 17428 17173 17436
+ 17173 51
+ 17172 17438
+ 17420 51
+ 17188 17440
= 17441 17197
= 17440 1
+ 4761 17180
+ 3646 246
= 17445 17213
spec 17205 51 17206
spec 17446 1069 17447
+ 4761 17386
+ 3646 17388
= 17450 17199
refl 17449
law 17452
subst 17451 17386 17180 17387 17453
+ 17420 1
+ 3646 930
= 17455 17456
+ 945 5
+ 17458 1
= 17459 17202
all 17460
spec 23 4761 2137
spec 17461 1069 17462
spec 17457 51 17463
subst 17443 17449 17444 17454 17464
subst 17443 17444 17424 17448 17465
refl 17439
law 17467
subst 17442 17438 17424 17466 17468
+ 17421 1
+ 17188 17455
= 17470 17471
+ 17429 5
+ 17473 1
= 17474 17430
all 17475
spec 23 17172 2137
spec 17476 17173 17477
spec 17472 51 17478
subst 17423 17439 17425 17469 17479
subst 17423 17425 17175 17437 17480
s 17174
= 1 17422
+ 17174 0
s 17484
+ 17421 0
s 17486
= 17487 208
add0 17174
law 17489
refl 17485
law 17491
subst 17488 17484 17174 17490 17492
addS 17174 0
law 17494
subst 17423 17485 17482 17493 17495
refl 17419
law 17497
subst 17483 17419 17482 17496 17498
= 17169 208
= 17168 1
* 1 1069
+ 17502 5
+ 1 17503
* 17 17504
* 5 929
+ 17506 17
+ 5 17507
* 127 17508
= 17509 1
* 17 17503
+ 70 17511
* 127 17507
+ 163 17513
= 17514 1
+ 4761 17511
+ 3646 17513
= 17517 17199
= 17513 1
* 17 17502
+ 17520 69
* 127 17506
+ 17522 378
= 17523 1
+ 17172 69
+ 17188 378
= 17526 17197
refl 17525
law 17528
subst 17527 69 1069 3102 17529
+ 1 378
= 17523 17531
= 17522 1
* 17 1069
* 1 17534
* 5 16597
= 17536 59
= 16597 1
* 1069 17
spec 7051 17 7052
* 69 17
= 16603 3099
refl 17541
law 17543
subst 17542 69 1069 3102 17544
= 1 16603
spec 7061 17 7062
subst 17546 17541 17534 17547 17544
subst 17538 17541 17539 17545 17548
subst 17538 17539 17171 17540 17549
refl 17535
law 17551
subst 17537 17534 17171 17550 17552
* 4761 1069
spec 5479 1069 5480
* 70 1069
* 163 929
= 17557 5434
refl 17556
law 17559
subst 17558 70 4761 4956 17560
= 1 17557
spec 5351 1069 5490
subst 17562 17556 17520 17563 17560
subst 17533 17556 17554 17561 17564
subst 17533 17554 17535 17555 17565
subst 17533 17535 17172 17553 17566
refl 17521
law 17568
subst 17532 17520 17172 17567 17569
subst 17524 17525 17186 17530 17570
+ 17506 1
* 127 17572
+ 17522 268
= 17573 17574
spec 16142 17502 16143
spec 17575 5 17576
subst 17519 17521 17186 17571 17577
refl 17516
law 17579
subst 17518 17511 17186 17578 17580
+ 1 17513
= 17514 17582
refl 17512
law 17584
subst 17583 70 4761 4956 17585
subst 17515 17516 17192 17581 17586
spec 16142 1 16143
spec 15358 17503 17588
subst 17510 17512 17192 17587 17589
subst 17510 17192 17174 17208 17590
= 17168 268
= 17167 1
+ 17503 1
+ 17507 5
= 17595 1
+ 17502 13
+ 17506 8
+ 5 17572
= 17598 17599
* 17 3644
+ 17601 8
+ 17601 1
+ 5 17603
= 17602 17604
all 17605
spec 34 17502 2137
spec 17606 1 17607
spec 17600 5 17608
+ 17502 8
+ 17506 18
= 17611 17572
refl 17610
law 17613
subst 17612 8 13 7764 17614
+ 17507 1
+ 17506 25
= 17616 17617
+ 17601 5
+ 17619 1
= 17620 17602
all 17621
spec 23 17502 2137
spec 17622 5 17623
spec 17618 1 17624
subst 17596 17610 17597 17615 17625
subst 17596 17597 17504 17609 17626
= 17167 13
= 17166 1
* 5 17181
* 17 9834
= 17631 1
+ 5 17502
spec 6059 17502 6060
* 5 4761
+ 10292 17635
* 17 3646
+ 4869 17637
= 17638 1
+ 5 17635
+ 17 17637
= 17641 25
= 17637 1
* 64 17
spec 16236 17 16237
* 59 17
* 69 127
= 17647 3099
refl 17646
law 17649
subst 17648 59 64 4764 17650
= 1 17647
spec 84 17 17259
subst 17652 17646 17635 17653 17650
subst 17643 17646 17644 17651 17654
subst 17643 17644 17502 17645 17655
refl 17640
law 17657
subst 17642 17635 17502 17656 17658
+ 1 17637
= 17638 17660
refl 17636
law 17662
subst 17661 10292 5 9016 17663
subst 17639 17640 17633 17659 17664
spec 15374 4761 15375
subst 17632 17636 17633 17665 17666
subst 17632 17633 17503 17634 17667
= 17166 70
refl 433
law 17670
subst 17669 432 17181 17379 17671
subst 17629 17630 17503 17668 17672
refl 434
law 17674
subst 17628 433 17503 17673 17675
subst 17593 17594 17504 17627 17676
refl 435
law 17678
subst 17592 434 17504 17677 17679
subst 17501 17505 17174 17591 17680
refl 436
law 17682
subst 17500 435 17174 17681 17683
subst 17170 17482 17419 17499 17684
subst 17170 17419 17175 17481 17685
subst 17170 17175 438 17418 17686
gen 17687
gen 17688
gen 17689
mp 442 17165 17690
intro 17691
* 878 5
* 2038 1
s 17694
= 17693 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
= 58 394
imp 17703 89
all 17704
spec 13645 208 2137
spec 250 1 2137
mp 250 17706 17707
spec 5646 127 5647
+ 208 5
= 17710 17
spec 451 5 2137
+ 6 17
= 17713 1
+ 51 13
+ 183 5
= 1 17716
= 17716 1
+ 3288 5
= 17719 1
+ 51 18
= 17721 246
refl 10274
law 17723
subst 17722 8 13 7764 17724
spec 10711 1 10712
subst 17720 10274 17715 17725 17726
= 17716 13
refl 7
law 17729
subst 17728 6 10003 10765 17730
subst 17718 10273 17715 17727 17731
subst 17717 7 17715 17732 17730
+ 246 5
spec 10275 5 10278
= 17713 42
refl 17710
law 17737
subst 17736 208 246 9711 17738
subst 17714 17734 17715 17735 17739
subst 17714 17715 7 17733 17740
subst 17714 7 17 2137 17741
mp 17711 17712 17742
intro 17743
mp 453 17709 17744
mp 9098 17745 2137
mp 786 17708 17746
* 2265 5
s 17088
= 17748 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
* 878 1
* 877 877
* 877 17758
s 17759
= 17757 17760
imp 17761 89
all 17762
= 246 877
imp 17764 89
all 17765
imp 17766 89
spec 376 410 2137
= 246 598
imp 17769 89
all 17770
imp 17771 89
imp 259 17772
imp 12798 17773
spec 266 183 2137
spec 17774 394 17775
mp 12794 17776 14922
mp 5720 17777 2137
mp 17767 17768 17778
* 2304 5
s 17073
= 17780 17781
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
* 591 2264
* 9348 17789
+ 17790 5
* 2265 17791
= 17792 17749
imp 17793 89
all 17794
imp 17795 89
* 313 877
* 8320 17797
+ 17798 1
spec 17786 17799 2137
* 878 17799
* 2038 17798
s 17802
= 17801 17803
spec 17794 17798 2137
= 17792 1
* 878 17798
+ 17807 17757
* 2265 17790
+ 17809 17748
= 17810 1
+ 17807 17760
* 2264 2264
* 2264 17813
s 17814
+ 17809 17815
= 17816 1
* 543 17798
s 17818
+ 17807 17819
* 913 17790
s 17821
+ 17809 17822
= 17823 1
+ 878 543
* 17825 17798
s 17826
+ 2265 913
* 17828 17790
s 17829
* 1 17790
s 17831
= 17830 17832
= 1 2250
= 2250 1
+ 313 183
* 17836 542
s 17837
+ 591 313
* 17839 549
s 17840
= 17841 1
+ 877 543
s 17843
= 1 17828
+ 2265 1
+ 2264 1
s 17847
= 17846 17848
spec 11 877 2137
spec 17849 543 17850
refl 17825
law 17852
subst 17845 17825 17844 17851 17853
= 17841 208
* 17839 1
+ 601 318
= 17856 17857
+ 593 5
* 17859 1
+ 14224 59
= 17860 17861
all 17862
spec 80 313 2137
spec 17863 183 17864
spec 17858 542 17865
refl 17838
law 17867
subst 17855 17837 17843 17866 17868
subst 17842 17844 17825 17854 17869
s 6923
= 2250 17871
+ 313 17
s 17873
= 1 17839
addS 313 17
law 17876
refl 17836
law 17878
subst 17875 17836 17874 17877 17879
= 593 208
+ 591 127
= 1 17882
refl 17873
law 17884
subst 17883 17873 142 2137 17885
refl 591
law 17887
subst 17881 142 17873 17886 17888
subst 15502 17874 17836 17880 17889
refl 2038
law 17891
subst 17872 591 17836 17890 17892
subst 17835 17838 17825 17870 17893
subst 17834 2038 17825 17894 17892
refl 17827
law 17896
subst 17833 17825 2038 17895 17897
+ 17807 17818
s 17899
+ 17809 17821
s 17901
= 17902 208
= 1 17829
* 17828 1
* 2265 1
* 913 1
+ 17906 17907
= 17905 17908
+ 2304 5
* 17910 1
* 2304 1
+ 17912 59
= 17911 17913
all 17914
spec 80 878 2137
spec 17915 543 17916
spec 17909 17798 17917
refl 17826
law 17919
subst 17904 17826 17899 17918 17920
refl 17900
law 17922
subst 17903 17899 17826 17921 17923
addS 17807 17818
law 17925
subst 17824 17900 17827 17924 17926
subst 17824 17827 17803 17898 17927
+ 17809 208
= 17816 17929
= 1 17821
= 17821 1
* 183 8320
* 542 17797
* 17933 17934
* 549 17789
* 1 17936
= 17937 17814
* 313 9348
= 1 17939
= 17939 1
* 313 12857
* 591 9339
= 17943 601
refl 17942
law 17945
subst 17944 12857 542 2137 17946
+ 17506 3646
+ 1069 17948
+ 5 17949
= 1 17943
= 17943 1
+ 5 1069
* 9979 17953
* 9981 15932
= 17955 1
+ 17953 17948
+ 15932 1
+ 17 930
= 17958 17959
spec 10610 1069 10611
spec 17960 17948 17961
* 51 17953
* 127 17953
+ 17963 17964
* 51 15932
* 142 15932
+ 17966 17967
= 17968 1
+ 17953 17964
+ 15932 17967
= 17971 17958
= 17967 1
+ 3646 17506
spec 9840 17506 9841
* 127 1069
+ 163 17976
* 142 929
+ 161 17978
= 17979 1
+ 3646 17976
+ 945 17978
= 17982 9838
= 17978 1
* 5 378
* 17 751
= 17986 70
refl 17985
law 17988
subst 17987 378 929 3654 17989
* 3646 17
spec 5348 17 5354
* 163 17
* 161 127
= 17994 3099
refl 17993
law 17996
subst 17995 163 3646 3651 17997
= 1 17994
spec 5363 17 5369
subst 17999 17993 17976 18000 17997
subst 17984 17993 17991 17998 18001
subst 17984 17991 17985 17992 18002
subst 17984 17985 17506 17990 18003
refl 17981
law 18005
subst 17983 17976 17506 18004 18006
+ 1 17978
= 17979 18008
refl 17977
law 18010
subst 18009 163 3646 3651 18011
subst 17980 17981 17974 18007 18012
* 142 25
+ 161 1620
= 18014 18015
* 394 8
+ 1586 1588
= 18017 18018
all 18019
spec 74 127 2137
spec 18020 5 18021
spec 18016 1069 18022
subst 17973 17977 17974 18013 18023
subst 17973 17974 17948 17975 18024
refl 17970
law 18026
subst 17972 17964 17948 18025 18027
+ 1 17967
= 17968 18029
= 17966 1
* 51 1069
+ 9651 18032
+ 3279 16675
= 18034 1
+ 5 18032
+ 17 16675
= 18037 25
spec 56 1069 2137
refl 18036
law 18040
subst 18038 18032 1069 18039 18041
+ 1 16675
= 18034 18043
refl 18033
law 18045
subst 18044 9651 5 9995 18046
subst 18035 18036 17953 18042 18047
spec 16695 1069 16696
subst 18031 18033 17953 18048 18049
refl 17965
law 18051
subst 18030 17963 17953 18050 18052
subst 17969 17970 17957 18028 18053
spec 10002 17953 10009
subst 17956 17965 17957 18054 18055
subst 17956 17957 17950 17962 18056
* 9979 12857
* 9981 9339
= 18059 10000
= 9339 1
* 3288 5
* 9979 17
= 18063 1
+ 9651 69
+ 3279 378
= 18066 1
+ 5 69
+ 17 378
= 18069 25
refl 18068
law 18071
subst 18070 69 1069 3102 18072
= 18066 17531
refl 18065
law 18075
subst 18074 9651 5 9995 18076
subst 18067 18068 17953 18073 18077
= 16769 16772
spec 10007 17 10008
spec 18079 5 18080
subst 18064 18065 17953 18078 18081
= 9339 4761
refl 12857
law 18084
subst 18083 183 3288 3323 18085
subst 18061 18062 17953 18082 18086
refl 18058
law 18088
subst 18060 12857 17953 18087 18089
* 1 9339
= 17943 18091
subst 18092 313 9979 10030 17946
subst 17952 18058 17954 18090 18093
subst 17952 17954 17950 18057 18094
subst 17951 17942 17950 18095 17946
* 3288 9976
+ 17 945
* 9979 18098
= 18099 1
+ 1069 17506
+ 9976 18101
+ 929 17601
+ 18098 18103
= 18104 1
+ 3646 18101
+ 5 18106
+ 945 18103
+ 17 18108
= 18109 25
= 18108 1
+ 1069 17974
+ 945 17601
+ 929 18113
= 18114 930
refl 18112
law 18116
subst 18115 17974 17948 17975 18117
+ 945 930
+ 929 9838
= 18119 18120
+ 5012 8
+ 5012 1
+ 5 18123
= 18122 18124
all 18125
spec 34 3646 2137
spec 18126 1069 18127
spec 18121 17506 18128
subst 18111 18112 17949 18118 18129
refl 18107
law 18131
subst 18110 18106 17949 18130 18132
+ 18098 1
+ 17 9838
= 18134 18135
spec 10610 3646 10611
spec 18136 18101 18137
subst 18105 18107 17950 18133 18138
* 51 9976
* 17 9976
+ 18140 18141
* 51 18098
* 127 18098
+ 18143 18144
= 18145 1
+ 9976 18141
+ 18098 18144
= 18148 18134
= 18144 1
+ 69 17637
* 127 945
+ 378 18152
= 18153 1
+ 1069 17637
+ 929 18152
= 18156 930
= 18152 1
* 1069 127
spec 7051 127 7052
* 378 142
= 18161 3648
refl 17647
law 18163
subst 18162 69 1069 3102 18164
= 1 18161
spec 7061 127 7062
subst 18166 17647 17637 18167 18164
subst 18158 17647 18159 18165 18168
subst 18158 18159 17506 18160 18169
refl 18155
law 18171
subst 18157 17637 17506 18170 18172
+ 1 18152
= 18153 18174
refl 18151
law 18176
subst 18175 69 1069 3102 18177
subst 18154 18155 18101 18173 18178
* 127 25
+ 378 268
= 18180 18181
spec 16142 5 16143
spec 18182 3646 18183
subst 18150 18151 18101 18179 18184
refl 18147
law 18186
subst 18149 18141 18101 18185 18187
+ 1 18144
= 18145 18189
= 18143 1
+ 9651 17319
* 51 945
+ 3279 18193
= 18194 1
+ 5 17319
+ 17 18193
= 18197 25
spec 56 3646 2137
refl 18196
law 18200
subst 18198 17319 3646 18199 18201
+ 1 18193
= 18194 18203
refl 18192
law 18205
subst 18204 9651 5 9995 18206
subst 18195 18196 9976 18202 18207
spec 16695 3646 16696
subst 18191 18192 9976 18208 18209
refl 18142
law 18211
subst 18190 18140 9976 18210 18212
subst 18146 18147 18102 18188 18213
spec 18079 9976 18080
subst 18100 18142 18102 18214 18215
subst 18100 18102 17950 18139 18216
* 3288 8320
* 9979 9348
= 18219 16769
refl 18218
law 18221
subst 18220 8320 9976 10034 18222
* 1 9348
= 17939 18224
refl 17933
law 18226
subst 18225 183 3288 3323 18227
subst 17941 18218 18097 18223 18228
subst 17941 18097 17950 18217 18229
subst 17941 17950 17942 18096 18230
subst 17941 17942 877 17947 18231
subst 17940 17933 877 18232 18227
* 2264 1
= 18234 17814
= 1 17936
= 17936 1
* 542 313
* 18238 877
* 549 591
* 18240 2264
* 1 2264
= 18241 18242
spec 6924 313 6925
refl 18239
law 18245
subst 18243 18238 877 18244 18246
= 1 18241
* 18240 1
* 549 601
= 18249 18250
spec 6952 313 6953
spec 18251 877 18252
subst 18248 18239 17934 18253 18246
subst 18237 18239 17758 18247 18254
refl 17934
law 18256
subst 18236 17934 17758 18255 18257
refl 17759
law 18259
subst 18235 17758 17934 18258 18260
subst 17938 877 17933 18233 18261
* 9348 1
* 913 18263
* 17939 4089
= 18264 18265
* 3989 59
* 598 4222
= 18267 18268
all 18269
* 8842 59
* 13071 70
= 18271 18272
all 18273
all 18274
spec 384 183 2137
spec 18275 542 18276
spec 18270 8320 18277
spec 18266 17797 18278
subst 17932 17935 17759 18262 18279
refl 17818
law 18281
subst 17931 17818 17759 18280 18282
refl 17812
law 18284
subst 17930 17759 17818 18283 18285
subst 17817 17820 17803 17928 18286
+ 17809 1
= 17810 18288
refl 17808
law 18290
subst 18289 17757 17760 2137 18291
subst 17811 17812 17803 18287 18292
+ 17790 1
* 2265 18294
+ 17809 17906
= 18295 18296
* 2304 8
+ 17780 17912
= 18298 18299
all 18300
spec 74 878 2137
spec 18301 17798 18302
spec 18297 1 18303
subst 17806 17808 17803 18293 18304
mp 17804 17805 18305
intro 18306
mp 17796 17800 18307
intro 18308
mp 17788 2137 18309
intro 18310
gen 18311
mp 17763 17779 18312
intro 18313
dne 18314
mp 17756 2137 18315
intro 18316
gen 18317
mp 17705 17747 18318
intro 18319
dne 18320
mp 17702 2137 18321
intro 18322
gen 18323
mp 408 2137 18324
intro 18325
dne 18326
intro 18327
intro 18328
intro 18329
intro 18330
gen 18331
gen 18332
gen 18333
gen 18334
mp 431 17692 18335
intro 18336
* 751 69
= 18338 1
* 127 83
* 127 69
* 142 18341
= 18342 1
* 127 16235
* 161 163
= 1 18345
spec 5363 70 5369
refl 380
law 18348
subst 18346 380 18344 18347 18349
= 18342 1620
= 18341 1
* 17 163
= 1 18353
= 18353 1
= 18353 70
refl 16235
law 18357
subst 18356 70 4761 4956 18358
subst 18355 17635 17502 17656 18359
subst 18354 16235 17502 18360 18358
* 17 64
= 17976 1
* 1 69
= 17985 59
refl 18364
law 18366
subst 18365 69 1069 3102 18367
* 4761 5
spec 5479 5 5480
* 70 5
= 17993 4761
refl 18371
law 18373
subst 18372 70 4761 4956 18374
= 1 17993
spec 5351 5 5490
subst 18376 18371 18362 18377 18374
subst 18363 18371 18369 18375 18378
subst 18363 18369 18364 18370 18379
subst 18363 18364 17502 18368 18380
= 18341 268
refl 83
law 18383
subst 18382 59 64 4764 18384
subst 18352 18362 17502 18381 18385
subst 18352 17502 16235 18361 18386
refl 18340
law 18388
subst 18351 83 16235 18387 18389
subst 18343 18344 380 18350 18390
spec 16611 59 16612
subst 18339 18340 380 18391 18392
gen 18393
gen 18394
gen 18395
gen 18396
mp 385 18337 18397
intro 18398
* 17 1361
s 18400
= 8307 18401
imp 18402 89
all 18403
imp 18404 89
s 59
* 6 18406
= 18407 371
spec 18403 18406 2137
s 64
* 208 18410
* 1 8824
s 18412
= 18411 18413
* 6 5
s 18415
* 2351 18416
= 18417 1
+ 8824 18412
+ 8824 18419
+ 8824 18420
+ 1 18421
+ 1 18422
+ 1 18423
+ 51 18424
+ 51 18425
* 208 9299
s 18427
* 6 1243
s 18429
= 1 18430
= 18430 1
+ 18425 51
+ 369 370
+ 369 18434
+ 369 18435
+ 5 18436
+ 5 18437
+ 5 18438
+ 51 18439
+ 18440 51
= 18441 1
+ 18424 51
+ 51 18443
+ 18439 51
+ 51 18445
= 18446 246
= 18445 1
+ 51 18423
+ 1 18449
spec 16725 18423 16727
+ 18423 51
+ 1 18452
+ 18438 51
+ 5 18454
= 18455 8
= 18454 1
+ 51 18422
+ 1 18458
spec 16725 18422 16727
+ 18422 51
+ 1 18461
+ 18437 51
+ 5 18463
= 18464 8
= 18463 1
+ 51 18421
+ 1 18467
spec 16725 18421 16727
+ 18421 51
+ 1 18470
+ 18436 51
+ 5 18472
= 18473 8
= 18472 1
+ 51 18420
+ 8824 18476
+ 369 246
= 18478 10397
spec 10388 51 10389
spec 18479 18420 18480
+ 18420 51
+ 8824 18482
+ 18435 51
+ 369 18484
= 18485 1249
= 18484 1
+ 51 18419
+ 8824 18488
spec 18479 18419 18480
+ 18419 51
+ 8824 18491
+ 18434 51
+ 369 18493
= 18494 1249
= 18493 1
+ 51 18412
+ 8824 18497
spec 18479 18412 18480
+ 18412 51
+ 8824 18500
+ 370 51
+ 369 18502
= 18503 1249
+ 370 1
+ 1 370
= 18505 18506
spec 15 18412 2137
spec 18507 51 18508
refl 18501
law 18510
subst 18504 18500 18497 18509 18511
+ 18434 1
+ 369 18505
= 18513 18514
+ 1361 5
+ 18516 1
= 18517 10385
all 18518
spec 23 8824 2137
spec 18519 18412 18520
spec 18515 51 18521
subst 18496 18501 18498 18512 18522
subst 18496 18498 18488 18499 18523
refl 18492
law 18525
subst 18495 18491 18488 18524 18526
+ 18435 1
+ 369 18513
= 18528 18529
spec 18519 18419 18520
spec 18530 51 18531
subst 18487 18492 18489 18527 18532
subst 18487 18489 18476 18490 18533
refl 18483
law 18535
subst 18486 18482 18476 18534 18536
+ 18436 1
+ 369 18528
= 18538 18539
spec 18519 18420 18520
spec 18540 51 18541
subst 18475 18483 18477 18537 18542
subst 18475 18477 18467 18481 18543
refl 18471
law 18545
subst 18474 18470 18467 18544 18546
+ 18437 1
+ 5 18538
= 18548 18549
spec 22 18421 15294
spec 18550 51 18551
subst 18466 18471 18468 18547 18552
subst 18466 18468 18458 18469 18553
refl 18462
law 18555
subst 18465 18461 18458 18554 18556
+ 18438 1
+ 5 18548
= 18558 18559
spec 22 18422 15294
spec 18560 51 18561
subst 18457 18462 18459 18557 18562
subst 18457 18459 18449 18460 18563
refl 18453
law 18565
subst 18456 18452 18449 18564 18566
+ 18439 1
+ 5 18558
= 18568 18569
spec 22 18423 15294
spec 18570 51 18571
subst 18448 18453 18450 18567 18572
subst 18448 18450 18425 18451 18573
refl 18444
law 18575
subst 18447 18443 18425 18574 18576
+ 18440 1
+ 51 18568
= 18578 18579
spec 10276 18424 10277
spec 18580 51 18581
subst 18442 18444 18426 18577 18582
s 18425
= 1 18441
+ 18425 0
s 18586
+ 18440 0
s 18588
= 18589 208
add0 18425
law 18591
refl 18587
law 18593
subst 18590 18586 18425 18592 18594
addS 18425 0
law 18596
subst 18442 18587 18584 18595 18597
refl 18433
law 18599
subst 18585 18433 18584 18598 18600
= 18430 208
= 18429 1
* 246 10267
+ 5 369
+ 5 18605
+ 51 18606
* 10003 18607
= 18608 1
+ 1 18420
+ 10267 18610
+ 5 18435
+ 18607 18612
= 18613 1
+ 10266 18610
+ 51 18615
+ 18606 18612
+ 51 18617
= 18618 246
= 18617 1
+ 10265 18610
+ 1 18621
+ 18605 18612
+ 5 18623
= 18624 8
= 18623 1
+ 8824 18610
+ 1 18627
+ 369 18612
+ 5 18629
= 18630 8
spec 10384 18420 10390
refl 18628
law 18633
subst 18631 18627 18422 18632 18634
+ 18605 1
= 18636 10383
spec 22 8824 15294
spec 18637 18610 18638
subst 18626 18628 18423 18635 18639
refl 18622
law 18641
subst 18625 18621 18423 18640 18642
+ 18606 1
+ 5 18636
= 18644 18645
spec 22 10265 15294
spec 18646 18610 18647
subst 18620 18622 18424 18643 18648
refl 18616
law 18650
subst 18619 18615 18424 18649 18651
+ 18607 1
+ 51 18644
= 18653 18654
spec 10276 10266 10277
spec 18655 18610 18656
subst 18614 18616 18425 18652 18657
* 51 10267
* 1 10267
+ 18659 18660
* 51 18607
* 5 18607
+ 18662 18663
= 18664 1
+ 10267 18660
+ 18607 18663
= 18667 18653
= 18663 1
* 1 10266
+ 52 18670
* 5 18606
+ 10292 18672
= 18673 1
+ 1 18670
+ 5 18672
= 18676 8
= 18672 1
* 1 10265
+ 8824 18679
* 5 18605
+ 369 18681
= 18682 1249
* 5 8
+ 369 59
= 18684 18685
spec 73 1 10303
spec 18686 8824 18687
refl 18680
law 18689
subst 18683 18679 18419 18688 18690
spec 18686 10265 18687
subst 18678 18680 18420 18691 18692
refl 18675
law 18694
subst 18677 18670 18420 18693 18695
+ 1 18672
= 18673 18697
refl 18671
law 18699
subst 18698 52 1 10296 18700
subst 18674 18675 18610 18696 18701
spec 10302 10266 10304
subst 18669 18671 18610 18702 18703
refl 18666
law 18705
subst 18668 18660 18610 18704 18706
+ 1 18663
= 18664 18708
= 18662 1
* 51 10266
+ 1233 18711
* 51 18606
+ 1233 18713
= 18714 1
+ 51 18711
+ 51 18713
= 18717 246
= 18713 1
* 51 10265
+ 55 18720
* 51 18605
+ 9651 18722
= 18723 1
+ 1 18720
+ 5 18722
= 18726 8
= 18722 1
* 51 8824
+ 55 18729
* 51 369
+ 9651 18731
= 18732 1
+ 1 18729
+ 5 18731
= 18735 8
spec 56 8824 2137
refl 18734
law 18738
subst 18736 18729 8824 18737 18739
+ 1 18731
= 18732 18741
refl 18730
law 18743
subst 18742 55 1 9704 18744
subst 18733 18734 10265 18740 18745
spec 10333 1 10334
spec 10332 8824 18747
subst 18728 18730 10265 18746 18748
refl 18725
law 18750
subst 18727 18720 10265 18749 18751
+ 1 18722
= 18723 18753
refl 18721
law 18755
subst 18754 55 1 9704 18756
subst 18724 18725 10266 18752 18757
spec 10332 10265 18747
subst 18719 18721 10266 18758 18759
refl 18716
law 18761
subst 18718 18711 10266 18760 18762
+ 1 18713
= 18714 18764
refl 18712
law 18766
subst 18765 1233 51 10324 18767
subst 18715 18716 10267 18763 18768
spec 10329 10266 10335
subst 18710 18712 10267 18769 18770
refl 18661
law 18772
subst 18709 18659 10267 18771 18773
subst 18665 18666 18611 18707 18774
spec 10006 10267 10342
subst 18609 18661 18611 18775 18776
subst 18609 18611 18425 18658 18777
* 246 9299
* 10003 1243
= 18780 10004
refl 18779
law 18782
subst 18781 9299 10267 10358 18783
* 1 1243
= 18429 18785
refl 18427
law 18787
subst 18786 208 246 9711 18788
subst 18603 18779 18604 18784 18789
subst 18603 18604 18425 18778 18790
refl 18428
law 18792
subst 18602 18427 18425 18791 18793
subst 18432 18584 18433 18601 18794
subst 18432 18433 18426 18583 18795
subst 18431 18428 18426 18796 18793
+ 51 246
+ 51 10265
* 18798 18799
+ 51 10003
+ 51 18605
* 18801 18802
= 18803 1
+ 1 18610
+ 51 18805
+ 18799 18806
+ 5 18612
+ 51 18808
+ 18802 18809
= 18810 1
+ 10265 18806
+ 51 18812
+ 18605 18809
+ 51 18814
= 18815 246
= 18814 1
+ 8824 18806
+ 1 18818
+ 369 18809
+ 5 18820
= 18821 8
= 18820 1
+ 8824 18805
+ 51 18824
+ 369 18808
+ 51 18826
= 18827 246
= 18826 1
spec 10384 18610 10390
subst 18829 18628 18423 18635 18830
refl 18825
law 18832
subst 18828 18824 18423 18831 18833
spec 18479 18805 18480
subst 18823 18825 18449 18834 18835
refl 18819
law 18837
subst 18822 18818 18449 18836 18838
spec 18637 18806 18638
subst 18817 18819 18450 18839 18840
subst 18817 18450 18425 18451 18841
refl 18813
law 18843
subst 18816 18812 18425 18842 18844
+ 18802 1
+ 51 18636
= 18846 18847
spec 10276 10265 10277
spec 18848 18806 18849
subst 18811 18813 18426 18845 18850
* 51 18799
* 246 18799
+ 18852 18853
* 51 18802
* 10003 18802
+ 18855 18856
= 18857 1
+ 18799 18853
+ 18802 18856
= 18860 18846
= 18856 1
+ 1 18419
+ 18799 18863
+ 5 18434
+ 18802 18865
= 18866 1
+ 10265 18863
+ 51 18868
+ 18605 18865
+ 51 18870
= 18871 246
= 18870 1
+ 8824 18863
+ 1 18874
+ 369 18865
+ 5 18876
= 18877 8
spec 10384 18419 10390
refl 18875
law 18880
subst 18878 18874 18610 18879 18881
spec 18637 18863 18638
subst 18873 18875 18805 18882 18883
refl 18869
law 18885
subst 18872 18868 18805 18884 18886
spec 18848 18863 18849
subst 18867 18869 18806 18887 18888
* 1 18799
+ 18852 18890
* 5 18802
+ 18855 18892
= 18893 1
+ 18799 18890
+ 18802 18892
= 18896 18846
= 18892 1
+ 52 18679
+ 10292 18681
= 18900 1
+ 1 18679
+ 5 18681
= 18903 8
refl 18902
law 18905
subst 18904 18679 18419 18688 18906
+ 1 18681
= 18900 18908
refl 18899
law 18910
subst 18909 52 1 10296 18911
subst 18901 18902 18863 18907 18912
spec 10302 10265 10304
subst 18898 18899 18863 18913 18914
refl 18895
law 18916
subst 18897 18890 18863 18915 18917
+ 1 18892
= 18893 18919
= 18855 1
+ 1233 18720
+ 1233 18722
= 18923 1
+ 51 18720
+ 51 18722
= 18926 246
refl 18925
law 18928
subst 18927 18720 10265 18749 18929
= 18923 18753
refl 18922
law 18932
subst 18931 1233 51 10324 18933
subst 18924 18925 18799 18930 18934
spec 10329 10265 10335
subst 18921 18922 18799 18935 18936
refl 18891
law 18938
subst 18920 18852 18799 18937 18939
subst 18894 18895 18864 18918 18940
spec 10006 18799 10342
subst 18862 18891 18864 18941 18942
subst 18862 18864 18806 18889 18943
refl 18859
law 18945
subst 18861 18853 18806 18944 18946
+ 1 18856
= 18857 18948
refl 18854
law 18950
subst 18949 18852 18799 18937 18951
subst 18858 18859 18807 18947 18952
* 18801 1
+ 55 10004
= 18954 18955
spec 10007 246 10008
spec 18956 18799 18957
subst 18804 18854 18807 18953 18958
subst 18804 18807 18426 18851 18959
* 208 1
s 18961
* 18798 18962
* 18801 18416
= 18964 18954
= 18416 1
+ 10265 51
+ 18605 51
= 18968 1
+ 1 10360
spec 16725 8824 16727
+ 1 10405
+ 5 10407
= 18973 8
refl 18972
law 18975
subst 18974 10405 10360 10406 18976
spec 18637 51 18638
subst 18969 18972 18970 18977 18978
subst 18969 18970 18799 18971 18979
s 10265
= 1 18968
+ 10265 0
s 18983
+ 18605 0
s 18985
= 18986 208
add0 10265
law 18988
refl 18984
law 18990
subst 18987 18983 10265 18989 18991
addS 10265 0
law 18993
subst 18969 18984 18981 18992 18994
refl 18967
law 18996
subst 18982 18967 18981 18995 18997
= 18416 208
= 18415 1
* 246 1
* 10003 5
= 19002 1
+ 55 8824
+ 9651 369
= 19005 10294
refl 19004
law 19007
subst 19006 55 1 9704 19008
spec 10006 1 10342
subst 19003 19004 10265 19009 19010
= 18415 64
refl 18961
law 19013
subst 19012 208 246 9711 19014
subst 19000 19001 10265 19011 19015
refl 18962
law 19017
subst 18999 18961 10265 19016 19018
subst 18966 18981 18967 18998 19019
subst 18966 18967 18799 18980 19020
refl 18963
law 19022
subst 18965 18962 18799 19021 19023
* 1 18416
= 18417 19025
s 208
= 2351 1
+ 246 51
+ 10003 51
= 19030 1
+ 51 9682
+ 51 9685
= 19033 246
refl 19032
law 19035
subst 19034 9682 246 9684 19036
spec 10275 51 10278
subst 19031 19032 18798 19037 19038
s 246
= 1 19030
+ 246 0
s 19042
+ 10003 0
s 19044
= 19045 208
add0 246
law 19047
refl 19043
law 19049
subst 19046 19042 246 19048 19050
addS 246 0
law 19052
subst 19031 19043 19040 19051 19053
refl 19029
law 19055
subst 19041 19029 19040 19054 19056
= 2351 208
refl 19027
law 19059
subst 19058 208 246 9711 19060
subst 19028 19040 19029 19057 19061
subst 19028 19029 18798 19039 19062
* 19027 18962
refl 19064
law 19065
subst 19026 19027 18798 19063 19066
subst 18418 18963 18800 19024 19067
subst 18418 18800 18426 18960 19068
subst 18418 18426 18428 18797 19069
subst 18414 208 5 8302 19070
mp 18408 18409 19071
intro 19072
mp 18405 2137 19073
intro 19074
gen 19075
mp 211 8295 19076
intro 19077
dne 19078
intro 19079
gen 19080
mp 377 18399 19081
intro 19082
spec 213 1 2137
mp 207 19084 6446
intro 19085
gen 19086
mp 368 19083 19087
intro 19088
imp 346 89
all 19090
= 14043 17
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 646 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
* 208 5
spec 330 19102 2137
spec 19101 17 19103
imp 654 89
all 19105
imp 19106 89
spec 19105 1 2137
imp 14050 654
* 411 1
+ 19110 5
= 19111 542
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 1032 19116
imp 19117 89
imp 19118 1041
all 19119
= 339 549
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
imp 337 19125
imp 19126 89
= 549 348
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
imp 337 19132
imp 19133 89
imp 19127 19134
all 19135
all 19136
spec 359 127 2137
spec 19137 17 19138
spec 19120 5 19139
spec 19109 1 19140
mp 346 19141 2137
mp 355 19108 19142
intro 19143
mp 19107 2137 19144
intro 19145
gen 19146
mp 19091 19104 19147
intro 19148
dne 19149
gen 19150
gen 19151
gen 19152
mp 366 19089 19153
intro 19154
mp 345 2137 14173
intro 19156
dne 19157
mp 337 2137 19158
mp 343 2137 2137
intro 19160
intro 19161
mp 345 2137 19162
intro 19163
dne 19164
spec 494 1 2137
= 1 14186
subst 19167 339 142 2137 14194
subst 4585 339 348 14195 19168
mp 349 19166 19169
intro 19170
mp 496 2137 19171
intro 19172
gen 19173
mp 342 19165 19174
intro 19175
dne 19176
mp 352 19159 19177
intro 19178
intro 19179
gen 19180
gen 19181
gen 19182
gen 19183
mp 360 19155 19184
intro 19185
= 319 183
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 317 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 329 19196
all 19197
= 8308 0
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
imp 8306 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
ind 329
+ 58 0
= 19210 0
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 250 19215
imp 19216 89
spec 19206 0 2137
mp 250 2137 17707
* 208 0
+ 19220 0
= 19221 0
spec 19212 0 2137
* 6 0
+ 19224 0
= 19225 1
mul0 208
law 19227
add0 19220
law 19229
subst 19226 19220 0 19228 19230
mp 19222 19223 19231
intro 19232
mp 19214 19219 19233
intro 19234
mp 19217 19218 19235
intro 19236
mp 19208 19209 19237
+ 601 5
= 19239 313
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 3967 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
mp 323 2137 2137
intro 19250
intro 19251
mp 325 2137 19252
intro 19253
dne 19254
+ 14224 5
= 19256 591
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 4041 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
= 6 313
imp 19267 89
= 10095 591
imp 19269 89
all 19270
imp 19271 89
+ 601 183
= 19273 313
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
imp 19272 19278
imp 19279 89
spec 19264 6 2137
imp 10752 89
imp 19282 10190
imp 4522 19283
spec 225 6 2137
spec 19284 313 19285
mp 10957 19286 2137
mp 19268 19287 2137
mp 19272 2137 19288
+ 318 6
= 19290 183
spec 19275 1 2137
+ 598 183
= 19293 1
s 319
s 14216
= 19296 208
refl 19295
law 19298
subst 19297 319 17 2137 19299
addS 318 5
law 19301
subst 19294 19295 183 19300 19302
mp 19291 19292 19303
intro 19304
mp 19277 19289 19305
intro 19306
mp 19280 19281 19307
intro 19308
mp 19266 2137 19309
intro 19310
+ 601 0
= 19312 313
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
imp 12798 19317
imp 19318 89
spec 19264 0 2137
spec 250 127 2137
mp 12798 2137 19321
* 313 208
+ 19323 0
= 19324 183
spec 19314 208 2137
+ 14630 0
= 19327 1
+ 318 313
= 14476 1
+ 64 1
+ 64 183
= 19331 19332
= 1 591
= 1 183
refl 6
law 19336
subst 19335 6 313 2137 19337
refl 313
law 19339
subst 19334 313 6 19338 19340
+ 58 6
refl 19342
law 19343
subst 19333 6 313 19341 19344
subst 19330 19290 183 19303 19345
mulS 313 1
law 19347
add0 19323
law 19349
subst 19328 19323 19329 19348 19350
subst 19328 19329 183 19346 19351
mp 19325 19326 19352
intro 19353
mp 19316 19322 19354
intro 19355
mp 19319 19320 19356
intro 19357
mp 19266 2137 19358
intro 19359
mp 19268 19311 19360
intro 19361
dne 19362
mp 19266 2137 19363
intro 19364
gen 19365
mp 322 19255 19366
intro 19367
dne 19368
intro 19369
mp 325 2137 14367
intro 19371
dne 19372
mp 317 19370 19373
mp 19249 2137 19374
intro 19375
gen 19376
mp 328 2137 19377
intro 19378
dne 19379
intro 19380
gen 19381
mp 19198 19238 19382
gen 19383
mp 331 19186 19384
intro 19385
imp 10195 298
imp 259 19387
all 19388
imp 19389 302
imp 19390 89
imp 19391 89
imp 259 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 310 19397
all 19398
imp 1479 298
imp 259 19400
all 19401
imp 19402 215
imp 19403 89
imp 19404 89
imp 259 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
ind 310
= 59 183
imp 19412 89
all 19413
imp 19414 89
imp 1479 19415
imp 259 19416
all 19417
imp 117 89
imp 19418 19419
imp 19420 89
imp 19421 89
imp 250 19422
imp 19423 89
spec 19408 208 2137
= 246 0
imp 19426 89
all 19427
imp 19428 89
spec 196 0 2137
spec 3394 1 3395
spec 3393 0 19431
mp 259 19432 2137
mp 1479 19433 2137
mp 19429 19430 19434
intro 19435
dne 19436
intro 19437
intro 19438
gen 19439
mp 19418 2137 19440
mp 117 19441 14025
intro 19442
mp 19421 19219 19443
intro 19444
mp 19424 19425 19445
intro 19446
mp 19410 19411 19447
= 8 591
imp 19449 89
all 19450
imp 19451 89
imp 19452 298
imp 259 19453
all 19454
imp 19455 3237
imp 19456 89
imp 19457 89
imp 259 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
* 5 183
= 246 19464
imp 19465 89
all 19466
imp 19467 89
* 17 313
= 59 19469
imp 19470 89
all 19471
imp 19472 89
imp 10195 19473
imp 259 19474
all 19475
= 128 19464
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 19476 19481
imp 19482 89
imp 19483 89
imp 19468 19484
imp 19485 89
spec 19461 10352 2137
spec 266 1 2137
spec 265 6 19488
mp 259 19489 2137
spec 250 5 2137
mp 8255 19490 19491
mp 19468 2137 19492
imp 19335 89
spec 4854 183 4856
imp 393 446
imp 259 19496
spec 19497 1 2137
mp 259 19498 2137
spec 281 17 5639
spec 224 183 9409
mp 10195 19501 2137
mp 19494 19502 2137
mp 317 19500 19503
mp 294 19499 19504
mp 298 19495 19505
mp 19473 2137 19506
intro 19507
= 64 19464
spec 19471 5 2137
= 4761 19469
subst 1205 1 183 2137 3233
* 1 313
= 318 19513
spec 66 183 2137
spec 19514 5 19515
subst 19511 183 1 19512 19516
mp 19509 19510 19517
intro 19518
mp 19473 2137 19519
intro 19520
mp 19494 19508 19521
intro 19522
dne 19523
intro 19524
intro 19525
gen 19526
mp 19476 2137 19527
= 8 19464
imp 19529 89
all 19530
imp 19531 89
spec 2522 10352 2536
mp 136 19533 2137
spec 289 1 2137
spec 288 6 19535
mp 8255 19536 19491
mp 19532 19534 19537
mp 19480 19528 19538
intro 19539
mp 19483 19493 19540
intro 19541
mp 19486 19487 19542
intro 19543
intro 19544
mp 136 2137 2137
intro 19546
intro 19547
mp 303 2137 19548
intro 19549
dne 19550
mp 136 19545 19551
intro 19552
mp 301 2137 2137
intro 19554
intro 19555
mp 303 2137 19556
intro 19557
dne 19558
mp 301 19553 19559
intro 19560
mp 304 2137 2137
intro 19562
intro 19563
mp 306 2137 19564
intro 19565
dne 19566
mp 304 19561 19567
intro 19568
mp 306 2137 13517
intro 19570
dne 19571
mp 259 19569 19572
intro 19573
mp 307 19574 2137
mp 19463 2137 19575
intro 19576
gen 19577
mp 309 2137 19578
intro 19579
dne 19580
intro 19581
gen 19582
mp 19399 19448 19583
gen 19584
mp 312 19386 19585
intro 19586
+ 4869 1
= 19588 69
imp 19589 89
all 19590
imp 19591 89
= 25 4869
imp 19593 89
all 19594
imp 19595 89
= 128 16130
imp 19597 89
all 19598
imp 19599 89
+ 16130 1
= 19601 5
imp 19602 89
all 19603
imp 19604 89
imp 19605 136
imp 19600 19606
spec 14856 10292 14857
spec 19607 59 19608
= 5 10292
spec 14721 10292 14722
= 1 4869
refl 10292
law 19613
subst 19612 10292 5 9016 19614
mp 19610 19611 19615
mp 19596 19609 19616
= 19601 163
imp 19618 89
all 19619
imp 19620 89
imp 259 19621
imp 3741 19622
= 162 761
imp 19624 89
all 19625
imp 19626 89
imp 123 19627
imp 9193 19628
all 19629
spec 9123 5 9124
spec 19630 51 19631
spec 19623 1 19632
mp 5531 19633 5553
mp 259 19634 2137
mp 19592 19617 19635
intro 19636
gen 19637
gen 19638
mp 290 19587 19639
intro 19640
+ 3291 1
= 19642 9685
imp 19643 89
all 19644
imp 19645 89
= 7803 18
imp 19647 89
all 19648
imp 19649 89
imp 19650 2520
all 19651
spec 181 5 2137
spec 19652 1 19653
spec 179 51 19654
= 184 9685
imp 19656 89
all 19657
imp 19658 89
= 19642 183
imp 19660 89
all 19661
imp 19662 89
+ 3296 1
= 19664 313
imp 19665 89
all 19666
imp 19667 89
= 19664 5
imp 19669 89
all 19670
imp 19671 89
imp 4522 19672
imp 19668 19673
+ 10015 1
= 19675 17
imp 19676 89
all 19677
imp 19678 89
= 19675 5
imp 19680 89
all 19681
imp 19682 89
imp 123 19683
imp 19679 19684
all 19685
spec 140 9685 2137
spec 19686 6 19687
spec 19674 9682 19688
= 9685 6
imp 10754 19672
spec 125 9685 2137
spec 19691 6 19692
subst 19335 6 10003 10765 19337
subst 10754 10003 6 19694 10602
mp 19690 19693 19695
mp 19663 19689 19696
= 7 9685
imp 19698 89
all 19699
imp 19700 89
spec 8940 9682 8945
mp 188 19702 2137
= 208 9682
spec 9677 9682 9678
subst 9686 9682 246 9684 9701
subst 9676 246 9682 19706 9711
mp 19704 19705 19707
mp 19701 19703 19708
mp 19659 19697 19709
mp 19646 19655 19710
intro 19711
gen 19712
gen 19713
mp 283 19641 19714
intro 19715
= 1620 378
imp 19717 89
all 19718
imp 19719 89
* 127 64
= 19721 69
spec 19718 64 2137
* 142 1069
= 19724 1
* 268 5
* 761 17
= 19727 4761
refl 19726
law 19729
subst 19728 268 17 2137 19730
= 1 19727
spec 5462 5 5463
subst 19732 19726 19721 19733 19730
subst 19725 19726 69 19731 19734
mp 19722 19723 19735
intro 19736
mp 19720 2137 19737
intro 19738
gen 19739
mp 271 2137 19740
intro 19741
dne 19742
intro 19743
gen 19744
gen 19745
gen 19746
mp 280 19716 19747
intro 19748
+ 1233 1
= 19750 69
imp 19751 89
all 19752
imp 19753 89
= 19750 5
imp 19755 89
all 19756
imp 19757 89
imp 19758 259
imp 1237 19759
spec 3394 1233 3395
spec 19760 59 19761
= 51 1233
imp 4679 259
spec 125 51 2137
spec 19764 1233 19765
mp 19763 19766 10461
mp 1237 19762 19767
= 19750 163
imp 19769 89
all 19770
imp 19771 89
imp 259 19772
imp 523 19773
= 14902 761
imp 19775 89
all 19776
imp 19777 89
imp 123 19778
imp 389 19779
all 19780
spec 14917 5 14918
spec 19781 51 19782
spec 19774 1 19783
mp 255 19784 2137
mp 259 19785 2137
mp 19754 19768 19786
intro 19787
intro 19788
gen 19789
gen 19790
mp 267 19749 19791
intro 19792
gen 8263
mp 251 19793 19794
intro 19795
= 236 235
= 235 3631
imp 19798 5690
imp 9098 19799
= 3631 236
imp 19801 767
imp 2520 19802
all 19803
spec 241 5 2137
spec 19804 17 19805
spec 19800 1 19806
mp 405 19807 9132
* 127 6
= 1 19809
refl 235
law 19811
subst 19810 235 236 2137 19812
mp 19797 19808 19813
subst 1399 5 17 19814 4689
mp 37 2137 19815
intro 19816
imp 147 3634
imp 2527 3638
all 19819
spec 241 17 2137
spec 19820 5 19821
spec 19818 1 19822
mp 132 19823 2137
mp 237 19824 2137
mp 37 2137 19825
intro 19826
mp 9128 19817 19827
intro 19828
dne 19829
intro 19830
gen 19831
gen 19832
gen 19833
mp 245 19796 19834
intro 19835
= 10352 0
= 142 143
= 1 10018
refl 3301
law 19840
subst 19839 3301 127 6005 19841
subst 19838 0 1 6444 19842
subst 2744 128 17 2137 19843
intro 19844
= 19331 0
= 15963 0
imp 19847 206
spec 233 64 2137
spec 19848 1 19849
+ 1069 5
= 19851 1
= 1 19464
mulS 1 5
law 19854
refl 10352
law 19856
subst 19853 10352 19331 19855 19857
subst 19852 10352 0 2137 19858
mp 19846 19850 19859
mp 206 19845 19860
intro 19861
+ 19809 10352
+ 19809 0
= 19863 19864
+ 1 19464
= 19866 9688
= 19464 0
imp 19867 19868
+ 1 19469
= 19870 13
= 19469 5
imp 19871 19872
all 19873
spec 46 10352 2137
spec 19874 0 19875
spec 19869 19809 19876
* 142 183
+ 19878 19464
= 19879 1
* 128 6
* 7674 183
= 19882 1
* 17 6
* 127 183
= 19885 1
+ 19878 0
= 1 19887
add0 19809
law 19889
refl 19864
law 19891
subst 19888 19864 19809 19890 19892
= 1 19878
refl 19809
law 19895
subst 19894 19809 19884 2137 19896
subst 19886 19809 19864 19893 19897
= 19882 10769
refl 19881
law 19900
subst 19899 128 17 2137 19901
subst 19883 19884 19864 19898 19902
+ 3646 127
+ 64 19904
+ 1 19905
= 1 19882
* 3292 10003
+ 5 142
* 19909 3288
= 19910 1
+ 1 64
+ 19912 19904
+ 17953 1
+ 5 15963
= 19914 19915
spec 22 64 15294
spec 19916 19904 19917
* 1 10003
* 127 10003
+ 19919 19920
* 5 3288
* 142 3288
+ 19922 19923
= 19924 1
+ 19912 19920
+ 17953 19923
= 19927 19914
= 19923 1
+ 127 3646
spec 6912 3646 6913
+ 16130 163
+ 4901 161
= 19933 1
+ 127 163
+ 142 161
= 19936 143
refl 19935
law 19938
subst 19937 163 3646 3651 19939
= 19933 9993
spec 53 127 2137
refl 19932
law 19943
subst 19941 16130 127 19942 19944
subst 19934 19935 19930 19940 19945
* 142 246
+ 4901 1620
= 19947 19948
spec 18020 51 18021
spec 19949 5 19950
subst 19929 19932 19930 19946 19951
subst 19929 19930 19904 19931 19952
refl 19926
law 19954
subst 19928 19920 19904 19953 19955
+ 1 19923
= 19924 19957
= 19922 1
+ 52 64
+ 10292 1069
+ 1 1069
= 19961 19962
refl 19960
law 19964
subst 19963 52 1 10296 19965
spec 10302 5 10304
subst 19959 19960 19912 19966 19967
refl 19921
law 19969
subst 19958 19919 19912 19968 19970
subst 19925 19926 19913 19956 19971
* 19909 1
+ 59 1620
= 19973 19974
spec 79 127 15415
spec 19975 10003 19976
subst 19911 19921 19913 19972 19977
subst 19911 19913 19906 19918 19978
* 3292 6
* 19909 183
= 19981 19973
refl 19980
law 19983
subst 19982 6 10003 10765 19984
spec 6912 1 6913
subst 19899 128 3292 19986 19901
subst 19883 19980 19908 19985 19987
subst 19883 19908 19906 19979 19988
subst 19907 19881 19906 19989 19901
+ 19904 19912
+ 945 142
+ 19992 17953
= 19993 1
+ 64 127
+ 1 19995
+ 3646 19996
+ 1069 142
+ 5 19998
+ 945 19999
= 20000 1
+ 3646 19995
+ 1 20002
+ 945 19998
+ 5 20004
= 20005 8
+ 945 15963
+ 1069 9838
= 20007 20008
spec 18126 64 18127
spec 20009 127 20010
refl 20003
law 20012
subst 20006 20002 19905 20011 20013
spec 18126 1 18127
spec 17204 19995 20015
subst 20001 20003 19906 20014 20016
+ 127 19912
+ 3646 20018
+ 142 17953
+ 945 20020
= 20021 9838
= 20020 1
+ 127 64
+ 1 20024
+ 142 1069
+ 5 20026
= 20027 8
spec 6912 64 6913
refl 20025
law 20030
subst 20028 20024 19995 20029 20031
spec 15737 64 15738
subst 20023 20025 19996 20032 20033
refl 20019
law 20035
subst 20022 20018 19996 20034 20036
+ 19992 1
+ 945 143
= 20038 20039
+ 5012 5
+ 20041 1
= 20042 18122
all 20043
spec 23 3646 2137
spec 20044 127 20045
spec 20040 19912 20046
subst 19994 20019 19997 20037 20047
subst 19994 19997 19906 20017 20048
+ 19904 10352
+ 19992 19464
= 20051 20038
= 19464 1
= 19464 59
subst 20054 6 10003 10765 19857
subst 20053 19919 19912 19968 20055
refl 20050
law 20057
subst 20052 10352 19912 20056 20058
= 19879 19866
= 19878 1
= 19878 1620
subst 20062 6 10003 10765 19896
subst 20061 19920 19904 19953 20063
refl 19863
law 20065
subst 20060 19809 19904 20064 20066
subst 19880 20050 19991 20059 20067
subst 19880 19991 19906 20049 20068
subst 19880 19906 19881 19990 20069
subst 19880 19881 19864 19903 20070
mp 19865 19877 20071
mp 19837 19862 20072
mp 3633 2137 20073
intro 20074
gen 20075
mp 131 2137 20076
intro 20077
dne 20078
intro 20079
intro 20080
gen 20081
gen 20082
gen 20083
mp 242 19836 20084
intro 20085
+ 5 208
= 20087 0
= 208 0
imp 20088 20089
imp 232 20090
all 20091
= 9688 0
imp 20093 6424
ind 232
mp 20094 20095 6440
= 9 0
nz 8
law 20098
s 18
= 20100 1
+ 17 6
= 1 20102
addS 5 1
law 20104
refl 20087
law 20106
subst 20103 20087 9 20105 20107
subst 20101 20087 0 2137 20108
mp 20097 20099 20109
intro 20110
dne 20111
intro 20112
intro 20113
gen 20114
mp 20092 20096 20115
gen 20116
mp 234 20086 20117
intro 20118
spec 8943 1 8944
spec 4524 5 20120
spec 13885 1 13886
mp 123 20122 2137
mp 202 20123 2137
mp 201 20121 20124
mp 219 20125 2137
mp 9589 9590 20126
intro 20127
dne 20128
intro 20129
intro 20130
gen 20131
gen 20132
mp 230 20119 20133
intro 20134
mp 207 19084 2137
spec 1292 1 2137
+ 591 5
= 20138 1
= 1 148
refl 150
law 20141
subst 20140 150 17 2137 20142
subst 1501 17 150 20143 2970
= 20138 143
+ 51 3292
+ 127 208
+ 142 6
= 1 20148
= 20148 1
+ 127 246
+ 142 10003
= 20152 1
+ 51 128
+ 51 7674
= 20155 246
refl 20154
law 20157
subst 20156 128 3292 19986 20158
+ 142 246
+ 51 143
= 20160 20161
spec 15727 51 15728
spec 20162 1 20163
subst 20153 20154 20146 20159 20164
= 20148 143
refl 20147
law 20167
subst 20166 208 246 9711 20168
subst 20150 20151 20146 20165 20169
subst 20149 20147 20146 20170 20168
+ 9979 1
+ 9981 5
= 20173 1
+ 9981 1
= 20175 20161
spec 10276 127 10277
spec 20176 1 20177
subst 20174 20154 20146 20159 20178
= 20138 13
refl 695
law 20181
subst 20180 313 9979 10030 20182
subst 20139 20172 20146 20179 20183
subst 20139 20146 20147 20171 20184
subst 20145 208 5 8302 20185
subst 20139 150 17 20144 20186
mp 4515 20137 20187
intro 20188
mp 1294 2137 20189
intro 20190
gen 20191
mp 211 20136 20192
intro 20193
dne 20194
mp 4518 2137 20195
intro 20196
= 127 128
= 1 3301
refl 3299
law 20200
subst 20199 3299 17 3305 20201
subst 20198 0 1 6444 20202
subst 2904 25 5 2137 20203
mp 37 2137 20204
intro 20205
dne 20206
mp 4518 2137 20207
intro 20208
mp 207 20197 20209
intro 20210
dne 20211
mp 4518 2137 20212
intro 20213
gen 20214
mp 122 2137 20215
intro 20216
dne 20217
intro 20218
intro 20219
gen 20220
gen 20221
mp 226 20135 20222
intro 20223
= 8 183
imp 20225 89
all 20226
imp 20227 89
imp 1160 20228
all 20229
imp 221 20230
all 20231
imp 112 89
imp 20233 1479
all 20234
ind 221
mp 112 2137 6378
intro 20237
dne 20238
intro 20239
gen 20240
mp 20235 20236 20241
spec 189 17 8698
spec 9129 1 2137
imp 665 12820
spec 190 17 2137
spec 20245 1 20246
mp 136 20247 2137
subst 2433 208 5 8302 20248
mp 4518 2137 20249
intro 20250
mp 302 20244 20251
mp 294 20243 20252
subst 19452 208 5 8302 20253
mp 5562 2137 20254
intro 20255
gen 20256
mp 211 20136 20257
intro 20258
dne 20259
mp 20228 2137 20260
intro 20261
spec 112 6 2137
subst 10195 0 1 6444 20263
mp 20228 2137 20264
intro 20265
mp 207 20262 20266
intro 20267
dne 20268
intro 20269
gen 20270
intro 20271
gen 20272
mp 20232 20242 20273
mp 222 20224 20274
intro 20275
imp 20089 89
= 6 208
imp 20278 89
all 20279
imp 20280 89
imp 20277 20281
imp 213 20282
all 20283
imp 6424 89
= 0 208
imp 20286 89
all 20287
imp 20288 89
imp 20285 20289
ind 213
mp 6424 2137 5662
intro 20292
dne 20293
intro 20294
mp 20290 20291 20295
= 208 208
spec 20279 1 2137
refl 208
law 20299
mp 20297 20298 20300
intro 20301
intro 20302
intro 20303
gen 20304
mp 20284 20296 20305
mp 214 20276 20306
intro 20307
mp 201 20121 2137
spec 125 1 2137
spec 124 5 20310
subst 1399 5 1 2137 4689
mp 1205 20311 20312
mp 219 20309 20313
mp 9589 9590 20314
intro 20315
intro 20316
gen 20317
gen 20318
mp 205 20308 20319
intro 20320
nz 1
law 20322
= 20087 6827
+ 1 6
= 20325 9688
= 6 0
imp 20326 20327
+ 1 183
= 20329 13
= 183 5
imp 20330 20331
all 20332
spec 46 208 2137
spec 20333 0 20334
spec 20328 5 20335
= 20102 1
= 1 3299
refl 6827
law 20339
subst 20338 6827 5 6829 20340
subst 17718 5 6827 20341 2137
+ 17 10003
= 20343 1
spec 10591 1 10597
subst 20344 10274 17715 17725 20345
= 20102 25
subst 20347 208 246 9711 20107
subst 20337 16724 17715 20346 20348
subst 20337 17715 7 17733 20349
subst 20337 7 6827 20342 20350
mp 20324 20336 20351
mp 20089 20323 20352
mp 89 2137 20353
intro 20354
gen 20355
mp 194 2137 20356
intro 20357
dne 20358
intro 20359
gen 20360
mp 197 20321 20361
intro 20362
spec 8936 1 2137
+ 313 5
= 20365 208
= 1 150
refl 25
law 20368
subst 20367 25 5 2137 20369
subst 1399 5 25 20370 4689
= 20365 1
+ 51 42
s 25
s 150
= 1 20375
= 20375 1
+ 42 51
+ 7294 51
= 20379 1
+ 1 3288
spec 16725 17 16727
+ 1 3291
+ 5 3296
= 20384 8
refl 20383
law 20386
subst 20385 3291 3288 3295 20387
+ 7294 1
= 20389 10593
spec 22 17 15294
spec 20390 51 20391
subst 20380 20383 20381 20388 20392
subst 20380 20381 20373 20382 20393
s 42
= 1 20379
+ 42 0
s 20397
+ 7294 0
s 20399
= 20400 208
add0 42
law 20402
refl 20398
law 20404
subst 20401 20397 42 20403 20405
addS 42 0
law 20407
subst 20380 20398 20395 20406 20408
refl 20378
law 20410
subst 20396 20378 20395 20409 20411
= 20375 208
refl 20374
law 20414
subst 20413 25 42 7329 20415
subst 20377 20395 20378 20412 20416
subst 20377 20378 20373 20394 20417
subst 20376 20374 20373 20418 20415
+ 9979 5
= 20420 1
+ 51 150
= 20422 246
refl 10590
law 20424
subst 20423 25 42 7329 20425
= 20172 20154
spec 10276 17 10277
spec 20427 1 20428
subst 20421 10590 20373 20426 20429
= 20365 13
refl 184
law 20432
subst 20431 183 3288 3323 20433
subst 20372 10710 20373 20430 20434
subst 20372 20373 20374 20419 20435
subst 20366 25 5 20371 20436
mp 185 20364 20437
intro 20438
mp 8938 2137 20439
intro 20440
gen 20441
mp 122 2137 20442
intro 20443
dne 20444
intro 20445
gen 20446
gen 20447
mp 191 20363 20448
intro 20449
spec 145 1 2137
+ 128 5
= 20452 18
= 7803 128
= 7674 127
imp 20454 20455
= 13041 8
= 13040 5
imp 20457 20458
all 20459
spec 40 128 2137
spec 20460 17 20461
spec 20456 5 20462
+ 7674 17
= 20464 1
+ 1 7294
+ 148 5
= 1 20467
= 20467 1
+ 7593 5
= 20470 1
+ 5 3292
spec 32 127 15587
+ 17 7674
= 20474 25
refl 10593
law 20476
subst 20475 128 3292 19986 20477
+ 7593 1
+ 17 143
= 20479 20480
spec 10610 127 10611
spec 20481 1 20482
subst 20471 10593 20472 20478 20483
subst 20471 20472 20466 20473 20484
= 20467 13
refl 174
law 20487
subst 20486 150 7294 7618 20488
subst 20469 20389 20466 20485 20489
subst 20468 174 20466 20490 20488
+ 3292 5
+ 19909 17
= 20493 1
+ 1 150
+ 5 148
= 20496 8
refl 20495
law 20498
subst 20497 150 7294 7618 20499
+ 19909 1
= 20501 15736
spec 22 127 15294
spec 20502 5 20503
subst 20494 20495 20466 20500 20504
= 20464 42
refl 20452
law 20507
subst 20506 128 3292 19986 20508
subst 20465 20492 20466 20505 20509
subst 20465 20466 174 20491 20510
subst 20465 174 18 2137 20511
mp 20453 20463 20512
mp 129 20451 20513
intro 20514
mp 147 2137 20515
intro 20516
gen 20517
mp 177 2137 20518
intro 20519
dne 20520
intro 20521
gen 20522
gen 20523
gen 20524
mp 182 20450 20525
intro 20526
= 9920 161
imp 20528 89
all 20529
imp 20530 89
= 9932 5315
imp 20532 89
all 20533
imp 20534 89
+ 3646 1620
+ 5315 20536
= 20537 161
spec 20533 20536 2137
+ 945 64
+ 9786 20540
= 20541 3099
= 1 15145
refl 505
law 20544
subst 20543 505 142 2137 20545
subst 3526 142 505 20546 12961
* 15145 5
+ 945 20548
+ 9786 20549
* 15145 1
= 20550 20551
= 1 7674
refl 128
law 20554
subst 20553 128 17 2137 20555
subst 1501 17 128 20556 2970
= 20550 1
+ 3646 5012
+ 5332 20559
+ 64 20560
* 505 128
* 15145 7674
= 1 20563
= 20563 1
+ 5 394
* 20566 3292
+ 17 542
* 20568 19909
= 20569 1
+ 64 3646
+ 5332 5012
+ 20571 20572
+ 1069 945
+ 7045 5022
+ 20574 20575
= 20576 1
+ 3646 20572
+ 64 20578
+ 945 20575
+ 1069 20580
= 20581 15963
+ 945 15226
+ 7045 9838
= 20583 20584
spec 18126 5332 18127
spec 20585 5012 20586
refl 20579
law 20588
subst 20582 20578 20560 20587 20589
+ 20574 1
= 20591 20008
spec 16077 3646 16078
spec 20592 20572 20593
subst 20577 20579 20561 20590 20594
* 5 3292
* 394 3292
+ 20596 20597
* 17 19909
* 542 19909
+ 20599 20600
= 20601 1
+ 20571 20597
+ 20574 20600
= 20604 20591
= 20600 1
+ 1588 5315
+ 5175 9786
= 20608 1
+ 5332 5315
+ 7045 9786
= 20611 15226
spec 15799 127 15800
refl 20610
law 20614
subst 20612 5315 5012 20613 20615
+ 1 9786
= 20608 20617
refl 20607
law 20619
subst 20618 1588 5332 15801 20620
subst 20609 20610 20572 20616 20621
* 542 8
+ 5175 4063
= 20623 20624
spec 8089 1 8090
spec 20625 127 20626
subst 20606 20607 20572 20622 20627
refl 20603
law 20629
subst 20605 20597 20572 20628 20630
+ 1 20600
= 20601 20632
= 20599 1
+ 59 3646
+ 69 945
= 20636 9839
refl 20635
law 20638
subst 20637 59 64 4764 20639
spec 15359 1 15360
spec 72 127 20641
subst 20634 20635 20571 20640 20642
refl 20598
law 20644
subst 20633 20596 20571 20643 20645
subst 20602 20603 20573 20631 20646
* 20568 1
+ 70 4063
= 20648 20649
* 150 1
+ 268 59
= 20651 20652
all 20653
spec 80 5 2137
spec 20654 394 20655
spec 20650 3292 20656
subst 20570 20598 20573 20647 20657
subst 20570 20573 20561 20595 20658
* 20566 128
* 20568 7674
= 20661 20648
refl 20660
law 20663
subst 20662 128 3292 19986 20664
* 1 7674
= 20563 20666
spec 7398 5 7399
refl 20562
law 20669
subst 20667 505 20566 20668 20670
subst 20565 20660 20567 20665 20671
subst 20565 20567 20561 20659 20672
subst 20564 20562 20561 20673 20670
+ 5332 3646
+ 64 20675
+ 5012 20676
+ 7045 945
+ 1069 20678
+ 5022 20679
= 20680 1
+ 5012 20675
+ 64 20682
+ 5022 20678
+ 1069 20684
= 20685 15963
= 20684 1
+ 5012 3646
+ 5332 20688
+ 5022 945
+ 7045 20690
= 20691 15226
+ 5022 1
+ 1 5022
= 20693 20694
spec 15 5012 2137
spec 20695 3646 20696
refl 20689
law 20698
subst 20692 20688 20559 20697 20699
+ 5022 15226
+ 7045 20693
= 20701 20702
+ 5125 8
+ 5125 1
+ 5 20705
= 20704 20706
all 20707
spec 34 5012 2137
spec 20708 5332 20709
spec 20703 3646 20710
subst 20687 20689 20560 20700 20711
refl 20683
law 20713
subst 20686 20682 20560 20712 20714
+ 5022 15963
+ 1069 20693
= 20716 20717
spec 20708 64 20709
spec 20718 20675 20719
subst 20681 20683 20561 20715 20720
* 505 1
+ 3646 20722
+ 5012 20723
+ 5022 20549
= 20725 20693
= 20549 1
+ 64 5332
+ 3646 20728
+ 1069 7045
+ 945 20730
= 20731 1
+ 3646 5332
+ 64 20733
+ 945 7045
+ 1069 20735
= 20736 15963
spec 9840 5332 9841
refl 20734
law 20739
subst 20737 20733 20675 20738 20740
spec 20009 5332 20010
subst 20732 20734 20676 20741 20742
= 20549 9838
= 20548 1
* 20566 1
* 20568 5
= 20747 1
+ 59 1588
+ 69 5175
= 20750 1
+ 64 1588
+ 1069 5175
= 20753 15963
refl 20752
law 20755
subst 20754 1588 5332 15801 20756
= 20750 8058
refl 20749
law 20759
subst 20758 59 64 4764 20760
subst 20751 20752 20728 20757 20761
spec 20650 1 20656
subst 20748 20749 20728 20762 20763
= 20548 64
refl 20722
law 20766
subst 20765 505 20566 20668 20767
subst 20745 20746 20728 20764 20768
refl 20723
law 20770
subst 20744 20722 20728 20769 20771
subst 20727 20729 20676 20743 20772
refl 20724
law 20774
subst 20726 20723 20676 20773 20775
+ 1 20549
= 20550 20777
+ 5315 20723
refl 20779
law 20780
subst 20778 5315 5012 20613 20781
subst 20558 20724 20677 20776 20782
subst 20558 20677 20561 20721 20783
subst 20558 20561 20562 20674 20784
subst 20552 128 17 20557 20785
subst 20542 505 142 20547 20786
mp 20538 20539 20787
intro 20788
mp 20535 2137 20789
intro 20790
gen 20791
mp 131 2137 20792
intro 20793
dne 20794
mp 20531 2137 20795
intro 20796
gen 20797
mp 146 2137 20798
intro 20799
dne 20800
intro 20801
intro 20802
gen 20803
gen 20804
gen 20805
gen 20806
mp 173 20527 20807
intro 20808
+ 394 127
+ 20810 1
= 20811 148
imp 20812 89
all 20813
imp 20814 89
+ 542 142
+ 20816 1
= 20817 20810
imp 20818 89
all 20819
imp 20820 89
+ 20810 8
= 20822 148
spec 20819 8 2137
+ 20816 18
= 20825 3292
+ 15145 1
= 20825 20827
= 20825 1
+ 127 394
+ 5 20830
+ 1 20831
+ 505 128
+ 15145 7674
= 1 20834
= 20834 1
+ 20566 3292
+ 20568 19909
= 20838 1
+ 1 20830
+ 5 20840
spec 32 20830 15587
+ 394 3292
+ 5 20843
+ 542 19909
+ 17 20845
= 20846 25
= 20845 1
+ 1 20810
+ 5 20816
= 20850 8
spec 7398 127 7399
refl 20849
law 20853
subst 20851 20810 20830 20852 20854
+ 549 8
+ 5 7527
= 20856 20857
all 20858
spec 34 394 2137
spec 20859 1 20860
spec 7285 127 20861
subst 20848 20849 20840 20855 20862
refl 20844
law 20864
subst 20847 20843 20840 20863 20865
+ 20568 1
+ 17 4136
= 20867 20868
spec 10610 394 10611
spec 20869 3292 20870
subst 20839 20844 20841 20866 20871
subst 20839 20841 20832 20842 20872
+ 20566 128
+ 20568 7674
= 20875 20867
refl 20874
law 20877
subst 20876 128 3292 19986 20878
+ 1 7674
= 20834 20880
refl 20833
law 20882
subst 20881 505 20566 20668 20883
subst 20836 20874 20837 20879 20884
subst 20836 20837 20832 20873 20885
subst 20835 20833 20832 20886 20883
+ 20830 13
+ 142 542
+ 20889 7742
= 20890 1
+ 1 20566
+ 127 20892
+ 5 20568
+ 142 20894
= 20895 1
+ 127 20566
+ 1 20897
+ 142 20568
+ 5 20899
= 20900 8
+ 142 25
= 20902 20480
spec 15727 5 15728
spec 20903 394 20904
refl 20898
law 20906
subst 20901 20897 20831 20905 20907
spec 15737 20566 15738
subst 20896 20898 20832 20908 20909
+ 394 13
+ 127 20911
+ 542 7742
+ 142 20913
= 20914 143
= 20913 1
+ 1 505
+ 5 15145
= 20918 8
refl 20917
law 20920
subst 20919 505 20566 20668 20921
spec 7285 5 20861
subst 20916 20917 20892 20922 20923
refl 20912
law 20925
subst 20915 20911 20892 20924 20926
+ 20889 1
+ 142 4136
= 20928 20929
= 7814 15724
all 20931
spec 23 127 2137
spec 20932 394 20933
spec 20930 13 20934
subst 20891 20912 20893 20927 20935
subst 20891 20893 20832 20910 20936
+ 20830 8
+ 20889 18
= 20939 20928
refl 20938
law 20941
subst 20940 8 13 7764 20942
+ 1 18
= 20825 20944
refl 20822
law 20946
subst 20945 20810 20830 20852 20947
subst 20829 20938 20888 20943 20948
subst 20829 20888 20832 20937 20949
subst 20829 20832 20833 20887 20950
subst 20828 128 17 20557 20951
subst 20826 505 142 20547 20952
mp 20823 20824 20953
intro 20954
mp 20821 2137 20955
intro 20956
gen 20957
mp 131 2137 20958
intro 20959
dne 20960
mp 20815 2137 20961
intro 20962
gen 20963
mp 146 2137 20964
intro 20965
dne 20966
intro 20967
intro 20968
gen 20969
gen 20970
gen 20971
gen 20972
mp 160 20809 20973
intro 20974
= 15735 17
spec 9113 8 2137
+ 394 18
= 20978 1
= 20978 13
= 1 13040
subst 20981 7674 127 2137 13181
subst 3462 127 7674 20982 12261
+ 1 19909
+ 13040 5
= 1 20985
= 20985 1
+ 13365 5
= 20988 1
+ 5 6911
spec 32 142 15587
+ 17 505
= 20992 25
spec 7037 1 7038
refl 15736
law 20995
subst 20993 143 6911 20994 20996
+ 13365 1
+ 17 2523
= 20998 20999
spec 10610 142 10611
spec 21000 1 21001
subst 20989 15736 20990 20997 21002
subst 20989 20990 20984 20991 21003
= 20985 13
spec 7037 5 7038
refl 7803
law 21007
subst 21005 7674 19909 21006 21008
subst 20987 20501 20984 21004 21009
subst 20986 7803 20984 21010 21008
+ 142 13
+ 394 7742
= 21013 1
+ 5 13040
= 21015 8
refl 20880
law 21017
subst 21016 7674 19909 21006 21018
spec 7286 1 7287
spec 15726 5 21020
subst 21014 20880 20984 21019 21021
= 20978 2523
refl 15735
law 21024
subst 21023 8 13 7764 21025
subst 20979 21012 20984 21022 21026
subst 20979 20984 7803 21011 21027
subst 20980 7674 127 20983 21028
subst 20979 128 17 20557 21029
mp 20976 20977 21030
intro 21031
mp 9115 2137 21032
intro 21033
gen 21034
mp 131 2137 21035
intro 21036
dne 21037
mp 2520 2137 21038
intro 21039
gen 21040
mp 131 2137 21041
intro 21042
dne 21043
intro 21044
intro 21045
gen 21046
gen 21047
gen 21048
mp 141 20975 21049
intro 21050
= 6827 1
spec 121 0 2137
= 3299 1
subst 21054 5 1 2137 6829
mp 21052 21053 21055
intro 21056
intro 21057
gen 21058
gen 21059
mp 126 21051 21060
intro 21061
= 9682 208
spec 115 51 2137
= 1 6
subst 21065 208 246 9711 20300
subst 9687 246 208 21066 9684
mp 21063 21064 21067
intro 21068
gen 21069
mp 118 21062 21070
intro 21071
spec 110 1 2137
mp 3 21073 6123
intro 21074
gen 21075
mp 113 21072 21076
intro 21077
= 9688 1
spec 105 0 2137
mp 21079 21080 9693
intro 21081
gen 21082
mp 108 21078 21083
intro 21084
* 1 0
= 21086 0
spec 100 0 2137
mul0 1
law 21089
mp 21087 21088 21090
intro 21091
gen 21092
mp 103 21085 21093
intro 21094
spec 95 1 2137
mp 56 21096 9704
intro 21097
gen 21098
mp 98 21095 21099
intro 21100
spec 90 51 2137
mp 53 21102 10296
intro 21103
gen 21104
mp 93 21101 21105
intro 21106
* 69 208
* 17 236
= 21108 21109
imp 84 21110
all 21111
* 59 0
* 5 21086
= 21113 21114
ind 84
* 69 0
= 21117 1
= 5993 70
= 1 6426
refl 21086
law 21121
subst 21120 21086 0 21090 21122
refl 6426
law 21124
subst 21119 0 21086 21123 21125
= 1 5993
mul0 5
law 21128
subst 21127 6426 0 21129 21125
subst 3621 6426 21114 21126 21130
mul0 59
law 21132
subst 21118 0 21114 21131 21133
mp 21115 21116 21134
* 378 6
= 21136 1
+ 82 69
* 378 5
+ 21139 378
= 21140 1
+ 83 69
+ 18341 378
= 21143 1
+ 59 5
* 17 21145
+ 69 17
* 127 21147
= 21148 268
= 1 19884
mulS 5 1
law 21151
refl 236
law 21153
subst 21150 236 21145 21152 21154
refl 21146
law 21156
subst 21149 21145 236 21155 21157
= 1 21148
* 127 818
+ 18341 268
= 21160 21161
spec 16142 59 16143
spec 21162 5 21163
subst 21159 21146 21142 21164 21157
subst 21144 21146 21109 21158 21165
= 21140 17531
refl 21138
law 21168
subst 21167 82 83 2137 21169
subst 21141 21142 21109 21166 21170
mulS 69 1
law 21172
subst 21137 21138 21109 21171 21173
intro 21174
gen 21175
mp 21112 21135 21176
gen 21177
gen 21178
mp 87 21107 21179
intro 21180
* 7774 5
= 21182 1
* 1 18
* 5 7774
= 21185 1
+ 4761 64
+ 3646 1069
= 21188 1
+ 70 64
+ 163 1069
= 21191 800
spec 66 1 2137
spec 65 5 21193
refl 21190
law 21195
subst 21192 64 59 21194 21196
= 21188 19962
spec 65 17 21193
refl 21187
law 21200
subst 21198 4761 70 21199 21201
subst 21189 21190 77 21197 21202
* 5 128
+ 3646 59
= 21204 21205
spec 73 17 10303
spec 21206 5 21207
subst 21186 21187 77 21203 21208
* 7774 1
* 1 7774
= 21210 21211
spec 66 18 2137
spec 21212 1 21213
subst 21183 21184 77 21209 21214
gen 21215
gen 21216
gen 21217
mp 81 21181 21218
intro 21219
* 17 20087
+ 69 235
= 21221 21222
imp 72 21223
all 21224
* 5 9688
+ 59 6426
= 21226 21227
ind 72
* 17 6827
= 21230 1
+ 59 0
+ 69 0
= 21233 818
refl 21232
law 21235
subst 21234 0 6426 21130 21236
= 1 21233
add0 59
law 21239
subst 21238 21232 59 21240 21236
subst 3416 21232 21227 21237 21241
= 21230 70
refl 21226
law 21244
subst 21243 9688 1 9693 21245
subst 21231 59 21227 21242 21246
mp 21228 21229 21247
* 127 20102
= 21249 1
* 17 9
* 127 20100
= 21252 1
+ 68 17
* 127 18
+ 21255 127
= 21256 1
+ 71 17
+ 378 163
+ 21259 127
= 21260 1
+ 70 17
+ 69 21262
+ 163 127
+ 378 21264
= 21265 787
mulS 17 1
law 21267
subst 19810 235 21262 21268 19812
refl 21263
law 21270
subst 21266 21262 235 21269 21271
+ 21259 1
+ 378 800
= 21273 21274
+ 6175 1
+ 751 8
= 21276 21277
all 21278
spec 23 69 2137
spec 21279 70 21280
spec 21275 17 21281
subst 21261 21263 21222 21272 21282
= 21256 3292
refl 21254
law 21285
subst 21284 68 71 2137 21286
subst 21257 21258 21222 21283 21287
mulS 17 8
law 21289
subst 21253 21254 21222 21288 21290
= 21249 268
refl 21221
law 21293
subst 21292 20087 9 20105 21294
subst 21250 21251 21222 21291 21295
intro 21296
gen 21297
mp 21225 21248 21298
gen 21299
gen 21300
mp 75 21220 21301
intro 21302
= 236 19102
imp 65 21304
all 21305
= 21086 48
ind 65
= 6426 1
subst 21309 0 48 12658 21090
mp 21307 21308 21310
= 19884 1
= 21147 1
+ 64 5
* 6 17
= 1 21315
spec 62 1 2137
spec 61 5 21317
refl 19102
law 21319
subst 21316 19102 21314 21318 21320
= 21147 42
refl 21145
law 21323
subst 21322 59 64 2137 21324
subst 21313 21314 19102 21321 21325
subst 21312 21145 19102 21326 21152
intro 21327
gen 21328
mp 21306 21311 21329
gen 21330
mp 67 21303 21331
intro 21332
* 6 208
+ 236 208
= 21334 21335
imp 61 21336
all 21337
+ 21086 0
= 19220 21339
ind 61
= 19224 1
+ 6426 0
= 1 21343
add0 21086
law 21345
refl 21339
law 21347
subst 21344 21339 21086 21346 21348
subst 3621 21086 21339 21349 21123
subst 21342 0 21339 21350 19228
mp 21340 21341 21351
* 183 6
= 21353 1
+ 12857 183
= 21355 1
+ 60 6
+ 69 5
+ 21358 183
= 21359 1
+ 60 5
s 21361
+ 21358 17
s 21363
= 21364 1
+ 21145 1
s 21366
+ 21147 5
s 21368
= 21369 1
+ 21145 208
+ 21147 6
= 21372 20325
refl 21371
law 21374
subst 21373 21145 236 21155 21375
= 1 21372
addS 21145 1
law 21378
subst 21377 21371 21367 21379 21375
subst 21370 21371 21335 21376 21380
= 21364 208
+ 21358 1
+ 818 5
= 21383 21384
+ 475 1
+ 787 5
= 21386 21387
all 21388
spec 29 59 2137
spec 21389 1 21390
spec 21385 5 21391
refl 21362
law 21393
subst 21382 21361 21366 21392 21394
subst 21365 21367 21335 21381 21395
addS 60 5
law 21397
subst 21360 21362 21335 21396 21398
= 21355 20329
subst 21400 58 60 2137 19344
subst 21356 21357 21335 21399 21401
mulS 6 1
law 21403
subst 21354 19342 21335 21402 21404
intro 21405
gen 21406
mp 21338 21352 21407
gen 21408
mp 63 21333 21409
intro 21410
* 51 208
= 21412 208
imp 56 21413
all 21414
* 51 0
= 21416 0
ind 56
mul0 51
law 21419
mp 21417 21418 21420
* 51 6
= 21422 1
+ 55 51
+ 9651 51
= 21425 1
+ 55 0
s 21427
+ 9651 0
s 21429
= 21430 1
subst 9703 55 1 2137 9706
= 21430 208
add0 55
law 21434
refl 21428
law 21436
subst 21433 21427 55 21435 21437
subst 21431 9672 208 21432 21438
addS 55 0
law 21440
subst 21426 21428 208 21439 21441
mulS 51 1
law 21443
subst 21423 21424 208 21442 21444
intro 21445
gen 21446
mp 21415 21421 21447
mp 57 21411 21448
intro 21449
= 10292 1
+ 21086 1
+ 6426 5
= 21453 1
= 21453 13
refl 21452
law 21456
subst 21455 21086 0 21090 21457
subst 21454 2 1 6123 21458
mulS 1 0
law 21460
subst 21451 21452 1 21459 21461
gen 21462
mp 54 21450 21463
intro 21464
* 0 208
= 21466 0
imp 49 21467
all 21468
= 1227 0
ind 49
mp 21470 21471 10446
* 0 6
= 21473 1
+ 48 0
+ 6125 0
= 21476 1
add0 48
law 21478
subst 21477 48 0 2137 21479
mulS 0 1
law 21481
subst 21474 21475 0 21480 21482
intro 21483
gen 21484
mp 21469 21472 21485
mp 50 21465 21486
intro 21487
= 128 25
imp 21489 3633
= 143 8
imp 21491 3637
all 21492
spec 40 17 2137
spec 21493 5 21494
spec 21490 1 21495
= 150 1
= 7294 1
spec 14 5 9683
subst 21498 13 8 21499 2137
subst 21497 42 8 21500 7329
mp 36 21496 21501
intro 21502
gen 21503
gen 21504
gen 21505
mp 47 21488 21506
intro 21507
+ 17 208
= 21509 20087
imp 21510 37
imp 38 21511
all 21512
= 6827 9688
imp 21514 119
ind 38
subst 21054 9688 1 9693 2137
subst 768 6827 1 21517 20341
intro 21518
mp 21515 21516 21519
= 20374 9
inj 25 8
law 21522
+ 127 6
= 21524 1
subst 21525 20087 9 20105 2137
= 1 21524
addS 17 1
law 21528
refl 21509
law 21530
subst 21527 21509 20374 21529 21531
subst 20377 21509 9 21526 21532
mp 21521 21523 21533
mp 36 2137 21534
intro 21535
intro 21536
gen 21537
mp 21513 21520 21538
gen 21539
gen 21540
mp 41 21508 21541
intro 21542
+ 127 18
= 21544 1
+ 7774 5
= 21546 1
+ 7742 1
+ 7864 1
= 21549 15990
spec 10610 17 10611
spec 21550 1 21551
= 21546 13
spec 3293 5 3294
refl 19
law 21555
subst 21553 18 7742 21554 21556
subst 21547 21548 31 21552 21557
= 1 21546
+ 7774 1
= 21560 15989
spec 16013 5 16014
spec 21561 1 21562
subst 21559 19 20 21563 21556
subst 21545 19 31 21558 21564
gen 21565
gen 21566
gen 21567
mp 35 21543 21568
intro 21569
+ 17 13
+ 150 17
= 1 21572
spec 16013 1 16014
spec 10609 5 21574
refl 26
law 21576
subst 21573 26 21571 21575 21577
= 21544 128
refl 20
law 21580
subst 21579 8 13 7764 21581
subst 21545 21571 26 21578 21582
subst 21547 20 26 21583 21563
gen 21584
gen 21585
gen 21586
mp 30 21570 21587
intro 21588
+ 18 208
+ 17 20087
= 21590 21591
imp 21 21592
all 21593
+ 8 0
+ 5 9688
= 21595 21596
ind 21
+ 18 0
= 21599 1
= 18 25
= 1 6827
refl 9688
law 21603
subst 21602 9688 1 9693 21604
refl 8
law 21606
subst 21601 1 9688 21605 21607
add0 8
law 21609
subst 21600 8 21596 21608 21610
mp 21597 21598 21611
+ 7774 6
= 21613 1
s 19
s 21546
= 21616 1
s 20
s 21544
= 21619 1
+ 17 9
+ 127 20100
= 21622 128
refl 21621
law 21624
subst 21623 9 20087 20108 21625
= 1 21622
addS 17 8
law 21628
subst 21627 21621 21618 21629 21625
subst 21620 21621 21591 21626 21630
= 21616 208
refl 21615
law 21633
subst 21632 19 20 2137 21634
subst 21617 21618 21591 21631 21635
addS 18 1
law 21637
subst 21614 21615 21591 21636 21638
intro 21639
gen 21640
mp 21594 21612 21641
gen 21642
gen 21643
mp 24 21589 21644
intro 21645
= 20087 17710
imp 14 21647
all 21648
= 9688 2
ind 14
= 1 7804
refl 2
law 21653
subst 21652 2 1 6123 21654
subst 21052 1 2 21655 9693
mp 21650 21651 21656
s 13
= 1 17713
spec 11 1 2137
spec 10 5 21660
subst 21659 17710 21658 21661 17738
= 20100 208
refl 9
law 21664
subst 21663 8 13 2137 21665
subst 20101 21658 17710 21662 21666
subst 20337 9 17710 21667 20105
intro 21668
gen 21669
mp 21649 21657 21670
gen 21671
mp 16 21646 21672
intro 21673
+ 6 208
s 20087
= 21675 21676
imp 10 21677
all 21678
+ 208 0
= 21680 9689
ind 10
+ 6 0
= 21683 1
subst 20278 1 9688 21605 20300
add0 208
law 21686
subst 21684 208 9689 21685 21687
mp 21681 21682 21688
+ 183 6
= 21690 1
s 7
s 17716
= 21693 1
s 9
s 20100
= 21696 208
refl 21695
law 21698
subst 21697 9 20087 20108 21699
= 21693 208
refl 21692
law 21702
subst 21701 7 9 2137 21703
subst 21694 21695 21676 21700 21704
addS 6 1
law 21706
subst 21691 21692 21676 21705 21707
intro 21708
gen 21709
mp 21679 21689 21710
gen 21711
mp 12 21674 21712
intro 21713
+ 0 208
= 21715 208
imp 3 21716
all 21717
= 10441 0
ind 3
mp 21719 21720 10443
+ 0 6
= 21722 1
s 2
s 7804
= 21725 208
refl 21724
law 21727
subst 21726 2 1 2137 21728
addS 0 1
law 21730
subst 21723 21724 208 21729 21731
intro 21732
gen 21733
mp 21718 21721 21734
mp 4 21714 21735"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 6 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (n0 = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (n0 = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))))))))))))))))))) :=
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
