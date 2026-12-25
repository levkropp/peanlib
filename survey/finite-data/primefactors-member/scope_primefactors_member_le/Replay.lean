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
= 2 82
imp 392 10
+ 14 2
= 394 6
imp 395 10
all 396
imp 397 10
imp 393 398
imp 212 399
all 400
all 401
imp 402 10
imp 391 403
imp 404 10
imp 405 10
imp 283 406
imp 407 10
imp 408 10
imp 81 409
imp 410 10"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
imp 750 191
+ 148 1
= 770 127
imp 771 89
imp 756 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 493 777
imp 778 89
imp 769 779
imp 780 89
imp 781 104
imp 768 782
all 783
all 784
all 785
all 786
+ 69 1
= 788 112
imp 789 89
imp 423 790
imp 791 89
imp 792 768
all 793
all 794
all 795
all 796
= 770 17
imp 798 89
imp 756 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 493 804
imp 805 89
imp 769 806
imp 807 89
= 70 5
imp 808 809
imp 242 810
all 811
all 812
all 813
s 51
+ 815 1
* 51 512
s 817
= 816 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 51
= 519 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
* 51 127
s 832
= 816 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 51
= 364 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
* 283 512
s 847
= 169 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 17
= 519 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
= 665 512
imp 862 89
all 863
imp 864 89
v n9
* 283 866
s 867
= 169 868
imp 869 89
all 870
imp 871 89
v n10
* 1 868
+ 874 17
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 872 880
imp 881 89
* 283 519
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 690 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 751 750
* 17 112
+ 899 1
= 900 5
imp 901 89
imp 423 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 225 907
imp 908 89
imp 898 909
imp 910 89
imp 809 89
all 912
imp 913 89
* 17 127
s 915
+ 916 1
s 563
v n11
* 918 919
s 920
= 917 921
imp 922 89
all 923
imp 924 89
v n12
* 1 921
+ 927 915
= 926 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 925 933
imp 934 89
* 918 866
s 936
= 7 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 5
= 873 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 89
imp 935 951
imp 952 89
imp 953 89
imp 914 954
imp 955 89
imp 956 89
imp 911 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 882 966
imp 865 967
all 968
all 969
all 970
imp 971 104
imp 624 972
imp 861 973
imp 846 974
imp 831 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
* 51 364
s 984
= 816 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 51
= 512 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
= 7 381
imp 999 89
all 1000
imp 1001 89
* 1 381
+ 1003 5
= 512 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
* 283 690
s 1012
= 169 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 17
= 866 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
= 7 848
imp 1027 89
all 1028
imp 1029 89
+ 853 5
= 519 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
* 5 17
s 1039
+ 1040 1
s 283
* 1042 690
s 1043
= 1041 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 1039
= 866 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1038 1057
imp 1026 1058
imp 720 1059
all 1060
all 1061
all 1062
= 169 127
imp 1064 89
all 1065
imp 1066 89
imp 1011 416
imp 1067 1068
all 1069
all 1070
imp 1063 1071
imp 1011 1072
imp 998 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
imp 192 108
imp 914 1081
all 1082
all 1083
imp 1084 89
imp 1080 1085
imp 1086 89
imp 1087 89
imp 983 1088
imp 1089 89
hyp
mp 716 1091 1091
mp 983 1091 1091
mp 1080 1091 1091
mp 1084 1094 1091
intro 1095
mp 1087 1093 1096
intro 1097
mp 1090 1092 1098
intro 1099
intro 1100
= 238 5
imp 1102 89
all 1103
imp 1104 89
imp 192 121
imp 1105 1106
spec 1083 5 1091
spec 1107 1 1108
mp 914 1109 1091
mp 192 1110 1091
intro 1111
intro 1112
gen 1113
gen 1114
mp 1084 1101 1115
intro 1116
all 799
imp 1118 89
= 113 148
imp 1120 89
all 1121
imp 1122 89
= 128 146
imp 1124 89
all 1125
imp 1126 89
= 147 5
imp 1128 89
all 1129
imp 1130 89
imp 1131 635
imp 1127 1132
+ 364 1
= 1134 17
imp 1135 89
all 1136
imp 1137 89
= 1134 5
imp 1139 89
all 1140
imp 1141 89
imp 108 1142
imp 1138 1143
all 1144
spec 125 17 1091
spec 1145 70 1146
spec 1133 5 1147
= 128 731
imp 1149 89
all 1150
imp 1151 89
imp 229 1152
spec 259 17 1091
spec 1153 1 1154
= 0 1
imp 1156 89
imp 1157 229
imp 97 1158
spec 210 0 1091
spec 1159 1 1160
spec 97 1 1091
mp 97 1161 1162
refl 0
law 1164
subst 191 0 1 1091 1165
mp 191 1091 1166
intro 1167
mp 1157 1163 1168
mp 229 1155 1169
mp 1123 1148 1170
= 148 1
imp 1172 1131
spec 110 70 1091
spec 1173 5 1174
mp 809 1175 1091
mp 1119 1171 1176
intro 1177
* 17 0
mul0 17
law 1180
= 148 238
refl 70
law 1183
subst 1182 1 0 1091 1184
subst 1172 1179 0 1181 1185
= 1 148
subst 1187 70 5 1091 1184
subst 738 70 0 1186 1188
mp 751 1091 1189
intro 1190
mp 192 1178 1191
mp 117 1091 1192
intro 1193
gen 1194
mp 913 1091 1195
intro 1196
dne 1197
intro 1198
intro 1199
gen 1200
gen 1201
mp 1084 1117 1202
intro 1203
imp 699 416
imp 1067 1205
all 1206
all 1207
imp 699 1208
all 1209
imp 264 1210
all 1211
imp 528 416
imp 511 1213
all 1214
all 1215
imp 1038 1216
= 25 17
imp 1218 89
all 1219
imp 1220 89
spec 1211 5 1091
spec 92 5 1091
mp 1221 1222 1223
spec 1217 1 1224
mp 1011 1225 1091
intro 1226
s 168
* 1228 519
s 1229
= 7 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 5
= 690 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
= 169 561
imp 1244 89
all 1245
imp 1246 89
imp 1247 1205
all 1248
all 1249
imp 1243 1250
all 1251
imp 423 1252
imp 1211 1253
all 1254
= 2 17
imp 1256 89
all 1257
imp 1258 89
= 7 818
imp 1260 89
all 1261
imp 1262 89
+ 823 5
= 519 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
= 169 0
imp 1272 89
all 1273
imp 1274 89
imp 1275 1213
all 1276
all 1277
imp 1271 1278
all 1279
imp 1259 1280
ind 1211
= 169 17
imp 1283 89
all 1284
imp 1285 89
spec 181 5 1091
= 665 0
imp 1288 89
all 1289
imp 1290 89
= 665 5
imp 1292 89
all 1293
imp 1294 89
imp 97 1295
imp 1291 1296
= 562 17
imp 1298 89
all 1299
imp 1300 89
= 562 5
imp 1302 89
all 1303
imp 1304 89
imp 108 1305
imp 1301 1306
all 1307
spec 125 6 1091
spec 1308 0 1309
spec 1297 5 1310
mp 1275 1311 1091
spec 97 5 1091
mp 1259 1312 1313
mp 1286 1287 1314
intro 1315
dne 1316
intro 1317
intro 1318
gen 1319
gen 1320
intro 1321
gen 1322
intro 1323
mp 1281 1282 1324
* 563 873
s 1326
= 7 1327
imp 1328 89
all 1329
imp 1330 89
* 1 1327
+ 1332 5
= 919 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
imp 1340 89
all 1341
* 168 919
s 1343
= 7 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 5
= 926 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
v n13
= 1361 318
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 307 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
all 1371
spec 335 866 1091
spec 1372 690 1373
spec 1360 112 1374
= 70 127
imp 1376 89
all 1377
imp 1378 89
s 512
* 1380 866
s 1381
= 7 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 5
= 873 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 89
all 1396
* 168 873
s 1398
= 7 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 5
= 919 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
= 926 318
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 307 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
all 1425
spec 335 690 1091
spec 1426 519 1427
spec 1415 127 1428
= 238 364
imp 1430 89
all 1431
imp 1432 89
= 112 364
imp 1434 89
* 127 1
= 1436 5
imp 1437 89
all 1438
imp 1439 89
+ 563 1
s 1380
* 1442 919
s 1443
= 1441 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 364
= 926 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
= 1041 1444
imp 1458 89
all 1459
imp 1460 89
+ 1449 1039
= 926 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
s 899
+ 1470 1
s 519
s 1472
* 1473 926
s 1474
= 1471 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 899
= 1361 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
= 7 1475
imp 1489 89
all 1490
imp 1491 89
+ 1480 5
= 1361 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
= 1039 1
imp 1500 1501
imp 1488 1502
s 690
s 1504
* 1505 1361
s 1506
= 169 1507
imp 1508 89
all 1509
imp 1510 89
v n14
* 1 1507
+ 1513 17
= 1512 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1511 1519
imp 1520 89
= 7 1507
imp 1522 89
all 1523
imp 1524 89
+ 1513 5
= 1512 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 1533 104
imp 1521 1534
all 1535
* 283 1512
s 1537
= 169 1538
imp 1539 89
all 1540
imp 1541 89
v n15
* 1 1538
+ 1544 17
= 1543 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1542 1550
imp 1551 89
= 7 1538
imp 1553 89
all 1554
imp 1555 89
+ 1544 5
= 1543 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 104
imp 1552 1565
all 1566
all 1567
v n16
= 1569 462
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 460 1574
imp 1575 89
= 1569 617
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 616 1581
imp 1582 89
imp 1583 104
imp 1576 1584
all 1585
all 1586
all 1587
spec 630 919 1091
spec 1588 873 1589
spec 1568 563 1590
spec 1536 64 1591
spec 1503 127 1592
* 1380 919
s 1594
= 169 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 17
= 926 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
+ 1380 1
= 1609 690
imp 1610 89
all 1611
imp 1612 89
+ 1472 1
= 1614 866
imp 1615 89
all 1616
imp 1617 89
* 1472 926
s 1619
= 665 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 112
= 1361 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
* 1472 873
s 1634
= 7 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 5
= 919 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
* 5 112
s 1649
+ 1650 1
= 1651 1475
imp 1652 89
all 1653
imp 1654 89
+ 1480 1649
= 1361 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1655 1661
imp 1662 89
imp 1648 1663
imp 1633 1664
imp 1618 1665
+ 1504 1
= 1667 873
imp 1668 89
all 1669
imp 1670 89
* 1504 1361
s 1672
= 169 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 17
= 1512 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
* 1504 919
s 1687
= 7 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 5
= 926 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
= 1041 1507
imp 1702 89
all 1703
imp 1704 89
+ 1513 1039
= 1512 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 1701 1713
imp 1686 1714
imp 1671 1715
all 1716
= 665 919
imp 1718 89
all 1719
imp 1720 89
* 283 926
s 1722
= 7 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 5
= 1361 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
* 1042 1512
s 1737
= 1041 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 1039
= 1543 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
imp 1736 1751
imp 1552 1752
imp 1721 1753
all 1754
all 1755
spec 1756 364 1091
spec 1717 5 1757
spec 1666 1 1758
mp 1613 1759 1091
mp 1608 1760 1091
mp 1395 1761 1091
mp 1469 1593 1762
mp 1457 1763 1091
* 1 17
= 70 1765
spec 66 5 1091
spec 1766 1 1767
= 1436 112
imp 1769 89
all 1770
imp 1771 89
= 1436 148
imp 1773 89
all 1774
imp 1775 89
imp 1772 1776
* 364 1
= 1778 17
imp 1779 89
all 1780
imp 1781 89
= 1778 69
imp 1783 89
all 1784
imp 1785 89
imp 1782 1786
all 1787
spec 249 17 1091
spec 1788 5 1789
spec 1777 1 1790
* 561 866
s 1792
= 665 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 112
= 873 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
= 562 512
imp 1807 89
all 1808
imp 1809 89
= 1441 519
imp 1811 89
all 1812
imp 1813 89
imp 1340 416
imp 1814 1815
= 169 690
imp 1817 89
all 1818
imp 1819 89
imp 1357 497
imp 1820 1821
all 1822
= 7 1620
imp 1824 89
all 1825
imp 1826 89
+ 1625 5
= 1361 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
= 169 866
imp 1836 89
all 1837
imp 1838 89
* 168 926
s 1840
= 7 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 5
= 1361 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 416
imp 1839 1855
all 1856
all 1857
imp 1835 1858
+ 512 1
= 1860 690
imp 1861 89
all 1862
imp 1863 89
= 1860 1380
imp 1865 89
all 1866
imp 1867 89
+ 519 1
= 1869 1472
imp 1870 89
all 1871
imp 1872 89
= 1614 5
imp 1874 89
all 1875
imp 1876 89
= 1869 5
imp 1878 89
all 1879
imp 1880 89
imp 1877 1881
imp 1873 1882
+ 690 1
= 1884 17
imp 1885 89
all 1886
imp 1887 89
= 1884 5
imp 1889 89
all 1890
imp 1891 89
imp 108 1892
imp 1888 1893
all 1894
spec 125 364 1091
spec 1895 563 1896
spec 1883 519 1897
spec 102 364 1091
mp 1868 1898 1899
mp 1613 1900 1091
mp 1864 1091 1901
spec 1859 5 1902
mp 1608 1903 1091
spec 1823 112 1904
spec 1816 17 1905
= 128 512
imp 1907 89
all 1908
imp 1909 89
= 127 1
imp 1911 89
= 1441 5
imp 1913 89
all 1914
imp 1915 89
imp 1912 1916
imp 1142 1917
spec 210 112 1091
spec 1918 364 1919
= 562 1380
imp 1921 89
all 1922
imp 1923 89
= 1441 6
imp 1925 89
all 1926
imp 1927 89
imp 1928 1142
spec 252 112 1091
spec 1929 364 1930
mp 1924 1931 1091
mp 1910 1920 1932
mp 1435 1933 1091
mp 1810 1906 1934
mp 1806 1935 1091
mp 242 1791 1936
subst 1440 59 64 1768 1937
subst 1440 64 127 1764 1938
mp 1433 1091 1939
intro 1940
= 59 512
imp 1942 89
all 1943
imp 1944 89
= 1 112
= 665 1382
imp 1947 89
all 1948
imp 1949 89
+ 1387 112
= 873 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
= 562 1635
imp 1959 89
all 1960
imp 1961 89
+ 1640 127
= 919 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
= 112 1
imp 1648 1971
imp 1970 1972
= 169 1688
imp 1974 89
all 1975
imp 1976 89
+ 1693 17
= 926 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1701 104
imp 1985 1986
all 1987
= 169 1723
imp 1989 89
all 1990
imp 1991 89
+ 1728 17
= 1361 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 1736 104
imp 2000 2001
all 2002
all 2003
= 1512 462
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 460 2009
imp 2010 89
= 1512 617
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 616 2016
imp 2017 89
imp 2018 104
imp 2011 2019
all 2020
all 2021
all 2022
spec 630 866 1091
spec 2023 690 2024
spec 2004 364 2025
spec 1988 17 2026
spec 1973 1 2027
* 6 873
s 2029
= 562 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 127
= 919 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
subst 2043 112 364 1091 1091
mp 1958 2028 2044
mp 1395 2045 1091
refl 17
law 2047
subst 1946 17 1 2046 2048
= 64 64
= 59 1039
imp 2051 89
spec 2052 5 1091
refl 64
law 2054
mp 2050 2053 2055
intro 2056
subst 914 64 127 1764 2057
subst 1945 1 17 2049 2058
mp 1433 1091 2059
intro 2060
mp 1435 1941 2061
intro 2062
dne 2063
mp 1433 1091 2064
intro 2065
gen 2066
mp 1397 1429 2067
intro 2068
dne 2069
mp 1379 1091 2070
intro 2071
gen 2072
mp 1342 1375 2073
intro 2074
dne 2075
intro 2076
intro 2077
gen 2078
gen 2079
intro 2080
gen 2081
intro 2082
intro 2083
gen 2084
mp 1255 1325 2085
mp 1212 1227 2086
intro 2087
intro 2088
intro 2089
gen 2090
gen 2091
gen 2092
gen 2093
gen 2094
gen 2095
mp 1080 1204 2096
intro 2097
imp 897 104
imp 882 2099
all 2100
all 2101
imp 363 2102
all 2103
* 561 519
s 2105
= 665 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 112
= 690 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
* 561 364
s 2120
= 7 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 5
= 512 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 738
imp 2119 2135
* 563 690
s 2137
= 169 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 17
= 866 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
* 563 512
s 2152
= 7 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 5
= 519 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
imp 2166 104
imp 2151 2167
all 2168
= 113 112
imp 2170 89
all 2171
imp 2172 89
spec 2103 17 1091
spec 92 17 1091
mp 2173 2174 2175
spec 2169 5 2176
spec 2136 1 2177
mp 861 2178 1091
mp 624 2179 1091
intro 2180
* 1042 866
s 2182
= 169 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 17
= 873 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
* 1042 519
s 2197
= 7 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 5
= 690 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 104
imp 2196 2212
all 2213
all 2214
imp 756 2215
imp 2103 2216
all 2217
= 2 112
imp 2219 89
all 2220
imp 2221 89
* 51 690
s 2223
= 169 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 17
= 866 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 1271 104
imp 2237 2238
all 2239
all 2240
imp 2222 2241
ind 2103
= 1 5
* 51 519
s 2245
= 169 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 17
= 690 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
= 7 2246
imp 2260 89
all 2261
imp 2262 89
+ 2251 5
= 690 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 104
imp 2259 2272
= 7 2224
imp 2274 89
all 2275
imp 2276 89
+ 2229 5
= 866 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2277 2283
imp 2284 89
imp 2285 104
imp 2237 2286
all 2287
= 7 868
imp 2289 89
all 2290
imp 2291 89
+ 874 5
= 873 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2292 2298
imp 2299 89
imp 2300 104
imp 882 2301
all 2302
all 2303
= 919 462
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 460 2309
imp 2310 89
= 919 617
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 616 2316
imp 2317 89
imp 2318 104
imp 2311 2319
all 2320
all 2321
all 2322
spec 630 512 1091
spec 2323 364 2324
spec 2304 0 2325
spec 2288 1 2326
spec 2273 51 2327
mp 1271 2328 1091
mp 831 2329 1091
refl 1
law 2331
subst 2244 1 51 2330 2332
= 816 2224
imp 2334 89
all 2335
imp 2336 89
+ 2229 51
= 866 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
* 51 866
s 2346
= 665 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 112
= 873 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
= 7 2347
imp 2361 89
all 2362
imp 2363 89
+ 2352 5
= 873 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2364 2370
imp 2371 89
imp 2372 738
imp 2360 2373
* 51 873
s 2375
= 169 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 17
= 919 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 7 2376
imp 2390 89
all 2391
imp 2392 89
+ 2381 5
= 919 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 104
imp 2389 2402
all 2403
* 283 919
s 2405
= 169 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 17
= 926 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
= 7 2406
imp 2420 89
all 2421
imp 2422 89
+ 2411 5
= 926 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 104
imp 2419 2432
all 2433
all 2434
= 1361 462
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 460 2440
imp 2441 89
= 1361 617
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 616 2447
imp 2448 89
imp 2449 104
imp 2442 2450
all 2451
all 2452
all 2453
spec 630 690 1091
spec 2454 519 2455
spec 2435 0 2456
spec 2404 5 2457
spec 2374 51 2458
mp 2237 2459 1091
mp 2345 2460 1091
subst 738 51 1 2333 2461
intro 2462
intro 2463
gen 2464
gen 2465
intro 2466
mp 2242 2243 2467
* 561 873
s 2469
= 7 2470
imp 2471 89
all 2472
imp 2473 89
* 1 2470
+ 2475 5
= 919 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2474 2481
imp 2482 89
imp 2483 89
all 2484
spec 1360 17 1374
* 563 866
s 2487
= 7 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 5
= 873 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
all 2502
spec 1415 112 1428
= 112 17
* 1473 1361
s 2506
= 917 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 915
= 1512 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
* 1473 919
s 2521
= 7 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 5
= 926 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2520 2536
imp 2537 89
imp 2538 89
imp 914 2539
imp 2540 89
imp 2541 89
imp 911 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
* 563 919
s 2550
= 169 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 17
= 926 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
= 1441 690
imp 2565 89
all 2566
imp 2567 89
= 1609 866
imp 2569 89
all 2570
imp 2571 89
* 1380 926
s 2573
= 665 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 112
= 1361 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
* 1380 873
s 2588
= 7 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 5
= 919 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
* 17 364
s 2603
+ 2604 1
* 1505 1512
s 2606
= 2605 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 2603
= 1543 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
* 1505 926
s 2621
= 7 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 5
= 1361 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
imp 2620 2636
imp 2637 89
imp 2638 89
imp 914 2639
imp 2640 89
imp 2641 89
imp 911 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2602 2650
imp 2587 2651
imp 2572 2652
= 1614 873
imp 2654 89
all 2655
imp 2656 89
* 1472 1361
s 2658
= 169 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 17
= 1512 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
* 1472 919
s 2673
= 7 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 5
= 926 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
s 866
s 2688
* 2689 1543
s 2690
= 917 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 915
= 1569 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
* 2689 1361
s 2705
= 7 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 5
= 1512 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
imp 2719 89
imp 2704 2720
imp 2721 89
imp 2722 89
imp 914 2723
imp 2724 89
imp 2725 89
imp 911 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2687 2734
imp 2672 2735
imp 2657 2736
all 2737
* 918 1569
s 2739
= 917 2740
imp 2741 89
all 2742
imp 2743 89
v n17
* 1 2740
+ 2746 915
= 2745 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2744 2752
imp 2753 89
* 918 1512
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 1543 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2754 2770
imp 2771 89
imp 2772 89
imp 914 2773
imp 2774 89
imp 2775 89
imp 911 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 1736 2784
imp 1552 2785
imp 1721 2786
all 2787
all 2788
spec 2789 127 1091
spec 2738 5 2790
spec 2653 1 2791
mp 2568 2792 1091
mp 2564 2793 1091
mp 2501 2794 1091
= 127 112
= 364 127
= 512 1
= 915 1
= 899 1
= 1441 2522
imp 2801 89
all 2802
imp 2803 89
+ 2527 364
= 926 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
= 169 2622
imp 2813 89
all 2814
imp 2815 89
+ 2627 17
= 1361 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2635 104
imp 2824 2825
= 169 2706
imp 2827 89
all 2828
imp 2829 89
+ 2711 17
= 1512 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2719 104
imp 2838 2839
all 2840
spec 1568 1380 1590
spec 2841 1 2842
spec 2826 127 2843
mp 2535 2844 1091
mp 2812 2845 1091
= 1436 17
imp 2847 89
all 2848
imp 2849 89
= 112 0
imp 2851 191
= 732 17
imp 2853 89
imp 730 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 359 2859
imp 2860 89
imp 2852 2861
imp 2862 89
imp 2863 1102
imp 2850 2864
all 2865
spec 813 5 1091
spec 2866 1 2867
spec 811 17 2868
mp 914 2869 1091
mp 911 2870 1091
subst 2800 1 127 2846 2871
= 70 899
= 1 127
= 665 2674
imp 2875 89
all 2876
imp 2877 89
+ 2679 112
= 926 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
= 562 2659
imp 2887 89
all 2888
imp 2889 89
+ 2664 127
= 1512 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
* 1504 1512
s 2899
= 1441 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 364
= 1543 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
* 1504 926
s 2914
= 7 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 5
= 1361 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 1911
imp 2913 2929
* 2688 1543
s 2931
= 169 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 17
= 1569 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
* 2688 1361
s 2946
= 7 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 5
= 1512 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 104
imp 2945 2961
all 2962
= 1869 873
imp 2964 89
all 2965
imp 2966 89
= 1884 1504
imp 2968 89
all 2969
imp 2970 89
= 1667 5
imp 2972 89
all 2973
imp 2974 89
imp 2975 1892
imp 2971 2976
+ 866 1
= 2978 17
imp 2979 89
all 2980
imp 2981 89
= 2978 5
imp 2983 89
all 2984
imp 2985 89
imp 108 2986
imp 2982 2987
all 2988
spec 125 512 1091
spec 2989 1380 2990
spec 2977 866 2991
spec 102 512 1091
mp 1873 2992 2993
mp 2657 2994 1091
mp 2967 1091 2995
spec 2963 112 2996
spec 2930 17 2997
mp 2898 2998 1091
mp 2886 2999 1091
refl 112
law 3001
subst 2874 112 17 3000 3002
refl 1039
law 3004
subst 2873 17 112 3003 3005
subst 2799 1039 127 2872 3006
= 1609 2507
imp 3008 89
all 3009
imp 3010 89
+ 2512 512
= 1512 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
= 1614 2607
imp 3020 89
all 3021
imp 3022 89
+ 2612 519
= 1543 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
= 7 2607
imp 3032 89
all 3033
imp 3034 89
+ 2612 5
= 1543 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 2798
imp 3031 3044
= 169 2691
imp 3046 89
all 3047
imp 3048 89
+ 2696 17
= 1569 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
= 7 2691
imp 3058 89
all 3059
imp 3060 89
+ 2696 5
= 1569 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 104
imp 3057 3070
all 3071
* 283 1569
s 3073
= 169 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 17
= 2745 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
= 7 3074
imp 3088 89
all 3089
imp 3090 89
+ 3079 5
= 2745 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 3099 104
imp 3087 3100
all 3101
all 3102
v n18
= 3104 462
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 460 3109
imp 3110 89
= 3104 617
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 616 3116
imp 3117 89
imp 3118 104
imp 3111 3119
all 3120
all 3121
all 3122
spec 630 1361 1091
spec 3123 926 3124
spec 3103 1380 3125
spec 3072 364 3126
spec 3045 1649 3127
mp 3019 3128 1091
mp 2520 3129 1091
subst 2798 1649 127 3007 3130
intro 3131
mp 2535 1091 1091
intro 3133
intro 3134
mp 2537 1091 3135
intro 3136
dne 3137
mp 2535 3132 3138
intro 3139
mp 2520 1091 1091
intro 3141
intro 3142
mp 2537 1091 3143
intro 3144
dne 3145
mp 2520 3140 3146
intro 3147
mp 2538 1091 1091
intro 3149
intro 3150
mp 2540 1091 3151
intro 3152
dne 3153
mp 2538 3148 3154
intro 3155
mp 914 1091 1091
intro 3157
intro 3158
mp 2540 1091 3159
intro 3160
dne 3161
mp 914 3156 3162
intro 3163
mp 2541 1091 1091
intro 3165
intro 3166
mp 2543 1091 3167
intro 3168
dne 3169
mp 2541 3164 3170
intro 3171
mp 911 1091 1091
intro 3173
intro 3174
mp 2543 1091 3175
intro 3176
dne 3177
mp 911 3172 3178
intro 3179
mp 2544 3180 1091
mp 2797 1091 3181
intro 3182
gen 3183
mp 2546 1091 3184
intro 3185
dne 3186
mp 2796 1091 3187
intro 3188
gen 3189
mp 2549 2795 3190
intro 3191
dne 3192
mp 2505 1091 3193
intro 3194
gen 3195
mp 2503 2504 3196
intro 3197
dne 3198
mp 37 1091 3199
intro 3200
gen 3201
mp 2485 2486 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
gen 3208
intro 3209
intro 3210
gen 3211
mp 2218 2468 3212
mp 2104 2181 3213
intro 3214
intro 3215
intro 3216
intro 3217
intro 3218
gen 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
gen 3225
mp 983 2098 3226
intro 3227
= 148 17
imp 2851 89
= 146 1
= 146 1436
= 732 112
imp 3233 89
imp 730 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 359 3239
imp 3240 89
imp 2852 3241
imp 3242 89
imp 2851 751
= 147 112
imp 3245 89
imp 730 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 359 3251
imp 3252 89
imp 3244 3253
imp 3254 89
= 127 0
imp 3256 750
= 216 364
imp 3258 89
all 3259
imp 3260 89
= 7 512
imp 3262 89
all 3263
imp 3264 89
* 364 112
+ 3266 1
= 3267 127
imp 3268 89
imp 3265 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3261 3274
imp 3275 89
imp 3257 3276
imp 3277 89
imp 3256 191
* 364 5
+ 3280 1
= 3281 127
imp 3282 89
imp 3265 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3261 3288
imp 3289 89
imp 3279 3290
imp 3291 89
imp 3292 738
imp 3278 3293
= 364 0
imp 3295 751
= 216 512
imp 3297 89
all 3298
imp 3299 89
= 7 519
imp 3301 89
all 3302
imp 3303 89
* 512 17
+ 3305 1
= 3306 364
imp 3307 89
imp 3304 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3300 3313
imp 3314 89
imp 3296 3315
imp 3316 89
imp 3295 191
* 512 5
+ 3319 1
= 3320 364
imp 3321 89
imp 3304 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3300 3327
imp 3328 89
imp 3318 3329
imp 3330 89
imp 3331 104
imp 3317 3332
all 3333
= 757 512
imp 3335 89
imp 756 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 493 3341
imp 3342 89
imp 752 3343
imp 3344 89
= 770 512
imp 3346 89
imp 756 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 493 3352
imp 3353 89
imp 769 3354
imp 3355 89
imp 3356 104
imp 3345 3357
all 3358
all 3359
spec 786 17 1091
spec 3360 112 3361
spec 3334 5 3362
spec 3294 1 3363
mp 3255 3364 1091
+ 238 0
= 3366 17
imp 3367 89
imp 359 3368
imp 3369 89
imp 3256 751
* 364 17
+ 3372 1
= 3373 127
imp 3374 89
imp 3265 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3261 3380
imp 3381 89
imp 3371 3382
imp 3383 89
imp 3236 3384
imp 3285 3317
all 3386
= 788 364
imp 3388 89
imp 423 3389
imp 3390 89
imp 3391 3345
all 3392
all 3393
spec 796 17 1091
spec 3394 112 3395
spec 3387 1 3396
spec 3385 0 3397
= 0 112
imp 3399 89
= 2 127
imp 3401 89
all 3402
imp 3403 89
spec 1159 112 1160
spec 97 112 1091
mp 3404 3405 3406
subst 191 0 112 1091 1165
mp 2851 1091 3408
intro 3409
mp 3400 3407 3410
mp 359 1091 3411
+ 731 0
= 3413 1
* 1 112
= 1 731
* 1 127
= 1436 3417
spec 66 112 1091
spec 3418 1 3419
refl 238
law 3421
subst 3416 238 3415 3420 3422
+ 3415 0
add0 3415
law 3425
+ 1 0
= 3413 3427
refl 3366
law 3429
subst 3428 238 3415 3420 3430
subst 3414 3424 3415 3426 3431
subst 3414 3415 238 3423 3432
subst 3414 238 17 1091 3433
mp 3367 3412 3434
intro 3435
mp 3370 3398 3436
mp 3243 3365 3437
refl 148
law 3439
subst 3232 5 1 3438 3440
subst 3231 238 17 1091 3441
mp 3229 1091 3442
intro 3443
* 0 5
* 0 17
= 3446 1
= 3445 1
= 3445 64
subst 2874 112 0 1091 3002
refl 48
law 3451
subst 3449 0 112 3450 3452
subst 3448 238 17 1091 3453
= 1 3445
spec 49 1 1091
subst 3455 48 0 3456 3452
spec 49 5 1091
subst 3447 0 48 3457 3458
subst 3447 48 17 3454 3459
= 146 1765
subst 3461 112 0 1091 3440
subst 3231 3445 17 3460 3462
mp 3229 1091 3463
intro 3464
mp 3230 3444 3465
intro 3466
dne 3467
mp 3229 1091 3468
intro 3469
gen 3470
mp 241 1091 3471
intro 3472
dne 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
mp 814 3228 3479
intro 3480
= 0 17
imp 229 1157
spec 189 0 1091
spec 3483 17 3484
= 216 168
imp 3486 89
all 3487
imp 3488 89
imp 186 229
imp 3489 3490
imp 108 229
imp 225 3492
all 3493
spec 125 51 1091
spec 3494 193 3495
spec 3491 17 3496
imp 97 220
spec 175 0 1091
spec 3498 1 3499
mp 97 3500 1162
mp 220 3497 3501
mp 423 1091 1091
intro 3503
intro 3504
mp 791 1091 3505
intro 3506
dne 3507
mp 423 3502 3508
mp 493 3485 3509
subst 1946 17 0 1091 2048
mp 3482 3510 3511
intro 3512
dne 3513
intro 3514
mp 752 1091 3515
spec 762 1 1091
mp 792 3517 1091
intro 3518
intro 3519
mp 765 3516 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
mp 797 3481 3527
intro 3528
imp 750 89
mp 765 1091 1091
intro 3531
intro 3532
mp 767 1091 3533
intro 3534
dne 3535
imp 3482 89
spec 1159 17 1160
spec 97 17 1091
mp 2222 3538 3539
subst 191 0 17 1091 1165
mp 750 1091 3541
intro 3542
mp 3537 3540 3543
mp 493 3536 3544
= 147 364
imp 3546 89
imp 730 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 359 3552
imp 3553 89
imp 3244 3554
mp 3553 1091 1091
intro 3556
intro 3557
mp 3555 1091 3558
intro 3559
dne 3560
mp 359 3561 3411
imp 2505 187
+ 721 5
= 3564 364
imp 3565 89
imp 511 3566
imp 3567 89
* 364 127
+ 3569 17
= 3570 512
imp 3571 89
imp 865 3572
imp 3573 89
= 3267 512
imp 3575 89
imp 3265 3576
imp 3577 89
imp 2796 739
imp 3579 89
imp 3578 3580
imp 3574 3581
= 562 519
imp 3583 89
all 3584
imp 3585 89
* 512 364
+ 3587 112
= 3588 519
imp 3589 89
imp 3586 3590
imp 3591 89
= 3320 519
imp 3593 89
imp 3304 3594
imp 3595 89
= 364 5
imp 1971 89
imp 3597 3598
imp 3599 89
imp 3596 3600
imp 3592 3601
all 3602
= 665 690
imp 3604 89
all 3605
imp 3606 89
* 519 512
+ 3608 17
= 3609 690
imp 3610 89
imp 3607 3611
imp 3612 89
= 7 690
imp 3614 89
all 3615
imp 3616 89
* 519 5
+ 3618 1
= 3619 690
imp 3620 89
imp 3617 3621
imp 3622 89
= 512 5
imp 3624 739
imp 3625 89
imp 3623 3626
imp 3613 3627
all 3628
all 3629
= 665 866
imp 3631 89
all 3632
imp 3633 89
* 690 112
+ 3635 17
= 3636 866
imp 3637 89
imp 3634 3638
imp 3639 89
= 7 866
imp 3641 89
all 3642
imp 3643 89
* 690 5
+ 3645 1
= 3646 866
imp 3647 89
imp 3644 3648
imp 3649 89
imp 3650 741
imp 3640 3651
all 3652
all 3653
all 3654
= 722 873
imp 3656 89
imp 720 3657
imp 3658 89
= 732 873
imp 3660 89
imp 730 3661
imp 3662 89
imp 3663 741
imp 3659 3664
all 3665
all 3666
all 3667
all 3668
spec 748 364 1091
spec 3669 127 3670
spec 3655 112 3671
spec 3630 5 3672
spec 3603 17 3673
spec 3582 1 3674
mp 3568 3675 1091
mp 3549 3676 1091
mp 2505 1091 1091
intro 3678
intro 3679
mp 3563 3677 3680
intro 3681
dne 3682
intro 3683
mp 3546 1091 1091
intro 3685
intro 3686
mp 3548 1091 3687
intro 3688
dne 3689
mp 3546 3684 3690
intro 3691
mp 730 1091 1091
intro 3693
intro 3694
mp 3548 1091 3695
intro 3696
dne 3697
mp 730 3692 3698
intro 3699
mp 3549 3700 1091
mp 2505 1091 3701
intro 3702
gen 3703
mp 3551 3562 3704
intro 3705
dne 3706
intro 3707
mp 758 1091 1091
intro 3709
intro 3710
mp 760 1091 3711
intro 3712
dne 3713
mp 758 3708 3714
intro 3715
mp 756 1091 1091
intro 3717
intro 3718
mp 760 1091 3719
intro 3720
dne 3721
mp 756 3716 3722
intro 3723
mp 761 3724 1091
mp 37 1091 3725
intro 3726
gen 3727
mp 763 3545 3728
intro 3729
dne 3730
mp 104 1091 3731
intro 3732
mp 769 1091 1091
intro 3734
intro 3735
mp 780 1091 3736
intro 3737
dne 3738
mp 750 3739 1091
subst 2244 1 0 3740 2332
mp 752 1091 1091
intro 3742
intro 3743
mp 767 1091 3744
intro 3745
dne 3746
mp 750 3747 1091
subst 738 0 1 3741 3748
mp 104 1091 3749
intro 3750
mp 3530 3733 3751
intro 3752
dne 3753
intro 3754
intro 3755
gen 3756
gen 3757
gen 3758
gen 3759
mp 787 3529 3760
intro 3761
= 364 193
imp 3763 89
all 3764
spec 337 127 1091
= 216 283
imp 3767 89
all 3768
imp 3769 89
= 216 561
imp 3771 89
all 3772
imp 3773 89
imp 1305 229
imp 3774 3775
spec 3494 168 3495
spec 3776 127 3777
spec 3498 17 3499
mp 2222 3779 3539
mp 3770 3778 3780
mp 720 1091 1091
intro 3782
intro 3783
mp 725 1091 3784
intro 3785
dne 3786
mp 720 3781 3787
mp 3261 3766 3788
= 127 17
imp 737 89
imp 3790 3791
imp 3792 89
= 562 6
imp 3794 89
all 3795
imp 3796 89
* 193 127
+ 3798 112
= 3799 512
imp 3800 89
imp 3797 3801
imp 3802 89
* 193 17
+ 3804 5
= 3805 512
imp 3806 89
imp 173 3807
imp 3808 89
= 113 364
imp 3810 89
all 3811
imp 3812 89
= 1134 112
imp 3814 89
all 3815
imp 3816 89
= 1860 5
imp 3818 89
all 3819
imp 3820 89
= 8 512
imp 3822 89
all 3823
imp 3824 89
= 364 1
imp 3825 3826
imp 3821 3827
spec 214 127 1091
spec 3828 17 3829
= 665 168
imp 3831 89
all 3832
imp 3833 89
* 6 112
+ 3835 17
= 3836 519
+ 58 127
= 3838 519
imp 3839 363
imp 3837 3840
imp 3834 3841
= 562 283
imp 3843 89
all 3844
imp 3845 89
* 168 5
+ 3847 112
= 3848 690
* 168 1
+ 3850 364
= 3851 690
imp 3852 204
imp 3849 3853
imp 3846 3854
all 3855
= 1441 561
imp 3857 89
all 3858
imp 3859 89
* 283 5
+ 3861 127
= 3862 866
= 587 866
imp 3864 204
imp 3863 3865
imp 3860 3866
all 3867
all 3868
= 569 873
= 572 873
imp 3871 204
imp 3870 3872
imp 567 3873
all 3874
all 3875
all 3876
= 569 919
= 572 919
imp 3879 204
imp 3878 3880
imp 567 3881
all 3882
all 3883
all 3884
all 3885
spec 581 512 1091
spec 3886 1 3887
spec 3877 5 3888
spec 3869 112 3889
spec 3856 17 3890
spec 3842 127 3891
mp 173 3892 1091
mp 3806 3893 1091
mp 3800 3894 1091
mp 3817 3830 3895
= 1441 168
imp 3897 89
all 3898
imp 3899 89
* 6 364
+ 3901 127
= 3902 519
+ 58 17
= 3904 519
imp 3905 3825
imp 3903 3906
imp 3900 3907
= 1609 283
imp 3909 89
all 3910
imp 3911 89
+ 3847 364
= 3913 690
+ 3850 112
= 3915 690
imp 3916 204
imp 3914 3917
imp 3912 3918
all 3919
= 1614 561
imp 3921 89
all 3922
imp 3923 89
+ 3861 512
= 3925 866
imp 3926 3865
imp 3924 3927
all 3928
all 3929
spec 3877 112 3888
spec 3930 5 3931
spec 3920 127 3932
spec 3908 17 3933
mp 3797 3934 1091
mp 3800 3935 1091
mp 3806 3936 1091
mp 3813 3896 3937
mp 3790 1091 3938
+ 3798 5
= 3799 3940
+ 1 127
= 3942 42
imp 3943 3790
+ 1 364
= 3945 13
imp 3946 3597
all 3947
spec 46 112 1091
spec 3948 5 3949
spec 3944 3798 3950
= 3902 1
= 519 1
= 3836 3904
= 1 364
refl 127
law 3956
subst 3955 127 17 3938 3957
refl 3805
law 3959
subst 3954 17 127 3958 3960
= 1 3836
subst 3962 3805 512 1091 3960
subst 3953 3805 3940 3961 3963
subst 3952 512 3940 3964 1091
mp 3941 3951 3965
mp 737 3939 3966
intro 3967
intro 3968
mp 3806 1091 1091
intro 3970
intro 3971
mp 3808 1091 3972
intro 3973
dne 3974
mp 3806 3969 3975
intro 3976
mp 173 1091 1091
intro 3978
intro 3979
mp 3808 1091 3980
intro 3981
dne 3982
mp 173 3977 3983
intro 3984
+ 3415 17
= 3986 519
imp 3987 89
imp 1295 3988
imp 3989 89
subst 3990 364 193 1091 1091
mp 3809 3985 3991
intro 3992
mp 3800 1091 1091
intro 3994
intro 3995
mp 3802 1091 3996
intro 3997
dne 3998
mp 3800 3993 3999
intro 4000
mp 3797 1091 1091
intro 4002
intro 4003
mp 3802 1091 4004
intro 4005
dne 4006
mp 3797 4001 4007
intro 4008
* 1 364
+ 4010 127
= 4011 519
imp 4012 89
imp 1916 4013
imp 4014 89
subst 4015 364 193 1091 1091
mp 3803 4009 4016
mp 3793 1091 4017
intro 4018
gen 4019
mp 3765 3789 4020
intro 4021
dne 4022
intro 4023
intro 4024
gen 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 749 3762 4031
intro 4032
imp 363 268
imp 229 4034
all 4035
+ 364 17
+ 4037 1
= 4038 5
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
imp 4045 89
imp 229 4046
imp 4047 89
imp 4048 89
all 4049
+ 512 112
+ 4051 1
= 4052 5
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 271 4057
imp 4058 89
imp 4059 89
imp 229 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
spec 281 113 1091
spec 4065 5 4066
* 563 5
s 4068
= 562 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 127
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
= 169 519
imp 4083 89
all 4084
imp 4085 89
* 168 690
s 4087
= 7 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 5
= 866 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
imp 4101 325
imp 4086 4102
all 4103
all 4104
imp 4105 89
imp 4082 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 699 650
imp 683 4115
all 4116
all 4117
imp 4118 89
all 4119
= 8 364
imp 4121 89
all 4122
imp 4123 89
imp 4124 268
imp 229 4125
all 4126
imp 4101 650
imp 4086 4128
all 4129
all 4130
imp 4131 89
all 4132
imp 4133 89
imp 3821 4134
imp 4127 4135
imp 229 4136
* 168 866
s 4138
= 7 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 5
= 873 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 650
imp 511 4153
all 4154
all 4155
imp 4156 89
all 4157
imp 4158 89
imp 1881 4159
imp 271 4160
imp 229 4161
all 4162
= 919 521
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 518 4168
imp 4169 89
imp 4170 650
imp 511 4171
all 4172
all 4173
imp 4174 89
all 4175
imp 4176 89
imp 1892 4177
imp 271 4178
imp 229 4179
all 4180
all 4181
spec 663 127 1091
spec 4182 112 4183
spec 4163 17 4184
spec 4137 1 4185
mp 229 4186 1091
mp 4036 4187 1091
= 1134 4037
imp 4189 89
all 4190
imp 4191 89
= 1860 4051
imp 4193 89
all 4194
imp 4195 89
imp 4056 3821
imp 4196 4197
= 1869 17
imp 4199 89
all 4200
imp 4201 89
imp 108 1881
imp 4202 4203
all 4204
+ 127 5
spec 125 127 1091
spec 4205 4206 4207
spec 4198 1 4208
= 4206 4206
spec 4190 5 1091
refl 4206
law 4212
mp 4210 4211 4213
intro 4214
mp 4192 4209 4215
mp 4042 4216 1091
mp 1142 4188 4217
* 1380 5
s 4219
= 1441 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 364
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4152 325
imp 1820 4234
all 4235
all 4236
imp 4237 89
imp 4233 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
* 563 112
s 4247
= 562 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 127
= 5 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
= 127 1004
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 1002 4266
imp 4267 89
= 112 1004
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 1002 4273
imp 4274 89
imp 4268 4275
imp 4086 4276
all 4277
all 4278
imp 4279 89
imp 4261 4280
imp 4281 89
imp 4282 89
all 4283
imp 4124 416
imp 229 4285
all 4286
imp 3825 497
imp 229 4288
all 4289
* 1380 127
s 4291
= 169 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 17
= 5 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 364 521
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 518 4310
imp 4311 89
imp 4312 535
imp 1820 4313
all 4314
all 4315
imp 4316 89
imp 4305 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 264 4322
imp 4290 4323
imp 493 4324
imp 264 368
imp 229 4326
all 4327
= 169 384
imp 4329 89
all 4330
imp 4331 89
* 1 384
+ 4333 17
= 5 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
= 512 692
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 689 4346
imp 4347 89
= 112 692
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 689 4353
imp 4354 89
imp 4348 4355
imp 511 4356
all 4357
all 4358
imp 4359 89
imp 4341 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 363 4365
imp 4328 4366
imp 359 4367
all 4368
spec 551 1 1091
spec 550 5 4370
spec 4369 112 4371
spec 4325 17 4372
mp 225 4373 1091
mp 4287 4374 1091
= 4052 17
imp 4376 89
all 4377
imp 4378 89
= 113 4051
imp 4380 89
all 4381
imp 4382 89
+ 519 127
= 128 4384
imp 4385 89
all 4386
imp 4387 89
+ 4384 1
= 4389 5
imp 4390 89
all 4391
imp 4392 89
imp 4393 635
imp 4388 4394
spec 1145 4037 1146
spec 4395 5 4396
+ 17 364
= 4398 4037
spec 4381 364 1091
+ 1 112
= 113 4401
spec 15 17 1091
spec 4402 364 4403
mp 4399 4400 4404
intro 4405
mp 4383 4397 4406
mp 4379 4407 1091
mp 117 4375 4408
* 1472 5
s 4410
= 1609 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 512
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 1412 325
imp 1839 4425
all 4426
all 4427
imp 4428 89
imp 4424 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
spec 4435 1 1091
imp 4101 4275
imp 4086 4439
all 4440
all 4441
imp 4442 89
imp 4261 4443
imp 4444 89
spec 4241 17 1091
mp 4261 1091 1091
= 364 1031
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 1030 4452
imp 4453 89
= 127 1031
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 1030 4459
imp 4460 89
imp 4454 4461
imp 3607 4462
= 364 692
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 689 4468
imp 4469 89
imp 4348 4470
imp 1839 4471
all 4472
spec 4473 5 1091
spec 4463 1 4474
mp 4086 4475 1091
imp 2300 4454
imp 3607 4477
imp 1412 4348
imp 1839 4479
all 4480
spec 4481 5 1091
spec 4478 1 4482
mp 4086 4483 1091
mp 4101 4484 1091
mp 4268 4476 4485
intro 4486
intro 4487
gen 4488
gen 4489
mp 4442 4447 4490
intro 4491
mp 4445 4446 4492
intro 4493
mp 4243 4438 4494
intro 4495
intro 4496
mp 4279 1091 1091
intro 4498
intro 4499
mp 4281 1091 4500
intro 4501
dne 4502
mp 4279 4497 4503
intro 4504
intro 4447
intro 4506
mp 4281 1091 4507
intro 4508
dne 4509
mp 4261 4505 4510
intro 4511
mp 4282 4512 1091
mp 4437 1091 4513
intro 4514
gen 4515
mp 4284 4409 4516
intro 4517
dne 4518
mp 4246 1091 4519
intro 4520
gen 4521
mp 4120 4218 4522
intro 4523
dne 4524
intro 4525
mp 4042 1091 1091
intro 4527
intro 4528
mp 4044 1091 4529
intro 4530
dne 4531
mp 4042 4526 4532
intro 4533
mp 4036 1091 1091
intro 4535
intro 4536
mp 4044 1091 4537
intro 4538
dne 4539
mp 4036 4534 4540
intro 4541
mp 4045 1091 1091
intro 4543
intro 4544
mp 4047 1091 4545
intro 4546
dne 4547
mp 4045 4542 4548
intro 4549
mp 229 1091 1091
intro 4551
intro 4552
mp 4047 1091 4553
intro 4554
dne 4555
mp 229 4550 4556
intro 4557
mp 4048 4558 1091
mp 4114 1091 4559
intro 4560
gen 4561
mp 4050 4067 4562
intro 4563
dne 4564
gen 4565
gen 4566
gen 4567
gen 4568
mp 716 4033 4569
intro 4570
imp 699 4275
imp 1067 4572
all 4573
all 4574
imp 4575 89
all 4576
imp 4577 89
imp 264 4578
all 4579
spec 4579 5 1091
mp 1221 4581 1223
intro 4582
imp 1247 4572
all 4584
all 4585
imp 4586 89
all 4587
imp 4588 89
imp 423 4589
imp 4579 4590
all 4591
imp 1275 651
all 4593
all 4594
imp 4595 89
all 4596
imp 4597 89
imp 1259 4598
ind 4579
= 0 318
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 307 4605
imp 4606 89
imp 1011 4607
imp 1275 4608
all 4609
all 4610
spec 4596 0 1091
mp 4611 4612 1321
intro 4613
intro 4614
mp 4599 4600 4615
mp 264 1091 1091
= 169 563
imp 4618 89
all 4619
imp 4620 89
imp 4101 535
imp 4621 4622
all 4623
all 4624
imp 4625 89
all 4626
imp 4627 89
imp 1038 89
all 4629
imp 699 89
all 4631
imp 4632 89
= 866 318
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 307 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
all 4643
spec 335 364 1091
spec 4644 127 4645
spec 4633 5 4646
= 169 1380
imp 4648 89
all 4649
imp 4650 89
imp 4152 4355
imp 4651 4652
all 4653
all 4654
imp 4655 89
all 4656
imp 4657 89
= 169 2121
imp 4659 89
all 4660
imp 4661 89
+ 2126 17
= 5 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4470 4355
imp 683 4671
all 4672
all 4673
imp 4674 89
imp 4670 4675
imp 4676 89
imp 4677 89
all 4678
imp 4124 1945
imp 229 4680
all 4681
= 169 2153
imp 4683 89
all 4684
imp 4685 89
+ 2158 17
= 5 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
= 512 4094
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4092 4699
imp 4700 89
= 112 4094
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4092 4706
imp 4707 89
imp 4701 4708
imp 4086 4709
all 4710
all 4711
imp 4712 89
imp 4694 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4124 4718
imp 4682 4719
imp 3261 4720
= 59 519
imp 4722 89
all 4723
imp 4724 89
imp 264 4725
imp 229 4726
all 4727
= 169 884
imp 4729 89
all 4730
imp 4731 89
+ 889 17
= 5 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
= 519 4145
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4143 4745
imp 4746 89
= 112 4145
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4143 4752
imp 4753 89
imp 4747 4754
imp 511 4755
all 4756
all 4757
imp 4758 89
imp 4740 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 3825 4764
imp 4728 4765
imp 3300 4766
all 4767
= 690 521
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 518 4773
imp 4774 89
imp 4775 535
imp 511 4776
all 4777
all 4778
imp 4779 89
imp 507 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 264 4785
imp 500 4786
imp 493 4787
all 4788
all 4789
spec 551 5 1091
spec 4790 112 4791
spec 4768 17 4792
spec 4721 1 4793
mp 359 4794 1091
= 8 519
imp 4796 89
all 4797
imp 4798 89
imp 4799 1945
imp 229 4800
spec 4801 1 1091
mp 229 4802 1091
= 25 364
imp 4804 89
all 4805
imp 4806 89
imp 1142 108
imp 4807 4808
spec 125 1 1091
spec 124 112 4810
spec 4809 364 4811
mp 363 4812 1091
mp 1910 4813 1091
mp 3825 4803 4814
intro 4815
intro 4816
gen 4817
mp 371 4795 4818
= 1869 127
imp 4820 89
all 4821
imp 4822 89
= 25 690
imp 4824 89
all 4825
imp 4826 89
imp 1892 108
imp 4827 4828
spec 124 512 4810
spec 4829 112 4830
= 7 2106
imp 4832 89
all 4833
imp 4834 89
+ 2111 5
= 690 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
= 8 690
imp 4844 89
all 4845
imp 4846 89
imp 4843 4847
= 8 866
imp 4849 89
all 4850
imp 4851 89
imp 4101 4852
all 4853
= 873 318
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 307 4859
imp 4860 89
= 8 873
imp 4862 89
all 4863
imp 4864 89
imp 4861 4865
all 4866
all 4867
spec 556 512 1091
spec 4868 364 4869
spec 4854 17 4870
spec 4848 1 4871
mp 1038 4872 1091
mp 4799 4831 4873
mp 4823 4874 1091
mp 363 4819 4875
= 169 1472
imp 4877 89
all 4878
imp 4879 89
imp 1412 4708
imp 4880 4881
all 4882
all 4883
imp 4884 89
all 4885
imp 4886 89
spec 4885 1 1091
= 5 364
imp 4889 89
= 665 519
imp 4891 89
all 4892
imp 4893 89
= 7 1013
imp 4895 89
all 4896
imp 4897 89
+ 1018 5
= 512 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
= 127 4899
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4898 4911
imp 4912 89
imp 4906 4913
imp 4894 4914
= 364 4145
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4143 4920
imp 4921 89
imp 4747 4922
imp 1820 4923
all 4924
spec 4925 5 1091
spec 4915 1 4926
mp 683 4927 1091
* 283 873
s 4929
= 7 4930
imp 4931 89
all 4932
imp 4933 89
* 1 4930
+ 4935 5
= 919 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
imp 4943 4906
imp 4894 4944
imp 1357 4747
imp 1820 4946
all 4947
spec 4948 5 1091
spec 4945 1 4949
mp 683 4950 1091
mp 4152 4951 1091
mp 4470 4928 4952
intro 4953
= 25 512
imp 4955 89
all 4956
imp 4957 89
imp 739 1295
imp 121 4959
spec 210 5 1091
spec 4960 364 4961
= 665 6
imp 4963 89
all 4964
imp 4965 89
imp 4966 121
spec 252 5 1091
spec 4967 364 4968
mp 4651 4969 1091
mp 4958 4962 4970
mp 4890 4971 1091
mp 683 4954 4972
mp 4355 1091 4973
intro 4974
* 6 690
s 4976
= 169 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 17
= 127 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
= 1 17
refl 5
law 4992
subst 4991 5 364 1091 4993
* 1472 690
s 4995
= 7 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 5
= 127 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
= 562 1382
imp 5010 89
all 5011
imp 5012 89
+ 1387 127
= 873 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5013 5019
imp 5020 89
= 1441 1635
imp 5022 89
all 5023
imp 5024 89
+ 1640 364
= 919 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
imp 1648 1911
imp 5033 5034
spec 1988 112 2026
spec 5035 1 5036
mp 5021 5037 1091
mp 1395 5038 1091
subst 5009 112 1 5039 1091
intro 5040
= 169 2030
imp 5042 89
all 5043
imp 5044 89
+ 2035 17
= 919 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
= 1 512
refl 364
law 5055
subst 5054 364 5 4994 5056
subst 5053 5 364 5057 1091
mp 1395 5041 5058
subst 4990 364 5 4994 5059
mp 4355 1091 5060
intro 5061
mp 4890 4975 5062
intro 5063
dne 5064
intro 5065
intro 5066
gen 5067
gen 5068
mp 4655 4888 5069
intro 5070
intro 5071
mp 4674 1091 1091
intro 5073
intro 5074
mp 4676 1091 5075
intro 5076
dne 5077
mp 4674 5072 5078
intro 5079
mp 4670 1091 1091
intro 5081
intro 5082
mp 4676 1091 5083
intro 5084
dne 5085
mp 4670 5080 5086
intro 5087
mp 4677 5088 1091
mp 4887 1091 5089
intro 5090
gen 5091
mp 4679 4876 5092
intro 5093
dne 5094
mp 4658 1091 5095
intro 5096
gen 5097
mp 4630 4647 5098
intro 5099
dne 5100
mp 4628 1091 5101
intro 5102
gen 5103
mp 4577 4617 5104
intro 5105
dne 5106
intro 5107
= 25 168
imp 5109 89
all 5110
imp 5111 89
imp 186 108
imp 5112 5113
spec 124 193 4810
spec 5114 17 5115
spec 102 1 1091
mp 102 5116 5117
mp 423 5118 1091
mp 264 5108 5119
intro 5120
intro 5121
gen 5122
mp 4592 4616 5123
mp 4580 4583 5124
intro 5125
intro 5126
intro 5127
gen 5128
gen 5129
gen 5130
gen 5131
mp 664 4571 5132
intro 5133
+ 470 5
= 5135 364
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 616 5140
imp 5141 89
+ 470 17
= 5143 364
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 460 5148
imp 5149 89
= 665 2121
imp 5151 89
all 5152
imp 5153 89
* 2121 1
+ 5155 112
= 5156 512
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
+ 5155 5
= 5164 512
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 2125 5169
imp 5170 89
imp 5171 738
imp 5163 5172
* 2153 1
+ 5174 17
= 5175 519
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 4686 5180
imp 5181 89
+ 5174 5
= 5183 519
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 2157 5188
imp 5189 89
imp 5190 104
imp 5182 5191
all 5192
= 587 690
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 586 5198
imp 5199 89
= 289 690
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 287 5205
imp 5206 89
imp 5207 104
imp 5200 5208
all 5209
all 5210
spec 606 127 1091
spec 5211 302 5212
spec 5193 5 5213
spec 5173 1 5214
imp 2134 5171
* 514 1
+ 5217 5
= 5218 519
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 518 5223
imp 5224 89
imp 528 5225
all 5226
= 690 318
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 307 5232
imp 5233 89
= 309 690
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 307 5239
imp 5240 89
imp 5234 5241
all 5242
all 5243
spec 611 127 1091
spec 5244 112 5245
spec 5227 17 5246
spec 5216 5 5247
mp 469 5248 1091
mp 5150 5215 5249
spec 5216 1 5247
mp 624 5251 1091
mp 5142 5250 5252
intro 5253
intro 5254
gen 5255
gen 5256
gen 5257
gen 5258
gen 5259
mp 631 5134 5260
intro 5261
mp 307 1091 1091
intro 5263
intro 5264
mp 324 1091 5265
intro 5266
dne 5267
mp 307 1091 5268
mp 322 1091 1091
intro 5270
intro 5271
mp 324 1091 5272
intro 5273
dne 5274
spec 5145 1 1091
* 428 5
+ 5277 17
= 5278 1
subst 3955 127 318 1091 3957
= 5278 42
= 470 461
spec 66 303 1091
spec 5282 1 5283
refl 309
law 5285
subst 5281 308 317 5284 5286
subst 5279 318 127 5280 5287
mp 310 5276 5288
intro 5289
mp 5147 1091 5290
intro 5291
gen 5292
mp 321 5275 5293
intro 5294
dne 5295
mp 313 5269 5296
intro 5297
intro 5298
gen 5299
gen 5300
gen 5301
gen 5302
mp 612 5262 5303
intro 5304
imp 573 89
all 5306
+ 568 17
= 569 5308
= 3942 4401
imp 5310 2796
spec 3948 17 3949
spec 5311 568 5312
* 563 17
+ 5314 127
= 5315 1
* 563 1
+ 5317 112
+ 5314 112
= 5318 5319
imp 264 738
imp 121 5321
spec 214 5 1091
spec 5322 1 5323
= 665 563
imp 5325 89
all 5326
imp 5327 89
+ 4068 112
= 5329 512
+ 5317 127
= 5331 512
imp 5332 204
imp 5330 5333
imp 1924 5334
= 1441 1472
imp 5336 89
all 5337
imp 5338 89
+ 4219 127
= 5340 519
* 1380 1
+ 5342 364
= 5343 519
imp 5344 204
imp 5341 5345
imp 5339 5346
all 5347
= 1609 1504
imp 5349 89
all 5350
imp 5351 89
+ 4410 364
= 5353 690
* 1472 1
+ 5355 17
= 5356 690
imp 5357 204
imp 5354 5358
imp 5352 5359
all 5360
all 5361
= 562 2688
imp 5363 89
all 5364
imp 5365 89
* 1504 5
+ 5367 112
= 5368 866
* 1504 1
+ 5370 17
= 5371 866
imp 5372 204
imp 5369 5373
imp 5366 5374
all 5375
all 5376
all 5377
all 3877
spec 581 364 1091
spec 5379 127 5380
spec 5378 17 5381
spec 5362 112 5382
spec 5348 1 5383
spec 5335 5 5384
mp 5328 5385 1091
mp 573 5386 1091
mp 570 5387 1091
mp 108 5324 5388
= 1441 1380
imp 5390 89
all 5391
imp 5392 89
= 5315 512
= 5318 512
imp 5395 264
imp 5394 5396
imp 5393 5397
= 1609 1472
imp 5399 89
all 5400
imp 5401 89
+ 4219 364
= 5403 519
+ 5342 127
= 5405 519
imp 5406 204
imp 5404 5407
imp 5402 5408
all 5409
= 1614 1504
imp 5411 89
all 5412
imp 5413 89
+ 4410 512
= 5415 690
imp 5416 5358
imp 5414 5417
all 5418
all 5419
spec 5378 112 5381
spec 5420 17 5421
spec 5410 5 5422
spec 5398 1 5423
mp 567 5424 1091
mp 570 5425 1091
mp 573 5426 1091
mp 204 5389 5427
subst 4991 5 1 5428 4993
subst 2244 1 5 5429 2332
refl 5308
law 5431
subst 5320 5 1 5430 5432
= 1 5329
refl 572
law 5435
subst 5434 572 364 1091 5436
subst 2798 572 5308 5433 5437
subst 5316 364 5308 5438 1091
mp 5309 5313 5439
mp 2505 1091 5440
intro 5441
gen 5442
mp 5307 1091 5443
intro 5444
dne 5445
mp 37 1091 5446
intro 5447
gen 5448
mp 590 1091 5449
intro 5450
dne 5451
intro 5452
mp 598 1091 1091
intro 5454
intro 5455
mp 600 1091 5456
intro 5457
dne 5458
mp 598 5453 5459
intro 5460
mp 287 1091 1091
intro 5462
intro 5463
mp 600 1091 5464
intro 5465
dne 5466
mp 287 5461 5467
intro 5468
mp 601 5469 1091
intro 5470
mp 591 1091 1091
intro 5472
intro 5473
mp 593 1091 5474
intro 5475
dne 5476
mp 591 5471 5477
intro 5478
mp 586 1091 1091
intro 5480
intro 5481
mp 593 1091 5482
intro 5483
dne 5484
mp 586 5479 5485
intro 5486
mp 594 5487 1091
intro 5488
intro 5489
gen 5490
gen 5491
gen 5492
gen 5493
mp 607 5305 5494
intro 5495
s 5315
+ 5497 1
= 5498 5315
imp 5499 89
all 5500
imp 5501 89
spec 181 569 1091
+ 5329 1
= 5504 5315
imp 5505 89
all 5506
imp 5507 89
= 5498 5329
imp 5509 89
all 5510
imp 5511 89
* 1380 112
+ 5513 364
s 5514
+ 5515 1
* 1380 17
+ 5517 127
= 5516 5518
imp 5519 89
all 5520
imp 5521 89
+ 5518 1
= 5523 5
imp 5524 89
all 5525
imp 5526 89
= 5516 5
imp 5528 89
all 5529
imp 5530 89
imp 5527 5531
imp 5522 5532
* 1472 127
+ 5534 512
s 5535
+ 5536 1
= 5537 17
imp 5538 89
all 5539
imp 5540 89
= 5537 5
imp 5542 89
all 5543
imp 5544 89
imp 108 5545
imp 5541 5546
all 5547
s 569
spec 125 5549 1091
spec 5548 572 5550
spec 5533 569 5551
+ 5314 563
+ 5553 1
= 5554 5329
imp 5555 89
all 5556
imp 5557 89
= 5498 5553
imp 5559 89
all 5560
imp 5561 89
+ 5513 1380
= 5516 5563
imp 5564 89
all 5565
imp 5566 89
+ 5563 1
= 5568 5
imp 5569 89
all 5570
imp 5571 89
imp 5572 5531
imp 5567 5573
+ 568 561
spec 5548 5575 5550
spec 5574 572 5576
+ 5314 561
+ 5578 1
= 5579 5553
imp 5580 89
all 5581
imp 5582 89
= 5498 5578
imp 5584 89
all 5585
imp 5586 89
+ 5513 563
= 5516 5588
imp 5589 89
all 5590
imp 5591 89
+ 5588 1
= 5593 5
imp 5594 89
all 5595
imp 5596 89
imp 5597 5531
imp 5592 5598
+ 568 283
spec 5548 5600 5550
spec 5599 5575 5601
= 5549 5600
= 5497 1
imp 5604 5531
spec 110 5549 1091
spec 5605 5600 5606
= 1 5578
addS 568 112
law 5609
refl 5600
law 5611
subst 5608 5600 5549 5610 5612
mp 5603 5607 5613
mp 5587 5602 5614
+ 5314 1
= 5616 5314
imp 5617 89
all 5618
imp 5619 89
+ 5513 1
= 5621 5513
imp 5622 89
all 5623
imp 5624 89
+ 5513 5
= 5593 5626
imp 5627 89
all 5628
imp 5629 89
imp 1916 5630
imp 5625 5631
+ 5534 1
= 5633 5534
imp 5634 89
all 5635
imp 5636 89
+ 5534 17
+ 5638 1
+ 5534 5
= 5639 5640
imp 5641 89
all 5642
imp 5643 89
imp 108 5644
imp 5637 5645
all 5646
* 1504 364
+ 5648 1
= 5649 112
imp 5650 89
all 5651
imp 5652 89
+ 5648 17
+ 5654 1
= 5655 135
imp 5656 89
all 5657
imp 5658 89
imp 108 5659
imp 5653 5660
all 5661
all 5662
spec 144 568 1091
spec 5663 568 5664
spec 5647 283 5665
spec 5632 561 5666
spec 92 568 1091
mp 5620 5667 5668
mp 567 5669 1091
mp 5583 5615 5670
mp 5562 5577 5671
+ 4068 1
= 5673 5329
imp 5674 89
all 5675
imp 5676 89
= 5554 4068
imp 5678 89
all 5679
imp 5680 89
= 5568 5517
imp 5682 89
all 5683
imp 5684 89
+ 5517 1
= 5686 5
imp 5687 89
all 5688
imp 5689 89
imp 5690 5572
imp 5685 5691
+ 5534 1472
+ 5693 1
= 5694 17
imp 5695 89
all 5696
imp 5697 89
= 5694 5
imp 5699 89
all 5700
imp 5701 89
imp 108 5702
imp 5698 5703
all 5704
spec 125 5575 1091
spec 5705 571 5706
spec 5692 572 5707
* 563 168
+ 5709 1
= 5710 4068
imp 5711 89
all 5712
imp 5713 89
= 5554 5709
imp 5715 89
all 5716
imp 5717 89
* 1380 283
= 5568 5719
imp 5720 89
all 5721
imp 5722 89
+ 5719 1
= 5724 5
imp 5725 89
all 5726
imp 5727 89
imp 5728 5572
imp 5723 5729
* 561 6
spec 5705 5731 5706
spec 5730 571 5732
= 5575 5731
= 5553 1
imp 5735 5572
spec 110 5575 1091
spec 5736 5731 5737
= 1 5709
mulS 561 5
law 5740
refl 5731
law 5742
subst 5739 5731 5575 5741 5743
mp 5734 5738 5744
mp 5718 5733 5745
= 1441 563
imp 5747 89
all 5748
imp 5749 89
= 1609 1380
imp 5751 89
all 5752
imp 5753 89
= 5724 4219
imp 5755 89
all 5756
imp 5757 89
imp 1295 5758
imp 5754 5759
= 1614 1472
imp 5761 89
all 5762
imp 5763 89
* 1472 17
+ 5765 1
= 5766 4410
imp 5767 89
all 5768
imp 5769 89
imp 108 5770
imp 5764 5771
all 5772
= 1667 112
imp 5774 89
all 5775
imp 5776 89
* 1504 17
+ 5778 1
= 5779 148
imp 5780 89
all 5781
imp 5782 89
imp 108 5783
imp 5777 5784
all 5785
all 5786
spec 157 561 1091
spec 5787 561 5788
spec 5773 6 5789
spec 5760 1 5790
spec 92 561 1091
mp 5750 5791 5792
mp 186 5793 1091
mp 5714 5746 5794
mp 5681 5708 5795
= 572 572
spec 5675 17 1091
mp 5797 5798 5436
intro 5799
mp 5677 5796 5800
mp 5558 5672 5801
mp 5512 5552 5802
= 572 569
= 5329 1
imp 5805 5527
spec 110 572 1091
spec 5806 569 5807
= 1 5315
refl 569
law 5810
subst 5809 569 364 1091 5811
subst 5805 364 569 5812 1091
mp 5804 5808 5813
mp 5508 5803 5814
mp 5502 5503 5815
intro 5816
imp 204 89
spec 559 1 1091
spec 558 5 5819
mp 5818 5820 1091
mp 186 5817 5821
intro 5822
dne 5823
intro 5824
intro 5825
intro 5826
gen 5827
gen 5828
gen 5829
gen 5830
gen 5831
gen 5832
mp 582 5496 5833
intro 5834
imp 2244 89
spec 210 1 1091
spec 209 5 5837
imp 272 264
spec 206 5 1091
spec 5839 1 5840
mp 200 5841 1091
mp 204 5838 5842
imp 738 121
spec 110 5 1091
spec 5844 1 5845
subst 2244 1 5 1091 2332
mp 104 5846 5847
mp 108 1091 5848
intro 5849
mp 5836 5843 5850
intro 5851
gen 5852
gen 5853
mp 560 5835 5854
intro 5855
+ 5 317
= 5857 127
spec 4805 317 1091
* 5 428
+ 17 5860
= 5861 1
= 25 42
spec 15 5 1091
spec 5863 317 5864
subst 5862 318 127 5280 5865
mp 5858 5859 5866
intro 5867
mp 4807 1091 5868
intro 5869
gen 5870
mp 321 5275 5871
intro 5872
dne 5873
intro 5874
gen 5875
gen 5876
gen 5877
gen 5878
mp 557 5856 5879
intro 5880
s 3901
* 5882 1
* 2121 17
s 5884
= 5883 5885
imp 5886 89
all 5887
imp 5888 89
imp 756 5889
all 5890
imp 5891 89
all 5892
imp 204 368
imp 229 5894
all 5895
* 6 512
s 5897
* 5898 1
* 848 17
s 5900
= 5899 5901
imp 5902 89
all 5903
imp 5904 89
imp 423 5905
all 5906
imp 5907 89
all 5908
imp 5909 89
imp 5896 5910
imp 359 5911
spec 442 17 1091
spec 5912 5 5913
mp 493 5914 1091
mp 500 5915 1091
+ 2126 112
= 5 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5154 5922
imp 5923 89
imp 699 4355
imp 683 5925
all 5926
all 5927
imp 5928 89
imp 5924 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
s 5277
* 427 364
+ 5936 17
* 5935 5937
+ 364 5938
= 5939 462
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 460 5944
imp 5945 89
* 2153 112
s 5947
* 2152 519
+ 5949 127
* 5948 5950
+ 519 5951
= 5952 521
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 518 5957
imp 5958 89
imp 528 5959
imp 511 5960
all 5961
all 5962
imp 5963 89
imp 5946 5964
imp 5965 89
s 308
* 302 127
+ 5968 5
* 5967 5969
+ 127 5970
spec 5932 5971 1091
= 25 427
imp 5973 89
all 5974
imp 5975 89
imp 121 4966
spec 175 5 1091
spec 5977 302 5978
= 128 427
imp 5980 89
all 5981
imp 5982 89
= 25 127
imp 5984 89
all 5985
imp 5986 89
imp 1142 121
imp 3813 5988
= 128 17
imp 5990 89
all 5991
imp 5992 89
imp 108 635
imp 5993 5994
all 5995
spec 125 5 1091
spec 5996 112 5997
spec 5989 302 5998
mp 5987 5999 1091
+ 832 1
= 6001 427
imp 6002 89
all 6003
imp 6004 89
= 128 832
imp 6006 89
all 6007
imp 6008 89
= 1134 984
imp 6010 89
all 6011
imp 6012 89
+ 984 1
= 6014 5
imp 6015 89
all 6016
imp 6017 89
imp 6018 1142
imp 6013 6019
= 1860 17
imp 6021 89
all 6022
imp 6023 89
imp 108 3821
imp 6024 6025
all 6026
* 51 112
spec 125 112 1091
spec 6027 6028 6029
spec 6020 302 6030
= 112 6028
imp 1911 1142
spec 110 112 1091
spec 6033 6028 6034
= 1 832
spec 56 112 1091
refl 6028
law 6038
subst 6036 6028 112 6037 6039
mp 6032 6035 6040
mp 6009 6031 6041
= 128 127
imp 6043 89
all 6044
imp 6045 89
= 6014 568
imp 6047 89
all 6048
imp 6049 89
imp 1142 6050
imp 3774 6051
= 216 563
imp 6053 89
all 6054
imp 6055 89
* 51 17
+ 6057 1
= 6058 4068
imp 6059 89
all 6060
imp 6061 89
imp 108 6062
imp 6056 6063
all 6064
= 6058 148
imp 6066 89
all 6067
imp 6068 89
imp 108 6069
imp 493 6070
all 6071
all 6072
spec 157 51 1091
spec 6073 168 6074
spec 6065 112 6075
spec 6052 112 6076
spec 220 17 1091
mp 3770 6077 6078
spec 92 112 1091
mp 6046 6079 6080
mp 6005 6042 6081
mp 5983 6000 6082
mp 5976 5979 6083
mp 460 1091 6084
* 1 5969
+ 6086 127
* 6087 303
+ 6088 5
= 5971 6089
spec 5941 6087 1091
s 470
* 6092 5937
+ 364 6093
* 1 5937
+ 6095 364
* 6096 428
+ 6097 17
= 6094 6098
s 5155
* 2120 512
+ 6101 5
* 6100 6102
+ 512 6103
* 1 6102
+ 6105 512
* 6106 2121
+ 6107 5
= 6104 6108
all 6109
s 5174
* 2152 17
+ 6112 5
* 6111 6113
+ 17 6114
* 1 6113
+ 6116 17
* 6117 2153
+ 6118 5
= 6115 6119
all 6120
all 6121
spec 455 302 1091
spec 6122 127 6123
spec 6110 5 6124
spec 6099 1 6125
mp 6090 6091 6126
intro 6127
mp 5943 6085 6128
intro 6129
mp 5946 1091 6130
= 5217 5951
imp 6132 89
all 6133
imp 6134 89
= 690 4733
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 4732 6140
imp 6141 89
* 884 1
= 6143 5
imp 6144 89
all 6145
imp 6146 89
+ 690 5
= 6148 4733
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 4732 6153
imp 6154 89
imp 6147 6155
imp 6142 6156
+ 6101 112
* 5885 6158
* 561 690
s 6160
= 169 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 17
= 866 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
* 6161 1
= 6175 5
imp 6176 89
all 6177
imp 6178 89
+ 866 5
= 6180 6167
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6165 6185
imp 6186 89
imp 6179 6187
imp 6174 6188
all 6189
* 868 1
= 6191 5
imp 6192 89
all 6193
imp 6194 89
+ 873 5
= 6196 875
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 872 6201
imp 6202 89
imp 6195 6203
imp 882 6204
all 6205
all 6206
+ 919 5
= 6208 462
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 460 6213
imp 6214 89
imp 474 6215
imp 2311 6216
all 6217
all 6218
all 6219
spec 488 512 1091
spec 6220 364 6221
spec 6207 5 6222
spec 6190 1 6223
spec 6157 6159 6224
mp 528 6225 1091
= 5217 5948
imp 6227 89
all 6228
imp 6229 89
* 1380 519
s 6231
* 6232 127
s 6233
= 6143 6234
imp 6235 89
all 6236
imp 6237 89
* 6234 5
= 6143 6239
imp 6240 89
all 6241
imp 6242 89
imp 6238 6243
= 6175 17
imp 6245 89
all 6246
imp 6247 89
= 6175 69
imp 6249 89
all 6250
imp 6251 89
imp 6248 6252
all 6253
spec 249 5882 1091
spec 6254 5885 6255
spec 6244 6158 6256
* 6 519
s 6258
* 6259 1
= 6260 6234
imp 6261 89
all 6262
imp 6263 89
imp 3265 6264
spec 6265 5 1091
mp 511 6266 1091
mp 6230 6257 6267
mp 6135 6226 6268
intro 6269
intro 6270
gen 6271
gen 6272
mp 5963 6131 6273
intro 6274
mp 5966 5972 6275
intro 6276
mp 5934 1091 6277
intro 6278
gen 6279
mp 5893 5916 6280
intro 6281
dne 6282
intro 6283
intro 6284
intro 6285
gen 6286
gen 6287
gen 6288
gen 6289
mp 552 5881 6290
intro 6291
mp 460 1091 1091
intro 6293
intro 6294
mp 468 1091 6295
intro 6296
dne 6297
mp 460 1091 6298
mp 466 1091 1091
intro 6300
intro 6301
mp 468 1091 6302
intro 6303
dne 6304
+ 512 17
= 6306 5917
imp 6307 89
all 6308
imp 6309 89
= 5155 17
imp 6311 89
all 6312
+ 519 112
+ 2158 127
= 6314 6315
imp 6316 89
all 6317
imp 6318 89
* 8 2121
+ 6320 112
= 6306 6321
spec 6317 8 1091
* 18 2153
+ 6324 127
= 4401 6325
* 5 2121
+ 6327 112
= 1 519
refl 512
law 6330
subst 6329 512 6328 1091 6331
* 17 2153
+ 6333 127
+ 6334 1
= 6335 6325
* 2153 5
= 1 6337
refl 5155
law 6339
subst 6338 5155 17 1091 6340
subst 1946 17 5155 6341 2048
+ 6334 6337
= 6343 1
* 127 364
* 1 6345
* 5 6345
* 5 364
+ 6348 112
+ 6347 6349
+ 5 6350
+ 4010 6351
+ 6346 6352
+ 1 6353
= 1 6325
= 6325 1
+ 6347 6348
+ 5 6357
+ 4010 6358
+ 6346 6359
+ 1 6360
+ 6361 112
* 364 512
* 5 6363
* 5 512
* 17 6363
* 17 512
+ 6366 6367
+ 17 6368
+ 6365 6369
+ 6364 6370
+ 5 6371
+ 6372 127
= 6373 1
+ 6360 112
+ 1 6375
+ 6371 127
+ 5 6377
= 6378 8
= 6377 1
+ 6359 112
+ 6346 6381
+ 6370 127
+ 6364 6383
+ 6364 1
= 6384 6385
= 6383 1
+ 6358 112
+ 4010 6388
+ 6369 127
+ 6365 6390
+ 6365 1
= 6391 6392
= 6390 1
+ 6357 112
+ 5 6395
+ 6368 127
+ 17 6397
= 6398 25
+ 6368 1
+ 6367 1
+ 6366 6401
= 6400 6402
* 512 519
* 112 6404
+ 6405 5
+ 6406 1
+ 6405 8
= 6407 6408
all 6409
spec 23 6347 1091
spec 6410 6348 6411
spec 6403 112 6412
refl 6396
law 6414
subst 6399 6395 6350 6413 6415
+ 6369 1
+ 17 6400
= 6417 6418
+ 112 8
= 159 6420
all 6421
spec 23 5 1091
spec 6422 6357 6423
spec 6419 112 6424
subst 6394 6396 6351 6416 6425
refl 6389
law 6427
subst 6393 6388 6351 6426 6428
+ 6370 1
+ 6365 6417
= 6430 6431
* 17 519
+ 6433 5
+ 6434 1
+ 6433 8
= 6435 6436
all 6437
spec 23 4010 1091
spec 6438 6358 6439
spec 6432 112 6440
subst 6387 6389 6352 6429 6441
refl 6382
law 6443
subst 6386 6381 6352 6442 6444
+ 6371 1
+ 6364 6430
= 6446 6447
* 17 6404
+ 6449 5
+ 6450 1
+ 6449 8
= 6451 6452
all 6453
spec 23 6346 1091
spec 6454 6359 6455
spec 6448 112 6456
subst 6380 6382 6353 6445 6457
refl 6376
law 6459
subst 6379 6375 6353 6458 6460
+ 6372 1
+ 5 6446
= 6462 6463
spec 23 1 1091
spec 22 6360 6465
spec 6464 112 6466
subst 6374 6376 6354 6461 6467
= 6325 3942
= 6324 1
+ 6345 364
+ 51 6471
* 13 6472
+ 5 17
+ 6363 512
+ 51 6475
* 6474 6476
= 6477 1
+ 6346 4010
+ 1 6479
+ 6480 6358
+ 6364 6365
+ 5 6482
+ 6483 6369
= 6484 1
+ 6479 6358
+ 1 6486
+ 6482 6369
+ 5 6488
= 6489 8
+ 6482 1
+ 6364 6392
= 6491 6492
spec 6454 4010 6455
spec 6493 6358 6494
refl 6487
law 6496
subst 6490 6486 6360 6495 6497
+ 6483 1
+ 5 6491
= 6499 6500
spec 22 6479 6465
spec 6501 6358 6502
subst 6485 6487 6361 6498 6503
* 1 6472
* 5 6472
+ 6505 6506
* 5 6476
* 17 6476
+ 6508 6509
= 6510 1
+ 6480 6506
+ 6483 6509
= 6513 6499
= 6509 1
* 5 51
* 5 6471
+ 6516 6517
* 17 51
* 17 6475
+ 6519 6520
= 6521 1
+ 5 6517
+ 17 6520
= 6524 25
+ 6363 1
* 17 6526
+ 6366 70
= 6527 6528
* 112 8
+ 148 238
= 6530 6531
all 6532
spec 74 5 1091
spec 6533 6345 6534
spec 6529 364 6535
refl 6523
law 6537
subst 6525 6517 6357 6536 6538
+ 1 6520
= 6521 6540
spec 53 5 1091
refl 6518
law 6543
subst 6541 6516 5 6542 6544
subst 6522 6523 6358 6539 6545
* 17 216
+ 6519 70
= 6547 6548
spec 6533 51 6534
spec 6549 6471 6550
subst 6515 6518 6358 6546 6551
refl 6512
law 6553
subst 6514 6506 6358 6552 6554
+ 1 6509
= 6510 6556
= 6508 1
* 1 6471
+ 52 6559
* 5 6475
+ 6516 6561
= 6562 1
+ 1 6559
+ 5 6561
= 6565 8
* 5 6526
+ 6364 59
= 6567 6568
spec 74 1 1091
spec 73 6345 6570
spec 6569 364 6571
refl 6564
law 6573
subst 6566 6559 6479 6572 6574
+ 1 6561
= 6562 6576
spec 53 1 1091
refl 6560
law 6579
subst 6577 52 1 6578 6580
subst 6563 6564 6480 6575 6581
* 5 216
+ 6516 59
= 6583 6584
spec 73 51 6570
spec 6585 6471 6586
subst 6558 6560 6480 6582 6587
refl 6507
law 6589
subst 6557 6505 6480 6588 6590
subst 6511 6512 6481 6555 6591
* 6474 1
+ 59 70
= 6593 6594
spec 80 1 1091
spec 79 5 6596
spec 6595 6472 6597
subst 6478 6507 6481 6592 6598
subst 6478 6481 6361 6504 6599
* 13 2121
* 6474 2153
= 6602 6593
= 2153 1
+ 6471 51
+ 6475 51
= 6606 1
+ 51 364
+ 6345 6608
+ 6363 216
+ 51 6526
= 6610 6611
+ 6404 8
+ 6404 1
+ 5 6614
= 6613 6615
all 6616
spec 34 6345 1091
spec 6617 51 6618
spec 6612 364 6619
+ 364 51
+ 6345 6621
+ 512 51
+ 6363 6623
= 6624 6526
+ 1 512
= 1860 6626
spec 15 364 1091
spec 6627 51 6628
refl 6622
law 6630
subst 6625 6621 6608 6629 6631
+ 6475 1
+ 6363 1860
= 6633 6634
+ 6404 5
+ 6636 1
= 6637 6613
all 6638
spec 23 6345 1091
spec 6639 364 6640
spec 6635 51 6641
subst 6607 6622 6609 6632 6642
subst 6607 6609 6472 6620 6643
s 6471
= 1 6606
+ 6471 0
s 6647
+ 6475 0
s 6649
= 6650 193
add0 6471
law 6652
refl 6648
law 6654
subst 6651 6647 6471 6653 6655
addS 6471 0
law 6657
subst 6607 6648 6645 6656 6658
refl 6605
law 6660
subst 6646 6605 6645 6659 6661
= 2153 193
= 2152 1
+ 51 127
* 6665 364
* 6608 512
= 6667 1
+ 364 6345
spec 6627 6345 6628
+ 984 6345
+ 817 6363
+ 1 6363
= 6672 6673
spec 56 364 1091
refl 6671
law 6676
subst 6674 984 364 6675 6677
* 6608 1
+ 55 1778
= 6679 6680
+ 51 5
* 6682 1
+ 55 59
= 6683 6684
all 6685
spec 80 51 1091
spec 6686 127 6687
spec 6681 364 6688
subst 6668 6671 6669 6678 6689
subst 6668 6669 6471 6670 6690
* 1 512
= 2152 6692
= 563 1
+ 127 51
= 1134 3945
spec 15 127 1091
spec 6696 51 6697
= 1 6621
= 6621 1
+ 127 0
s 6701
+ 364 0
s 6703
= 6704 193
add0 127
law 6706
refl 6702
law 6708
subst 6705 6701 127 6707 6709
addS 127 0
law 6711
subst 6700 6702 561 6710 6712
refl 6695
law 6714
subst 6699 6695 561 6713 6715
subst 6694 6695 6665 6698 6716
refl 2120
law 6718
subst 6693 561 6665 6717 6719
subst 6664 6666 6471 6691 6720
refl 2121
law 6722
subst 6663 2120 6471 6721 6723
subst 6604 6645 6605 6662 6724
subst 6604 6605 6472 6644 6725
refl 6601
law 6727
subst 6603 2121 6472 6726 6728
= 6324 2158
spec 5863 1 5864
refl 6320
law 6732
subst 6730 8 13 6731 6733
subst 6470 6601 6473 6729 6734
subst 6470 6473 6361 6600 6735
refl 6321
law 6737
subst 6469 6320 6361 6736 6738
subst 6356 6362 6354 6468 6739
subst 6355 6321 6354 6740 6738
+ 6351 6480
+ 6367 127
+ 6366 6743
+ 17 6744
+ 6745 6483
= 6746 1
+ 4010 6350
+ 6346 6748
+ 1 6749
+ 5 6750
+ 6365 6744
+ 6364 6752
+ 5 6753
+ 17 6754
= 6755 1
+ 5 6749
+ 1 6757
+ 17 6753
+ 5 6759
= 6760 8
= 6759 1
+ 5 6748
+ 6346 6763
+ 17 6752
+ 6364 6765
= 6766 6385
+ 17 6392
+ 6365 25
= 6768 6769
+ 5 113
= 6420 6771
all 6772
spec 34 5 1091
spec 6773 4010 6774
spec 6770 6350 6775
refl 6764
law 6777
subst 6767 6763 6352 6776 6778
+ 17 6385
+ 6364 25
= 6780 6781
spec 6773 6346 6774
spec 6782 6748 6783
subst 6762 6764 6353 6779 6784
refl 6758
law 6786
subst 6761 6757 6353 6785 6787
spec 6773 1 6774
spec 32 6749 6789
subst 6756 6758 6354 6788 6790
+ 6350 6480
+ 5 6792
+ 6744 6483
+ 17 6794
= 6795 25
= 6794 1
+ 4010 6349
+ 6346 6798
+ 1 6799
+ 6347 6800
+ 6365 6743
+ 6364 6802
+ 5 6803
+ 6366 6804
= 6805 1
+ 6347 6799
+ 1 6807
+ 6366 6803
+ 5 6809
= 6810 8
= 6809 1
+ 6347 6798
+ 6346 6813
+ 6366 6802
+ 6364 6815
= 6816 6385
+ 6366 6392
+ 6366 1
+ 6365 6819
= 6818 6820
+ 6405 1
+ 5 6822
= 6408 6823
all 6824
spec 34 6347 1091
spec 6825 4010 6826
spec 6821 6349 6827
refl 6814
law 6829
subst 6817 6813 6748 6828 6830
+ 6366 6385
+ 6364 6819
= 6832 6833
spec 6825 6346 6826
spec 6834 6798 6835
subst 6812 6814 6749 6831 6836
refl 6808
law 6838
subst 6811 6807 6749 6837 6839
+ 6366 8
+ 5 6819
= 6841 6842
spec 6825 1 6826
spec 6843 6799 6844
subst 6806 6808 6750 6840 6845
+ 6349 6480
+ 6347 6847
+ 6743 6483
+ 6366 6849
= 6850 6819
= 6849 1
+ 4010 112
+ 6346 6853
+ 1 6854
+ 6348 6855
+ 6365 127
+ 6364 6857
+ 5 6858
+ 6367 6859
= 6860 1
+ 6348 6854
+ 1 6862
+ 6367 6858
+ 5 6864
= 6865 8
= 6864 1
+ 6348 6853
+ 6346 6868
+ 6367 6857
+ 6364 6870
= 6871 6385
+ 6367 6392
+ 6365 6401
= 6873 6874
* 112 519
+ 6876 8
+ 6876 1
+ 5 6878
= 6877 6879
all 6880
spec 34 6348 1091
spec 6881 4010 6882
spec 6875 112 6883
refl 6869
law 6885
subst 6872 6868 6798 6884 6886
+ 6367 6385
+ 6364 6401
= 6888 6889
spec 6881 6346 6882
spec 6890 6853 6891
subst 6867 6869 6799 6887 6892
refl 6863
law 6894
subst 6866 6862 6799 6893 6895
+ 6367 8
+ 5 6401
= 6897 6898
spec 6881 1 6882
spec 6899 6854 6900
subst 6861 6863 6800 6896 6901
+ 112 6480
+ 6348 6903
+ 127 6483
+ 6367 6905
= 6906 6401
= 6905 1
+ 112 6479
+ 1 6909
+ 127 6482
+ 5 6911
= 6912 8
= 6911 1
+ 112 4010
+ 6346 6915
+ 127 6365
+ 6364 6917
= 6918 6385
= 128 3942
spec 15 112 1091
spec 6920 4010 6921
refl 6916
law 6923
subst 6919 6915 6853 6922 6924
+ 127 6385
+ 6364 128
= 6926 6927
+ 364 8
+ 5 1134
= 6929 6930
all 6931
spec 34 112 1091
spec 6932 6346 6933
spec 6928 4010 6934
subst 6914 6916 6854 6925 6935
refl 6910
law 6937
subst 6913 6909 6854 6936 6938
+ 127 8
+ 5 128
= 6940 6941
spec 6932 1 6933
spec 6942 6479 6943
subst 6908 6910 6855 6939 6944
refl 6904
law 6946
subst 6907 6903 6855 6945 6947
+ 6743 1
+ 6367 128
= 6949 6950
+ 6876 5
+ 6952 1
= 6953 6877
all 6954
spec 23 6348 1091
spec 6955 112 6956
spec 6951 6480 6957
subst 6852 6904 6856 6948 6958
subst 6852 6856 6800 6902 6959
refl 6848
law 6961
subst 6851 6847 6800 6960 6962
+ 6744 1
+ 6366 6949
= 6964 6965
spec 6410 6349 6411
spec 6966 6480 6967
subst 6797 6848 6801 6963 6968
subst 6797 6801 6750 6846 6969
refl 6793
law 6971
subst 6796 6792 6750 6970 6972
+ 6745 1
+ 17 6964
= 6974 6975
spec 6422 6350 6423
spec 6976 6480 6977
subst 6747 6793 6751 6973 6978
subst 6747 6751 6354 6791 6979
+ 6351 5155
+ 6745 6337
= 6982 6974
= 6337 1
* 6472 1
* 6476 5
= 6986 1
* 6471 1
+ 55 6988
* 51 5
* 6475 5
+ 6990 6991
= 6992 1
+ 1 6988
+ 5 6991
= 6995 8
= 6991 1
* 6345 1
+ 6998 1778
* 6363 5
+ 7000 3319
= 7001 1
+ 6346 1778
+ 6364 3319
= 7004 6385
* 512 1
= 7006 6692
spec 66 364 1091
spec 7007 1 7008
refl 7003
law 7010
subst 7005 1778 4010 7009 7011
+ 1 3319
= 7001 7013
= 7000 1
* 127 4010
* 364 6365
= 7017 1
* 3417 364
* 6348 1
* 5 1778
= 7020 7021
spec 86 1 1091
spec 85 127 7023
spec 7022 364 7024
* 1436 364
* 3280 512
= 7027 6692
= 1778 4010
spec 66 127 1091
spec 7029 1 7030
refl 7026
law 7032
subst 7028 1436 3417 7031 7033
= 1 7027
* 3280 1
* 364 59
= 7036 7037
* 3319 1
* 512 59
= 7039 7040
all 7041
spec 86 127 1091
spec 7042 1 7043
spec 7038 364 7044
subst 7035 7026 7016 7045 7033
subst 7018 7026 7019 7034 7046
subst 7018 7019 6346 7025 7047
* 127 1778
* 364 3319
= 7050 1778
refl 7049
law 7052
subst 7051 1778 4010 7009 7053
* 6363 1
* 364 7006
= 7055 7056
spec 7042 364 7043
spec 7057 1 7058
subst 7015 7049 7016 7054 7059
subst 7015 7016 6346 7048 7060
refl 6999
law 7062
subst 7014 6998 6346 7061 7063
subst 7002 7003 6479 7012 7064
* 6475 1
+ 7055 7006
= 7066 7067
* 6636 1
* 6404 1
+ 7070 59
= 7069 7071
all 7072
spec 80 6345 1091
spec 7073 364 7074
spec 7068 1 7075
subst 6997 6999 6479 7065 7076
refl 6994
law 7078
subst 6996 6988 6479 7077 7079
+ 1 6991
= 6992 7081
spec 56 1 1091
refl 6989
law 7084
subst 7082 55 1 7083 7085
subst 6993 6994 6480 7080 7086
* 6476 1
+ 55 7066
= 7088 7089
spec 6686 6471 6687
spec 7090 1 7091
subst 6987 6989 6480 7087 7092
= 6337 64
subst 7094 2121 6472 6726 6340
subst 6984 6985 6480 7093 7095
refl 6981
law 7097
subst 6983 5155 6480 7096 7098
+ 1 6337
= 6343 7100
= 6334 1
= 6334 3942
= 6333 1
= 6333 70
refl 6327
law 7106
subst 7105 2121 6472 6726 7107
subst 7104 6506 6358 6552 7108
refl 6328
law 7110
subst 7103 6327 6358 7109 7111
subst 7102 6388 6351 6426 7112
+ 6328 5155
refl 7114
law 7115
subst 7101 6328 6351 7113 7116
subst 6344 6981 6742 7099 7117
subst 6344 6742 6354 6980 7118
subst 6344 6354 6321 6741 7119
subst 6336 5155 17 6342 7120
subst 6326 6328 512 6332 7121
mp 6322 6323 7122
intro 7123
mp 6319 1091 7124
intro 7125
gen 7126
mp 6313 1091 7127
intro 7128
dne 7129
mp 6310 1091 7130
intro 7131
gen 7132
mp 465 6305 7133
intro 7134
dne 7135
mp 479 6299 7136
intro 7137
intro 7138
intro 7139
gen 7140
gen 7141
gen 7142
gen 7143
gen 7144
mp 489 6292 7145
intro 7146
* 666 722
+ 112 7148
= 7149 1
* 1 1649
* 1 899
* 112 112
* 17 7153
* 1 7154
+ 17 899
+ 5 7156
+ 7155 7157
+ 7152 7158
+ 7151 7159
+ 64 7160
* 5 722
+ 7162 112
* 7163 561
+ 7164 17
= 1 7165
= 7165 1
+ 7155 7156
+ 7152 7168
+ 7151 7169
+ 64 7170
+ 7171 5
* 5 915
* 112 127
* 5 7174
* 127 127
* 112 7176
* 5 7177
+ 112 7174
+ 7178 7179
+ 7175 7180
+ 7173 7181
+ 1039 7182
+ 7183 17
= 7184 1
+ 7170 5
+ 64 7186
+ 7182 17
+ 1039 7188
+ 1039 1
= 7189 7190
= 7188 1
+ 7169 5
+ 7151 7193
+ 7181 17
+ 7173 7195
+ 7173 1
= 7196 7197
= 7195 1
+ 7168 5
+ 7152 7200
+ 7180 17
+ 7175 7202
+ 7175 1
= 7203 7204
= 7202 1
+ 7156 5
+ 7155 7207
+ 7179 17
+ 7178 7209
+ 7178 1
= 7210 7211
= 7209 1
+ 5 899
+ 17 7214
+ 112 25
+ 17 113
= 7216 7217
all 6942
spec 34 17 1091
spec 7219 5 7220
spec 7218 899 7221
+ 899 5
+ 17 7223
+ 7174 17
+ 112 7225
= 7226 113
+ 7174 1
+ 1 7174
= 7228 7229
spec 15 899 1091
spec 7230 5 7231
refl 7224
law 7233
subst 7227 7223 7214 7232 7234
+ 7179 1
+ 112 7228
= 7236 7237
+ 4206 1
= 7239 6940
all 7240
spec 23 17 1091
spec 7241 899 7242
spec 7238 5 7243
subst 7213 7224 7215 7235 7244
subst 7213 7215 7157 7222 7245
refl 7208
law 7247
subst 7212 7207 7157 7246 7248
+ 7180 1
+ 7178 7236
= 7250 7251
* 364 364
* 127 7253
* 17 7254
+ 7255 5
+ 7256 1
+ 7255 8
= 7257 7258
all 7259
spec 23 7155 1091
spec 7260 7156 7261
spec 7252 5 7262
subst 7206 7208 7158 7249 7263
refl 7201
law 7265
subst 7205 7200 7158 7264 7266
+ 7181 1
+ 7175 7250
= 7268 7269
* 17 6345
+ 7271 5
+ 7272 1
+ 7271 8
= 7273 7274
all 7275
spec 23 7152 1091
spec 7276 7168 7277
spec 7270 5 7278
subst 7199 7201 7159 7267 7279
refl 7194
law 7281
subst 7198 7193 7159 7280 7282
+ 7182 1
+ 7173 7268
= 7284 7285
* 112 364
* 17 7287
+ 7288 5
+ 7289 1
+ 7288 8
= 7290 7291
all 7292
spec 23 7151 1091
spec 7293 7169 7294
spec 7286 5 7295
subst 7192 7194 7160 7283 7296
refl 7187
law 7298
subst 7191 7186 7160 7297 7299
+ 7183 1
+ 1039 7284
= 7301 7302
+ 7223 1
+ 899 8
= 7304 7305
all 7306
spec 23 64 1091
spec 7307 7170 7308
spec 7303 5 7309
subst 7185 7187 7161 7300 7310
= 7165 42
= 7164 1
+ 7152 17
+ 64 7314
+ 51 112
* 7315 7316
+ 7175 112
+ 1039 7318
* 7319 6665
= 7320 1
+ 64 7151
+ 7322 7169
+ 1039 7173
+ 7324 1
+ 1039 7197
= 7325 7326
spec 7307 7151 7308
spec 7327 7169 7328
* 64 7316
* 7314 7316
+ 7330 7331
* 1039 6665
* 7318 6665
+ 7333 7334
= 7335 1
+ 7322 7331
+ 7324 7334
= 7338 7325
= 7334 1
+ 7152 7155
+ 7341 7156
+ 7175 7178
+ 7343 1
+ 7175 7211
= 7344 7345
spec 7276 7155 7277
spec 7346 7156 7347
* 7152 7316
* 17 7316
+ 7349 7350
* 7175 6665
* 112 6665
+ 7352 7353
= 7354 1
+ 7341 7350
+ 7343 7353
= 7357 7344
= 7353 1
+ 6519 899
* 112 51
+ 7361 7174
= 7362 7229
spec 53 17 1091
refl 7360
law 7365
subst 7363 6519 17 7364 7366
* 112 216
+ 7361 238
= 7368 7369
* 127 8
+ 731 1436
= 7371 7372
all 7373
spec 74 17 1091
spec 7374 51 7375
spec 7370 112 7376
subst 7359 7360 7156 7367 7377
refl 7356
law 7379
subst 7358 7350 7156 7378 7380
+ 1 7353
= 7354 7382
= 7352 1
* 7152 51
* 7152 112
+ 7385 7386
* 7175 51
* 7175 127
+ 7388 7389
= 7390 1
+ 7152 7386
+ 7175 7389
= 7393 7204
= 7389 1
* 899 112
* 1 7396
* 7174 127
* 5 7398
= 7399 59
* 7174 1
* 112 1436
= 7401 7402
* 731 1
* 127 59
= 7404 7405
all 7406
spec 86 17 1091
spec 7407 112 7408
spec 7403 112 7409
refl 7397
law 7411
subst 7400 7396 7154 7410 7412
* 7175 1
* 5 7401
= 7414 7415
spec 85 899 7023
spec 7416 112 7417
subst 7395 7397 7155 7413 7418
refl 7392
law 7420
subst 7394 7386 7155 7419 7421
+ 1 7389
= 7390 7423
spec 53 7152 1091
refl 7387
law 7426
subst 7424 7385 7152 7425 7427
subst 7391 7392 7341 7422 7428
* 7175 216
+ 7388 7414
= 7430 7431
* 7271 8
* 7271 5
* 7271 1
+ 7434 7435
= 7433 7436
all 7437
spec 74 7152 1091
spec 7438 51 7439
spec 7432 112 7440
subst 7384 7387 7341 7429 7441
refl 7351
law 7443
subst 7383 7349 7341 7442 7444
subst 7355 7356 7342 7381 7445
* 7318 1
+ 7414 238
= 7447 7448
* 7272 1
+ 7435 59
= 7450 7451
all 7452
spec 80 7152 1091
spec 7453 17 7454
spec 7449 7316 7455
subst 7340 7351 7342 7446 7456
subst 7340 7342 7169 7348 7457
refl 7337
law 7459
subst 7339 7331 7169 7458 7460
+ 1 7334
= 7335 7462
= 7333 1
* 64 51
* 64 112
+ 7465 7466
* 1039 51
* 1039 127
+ 7468 7469
= 7470 1
+ 64 7466
+ 1039 7469
= 7473 7190
* 1039 1
* 5 70
= 7475 7476
spec 85 5 7023
spec 7477 112 7478
refl 7472
law 7480
subst 7474 7466 7151 7479 7481
+ 1 7469
= 7470 7483
spec 53 64 1091
refl 7467
law 7486
subst 7484 7465 64 7485 7487
subst 7471 7472 7322 7482 7488
* 1039 216
+ 7468 7475
= 7490 7491
* 899 8
* 899 5
* 899 1
+ 7494 7495
= 7493 7496
all 7497
spec 74 64 1091
spec 7498 51 7499
spec 7492 112 7500
subst 7464 7467 7322 7489 7501
refl 7332
law 7503
subst 7463 7330 7322 7502 7504
subst 7336 7337 7323 7461 7505
* 7319 1
+ 7475 7447
= 7507 7508
* 7223 1
+ 7495 59
= 7510 7511
all 7512
spec 80 64 1091
spec 7513 7314 7514
spec 7509 7316 7515
subst 7321 7332 7323 7506 7516
subst 7321 7323 7171 7329 7517
* 7315 283
* 7319 561
= 7520 7507
= 561 1
+ 112 51
spec 6920 51 6921
= 1 6695
= 6695 1
+ 112 0
s 7527
= 6702 193
add0 112
law 7530
refl 7528
law 7532
subst 7529 7527 112 7531 7533
addS 112 0
law 7535
subst 7526 7528 283 7534 7536
refl 7523
law 7538
subst 7525 7523 283 7537 7539
subst 7522 7523 7316 7524 7540
refl 7519
law 7542
subst 7521 283 7316 7541 7543
* 1 561
= 7164 7545
= 7163 1
+ 64 7152
+ 7548 17
+ 1039 7175
+ 7550 1
+ 1039 7204
= 7551 7552
spec 7307 7152 7308
spec 7553 17 7554
= 7163 4401
= 7162 1
* 1 7214
* 5 25
+ 1039 59
= 7559 7560
spec 73 5 6570
spec 7561 899 7562
= 7162 59
= 722 1
= 722 42
spec 3418 17 3419
refl 445
law 7568
subst 7566 348 899 7567 7569
subst 7565 7223 7214 7232 7570
refl 448
law 7572
subst 7564 445 7214 7571 7573
subst 7557 7558 7548 7563 7574
refl 449
law 7576
subst 7556 448 7548 7575 7577
subst 7547 7549 7315 7555 7578
refl 450
law 7580
subst 7546 449 7315 7579 7581
subst 7313 7519 7317 7544 7582
subst 7313 7317 7171 7518 7583
refl 451
law 7585
subst 7312 450 7171 7584 7586
subst 7167 7172 7161 7311 7587
subst 7166 451 7161 7588 7586
+ 7155 7214
+ 7152 7590
+ 7151 7591
+ 64 7592
+ 17 7593
+ 17 7174
+ 7178 7595
+ 7175 7596
+ 7173 7597
+ 1039 7598
+ 112 7599
= 7600 1
+ 17 7592
+ 64 7602
+ 112 7598
+ 1039 7604
= 7605 7190
= 7604 1
+ 17 7591
+ 7151 7608
+ 112 7597
+ 7173 7610
= 7611 7197
= 7610 1
+ 17 7590
+ 7152 7614
+ 112 7596
+ 7175 7616
= 7617 7204
= 7616 1
+ 7155 7215
+ 112 7595
+ 7178 7621
= 7622 7211
refl 7620
law 7624
subst 7623 7215 7157 7222 7625
+ 112 7211
+ 7178 113
= 7627 7628
spec 7219 7155 7220
spec 7629 7214 7630
subst 7619 7620 7158 7626 7631
refl 7615
law 7633
subst 7618 7614 7158 7632 7634
+ 112 7204
+ 7175 113
= 7636 7637
spec 7219 7152 7220
spec 7638 7590 7639
subst 7613 7615 7159 7635 7640
refl 7609
law 7642
subst 7612 7608 7159 7641 7643
+ 112 7197
+ 7173 113
= 7645 7646
spec 7219 7151 7220
spec 7647 7591 7648
subst 7607 7609 7160 7644 7649
refl 7603
law 7651
subst 7606 7602 7160 7650 7652
+ 112 7190
+ 1039 113
= 7654 7655
spec 7219 64 7220
spec 7656 7592 7657
subst 7601 7603 7161 7653 7658
= 7149 113
= 7148 1
+ 1 3415
+ 51 7662
* 7663 7214
* 5 127
+ 5 7665
+ 51 7666
* 7667 7595
= 7668 1
+ 7151 7341
+ 64 7670
+ 7214 7671
+ 7173 7343
+ 1039 7673
+ 7595 7674
= 7675 1
+ 7155 899
+ 7152 7677
+ 7151 7678
+ 64 7679
+ 5 7680
+ 7178 7174
+ 7175 7682
+ 7173 7683
+ 1039 7684
+ 17 7685
= 7686 1
+ 5 7679
+ 64 7688
+ 17 7684
+ 1039 7690
= 7691 7190
= 7690 1
+ 5 7678
+ 7151 7694
+ 17 7683
+ 7173 7696
= 7697 7197
= 7696 1
+ 5 7677
+ 7152 7700
+ 17 7682
+ 7175 7702
= 7703 7204
+ 17 7211
+ 7178 25
= 7705 7706
spec 6773 7155 6774
spec 7707 899 7708
refl 7701
law 7710
subst 7704 7700 7590 7709 7711
+ 17 7204
+ 7175 25
= 7713 7714
spec 6773 7152 6774
spec 7715 7677 7716
subst 7699 7701 7591 7712 7717
refl 7695
law 7719
subst 7698 7694 7591 7718 7720
+ 17 7197
+ 7173 25
= 7722 7723
spec 6773 7151 6774
spec 7724 7678 7725
subst 7693 7695 7592 7721 7726
refl 7689
law 7728
subst 7692 7688 7592 7727 7729
+ 17 7190
+ 1039 25
= 7731 7732
spec 6773 64 6774
spec 7733 7679 7734
subst 7687 7689 7593 7730 7735
+ 899 7671
+ 5 7737
+ 7174 7674
+ 17 7739
= 7740 25
= 7739 1
+ 899 7670
+ 64 7743
+ 7174 7673
+ 1039 7745
= 7746 7190
= 7745 1
+ 899 7341
+ 7151 7749
+ 7174 7343
+ 7173 7751
= 7752 7197
= 7751 1
+ 899 7155
+ 7152 7755
+ 7174 7178
+ 7175 7757
= 7758 7204
spec 7230 7155 7231
refl 7756
law 7761
subst 7759 7755 7677 7760 7762
+ 7174 7204
+ 7175 7228
= 7764 7765
+ 6345 8
+ 6345 1
+ 5 7768
= 7767 7769
all 7770
spec 34 899 1091
spec 7771 7152 7772
spec 7766 7155 7773
subst 7754 7756 7678 7763 7774
refl 7750
law 7776
subst 7753 7749 7678 7775 7777
+ 7174 7197
+ 7173 7228
= 7779 7780
spec 7771 7151 7772
spec 7781 7341 7782
subst 7748 7750 7679 7778 7783
refl 7744
law 7785
subst 7747 7743 7679 7784 7786
+ 7174 7190
+ 1039 7228
= 7788 7789
spec 7771 64 7772
spec 7790 7670 7791
subst 7742 7744 7680 7787 7792
refl 7738
law 7794
subst 7741 7737 7680 7793 7795
+ 7595 1
+ 17 7228
= 7797 7798
spec 6422 899 6423
spec 7799 7671 7800
subst 7676 7738 7681 7796 7801
subst 7676 7681 7593 7736 7802
* 51 7214
* 7662 7214
+ 7804 7805
* 51 7595
* 7666 7595
+ 7807 7808
= 7809 1
+ 7214 7805
+ 7595 7808
= 7812 7797
= 7808 1
+ 7151 7155
+ 7548 7815
+ 7173 7178
+ 7550 7817
= 7818 1
+ 7152 7815
+ 64 7820
+ 7175 7817
+ 1039 7822
= 7823 7190
+ 7175 7197
+ 7173 7204
= 7825 7826
+ 7271 1
+ 5 7828
= 7274 7829
all 7830
spec 34 7152 1091
spec 7831 7151 7832
spec 7827 7155 7833
refl 7821
law 7835
subst 7824 7820 7670 7834 7836
spec 7553 7815 7554
subst 7819 7821 7671 7837 7838
* 3415 7214
+ 7558 7840
* 5 7595
* 7665 7595
+ 7842 7843
= 7844 1
+ 7548 7840
+ 7550 7843
= 7847 7551
= 7843 1
* 3415 5
* 3415 899
+ 7850 7851
* 7665 17
* 7665 7174
+ 7853 7854
= 7855 1
+ 7151 7851
+ 7173 7854
= 7858 7197
= 7854 1
* 112 899
* 1 7861
* 127 7174
* 5 7863
= 7864 59
= 7863 1
* 348 112
* 721 127
= 7868 3417
refl 7867
law 7870
subst 7869 348 899 7567 7871
= 1 7868
* 721 1
* 127 238
= 7874 7875
all 7038
spec 86 112 1091
spec 7877 17 7878
spec 7876 112 7879
subst 7873 7867 7861 7880 7871
subst 7866 7867 7396 7872 7881
subst 7866 7396 7154 7410 7882
refl 7862
law 7884
subst 7865 7861 7154 7883 7885
* 7665 1
* 5 1436
= 7887 7888
spec 85 112 7023
spec 7889 899 7890
subst 7860 7862 7155 7886 7891
refl 7857
law 7893
subst 7859 7851 7155 7892 7894
+ 1 7854
= 7855 7896
= 7853 1
* 1 148
* 5 146
= 7900 59
spec 3418 5 3419
refl 7899
law 7903
subst 7901 148 1649 7902 7904
spec 7889 5 7890
subst 7898 7899 7151 7905 7906
refl 7852
law 7908
subst 7897 7850 7151 7907 7909
subst 7856 7857 7815 7895 7910
* 7665 25
+ 7853 7887
= 7912 7913
* 2603 8
* 2603 5
* 2603 1
+ 7916 7917
= 7915 7918
all 7919
spec 74 3415 1091
spec 7920 5 7921
spec 7914 899 7922
subst 7849 7852 7815 7911 7923
refl 7846
law 7925
subst 7848 7840 7815 7924 7926
+ 1 7843
= 7844 7928
refl 7841
law 7930
subst 7929 7558 7548 7563 7931
subst 7845 7846 7816 7927 7932
* 7666 1
+ 59 7887
= 7934 7935
spec 79 3415 6596
spec 7936 7214 7937
subst 7814 7841 7816 7933 7938
subst 7814 7816 7671 7839 7939
refl 7811
law 7941
subst 7813 7805 7671 7940 7942
+ 1 7808
= 7809 7944
= 7807 1
* 51 899
+ 6990 7947
* 51 7174
+ 6057 7949
= 7950 1
+ 5 7947
+ 17 7949
= 7953 25
spec 56 899 1091
refl 7952
law 7956
subst 7954 7947 899 7955 7957
+ 1 7949
= 7950 7959
spec 56 5 1091
refl 7948
law 7962
subst 7960 6990 5 7961 7963
subst 7951 7952 7214 7958 7964
* 51 25
+ 6057 55
= 7966 7967
* 51 8
+ 6990 55
= 7969 7970
all 7971
spec 74 51 1091
spec 7972 5 7973
spec 7968 899 7974
subst 7946 7948 7214 7965 7975
refl 7806
law 7977
subst 7945 7804 7214 7976 7978
subst 7810 7811 7672 7943 7979
* 7667 1
+ 55 7934
= 7981 7982
spec 6686 7662 6687
spec 7983 7214 7984
subst 7669 7806 7672 7980 7985
subst 7669 7672 7593 7803 7986
* 7663 445
* 7667 722
= 7989 7981
refl 7988
law 7991
subst 7990 445 7214 7571 7992
* 1 722
= 7148 7994
= 666 1
+ 7662 51
+ 7666 51
= 7998 1
+ 51 3415
+ 1 8000
+ 5 216
+ 51 8
= 8002 8003
spec 34 1 1091
spec 33 51 8005
spec 8004 3415 8006
+ 3415 51
+ 1 8008
+ 7665 51
+ 5 8010
= 8011 8
+ 7665 1
+ 1 7665
= 8013 8014
spec 15 3415 1091
spec 8015 51 8016
refl 8009
law 8018
subst 8012 8008 8000 8017 8019
+ 7666 1
+ 5 8013
= 8021 8022
spec 22 3415 6465
spec 8023 51 8024
subst 7999 8009 8001 8020 8025
subst 7999 8001 7663 8007 8026
s 7662
= 1 7998
+ 7662 0
s 8030
+ 7666 0
s 8032
= 8033 193
add0 7662
law 8035
refl 8031
law 8037
subst 8034 8030 7662 8036 8038
addS 7662 0
law 8040
subst 7999 8031 8028 8039 8041
refl 7997
law 8043
subst 8029 7997 8028 8042 8044
= 666 193
= 568 1
* 7316 1
* 6665 5
= 8049 1
+ 55 238
+ 6990 731
= 8052 1
+ 1 238
+ 5 731
= 8055 8
refl 8054
law 8057
subst 8056 238 3415 3420 8058
+ 1 731
= 8052 8060
refl 8051
law 8062
subst 8061 55 1 7083 8063
subst 8053 8054 7662 8059 8064
* 6665 1
+ 55 1436
= 8066 8067
spec 6686 112 6687
spec 8068 1 8069
subst 8050 8051 7662 8065 8070
= 568 64
refl 288
law 8073
subst 8072 283 7316 7541 8074
subst 8047 8048 7662 8071 8075
refl 444
law 8077
subst 8046 288 7662 8076 8078
subst 7996 8028 7997 8045 8079
subst 7996 7997 7663 8027 8080
refl 446
law 8082
subst 7995 444 7663 8081 8083
subst 7661 7988 7664 7993 8084
subst 7661 7664 7593 7987 8085
refl 447
law 8087
subst 7660 446 7593 8086 8088
subst 7150 7594 7161 7659 8089
subst 7150 7161 451 7589 8090
gen 8091
gen 8092
gen 8093
gen 8094
mp 456 7147 8095
intro 8096
imp 423 5889
all 8098
imp 8099 89
all 8100
imp 8101 89
imp 204 8102
all 8103
spec 8103 1 1091
spec 92 1 1091
mp 92 8105 8106
intro 8107
imp 287 5889
all 8109
imp 8110 89
all 8111
imp 8112 89
imp 379 8113
imp 8103 8114
all 8115
= 7 0
imp 8117 89
all 8118
imp 8119 89
imp 8120 434
all 8121
imp 8122 89
all 8123
imp 8124 89
imp 97 8125
ind 8103
s 3835
* 8128 1
* 303 0
s 8130
= 8129 8131
imp 8132 89
all 8133
imp 8134 89
imp 8120 8135
all 8136
spec 8123 0 1091
spec 181 1 1091
imp 97 186
imp 1275 8140
= 665 17
imp 8142 89
all 8143
imp 8144 89
imp 108 1295
imp 8145 8146
all 8147
spec 125 193 1091
spec 8148 0 8149
spec 8141 1 8150
mp 8120 8151 1091
mp 97 8152 1162
mp 180 8139 8153
intro 8154
dne 8155
intro 8156
gen 8157
mp 8137 8138 8158
intro 8159
intro 8160
mp 8126 8127 8161
spec 5114 5 5115
mp 102 8163 5117
mp 379 8164 1091
mp 204 1091 8165
= 7 561
imp 8167 89
all 8168
imp 8169 89
* 2153 17
s 8171
= 5899 8172
imp 8173 89
all 8174
imp 8175 89
imp 8170 8176
all 8177
imp 8178 89
all 8179
imp 8180 89
* 384 5
= 8182 6100
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
= 169 112
imp 8189 89
all 8190
imp 8191 89
* 514 5
= 8193 6111
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 756 8200
imp 6046 8201
imp 4682 8202
imp 3261 8203
imp 3825 4725
imp 229 8205
all 8206
* 685 5
s 6143
= 8208 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 379 8216
imp 4807 8217
imp 8207 8218
imp 3300 8219
all 8220
= 216 519
imp 8222 89
all 8223
imp 8224 89
= 59 690
imp 8226 89
all 8227
imp 8228 89
imp 363 8229
imp 229 8230
all 8231
* 4088 5
* 1013 1
s 8234
= 8233 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 379 8242
imp 375 8243
imp 8232 8244
imp 8225 8245
all 8246
all 8247
spec 400 112 1091
spec 8248 17 8249
spec 8221 17 8250
spec 8204 5 8251
mp 359 8252 1091
mp 371 8253 1091
mp 2173 8254 2175
mp 8192 8255 1091
= 7 563
imp 8257 89
all 8258
imp 8259 89
* 6232 17
s 8261
= 6260 8262
imp 8263 89
all 8264
imp 8265 89
imp 8260 8266
all 8267
imp 8268 89
all 8269
imp 8270 89
= 7 1380
imp 8272 89
all 8273
imp 8274 89
* 4977 1
* 4996 17
s 8277
= 8276 8278
imp 8279 89
all 8280
imp 8281 89
imp 8275 8282
all 8283
imp 8284 89
all 8285
imp 8286 89
* 127 8262
+ 8288 17
* 6232 8289
s 8290
= 6260 8291
imp 8292 89
all 8293
imp 8294 89
imp 8260 8295
all 8296
* 17 6100
+ 8298 1
spec 8285 8299 1091
* 4088 1
= 8301 5
imp 8302 89
all 8303
imp 8304 89
s 6337
* 5948 8306
* 112 8306
+ 8308 5
* 2153 8309
s 8310
= 1 8291
* 6232 1
s 8313
* 127 8314
+ 8315 1
* 6232 8316
s 8317
* 6234 8314
= 8318 8319
* 4996 1
s 8321
* 5 8322
+ 8323 1
* 4996 8324
s 8325
* 4996 5
s 8327
* 8328 8322
= 8326 8329
all 8330
spec 411 2153 1091
spec 8331 112 8332
spec 8320 5 8333
refl 8311
law 8335
subst 8312 8311 8307 8334 8336
imp 2874 89
* 6234 8262
= 6260 8339
imp 8340 89
all 8341
imp 8342 89
* 4996 364
s 8344
= 8301 8345
imp 8346 89
all 8347
imp 8348 89
* 8345 5
= 8301 8350
imp 8351 89
all 8352
imp 8353 89
imp 8349 8354
= 6191 17
imp 8356 89
all 8357
imp 8358 89
= 6191 69
imp 8360 89
all 8361
imp 8362 89
imp 8359 8363
all 8364
* 193 512
s 8366
spec 249 8367 1091
spec 8365 5948 8368
spec 8355 8306 8369
= 8276 8345
imp 8371 89
all 8372
imp 8373 89
imp 3265 8374
spec 8375 1 1091
spec 209 127 5837
spec 252 1 1091
spec 251 127 8378
mp 8260 8379 1091
mp 4124 8377 8380
mp 8338 8381 1091
mp 730 8376 8382
mp 6264 8370 8383
mp 8343 1091 8384
intro 8385
* 4996 112
s 8387
* 8345 8388
= 8276 8389
imp 8390 89
all 8391
imp 8392 89
subst 2244 1 127 1091 2332
* 1380 690
s 8395
* 8396 1
= 8397 5
imp 8398 89
all 8399
imp 8400 89
* 8306 5948
= 1 8339
* 6234 1
* 1 6234
= 8404 8405
spec 66 5948 1091
spec 8406 8306 8407
refl 8307
law 8409
subst 8403 8307 8402 8408 8410
* 563 519
s 8412
* 8413 1
= 8414 8262
imp 8415 89
all 8416
imp 8417 89
= 8397 8388
imp 8419 89
all 8420
imp 8421 89
* 8388 5
= 8397 8423
imp 8424 89
all 8425
imp 8426 89
imp 8422 8427
* 1472 866
s 8429
* 8430 1
= 8431 17
imp 8432 89
all 8433
imp 8434 89
= 8431 69
imp 8436 89
all 8437
imp 8438 89
imp 8435 8439
all 8440
* 561 512
s 8442
spec 249 8443 1091
spec 8441 8306 8444
spec 8428 5948 8445
* 8443 17
= 8447 8306
spec 8416 17 1091
mp 8448 8449 1091
intro 8450
mp 8418 8446 8451
subst 8401 8402 8307 8411 8452
subst 8393 127 1 8394 8453
mp 8343 1091 8454
intro 8455
mp 8338 8386 8456
intro 8457
dne 8458
subst 8305 8307 8311 8337 8459
intro 8460
gen 8461
mp 8297 8300 8462
intro 8463
mp 8287 1091 8464
intro 8465
gen 8466
mp 8185 1091 8467
intro 8468
dne 8469
mp 8271 1091 8470
intro 8471
gen 8472
mp 8188 8256 8473
intro 8474
dne 8475
mp 8181 1091 8476
intro 8477
gen 8478
mp 8101 8166 8479
intro 8480
dne 8481
intro 8482
intro 8483
gen 8484
mp 8116 8162 8485
mp 8104 8108 8486
intro 8487
intro 8488
gen 8489
gen 8490
mp 443 8097 8491
intro 8492
s 148
* 17 8494
+ 8495 5
* 112 8496
s 8497
= 8498 1
* 17 17
* 5 8500
* 1 8501
+ 1765 1039
+ 8502 8503
+ 51 8504
s 348
* 8506 8494
= 1 8507
= 8507 1
+ 51 1039
+ 51 1765
* 8510 8511
+ 51 899
+ 51 1649
* 8513 8514
= 8515 1
+ 8502 1039
+ 8511 8517
* 5 7154
+ 8519 899
+ 8514 8520
= 8521 1
+ 1765 8517
+ 51 8523
+ 1649 8520
+ 51 8525
= 8526 216
+ 8519 1
+ 1649 8528
+ 1649 1
+ 8519 8530
= 8529 8531
+ 915 8
+ 915 1
+ 5 8534
= 8533 8535
all 8536
spec 34 1765 1091
spec 8537 8502 8538
spec 8532 1039 8539
refl 8524
law 8541
subst 8527 8523 8504 8540 8542
+ 8514 1
+ 51 8530
= 8544 8545
+ 6682 1
= 8547 8003
all 8548
spec 23 51 1091
spec 8549 1765 8550
spec 8546 8517 8551
subst 8522 8524 8505 8543 8552
* 51 8511
* 1039 8511
+ 8554 8555
* 51 8514
* 899 8514
+ 8557 8558
= 8559 1
+ 8511 8555
+ 8514 8558
= 8562 8544
= 8558 1
+ 1039 8502
+ 1 899
= 900 8566
spec 15 1039 1091
spec 8567 8502 8568
* 1039 1765
+ 7468 8570
* 899 51
* 899 1649
+ 8572 8573
= 8574 1
+ 1039 8570
+ 899 8573
= 8577 900
= 8573 1
* 1 8500
* 5 8580
* 5 7153
* 17 8582
= 8583 1
* 64 8500
spec 7477 8500 7478
* 59 8500
* 69 7153
* 1 7153
= 8588 8589
refl 8587
law 8591
subst 8590 59 64 1768 8592
= 1 8588
* 148 1
* 112 59
= 8595 8596
all 8597
spec 86 5 1091
spec 8598 1 8599
spec 84 8500 8600
subst 8594 8587 8581 8601 8592
subst 8584 8587 8585 8593 8602
subst 8584 8585 8502 8586 8603
* 17 1765
* 5 8605
* 112 1649
* 17 8607
= 8608 70
= 8607 1
* 1765 17
* 1649 1
* 5 238
= 8612 8613
spec 85 17 7023
spec 8614 17 8615
* 70 17
* 148 112
= 8618 3415
= 238 3415
spec 66 17 1091
spec 8620 1 8621
refl 8617
law 8623
subst 8619 70 1765 8622 8624
= 1 8618
spec 7407 1 7408
spec 8597 17 8627
subst 8626 8617 8605 8628 8624
subst 8610 8617 8611 8625 8629
subst 8610 8611 8580 8616 8630
refl 8606
law 8632
subst 8609 8605 8580 8631 8633
* 17 238
= 7495 8635
spec 8598 17 8599
spec 8636 1765 8637
subst 8579 8606 8581 8634 8638
subst 8579 8581 8502 8604 8639
refl 8576
law 8641
subst 8578 8570 8502 8640 8642
+ 1 8573
= 8574 8644
spec 53 1039 1091
refl 8571
law 8647
subst 8645 7468 1039 8646 8648
subst 8575 8576 8565 8643 8649
* 899 216
+ 8572 7495
= 8651 8652
* 7174 8
* 7174 5
+ 8655 7401
= 8654 8656
all 8657
spec 74 1039 1091
spec 8658 51 8659
spec 8653 1765 8660
subst 8564 8571 8565 8650 8661
subst 8564 8565 8517 8569 8662
refl 8561
law 8664
subst 8563 8555 8517 8663 8665
+ 1 8558
= 8559 8667
= 8557 1
* 51 51
* 51 1765
+ 8670 8671
* 51 1649
+ 8670 8673
= 8674 1
+ 51 8671
+ 51 8673
= 8677 216
spec 56 1765 1091
refl 8676
law 8680
subst 8678 8671 1765 8679 8681
+ 1 8673
= 8674 8683
spec 56 51 1091
refl 8672
law 8686
subst 8684 8670 51 8685 8687
subst 8675 8676 8511 8682 8688
* 51 216
+ 8670 55
= 8690 8691
spec 7972 51 7973
spec 8692 1765 8693
subst 8669 8672 8511 8689 8694
refl 8556
law 8696
subst 8668 8554 8511 8695 8697
subst 8560 8561 8518 8666 8698
* 8513 1
+ 55 7495
= 8700 8701
spec 6686 1039 6687
spec 8702 8511 8703
subst 8516 8556 8518 8699 8704
subst 8516 8518 8505 8553 8705
* 8510 402
* 8513 8494
= 8708 8700
= 8494 1
+ 1765 51
+ 1 1649
= 8530 8712
spec 15 1765 1091
spec 8713 51 8714
s 1765
+ 1649 51
= 1 8717
= 8717 1
+ 1765 0
s 8720
+ 1649 0
s 8722
= 8723 193
add0 1765
law 8725
refl 8721
law 8727
subst 8724 8720 1765 8726 8728
addS 1765 0
law 8730
subst 8719 8721 8716 8729 8731
refl 8711
law 8733
subst 8718 8711 8716 8732 8734
= 8494 193
refl 402
law 8737
subst 8736 70 1765 8622 8738
subst 8710 8716 8711 8735 8739
subst 8710 8711 8511 8715 8740
refl 8707
law 8742
subst 8709 402 8511 8741 8743
* 1 8494
= 8507 8745
= 8506 1
+ 1039 51
spec 8567 51 8568
+ 899 51
= 1 8750
= 8750 1
+ 1039 0
s 8753
+ 899 0
s 8755
= 8756 193
add0 1039
law 8758
refl 8754
law 8760
subst 8757 8753 1039 8759 8761
addS 1039 0
law 8763
subst 8752 8754 1040 8762 8764
refl 8748
law 8766
subst 8751 8748 1040 8765 8767
= 8506 193
spec 8620 5 8621
refl 407
law 8771
subst 8769 69 1039 8770 8772
subst 8747 1040 8748 8768 8773
subst 8747 8748 8510 8749 8774
refl 408
law 8776
subst 8746 407 8510 8775 8777
subst 8509 8707 8512 8744 8778
subst 8509 8512 8505 8706 8779
subst 8508 408 8505 8780 8777
+ 8504 51
+ 1649 899
+ 8519 8783
+ 8784 51
= 8785 1
+ 51 8503
+ 8502 8787
+ 8519 216
+ 51 8528
= 8789 8790
* 17 7177
+ 8792 8
+ 8792 1
+ 5 8794
= 8793 8795
all 8796
spec 34 8502 1091
spec 8797 51 8798
spec 8791 8503 8799
+ 8503 51
+ 8502 8801
+ 8783 51
+ 8519 8803
= 8804 8528
= 8803 1
+ 1765 8510
+ 1649 216
= 8808 8545
spec 8537 51 8538
spec 8809 1039 8810
+ 1765 8748
+ 1649 8750
= 8813 8530
refl 8812
law 8815
subst 8814 8748 8510 8749 8816
+ 8783 1
+ 1649 900
= 8818 8819
+ 915 5
+ 8821 1
= 8822 8533
all 8823
spec 23 1765 1091
spec 8824 1039 8825
spec 8820 51 8826
subst 8806 8812 8807 8817 8827
subst 8806 8807 8787 8811 8828
refl 8802
law 8830
subst 8805 8801 8787 8829 8831
+ 8784 1
+ 8519 8818
= 8833 8834
+ 8792 5
+ 8836 1
= 8837 8793
all 8838
spec 23 8502 1091
spec 8839 8503 8840
spec 8835 51 8841
subst 8786 8802 8788 8832 8842
subst 8786 8788 8505 8800 8843
s 8504
= 1 8785
+ 8504 0
s 8847
+ 8784 0
s 8849
= 8850 193
add0 8504
law 8852
refl 8848
law 8854
subst 8851 8847 8504 8853 8855
addS 8504 0
law 8857
subst 8786 8848 8845 8856 8858
refl 8782
law 8860
subst 8846 8782 8845 8859 8861
= 8498 193
= 8497 1
* 1 1039
+ 8865 5
+ 1 8866
* 17 8867
* 5 899
+ 8869 17
+ 5 8870
* 112 8871
= 8872 1
* 17 8866
+ 70 8874
* 112 8870
+ 148 8876
= 8877 1
+ 1765 8874
+ 1649 8876
= 8880 8530
= 8876 1
* 17 8865
+ 8883 69
* 112 8869
+ 8885 348
= 8886 1
+ 8502 69
+ 8519 348
= 8889 8528
refl 8888
law 8891
subst 8890 69 1039 8770 8892
+ 1 348
= 8886 8894
= 8885 1
* 17 1039
* 1 8897
* 5 7861
= 8899 59
= 7861 1
* 1039 17
spec 8636 17 8637
* 69 17
= 7867 3415
refl 8904
law 8906
subst 8905 69 1039 8770 8907
= 1 7867
* 348 1
* 112 70
= 8910 8911
spec 7407 5 7408
spec 8912 17 8913
subst 8909 8904 8897 8914 8907
subst 8901 8904 8902 8908 8915
subst 8901 8902 8501 8903 8916
refl 8898
law 8918
subst 8900 8897 8501 8917 8919
* 1765 1039
spec 8614 1039 8615
* 70 1039
* 148 899
= 8924 7152
refl 8923
law 8926
subst 8925 70 1765 8622 8927
= 1 8924
spec 8597 1039 8627
subst 8929 8923 8883 8930 8927
subst 8896 8923 8921 8928 8931
subst 8896 8921 8898 8922 8932
subst 8896 8898 8502 8920 8933
refl 8884
law 8935
subst 8895 8883 8502 8934 8936
subst 8887 8888 8517 8893 8937
+ 8869 1
* 112 8939
+ 8885 238
= 8940 8941
spec 7374 8865 7375
spec 8942 5 8943
subst 8882 8884 8517 8938 8944
refl 8879
law 8946
subst 8881 8874 8517 8945 8947
+ 1 8876
= 8877 8949
refl 8875
law 8951
subst 8950 70 1765 8622 8952
subst 8878 8879 8523 8948 8953
spec 7374 1 7375
spec 6532 8866 8955
subst 8873 8875 8523 8954 8956
subst 8873 8523 8504 8540 8957
= 8497 238
= 8496 1
+ 8866 1
+ 8870 5
= 8962 1
+ 8865 13
+ 8869 8
+ 5 8939
= 8965 8966
* 17 7174
+ 8968 8
+ 8968 1
+ 5 8970
= 8969 8971
all 8972
spec 34 8865 1091
spec 8973 1 8974
spec 8967 5 8975
+ 8865 8
+ 8869 18
= 8978 8939
refl 8977
law 8980
subst 8979 8 13 6731 8981
+ 8870 1
+ 8869 25
= 8983 8984
+ 8968 5
+ 8986 1
= 8987 8969
all 8988
spec 23 8865 1091
spec 8989 5 8990
spec 8985 1 8991
subst 8963 8977 8964 8982 8992
subst 8963 8964 8867 8976 8993
= 8496 13
= 8495 1
* 5 8511
* 17 8514
= 8998 1
+ 5 8865
spec 5863 8865 5864
* 5 1765
+ 6516 9002
* 17 1649
+ 6519 9004
= 9005 1
+ 5 9002
+ 17 9004
= 9008 25
= 9004 1
* 64 17
spec 7477 17 7478
* 59 17
* 69 112
= 9014 3415
refl 9013
law 9016
subst 9015 59 64 1768 9017
= 1 9014
spec 84 17 8600
subst 9019 9013 9002 9020 9017
subst 9010 9013 9011 9018 9021
subst 9010 9011 8865 9012 9022
refl 9007
law 9024
subst 9009 9002 8865 9023 9025
+ 1 9004
= 9005 9027
refl 9003
law 9029
subst 9028 6516 5 6542 9030
subst 9006 9007 9000 9026 9031
spec 6549 1765 6550
subst 8999 9003 9000 9032 9033
subst 8999 9000 8866 9001 9034
= 8495 70
refl 403
law 9037
subst 9036 402 8511 8741 9038
subst 8996 8997 8866 9035 9039
refl 404
law 9041
subst 8995 403 8866 9040 9042
subst 8960 8961 8867 8994 9043
refl 405
law 9045
subst 8959 404 8867 9044 9046
subst 8864 8868 8504 8958 9047
refl 406
law 9049
subst 8863 405 8504 9048 9050
subst 8499 8845 8782 8862 9051
subst 8499 8782 8505 8844 9052
subst 8499 8505 408 8781 9053
gen 9054
gen 9055
gen 9056
mp 412 8493 9057
intro 9058
* 848 5
* 8443 1
s 9061
= 9060 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
= 58 364
imp 9070 89
all 9071
spec 4681 193 1091
spec 220 1 1091
mp 220 9073 9074
= 113 127
imp 9076 89
all 9077
imp 9078 89
imp 635 186
imp 1067 9080
spec 8148 17 8149
spec 9081 112 9082
+ 193 5
= 9084 17
spec 421 5 1091
+ 6 17
= 9087 1
+ 51 13
+ 168 5
= 1 9090
= 9090 1
+ 51 17
+ 9093 5
= 9094 1
+ 51 18
= 9096 216
refl 8003
law 9098
subst 9097 8 13 6731 9099
+ 9093 1
+ 51 25
= 9101 9102
spec 8549 5 8550
spec 9103 1 9104
subst 9095 8003 9089 9100 9105
= 9090 13
= 168 1
+ 5 51
spec 5863 51 5864
+ 17 51
= 1 9111
= 9111 1
+ 5 0
s 9114
+ 17 0
s 9116
= 9117 193
add0 5
law 9119
refl 9115
law 9121
subst 9118 9114 5 9120 9122
addS 5 0
law 9124
subst 9113 9115 6 9123 9125
refl 9109
law 9127
subst 9112 9109 6 9126 9128
subst 9108 9109 6682 9110 9129
refl 7
law 9131
subst 9107 6 6682 9130 9132
subst 9092 8547 9089 9106 9133
subst 9091 7 9089 9134 9132
+ 216 5
spec 8549 1 8550
spec 8548 5 9137
= 9087 42
= 6 1
+ 1 51
spec 15 1 1091
spec 14 51 9142
= 1 9109
= 9109 1
s 3427
= 9115 193
add0 1
law 9148
refl 9146
law 9150
subst 9147 3427 1 9149 9151
addS 1 0
law 9153
subst 9145 9146 193 9152 9154
refl 9141
law 9156
subst 9144 9141 193 9155 9157
subst 9140 9141 216 9143 9158
refl 9084
law 9160
subst 9139 193 216 9159 9161
subst 9088 9136 9089 9138 9162
subst 9088 9089 7 9135 9163
subst 9088 7 17 1091 9164
mp 9085 9086 9165
intro 9166
mp 423 9083 9167
mp 9079 9168 1091
mp 756 9075 9169
* 2106 5
s 8414
= 9171 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
* 848 1
* 847 847
* 847 9181
s 9182
= 9180 9183
imp 9184 89
all 9185
= 216 847
imp 9187 89
all 9188
imp 9189 89
spec 346 380 1091
= 216 568
imp 9192 89
all 9193
imp 9194 89
imp 229 9195
imp 3774 9196
spec 236 168 1091
spec 9197 364 9198
mp 3770 9199 6078
mp 3300 9200 1091
mp 9190 9191 9201
* 2138 5
s 8397
= 9203 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
* 561 17
* 561 2105
* 9212 9213
+ 9214 5
* 2106 9215
= 9216 9172
imp 9217 89
all 9218
imp 9219 89
* 283 847
* 3861 9221
+ 9222 1
spec 9209 9223 1091
* 848 9223
* 8443 9222
s 9226
= 9225 9227
spec 9218 9222 1091
= 9216 1
* 848 9222
+ 9231 9180
* 2106 9214
+ 9233 9171
= 9234 1
+ 9231 9183
* 2105 2105
* 2105 9237
s 9238
+ 9233 9239
= 9240 1
* 513 9222
s 9242
+ 9231 9243
* 883 9214
s 9245
+ 9233 9246
= 9247 1
+ 848 513
* 9249 9222
s 9250
+ 2106 883
* 9252 9214
s 9253
* 1 9214
s 9255
= 9254 9256
= 1 8413
= 8413 1
+ 283 168
* 9260 512
s 9261
+ 561 283
* 9263 519
s 9264
= 9265 1
+ 847 513
s 9267
= 1 9252
+ 2106 1
+ 2105 1
s 9271
= 9270 9272
spec 11 847 1091
spec 9273 513 9274
refl 9249
law 9276
subst 9269 9249 9268 9275 9277
= 9265 193
* 9263 1
+ 571 288
= 9280 9281
+ 563 5
* 9283 1
+ 5317 59
= 9284 9285
all 9286
spec 80 283 1091
spec 9287 168 9288
spec 9282 512 9289
refl 9262
law 9291
subst 9279 9261 9267 9290 9292
subst 9266 9268 9249 9278 9293
* 1 519
s 9295
= 8413 9296
+ 283 17
s 9298
= 1 9263
addS 283 17
law 9301
refl 9260
law 9303
subst 9300 9260 9299 9302 9304
= 563 193
+ 561 112
= 1 9307
refl 9298
law 9309
subst 9308 9298 127 1091 9310
refl 561
law 9312
subst 9306 127 9298 9311 9313
subst 6694 9299 9260 9305 9314
refl 8443
law 9316
subst 9297 561 9260 9315 9317
subst 9259 9262 9249 9294 9318
subst 9258 8443 9249 9319 9317
refl 9251
law 9321
subst 9257 9249 8443 9320 9322
+ 9231 9242
s 9324
+ 9233 9245
s 9326
= 9327 193
= 1 9253
* 9252 1
* 2106 1
* 883 1
+ 9331 9332
= 9330 9333
+ 2138 5
* 9335 1
* 2138 1
+ 9337 59
= 9336 9338
all 9339
spec 80 848 1091
spec 9340 513 9341
spec 9334 9222 9342
refl 9250
law 9344
subst 9329 9250 9324 9343 9345
refl 9325
law 9347
subst 9328 9324 9250 9346 9348
addS 9231 9242
law 9350
subst 9248 9325 9251 9349 9351
subst 9248 9251 9227 9323 9352
+ 9233 193
= 9240 9354
= 1 9245
= 9245 1
* 168 3861
* 512 9221
* 9358 9359
* 519 9213
* 1 9361
= 9362 9238
* 283 9212
= 1 9364
= 9364 1
* 283 3847
* 283 17
* 561 9368
= 9369 571
refl 9367
law 9371
subst 9370 3847 512 1091 9372
+ 8869 1649
+ 1039 9374
+ 5 9375
= 1 9369
= 9369 1
+ 5 1039
* 7316 9379
* 6665 7156
= 9381 1
+ 9379 9374
+ 7156 1
+ 17 900
= 9384 9385
spec 6422 1039 6423
spec 9386 9374 9387
* 51 9379
* 112 9379
+ 9389 9390
* 51 7156
* 127 7156
+ 9392 9393
= 9394 1
+ 9379 9390
+ 7156 9393
= 9397 9384
= 9393 1
+ 1649 8869
+ 1 915
= 8534 9401
spec 15 1649 1091
spec 9402 8869 9403
* 112 1039
+ 148 9405
* 127 899
+ 146 9407
= 9408 1
+ 1649 9405
+ 915 9407
= 9411 8534
= 9407 1
* 5 348
* 17 721
= 9415 70
refl 9414
law 9417
subst 9416 348 899 7567 9418
* 1649 17
* 915 1
* 17 1436
= 9421 9422
spec 8598 112 8599
spec 9423 17 9424
* 148 17
* 146 112
= 9427 3415
refl 9426
law 9429
subst 9428 148 1649 7902 9430
= 1 9427
* 146 1
* 127 70
= 9433 9434
spec 7877 5 7878
spec 9435 17 9436
subst 9432 9426 9405 9437 9430
subst 9413 9426 9420 9431 9438
subst 9413 9420 9414 9425 9439
subst 9413 9414 8869 9419 9440
refl 9410
law 9442
subst 9412 9405 8869 9441 9443
+ 1 9407
= 9408 9445
refl 9406
law 9447
subst 9446 148 1649 7902 9448
subst 9409 9410 9400 9444 9449
* 127 25
+ 146 1436
= 9451 9452
* 364 8
+ 3280 1778
= 9454 9455
all 9456
spec 74 112 1091
spec 9457 5 9458
spec 9453 1039 9459
subst 9399 9406 9400 9450 9460
subst 9399 9400 9374 9404 9461
refl 9396
law 9463
subst 9398 9390 9374 9462 9464
+ 1 9393
= 9394 9466
= 9392 1
* 51 1039
+ 6990 9469
+ 6057 7947
= 9471 1
+ 5 9469
+ 17 7947
= 9474 25
spec 56 1039 1091
refl 9473
law 9477
subst 9475 9469 1039 9476 9478
+ 1 7947
= 9471 9480
refl 9470
law 9482
subst 9481 6990 5 7961 9483
subst 9472 9473 9379 9479 9484
spec 7968 1039 7974
subst 9468 9470 9379 9485 9486
refl 9391
law 9488
subst 9467 9389 9379 9487 9489
subst 9395 9396 9383 9465 9490
spec 8068 9379 8069
subst 9382 9391 9383 9491 9492
subst 9382 9383 9376 9388 9493
* 7316 3847
* 6665 9368
= 9496 8066
= 9368 1
* 9093 5
* 7316 17
= 9500 1
+ 6990 69
+ 6057 348
= 9503 1
+ 5 69
+ 17 348
= 9506 25
refl 9505
law 9508
subst 9507 69 1039 8770 9509
= 9503 8894
refl 9502
law 9512
subst 9511 6990 5 7961 9513
subst 9504 9505 9379 9510 9514
= 8048 8051
spec 6686 17 6687
spec 9516 5 9517
subst 9501 9502 9379 9515 9518
= 9368 1765
= 283 1
spec 4402 51 4403
= 1 7523
= 7523 1
= 7528 193
add0 17
law 9526
refl 9117
law 9528
subst 9525 9116 17 9527 9529
addS 17 0
law 9531
subst 9524 9117 168 9530 9532
refl 9111
law 9534
subst 9523 9111 168 9533 9535
subst 9521 9111 9093 9522 9536
refl 3847
law 9538
subst 9520 168 9093 9537 9539
subst 9498 9499 9379 9519 9540
refl 9495
law 9542
subst 9497 3847 9379 9541 9543
* 1 9368
= 9369 9545
subst 9546 283 7316 7541 9372
subst 9378 9495 9380 9544 9547
subst 9378 9380 9376 9494 9548
subst 9377 9367 9376 9549 9372
+ 5 1649
* 9093 9551
+ 17 915
* 7316 9553
= 9554 1
+ 1039 8869
+ 9551 9556
+ 899 8968
+ 9553 9558
= 9559 1
+ 1649 9556
+ 5 9561
+ 915 9558
+ 17 9563
= 9564 25
= 9563 1
+ 1039 9400
+ 915 8968
+ 899 9568
= 9569 900
refl 9567
law 9571
subst 9570 9400 9374 9404 9572
+ 915 900
+ 899 8534
= 9574 9575
+ 7287 8
+ 7287 1
+ 5 9578
= 9577 9579
all 9580
spec 34 1649 1091
spec 9581 1039 9582
spec 9576 8869 9583
subst 9566 9567 9375 9573 9584
refl 9562
law 9586
subst 9565 9561 9375 9585 9587
+ 9553 1
+ 17 8534
= 9589 9590
spec 6422 1649 6423
spec 9591 9556 9592
subst 9560 9562 9376 9588 9593
* 51 9551
* 17 9551
+ 9595 9596
* 51 9553
* 112 9553
+ 9598 9599
= 9600 1
+ 9551 9596
+ 9553 9599
= 9603 9589
= 9599 1
+ 69 9004
* 112 915
+ 348 9607
= 9608 1
+ 1039 9004
+ 899 9607
= 9611 900
= 9607 1
* 1039 112
spec 8636 112 8637
* 348 127
= 9616 3417
refl 9014
law 9618
subst 9617 69 1039 8770 9619
= 1 9616
spec 8912 112 8913
subst 9621 9014 9004 9622 9619
subst 9613 9014 9614 9620 9623
subst 9613 9614 8869 9615 9624
refl 9610
law 9626
subst 9612 9004 8869 9625 9627
+ 1 9607
= 9608 9629
refl 9606
law 9631
subst 9630 69 1039 8770 9632
subst 9609 9610 9556 9628 9633
* 112 25
+ 348 238
= 9635 9636
spec 7374 5 7375
spec 9637 1649 9638
subst 9605 9606 9556 9634 9639
refl 9602
law 9641
subst 9604 9596 9556 9640 9642
+ 1 9599
= 9600 9644
= 9598 1
+ 6990 8673
* 51 915
+ 6057 9648
= 9649 1
+ 5 8673
+ 17 9648
= 9652 25
spec 56 1649 1091
refl 9651
law 9655
subst 9653 8673 1649 9654 9656
+ 1 9648
= 9649 9658
refl 9647
law 9660
subst 9659 6990 5 7961 9661
subst 9650 9651 9551 9657 9662
spec 7968 1649 7974
subst 9646 9647 9551 9663 9664
refl 9597
law 9666
subst 9645 9595 9551 9665 9667
subst 9601 9602 9557 9643 9668
spec 9516 9551 9517
subst 9555 9597 9557 9669 9670
subst 9555 9557 9376 9594 9671
* 9093 3861
* 7316 9212
= 9674 8048
= 9212 1
* 7316 5
* 6665 17
= 9678 1
+ 6990 148
+ 6057 146
= 9681 1
+ 5 148
+ 17 146
= 9684 25
refl 9683
law 9686
subst 9685 148 1649 7902 9687
+ 1 146
= 9681 9689
refl 9680
law 9691
subst 9690 6990 5 7961 9692
subst 9682 9683 9551 9688 9693
spec 8068 5 8069
subst 9679 9680 9551 9694 9695
= 9212 1765
refl 3861
law 9698
subst 9697 283 7316 7541 9699
subst 9676 9677 9551 9696 9700
refl 9673
law 9702
subst 9675 3861 9551 9701 9703
* 1 9212
= 9364 9705
refl 9358
law 9707
subst 9706 168 9093 9537 9708
subst 9366 9673 9552 9704 9709
subst 9366 9552 9376 9672 9710
subst 9366 9376 9367 9550 9711
subst 9366 9367 847 9373 9712
subst 9365 9358 847 9713 9708
* 2105 1
= 9715 9238
= 1 9361
= 9361 1
* 512 283
* 9719 847
* 519 561
* 9721 2105
* 1 2105
= 9722 9723
* 519 1
= 9725 9295
spec 66 512 1091
spec 9726 283 9727
refl 9720
law 9729
subst 9724 9719 847 9728 9730
= 1 9722
* 9721 1
* 519 571
= 9733 9734
* 3645 1
* 690 59
= 9736 9737
all 9738
spec 86 512 1091
spec 9739 283 9740
spec 9735 847 9741
subst 9732 9720 9359 9742 9730
subst 9718 9720 9181 9731 9743
refl 9359
law 9745
subst 9717 9359 9181 9744 9746
refl 9182
law 9748
subst 9716 9181 9359 9747 9749
subst 9363 847 9358 9714 9750
* 9212 1
* 883 9752
* 9364 9725
= 9753 9754
* 6160 59
* 690 1
* 568 9757
= 9756 9758
all 9759
* 5314 59
* 4068 70
= 9761 9762
all 9763
all 9764
spec 354 168 1091
spec 9765 512 9766
spec 9760 3861 9767
spec 9755 9221 9768
subst 9357 9360 9182 9751 9769
refl 9242
law 9771
subst 9356 9242 9182 9770 9772
refl 9236
law 9774
subst 9355 9182 9242 9773 9775
subst 9241 9244 9227 9353 9776
+ 9233 1
= 9234 9778
refl 9232
law 9780
subst 9779 9180 9183 1091 9781
subst 9235 9236 9227 9777 9782
+ 9214 1
* 2106 9784
+ 9233 9331
= 9785 9786
* 2138 8
+ 9203 9337
= 9788 9789
all 9790
spec 74 848 1091
spec 9791 9222 9792
spec 9787 1 9793
subst 9230 9232 9227 9783 9794
mp 9228 9229 9795
intro 9796
mp 9220 9224 9797
intro 9798
mp 9211 1091 9799
intro 9800
gen 9801
mp 9186 9202 9802
intro 9803
dne 9804
mp 9179 1091 9805
intro 9806
gen 9807
mp 9072 9170 9808
intro 9809
dne 9810
mp 9069 1091 9811
intro 9812
gen 9813
mp 378 1091 9814
intro 9815
dne 9816
intro 9817
intro 9818
intro 9819
intro 9820
gen 9821
gen 9822
gen 9823
gen 9824
mp 401 9059 9825
intro 9826
* 721 69
= 9828 1
* 112 83
* 112 69
* 127 9831
= 9832 1
* 112 7476
* 146 148
= 1 9835
spec 9435 70 9436
refl 350
law 9838
subst 9836 350 9834 9837 9839
= 9832 1436
= 9831 1
* 17 148
= 1 9843
= 9843 1
= 9843 70
refl 7476
law 9847
subst 9846 70 1765 8622 9848
subst 9845 9002 8865 9023 9849
subst 9844 7476 8865 9850 9848
* 17 64
= 9405 1
* 1 69
= 9414 59
refl 9854
law 9856
subst 9855 69 1039 8770 9857
* 1765 5
spec 8614 5 8615
* 70 5
= 9426 1765
refl 9861
law 9863
subst 9862 70 1765 8622 9864
= 1 9426
spec 8597 5 8627
subst 9866 9861 9852 9867 9864
subst 9853 9861 9859 9865 9868
subst 9853 9859 9854 9860 9869
subst 9853 9854 8865 9858 9870
= 9831 238
refl 83
law 9873
subst 9872 59 64 1768 9874
subst 9842 9852 8865 9871 9875
subst 9842 8865 7476 9851 9876
refl 9830
law 9878
subst 9841 83 7476 9877 9879
subst 9833 9834 350 9840 9880
spec 7876 59 7879
subst 9829 9830 350 9881 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 355 9827 9887
intro 9888
spec 337 1 1091
mp 229 9890 1091
* 17 8500
s 9892
= 3850 9893
imp 9894 89
all 9895
imp 9896 89
s 59
* 6 9898
= 9899 341
spec 9895 9898 1091
s 64
* 193 9902
* 1 1
* 1 9904
s 9905
= 9903 9906
subst 4991 5 193 1091 4993
s 6
* 6 5
s 9910
* 9909 9911
= 9912 1
+ 9904 9905
+ 9904 9914
+ 9904 9915
+ 1 9916
+ 1 9917
+ 1 9918
+ 51 9919
+ 51 9920
* 193 193
* 193 9922
s 9923
* 6 6
* 6 9925
s 9926
= 1 9927
= 9927 1
+ 9920 51
+ 339 340
+ 339 9931
+ 339 9932
+ 5 9933
+ 5 9934
+ 5 9935
+ 51 9936
+ 9937 51
= 9938 1
+ 9919 51
+ 51 9940
+ 9936 51
+ 51 9942
= 9943 216
= 9942 1
+ 51 9918
+ 1 9946
spec 8004 9918 8006
+ 9918 51
+ 1 9949
+ 9935 51
+ 5 9951
= 9952 8
= 9951 1
+ 51 9917
+ 1 9955
spec 8004 9917 8006
+ 9917 51
+ 1 9958
+ 9934 51
+ 5 9960
= 9961 8
= 9960 1
+ 51 9916
+ 1 9964
spec 8004 9916 8006
+ 9916 51
+ 1 9967
+ 9933 51
+ 5 9969
= 9970 8
= 9969 1
+ 51 9915
+ 9904 9973
+ 339 216
+ 339 1
+ 51 9976
= 9975 9977
+ 8500 8
+ 8500 1
+ 5 9980
= 9979 9981
all 9982
spec 34 9904 1091
spec 9983 51 9984
spec 9978 9915 9985
+ 9915 51
+ 9904 9987
+ 9932 51
+ 339 9989
= 9990 9976
= 9989 1
+ 51 9914
+ 9904 9993
spec 9978 9914 9985
+ 9914 51
+ 9904 9996
+ 9931 51
+ 339 9998
= 9999 9976
= 9998 1
+ 51 9905
+ 9904 10002
spec 9978 9905 9985
+ 9905 51
+ 9904 10005
+ 340 51
+ 339 10007
= 10008 9976
+ 340 1
+ 1 340
= 10010 10011
spec 15 9905 1091
spec 10012 51 10013
refl 10006
law 10015
subst 10009 10005 10002 10014 10016
+ 9931 1
+ 339 10010
= 10018 10019
+ 8500 5
+ 10021 1
= 10022 9979
all 10023
spec 23 9904 1091
spec 10024 9905 10025
spec 10020 51 10026
subst 10001 10006 10003 10017 10027
subst 10001 10003 9993 10004 10028
refl 9997
law 10030
subst 10000 9996 9993 10029 10031
+ 9932 1
+ 339 10018
= 10033 10034
spec 10024 9914 10025
spec 10035 51 10036
subst 9992 9997 9994 10032 10037
subst 9992 9994 9973 9995 10038
refl 9988
law 10040
subst 9991 9987 9973 10039 10041
+ 9933 1
+ 339 10033
= 10043 10044
spec 10024 9915 10025
spec 10045 51 10046
subst 9972 9988 9974 10042 10047
subst 9972 9974 9964 9986 10048
refl 9968
law 10050
subst 9971 9967 9964 10049 10051
+ 9934 1
+ 5 10043
= 10053 10054
spec 22 9916 6465
spec 10055 51 10056
subst 9963 9968 9965 10052 10057
subst 9963 9965 9955 9966 10058
refl 9959
law 10060
subst 9962 9958 9955 10059 10061
+ 9935 1
+ 5 10053
= 10063 10064
spec 22 9917 6465
spec 10065 51 10066
subst 9954 9959 9956 10062 10067
subst 9954 9956 9946 9957 10068
refl 9950
law 10070
subst 9953 9949 9946 10069 10071
+ 9936 1
+ 5 10063
= 10073 10074
spec 22 9918 6465
spec 10075 51 10076
subst 9945 9950 9947 10072 10077
subst 9945 9947 9920 9948 10078
refl 9941
law 10080
subst 9944 9940 9920 10079 10081
+ 9937 1
+ 51 10073
= 10083 10084
spec 8549 9919 8550
spec 10085 51 10086
subst 9939 9941 9921 10082 10087
s 9920
= 1 9938
+ 9920 0
s 10091
+ 9937 0
s 10093
= 10094 193
add0 9920
law 10096
refl 10092
law 10098
subst 10095 10091 9920 10097 10099
addS 9920 0
law 10101
subst 9939 10092 10089 10100 10102
refl 9930
law 10104
subst 10090 9930 10089 10103 10105
= 9927 193
= 9926 1
+ 1 9904
+ 1 10109
+ 51 10110
* 216 10111
+ 5 339
+ 5 10113
+ 51 10114
* 6682 10115
= 10116 1
+ 1 9915
+ 10111 10118
+ 5 9932
+ 10115 10120
= 10121 1
+ 10110 10118
+ 51 10123
+ 10114 10120
+ 51 10125
= 10126 216
= 10125 1
+ 10109 10118
+ 1 10129
+ 10113 10120
+ 5 10131
= 10132 8
= 10131 1
+ 9904 10118
+ 1 10135
+ 339 10120
+ 5 10137
= 10138 8
+ 339 8
+ 5 9976
= 10140 10141
spec 9983 1 9984
spec 10142 9915 10143
refl 10136
law 10145
subst 10139 10135 9917 10144 10146
+ 10113 1
= 10148 10141
spec 22 9904 6465
spec 10149 10118 10150
subst 10134 10136 9918 10147 10151
refl 10130
law 10153
subst 10133 10129 9918 10152 10154
+ 10114 1
+ 5 10148
= 10156 10157
spec 22 10109 6465
spec 10158 10118 10159
subst 10128 10130 9919 10155 10160
refl 10124
law 10162
subst 10127 10123 9919 10161 10163
+ 10115 1
+ 51 10156
= 10165 10166
spec 8549 10110 8550
spec 10167 10118 10168
subst 10122 10124 9920 10164 10169
* 51 10111
* 1 10111
+ 10171 10172
* 51 10115
* 5 10115
+ 10174 10175
= 10176 1
+ 10111 10172
+ 10115 10175
= 10179 10165
= 10175 1
* 1 10110
+ 52 10182
* 5 10114
+ 6516 10184
= 10185 1
+ 1 10182
+ 5 10184
= 10188 8
= 10184 1
* 1 10109
+ 9904 10191
* 5 10113
+ 339 10193
= 10194 9976
* 5 8
+ 339 59
= 10196 10197
spec 73 1 6570
spec 10198 9904 10199
refl 10192
law 10201
subst 10195 10191 9914 10200 10202
spec 10198 10109 10199
subst 10190 10192 9915 10203 10204
refl 10187
law 10206
subst 10189 10182 9915 10205 10207
+ 1 10184
= 10185 10209
refl 10183
law 10211
subst 10210 52 1 6578 10212
subst 10186 10187 10118 10208 10213
spec 6585 10110 6586
subst 10181 10183 10118 10214 10215
refl 10178
law 10217
subst 10180 10172 10118 10216 10218
+ 1 10175
= 10176 10220
= 10174 1
* 51 10110
+ 8670 10223
* 51 10114
+ 8670 10225
= 10226 1
+ 51 10223
+ 51 10225
= 10229 216
= 10225 1
* 51 10109
+ 55 10232
* 51 10113
+ 6990 10234
= 10235 1
+ 1 10232
+ 5 10234
= 10238 8
= 10234 1
* 51 9904
+ 55 10241
* 51 339
+ 6990 10243
= 10244 1
+ 1 10241
+ 5 10243
= 10247 8
spec 56 9904 1091
refl 10246
law 10250
subst 10248 10241 9904 10249 10251
+ 1 10243
= 10244 10253
refl 10242
law 10255
subst 10254 55 1 7083 10256
subst 10245 10246 10109 10252 10257
spec 7972 1 7973
spec 7971 9904 10259
subst 10240 10242 10109 10258 10260
refl 10237
law 10262
subst 10239 10232 10109 10261 10263
+ 1 10234
= 10235 10265
refl 10233
law 10267
subst 10266 55 1 7083 10268
subst 10236 10237 10110 10264 10269
spec 7971 10109 10259
subst 10231 10233 10110 10270 10271
refl 10228
law 10273
subst 10230 10223 10110 10272 10274
+ 1 10225
= 10226 10276
refl 10224
law 10278
subst 10277 8670 51 8685 10279
subst 10227 10228 10111 10275 10280
spec 8692 10110 8693
subst 10222 10224 10111 10281 10282
refl 10173
law 10284
subst 10221 10171 10111 10283 10285
subst 10177 10178 10119 10219 10286
spec 6686 1 6687
spec 6685 10111 10288
subst 10117 10173 10119 10287 10289
subst 10117 10119 9920 10170 10290
* 216 9922
* 6682 9925
= 10293 6683
= 9925 1
* 216 216
* 6682 6682
= 10297 1
+ 216 10109
spec 8548 10109 9137
* 1 216
+ 8690 10301
* 51 6682
* 5 6682
+ 10303 10304
= 10305 1
+ 216 10301
+ 6682 10304
= 10308 8547
= 10304 1
+ 52 9904
+ 6516 339
+ 1 339
= 10312 10313
refl 10311
law 10315
subst 10314 52 1 6578 10316
spec 6585 1 6586
subst 10310 10311 10109 10317 10318
refl 10307
law 10320
subst 10309 10301 10109 10319 10321
+ 1 10304
= 10305 10323
= 10303 1
+ 8670 6990
= 10326 1
+ 51 55
+ 51 6990
= 10329 216
refl 10328
law 10331
subst 10330 55 1 7083 10332
+ 1 6990
= 10326 10334
refl 8691
law 10336
subst 10335 8670 51 8685 10337
subst 10327 10328 216 10333 10338
spec 8692 1 8693
subst 10325 8691 216 10339 10340
refl 10302
law 10342
subst 10324 8690 216 10341 10343
subst 10306 10307 10299 10322 10344
spec 6685 216 10288
subst 10298 10302 10299 10345 10346
subst 10298 10299 10111 10300 10347
* 216 193
* 6682 6
= 10350 6683
refl 10349
law 10352
subst 10351 193 216 9159 10353
* 1 6
= 9925 10355
refl 9922
law 10357
subst 10356 193 216 9159 10358
subst 10295 10349 10296 10354 10359
subst 10295 10296 10111 10348 10360
refl 10292
law 10362
subst 10294 9922 10111 10361 10363
* 1 9925
= 9926 10365
refl 9923
law 10367
subst 10366 193 216 9159 10368
subst 10108 10292 10112 10364 10369
subst 10108 10112 9920 10291 10370
refl 9924
law 10372
subst 10107 9923 9920 10371 10373
subst 9929 10089 9930 10106 10374
subst 9929 9930 9921 10088 10375
subst 9928 9924 9921 10376 10373
+ 51 216
+ 51 10109
* 10378 10379
+ 51 6682
+ 51 10113
* 10381 10382
= 10383 1
+ 1 10118
+ 51 10385
+ 10379 10386
+ 5 10120
+ 51 10388
+ 10382 10389
= 10390 1
+ 10109 10386
+ 51 10392
+ 10113 10389
+ 51 10394
= 10395 216
= 10394 1
+ 9904 10386
+ 1 10398
+ 339 10389
+ 5 10400
= 10401 8
= 10400 1
+ 9904 10385
+ 51 10404
+ 339 10388
+ 51 10406
= 10407 216
= 10406 1
spec 10142 10118 10143
subst 10409 10136 9918 10147 10410
refl 10405
law 10412
subst 10408 10404 9918 10411 10413
spec 9978 10385 9985
subst 10403 10405 9946 10414 10415
refl 10399
law 10417
subst 10402 10398 9946 10416 10418
spec 10149 10386 10150
subst 10397 10399 9947 10419 10420
subst 10397 9947 9920 9948 10421
refl 10393
law 10423
subst 10396 10392 9920 10422 10424
+ 10382 1
+ 51 10148
= 10426 10427
spec 8549 10109 8550
spec 10428 10386 10429
subst 10391 10393 9921 10425 10430
* 51 10379
* 216 10379
+ 10432 10433
* 51 10382
* 6682 10382
+ 10435 10436
= 10437 1
+ 10379 10433
+ 10382 10436
= 10440 10426
= 10436 1
+ 1 9914
+ 10379 10443
+ 5 9931
+ 10382 10445
= 10446 1
+ 10109 10443
+ 51 10448
+ 10113 10445
+ 51 10450
= 10451 216
= 10450 1
+ 9904 10443
+ 1 10454
+ 339 10445
+ 5 10456
= 10457 8
spec 10142 9914 10143
refl 10455
law 10460
subst 10458 10454 10118 10459 10461
spec 10149 10443 10150
subst 10453 10455 10385 10462 10463
refl 10449
law 10465
subst 10452 10448 10385 10464 10466
spec 10428 10443 10429
subst 10447 10449 10386 10467 10468
* 1 10379
+ 10432 10470
* 5 10382
+ 10435 10472
= 10473 1
+ 10379 10470
+ 10382 10472
= 10476 10426
= 10472 1
+ 52 10191
+ 6516 10193
= 10480 1
+ 1 10191
+ 5 10193
= 10483 8
refl 10482
law 10485
subst 10484 10191 9914 10200 10486
+ 1 10193
= 10480 10488
refl 10479
law 10490
subst 10489 52 1 6578 10491
subst 10481 10482 10443 10487 10492
spec 6585 10109 6586
subst 10478 10479 10443 10493 10494
refl 10475
law 10496
subst 10477 10470 10443 10495 10497
+ 1 10472
= 10473 10499
= 10435 1
+ 8670 10232
+ 8670 10234
= 10503 1
+ 51 10232
+ 51 10234
= 10506 216
refl 10505
law 10508
subst 10507 10232 10109 10261 10509
= 10503 10265
refl 10502
law 10512
subst 10511 8670 51 8685 10513
subst 10504 10505 10379 10510 10514
spec 8692 10109 8693
subst 10501 10502 10379 10515 10516
refl 10471
law 10518
subst 10500 10432 10379 10517 10519
subst 10474 10475 10444 10498 10520
spec 6685 10379 10288
subst 10442 10471 10444 10521 10522
subst 10442 10444 10386 10469 10523
refl 10439
law 10525
subst 10441 10433 10386 10524 10526
+ 1 10436
= 10437 10528
refl 10434
law 10530
subst 10529 10432 10379 10517 10531
subst 10438 10439 10387 10527 10532
* 10381 1
+ 55 6683
= 10534 10535
spec 6686 216 6687
spec 10536 10379 10537
subst 10384 10434 10387 10533 10538
subst 10384 10387 9921 10431 10539
* 193 1
s 10541
* 10378 10542
* 10381 9911
= 10544 10534
= 9911 1
+ 10109 51
+ 10113 51
= 10548 1
+ 51 9904
+ 1 10550
spec 8004 9904 8006
+ 9904 51
+ 1 10553
+ 339 51
+ 5 10555
= 10556 8
= 9976 10313
spec 15 9904 1091
spec 10558 51 10559
refl 10554
law 10561
subst 10557 10553 10550 10560 10562
spec 10149 51 10150
subst 10549 10554 10551 10563 10564
subst 10549 10551 10379 10552 10565
s 10109
= 1 10548
+ 10109 0
s 10569
+ 10113 0
s 10571
= 10572 193
add0 10109
law 10574
refl 10570
law 10576
subst 10573 10569 10109 10575 10577
addS 10109 0
law 10579
subst 10549 10570 10567 10578 10580
refl 10547
law 10582
subst 10568 10547 10567 10581 10583
= 9911 193
= 9910 1
* 216 1
* 6682 5
= 10588 1
+ 55 9904
+ 6990 339
= 10591 10313
refl 10590
law 10593
subst 10592 55 1 7083 10594
spec 6685 1 10288
subst 10589 10590 10109 10595 10596
= 9910 64
refl 10541
law 10599
subst 10598 193 216 9159 10600
subst 10586 10587 10109 10597 10601
refl 10542
law 10603
subst 10585 10541 10109 10602 10604
subst 10546 10567 10547 10584 10605
subst 10546 10547 10379 10566 10606
refl 10543
law 10608
subst 10545 10542 10379 10607 10609
* 1 9911
= 9912 10611
s 193
= 9909 1
+ 216 51
+ 6682 51
= 10616 1
+ 51 9141
+ 51 9109
= 10619 216
refl 10618
law 10621
subst 10620 9141 216 9143 10622
spec 8548 51 9137
subst 10617 10618 10378 10623 10624
s 216
= 1 10616
+ 216 0
s 10628
+ 6682 0
s 10630
= 10631 193
add0 216
law 10633
refl 10629
law 10635
subst 10632 10628 216 10634 10636
addS 216 0
law 10638
subst 10617 10629 10626 10637 10639
refl 10615
law 10641
subst 10627 10615 10626 10640 10642
= 9909 193
refl 10613
law 10645
subst 10644 193 216 9159 10646
subst 10614 10626 10615 10643 10647
subst 10614 10615 10378 10625 10648
* 10613 10542
refl 10650
law 10651
subst 10612 10613 10378 10649 10652
subst 9913 10543 10380 10610 10653
subst 9913 10380 9921 10540 10654
subst 9913 9921 9924 10377 10655
subst 9907 193 5 9908 10656
mp 9900 9901 10657
intro 10658
mp 9897 1091 10659
intro 10660
gen 10661
mp 196 9891 10662
intro 10663
dne 10664
intro 10665
gen 10666
mp 347 9889 10667
intro 10668
spec 198 1 1091
spec 3483 1 3484
mp 229 10671 1091
subst 2244 1 0 1091 2332
mp 1156 10672 10673
intro 10674
mp 192 10670 10675
intro 10676
gen 10677
mp 338 10669 10678
intro 10679
imp 316 89
all 10681
= 5135 17
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 616 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
* 193 5
spec 300 10693 1091
spec 10692 17 10694
imp 624 89
all 10696
imp 10697 89
spec 10696 1 1091
imp 5142 624
* 381 1
+ 10701 5
= 10702 512
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 1002 10707
imp 10708 89
imp 10709 1011
all 10710
= 309 519
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 307 10716
imp 10717 89
= 519 318
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 307 10723
imp 10724 89
imp 10718 10725
all 10726
all 10727
spec 329 112 1091
spec 10728 17 10729
spec 10711 5 10730
spec 10700 1 10731
mp 316 10732 1091
mp 325 10699 10733
intro 10734
mp 10698 1091 10735
intro 10736
gen 10737
mp 10682 10695 10738
intro 10739
dne 10740
gen 10741
gen 10742
gen 10743
mp 336 10680 10744
intro 10745
mp 315 1091 5265
intro 10747
dne 10748
mp 307 1091 10749
mp 313 1091 1091
intro 10751
intro 10752
mp 315 1091 10753
intro 10754
dne 10755
spec 464 1 1091
= 1 5278
subst 10758 309 127 1091 5286
subst 3826 309 318 5287 10759
mp 319 10757 10760
intro 10761
mp 466 1091 10762
intro 10763
gen 10764
mp 312 10756 10765
intro 10766
dne 10767
mp 322 10750 10768
intro 10769
intro 10770
gen 10771
gen 10772
gen 10773
gen 10774
mp 330 10746 10775
intro 10776
= 289 168
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 287 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 299 10787
all 10788
= 7 168
imp 10790 89
all 10791
imp 10792 89
+ 3850 5
= 10794 0
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10793 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
ind 299
+ 58 0
= 10806 0
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 220 10811
imp 10812 89
spec 10802 0 1091
mp 220 1091 9074
* 193 0
+ 10816 0
= 10817 0
spec 10808 0 1091
* 6 0
+ 10820 0
= 10821 1
mul0 193
law 10823
add0 10816
law 10825
subst 10822 10816 0 10824 10826
mp 10818 10819 10827
intro 10828
mp 10810 10815 10829
intro 10830
mp 10813 10814 10831
intro 10832
mp 10804 10805 10833
+ 571 5
= 10835 283
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 8170 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
mp 293 1091 1091
intro 10846
intro 10847
mp 295 1091 10848
intro 10849
dne 10850
+ 5317 5
= 10852 561
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 8260 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
= 6 283
imp 10863 89
+ 1228 1
= 10865 561
imp 10866 89
all 10867
imp 10868 89
+ 571 168
= 10870 283
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10869 10875
imp 10876 89
spec 10860 6 1091
imp 9108 89
+ 1042 1
= 10880 5
imp 10881 89
all 10882
imp 10883 89
imp 10879 10884
imp 1295 10885
spec 210 6 1091
spec 10886 283 10887
mp 1247 10888 1091
mp 10864 10889 1091
mp 10869 1091 10890
+ 288 6
= 10892 168
spec 10872 1 1091
+ 568 168
= 10895 1
s 289
s 5308
= 10898 193
refl 10897
law 10900
subst 10899 289 17 1091 10901
addS 288 5
law 10903
subst 10896 10897 168 10902 10904
mp 10893 10894 10905
intro 10906
mp 10874 10891 10907
intro 10908
mp 10877 10878 10909
intro 10910
mp 10862 1091 10911
intro 10912
+ 571 0
= 10914 283
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 3774 10919
imp 10920 89
spec 10860 0 1091
spec 220 112 1091
mp 3774 1091 10923
* 283 193
+ 10925 0
= 10926 168
spec 10916 193 1091
+ 5731 0
= 10929 1
+ 288 283
= 5575 1
+ 64 1
+ 64 168
= 10933 10934
= 1 561
= 1 168
refl 6
law 10938
subst 10937 6 283 1091 10939
refl 283
law 10941
subst 10936 283 6 10940 10942
+ 58 6
refl 10944
law 10945
subst 10935 6 283 10943 10946
subst 10932 10892 168 10905 10947
mulS 283 1
law 10949
add0 10925
law 10951
subst 10930 10925 10931 10950 10952
subst 10930 10931 168 10948 10953
mp 10927 10928 10954
intro 10955
mp 10918 10924 10956
intro 10957
mp 10921 10922 10958
intro 10959
mp 10862 1091 10960
intro 10961
mp 10864 10913 10962
intro 10963
dne 10964
mp 10862 1091 10965
intro 10966
gen 10967
mp 292 10851 10968
intro 10969
dne 10970
intro 10971
mp 295 1091 5464
intro 10973
dne 10974
mp 287 10972 10975
mp 10845 1091 10976
intro 10977
gen 10978
mp 298 1091 10979
intro 10980
dne 10981
intro 10982
gen 10983
mp 10789 10834 10984
gen 10985
mp 301 10777 10986
intro 10987
= 8 283
imp 10989 89
all 10990
imp 10991 89
imp 10992 268
imp 229 10993
all 10994
imp 10995 272
imp 10996 89
imp 10997 89
imp 229 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 280 11003
all 11004
= 8 0
imp 11006 89
all 11007
imp 11008 89
imp 11009 268
imp 229 11010
all 11011
imp 11012 200
imp 11013 89
imp 11014 89
imp 229 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
ind 280
= 59 168
imp 11022 89
all 11023
imp 11024 89
imp 11009 11025
imp 229 11026
all 11027
imp 102 89
imp 11028 11029
imp 11030 89
imp 11031 89
imp 220 11032
imp 11033 89
spec 11018 193 1091
= 216 0
imp 11036 89
all 11037
imp 11038 89
spec 181 0 1091
spec 3494 1 3495
spec 3493 0 11041
mp 229 11042 1091
mp 11009 11043 1091
mp 11039 11040 11044
intro 11045
dne 11046
intro 11047
intro 11048
gen 11049
mp 11028 1091 11050
mp 102 11051 5117
intro 11052
mp 11031 10815 11053
intro 11054
mp 11034 11035 11055
intro 11056
mp 11020 11021 11057
= 8 561
imp 11059 89
all 11060
imp 11061 89
imp 11062 268
imp 229 11063
all 11064
imp 635 89
imp 11065 11066
imp 11067 89
imp 11068 89
imp 229 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
* 5 168
= 216 11075
imp 11076 89
all 11077
imp 11078 89
* 17 283
= 59 11080
imp 11081 89
all 11082
imp 11083 89
imp 10992 11084
imp 229 11085
all 11086
= 113 11075
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11087 11092
imp 11093 89
imp 11094 89
imp 11079 11095
imp 11096 89
spec 11072 10355 1091
spec 236 1 1091
spec 235 6 11099
mp 229 11100 1091
spec 220 5 1091
mp 3489 11101 11102
mp 11079 1091 11103
imp 10937 89
= 70 112
imp 11106 89
all 11107
imp 11108 89
= 70 148
imp 11110 89
all 11111
imp 11112 89
imp 11109 11113
spec 249 1 1091
spec 248 5 11115
spec 11114 168 11116
imp 363 416
imp 229 11118
spec 11119 1 1091
mp 229 11120 1091
spec 251 17 8378
spec 209 168 5837
mp 10992 11123 1091
mp 11105 11124 1091
mp 287 11122 11125
mp 264 11121 11126
mp 268 11117 11127
mp 11084 1091 11128
intro 11129
= 64 11075
spec 11082 5 1091
= 1765 11080
subst 2244 1 168 1091 2332
* 1 283
= 288 11135
spec 66 168 1091
spec 11136 5 11137
subst 11133 168 1 11134 11138
mp 11131 11132 11139
intro 11140
mp 11084 1091 11141
intro 11142
mp 11105 11130 11143
intro 11144
dne 11145
intro 11146
intro 11147
gen 11148
mp 11087 1091 11149
= 8 11075
imp 11151 89
all 11152
imp 11153 89
spec 1145 1 1146
spec 5995 10355 11155
mp 121 11156 1091
spec 259 1 1091
spec 258 6 11158
mp 3489 11159 11102
mp 11154 11157 11160
mp 11091 11150 11161
intro 11162
mp 11094 11104 11163
intro 11164
mp 11097 11098 11165
intro 11166
intro 11167
mp 121 1091 1091
intro 11169
intro 11170
mp 273 1091 11171
intro 11172
dne 11173
mp 121 11168 11174
intro 11175
mp 271 1091 1091
intro 11177
intro 11178
mp 273 1091 11179
intro 11180
dne 11181
mp 271 11176 11182
intro 11183
mp 274 1091 1091
intro 11185
intro 11186
mp 276 1091 11187
intro 11188
dne 11189
mp 274 11184 11190
intro 11191
mp 276 1091 4553
intro 11193
dne 11194
mp 229 11192 11195
intro 11196
mp 277 11197 1091
mp 11074 1091 11198
intro 11199
gen 11200
mp 279 1091 11201
intro 11202
dne 11203
intro 11204
gen 11205
mp 11005 11058 11206
gen 11207
mp 282 10988 11208
intro 11209
+ 6519 1
= 11211 69
imp 11212 89
all 11213
imp 11214 89
= 25 6519
imp 11216 89
all 11217
imp 11218 89
= 113 7361
imp 11220 89
all 11221
imp 11222 89
+ 7361 1
= 11224 5
imp 11225 89
all 11226
imp 11227 89
imp 11228 121
imp 11223 11229
spec 5996 6516 5997
spec 11230 59 11231
= 5 6516
spec 5844 6516 5845
= 1 6519
refl 6516
law 11236
subst 11235 6516 5 6542 11237
mp 11233 11234 11238
mp 11219 11232 11239
= 11224 148
imp 11241 89
all 11242
imp 11243 89
imp 229 11244
imp 2173 11245
= 147 731
imp 11247 89
all 11248
imp 11249 89
imp 108 11250
imp 6046 11251
all 11252
= 3373 148
imp 11254 89
all 11255
imp 11256 89
imp 108 11257
imp 3817 11258
all 11259
all 11260
spec 157 5 1091
spec 11261 5 11262
spec 11253 51 11263
spec 11246 1 11264
mp 1221 11265 1223
mp 229 11266 1091
mp 11215 11240 11267
intro 11268
gen 11269
gen 11270
mp 260 11210 11271
intro 11272
+ 9111 1
= 11274 9109
imp 11275 89
all 11276
imp 11277 89
= 7239 18
imp 11279 89
all 11280
imp 11281 89
imp 11282 5993
all 11283
spec 166 5 1091
spec 11284 1 11285
spec 164 51 11286
= 169 9109
imp 11288 89
all 11289
imp 11290 89
= 11274 168
imp 11292 89
all 11293
imp 11294 89
+ 7523 1
= 11296 283
imp 11297 89
all 11298
imp 11299 89
= 11296 5
imp 11301 89
all 11302
imp 11303 89
imp 1295 11304
imp 11300 11305
+ 6695 1
= 11307 17
imp 11308 89
all 11309
imp 11310 89
= 11307 5
imp 11312 89
all 11313
imp 11314 89
imp 108 11315
imp 11311 11316
all 11317
spec 125 9109 1091
spec 11318 6 11319
spec 11306 9141 11320
= 9109 6
imp 9113 11304
spec 110 9109 1091
spec 11323 6 11324
subst 10937 6 6682 9130 10939
subst 9113 6682 6 11326 9110
mp 11322 11325 11327
mp 11295 11321 11328
= 7 9109
imp 11330 89
all 11331
imp 11332 89
imp 186 1295
imp 3834 11334
spec 1308 193 1309
spec 11335 9141 11336
mp 173 11337 1091
= 193 9141
imp 9140 186
spec 110 193 1091
spec 11340 9141 11341
subst 9144 9141 216 9143 9157
subst 9140 216 9141 11343 9159
mp 11339 11342 11344
mp 11333 11338 11345
mp 11291 11329 11346
mp 11278 11287 11347
intro 11348
gen 11349
gen 11350
mp 253 11273 11351
intro 11352
= 1436 348
imp 11354 89
all 11355
imp 11356 89
* 112 64
= 11358 69
spec 11355 64 1091
* 127 1039
= 11361 1
* 238 5
* 731 17
= 11364 1765
refl 11363
law 11366
subst 11365 238 17 1091 11367
= 1 11364
spec 7877 1 7878
spec 7406 5 11370
subst 11369 11363 11358 11371 11367
subst 11362 11363 69 11368 11372
mp 11359 11360 11373
intro 11374
mp 11357 1091 11375
intro 11376
gen 11377
mp 241 1091 11378
intro 11379
dne 11380
intro 11381
gen 11382
gen 11383
gen 11384
mp 250 11353 11385
intro 11386
+ 8670 1
= 11388 69
imp 11389 89
all 11390
imp 11391 89
= 216 8670
imp 11393 89
all 11394
imp 11395 89
= 11388 5
imp 11397 89
all 11398
imp 11399 89
imp 11400 229
imp 11396 11401
spec 3494 8670 3495
spec 11402 59 11403
= 51 8670
= 51 1
imp 11406 229
spec 110 51 1091
spec 11407 8670 11408
= 1 8670
refl 8670
law 11411
subst 11410 8670 51 8685 11412
mp 11405 11409 11413
mp 11396 11404 11414
= 11388 148
imp 11416 89
all 11417
imp 11418 89
imp 229 11419
imp 493 11420
= 6058 731
imp 11422 89
all 11423
imp 11424 89
imp 108 11425
imp 359 11426
all 11427
spec 6073 5 6074
spec 11428 51 11429
spec 11421 1 11430
mp 225 11431 1091
mp 229 11432 1091
mp 11392 11415 11433
intro 11434
intro 11435
gen 11436
gen 11437
mp 237 11387 11438
intro 11439
gen 3501
mp 221 11440 11441
intro 11442
spec 1308 1 1309
spec 8147 5 11444
spec 4960 1 4961
mp 108 11446 1091
mp 187 11447 1091
mp 186 11445 11448
mp 204 11449 1091
mp 1286 1287 11450
intro 11451
dne 11452
intro 11453
intro 11454
gen 11455
gen 11456
mp 215 11443 11457
intro 11458
mp 192 10670 1091
= 562 112
imp 11461 89
all 11462
imp 11463 89
spec 11462 1 1091
+ 561 5
= 11466 1
= 1 133
refl 135
law 11469
subst 11468 135 17 1091 11470
subst 1946 17 135 11471 2048
= 11466 128
+ 51 4401
+ 112 193
+ 127 6
= 1 11476
= 11476 1
+ 112 216
+ 127 6682
= 11480 1
+ 51 113
+ 51 4206
= 11483 216
spec 6920 1 6921
refl 11482
law 11486
subst 11484 113 4401 11485 11487
+ 127 216
+ 51 128
= 11489 11490
spec 6932 51 6933
spec 11491 1 11492
subst 11481 11482 11474 11488 11493
= 11476 128
refl 11475
law 11496
subst 11495 193 216 9159 11497
subst 11478 11479 11474 11494 11498
subst 11477 11475 11474 11499 11497
+ 7316 1
+ 6665 5
= 11502 1
+ 6665 1
= 11504 11490
spec 8549 112 8550
spec 11505 1 11506
subst 11503 11482 11474 11488 11507
= 11466 13
refl 665
law 11510
subst 11509 283 7316 7541 11511
subst 11467 11501 11474 11508 11512
subst 11467 11474 11475 11500 11513
subst 11473 193 5 9908 11514
subst 11467 135 17 11472 11515
mp 8142 11465 11516
intro 11517
mp 11464 1091 11518
intro 11519
gen 11520
mp 196 11460 11521
intro 11522
dne 11523
mp 8145 1091 11524
intro 11525
= 112 113
= 1 7527
refl 9116
law 11529
subst 11528 9116 17 9527 11530
subst 11527 0 1 10673 11531
subst 1971 25 5 1091 11532
mp 37 1091 11533
intro 11534
dne 11535
mp 8145 1091 11536
intro 11537
mp 192 11526 11538
intro 11539
dne 11540
mp 8145 1091 11541
intro 11542
gen 11543
mp 107 1091 11544
intro 11545
dne 11546
intro 11547
intro 11548
gen 11549
gen 11550
mp 211 11459 11551
intro 11552
imp 186 89
= 8 168
imp 11555 89
all 11556
imp 11557 89
imp 11554 11558
all 11559
imp 206 11560
all 11561
imp 97 89
imp 11563 11009
all 11564
ind 206
mp 97 1091 1162
intro 11567
dne 11568
intro 11569
gen 11570
mp 11565 11566 11571
= 25 283
imp 11573 89
all 11574
imp 11575 89
spec 175 1 1091
spec 174 17 11577
imp 11066 363
spec 11579 1 1091
imp 635 3797
spec 175 17 1091
spec 11581 1 11582
mp 121 11583 1091
subst 1305 193 5 9908 11584
mp 8145 1091 11585
intro 11586
mp 272 11580 11587
mp 264 11578 11588
subst 11062 193 5 9908 11589
mp 11576 1091 11590
intro 11591
gen 11592
mp 196 11460 11593
intro 11594
dne 11595
mp 11558 1091 11596
intro 11597
spec 97 6 1091
subst 10992 0 1 10673 11599
mp 11558 1091 11600
intro 11601
mp 192 11598 11602
intro 11603
dne 11604
intro 11605
gen 11606
intro 11607
gen 11608
mp 11562 11572 11609
mp 207 11553 11610
intro 11611
= 193 0
imp 11613 89
= 6 193
imp 11615 89
all 11616
imp 11617 89
imp 11614 11618
imp 198 11619
all 11620
= 0 0
imp 11622 89
= 0 193
imp 11624 89
all 11625
imp 11626 89
imp 11623 11627
ind 198
mp 11622 1091 1165
intro 11630
dne 11631
intro 11632
mp 11628 11629 11633
= 193 193
spec 11616 1 1091
refl 193
law 11637
mp 11635 11636 11638
intro 11639
intro 11640
intro 11641
gen 11642
mp 11621 11634 11643
mp 199 11612 11644
intro 11645
mp 186 11445 1091
spec 110 1 1091
spec 109 5 11648
subst 4991 5 1 1091 4993
mp 2244 11649 11650
mp 204 11647 11651
mp 1286 1287 11652
intro 11653
intro 11654
gen 11655
gen 11656
mp 190 11646 11657
intro 11658
nz 1
law 11660
+ 5 193
= 11662 9114
+ 1 6
= 11664 3427
= 6 0
imp 11665 11666
+ 1 168
= 11668 13
= 168 5
imp 11669 11670
all 11671
spec 46 193 1091
spec 11672 0 11673
spec 11667 5 11674
+ 17 6
= 11676 1
= 1 9116
refl 9114
law 11679
subst 11678 9114 5 9120 11680
subst 9092 5 9114 11681 1091
+ 17 6682
= 11683 1
+ 17 216
= 11685 9102
spec 6773 51 6774
spec 11686 1 11687
subst 11684 8003 9089 9100 11688
= 11676 25
refl 11662
law 11691
subst 11690 193 216 9159 11692
subst 11677 8002 9089 11689 11693
subst 11677 9089 7 9135 11694
subst 11677 7 9114 11682 11695
mp 11663 11675 11696
mp 11613 11661 11697
mp 89 1091 11698
intro 11699
gen 11700
mp 179 1091 11701
intro 11702
dne 11703
intro 11704
gen 11705
mp 182 11659 11706
intro 11707
spec 3832 1 1091
+ 283 5
= 11710 193
= 1 135
refl 25
law 11713
subst 11712 25 5 1091 11714
subst 4991 5 25 11715 4993
= 11710 1
+ 51 42
s 25
s 135
= 1 11720
= 11720 1
+ 42 51
+ 5 112
+ 11724 51
= 11725 1
+ 1 9093
spec 8004 17 8006
+ 1 9111
+ 5 7523
= 11730 8
refl 11729
law 11732
subst 11731 9111 9093 9522 11733
+ 11724 1
= 11735 6771
spec 22 17 6465
spec 11736 51 11737
subst 11726 11729 11727 11734 11738
subst 11726 11727 11718 11728 11739
s 42
= 1 11725
+ 42 0
s 11743
+ 11724 0
s 11745
= 11746 193
add0 42
law 11748
refl 11744
law 11750
subst 11747 11743 42 11749 11751
addS 42 0
law 11753
subst 11726 11744 11741 11752 11754
refl 11723
law 11756
subst 11742 11723 11741 11755 11757
= 11720 193
spec 4402 1 4403
refl 11719
law 11761
subst 11759 25 42 11760 11762
subst 11722 11741 11723 11758 11763
subst 11722 11723 11718 11740 11764
subst 11721 11719 11718 11765 11762
+ 7316 5
= 11767 1
+ 51 135
= 11769 216
refl 9102
law 11771
subst 11770 25 42 11760 11772
= 11501 11482
spec 8549 17 8550
spec 11774 1 11775
subst 11768 9102 11718 11773 11776
= 11710 13
refl 169
law 11779
subst 11778 168 9093 9537 11780
subst 11717 9101 11718 11777 11781
subst 11717 11718 11719 11766 11782
subst 11711 25 5 11716 11783
mp 170 11709 11784
intro 11785
mp 3834 1091 11786
intro 11787
gen 11788
mp 107 1091 11789
intro 11790
dne 11791
intro 11792
gen 11793
gen 11794
mp 176 11708 11795
intro 11796
spec 130 1 1091
+ 113 5
= 11799 18
= 7239 113
= 4206 112
imp 11801 11802
= 4038 8
= 4037 5
imp 11804 11805
all 11806
spec 40 113 1091
spec 11807 17 11808
spec 11803 5 11809
+ 4206 17
= 11811 1
+ 1 11724
+ 133 5
= 1 11814
= 11814 1
+ 17 127
+ 11817 5
= 11818 1
+ 5 4401
spec 32 112 6789
+ 17 4206
= 11822 25
refl 6771
law 11824
subst 11823 113 4401 11485 11825
+ 11817 1
+ 17 128
= 11827 11828
spec 6422 112 6423
spec 11829 1 11830
subst 11819 6771 11820 11826 11831
subst 11819 11820 11813 11821 11832
= 11814 13
spec 6920 5 6921
refl 159
law 11836
subst 11834 135 11724 11835 11837
subst 11816 11735 11813 11833 11838
subst 11815 159 11813 11839 11837
+ 4401 5
+ 5 127
+ 11842 17
= 11843 1
+ 1 135
+ 5 133
= 11846 8
refl 11845
law 11848
subst 11847 135 11724 11835 11849
+ 11842 1
= 11851 6941
spec 22 112 6465
spec 11852 5 11853
subst 11844 11845 11813 11850 11854
= 11811 42
refl 11799
law 11857
subst 11856 113 4401 11485 11858
subst 11812 11841 11813 11855 11859
subst 11812 11813 159 11840 11860
subst 11812 159 18 1091 11861
mp 11800 11810 11862
mp 114 11798 11863
intro 11864
mp 132 1091 11865
intro 11866
gen 11867
mp 162 1091 11868
intro 11869
dne 11870
intro 11871
gen 11872
gen 11873
gen 11874
mp 167 11797 11875
intro 11876
= 3267 146
imp 11878 89
all 11879
imp 11880 89
* 512 127
+ 11882 1
= 11883 3266
imp 11884 89
all 11885
imp 11886 89
+ 1649 1436
+ 3266 11888
= 11889 146
spec 11885 11888 1091
+ 915 64
+ 11882 11892
= 11893 3415
= 1 6306
refl 475
law 11896
subst 11895 475 127 1091 11897
subst 3955 127 475 11898 3957
* 6306 5
+ 915 11900
+ 11882 11901
* 6306 1
= 11902 11903
= 1 4206
refl 113
law 11906
subst 11905 113 17 1091 11907
subst 1946 17 113 11908 2048
= 11902 1
+ 1649 7287
+ 4010 11911
+ 64 11912
* 475 113
* 6306 4206
= 1 11915
= 11915 1
+ 5 364
* 11918 4401
+ 17 512
* 11920 11842
= 11921 1
+ 64 1649
+ 4010 7287
+ 11923 11924
+ 1039 915
* 127 512
+ 6365 11927
+ 11926 11928
= 11929 1
+ 1649 11924
+ 64 11931
+ 915 11928
+ 1039 11933
= 11934 7190
+ 915 6392
+ 6365 8534
= 11936 11937
spec 9581 4010 9582
spec 11938 7287 11939
refl 11932
law 11941
subst 11935 11931 11912 11940 11942
+ 11926 1
+ 1039 8534
= 11944 11945
spec 7307 1649 7308
spec 11946 11924 11947
subst 11930 11932 11913 11943 11948
* 5 4401
* 364 4401
+ 11950 11951
* 17 11842
* 512 11842
+ 11953 11954
= 11955 1
+ 11923 11951
+ 11926 11954
= 11958 11944
= 11954 1
+ 1778 3266
+ 3319 11882
= 11962 1
+ 4010 3266
+ 6365 11882
= 11965 6392
spec 7007 112 7008
refl 11964
law 11968
subst 11966 3266 7287 11967 11969
+ 1 11882
= 11962 11971
refl 11961
law 11973
subst 11972 1778 4010 7009 11974
subst 11963 11964 11924 11970 11975
* 512 8
+ 3319 7006
= 11977 11978
* 519 8
+ 3618 9725
= 11980 11981
all 11982
spec 74 364 1091
spec 11983 1 11984
spec 11979 112 11985
subst 11960 11961 11924 11976 11986
refl 11957
law 11988
subst 11959 11951 11924 11987 11989
+ 1 11954
= 11955 11991
= 11953 1
+ 59 1649
+ 69 915
= 11995 9401
refl 11994
law 11997
subst 11996 59 64 1768 11998
spec 6533 1 6534
spec 72 112 12000
subst 11993 11994 11923 11999 12001
refl 11952
law 12003
subst 11992 11950 11923 12002 12004
subst 11956 11957 11925 11990 12005
* 11920 1
+ 70 7006
= 12007 12008
* 135 1
+ 238 59
= 12010 12011
all 12012
spec 80 5 1091
spec 12013 364 12014
spec 12009 4401 12015
subst 11922 11952 11925 12006 12016
subst 11922 11925 11913 11949 12017
* 11918 113
* 11920 4206
= 12020 12007
refl 12019
law 12022
subst 12021 113 4401 11485 12023
* 1 4206
= 11915 12025
spec 6627 5 6628
refl 11914
law 12028
subst 12026 475 11918 12027 12029
subst 11917 12019 11919 12024 12030
subst 11917 11919 11913 12018 12031
subst 11916 11914 11913 12032 12029
+ 4010 1649
+ 64 12034
+ 7287 12035
+ 6365 915
+ 1039 12037
+ 11927 12038
= 12039 1
+ 7287 12034
+ 64 12041
+ 11927 12037
+ 1039 12043
= 12044 7190
= 12043 1
+ 7287 1649
+ 4010 12047
+ 11927 915
+ 6365 12049
= 12050 6392
+ 11927 1
+ 1 11927
= 12052 12053
spec 15 7287 1091
spec 12054 1649 12055
refl 12048
law 12057
subst 12051 12047 11911 12056 12058
+ 11927 6392
+ 6365 12052
= 12060 12061
* 364 519
+ 12063 8
+ 12063 1
+ 5 12065
= 12064 12066
all 12067
spec 34 7287 1091
spec 12068 4010 12069
spec 12062 1649 12070
subst 12046 12048 11912 12059 12071
refl 12042
law 12073
subst 12045 12041 11912 12072 12074
+ 11927 7190
+ 1039 12052
= 12076 12077
spec 12068 64 12069
spec 12078 12034 12079
subst 12040 12042 11913 12075 12080
* 475 1
+ 1649 12082
+ 7287 12083
+ 11927 11901
= 12085 12052
= 11901 1
+ 64 4010
+ 1649 12088
+ 1039 6365
+ 915 12090
= 12091 1
+ 1649 4010
+ 64 12093
+ 915 6365
+ 1039 12095
= 12096 7190
spec 9402 4010 9403
refl 12094
law 12099
subst 12097 12093 12034 12098 12100
+ 915 7190
= 12102 11945
spec 9581 64 9582
spec 12103 4010 12104
subst 12092 12094 12035 12101 12105
= 11901 8534
= 11900 1
* 11918 1
* 11920 5
= 12110 1
+ 59 1778
+ 69 3319
= 12113 1
+ 64 1778
+ 1039 3319
= 12116 7190
refl 12115
law 12118
subst 12117 1778 4010 7009 12119
= 12113 7013
refl 12112
law 12122
subst 12121 59 64 1768 12123
subst 12114 12115 12088 12120 12124
spec 12009 1 12015
subst 12111 12112 12088 12125 12126
= 11900 64
refl 12082
law 12129
subst 12128 475 11918 12027 12130
subst 12108 12109 12088 12127 12131
refl 12083
law 12133
subst 12107 12082 12088 12132 12134
subst 12087 12089 12035 12106 12135
refl 12084
law 12137
subst 12086 12083 12035 12136 12138
+ 1 11901
= 11902 12140
+ 3266 12083
refl 12142
law 12143
subst 12141 3266 7287 11967 12144
subst 11910 12084 12036 12139 12145
subst 11910 12036 11913 12081 12146
subst 11910 11913 11914 12033 12147
subst 11904 113 17 11909 12148
subst 11894 475 127 11899 12149
mp 11890 11891 12150
intro 12151
mp 11887 1091 12152
intro 12153
gen 12154
mp 116 1091 12155
intro 12156
dne 12157
mp 11881 1091 12158
intro 12159
gen 12160
mp 131 1091 12161
intro 12162
dne 12163
intro 12164
intro 12165
gen 12166
gen 12167
gen 12168
gen 12169
mp 158 11877 12170
intro 12171
+ 364 112
+ 12173 1
= 12174 133
imp 12175 89
all 12176
imp 12177 89
+ 512 127
+ 12179 1
= 12180 12173
imp 12181 89
all 12182
imp 12183 89
+ 12173 8
= 12185 133
spec 12182 8 1091
+ 12179 18
= 12188 4401
+ 6306 1
= 12188 12190
= 12188 1
+ 112 364
+ 5 12193
+ 1 12194
+ 475 113
+ 6306 4206
= 1 12197
= 12197 1
+ 11918 4401
+ 11920 11842
= 12201 1
+ 1 12193
+ 5 12203
spec 32 12193 6789
+ 364 4401
+ 5 12206
+ 512 11842
+ 17 12208
= 12209 25
= 12208 1
+ 1 12173
+ 5 12179
= 12213 8
spec 6627 112 6628
refl 12212
law 12216
subst 12214 12173 12193 12215 12217
+ 512 8
+ 5 1860
= 12219 12220
+ 519 8
+ 5 1869
= 12222 12223
all 12224
spec 34 364 1091
spec 12225 1 12226
spec 12221 112 12227
subst 12211 12212 12203 12218 12228
refl 12207
law 12230
subst 12210 12206 12203 12229 12231
+ 11920 1
+ 17 1860
= 12233 12234
spec 6422 364 6423
spec 12235 4401 12236
subst 12202 12207 12204 12232 12237
subst 12202 12204 12195 12205 12238
+ 11918 113
+ 11920 4206
= 12241 12233
refl 12240
law 12243
subst 12242 113 4401 11485 12244
+ 1 4206
= 12197 12246
refl 12196
law 12248
subst 12247 475 11918 12027 12249
subst 12199 12240 12200 12245 12250
subst 12199 12200 12195 12239 12251
subst 12198 12196 12195 12252 12249
+ 12193 13
+ 127 512
+ 12255 6474
= 12256 1
+ 1 11918
+ 112 12258
+ 5 11920
+ 127 12260
= 12261 1
+ 112 11918
+ 1 12263
+ 127 11920
+ 5 12265
= 12266 8
+ 127 25
= 12268 11828
spec 6932 5 6933
spec 12269 364 12270
refl 12264
law 12272
subst 12267 12263 12194 12271 12273
spec 6942 11918 6943
subst 12262 12264 12195 12274 12275
+ 364 13
+ 112 12277
+ 512 6474
+ 127 12279
= 12280 128
= 12279 1
+ 1 475
+ 5 6306
= 12284 8
refl 12283
law 12286
subst 12285 475 11918 12027 12287
spec 12221 5 12227
subst 12282 12283 12258 12288 12289
refl 12278
law 12291
subst 12281 12277 12258 12290 12292
+ 12255 1
+ 127 1860
= 12294 12295
+ 475 1
= 12297 6929
all 12298
spec 23 112 1091
spec 12299 364 12300
spec 12296 13 12301
subst 12257 12278 12259 12293 12302
subst 12257 12259 12195 12276 12303
+ 12193 8
+ 12255 18
= 12306 12294
refl 12305
law 12308
subst 12307 8 13 6731 12309
+ 1 18
= 12188 12311
refl 12185
law 12313
subst 12312 12173 12193 12215 12314
subst 12192 12305 12254 12310 12315
subst 12192 12254 12195 12304 12316
subst 12192 12195 12196 12253 12317
subst 12191 113 17 11909 12318
subst 12189 475 127 11899 12319
mp 12186 12187 12320
intro 12321
mp 12184 1091 12322
intro 12323
gen 12324
mp 116 1091 12325
intro 12326
dne 12327
mp 12178 1091 12328
intro 12329
gen 12330
mp 131 1091 12331
intro 12332
dne 12333
intro 12334
intro 12335
gen 12336
gen 12337
gen 12338
gen 12339
mp 145 12172 12340
intro 12341
= 6940 17
spec 3815 8 1091
+ 364 18
= 12345 1
= 12345 13
= 1 4037
subst 12348 4206 112 1091 4213
subst 2874 112 4206 12349 3002
+ 1 11842
+ 4037 5
= 1 12352
= 12352 1
+ 4398 5
= 12355 1
+ 5 3942
spec 32 127 6789
+ 17 475
= 12359 25
spec 6696 1 6697
refl 6941
law 12362
subst 12360 128 3942 12361 12363
+ 4398 1
+ 17 1134
= 12365 12366
spec 6422 127 6423
spec 12367 1 12368
subst 12356 6941 12357 12364 12369
subst 12356 12357 12351 12358 12370
= 12352 13
spec 6696 5 6697
refl 7239
law 12374
subst 12372 4206 11842 12373 12375
subst 12354 11851 12351 12371 12376
subst 12353 7239 12351 12377 12375
+ 127 13
+ 364 6474
= 12380 1
+ 5 4037
= 12382 8
refl 12246
law 12384
subst 12383 4206 11842 12373 12385
all 12221
spec 34 127 1091
spec 12387 1 12388
spec 6931 5 12389
subst 12381 12246 12351 12386 12390
= 12345 1134
refl 6940
law 12393
subst 12392 8 13 6731 12394
subst 12346 12379 12351 12391 12395
subst 12346 12351 7239 12378 12396
subst 12347 4206 112 12350 12397
subst 12346 113 17 11909 12398
mp 12343 12344 12399
intro 12400
mp 3817 1091 12401
intro 12402
gen 12403
mp 116 1091 12404
intro 12405
dne 12406
mp 5993 1091 12407
intro 12408
gen 12409
mp 116 1091 12410
intro 12411
dne 12412
intro 12413
intro 12414
gen 12415
gen 12416
gen 12417
mp 126 12342 12418
intro 12419
= 9114 1
spec 106 0 1091
= 9116 1
subst 12423 5 1 1091 9120
mp 12421 12422 12424
intro 12425
intro 12426
gen 12427
gen 12428
mp 111 12420 12429
intro 12430
= 9141 193
spec 100 51 1091
= 1 6
subst 12434 193 216 9159 11638
subst 9145 216 193 12435 9143
mp 12432 12433 12436
intro 12437
gen 12438
mp 103 12431 12439
intro 12440
spec 95 1 1091
spec 3 1 1091
mp 3 12442 12443
intro 12444
gen 12445
mp 98 12441 12446
intro 12447
= 3427 1
spec 90 0 1091
mp 12449 12450 9149
intro 12451
gen 12452
mp 93 12448 12453
intro 12454
* 69 193
* 5 193
* 17 12457
= 12456 12458
imp 84 12459
all 12460
* 59 0
* 1 0
* 5 12463
= 12462 12464
ind 84
* 69 0
= 12467 1
* 5 0
= 1179 70
= 1 12469
mul0 1
law 12472
refl 12463
law 12474
subst 12471 12463 0 12473 12475
refl 12469
law 12477
subst 12470 0 12463 12476 12478
= 1 1179
mul0 5
law 12481
subst 12480 12469 0 12482 12478
subst 1156 12469 12464 12479 12483
mul0 59
law 12485
subst 12468 0 12464 12484 12486
mp 12465 12466 12487
* 348 6
= 12489 1
+ 82 69
* 348 5
+ 12492 348
= 12493 1
+ 83 69
+ 9831 348
= 12496 1
+ 59 5
* 17 12498
+ 69 17
* 112 12500
= 12501 238
* 17 6
= 1 12503
mulS 5 1
law 12505
refl 12457
law 12507
subst 12504 12457 12498 12506 12508
refl 12499
law 12510
subst 12502 12498 12457 12509 12511
= 1 12501
* 112 788
+ 9831 238
= 12514 12515
spec 7374 59 7375
spec 12516 5 12517
subst 12513 12499 12495 12518 12511
subst 12497 12499 12458 12512 12519
= 12493 8894
refl 12491
law 12522
subst 12521 82 83 1091 12523
subst 12494 12495 12458 12520 12524
mulS 69 1
law 12526
subst 12490 12491 12458 12525 12527
intro 12528
gen 12529
mp 12461 12488 12530
gen 12531
gen 12532
mp 87 12455 12533
intro 12534
+ 112 17
* 12536 5
= 12537 1
* 1 18
* 5 12536
= 12540 1
+ 1765 64
+ 1649 1039
= 12543 1
+ 70 64
+ 148 1039
= 12546 770
spec 66 1 1091
spec 65 5 12548
refl 12545
law 12550
subst 12547 64 59 12549 12551
+ 1 1039
= 12543 12553
spec 65 17 12548
refl 12542
law 12556
subst 12554 1765 70 12555 12557
subst 12544 12545 77 12552 12558
* 5 113
+ 1649 59
= 12560 12561
spec 73 17 6570
spec 12562 5 12563
subst 12541 12542 77 12559 12564
* 12536 1
* 1 12536
= 12566 12567
spec 66 18 1091
spec 12568 1 12569
subst 12538 12539 77 12565 12570
gen 12571
gen 12572
gen 12573
mp 81 12535 12574
intro 12575
* 17 11662
* 17 193
+ 69 12578
= 12577 12579
imp 72 12580
all 12581
* 5 3427
+ 59 12469
= 12583 12584
ind 72
* 17 9114
= 12587 1
= 69 1
+ 59 0
+ 69 0
= 12591 788
refl 12590
law 12593
subst 12592 0 12469 12483 12594
= 1 12591
add0 59
law 12597
subst 12596 12590 59 12598 12594
subst 12589 12590 12584 12595 12599
= 12587 70
refl 12583
law 12602
subst 12601 3427 1 9149 12603
subst 12588 59 12584 12600 12604
mp 12585 12586 12605
* 112 11676
= 12607 1
* 17 9
s 18
* 112 12610
= 12611 1
+ 68 17
* 112 18
+ 12614 112
= 12615 1
+ 71 17
+ 348 148
+ 12618 112
= 12619 1
+ 70 17
+ 69 12621
+ 148 112
+ 348 12623
= 12624 757
* 112 6
= 1 12626
mulS 17 1
law 12628
refl 12578
law 12630
subst 12627 12578 12621 12629 12631
refl 12622
law 12633
subst 12625 12621 12578 12632 12634
+ 12618 1
+ 348 770
= 12636 12637
+ 3564 1
+ 721 8
= 12639 12640
all 12641
spec 23 69 1091
spec 12642 70 12643
spec 12638 17 12644
subst 12620 12622 12579 12635 12645
= 12615 4401
refl 12613
law 12648
subst 12647 68 71 1091 12649
subst 12616 12617 12579 12646 12650
mulS 17 8
law 12652
subst 12612 12613 12579 12651 12653
= 12607 238
addS 5 1
law 12656
refl 12577
law 12658
subst 12655 11662 9 12657 12659
subst 12608 12609 12579 12654 12660
intro 12661
gen 12662
mp 12582 12606 12663
gen 12664
gen 12665
mp 75 12576 12666
intro 12667
= 12457 10693
imp 65 12669
all 12670
= 12463 48
ind 65
= 12469 1
subst 12674 0 48 3457 12473
mp 12672 12673 12675
= 12503 1
= 12500 1
+ 64 5
* 6 17
= 1 12680
spec 62 1 1091
spec 61 5 12682
refl 10693
law 12684
subst 12681 10693 12679 12683 12685
= 12500 42
refl 12498
law 12688
subst 12687 59 64 1091 12689
subst 12678 12679 10693 12686 12690
subst 12677 12498 10693 12691 12506
intro 12692
gen 12693
mp 12671 12676 12694
gen 12695
mp 67 12668 12696
intro 12697
* 6 193
+ 12457 193
= 12699 12700
imp 61 12701
all 12702
+ 12463 0
= 10816 12704
ind 61
= 10820 1
+ 12469 0
= 1 12708
add0 12463
law 12710
refl 12704
law 12712
subst 12709 12704 12463 12711 12713
subst 1156 12463 12704 12714 12476
subst 12707 0 12704 12715 10824
mp 12705 12706 12716
* 168 6
= 12718 1
+ 3847 168
= 12720 1
+ 60 6
+ 69 5
+ 12723 168
= 12724 1
+ 60 5
s 12726
+ 12723 17
s 12728
= 12729 1
+ 12498 1
s 12731
+ 12500 5
s 12733
= 12734 1
+ 12498 193
+ 12500 6
= 12737 11664
refl 12736
law 12739
subst 12738 12498 12457 12509 12740
= 1 12737
addS 12498 1
law 12743
subst 12742 12736 12732 12744 12740
subst 12735 12736 12700 12741 12745
= 12729 193
+ 12723 1
+ 788 5
= 12748 12749
+ 445 1
+ 757 5
= 12751 12752
all 12753
spec 29 59 1091
spec 12754 1 12755
spec 12750 5 12756
refl 12727
law 12758
subst 12747 12726 12731 12757 12759
subst 12730 12732 12700 12746 12760
addS 60 5
law 12762
subst 12725 12727 12700 12761 12763
= 12720 11668
subst 12765 58 60 1091 10946
subst 12721 12722 12700 12764 12766
mulS 6 1
law 12768
subst 12719 10944 12700 12767 12769
intro 12770
gen 12771
mp 12703 12717 12772
gen 12773
mp 63 12698 12774
intro 12775
* 51 193
= 12777 193
imp 56 12778
all 12779
* 51 0
= 12781 0
ind 56
mul0 51
law 12784
mp 12782 12783 12785
* 51 6
= 12787 1
+ 55 51
+ 6990 51
= 12790 1
+ 55 0
s 12792
+ 6990 0
s 12794
= 12795 1
s 55
s 6990
= 12798 193
refl 12797
law 12800
subst 12799 55 1 1091 12801
= 12795 193
add0 55
law 12804
refl 12793
law 12806
subst 12803 12792 55 12805 12807
subst 12796 12797 193 12802 12808
addS 55 0
law 12810
subst 12791 12793 193 12809 12811
mulS 51 1
law 12813
subst 12788 12789 193 12812 12814
intro 12815
gen 12816
mp 12780 12786 12817
mp 57 12776 12818
intro 12819
= 6516 1
+ 12463 1
+ 12469 5
= 12823 1
= 12823 13
refl 12822
law 12826
subst 12825 12463 0 12473 12827
subst 12824 2 1 12443 12828
mulS 1 0
law 12830
subst 12821 12822 1 12829 12831
gen 12832
mp 54 12820 12833
intro 12834
* 0 193
= 12836 0
imp 49 12837
all 12838
* 0 0
= 12840 0
ind 49
mul0 0
law 12843
mp 12841 12842 12844
* 0 6
= 12846 1
+ 48 0
+ 3445 0
= 12849 1
add0 48
law 12851
subst 12850 48 0 1091 12852
mulS 0 1
law 12854
subst 12847 12848 0 12853 12855
intro 12856
gen 12857
mp 12839 12845 12858
mp 50 12835 12859
intro 12860
= 113 25
imp 12862 2505
= 128 8
= 127 5
imp 12864 12865
all 12866
spec 40 17 1091
spec 12867 5 12868
spec 12863 1 12869
= 135 1
= 11724 1
spec 14 5 9142
subst 12872 13 8 12873 1091
subst 12871 42 8 12874 11760
mp 36 12870 12875
intro 12876
gen 12877
gen 12878
gen 12879
mp 47 12861 12880
intro 12881
+ 17 193
= 12883 11662
imp 12884 37
imp 38 12885
all 12886
= 9114 3427
imp 12888 104
ind 38
subst 12423 3427 1 9149 1091
subst 738 9114 1 12891 11681
intro 12892
mp 12889 12890 12893
= 11719 9
inj 25 8
law 12896
+ 112 6
= 12898 1
subst 12899 11662 9 12657 1091
= 1 12898
addS 17 1
law 12902
refl 12883
law 12904
subst 12901 12883 11719 12903 12905
subst 11722 12883 9 12900 12906
mp 12895 12897 12907
mp 36 1091 12908
intro 12909
intro 12910
gen 12911
mp 12887 12894 12912
gen 12913
gen 12914
mp 41 12882 12915
intro 12916
+ 112 18
= 12918 1
+ 12536 5
= 12920 1
+ 6474 1
+ 17 112
+ 12923 1
= 12924 7217
spec 6422 17 6423
spec 12925 1 12926
= 12920 13
spec 4402 5 4403
refl 19
law 12930
subst 12928 18 6474 12929 12931
subst 12921 12922 31 12927 12932
= 1 12920
+ 12536 1
= 12935 7216
spec 7241 5 7242
spec 12936 1 12937
subst 12934 19 20 12938 12931
subst 12919 19 31 12933 12939
gen 12940
gen 12941
gen 12942
mp 35 12917 12943
intro 12944
+ 17 13
+ 135 17
= 1 12947
spec 7241 1 7242
spec 6421 5 12949
refl 26
law 12951
subst 12948 26 12946 12950 12952
= 12918 113
refl 20
law 12955
subst 12954 8 13 6731 12956
subst 12919 12946 26 12953 12957
subst 12921 20 26 12958 12938
gen 12959
gen 12960
gen 12961
mp 30 12945 12962
intro 12963
+ 18 193
+ 17 11662
= 12965 12966
imp 21 12967
all 12968
+ 8 0
+ 5 3427
= 12970 12971
ind 21
+ 18 0
= 12974 1
= 18 25
= 1 9114
refl 3427
law 12978
subst 12977 3427 1 9149 12979
refl 8
law 12981
subst 12976 1 3427 12980 12982
add0 8
law 12984
subst 12975 8 12971 12983 12985
mp 12972 12973 12986
+ 12536 6
= 12988 1
s 19
s 12920
= 12991 1
s 20
s 12918
= 12994 1
+ 17 9
+ 112 12610
= 12997 113
= 1 11676
subst 12999 11662 9 12657 11692
refl 12996
law 13001
subst 12998 9 11662 13000 13002
= 1 12997
addS 17 8
law 13005
subst 13004 12996 12993 13006 13002
subst 12995 12996 12966 13003 13007
= 12991 193
refl 12990
law 13010
subst 13009 19 20 1091 13011
subst 12992 12993 12966 13008 13012
addS 18 1
law 13014
subst 12989 12990 12966 13013 13015
intro 13016
gen 13017
mp 12969 12987 13018
gen 13019
gen 13020
mp 24 12964 13021
intro 13022
= 11662 9084
imp 14 13024
all 13025
= 3427 2
ind 14
+ 0 5
= 1 13029
refl 2
law 13031
subst 13030 2 1 12443 13032
subst 12421 1 2 13033 9149
mp 13027 13028 13034
= 12610 1
s 13
= 1 9087
spec 11 1 1091
spec 10 5 13039
subst 13038 9084 13037 13040 9161
= 12610 193
refl 9
law 13043
subst 13042 8 13 1091 13044
subst 13036 13037 9084 13041 13045
subst 11677 9 9084 13046 12657
intro 13047
gen 13048
mp 13026 13035 13049
gen 13050
mp 16 13023 13051
intro 13052
+ 6 193
s 11662
= 13054 13055
imp 10 13056
all 13057
+ 193 0
= 13059 9146
ind 10
+ 6 0
= 13062 1
subst 11615 1 3427 12980 11638
add0 193
law 13065
subst 13063 193 9146 13064 13066
mp 13060 13061 13067
+ 168 6
= 13069 1
s 7
s 9090
= 13072 1
s 9
s 12610
= 13075 193
refl 13074
law 13077
subst 13076 9 11662 13000 13078
= 13072 193
refl 13071
law 13081
subst 13080 7 9 1091 13082
subst 13073 13074 13055 13079 13083
addS 6 1
law 13085
subst 13070 13071 13055 13084 13086
intro 13087
gen 13088
mp 13058 13068 13089
gen 13090
mp 12 13053 13091
intro 13092
+ 0 193
= 13094 193
imp 3 13095
all 13096
+ 0 0
= 13098 0
ind 3
add0 0
law 13101
mp 13099 13100 13102
+ 0 6
= 13104 1
s 2
s 13029
= 13107 193
refl 13106
law 13109
subst 13108 2 1 1091 13110
addS 0 1
law 13112
subst 13105 13106 193 13111 13113
intro 13114
gen 13115
mp 13097 13103 13116
mp 4 13093 13117"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))))))) :=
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
