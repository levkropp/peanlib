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
* 84 2
= 85 6
imp 86 10
all 87
imp 88 10
imp 89 10
+ 84 2
= 91 6
imp 92 10
all 93
imp 94 10
s 84
= 32 96
imp 97 10
all 98
imp 99 10
* 6 2
= 101 14
imp 102 10
all 103
imp 104 10
imp 105 10
imp 100 106
imp 95 107
all 108
imp 90 109
all 110
= 91 84
imp 112 10
all 113
imp 114 10
= 32 84
imp 116 10
all 117
imp 118 10
imp 119 106
imp 95 120
all 121
imp 122 10
imp 89 123
imp 124 10
imp 125 10
imp 115 126
imp 127 10
imp 89 128
all 129
* 84 14
+ 131 83
= 32 132
imp 133 10
all 134
imp 135 10
= 101 0
imp 137 10
all 138
imp 139 10
imp 140 10
imp 136 141
imp 95 142
all 143
* 84 6
+ 145 83
* 146 2
= 147 14
imp 148 10
all 149
imp 150 10
imp 151 10
= 85 14
imp 153 10
all 154
imp 155 10
imp 156 10
s 132
s 158
= 32 159
imp 160 10
all 161
imp 162 10
imp 163 141
imp 95 164
all 165
imp 157 166
imp 152 167
imp 144 168
all 169
all 170
= 91 14
imp 172 10
all 173
imp 174 10
* 6 6
= 25 176
imp 177 10
all 178
imp 179 10
= 32 14
imp 181 10
all 182
imp 183 10
imp 184 141
imp 95 185
all 186
* 14 2
= 188 14
imp 189 10
all 190
imp 191 10
= 32 0
imp 193 10
all 194
imp 195 10
imp 196 141
imp 95 197
all 198
imp 199 10
imp 192 200
imp 201 10
imp 202 10
imp 175 203
imp 204 10
imp 187 205
imp 180 206
imp 95 207
imp 175 208
all 209
all 210
= 25 0
imp 212 10
all 213
imp 214 10
* 24 4
s 216
= 32 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 6
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 25 222
imp 232 10
all 233
imp 234 10
* 24 26
s 236
= 32 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 6
= 33 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
= 188 6
imp 251 10
all 252
imp 253 10
imp 196 106
imp 95 255
all 256
imp 257 10
imp 254 258
imp 259 10
imp 260 10
imp 175 261
imp 262 10
imp 263 10
all 264
imp 265 10
imp 250 266
imp 235 267
all 268
all 269
= 2 83
imp 271 10
= 2 6
imp 272 273
imp 105 274
all 275
imp 276 10
imp 95 277
imp 278 10
imp 270 279
imp 231 280
imp 215 281
all 282
all 283
all 284
all 285
all 286
imp 287 10
imp 211 288
imp 289 10
imp 290 10
imp 171 291
imp 292 10
imp 293 10
imp 130 294
imp 295 10
imp 296 10
imp 111 297
imp 298 10
imp 299 10
imp 81 300
imp 301 10"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
s 51
* 722 1
= 723 5
imp 724 89
all 725
imp 726 89
imp 727 89
+ 722 1
= 729 5
imp 730 89
all 731
imp 732 89
s 722
= 7 734
imp 735 89
all 736
imp 737 89
imp 273 89
imp 738 739
imp 733 740
all 741
imp 728 742
all 743
= 729 722
imp 745 89
all 746
imp 747 89
= 7 722
imp 749 89
all 750
imp 751 89
imp 752 739
imp 733 753
all 754
imp 755 89
imp 727 756
imp 757 89
imp 758 89
imp 748 759
imp 760 89
imp 727 761
all 762
= 70 5
imp 764 89
all 765
imp 766 89
= 243 5
imp 768 89
all 769
imp 770 89
imp 767 771
imp 247 772
all 773
all 774
all 775
imp 191 89
imp 777 209
all 778
all 779
* 722 17
+ 781 51
= 7 782
imp 783 89
all 784
imp 785 89
imp 421 89
imp 786 787
imp 733 788
all 789
* 722 5
+ 791 51
* 792 1
= 793 17
imp 794 89
all 795
imp 796 89
imp 797 89
= 723 17
imp 799 89
all 800
imp 801 89
imp 802 89
s 782
s 804
= 7 805
imp 806 89
all 807
imp 808 89
imp 809 787
imp 733 810
all 811
imp 803 812
imp 798 813
imp 790 814
all 815
all 816
= 5 51
imp 818 89
= 1 51
imp 820 89
= 1 5
imp 821 822
imp 273 823
all 824
imp 825 89
imp 733 826
imp 827 89
imp 828 89
imp 192 829
imp 819 830
imp 767 831
all 832
all 833
= 729 17
imp 835 89
all 836
imp 837 89
imp 191 829
imp 838 839
imp 767 840
all 841
all 842
* 0 0
+ 844 1
= 845 0
imp 846 89
all 847
imp 848 89
* 51 51
= 221 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
s 344
+ 858 1
* 6 6
= 859 860
imp 861 89
all 862
imp 863 89
all 864
+ 344 1
= 866 344
imp 867 89
all 868
imp 869 89
imp 864 89
imp 870 871
imp 872 89
all 873
= 866 17
imp 875 89
all 876
imp 877 89
= 174 860
imp 879 89
all 880
imp 881 89
imp 882 89
imp 878 883
imp 884 89
= 866 288
imp 886 89
all 887
imp 888 89
s 288
+ 890 1
= 891 860
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 885 901
all 902
all 903
imp 885 89
all 905
imp 906 89
all 907
= 567 117
imp 909 89
all 910
imp 911 89
s 151
+ 913 1
= 914 153
imp 915 89
all 916
imp 917 89
imp 113 918
imp 230 919
imp 912 920
all 921
all 922
all 923
all 924
= 7 344
imp 926 89
all 927
imp 928 89
imp 733 929
all 930
imp 885 384
imp 838 932
all 933
all 934
all 932
imp 733 936
all 937
imp 822 89
imp 939 89
imp 821 940
imp 941 89
imp 942 89
imp 273 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 829 948
imp 733 949
all 950
= 48 5
imp 952 89
all 953
imp 954 89
imp 955 196
all 956
= 5 0
imp 958 89
imp 197 959
imp 767 960
all 961
all 962
imp 197 113
imp 767 964
all 965
all 966
imp 384 89
imp 733 968
imp 969 89
imp 970 89
imp 273 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 829 976
imp 733 977
all 978
* 17 17
+ 980 1
= 981 117
imp 982 89
all 983
imp 984 89
= 866 117
imp 986 89
all 987
imp 988 89
= 670 860
imp 990 89
all 991
imp 992 89
imp 993 89
imp 989 994
imp 995 89
imp 996 113
imp 985 997
all 998
all 999
all 1000
all 997
imp 1002 739
imp 733 1003
all 1004
imp 1005 89
imp 733 1006
imp 1007 89
imp 828 1008
imp 1008 828
imp 1010 89
imp 1009 1011
imp 1012 89
all 1013
imp 209 787
imp 733 1015
all 1016
= 1 17
imp 821 1018
imp 421 1019
all 1020
imp 1021 89
imp 838 1022
imp 1023 89
imp 1017 1024
imp 882 1025
imp 838 1026
all 1027
all 1028
= 174 344
imp 1030 89
all 1031
imp 1032 89
imp 384 787
imp 733 1034
all 1035
imp 1036 1024
imp 1033 1037
imp 733 1038
imp 838 1039
all 1040
all 1041
= 70 17
imp 1043 89
all 1044
imp 1045 89
imp 428 787
imp 733 1047
all 1048
imp 1049 89
imp 1046 1050
imp 1051 89
imp 1052 89
imp 838 1053
imp 1054 89
imp 1036 1055
imp 1033 1056
imp 733 1057
imp 838 1058
all 1059
all 1060
imp 384 739
imp 733 1062
all 1063
imp 1064 89
imp 733 1065
imp 1066 89
imp 828 1067
imp 1067 828
imp 1069 89
imp 1068 1070
imp 1071 89
all 1072
imp 1036 89
imp 273 1074
imp 1075 89
imp 1076 89
imp 733 1077
imp 1078 89
imp 1079 828
all 1080
all 1081
= 174 117
imp 1083 89
all 1084
imp 1085 89
= 369 648
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 646 1091
imp 1092 89
imp 428 739
imp 733 1094
all 1095
imp 1096 89
imp 767 1097
imp 1098 89
imp 1099 89
imp 838 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 533 1105
imp 516 1106
all 1107
all 1108
imp 1109 828
imp 1093 1110
imp 1086 1111
all 1112
all 1113
all 1114
all 1115
all 1116
imp 1117 89
imp 1061 1118
imp 1119 89
imp 1120 89
imp 817 1121
imp 1122 89
imp 1123 89
imp 763 1124
imp 1125 89
imp 1126 89
imp 744 1127
imp 1128 89
hyp
mp 721 1130 1130
mp 744 1130 1130
mp 763 1130 1130
mp 817 1130 1130
mp 1061 1130 1130
mp 1117 1135 1130
intro 1136
mp 1120 1134 1137
intro 1138
mp 1123 1133 1139
intro 1140
mp 1126 1132 1141
intro 1142
mp 1129 1131 1143
intro 1144
intro 1145
= 670 132
imp 1147 89
all 1148
imp 1149 89
= 7 389
imp 1151 89
all 1152
imp 1153 89
* 1 389
+ 1155 5
= 517 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 1105
imp 1150 1164
spec 1108 5 1130
spec 1165 1 1166
mp 1086 1167 1130
mp 1093 1168 1130
spec 1081 1 1130
spec 1080 5 1170
mp 1102 1171 1130
mp 1024 1130 1172
intro 1173
gen 1174
mp 1104 1169 1175
intro 1176
dne 1177
intro 1178
intro 1179
intro 1180
gen 1181
gen 1182
gen 1183
gen 1184
gen 1185
mp 1117 1146 1186
intro 1187
spec 1072 1 1130
mp 1069 1130 1130
intro 1190
intro 1191
mp 1071 1189 1192
intro 1193
dne 1194
mp 733 1130 1130
imp 502 89
imp 428 1197
imp 733 1198
spec 1199 1 1130
mp 733 1200 1130
mp 384 1201 1130
= 70 117
imp 1203 89
all 1204
imp 1205 89
imp 771 767
imp 1206 1207
spec 775 1 1130
spec 774 5 1209
spec 1208 17 1210
mp 273 1211 1130
mp 1206 1212 1130
mp 421 1202 1213
intro 1214
intro 1215
intro 1216
gen 1217
mp 1064 1196 1218
intro 1219
mp 1067 1195 1220
intro 1221
mp 1036 1130 1130
intro 1223
intro 1224
mp 1075 1130 1225
intro 1226
dne 1227
mp 1036 1222 1228
intro 1229
mp 273 1130 1130
intro 1231
intro 1232
mp 1075 1130 1233
intro 1234
dne 1235
mp 273 1230 1236
intro 1237
mp 1076 1130 1130
intro 1239
intro 1240
mp 1078 1130 1241
intro 1242
dne 1243
mp 1076 1238 1244
intro 1245
intro 1196
intro 1247
mp 1078 1130 1248
intro 1249
dne 1250
mp 733 1246 1251
intro 1252
mp 1079 1253 1130
intro 1254
gen 1255
gen 1256
mp 1082 1188 1257
intro 1258
mp 827 1130 1248
intro 1260
dne 1261
mp 733 1130 1262
spec 842 1 1130
spec 841 5 1264
mp 273 1265 1130
mp 733 1266 1130
mp 384 1267 1130
mp 1024 1268 1130
intro 1269
intro 1270
intro 1271
gen 1272
mp 1064 1263 1273
intro 1274
intro 1275
mp 1068 1130 1276
spec 978 1 1130
mp 733 1278 1130
mp 829 1279 1130
spec 1048 1 1130
mp 733 1281 1130
mp 384 1282 1130
mp 273 1283 1130
intro 1284
mp 384 1130 1130
intro 1286
intro 1287
mp 969 1130 1288
intro 1289
dne 1290
mp 384 1285 1291
intro 1292
mp 969 1130 1248
intro 1294
dne 1295
mp 733 1293 1296
intro 1297
mp 970 1130 1130
intro 1299
intro 1300
mp 972 1130 1301
intro 1302
dne 1303
mp 970 1298 1304
intro 1305
mp 972 1130 1233
intro 1307
dne 1308
mp 273 1306 1309
intro 1310
mp 973 1311 1130
mp 89 1130 1312
intro 1313
gen 1314
mp 975 1280 1315
intro 1316
dne 1317
intro 1318
dne 1319
intro 1320
mp 1064 1130 1130
intro 1322
intro 1323
mp 1066 1130 1324
intro 1325
dne 1326
mp 1064 1321 1327
intro 1328
mp 1066 1130 1248
intro 1330
dne 1331
mp 733 1329 1332
intro 1333
mp 1067 1334 1130
intro 1335
mp 1069 1277 1336
intro 1337
gen 1338
mp 1073 1259 1339
intro 1340
mp 838 1130 1130
spec 92 5 1130
mp 1046 1130 1343
= 729 117
imp 1345 89
all 1346
imp 1347 89
= 1 117
imp 821 1349
imp 502 1350
all 1351
imp 1352 89
imp 1348 1353
imp 1354 89
spec 841 17 1264
mp 421 1356 1130
mp 733 1357 1130
mp 428 1358 1130
all 1199
= 670 980
imp 1361 89
all 1362
imp 1363 89
= 729 132
imp 1365 89
all 1366
imp 1367 89
= 567 344
imp 1369 89
all 1370
imp 1371 89
imp 373 89
imp 384 1373
imp 733 1374
all 1375
= 1 132
imp 821 1377
imp 373 1378
all 1379
imp 1380 89
imp 1368 1381
imp 1382 89
imp 1376 1383
imp 1372 1384
imp 733 1385
imp 1368 1386
spec 1041 17 1130
spec 1387 5 1388
mp 1348 1389 1130
mp 838 1390 1130
mp 1364 1391 1130
mp 1360 1392 1130
mp 1355 1359 1393
intro 1394
intro 1395
intro 1396
gen 1397
mp 1049 1344 1398
intro 1399
mp 1052 1342 1400
intro 1401
intro 1402
intro 1403
intro 1404
intro 1405
gen 1406
gen 1407
mp 1061 1341 1408
intro 1409
spec 342 1 1130
= 221 722
imp 1412 89
all 1413
imp 1414 89
imp 733 234
imp 1415 1416
imp 113 234
imp 230 1418
all 1419
spec 130 51 1130
spec 1420 722 1421
spec 1417 1 1422
spec 107 51 1130
mp 1415 1423 1424
mp 733 1425 1130
mp 234 1411 1426
imp 209 1197
imp 733 1428
all 1429
= 567 860
imp 1431 89
all 1432
imp 1433 89
imp 209 1373
imp 733 1435
all 1436
imp 1437 1383
imp 1434 1438
imp 1368 1439
spec 1028 17 1130
spec 1440 1 1441
mp 1348 1442 1130
subst 1372 5 198 1130 1130
mp 993 1443 1444
= 7 132
imp 1446 89
all 1447
imp 1448 89
imp 1449 1373
imp 733 1450
spec 1451 1 1130
mp 733 1452 1130
refl 17
law 1454
subst 1349 17 6 1130 1455
spec 180 1 1130
spec 179 5 1457
mp 209 1458 1130
subst 191 6 17 1456 1459
mp 428 1453 1460
intro 1461
intro 1462
gen 1463
mp 1430 1445 1464
mp 1355 1130 1465
intro 1466
gen 1467
mp 201 1427 1468
intro 1469
dne 1470
intro 1471
intro 1472
intro 1473
intro 1474
gen 1475
gen 1476
mp 1042 1410 1477
intro 1478
= 866 132
imp 1480 89
all 1481
imp 1482 89
imp 1434 89
imp 1483 1484
imp 1485 89
imp 1486 113
all 1487
imp 1488 787
imp 733 1489
all 1490
imp 1491 89
imp 838 1492
imp 1493 89
imp 1024 1494
imp 1494 1024
imp 1496 89
imp 1495 1497
spec 1013 5 1130
mp 1496 1130 1130
intro 1500
intro 1501
mp 1498 1499 1502
intro 1503
dne 1504
imp 269 1197
imp 733 1506
spec 1507 1 1130
mp 733 1508 1130
= 670 5
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1514 269
spec 779 5 1130
spec 1515 1 1516
imp 1486 89
all 1518
spec 907 17 1130
= 567 132
imp 1521 89
all 1522
imp 1523 89
spec 186 117 1130
* 288 288
+ 1526 1
= 1527 132
imp 1528 89
all 1529
imp 1530 89
= 567 1526
imp 1532 89
all 1533
imp 1534 89
+ 568 1
* 566 566
= 1536 1537
imp 1538 89
all 1539
imp 1540 89
+ 1537 1
= 1542 5
imp 1543 89
all 1544
imp 1545 89
= 1536 5
imp 1547 89
all 1548
imp 1549 89
imp 1546 1550
imp 1541 1551
s 517
+ 1553 1
= 1554 17
imp 1555 89
all 1556
imp 1557 89
= 1554 5
imp 1559 89
all 1560
imp 1561 89
imp 113 1562
imp 1558 1563
all 1564
* 173 173
spec 130 288 1130
spec 1565 1566 1567
spec 1552 117 1568
mp 1535 1569 1130
= 1527 344
imp 1571 89
all 1572
imp 1573 89
= 1542 980
imp 1575 89
all 1576
imp 1577 89
= 981 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 1546
imp 1578 1583
* 568 568
+ 1585 1
= 1586 17
imp 1587 89
all 1588
imp 1589 89
= 1586 5
imp 1591 89
all 1592
imp 1593 89
imp 113 1594
imp 1590 1595
all 1596
* 1 1
spec 130 1566 1130
spec 1597 1598 1599
spec 1584 117 1600
= 567 17
imp 1602 89
all 1603
imp 1604 89
= 567 5
imp 1606 89
all 1607
imp 1608 89
= 1542 69
imp 1610 89
all 1611
imp 1612 89
imp 1609 1613
imp 1605 1614
= 1536 117
imp 1616 89
all 1617
imp 1618 89
* 568 17
+ 1620 1
= 1621 153
imp 1622 89
all 1623
imp 1624 89
imp 113 1625
imp 1619 1626
all 1627
= 1554 117
imp 1629 89
all 1630
imp 1631 89
* 1553 17
+ 1633 1
= 1634 153
imp 1635 89
all 1636
imp 1637 89
imp 113 1638
imp 1632 1639
all 1640
all 1641
spec 162 173 1130
spec 1642 1 1643
spec 1628 173 1644
spec 1615 1 1645
= 670 17
imp 1647 89
all 1648
imp 1649 89
imp 126 1609
imp 912 1651
= 1536 17
imp 1653 89
all 1654
imp 1655 89
imp 113 1550
imp 1656 1657
all 1658
spec 130 173 1130
spec 1659 5 1660
spec 1652 1 1661
mp 1650 1662 1130
= 866 369
imp 1664 89
all 1665
imp 1666 89
= 1536 860
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1667 1672
imp 1673 89
imp 1674 126
spec 1675 1 1130
mp 1486 1676 1130
mp 113 1663 1677
mp 1513 1646 1678
mp 1513 1679 1678
mp 1574 1601 1680
mp 1483 1130 1130
intro 1682
intro 1683
mp 1485 1130 1684
intro 1685
dne 1686
mp 1483 1681 1687
mp 1531 1570 1688
mp 1524 1525 1689
mp 89 1130 1690
intro 1691
gen 1692
mp 1519 1520 1693
intro 1694
dne 1695
intro 1696
mp 777 1517 1697
mp 209 1509 1698
mp 421 1699 1130
intro 1700
intro 1701
intro 1702
gen 1703
mp 1491 1342 1704
intro 1705
mp 1494 1505 1706
intro 1707
intro 1708
intro 1709
gen 1710
gen 1711
mp 1029 1479 1712
intro 1713
imp 996 89
all 1715
spec 907 5 1130
imp 1513 829
imp 1348 1718
imp 771 1719
spec 842 5 1130
spec 1720 17 1721
mp 1206 1722 1130
mp 838 1723 1130
= 670 173
imp 1725 89
all 1726
imp 1727 89
imp 191 1513
imp 1728 1729
imp 113 1609
imp 1605 1731
all 1732
spec 130 6 1130
spec 1733 198 1734
spec 1730 17 1735
= 670 6
imp 1737 89
all 1738
imp 1739 89
imp 126 1740
spec 180 5 1130
spec 1741 1 1742
imp 1486 126
spec 1744 1 1130
mp 996 1745 1130
mp 113 1743 1746
mp 178 1736 1747
imp 1486 1449
spec 937 17 1130
mp 1348 1130 1130
intro 1751
intro 1752
mp 1354 1130 1753
intro 1754
dne 1755
mp 1348 1750 1756
spec 1749 1 1757
mp 996 1758 1130
mp 428 1748 1759
mp 1086 1724 1760
mp 1355 1761 1130
mp 89 1130 1762
intro 1763
gen 1764
mp 1716 1717 1765
intro 1766
dne 1767
intro 1768
intro 1769
intro 1770
gen 1771
mp 1005 1263 1772
intro 1773
intro 1774
mp 1009 1130 1775
imp 1674 113
all 1777
imp 1778 1197
imp 733 1779
spec 1780 1 1130
= 51 1
imp 1782 89
imp 1783 733
imp 234 1784
spec 215 51 1130
spec 1785 1 1786
= 0 1
imp 1788 89
imp 1789 234
imp 102 1790
spec 215 0 1130
spec 1791 1 1792
spec 102 1 1130
mp 102 1793 1794
= 17 0
imp 1796 89
spec 962 1 1130
spec 961 17 1798
= 64 17
spec 419 5 1130
* 5 17
= 1802 1
= 1 69
* 1 17
= 70 1805
spec 66 5 1130
spec 1806 1 1807
refl 59
law 1809
subst 1804 59 64 1808 1810
subst 1803 59 17 1130 1811
mp 1800 1801 1812
intro 1813
mp 421 1799 1814
= 0 17
imp 234 1789
spec 194 0 1130
spec 1817 17 1818
spec 1417 17 1422
mp 1415 1820 1424
mp 1348 1821 1130
mp 498 1819 1822
subst 1349 17 0 1130 1455
mp 1816 1823 1824
intro 1825
mp 1797 1815 1826
refl 0
law 1828
subst 196 0 1 1130 1829
mp 196 1827 1830
intro 1831
mp 1789 1795 1832
mp 234 1787 1833
= 5 17
= 17 1
imp 1836 89
imp 1513 1837
spec 194 5 1130
spec 1838 17 1839
mp 1086 1840 1130
refl 1
law 1842
subst 822 1 51 1130 1843
spec 53 5 1130
subst 1043 51 1 1844 1845
subst 1804 59 5 1846 1810
subst 1836 59 17 1130 1847
mp 1835 1841 1848
intro 1849
refl 51
law 1851
subst 820 51 1 1130 1852
mp 820 1850 1853
intro 1854
mp 1783 1834 1855
mp 733 1781 1856
= 981 132
imp 1858 89
all 1859
imp 1860 89
* 117 117
+ 1862 1
= 1863 369
imp 1864 89
all 1865
imp 1866 89
imp 1867 1675
= 981 517
imp 1869 89
all 1870
imp 1871 89
= 866 517
imp 1873 89
all 1874
imp 1875 89
= 1554 860
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1876 1881
imp 1882 89
imp 1883 113
imp 1872 1884
all 1885
spec 1000 117 1130
spec 1886 5 1887
spec 1868 1 1888
+ 353 1
= 1890 132
imp 1891 89
all 1892
imp 1893 89
= 981 353
imp 1895 89
all 1896
imp 1897 89
* 132 117
= 1863 1899
imp 1900 89
all 1901
imp 1902 89
+ 1899 1
= 1904 5
imp 1905 89
all 1906
imp 1907 89
= 1863 5
imp 1909 89
all 1910
imp 1911 89
imp 1908 1912
imp 1903 1913
* 132 132
+ 1915 1
= 1916 17
imp 1917 89
all 1918
imp 1919 89
= 1916 5
imp 1921 89
all 1922
imp 1923 89
imp 113 1924
imp 1920 1925
all 1926
spec 130 344 1130
spec 1927 69 1928
spec 1914 117 1929
= 25 17
imp 1931 89
all 1932
imp 1933 89
= 118 132
imp 1935 89
all 1936
imp 1937 89
* 132 5
= 1863 1939
imp 1940 89
all 1941
imp 1942 89
imp 126 1943
imp 1938 1944
= 133 369
imp 1946 89
all 1947
imp 1948 89
* 369 5
= 152 1950
imp 1951 89
all 1952
imp 1953 89
imp 113 1954
imp 1949 1955
all 1956
+ 369 1
= 1958 117
imp 1959 89
all 1960
imp 1961 89
* 369 17
+ 1963 1
= 1964 153
imp 1965 89
all 1966
imp 1967 89
imp 113 1968
imp 1962 1969
all 1970
all 1971
spec 162 5 1130
spec 1972 17 1973
spec 1957 5 1974
spec 1945 5 1975
imp 122 89
imp 640 89
imp 1978 368
spec 211 17 1130
spec 1979 5 1980
mp 1977 1981 1130
mp 380 1976 1982
spec 97 5 1130
mp 1934 1983 1984
mp 1898 1930 1985
= 69 117
= 353 1
imp 1988 1908
spec 115 69 1130
spec 1989 117 1990
mp 1987 1991 1130
mp 1894 1986 1992
mp 1861 1889 1993
mp 1486 1994 1130
intro 1995
gen 1996
mp 1488 1857 1997
mp 421 1998 1814
mp 89 1130 1999
intro 2000
all 1744
spec 1780 5 1130
mp 838 2003 1130
= 1863 132
imp 2005 89
all 2006
imp 2007 89
= 1916 369
imp 2009 89
all 2010
imp 2011 89
imp 1674 640
imp 2012 2013
spec 1886 17 1887
spec 2014 1 2015
= 1863 353
imp 2017 89
all 2018
imp 2019 89
= 1916 1899
imp 2021 89
all 2022
imp 2023 89
imp 1908 1924
imp 2024 2025
* 369 369
+ 2027 1
= 2028 17
imp 2029 89
all 2030
imp 2031 89
= 2028 5
imp 2033 89
all 2034
imp 2035 89
imp 113 2036
imp 2032 2037
all 2038
spec 130 980 1130
spec 2039 69 2040
spec 2026 117 2041
= 118 117
imp 2043 89
all 2044
imp 2045 89
= 133 132
imp 2047 89
all 2048
imp 2049 89
= 1916 1939
imp 2051 89
all 2052
imp 2053 89
imp 640 2054
imp 2050 2055
= 1958 369
imp 2057 89
all 2058
imp 2059 89
= 1964 1950
imp 2061 89
all 2062
imp 2063 89
imp 113 2064
imp 2060 2065
all 2066
+ 517 1
= 2068 117
imp 2069 89
all 2070
imp 2071 89
* 517 17
+ 2073 1
= 2074 153
imp 2075 89
all 2076
imp 2077 89
imp 113 2078
imp 2072 2079
all 2080
all 2081
spec 162 17 1130
spec 2082 17 2083
spec 2067 17 2084
spec 2056 5 2085
spec 97 17 1130
mp 2046 2086 2087
mp 122 2088 1130
mp 2020 2042 2089
mp 1894 2090 1992
mp 2008 2016 2091
mp 1486 2092 1130
intro 2093
gen 2094
mp 2002 2004 2095
mp 1206 2096 1130
mp 89 1130 2097
intro 2098
mp 205 2001 2099
intro 2100
dne 2101
mp 89 1130 2102
intro 2103
gen 2104
mp 272 1130 2105
intro 2106
dne 2107
intro 2108
mp 384 2109 1291
intro 2110
mp 733 2111 1296
intro 2112
mp 970 2113 1304
intro 2114
mp 273 2115 1309
intro 2116
mp 973 2117 1130
mp 89 1130 2118
intro 2119
gen 2120
mp 975 1280 2121
intro 2122
dne 2123
intro 2124
dne 2125
intro 2126
mp 1005 1130 1130
intro 2128
intro 2129
mp 1007 1130 2130
intro 2131
dne 2132
mp 1005 2127 2133
intro 2134
mp 1007 1130 1248
intro 2136
dne 2137
mp 733 2135 2138
intro 2139
mp 1008 2140 1130
intro 2141
mp 1010 1776 2142
intro 2143
gen 2144
mp 1014 1714 2145
intro 2146
spec 779 1 1130
spec 778 5 2148
= 670 117
imp 2150 89
all 2151
imp 2152 89
spec 186 17 1130
+ 860 1
= 2155 117
imp 2156 89
all 2157
imp 2158 89
= 567 1566
imp 2160 89
all 2161
imp 2162 89
+ 1566 1
= 2164 5
imp 2165 89
all 2166
imp 2167 89
imp 2168 1609
imp 2163 2169
* 198 198
spec 1659 2171 1660
spec 2170 17 2172
mp 993 1130 1130
intro 2174
intro 2175
mp 995 1130 2176
intro 2177
dne 2178
mp 993 2173 2179
= 2155 980
imp 2181 89
all 2182
imp 2183 89
= 2164 1862
imp 2185 89
all 2186
imp 2187 89
imp 1912 2168
imp 2188 2189
= 1527 17
imp 2191 89
all 2192
imp 2193 89
= 1527 5
imp 2195 89
all 2196
imp 2197 89
imp 113 2198
imp 2194 2199
all 2200
spec 130 2171 1130
spec 2201 344 2202
spec 2190 17 2203
= 2164 153
imp 2205 89
all 2206
imp 2207 89
imp 191 2208
imp 1086 2209
* 288 17
+ 2211 1
= 2212 1939
imp 2213 89
all 2214
imp 2215 89
imp 113 2216
imp 1150 2217
all 2218
* 566 17
+ 2220 1
= 2221 153
imp 2222 89
all 2223
imp 2224 89
imp 113 2225
imp 912 2226
all 2227
all 2228
spec 162 198 1130
spec 2229 5 2230
spec 2219 198 2231
spec 2210 5 2232
mp 384 2233 1130
mp 384 2234 1130
mp 2184 2204 2235
mp 985 2236 1130
mp 2159 2180 2237
mp 2153 2154 2238
intro 2239
mp 968 2149 2240
intro 2241
intro 2242
gen 2243
gen 2244
gen 2245
mp 1001 2147 2246
intro 2247
spec 950 1 1130
mp 733 2249 1130
mp 829 2250 1130
imp 428 89
imp 733 2252
imp 2253 89
imp 2254 89
imp 421 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
spec 2258 1 1130
spec 961 5 1798
mp 273 2262 1130
= 0 5
spec 1817 5 1818
spec 1417 5 1422
mp 1415 2266 1424
mp 838 2267 1130
mp 230 2265 2268
refl 5
law 2270
subst 1018 5 0 1130 2271
mp 2264 2269 2272
intro 2273
mp 959 2263 2274
mp 196 2275 1830
intro 2276
mp 1789 1795 2277
mp 234 1787 2278
mp 820 1130 1853
intro 2280
mp 1783 2279 2281
mp 733 1130 2282
spec 215 1 1130
spec 214 5 2284
spec 966 1 1130
spec 965 5 2286
mp 273 2287 1130
mp 959 2288 2274
mp 209 2285 2289
mp 939 2290 1130
mp 384 2283 2291
intro 2292
mp 970 1231 2293
intro 2294
mp 973 2261 2295
intro 2296
intro 2297
mp 939 1130 1130
intro 2299
intro 2300
mp 941 1130 2301
intro 2302
dne 2303
mp 939 2298 2304
intro 2305
mp 821 1130 1130
intro 2307
intro 2308
mp 941 1130 2309
intro 2310
dne 2311
mp 821 2306 2312
intro 2313
mp 942 1130 1130
intro 2315
intro 2316
mp 944 1130 2317
intro 2318
dne 2319
mp 942 2314 2320
intro 2321
mp 944 1130 1233
intro 2323
dne 2324
mp 273 2322 2325
intro 2326
mp 945 2327 1130
mp 2260 1130 2328
intro 2329
gen 2330
mp 947 2251 2331
intro 2332
dne 2333
intro 2334
intro 2335
gen 2336
mp 979 2248 2337
intro 2338
+ 153 1
= 2340 17
imp 2341 89
all 2342
imp 2343 89
= 118 153
imp 2345 89
all 2346
imp 2347 89
= 133 151
imp 2349 89
all 2350
imp 2351 89
= 152 5
imp 2353 89
all 2354
imp 2355 89
imp 2356 640
imp 2352 2357
= 1958 17
imp 2359 89
all 2360
imp 2361 89
= 1958 5
imp 2363 89
all 2364
imp 2365 89
imp 113 2366
imp 2362 2367
all 2368
spec 130 17 1130
spec 2369 70 2370
spec 2358 5 2371
= 133 1939
imp 2373 89
all 2374
imp 2375 89
imp 234 2376
spec 264 17 1130
spec 2377 1 2378
mp 196 1130 1830
intro 2380
mp 1789 1795 2381
mp 234 2379 2382
mp 2348 2372 2383
= 153 1
imp 2385 2356
spec 115 70 1130
spec 2386 5 2387
mp 764 2388 1130
mp 2344 2384 2389
intro 2390
* 17 0
mul0 17
law 2393
= 153 243
refl 70
law 2396
subst 2395 1 0 1130 2397
subst 2385 2392 0 2394 2398
= 1 153
subst 2400 70 5 1130 2397
subst 1836 70 0 2399 2401
mp 958 1130 2402
intro 2403
mp 197 2391 2404
mp 122 1130 2405
intro 2406
gen 2407
mp 766 1130 2408
intro 2409
dne 2410
intro 2411
intro 2412
gen 2413
gen 2414
mp 967 2339 2415
intro 2416
spec 956 1 1130
subst 273 5 0 1130 1130
mp 955 2418 2419
mp 196 1130 2420
intro 2421
intro 2422
intro 2423
gen 2424
gen 2425
mp 963 2417 2426
intro 2427
spec 49 1 1130
* 0 5
= 1 2430
refl 48
law 2432
subst 2431 48 5 1130 2433
subst 1836 48 0 2429 2434
mp 958 1130 2435
intro 2436
gen 2437
mp 954 1130 2438
intro 2439
dne 2440
intro 2441
gen 2442
mp 957 2428 2443
intro 2444
imp 1018 89
imp 2446 89
imp 821 2447
imp 2448 89
imp 2449 89
imp 421 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
spec 2453 1 1130
mp 939 2307 1130
intro 2457
mp 942 1231 2458
intro 2459
mp 945 2456 2460
intro 2461
mp 2455 1130 2462
intro 2463
dne 2464
intro 2465
intro 2466
gen 2467
mp 825 1196 2468
intro 2469
mp 828 1130 2470
intro 2471
dne 2472
intro 2473
intro 2474
gen 2475
mp 951 2445 2476
intro 2477
imp 996 428
imp 1348 2479
spec 934 5 1130
spec 2480 1 2481
mp 838 2482 1130
mp 885 2483 1130
intro 2484
gen 2485
intro 2486
gen 2487
mp 938 2478 2488
intro 2489
imp 277 428
spec 564 5 1130
spec 2491 1 2492
= 174 17
imp 2494 89
all 2495
imp 2496 89
spec 186 5 1130
= 981 17
imp 2499 89
all 2500
imp 2501 89
= 174 980
imp 2503 89
all 2504
imp 2505 89
= 670 1862
imp 2507 89
all 2508
imp 2509 89
imp 1912 1513
imp 2510 2511
spec 1733 344 1734
spec 2512 5 2513
spec 930 5 1130
mp 838 2515 1130
mp 2506 2514 2516
= 981 344
imp 2518 89
all 2519
imp 2520 89
= 1863 980
imp 2522 89
all 2523
imp 2524 89
imp 1582 1912
imp 2525 2526
spec 1927 1598 1928
spec 2527 5 2528
= 1863 69
imp 2530 89
all 2531
imp 2532 89
imp 126 2533
imp 122 2534
spec 1972 1 1973
spec 160 5 2536
spec 2535 1 2537
mp 113 2538 1130
mp 113 2539 1130
mp 2521 2529 2540
mp 878 1130 1130
intro 2542
intro 2543
mp 884 1130 2544
intro 2545
dne 2546
mp 878 2541 2547
mp 2502 2517 2548
mp 2497 2498 2549
intro 2550
mp 205 2493 2551
intro 2552
intro 2553
gen 2554
gen 2555
mp 935 2490 2556
intro 2557
* 51 5
s 2559
+ 2560 1
= 2561 344
imp 2562 89
all 2563
imp 2564 89
= 7 2560
imp 2566 89
all 2567
imp 2568 89
* 51 17
s 2570
= 174 2571
imp 2572 89
all 2573
imp 2574 89
+ 2571 1
= 2576 5
imp 2577 89
all 2578
imp 2579 89
imp 2580 191
imp 2575 2581
imp 113 1513
imp 1650 2583
all 2584
s 55
spec 130 198 1130
spec 2585 2586 2587
spec 2582 1598 2588
= 198 2586
= 6 1
imp 2591 191
spec 115 198 1130
spec 2592 2586 2593
= 1 2560
= 2560 1
+ 1 51
spec 15 1 1130
spec 14 51 2598
+ 5 51
= 1 2600
= 2600 1
+ 1 0
s 2603
+ 5 0
s 2605
= 2606 198
add0 1
law 2608
refl 2604
law 2610
subst 2607 2603 1 2609 2611
addS 1 0
law 2613
subst 2602 2604 198 2612 2614
refl 2597
law 2616
subst 2601 2597 198 2615 2617
= 2560 198
spec 56 1 1130
refl 2586
law 2621
subst 2619 55 1 2620 2622
subst 2596 198 2597 2618 2623
subst 2596 2597 221 2599 2624
subst 2595 2586 221 2625 2622
subst 2591 2597 221 2599 2618
subst 2591 221 2586 2626 2627
mp 2590 2594 2628
mp 2569 2589 2629
= 2576 980
imp 2631 89
all 2632
imp 2633 89
imp 1582 2580
imp 2634 2635
* 51 117
s 2637
+ 2638 1
= 2639 17
imp 2640 89
all 2641
imp 2642 89
= 2639 5
imp 2644 89
all 2645
imp 2646 89
imp 113 2647
imp 2643 2648
all 2649
spec 130 2586 1130
spec 2650 1598 2651
spec 2636 1598 2652
= 2576 69
imp 2654 89
all 2655
imp 2656 89
imp 113 2657
imp 230 2658
imp 838 2659
= 2576 153
imp 2661 89
all 2662
imp 2663 89
imp 113 2664
imp 230 2665
imp 1348 2666
all 2667
all 2668
spec 924 51 1130
spec 2669 1 2670
spec 2668 1 2671
spec 2660 1 2672
mp 733 2673 1130
mp 234 2674 1426
spec 97 1 1130
mp 97 2675 2676
mp 2565 2653 2677
= 1598 1598
= 344 1
imp 2680 1582
spec 115 1598 1130
spec 2681 1598 2682
refl 1598
law 2684
mp 2679 2683 2685
mp 870 2678 2686
mp 2565 2630 2687
intro 2688
gen 2689
mp 931 2558 2690
intro 2691
= 914 2220
imp 2693 89
all 2694
imp 2695 89
* 369 117
s 2697
+ 2698 1
* 568 117
= 2699 2700
imp 2701 89
all 2702
imp 2703 89
+ 2700 1
= 2705 5
imp 2706 89
all 2707
imp 2708 89
= 2699 5
imp 2710 89
all 2711
imp 2712 89
imp 2709 2713
imp 2704 2714
* 517 132
s 2716
+ 2717 1
= 2718 17
imp 2719 89
all 2720
imp 2721 89
= 2718 5
imp 2723 89
all 2724
imp 2725 89
imp 113 2726
imp 2722 2727
all 2728
* 288 5
s 153
spec 130 2731 1130
spec 2729 2730 2732
spec 2715 70 2733
+ 151 51
+ 2735 1
= 2736 2220
imp 2737 89
all 2738
imp 2739 89
= 914 2735
imp 2741 89
all 2742
imp 2743 89
+ 2697 51
= 2699 2745
imp 2746 89
all 2747
imp 2748 89
+ 2745 1
= 2750 5
imp 2751 89
all 2752
imp 2753 89
imp 2754 2713
imp 2749 2755
+ 153 51
spec 2729 2757 2732
spec 2756 2730 2758
= 2731 2757
= 913 1
imp 2761 2713
spec 115 2731 1130
spec 2762 2757 2763
* 5 117
+ 51 2765
= 1 2735
= 2735 1
+ 2765 51
* 17 132
+ 2770 1
+ 1 2770
= 2771 2772
spec 15 2765 1130
spec 2773 51 2774
= 2735 2597
* 132 1
* 1 132
= 2777 2778
spec 66 117 1130
spec 2779 5 2780
refl 2757
law 2782
subst 2776 153 2765 2781 2783
subst 2768 2769 2766 2775 2784
subst 2767 2757 2766 2785 2783
s 2765
+ 2770 51
= 1 2788
= 2788 1
+ 2765 0
s 2791
+ 2770 0
s 2793
= 2794 198
add0 2765
law 2796
refl 2792
law 2798
subst 2795 2791 2765 2797 2799
addS 2765 0
law 2801
subst 2790 2792 2787 2800 2802
refl 2769
law 2804
subst 2789 2769 2787 2803 2805
= 913 198
refl 2731
law 2808
subst 2807 153 2765 2781 2809
subst 2761 2787 2769 2806 2810
subst 2761 2769 2766 2775 2811
subst 2761 2766 2757 2786 2812
mp 2760 2764 2813
mp 2744 2759 2814
+ 151 17
+ 2816 1
= 2817 2220
imp 2818 89
all 2819
imp 2820 89
= 2736 2816
imp 2822 89
all 2823
imp 2824 89
+ 2697 117
= 2750 2826
imp 2827 89
all 2828
imp 2829 89
+ 2826 1
= 2831 5
imp 2832 89
all 2833
imp 2834 89
imp 2835 2754
imp 2830 2836
+ 2716 51
+ 2838 1
= 2839 17
imp 2840 89
all 2841
imp 2842 89
= 2839 5
imp 2844 89
all 2845
imp 2846 89
imp 113 2847
imp 2843 2848
all 2849
+ 153 5
spec 130 2757 1130
spec 2850 2851 2852
spec 2837 2730 2853
= 152 151
imp 2855 89
all 2856
imp 2857 89
+ 2697 1
= 2859 2697
imp 2860 89
all 2861
imp 2862 89
+ 2697 5
= 2750 2864
imp 2865 89
all 2866
imp 2867 89
imp 234 2868
imp 2863 2869
+ 2716 1
= 2871 2716
imp 2872 89
all 2873
imp 2874 89
+ 2716 17
+ 2876 1
+ 2716 5
= 2877 2878
imp 2879 89
all 2880
imp 2881 89
imp 113 2882
imp 2875 2883
all 2884
* 524 369
+ 2886 1
= 2887 117
imp 2888 89
all 2889
imp 2890 89
+ 2886 17
+ 2892 1
= 2893 140
imp 2894 89
all 2895
imp 2896 89
imp 113 2897
imp 2891 2898
all 2899
all 2900
spec 149 153 1130
spec 2901 153 2902
spec 2885 51 2903
spec 2870 5 2904
spec 97 153 1130
mp 2858 2905 2906
mp 230 2907 1130
mp 2825 2854 2908
= 2851 2730
= 2816 1
imp 2911 2835
spec 115 2851 1130
spec 2912 2730 2913
+ 5 2765
= 1 2220
= 2220 1
+ 51 117
* 2918 5
+ 51 132
* 2920 17
= 2921 1
+ 2559 153
+ 2570 151
= 2924 1
+ 5 153
+ 17 151
= 2927 25
refl 2926
law 2929
subst 2928 153 2765 2781 2930
+ 1 151
= 2924 2932
spec 56 5 1130
refl 2923
law 2935
subst 2933 2559 5 2934 2936
subst 2925 2926 2915 2931 2937
* 2920 1
+ 55 2777
= 2939 2940
+ 51 5
* 2942 1
+ 55 59
= 2943 2944
all 2945
spec 80 51 1130
spec 2946 117 2947
spec 2941 5 2948
subst 2922 2923 2915 2938 2949
= 2220 1805
= 566 1
+ 117 51
+ 1 132
= 133 2954
spec 15 117 1130
spec 2955 51 2956
+ 132 51
= 1 2958
= 2958 1
+ 117 0
s 2961
+ 132 0
s 2963
= 2964 198
add0 117
law 2966
refl 2962
law 2968
subst 2965 2961 117 2967 2969
addS 117 0
law 2971
subst 2960 2962 288 2970 2972
refl 2953
law 2974
subst 2959 2953 288 2973 2975
subst 2952 2953 2918 2957 2976
refl 2730
law 2978
subst 2951 288 2918 2977 2979
subst 2917 2919 2915 2950 2980
subst 2916 2730 2915 2981 2979
+ 2765 5
spec 2773 5 2774
= 2816 42
refl 2851
law 2986
subst 2985 153 2765 2781 2987
subst 2911 2983 2915 2984 2988
subst 2911 2915 2730 2982 2989
mp 2910 2914 2990
mp 2821 2909 2991
mp 2740 2815 2992
mp 2696 2734 2993
= 1536 132
imp 2995 89
all 2996
imp 2997 89
= 2705 1939
imp 2999 89
all 3000
imp 3001 89
imp 126 3002
imp 2998 3003
= 1554 369
imp 3005 89
all 3006
imp 3007 89
= 1634 1950
imp 3009 89
all 3010
imp 3011 89
imp 113 3012
imp 3008 3013
all 3014
s 524
+ 3016 1
= 3017 117
imp 3018 89
all 3019
imp 3020 89
* 3016 17
+ 3022 1
= 3023 153
imp 3024 89
all 3025
imp 3026 89
imp 113 3027
imp 3021 3028
all 3029
all 3030
spec 162 288 1130
spec 3031 17 3032
spec 3015 5 3033
spec 3004 1 3034
mp 912 3035 1130
mp 113 3036 1130
mp 2225 2994 3037
intro 3038
intro 3039
intro 3040
gen 3041
gen 3042
gen 3043
gen 3044
mp 925 2692 3045
intro 3046
= 866 173
imp 3048 89
all 3049
imp 3050 89
s 173
+ 3052 1
= 3053 860
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 907 3063
all 3064
= 866 0
imp 3066 89
all 3067
imp 3068 89
= 221 860
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3069 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
ind 907
spec 3077 0 1130
mp 857 3081 1130
intro 3082
mp 3079 3080 3083
= 866 566
imp 3085 89
all 3086
imp 3087 89
s 566
+ 3089 1
= 3090 860
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 996 3100
spec 903 5 1130
spec 3101 1 3102
mp 885 3103 1130
mp 901 1130 3104
intro 3105
gen 3106
mp 906 1130 3107
intro 3108
dne 3109
intro 3110
gen 3111
mp 3065 3084 3112
mp 908 3047 3113
intro 3114
= 2155 173
imp 3116 89
all 3117
imp 3118 89
s 6
* 3120 3120
= 3053 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
spec 899 198 1130
* 3052 3052
= 7 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 2168 3135
imp 3136 89
= 8 1566
imp 3138 89
all 3139
imp 3140 89
= 860 1
imp 3141 3142
imp 2168 3143
spec 219 2171 1130
spec 3144 6 3145
= 891 5
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
= 8 288
imp 3152 89
all 3153
imp 3154 89
imp 3151 3155
spec 779 6 1130
spec 3156 2171 3157
mp 3058 3158 1130
mp 3119 3146 3159
mp 882 1130 1130
intro 3161
intro 3162
mp 884 1130 3163
intro 3164
dne 3165
mp 882 3160 3166
spec 873 198 1130
subst 3137 2171 6 3167 3168
mp 3128 3129 3169
intro 3170
mp 901 1130 3171
intro 3172
spec 899 1 1130
= 25 173
imp 3175 89
all 3176
imp 3177 89
imp 126 1582
imp 985 3179
= 1863 17
imp 3181 89
all 3182
imp 3183 89
imp 113 1912
imp 3184 3185
all 3186
spec 130 1598 1130
spec 3187 5 3188
spec 3180 6 3189
mp 878 3190 2547
spec 107 5 1130
mp 3178 3191 3192
mp 3051 1130 3193
mp 3057 3194 1130
intro 3195
mp 3060 3174 3196
intro 3197
mp 901 1130 3198
intro 3199
mp 3058 3173 3200
intro 3201
dne 3202
intro 3203
gen 3204
gen 3205
mp 904 3115 3206
intro 3207
spec 97 1598 1130
mp 870 1130 3209
spec 864 1 1130
mp 864 3210 3211
intro 3212
gen 3213
mp 874 3208 3214
intro 3215
s 1598
+ 1 1
+ 3217 3218
= 3219 2171
spec 862 3218 1130
+ 5 5
+ 858 3222
= 3223 1
+ 1 1598
+ 1 3225
+ 51 3226
= 1 860
* 221 221
* 2942 2942
= 3230 1
+ 221 3225
+ 2942 1
+ 51 8
= 3233 3234
all 3235
spec 23 51 1130
spec 3236 1 3237
spec 3235 3225 3238
* 51 221
* 1 221
+ 3240 3241
* 51 2942
* 5 2942
+ 3243 3244
= 3245 1
+ 221 3241
+ 2942 3244
= 3248 3233
= 3244 1
+ 52 1598
* 5 51
+ 3252 344
+ 1 344
= 3253 3254
spec 53 1 1130
refl 3251
law 3257
subst 3255 52 1 3256 3258
* 5 221
+ 3252 59
= 3260 3261
spec 74 1 1130
spec 73 51 3263
spec 3262 1 3264
subst 3250 3251 3225 3259 3265
refl 3247
law 3267
subst 3249 3241 3225 3266 3268
+ 1 3244
= 3245 3270
= 3243 1
+ 850 55
+ 850 2559
= 3274 1
+ 51 55
+ 51 2559
= 3277 221
refl 3276
law 3279
subst 3278 55 1 2620 3280
+ 1 2559
= 3274 3282
spec 56 51 1130
refl 3273
law 3285
subst 3283 850 51 3284 3286
subst 3275 3276 221 3281 3287
= 3240 3273
* 51 8
+ 2559 55
= 3290 3291
all 3292
spec 74 51 1130
spec 3293 51 3294
spec 3289 1 3295
subst 3272 3273 221 3288 3296
refl 3242
law 3298
subst 3271 3240 221 3297 3299
subst 3246 3247 3232 3269 3300
spec 2946 1 2947
spec 2945 221 3302
subst 3231 3242 3232 3301 3303
subst 3231 3232 3227 3239 3304
* 221 198
* 2942 6
= 3307 2943
refl 3306
law 3309
subst 3308 198 221 2627 3310
* 1 6
= 860 3312
refl 2171
law 3314
subst 3313 198 221 2627 3315
subst 3142 3306 3229 3311 3316
subst 3142 3229 3227 3305 3317
subst 3228 2171 3227 3318 3315
+ 51 1598
+ 3320 3218
+ 51 344
+ 3322 3222
= 3323 1
+ 1598 3218
+ 51 3325
+ 344 3222
+ 51 3327
= 3328 221
= 3327 1
+ 1598 1
+ 1 3331
+ 344 5
+ 5 3333
= 3334 8
= 866 3254
spec 15 1598 1130
spec 3336 1 3337
refl 3332
law 3339
subst 3335 3331 3225 3338 3340
+ 344 8
+ 5 866
= 3342 3343
+ 980 8
+ 5 981
= 3345 3346
all 3347
spec 34 1598 1130
spec 3348 1 3349
spec 3344 1 3350
subst 3330 3332 3226 3341 3351
refl 3326
law 3353
subst 3329 3325 3226 3352 3354
+ 3322 1
+ 51 866
= 3356 3357
spec 3236 1598 3237
spec 3358 3218 3359
subst 3324 3326 3227 3355 3360
+ 1 3222
= 3223 3362
= 858 1
+ 1598 51
spec 3336 51 3337
+ 344 51
= 1 3367
= 3367 1
+ 1598 0
s 3370
+ 344 0
s 3372
= 3373 198
add0 1598
law 3375
refl 3371
law 3377
subst 3374 3370 1598 3376 3378
addS 1598 0
law 3380
subst 3369 3371 3217 3379 3381
refl 3365
law 3383
subst 3368 3365 3217 3382 3384
subst 3364 3365 3320 3366 3385
refl 3219
law 3387
subst 3363 3217 3320 3386 3388
subst 3224 3321 3227 3361 3389
subst 3224 3227 2171 3319 3390
mp 3220 3221 3391
intro 3392
gen 3393
mp 865 3216 3394
intro 3395
+ 844 0
= 3397 0
spec 847 0 1130
= 3397 1
+ 0 0
add0 0
law 3402
= 3397 2603
mul0 0
law 3405
refl 3397
law 3407
subst 3404 844 0 3406 3408
subst 3400 3401 0 3403 3409
mp 3398 3399 3410
intro 3411
mp 849 1130 3412
+ 51 0
= 3414 850
spec 852 0 1130
= 3414 1
= 1 850
refl 850
law 3419
subst 3418 850 51 3284 3420
add0 51
law 3422
subst 3417 51 850 3421 3423
mp 3415 3416 3424
intro 3425
mp 854 3413 3426
intro 3427
mp 857 3396 3428
intro 3429
= 17 51
imp 3431 89
imp 1837 829
imp 3432 3433
imp 771 3434
spec 833 5 1130
spec 3435 1 3436
mp 767 3437 1130
= 51 5
imp 733 1783
spec 194 51 1130
spec 3440 5 3441
mp 838 3442 1130
subst 1018 5 51 1130 2271
mp 3439 3443 3444
intro 3445
mp 819 3438 3446
spec 1838 1 1839
mp 191 3448 1130
mp 192 3447 3449
intro 3450
intro 3451
intro 3452
gen 3453
gen 3454
mp 843 3430 3455
intro 3456
mp 825 1130 1130
intro 3458
intro 3459
mp 827 1130 3460
intro 3461
dne 3462
spec 824 5 3463
mp 767 3464 1130
mp 819 3465 1130
mp 109 1130 3466
intro 3467
intro 3468
intro 3469
intro 3470
gen 3471
gen 3472
mp 834 3457 3473
intro 3474
imp 786 89
= 1 792
imp 3477 89
= 723 117
imp 3479 89
all 3480
imp 3481 89
imp 767 727
imp 802 3483
all 3484
spec 775 722 1130
spec 3485 1 3486
spec 3484 17 3487
* 722 6
= 3489 1
spec 725 6 1130
* 722 173
= 3492 1
s 792
+ 804 1
= 3495 5
imp 3496 89
all 3497
imp 3498 89
= 8 804
imp 3500 89
all 3501
imp 3502 89
spec 219 1 1130
spec 218 3494 3504
spec 257 1 1130
spec 256 3494 3506
mp 809 3507 1130
mp 3503 3505 3508
= 792 1
imp 3510 89
+ 782 1
= 3512 5
imp 3513 89
all 3514
imp 3515 89
* 722 117
+ 3517 51
+ 3518 1
= 3519 5
imp 3520 89
all 3521
imp 3522 89
= 782 1
imp 3524 89
s 3518
+ 3526 1
= 3527 5
imp 3528 89
all 3529
imp 3530 89
imp 3525 3531
imp 3523 3532
spec 215 792 1130
spec 3533 1 3534
spec 778 792 2148
mp 3476 3536 1130
mp 3516 3535 3537
= 1 782
refl 792
law 3540
subst 3539 792 1 1130 3541
mp 3477 1130 3542
intro 3543
mp 3511 3538 3544
mp 3499 3509 3545
subst 822 1 3494 3546 1843
+ 51 3222
+ 51 3548
= 1 804
= 804 1
+ 3548 51
+ 17 17
+ 51 3553
+ 3554 51
= 3555 1
+ 3222 51
+ 51 3557
+ 3553 51
+ 51 3559
= 3560 221
= 3559 1
+ 5 2942
+ 17 221
+ 51 25
= 3564 3565
+ 117 8
+ 5 118
= 3567 3568
all 3569
spec 34 5 1130
spec 3570 51 3571
spec 3566 5 3572
+ 5 2600
+ 17 51
+ 17 3575
= 3576 25
= 25 42
spec 15 5 1130
spec 3578 51 3579
refl 3574
law 3581
subst 3577 2600 2942 3580 3582
+ 3553 1
+ 17 25
= 3584 3585
= 164 3567
all 3587
spec 23 5 1130
spec 3588 5 3589
spec 3586 51 3590
subst 3562 3574 3563 3583 3591
subst 3562 3563 3548 3573 3592
refl 3558
law 3594
subst 3561 3557 3548 3593 3595
+ 3554 1
+ 51 3584
= 3597 3598
spec 3236 3222 3237
spec 3599 51 3600
subst 3556 3558 3549 3596 3601
s 3548
= 1 3555
+ 3548 0
s 3605
+ 3554 0
s 3607
= 3608 198
add0 3548
law 3610
refl 3606
law 3612
subst 3609 3605 3548 3611 3613
addS 3548 0
law 3615
subst 3556 3606 3603 3614 3616
refl 3552
law 3618
subst 3604 3552 3603 3617 3619
= 804 198
= 782 2597
= 781 1
+ 51 51
* 3624 5
* 3624 17
= 3626 1
+ 2559 2559
+ 2570 2570
= 3629 1
+ 5 2559
+ 17 2570
= 3632 25
refl 3631
law 3634
subst 3633 2559 5 2934 3635
+ 1 2570
= 3629 3637
refl 3628
law 3639
subst 3638 2559 5 2934 3640
subst 3630 3631 3222 3636 3641
* 3624 1
+ 55 55
= 3643 3644
spec 2946 51 2947
spec 3645 5 3646
subst 3627 3628 3222 3642 3647
= 781 1805
= 1 3624
= 3624 1
s 3414
= 3652 198
refl 3652
law 3654
subst 3653 3414 51 3423 3655
addS 51 0
law 3657
subst 3651 3652 722 3656 3658
refl 3624
law 3660
subst 3650 3624 722 3659 3661
refl 791
law 3663
subst 3649 722 3624 3662 3664
subst 3623 3625 3222 3648 3665
subst 3622 791 3222 3666 3541
subst 3524 3557 3548 3593 3667
refl 3494
law 3669
subst 3621 792 3548 3668 3670
subst 3551 3603 3552 3620 3671
subst 3551 3552 3549 3602 3672
subst 3550 3494 3549 3673 3670
* 3624 2942
+ 51 17
* 3624 3676
= 3677 1
+ 2942 2942
+ 3676 3676
= 3680 1
+ 51 3563
+ 17 3676
+ 51 3683
= 3684 221
refl 3682
law 3686
subst 3685 3563 3548 3573 3687
+ 3676 1
= 3689 3565
spec 3236 5 3237
spec 3690 2942 3691
subst 3681 3682 3549 3688 3692
+ 3243 3243
* 51 3676
+ 3695 3695
= 3696 1
+ 2942 3243
+ 3676 3695
= 3699 3689
= 3695 1
+ 850 2570
= 3702 1
+ 51 2570
= 3704 221
refl 3277
law 3706
subst 3705 2559 5 2934 3707
= 3702 3637
refl 3274
law 3710
subst 3709 850 51 3284 3711
subst 3703 3277 2942 3708 3712
spec 3289 5 3295
subst 3701 3274 2942 3713 3714
refl 3698
law 3716
subst 3700 3243 2942 3715 3717
+ 1 3695
= 3696 3719
refl 3694
law 3721
subst 3720 3243 2942 3715 3722
subst 3697 3698 3679 3718 3723
spec 3645 2942 3646
subst 3678 3694 3679 3724 3725
subst 3678 3679 3549 3693 3726
* 3624 6
* 3624 173
= 3729 3643
= 173 1
= 1 3575
= 3575 1
+ 17 0
s 3734
= 3735 198
add0 5
law 3737
refl 2606
law 3739
subst 3736 2605 5 3738 3740
addS 5 0
law 3742
subst 3733 2606 6 3741 3743
refl 2600
law 3745
subst 3732 2600 6 3744 3746
subst 3731 2600 2942 3580 3747
refl 3728
law 3749
subst 3730 6 2942 3748 3750
* 1 173
= 3492 3752
refl 3489
law 3754
subst 3753 722 3624 3662 3755
subst 3493 3728 3675 3751 3756
subst 3493 3675 3549 3727 3757
subst 3493 3549 3494 3674 3758
subst 3493 3494 1 3547 3759
mp 3490 3491 3760
intro 3761
mp 727 3488 3762
mp 421 3763 1130
mp 3482 1130 3764
intro 3765
mp 787 1130 3766
intro 3767
subst 822 1 792 1130 1843
subst 1197 792 1 3769 1130
mp 787 1130 3770
intro 3771
mp 3478 3768 3772
intro 3773
dne 3774
mp 787 1130 3775
intro 3776
= 7 3518
imp 3778 89
all 3779
imp 3780 89
imp 3781 1197
imp 733 3782
spec 3783 1 1130
mp 733 3784 1130
mp 786 3785 1130
mp 787 1130 3786
intro 3787
mp 3476 3777 3788
intro 3789
dne 3790
intro 3791
intro 3792
gen 3793
intro 3794
intro 3795
intro 3796
gen 3797
gen 3798
mp 817 3475 3799
intro 3800
imp 209 89
spec 564 1 1130
spec 563 5 3803
mp 3802 3804 1130
mp 191 1130 3805
intro 3806
dne 3807
intro 3808
gen 3809
gen 3810
mp 780 3801 3811
intro 3812
= 2777 17
imp 3814 89
all 3815
imp 3816 89
* 369 1
= 3818 117
imp 3819 89
all 3820
imp 3821 89
* 132 59
= 3823 17
spec 3820 59 1130
* 369 69
= 3826 1
* 1939 1
* 1963 5
= 3829 1
= 3829 64
refl 3828
law 3832
subst 3831 1939 117 1130 3833
subst 3830 243 17 1130 3834
= 1 3829
* 1963 1
* 369 70
= 3837 3838
* 517 5
* 3840 1
* 517 59
= 3841 3842
all 3843
spec 86 132 1130
spec 3844 5 3845
spec 3839 1 3846
subst 3836 3828 3823 3847 3833
subst 3827 3828 17 3835 3848
mp 3824 3825 3849
intro 3850
mp 3822 1130 3851
intro 3852
gen 3853
mp 246 1130 3854
intro 3855
dne 3856
mp 3817 1130 3857
intro 3858
gen 3859
mp 246 1130 3860
intro 3861
dne 3862
intro 3863
intro 3864
gen 3865
gen 3866
gen 3867
mp 776 3813 3868
intro 3869
spec 97 722 1130
mp 748 1130 3871
mp 727 1130 1130
spec 186 1 1130
= 174 722
imp 3875 89
all 3876
imp 3877 89
imp 733 191
imp 3878 3879
spec 2585 722 2587
spec 3880 1 3881
mp 752 3882 1130
mp 733 3883 1130
mp 185 3874 3884
intro 3885
dne 3886
intro 3887
intro 3888
gen 3889
mp 755 3873 3890
intro 3891
mp 758 3872 3892
intro 3893
intro 3894
gen 3895
mp 763 3870 3896
intro 3897
= 8 722
imp 3899 89
all 3900
imp 3901 89
spec 218 722 3504
spec 256 722 3506
mp 738 3904 1130
mp 3902 3903 3905
mp 733 3906 1130
subst 822 1 722 3907 1843
subst 787 722 1 3908 1130
intro 3909
intro 3910
gen 3911
intro 3912
gen 3913
mp 744 3898 3914
intro 3915
imp 368 273
imp 234 3917
all 3918
+ 369 17
+ 3920 1
= 3921 5
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 234 3929
imp 3930 89
imp 3931 89
all 3932
+ 517 117
+ 3934 1
= 3935 5
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 276 3940
imp 3941 89
imp 3942 89
imp 234 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
spec 286 118 1130
spec 3948 5 3949
* 568 5
s 3951
= 567 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 132
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
= 174 524
imp 3966 89
all 3967
imp 3968 89
* 173 695
s 3970
= 7 3971
imp 3972 89
all 3973
imp 3974 89
v n9
* 1 3971
+ 3977 5
= 3976 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3975 3983
imp 3984 89
imp 3985 330
imp 3969 3986
all 3987
all 3988
imp 3989 89
imp 3965 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 704 655
imp 688 3999
all 4000
all 4001
imp 4002 89
all 4003
= 8 369
imp 4005 89
all 4006
imp 4007 89
imp 4008 273
imp 234 4009
all 4010
= 2068 5
imp 4012 89
all 4013
imp 4014 89
imp 3985 655
imp 3969 4016
all 4017
all 4018
imp 4019 89
all 4020
imp 4021 89
imp 4015 4022
imp 4011 4023
imp 234 4024
+ 524 1
= 4026 5
imp 4027 89
all 4028
imp 4029 89
* 173 3976
s 4031
= 7 4032
imp 4033 89
all 4034
imp 4035 89
v n10
* 1 4032
+ 4038 5
= 4037 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4036 4044
imp 4045 89
imp 4046 655
imp 516 4047
all 4048
all 4049
imp 4050 89
all 4051
imp 4052 89
imp 4030 4053
imp 276 4054
imp 234 4055
all 4056
+ 695 1
= 4058 5
imp 4059 89
all 4060
imp 4061 89
v n11
= 4063 526
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 523 4068
imp 4069 89
imp 4070 655
imp 516 4071
all 4072
all 4073
imp 4074 89
all 4075
imp 4076 89
imp 4062 4077
imp 276 4078
imp 234 4079
all 4080
all 4081
spec 668 132 1130
spec 4082 117 4083
spec 4057 17 4084
spec 4025 1 4085
mp 234 4086 1130
mp 3919 4087 1130
= 1958 3920
imp 4089 89
all 4090
imp 4091 89
= 2068 3934
imp 4093 89
all 4094
imp 4095 89
imp 3939 4015
imp 4096 4097
= 4026 17
imp 4099 89
all 4100
imp 4101 89
imp 113 4030
imp 4102 4103
all 4104
+ 132 5
spec 130 132 1130
spec 4105 4106 4107
spec 4098 1 4108
= 4106 4106
spec 4090 5 1130
refl 4106
law 4112
mp 4110 4111 4113
intro 4114
mp 4092 4109 4115
mp 3925 4116 1130
mp 2366 4088 4117
* 1553 5
s 4119
= 1536 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 369
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
= 174 695
imp 4134 89
all 4135
imp 4136 89
imp 4046 330
imp 4137 4138
all 4139
all 4140
imp 4141 89
imp 4133 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
s 2700
= 567 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 132
= 5 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
= 7 386
imp 4165 89
all 4166
imp 4167 89
* 1 386
+ 4169 5
= 132 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
= 117 4170
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4168 4182
imp 4183 89
imp 4177 4184
imp 3969 4185
all 4186
all 4187
imp 4188 89
imp 4164 4189
imp 4190 89
imp 4191 89
all 4192
imp 4008 421
imp 234 4194
all 4195
= 8 517
imp 4197 89
all 4198
imp 4199 89
imp 4200 502
imp 234 4201
all 4202
* 1553 132
s 4204
= 174 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 17
= 5 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
= 369 526
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 523 4223
imp 4224 89
imp 4225 540
imp 4137 4226
all 4227
all 4228
imp 4229 89
imp 4218 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 269 4235
imp 4203 4236
imp 498 4237
imp 269 373
imp 234 4239
all 4240
= 174 389
imp 4242 89
all 4243
imp 4244 89
+ 1155 17
= 5 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
= 517 697
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 694 4258
imp 4259 89
= 117 697
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 694 4265
imp 4266 89
imp 4260 4267
imp 516 4268
all 4269
all 4270
imp 4271 89
imp 4253 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 368 4277
imp 4241 4278
imp 364 4279
all 4280
spec 556 1 1130
spec 555 5 4282
spec 4281 117 4283
spec 4238 17 4284
mp 230 4285 1130
mp 4196 4286 1130
= 3935 17
imp 4288 89
all 4289
imp 4290 89
= 118 3934
imp 4292 89
all 4293
imp 4294 89
+ 524 132
= 133 4296
imp 4297 89
all 4298
imp 4299 89
+ 4296 1
= 4301 5
imp 4302 89
all 4303
imp 4304 89
imp 4305 640
imp 4300 4306
spec 2369 3920 2370
spec 4307 5 4308
+ 17 369
= 4310 3920
spec 4293 369 1130
+ 1 117
= 118 4313
spec 15 17 1130
spec 4314 369 4315
mp 4311 4312 4316
intro 4317
mp 4295 4309 4318
mp 4291 4319 1130
mp 122 4287 4320
* 3016 5
s 4322
= 1554 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 517
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
= 174 3976
imp 4337 89
all 4338
imp 4339 89
* 173 4037
s 4341
= 7 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 5
= 4063 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 330
imp 4340 4356
all 4357
all 4358
imp 4359 89
imp 4336 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
spec 4366 1 1130
imp 3985 4184
imp 3969 4370
all 4371
all 4372
imp 4373 89
imp 4164 4374
imp 4375 89
spec 4145 17 1130
mp 4164 1130 1130
= 670 695
imp 4379 89
all 4380
imp 4381 89
* 288 517
s 4383
= 7 4384
imp 4385 89
all 4386
imp 4387 89
* 1 4384
+ 4389 5
= 369 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4388 4395
imp 4396 89
= 132 4390
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4388 4402
imp 4403 89
imp 4397 4404
imp 4382 4405
= 369 697
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 694 4411
imp 4412 89
imp 4260 4413
imp 4340 4414
all 4415
spec 4416 5 1130
spec 4406 1 4417
mp 3969 4418 1130
* 288 3976
s 4420
= 7 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 5
= 4037 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
imp 4434 4397
imp 4382 4435
imp 4355 4260
imp 4340 4437
all 4438
spec 4439 5 1130
spec 4436 1 4440
mp 3969 4441 1130
mp 3985 4442 1130
mp 4177 4419 4443
intro 4444
intro 4445
gen 4446
gen 4447
mp 4373 4378 4448
intro 4449
mp 4376 4377 4450
intro 4451
mp 4147 4369 4452
intro 4453
intro 4454
mp 4188 1130 1130
intro 4456
intro 4457
mp 4190 1130 4458
intro 4459
dne 4460
mp 4188 4455 4461
intro 4462
intro 4378
intro 4464
mp 4190 1130 4465
intro 4466
dne 4467
mp 4164 4463 4468
intro 4469
mp 4191 4470 1130
mp 4368 1130 4471
intro 4472
gen 4473
mp 4193 4321 4474
intro 4475
dne 4476
mp 4150 1130 4477
intro 4478
gen 4479
mp 4004 4118 4480
intro 4481
dne 4482
intro 4483
mp 3925 1130 1130
intro 4485
intro 4486
mp 3927 1130 4487
intro 4488
dne 4489
mp 3925 4484 4490
intro 4491
mp 3919 1130 1130
intro 4493
intro 4494
mp 3927 1130 4495
intro 4496
dne 4497
mp 3919 4492 4498
intro 4499
mp 3928 1130 1130
intro 4501
intro 4502
mp 3930 1130 4503
intro 4504
dne 4505
mp 3928 4500 4506
intro 4507
mp 234 1130 1130
intro 4509
intro 4510
mp 3930 1130 4511
intro 4512
dne 4513
mp 234 4508 4514
intro 4515
mp 3931 4516 1130
mp 3998 1130 4517
intro 4518
gen 4519
mp 3933 3950 4520
intro 4521
dne 4522
gen 4523
gen 4524
gen 4525
gen 4526
mp 721 3916 4527
intro 4528
= 174 132
imp 4530 89
all 4531
imp 4532 89
imp 704 4184
imp 4533 4534
all 4535
all 4536
imp 4537 89
all 4538
imp 4539 89
imp 269 4540
all 4541
spec 4541 5 1130
mp 1934 4543 1984
intro 4544
= 174 566
imp 4546 89
all 4547
imp 4548 89
imp 4549 4534
all 4550
all 4551
imp 4552 89
all 4553
imp 4554 89
imp 428 4555
imp 4541 4556
all 4557
= 2 17
imp 4559 89
all 4560
imp 4561 89
= 174 0
imp 4563 89
all 4564
imp 4565 89
imp 4566 656
all 4567
all 4568
imp 4569 89
all 4570
imp 4571 89
imp 4562 4572
ind 4541
= 517 4170
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4168 4579
imp 4580 89
= 0 323
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 312 4586
imp 4587 89
imp 4581 4588
imp 4566 4589
all 4590
all 4591
spec 4570 0 1130
= 670 0
imp 4594 89
all 4595
imp 4596 89
imp 102 1513
imp 4597 4598
spec 1733 0 1734
spec 4599 5 4600
mp 4566 4601 1130
spec 102 5 1130
mp 4562 4602 4603
mp 2497 2498 4604
intro 4605
dne 4606
intro 4607
intro 4608
gen 4609
gen 4610
mp 4592 4593 4611
intro 4612
intro 4613
mp 4573 4574 4614
mp 269 1130 1130
= 174 568
imp 4617 89
all 4618
imp 4619 89
imp 3985 540
imp 4620 4621
all 4622
all 4623
imp 4624 89
all 4625
imp 4626 89
= 524 4390
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4388 4632
imp 4633 89
imp 4634 89
all 4635
imp 704 89
all 4637
imp 4638 89
= 3976 323
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 312 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
all 4649
spec 340 369 1130
spec 4650 132 4651
spec 4639 5 4652
= 174 1553
imp 4654 89
all 4655
imp 4656 89
imp 4046 4267
imp 4657 4658
all 4659
all 4660
imp 4661 89
all 4662
imp 4663 89
* 566 369
s 4665
= 174 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 17
= 5 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 4413 4267
imp 688 4680
all 4681
all 4682
imp 4683 89
imp 4679 4684
imp 4685 89
imp 4686 89
all 4687
= 221 369
imp 4689 89
all 4690
imp 4691 89
= 59 517
imp 4693 89
all 4694
imp 4695 89
imp 4008 4696
imp 234 4697
all 4698
* 568 517
s 4700
= 174 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 17
= 5 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
= 517 3978
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 3975 4719
imp 4720 89
= 117 3978
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 3975 4726
imp 4727 89
imp 4721 4728
imp 3969 4729
all 4730
all 4731
imp 4732 89
imp 4714 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4008 4738
imp 4699 4739
imp 4692 4740
= 221 517
imp 4742 89
all 4743
imp 4744 89
= 59 524
imp 4746 89
all 4747
imp 4748 89
imp 269 4749
imp 234 4750
all 4751
* 288 524
s 4753
= 174 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 17
= 5 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 524 4039
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4036 4772
imp 4773 89
= 117 4039
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4036 4779
imp 4780 89
imp 4774 4781
imp 516 4782
all 4783
all 4784
imp 4785 89
imp 4767 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4200 4791
imp 4752 4792
imp 4745 4793
all 4794
= 695 526
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 523 4800
imp 4801 89
imp 4802 540
imp 516 4803
all 4804
all 4805
imp 4806 89
imp 512 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 269 4812
imp 505 4813
imp 498 4814
all 4815
all 4816
spec 556 5 1130
spec 4817 117 4818
spec 4795 17 4819
spec 4741 1 4820
mp 364 4821 1130
= 8 524
imp 4823 89
all 4824
imp 4825 89
imp 4826 4696
imp 234 4827
spec 4828 1 1130
mp 234 4829 1130
= 133 517
imp 4831 89
all 4832
imp 4833 89
= 25 369
imp 4835 89
all 4836
imp 4837 89
imp 2366 113
imp 4838 4839
spec 130 1 1130
spec 129 117 4841
spec 4840 369 4842
mp 368 4843 1130
mp 4834 4844 1130
mp 4200 4830 4845
intro 4846
intro 4847
gen 4848
mp 376 4822 4849
= 4026 132
imp 4851 89
all 4852
imp 4853 89
= 25 695
imp 4855 89
all 4856
imp 4857 89
imp 4062 113
imp 4858 4859
spec 129 517 4841
spec 4860 117 4861
* 566 524
s 4863
= 7 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 5
= 695 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
= 8 695
imp 4878 89
all 4879
imp 4880 89
imp 4877 4881
= 8 3976
imp 4883 89
all 4884
imp 4885 89
imp 3985 4886
all 4887
= 4037 323
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 312 4893
imp 4894 89
= 8 4037
imp 4896 89
all 4897
imp 4898 89
imp 4895 4899
all 4900
all 4901
spec 561 517 1130
spec 4902 369 4903
spec 4888 17 4904
spec 4882 1 4905
mp 4634 4906 1130
mp 4826 4862 4907
mp 4854 4908 1130
mp 368 4850 4909
= 174 3016
imp 4911 89
all 4912
imp 4913 89
imp 4355 4728
imp 4914 4915
all 4916
all 4917
imp 4918 89
all 4919
imp 4920 89
spec 4919 1 1130
= 5 369
imp 4923 89
= 670 524
imp 4925 89
all 4926
imp 4927 89
* 288 695
s 4929
= 7 4930
imp 4931 89
all 4932
imp 4933 89
* 1 4930
+ 4935 5
= 517 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4934 4941
imp 4942 89
= 132 4936
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4934 4948
imp 4949 89
imp 4943 4950
imp 4928 4951
= 369 4039
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4036 4957
imp 4958 89
imp 4774 4959
imp 4137 4960
all 4961
spec 4962 5 1130
spec 4952 1 4963
mp 688 4964 1130
* 288 4037
s 4966
= 7 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 5
= 4063 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 4943
imp 4928 4981
* 173 4063
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
v n12
* 1 4984
+ 4990 5
= 4989 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4988 4996
imp 4997 89
imp 4998 4774
imp 4137 4999
all 5000
spec 5001 5 1130
spec 4982 1 5002
mp 688 5003 1130
mp 4046 5004 1130
mp 4413 4965 5005
intro 5006
= 25 517
imp 5008 89
all 5009
imp 5010 89
imp 1837 1513
imp 126 5012
spec 215 5 1130
spec 5013 369 5014
imp 1740 126
spec 257 5 1130
spec 5016 369 5017
mp 4657 5018 1130
mp 5011 5015 5019
mp 4924 5020 1130
mp 688 5007 5021
mp 4267 1130 5022
intro 5023
* 6 695
s 5025
= 174 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 17
= 132 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
subst 1018 5 369 1130 2271
* 1553 3976
s 5041
= 7 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 5
= 4037 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
* 3016 695
s 5056
= 7 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 5
= 132 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
= 567 5042
imp 5071 89
all 5072
imp 5073 89
+ 5047 132
= 4037 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
* 3016 4037
s 5083
= 1536 5084
imp 5085 89
all 5086
imp 5087 89
* 1 5084
+ 5089 369
= 4063 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
= 7 5084
imp 5098 89
all 5099
imp 5100 89
+ 5089 5
= 4063 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
= 132 1
imp 5109 5110
imp 5097 5111
s 695
* 5113 4063
s 5114
= 174 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 17
= 4989 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
= 7 5115
imp 5129 89
all 5130
imp 5131 89
+ 5120 5
= 4989 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 109
imp 5128 5141
all 5142
* 288 4989
s 5144
= 174 5145
imp 5146 89
all 5147
imp 5148 89
v n13
* 1 5145
+ 5151 17
= 5150 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5149 5157
imp 5158 89
= 7 5145
imp 5160 89
all 5161
imp 5162 89
+ 5151 5
= 5150 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 109
imp 5159 5172
all 5173
all 5174
v n14
= 5176 467
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 465 5181
imp 5182 89
= 5176 622
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 621 5188
imp 5189 89
imp 5190 109
imp 5183 5191
all 5192
all 5193
all 5194
spec 635 3976 1130
spec 5195 695 5196
spec 5175 369 5197
spec 5143 117 5198
spec 5112 1 5199
mp 5082 5200 1130
mp 5055 5201 1130
subst 5070 117 1 5202 1130
intro 5203
* 6 4037
s 5205
= 174 5206
imp 5207 89
all 5208
imp 5209 89
* 1 5206
+ 5211 17
= 4063 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5210 5217
imp 5218 89
= 1 517
refl 369
law 5221
subst 5220 369 5 5040 5222
subst 5219 5 369 5223 1130
mp 5055 5204 5224
subst 5039 369 5 5040 5225
mp 4267 1130 5226
intro 5227
mp 4924 5024 5228
intro 5229
dne 5230
intro 5231
intro 5232
gen 5233
gen 5234
mp 4661 4922 5235
intro 5236
intro 5237
mp 4683 1130 1130
intro 5239
intro 5240
mp 4685 1130 5241
intro 5242
dne 5243
mp 4683 5238 5244
intro 5245
mp 4679 1130 1130
intro 5247
intro 5248
mp 4685 1130 5249
intro 5250
dne 5251
mp 4679 5246 5252
intro 5253
mp 4686 5254 1130
mp 4921 1130 5255
intro 5256
gen 5257
mp 4688 4910 5258
intro 5259
dne 5260
mp 4664 1130 5261
intro 5262
gen 5263
mp 4636 4653 5264
intro 5265
dne 5266
mp 4627 1130 5267
intro 5268
gen 5269
mp 4539 4616 5270
intro 5271
dne 5272
intro 5273
imp 191 113
imp 3178 5275
spec 129 198 4841
spec 5276 17 5277
spec 107 1 1130
mp 107 5278 5279
mp 428 5280 1130
mp 269 5274 5281
intro 5282
intro 5283
gen 5284
mp 4558 4615 5285
mp 4542 4545 5286
intro 5287
intro 5288
intro 5289
gen 5290
gen 5291
gen 5292
gen 5293
mp 669 4529 5294
intro 5295
+ 475 5
= 5297 369
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 621 5302
imp 5303 89
+ 475 17
= 5305 369
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 465 5310
imp 5311 89
= 670 4666
imp 5313 89
all 5314
imp 5315 89
* 4666 1
+ 5317 117
= 5318 517
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
= 7 4666
imp 5326 89
all 5327
imp 5328 89
+ 5317 5
= 5330 517
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 1836
imp 5325 5338
* 4701 1
+ 5340 17
= 5341 524
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 4705 5346
imp 5347 89
= 7 4701
imp 5349 89
all 5350
imp 5351 89
+ 5340 5
= 5353 524
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 109
imp 5348 5361
all 5362
= 592 695
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 591 5368
imp 5369 89
= 294 695
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 292 5375
imp 5376 89
imp 5377 109
imp 5370 5378
all 5379
all 5380
spec 611 132 1130
spec 5381 307 5382
spec 5363 5 5383
spec 5339 1 5384
+ 4671 5
= 517 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5329 5391
imp 5392 89
imp 5393 5337
* 519 1
+ 5395 5
= 5396 524
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 523 5401
imp 5402 89
imp 533 5403
all 5404
= 695 323
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 312 5410
imp 5411 89
= 314 695
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 312 5417
imp 5418 89
imp 5412 5419
all 5420
all 5421
spec 616 132 1130
spec 5422 117 5423
spec 5405 17 5424
spec 5394 5 5425
mp 474 5426 1130
mp 5312 5385 5427
spec 5394 1 5425
mp 629 5429 1130
mp 5304 5428 5430
intro 5431
intro 5432
gen 5433
gen 5434
gen 5435
gen 5436
gen 5437
mp 636 5296 5438
intro 5439
mp 312 1130 1130
intro 5441
intro 5442
mp 329 1130 5443
intro 5444
dne 5445
mp 312 1130 5446
mp 327 1130 1130
intro 5448
intro 5449
mp 329 1130 5450
intro 5451
dne 5452
spec 5307 1 1130
* 433 5
+ 5455 17
= 5456 1
= 1 369
refl 132
law 5459
subst 5458 132 323 1130 5460
= 5456 42
= 475 466
spec 66 308 1130
spec 5463 1 5464
refl 314
law 5466
subst 5462 313 322 5465 5467
subst 5457 323 132 5461 5468
mp 315 5454 5469
intro 5470
mp 5309 1130 5471
intro 5472
gen 5473
mp 326 5453 5474
intro 5475
dne 5476
mp 318 5447 5477
intro 5478
intro 5479
gen 5480
gen 5481
gen 5482
gen 5483
mp 617 5440 5484
intro 5485
imp 578 89
all 5487
= 117 17
+ 573 17
= 574 5490
= 2954 4313
= 132 117
imp 5492 5493
+ 1 369
= 5495 13
= 369 5
imp 5496 5497
all 5498
spec 46 117 1130
spec 5499 17 5500
spec 5494 573 5501
+ 1620 132
= 5503 1
= 517 1
* 568 1
+ 5506 117
+ 1620 117
= 5507 5508
imp 269 1836
imp 126 5510
spec 219 5 1130
spec 5511 1 5512
= 670 568
imp 5514 89
all 5515
imp 5516 89
= 567 1553
imp 5518 89
all 5519
imp 5520 89
+ 3951 117
= 5522 517
+ 5506 132
= 5524 517
imp 5525 209
imp 5523 5526
imp 5521 5527
= 1536 3016
imp 5529 89
all 5530
imp 5531 89
+ 4119 132
= 5533 524
* 1553 1
+ 5535 369
= 5536 524
imp 5537 209
imp 5534 5538
imp 5532 5539
all 5540
= 1554 5113
imp 5542 89
all 5543
imp 5544 89
+ 4322 369
= 5546 695
* 3016 1
+ 5548 17
= 5549 695
imp 5550 209
imp 5547 5551
imp 5545 5552
all 5553
all 5554
s 3976
= 567 5556
imp 5557 89
all 5558
imp 5559 89
* 5113 5
+ 5561 117
= 5562 3976
* 5113 1
+ 5564 17
= 5565 3976
imp 5566 209
imp 5563 5567
imp 5560 5568
all 5569
all 5570
all 5571
= 574 4037
= 577 4037
imp 5574 209
imp 5573 5575
imp 572 5576
all 5577
all 5578
all 5579
all 5580
spec 586 369 1130
spec 5581 132 5582
spec 5572 17 5583
spec 5555 117 5584
spec 5541 1 5585
spec 5528 5 5586
mp 5517 5587 1130
mp 578 5588 1130
mp 575 5589 1130
mp 113 5513 5590
= 1536 1553
imp 5592 89
all 5593
imp 5594 89
= 5503 517
= 5507 517
imp 5597 269
imp 5596 5598
imp 5595 5599
= 1554 3016
imp 5601 89
all 5602
imp 5603 89
+ 4119 369
= 5605 524
+ 5535 132
= 5607 524
imp 5608 209
imp 5606 5609
imp 5604 5610
all 5611
= 3017 5113
imp 5613 89
all 5614
imp 5615 89
+ 4322 517
= 5617 695
imp 5618 5551
imp 5616 5619
all 5620
all 5621
spec 5572 117 5583
spec 5622 17 5623
spec 5612 5 5624
spec 5600 1 5625
mp 572 5626 1130
mp 575 5627 1130
mp 578 5628 1130
mp 209 5591 5629
subst 1018 5 1 5630 2271
subst 822 1 5 5631 1843
refl 5490
law 5633
subst 5509 5 1 5632 5634
= 1 5522
refl 577
law 5637
subst 5636 577 369 1130 5638
subst 5505 577 5490 5635 5639
subst 5504 369 5490 5640 1130
mp 5491 5502 5641
mp 5489 1130 5642
intro 5643
gen 5644
mp 5488 1130 5645
intro 5646
dne 5647
mp 37 1130 5648
intro 5649
gen 5650
mp 595 1130 5651
intro 5652
dne 5653
intro 5654
mp 603 1130 1130
intro 5656
intro 5657
mp 605 1130 5658
intro 5659
dne 5660
mp 603 5655 5661
intro 5662
mp 292 1130 1130
intro 5664
intro 5665
mp 605 1130 5666
intro 5667
dne 5668
mp 292 5663 5669
intro 5670
mp 606 5671 1130
intro 5672
mp 596 1130 1130
intro 5674
intro 5675
mp 598 1130 5676
intro 5677
dne 5678
mp 596 5673 5679
intro 5680
mp 591 1130 1130
intro 5682
intro 5683
mp 598 1130 5684
intro 5685
dne 5686
mp 591 5681 5687
intro 5688
mp 599 5689 1130
intro 5690
intro 5691
gen 5692
gen 5693
gen 5694
gen 5695
mp 612 5486 5696
intro 5697
s 5503
+ 5699 1
= 5700 5503
imp 5701 89
all 5702
imp 5703 89
spec 186 574 1130
+ 5522 1
= 5706 5503
imp 5707 89
all 5708
imp 5709 89
= 5700 5522
imp 5711 89
all 5712
imp 5713 89
* 1553 117
+ 5715 369
s 5716
+ 5717 1
+ 1633 132
= 5718 5719
imp 5720 89
all 5721
imp 5722 89
+ 5719 1
= 5724 5
imp 5725 89
all 5726
imp 5727 89
= 5718 5
imp 5729 89
all 5730
imp 5731 89
imp 5728 5732
imp 5723 5733
* 3016 132
+ 5735 517
s 5736
+ 5737 1
= 5738 17
imp 5739 89
all 5740
imp 5741 89
= 5738 5
imp 5743 89
all 5744
imp 5745 89
imp 113 5746
imp 5742 5747
all 5748
s 574
spec 130 5750 1130
spec 5749 577 5751
spec 5734 574 5752
+ 1620 568
+ 5754 1
= 5755 5522
imp 5756 89
all 5757
imp 5758 89
= 5700 5754
imp 5760 89
all 5761
imp 5762 89
+ 5715 1553
= 5718 5764
imp 5765 89
all 5766
imp 5767 89
+ 5764 1
= 5769 5
imp 5770 89
all 5771
imp 5772 89
imp 5773 5732
imp 5768 5774
+ 573 566
spec 5749 5776 5751
spec 5775 577 5777
+ 1620 566
+ 5779 1
= 5780 5754
imp 5781 89
all 5782
imp 5783 89
= 5700 5779
imp 5785 89
all 5786
imp 5787 89
+ 5715 568
= 5718 5789
imp 5790 89
all 5791
imp 5792 89
+ 5789 1
= 5794 5
imp 5795 89
all 5796
imp 5797 89
imp 5798 5732
imp 5793 5799
+ 573 288
spec 5749 5801 5751
spec 5800 5776 5802
= 5750 5801
= 5699 1
imp 5805 5732
spec 115 5750 1130
spec 5806 5801 5807
= 1 5779
addS 573 117
law 5810
refl 5801
law 5812
subst 5809 5801 5750 5811 5813
mp 5804 5808 5814
mp 5788 5803 5815
= 1621 1620
imp 5817 89
all 5818
imp 5819 89
+ 5715 1
= 5821 5715
imp 5822 89
all 5823
imp 5824 89
+ 5715 5
= 5794 5826
imp 5827 89
all 5828
imp 5829 89
imp 1550 5830
imp 5825 5831
+ 5735 1
= 5833 5735
imp 5834 89
all 5835
imp 5836 89
+ 5735 17
+ 5838 1
+ 5735 5
= 5839 5840
imp 5841 89
all 5842
imp 5843 89
imp 113 5844
imp 5837 5845
all 5846
* 5113 369
+ 5848 1
= 5849 117
imp 5850 89
all 5851
imp 5852 89
+ 5848 17
+ 5854 1
= 5855 140
imp 5856 89
all 5857
imp 5858 89
imp 113 5859
imp 5853 5860
all 5861
all 5862
spec 149 573 1130
spec 5863 573 5864
spec 5847 288 5865
spec 5832 566 5866
spec 97 573 1130
mp 5820 5867 5868
mp 572 5869 1130
mp 5784 5816 5870
mp 5763 5778 5871
+ 3951 1
= 5873 5522
imp 5874 89
all 5875
imp 5876 89
= 5755 3951
imp 5878 89
all 5879
imp 5880 89
= 5769 1633
imp 5882 89
all 5883
imp 5884 89
= 1634 5
imp 5886 89
all 5887
imp 5888 89
imp 5889 5773
imp 5885 5890
+ 5735 3016
+ 5892 1
= 5893 17
imp 5894 89
all 5895
imp 5896 89
= 5893 5
imp 5898 89
all 5899
imp 5900 89
imp 113 5901
imp 5897 5902
all 5903
spec 130 5776 1130
spec 5904 576 5905
spec 5891 577 5906
* 568 173
+ 5908 1
= 5909 3951
imp 5910 89
all 5911
imp 5912 89
= 5755 5908
imp 5914 89
all 5915
imp 5916 89
* 1553 288
= 5769 5918
imp 5919 89
all 5920
imp 5921 89
+ 5918 1
= 5923 5
imp 5924 89
all 5925
imp 5926 89
imp 5927 5773
imp 5922 5928
* 566 6
spec 5904 5930 5905
spec 5929 576 5931
= 5776 5930
= 5754 1
imp 5934 5773
spec 115 5776 1130
spec 5935 5930 5936
= 1 5908
mulS 566 5
law 5939
refl 5930
law 5941
subst 5938 5930 5776 5940 5942
mp 5933 5937 5943
mp 5917 5932 5944
= 1536 568
imp 5946 89
all 5947
imp 5948 89
= 1554 1553
imp 5950 89
all 5951
imp 5952 89
= 5923 4119
imp 5954 89
all 5955
imp 5956 89
imp 1513 5957
imp 5953 5958
= 3017 3016
imp 5960 89
all 5961
imp 5962 89
= 3023 4322
imp 5964 89
all 5965
imp 5966 89
imp 113 5967
imp 5963 5968
all 5969
+ 5113 1
= 5971 117
imp 5972 89
all 5973
imp 5974 89
* 5113 17
+ 5976 1
= 5977 153
imp 5978 89
all 5979
imp 5980 89
imp 113 5981
imp 5975 5982
all 5983
all 5984
spec 162 566 1130
spec 5985 566 5986
spec 5970 6 5987
spec 5959 1 5988
spec 97 566 1130
mp 5949 5989 5990
mp 191 5991 1130
mp 5913 5945 5992
mp 5881 5907 5993
= 577 577
spec 5875 17 1130
mp 5995 5996 5638
intro 5997
mp 5877 5994 5998
mp 5759 5872 5999
mp 5714 5753 6000
= 577 574
= 5522 1
imp 6003 5728
spec 115 577 1130
spec 6004 574 6005
= 1 5503
refl 574
law 6008
subst 6007 574 369 1130 6009
subst 6003 369 574 6010 1130
mp 6002 6006 6011
mp 5710 6001 6012
mp 5704 5705 6013
intro 6014
mp 191 6015 3805
intro 6016
dne 6017
intro 6018
intro 6019
intro 6020
gen 6021
gen 6022
gen 6023
gen 6024
gen 6025
gen 6026
mp 587 5698 6027
intro 6028
imp 277 269
spec 211 5 1130
spec 6030 1 6031
mp 205 6032 1130
mp 209 2285 6033
imp 1836 126
spec 115 5 1130
spec 6035 1 6036
subst 822 1 5 1130 1843
mp 109 6037 6038
mp 113 1130 6039
intro 6040
mp 939 6034 6041
intro 6042
gen 6043
gen 6044
mp 565 6029 6045
intro 6046
+ 5 322
= 6048 132
spec 4836 322 1130
* 5 433
+ 17 6051
= 6052 1
spec 3578 322 3579
subst 6053 323 132 5461 6054
mp 6049 6050 6055
intro 6056
mp 4838 1130 6057
intro 6058
gen 6059
mp 326 5453 6060
intro 6061
dne 6062
intro 6063
gen 6064
gen 6065
gen 6066
gen 6067
mp 562 6047 6068
intro 6069
* 6 369
s 6071
* 6072 1
* 4666 17
s 6074
= 6073 6075
imp 6076 89
all 6077
imp 6078 89
imp 1449 6079
all 6080
imp 6081 89
all 6082
imp 209 373
imp 234 6084
all 6085
* 6 517
s 6087
* 6088 1
* 4384 17
s 6090
= 6089 6091
imp 6092 89
all 6093
imp 6094 89
imp 428 6095
all 6096
imp 6097 89
all 6098
imp 6099 89
imp 6086 6100
imp 364 6101
spec 447 17 1130
spec 6102 5 6103
mp 498 6104 1130
mp 505 6105 1130
+ 4671 117
= 5 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 5316 6112
imp 6113 89
imp 704 4267
imp 688 6115
all 6116
all 6117
imp 6118 89
imp 6114 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
s 5455
* 432 369
+ 6126 17
* 6125 6127
+ 369 6128
= 6129 467
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 465 6134
imp 6135 89
* 4701 117
s 6137
* 4700 524
+ 6139 132
* 6138 6140
+ 524 6141
= 6142 526
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 523 6147
imp 6148 89
imp 533 6149
imp 516 6150
all 6151
all 6152
imp 6153 89
imp 6136 6154
imp 6155 89
s 313
* 307 132
+ 6158 5
* 6157 6159
+ 132 6160
spec 6122 6161 1130
= 25 432
imp 6163 89
all 6164
imp 6165 89
spec 1741 307 1742
= 133 432
imp 6168 89
all 6169
imp 6170 89
= 25 132
imp 6172 89
all 6173
imp 6174 89
= 118 369
imp 6176 89
all 6177
imp 6178 89
imp 2366 126
imp 6179 6180
= 133 17
imp 6182 89
all 6183
imp 6184 89
imp 113 640
imp 6185 6186
all 6187
spec 130 5 1130
spec 6188 117 6189
spec 6181 307 6190
mp 6175 6191 1130
* 51 132
+ 6193 1
= 6194 432
imp 6195 89
all 6196
imp 6197 89
= 133 6193
imp 6199 89
all 6200
imp 6201 89
* 51 369
= 1958 6203
imp 6204 89
all 6205
imp 6206 89
+ 6203 1
= 6208 5
imp 6209 89
all 6210
imp 6211 89
imp 6212 2366
imp 6207 6213
= 2068 17
imp 6215 89
all 6216
imp 6217 89
imp 113 4015
imp 6218 6219
all 6220
spec 130 117 1130
spec 6221 2637 6222
spec 6214 307 6223
= 117 2637
imp 5110 2366
spec 115 117 1130
spec 6226 2637 6227
= 1 6193
spec 56 117 1130
refl 2637
law 6231
subst 6229 2637 117 6230 6232
mp 6225 6228 6233
mp 6202 6224 6234
= 221 288
imp 6236 89
all 6237
imp 6238 89
= 221 566
imp 6240 89
all 6241
imp 6242 89
= 6208 573
imp 6244 89
all 6245
imp 6246 89
imp 2366 6247
imp 6243 6248
= 221 568
imp 6250 89
all 6251
imp 6252 89
+ 2570 1
= 6254 3951
imp 6255 89
all 6256
imp 6257 89
imp 113 6258
imp 6253 6259
all 6260
= 6254 153
imp 6262 89
all 6263
imp 6264 89
imp 113 6265
imp 498 6266
all 6267
all 6268
spec 162 51 1130
spec 6269 173 6270
spec 6261 117 6271
spec 6249 117 6272
spec 225 17 1130
mp 6239 6273 6274
spec 97 117 1130
mp 2050 6275 6276
mp 6198 6235 6277
mp 6171 6192 6278
mp 6166 6167 6279
mp 465 1130 6280
* 1 6159
+ 6282 132
* 6283 308
+ 6284 5
= 6161 6285
spec 6131 6283 1130
s 475
* 6288 6127
+ 369 6289
* 1 6127
+ 6291 369
* 6292 433
+ 6293 17
= 6290 6294
s 5317
* 4665 517
+ 6297 5
* 6296 6298
+ 517 6299
* 1 6298
+ 6301 517
* 6302 4666
+ 6303 5
= 6300 6304
all 6305
s 5340
* 4700 17
+ 6308 5
* 6307 6309
+ 17 6310
* 1 6309
+ 6312 17
* 6313 4701
+ 6314 5
= 6311 6315
all 6316
all 6317
spec 460 307 1130
spec 6318 132 6319
spec 6306 5 6320
spec 6295 1 6321
mp 6286 6287 6322
intro 6323
mp 6133 6281 6324
intro 6325
mp 6136 1130 6326
= 5395 6141
imp 6328 89
all 6329
imp 6330 89
= 695 4760
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 4758 6336
imp 6337 89
* 4754 1
= 6339 5
imp 6340 89
all 6341
imp 6342 89
+ 695 5
= 6344 4760
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 4758 6349
imp 6350 89
imp 6343 6351
imp 6338 6352
+ 6297 117
* 6075 6354
* 566 695
s 6356
= 174 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 17
= 3976 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
* 6357 1
= 6371 5
imp 6372 89
all 6373
imp 6374 89
+ 3976 5
= 6376 6363
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6361 6381
imp 6382 89
imp 6375 6383
imp 6370 6384
all 6385
= 174 4421
imp 6387 89
all 6388
imp 6389 89
+ 4426 17
= 4037 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
* 4421 1
= 6399 5
imp 6400 89
all 6401
imp 6402 89
+ 4037 5
= 6404 6391
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6390 6409
imp 6410 89
imp 6403 6411
imp 6398 6412
all 6413
all 6414
= 4063 467
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 465 6420
imp 6421 89
+ 4063 5
= 6423 467
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 465 6428
imp 6429 89
imp 479 6430
imp 6422 6431
all 6432
all 6433
all 6434
spec 493 517 1130
spec 6435 369 6436
spec 6415 5 6437
spec 6386 1 6438
spec 6353 6355 6439
mp 533 6440 1130
= 5395 6138
imp 6442 89
all 6443
imp 6444 89
* 1553 524
s 6446
* 6447 132
s 6448
= 6339 6449
imp 6450 89
all 6451
imp 6452 89
* 6449 5
= 6339 6454
imp 6455 89
all 6456
imp 6457 89
imp 6453 6458
= 6371 17
imp 6460 89
all 6461
imp 6462 89
= 6371 69
imp 6464 89
all 6465
imp 6466 89
imp 6463 6467
all 6468
spec 254 6072 1130
spec 6469 6075 6470
spec 6459 6354 6471
= 7 517
imp 6473 89
all 6474
imp 6475 89
* 6 524
s 6477
* 6478 1
= 6479 6449
imp 6480 89
all 6481
imp 6482 89
imp 6476 6483
spec 6484 5 1130
mp 516 6485 1130
mp 6445 6472 6486
mp 6331 6441 6487
intro 6488
intro 6489
gen 6490
gen 6491
mp 6153 6327 6492
intro 6493
mp 6156 6162 6494
intro 6495
mp 6124 1130 6496
intro 6497
gen 6498
mp 6083 6106 6499
intro 6500
dne 6501
intro 6502
intro 6503
intro 6504
gen 6505
gen 6506
gen 6507
gen 6508
mp 557 6070 6509
intro 6510
mp 465 1130 1130
intro 6512
intro 6513
mp 473 1130 6514
intro 6515
dne 6516
mp 465 1130 6517
mp 471 1130 1130
intro 6519
intro 6520
mp 473 1130 6521
intro 6522
dne 6523
+ 517 17
= 6525 6107
imp 6526 89
all 6527
imp 6528 89
= 5317 17
imp 6530 89
all 6531
+ 524 117
+ 4706 132
= 6533 6534
imp 6535 89
all 6536
imp 6537 89
* 8 4666
+ 6539 117
= 6525 6540
spec 6536 8 1130
* 18 4701
+ 6543 132
= 4313 6544
* 5 4666
+ 6546 117
= 1 524
refl 517
law 6549
subst 6548 517 6547 1130 6550
* 17 4701
+ 6552 132
+ 6553 1
= 6554 6544
* 4701 5
= 1 6556
refl 5317
law 6558
subst 6557 5317 17 1130 6559
subst 1349 17 5317 6560 1455
+ 6553 6556
= 6562 1
* 132 369
* 1 6564
* 1 369
* 5 6564
* 5 369
+ 6568 117
+ 6567 6569
+ 5 6570
+ 6566 6571
+ 6565 6572
+ 1 6573
= 1 6544
= 6544 1
+ 6567 6568
+ 5 6577
+ 6566 6578
+ 6565 6579
+ 1 6580
+ 6581 117
* 369 517
* 5 6583
* 5 517
* 17 6583
* 17 517
+ 6586 6587
+ 17 6588
+ 6585 6589
+ 6584 6590
+ 5 6591
+ 6592 132
= 6593 1
+ 6580 117
+ 1 6595
+ 6591 132
+ 5 6597
= 6598 8
= 6597 1
+ 6579 117
+ 6565 6601
+ 6590 132
+ 6584 6603
+ 6584 1
= 6604 6605
= 6603 1
+ 6578 117
+ 6566 6608
+ 6589 132
+ 6585 6610
+ 6585 1
= 6611 6612
= 6610 1
+ 6577 117
+ 5 6615
+ 6588 132
+ 17 6617
= 6618 25
+ 6588 1
+ 6587 1
+ 6586 6621
= 6620 6622
* 517 524
* 117 6624
+ 6625 5
+ 6626 1
+ 6625 8
= 6627 6628
all 6629
spec 23 6567 1130
spec 6630 6568 6631
spec 6623 117 6632
refl 6616
law 6634
subst 6619 6615 6570 6633 6635
+ 6589 1
+ 17 6620
= 6637 6638
spec 3588 6577 3589
spec 6639 117 6640
subst 6614 6616 6571 6636 6641
refl 6609
law 6643
subst 6613 6608 6571 6642 6644
+ 6590 1
+ 6585 6637
= 6646 6647
* 17 524
+ 6649 5
+ 6650 1
+ 6649 8
= 6651 6652
all 6653
spec 23 6566 1130
spec 6654 6578 6655
spec 6648 117 6656
subst 6607 6609 6572 6645 6657
refl 6602
law 6659
subst 6606 6601 6572 6658 6660
+ 6591 1
+ 6584 6646
= 6662 6663
* 17 6624
+ 6665 5
+ 6666 1
+ 6665 8
= 6667 6668
all 6669
spec 23 6565 1130
spec 6670 6579 6671
spec 6664 117 6672
subst 6600 6602 6573 6661 6673
refl 6596
law 6675
subst 6599 6595 6573 6674 6676
+ 6592 1
+ 5 6662
= 6678 6679
spec 23 1 1130
spec 22 6580 6681
spec 6680 117 6682
subst 6594 6596 6574 6677 6683
= 6544 2954
= 6543 1
+ 6564 369
+ 51 6687
* 13 6688
+ 5 17
+ 6583 517
+ 51 6691
* 6690 6692
= 6693 1
+ 6565 6566
+ 1 6695
+ 6696 6578
+ 6584 6585
+ 5 6698
+ 6699 6589
= 6700 1
+ 6695 6578
+ 1 6702
+ 6698 6589
+ 5 6704
= 6705 8
+ 6698 1
+ 6584 6612
= 6707 6708
spec 6670 6566 6671
spec 6709 6578 6710
refl 6703
law 6712
subst 6706 6702 6580 6711 6713
+ 6699 1
+ 5 6707
= 6715 6716
spec 22 6695 6681
spec 6717 6578 6718
subst 6701 6703 6581 6714 6719
* 1 6688
* 5 6688
+ 6721 6722
* 5 6692
* 17 6692
+ 6724 6725
= 6726 1
+ 6696 6722
+ 6699 6725
= 6729 6715
= 6725 1
* 5 6687
+ 3252 6732
* 17 51
* 17 6691
+ 6734 6735
= 6736 1
+ 5 6732
+ 17 6735
= 6739 25
+ 6583 1
* 17 6741
+ 6586 70
= 6742 6743
* 117 8
+ 153 243
= 6745 6746
all 6747
spec 74 5 1130
spec 6748 6564 6749
spec 6744 369 6750
refl 6738
law 6752
subst 6740 6732 6577 6751 6753
+ 1 6735
= 6736 6755
refl 6733
law 6757
subst 6756 3252 5 1845 6758
subst 6737 6738 6578 6754 6759
* 17 221
+ 6734 70
= 6761 6762
spec 6748 51 6749
spec 6763 6687 6764
subst 6731 6733 6578 6760 6765
refl 6728
law 6767
subst 6730 6722 6578 6766 6768
+ 1 6725
= 6726 6770
= 6724 1
* 1 6687
+ 52 6773
* 5 6691
+ 3252 6775
= 6776 1
+ 1 6773
+ 5 6775
= 6779 8
* 5 6741
+ 6584 59
= 6781 6782
spec 73 6564 3263
spec 6783 369 6784
refl 6778
law 6786
subst 6780 6773 6695 6785 6787
+ 1 6775
= 6776 6789
refl 6774
law 6791
subst 6790 52 1 3256 6792
subst 6777 6778 6696 6788 6793
spec 3262 6687 3264
subst 6772 6774 6696 6794 6795
refl 6723
law 6797
subst 6771 6721 6696 6796 6798
subst 6727 6728 6697 6769 6799
* 6690 1
+ 59 70
= 6801 6802
spec 80 1 1130
spec 79 5 6804
spec 6803 6688 6805
subst 6694 6723 6697 6800 6806
subst 6694 6697 6581 6720 6807
* 13 4666
* 6690 4701
= 6810 6801
= 4701 1
+ 6687 51
+ 6691 51
= 6814 1
+ 51 369
+ 6564 6816
+ 6583 221
+ 51 6741
= 6818 6819
+ 6624 8
+ 6624 1
+ 5 6822
= 6821 6823
all 6824
spec 34 6564 1130
spec 6825 51 6826
spec 6820 369 6827
+ 369 51
+ 6564 6829
+ 517 51
+ 6583 6831
= 6832 6741
+ 1 517
= 2068 6834
spec 15 369 1130
spec 6835 51 6836
refl 6830
law 6838
subst 6833 6829 6816 6837 6839
+ 6691 1
+ 6583 2068
= 6841 6842
+ 6624 5
+ 6844 1
= 6845 6821
all 6846
spec 23 6564 1130
spec 6847 369 6848
spec 6843 51 6849
subst 6815 6830 6817 6840 6850
subst 6815 6817 6688 6828 6851
s 6687
= 1 6814
+ 6687 0
s 6855
+ 6691 0
s 6857
= 6858 198
add0 6687
law 6860
refl 6856
law 6862
subst 6859 6855 6687 6861 6863
addS 6687 0
law 6865
subst 6815 6856 6853 6864 6866
refl 6813
law 6868
subst 6854 6813 6853 6867 6869
= 4701 198
= 4700 1
* 2920 369
* 6816 517
= 6874 1
+ 369 6564
spec 6835 6564 6836
+ 6203 6564
* 51 517
+ 6879 6583
+ 1 6583
= 6880 6881
spec 56 369 1130
refl 6878
law 6884
subst 6882 6203 369 6883 6885
* 6816 1
+ 55 3818
= 6887 6888
spec 2946 132 2947
spec 6889 369 6890
subst 6875 6878 6876 6886 6891
subst 6875 6876 6687 6877 6892
* 1 517
= 4700 6894
= 568 1
= 1958 5495
spec 15 132 1130
spec 6897 51 6898
= 1 6829
= 6829 1
+ 369 0
s 6902
= 6903 198
add0 132
law 6905
refl 2964
law 6907
subst 6904 2963 132 6906 6908
addS 132 0
law 6910
subst 6901 2964 566 6909 6911
refl 2958
law 6913
subst 6900 2958 566 6912 6914
subst 6896 2958 2920 6899 6915
refl 4665
law 6917
subst 6895 566 2920 6916 6918
subst 6872 6873 6687 6893 6919
refl 4666
law 6921
subst 6871 4665 6687 6920 6922
subst 6812 6853 6813 6870 6923
subst 6812 6813 6688 6852 6924
refl 6809
law 6926
subst 6811 4666 6688 6925 6927
= 6543 4706
spec 3578 1 3579
refl 6539
law 6931
subst 6929 8 13 6930 6932
subst 6686 6809 6689 6928 6933
subst 6686 6689 6581 6808 6934
refl 6540
law 6936
subst 6685 6539 6581 6935 6937
subst 6576 6582 6574 6684 6938
subst 6575 6540 6574 6939 6937
+ 6571 6696
+ 6587 132
+ 6586 6942
+ 17 6943
+ 6944 6699
= 6945 1
+ 6566 6570
+ 6565 6947
+ 1 6948
+ 5 6949
+ 6585 6943
+ 6584 6951
+ 5 6952
+ 17 6953
= 6954 1
+ 5 6948
+ 1 6956
+ 17 6952
+ 5 6958
= 6959 8
= 6958 1
+ 5 6947
+ 6565 6962
+ 17 6951
+ 6584 6964
= 6965 6605
+ 17 6612
+ 6585 25
= 6967 6968
spec 3570 6566 3571
spec 6969 6570 6970
refl 6963
law 6972
subst 6966 6962 6572 6971 6973
+ 17 6605
+ 6584 25
= 6975 6976
spec 3570 6565 3571
spec 6977 6947 6978
subst 6961 6963 6573 6974 6979
refl 6957
law 6981
subst 6960 6956 6573 6980 6982
spec 3570 1 3571
spec 32 6948 6984
subst 6955 6957 6574 6983 6985
+ 6570 6696
+ 5 6987
+ 6943 6699
+ 17 6989
= 6990 25
= 6989 1
+ 6566 6569
+ 6565 6993
+ 1 6994
+ 6567 6995
+ 6585 6942
+ 6584 6997
+ 5 6998
+ 6586 6999
= 7000 1
+ 6567 6994
+ 1 7002
+ 6586 6998
+ 5 7004
= 7005 8
= 7004 1
+ 6567 6993
+ 6565 7008
+ 6586 6997
+ 6584 7010
= 7011 6605
+ 6586 6612
+ 6586 1
+ 6585 7014
= 7013 7015
+ 6625 1
+ 5 7017
= 6628 7018
all 7019
spec 34 6567 1130
spec 7020 6566 7021
spec 7016 6569 7022
refl 7009
law 7024
subst 7012 7008 6947 7023 7025
+ 6586 6605
+ 6584 7014
= 7027 7028
spec 7020 6565 7021
spec 7029 6993 7030
subst 7007 7009 6948 7026 7031
refl 7003
law 7033
subst 7006 7002 6948 7032 7034
+ 6586 8
+ 5 7014
= 7036 7037
spec 7020 1 7021
spec 7038 6994 7039
subst 7001 7003 6949 7035 7040
+ 6569 6696
+ 6567 7042
+ 6942 6699
+ 6586 7044
= 7045 7014
= 7044 1
+ 6566 117
+ 6565 7048
+ 1 7049
+ 6568 7050
+ 6585 132
+ 6584 7052
+ 5 7053
+ 6587 7054
= 7055 1
+ 6568 7049
+ 1 7057
+ 6587 7053
+ 5 7059
= 7060 8
= 7059 1
+ 6568 7048
+ 6565 7063
+ 6587 7052
+ 6584 7065
= 7066 6605
+ 6587 6612
+ 6585 6621
= 7068 7069
* 117 524
+ 7071 8
+ 7071 1
+ 5 7073
= 7072 7074
all 7075
spec 34 6568 1130
spec 7076 6566 7077
spec 7070 117 7078
refl 7064
law 7080
subst 7067 7063 6993 7079 7081
+ 6587 6605
+ 6584 6621
= 7083 7084
spec 7076 6565 7077
spec 7085 7048 7086
subst 7062 7064 6994 7082 7087
refl 7058
law 7089
subst 7061 7057 6994 7088 7090
+ 6587 8
+ 5 6621
= 7092 7093
spec 7076 1 7077
spec 7094 7049 7095
subst 7056 7058 6995 7091 7096
+ 117 6696
+ 6568 7098
+ 132 6699
+ 6587 7100
= 7101 6621
= 7100 1
+ 117 6695
+ 1 7104
+ 132 6698
+ 5 7106
= 7107 8
= 7106 1
+ 117 6566
+ 6565 7110
+ 132 6585
+ 6584 7112
= 7113 6605
spec 2955 6566 2956
refl 7111
law 7116
subst 7114 7110 7048 7115 7117
+ 132 6605
+ 6584 133
= 7119 7120
+ 369 8
+ 5 1958
= 7122 7123
all 7124
spec 34 117 1130
spec 7125 6565 7126
spec 7121 6566 7127
subst 7109 7111 7049 7118 7128
refl 7105
law 7130
subst 7108 7104 7049 7129 7131
+ 132 8
+ 5 133
= 7133 7134
spec 7125 1 7126
spec 7135 6695 7136
subst 7103 7105 7050 7132 7137
refl 7099
law 7139
subst 7102 7098 7050 7138 7140
+ 6942 1
+ 6587 133
= 7142 7143
+ 7071 5
+ 7145 1
= 7146 7072
all 7147
spec 23 6568 1130
spec 7148 117 7149
spec 7144 6696 7150
subst 7047 7099 7051 7141 7151
subst 7047 7051 6995 7097 7152
refl 7043
law 7154
subst 7046 7042 6995 7153 7155
+ 6943 1
+ 6586 7142
= 7157 7158
spec 6630 6569 6631
spec 7159 6696 7160
subst 6992 7043 6996 7156 7161
subst 6992 6996 6949 7041 7162
refl 6988
law 7164
subst 6991 6987 6949 7163 7165
+ 6944 1
+ 17 7157
= 7167 7168
spec 3588 6570 3589
spec 7169 6696 7170
subst 6946 6988 6950 7166 7171
subst 6946 6950 6574 6986 7172
+ 6571 5317
+ 6944 6556
= 7175 7167
= 6556 1
* 6688 1
* 6692 5
= 7179 1
* 6687 1
+ 55 7181
* 6691 5
+ 2559 7183
= 7184 1
+ 1 7181
+ 5 7183
= 7187 8
= 7183 1
* 6564 1
+ 7190 3818
* 6583 5
+ 7192 3840
= 7193 1
+ 6565 3818
+ 6584 3840
= 7196 6605
* 517 1
= 7198 6894
spec 66 369 1130
spec 7199 1 7200
refl 7195
law 7202
subst 7197 3818 6566 7201 7203
+ 1 3840
= 7193 7205
= 7192 1
* 132 6566
* 369 6585
= 7209 1
* 2778 369
* 6568 1
* 5 3818
= 7212 7213
spec 86 1 1130
spec 85 132 7215
spec 7214 369 7216
* 2777 369
* 1950 517
= 7219 6894
= 3818 6566
spec 66 132 1130
spec 7221 1 7222
refl 7218
law 7224
subst 7220 2777 2778 7223 7225
= 1 7219
* 1950 1
* 369 59
= 7228 7229
spec 3844 1 3845
spec 7230 369 7231
subst 7227 7218 7208 7232 7225
subst 7210 7218 7211 7226 7233
subst 7210 7211 6565 7217 7234
* 132 3818
* 369 3840
= 7237 3818
refl 7236
law 7239
subst 7238 3818 6566 7201 7240
* 6583 1
* 369 7198
= 7242 7243
spec 3844 369 3845
spec 7244 1 7245
subst 7207 7236 7208 7241 7246
subst 7207 7208 6565 7235 7247
refl 7191
law 7249
subst 7206 7190 6565 7248 7250
subst 7194 7195 6695 7204 7251
* 6691 1
+ 7242 7198
= 7253 7254
* 6844 1
* 6624 1
+ 7257 59
= 7256 7258
all 7259
spec 80 6564 1130
spec 7260 369 7261
spec 7255 1 7262
subst 7189 7191 6695 7252 7263
refl 7186
law 7265
subst 7188 7181 6695 7264 7266
+ 1 7183
= 7184 7268
refl 7182
law 7270
subst 7269 55 1 2620 7271
subst 7185 7186 6696 7267 7272
* 6692 1
+ 55 7253
= 7274 7275
spec 2946 6687 2947
spec 7276 1 7277
subst 7180 7182 6696 7273 7278
= 6556 64
subst 7280 4666 6688 6925 6559
subst 7177 7178 6696 7279 7281
refl 7174
law 7283
subst 7176 5317 6696 7282 7284
+ 1 6556
= 6562 7286
= 6553 1
= 6553 2954
= 6552 1
= 6552 70
refl 6546
law 7292
subst 7291 4666 6688 6925 7293
subst 7290 6722 6578 6766 7294
refl 6547
law 7296
subst 7289 6546 6578 7295 7297
subst 7288 6608 6571 6642 7298
+ 6547 5317
refl 7300
law 7301
subst 7287 6547 6571 7299 7302
subst 6563 7174 6941 7285 7303
subst 6563 6941 6574 7173 7304
subst 6563 6574 6540 6940 7305
subst 6555 5317 17 6561 7306
subst 6545 6547 517 6551 7307
mp 6541 6542 7308
intro 7309
mp 6538 1130 7310
intro 7311
gen 7312
mp 6532 1130 7313
intro 7314
dne 7315
mp 6529 1130 7316
intro 7317
gen 7318
mp 470 6524 7319
intro 7320
dne 7321
mp 484 6518 7322
intro 7323
intro 7324
intro 7325
gen 7326
gen 7327
gen 7328
gen 7329
gen 7330
mp 494 6511 7331
intro 7332
+ 1899 17
* 671 7334
+ 117 7335
= 7336 1
* 1 2765
* 17 117
* 1 7339
* 17 1862
* 1 7341
+ 17 7339
+ 5 7343
+ 7342 7344
+ 7340 7345
+ 7338 7346
+ 64 7347
* 5 7334
+ 7349 117
* 7350 566
+ 7351 17
= 1 7352
= 7352 1
+ 7342 7343
+ 7340 7355
+ 7338 7356
+ 64 7357
+ 7358 5
* 5 2770
* 117 132
* 5 7361
* 117 1915
* 5 7363
+ 117 7361
+ 7364 7365
+ 7362 7366
+ 7360 7367
+ 1802 7368
+ 7369 17
= 7370 1
+ 7357 5
+ 64 7372
+ 7368 17
+ 1802 7374
+ 1802 1
= 7375 7376
= 7374 1
+ 7356 5
+ 7338 7379
+ 7367 17
+ 7360 7381
+ 7360 1
= 7382 7383
= 7381 1
+ 7355 5
+ 7340 7386
+ 7366 17
+ 7362 7388
+ 7362 1
= 7389 7390
= 7388 1
+ 7343 5
+ 7342 7393
+ 7365 17
+ 7364 7395
+ 7364 1
= 7396 7397
= 7395 1
+ 5 7339
+ 17 7400
+ 117 25
+ 17 118
= 7402 7403
all 7135
spec 34 17 1130
spec 7405 5 7406
spec 7404 7339 7407
+ 7339 5
+ 17 7409
+ 7361 17
+ 117 7411
= 7412 118
+ 7361 1
+ 1 7361
= 7414 7415
spec 15 7339 1130
spec 7416 5 7417
refl 7410
law 7419
subst 7413 7409 7400 7418 7420
+ 7365 1
+ 117 7414
= 7422 7423
+ 4106 1
= 7425 7133
all 7426
spec 23 17 1130
spec 7427 7339 7428
spec 7424 5 7429
subst 7399 7410 7401 7421 7430
subst 7399 7401 7344 7408 7431
refl 7394
law 7433
subst 7398 7393 7344 7432 7434
+ 7366 1
+ 7364 7422
= 7436 7437
* 132 2027
* 17 7439
+ 7440 5
+ 7441 1
+ 7440 8
= 7442 7443
all 7444
spec 23 7342 1130
spec 7445 7343 7446
spec 7438 5 7447
subst 7392 7394 7345 7435 7448
refl 7387
law 7450
subst 7391 7386 7345 7449 7451
+ 7367 1
+ 7362 7436
= 7453 7454
* 17 6564
+ 7456 5
+ 7457 1
+ 7456 8
= 7458 7459
all 7460
spec 23 7340 1130
spec 7461 7355 7462
spec 7455 5 7463
subst 7385 7387 7346 7452 7464
refl 7380
law 7466
subst 7384 7379 7346 7465 7467
+ 7368 1
+ 7360 7453
= 7469 7470
* 117 369
* 17 7472
+ 7473 5
+ 7474 1
+ 7473 8
= 7475 7476
all 7477
spec 23 7338 1130
spec 7478 7356 7479
spec 7471 5 7480
subst 7378 7380 7347 7468 7481
refl 7373
law 7483
subst 7377 7372 7347 7482 7484
+ 7369 1
+ 1802 7469
= 7486 7487
+ 7409 1
+ 7339 8
= 7489 7490
all 7491
spec 23 64 1130
spec 7492 7357 7493
spec 7488 5 7494
subst 7371 7373 7348 7485 7495
= 7352 42
= 7351 1
+ 7340 17
+ 64 7499
* 7500 2918
+ 7362 117
+ 1802 7502
* 7503 2920
= 7504 1
+ 64 7338
+ 7506 7356
+ 1802 7360
+ 7508 1
+ 1802 7383
= 7509 7510
spec 7492 7338 7493
spec 7511 7356 7512
* 64 2918
* 7499 2918
+ 7514 7515
* 1802 2920
* 7502 2920
+ 7517 7518
= 7519 1
+ 7506 7515
+ 7508 7518
= 7522 7509
= 7518 1
+ 7340 7342
+ 7525 7343
+ 7362 7364
+ 7527 1
+ 7362 7397
= 7528 7529
spec 7461 7342 7462
spec 7530 7343 7531
* 7340 2918
* 17 2918
+ 7533 7534
* 7362 2920
* 117 2920
+ 7536 7537
= 7538 1
+ 7525 7534
+ 7527 7537
= 7541 7528
= 7537 1
+ 6734 7339
* 117 51
+ 7545 7361
= 7546 7415
spec 53 17 1130
refl 7544
law 7549
subst 7547 6734 17 7548 7550
* 117 221
+ 7545 243
= 7552 7553
* 132 8
+ 1939 2777
= 7555 7556
all 7557
spec 74 17 1130
spec 7558 51 7559
spec 7554 117 7560
subst 7543 7544 7343 7551 7561
refl 7540
law 7563
subst 7542 7534 7343 7562 7564
+ 1 7537
= 7538 7566
= 7536 1
* 7340 51
* 7340 117
+ 7569 7570
* 7362 51
* 7362 132
+ 7572 7573
= 7574 1
+ 7340 7570
+ 7362 7573
= 7577 7390
= 7573 1
* 7339 117
* 1 7580
* 7361 132
* 5 7582
= 7583 59
* 7361 1
* 117 2777
= 7585 7586
= 3828 3823
all 7588
spec 86 17 1130
spec 7589 117 7590
spec 7587 117 7591
refl 7581
law 7593
subst 7584 7580 7341 7592 7594
* 7362 1
* 5 7585
= 7596 7597
spec 85 7339 7215
spec 7598 117 7599
subst 7579 7581 7342 7595 7600
refl 7576
law 7602
subst 7578 7570 7342 7601 7603
+ 1 7573
= 7574 7605
spec 53 7340 1130
refl 7571
law 7608
subst 7606 7569 7340 7607 7609
subst 7575 7576 7525 7604 7610
* 7362 221
+ 7572 7596
= 7612 7613
* 7456 8
* 7456 5
* 7456 1
+ 7616 7617
= 7615 7618
all 7619
spec 74 7340 1130
spec 7620 51 7621
spec 7614 117 7622
subst 7568 7571 7525 7611 7623
refl 7535
law 7625
subst 7567 7533 7525 7624 7626
subst 7539 7540 7526 7565 7627
* 7502 1
+ 7596 243
= 7629 7630
* 7457 1
+ 7617 59
= 7632 7633
all 7634
spec 80 7340 1130
spec 7635 17 7636
spec 7631 2918 7637
subst 7524 7535 7526 7628 7638
subst 7524 7526 7356 7532 7639
refl 7521
law 7641
subst 7523 7515 7356 7640 7642
+ 1 7518
= 7519 7644
= 7517 1
* 64 51
* 64 117
+ 7647 7648
* 1802 51
* 1802 132
+ 7650 7651
= 7652 1
+ 64 7648
+ 1802 7651
= 7655 7376
* 1802 1
* 5 70
= 7657 7658
spec 85 5 7215
spec 7659 117 7660
refl 7654
law 7662
subst 7656 7648 7338 7661 7663
+ 1 7651
= 7652 7665
spec 53 64 1130
refl 7649
law 7668
subst 7666 7647 64 7667 7669
subst 7653 7654 7506 7664 7670
* 1802 221
+ 7650 7657
= 7672 7673
* 7339 8
* 7339 5
* 7339 1
+ 7676 7677
= 7675 7678
all 7679
spec 74 64 1130
spec 7680 51 7681
spec 7674 117 7682
subst 7646 7649 7506 7671 7683
refl 7516
law 7685
subst 7645 7514 7506 7684 7686
subst 7520 7521 7507 7643 7687
* 7503 1
+ 7657 7629
= 7689 7690
* 7409 1
+ 7677 59
= 7692 7693
all 7694
spec 80 64 1130
spec 7695 7499 7696
spec 7691 2918 7697
subst 7505 7516 7507 7688 7698
subst 7505 7507 7358 7513 7699
* 7500 288
* 7503 566
= 7702 7689
refl 7701
law 7704
subst 7703 288 2918 2977 7705
* 1 566
= 7351 7707
= 7350 1
+ 64 7340
+ 7710 17
+ 1802 7362
+ 7712 1
+ 1802 7390
= 7713 7714
spec 7492 7340 7493
spec 7715 17 7716
= 7350 4313
= 7349 1
* 1 7400
* 5 25
+ 1802 59
= 7721 7722
spec 73 5 3263
spec 7723 7339 7724
= 7349 59
= 7334 1
= 7334 42
spec 2779 17 2780
refl 450
law 7730
subst 7728 353 7339 7729 7731
subst 7727 7409 7400 7418 7732
refl 453
law 7734
subst 7726 450 7400 7733 7735
subst 7719 7720 7710 7725 7736
refl 454
law 7738
subst 7718 453 7710 7737 7739
subst 7709 7711 7500 7717 7740
refl 455
law 7742
subst 7708 454 7500 7741 7743
subst 7498 7701 7501 7706 7744
subst 7498 7501 7358 7700 7745
refl 456
law 7747
subst 7497 455 7358 7746 7748
subst 7354 7359 7348 7496 7749
subst 7353 456 7348 7750 7748
+ 7342 7400
+ 7340 7752
+ 7338 7753
+ 64 7754
+ 17 7755
+ 17 7361
+ 7364 7757
+ 7362 7758
+ 7360 7759
+ 1802 7760
+ 117 7761
= 7762 1
+ 17 7754
+ 64 7764
+ 117 7760
+ 1802 7766
= 7767 7376
= 7766 1
+ 17 7753
+ 7338 7770
+ 117 7759
+ 7360 7772
= 7773 7383
= 7772 1
+ 17 7752
+ 7340 7776
+ 117 7758
+ 7362 7778
= 7779 7390
= 7778 1
+ 7342 7401
+ 117 7757
+ 7364 7783
= 7784 7397
refl 7782
law 7786
subst 7785 7401 7344 7408 7787
+ 117 7397
+ 7364 118
= 7789 7790
spec 7405 7342 7406
spec 7791 7400 7792
subst 7781 7782 7345 7788 7793
refl 7777
law 7795
subst 7780 7776 7345 7794 7796
+ 117 7390
+ 7362 118
= 7798 7799
spec 7405 7340 7406
spec 7800 7752 7801
subst 7775 7777 7346 7797 7802
refl 7771
law 7804
subst 7774 7770 7346 7803 7805
+ 117 7383
+ 7360 118
= 7807 7808
spec 7405 7338 7406
spec 7809 7753 7810
subst 7769 7771 7347 7806 7811
refl 7765
law 7813
subst 7768 7764 7347 7812 7814
+ 117 7376
+ 1802 118
= 7816 7817
spec 7405 64 7406
spec 7818 7754 7819
subst 7763 7765 7348 7815 7820
= 7336 118
= 7335 1
* 1 117
+ 1 7824
+ 51 7825
* 7826 7400
* 5 132
+ 5 7828
+ 51 7829
* 7830 7757
= 7831 1
+ 7338 7525
+ 64 7833
+ 7400 7834
+ 7360 7527
+ 1802 7836
+ 7757 7837
= 7838 1
+ 7342 7339
+ 7340 7840
+ 7338 7841
+ 64 7842
+ 5 7843
+ 7364 7361
+ 7362 7845
+ 7360 7846
+ 1802 7847
+ 17 7848
= 7849 1
+ 5 7842
+ 64 7851
+ 17 7847
+ 1802 7853
= 7854 7376
= 7853 1
+ 5 7841
+ 7338 7857
+ 17 7846
+ 7360 7859
= 7860 7383
= 7859 1
+ 5 7840
+ 7340 7863
+ 17 7845
+ 7362 7865
= 7866 7390
+ 17 7397
+ 7364 25
= 7868 7869
spec 3570 7342 3571
spec 7870 7339 7871
refl 7864
law 7873
subst 7867 7863 7752 7872 7874
+ 17 7390
+ 7362 25
= 7876 7877
spec 3570 7340 3571
spec 7878 7840 7879
subst 7862 7864 7753 7875 7880
refl 7858
law 7882
subst 7861 7857 7753 7881 7883
+ 17 7383
+ 7360 25
= 7885 7886
spec 3570 7338 3571
spec 7887 7841 7888
subst 7856 7858 7754 7884 7889
refl 7852
law 7891
subst 7855 7851 7754 7890 7892
+ 17 7376
+ 1802 25
= 7894 7895
spec 3570 64 3571
spec 7896 7842 7897
subst 7850 7852 7755 7893 7898
+ 7339 7834
+ 5 7900
+ 7361 7837
+ 17 7902
= 7903 25
= 7902 1
+ 7339 7833
+ 64 7906
+ 7361 7836
+ 1802 7908
= 7909 7376
= 7908 1
+ 7339 7525
+ 7338 7912
+ 7361 7527
+ 7360 7914
= 7915 7383
= 7914 1
+ 7339 7342
+ 7340 7918
+ 7361 7364
+ 7362 7920
= 7921 7390
spec 7416 7342 7417
refl 7919
law 7924
subst 7922 7918 7840 7923 7925
+ 7361 7390
+ 7362 7414
= 7927 7928
+ 6564 8
+ 6564 1
+ 5 7931
= 7930 7932
all 7933
spec 34 7339 1130
spec 7934 7340 7935
spec 7929 7342 7936
subst 7917 7919 7841 7926 7937
refl 7913
law 7939
subst 7916 7912 7841 7938 7940
+ 7361 7383
+ 7360 7414
= 7942 7943
spec 7934 7338 7935
spec 7944 7525 7945
subst 7911 7913 7842 7941 7946
refl 7907
law 7948
subst 7910 7906 7842 7947 7949
+ 7361 7376
+ 1802 7414
= 7951 7952
spec 7934 64 7935
spec 7953 7833 7954
subst 7905 7907 7843 7950 7955
refl 7901
law 7957
subst 7904 7900 7843 7956 7958
+ 7757 1
+ 17 7414
= 7960 7961
spec 3588 7339 3589
spec 7962 7834 7963
subst 7839 7901 7844 7959 7964
subst 7839 7844 7755 7899 7965
* 51 7400
* 7825 7400
+ 7967 7968
* 51 7757
* 7829 7757
+ 7970 7971
= 7972 1
+ 7400 7968
+ 7757 7971
= 7975 7960
= 7971 1
+ 7338 7342
+ 7710 7978
+ 7360 7364
+ 7712 7980
= 7981 1
+ 7340 7978
+ 64 7983
+ 7362 7980
+ 1802 7985
= 7986 7376
+ 7362 7383
+ 7360 7390
= 7988 7989
+ 7456 1
+ 5 7991
= 7459 7992
all 7993
spec 34 7340 1130
spec 7994 7338 7995
spec 7990 7342 7996
refl 7984
law 7998
subst 7987 7983 7833 7997 7999
spec 7715 7978 7716
subst 7982 7984 7834 8000 8001
* 7824 7400
+ 7720 8003
* 5 7757
* 7828 7757
+ 8005 8006
= 8007 1
+ 7710 8003
+ 7712 8006
= 8010 7713
= 8006 1
* 7824 5
* 7824 7339
+ 8013 8014
* 7828 17
* 7828 7361
+ 8016 8017
= 8018 1
+ 7338 8014
+ 7360 8017
= 8021 7383
= 8017 1
* 117 7339
* 1 8024
* 132 7361
* 5 8026
= 8027 59
= 8026 1
* 353 117
* 1899 132
= 8031 2778
refl 8030
law 8033
subst 8032 353 7339 7729 8034
= 1 8031
* 1899 1
* 132 243
= 8037 8038
all 7230
spec 86 117 1130
spec 8040 17 8041
spec 8039 117 8042
subst 8036 8030 8024 8043 8034
subst 8029 8030 7580 8035 8044
subst 8029 7580 7341 7592 8045
refl 8025
law 8047
subst 8028 8024 7341 8046 8048
* 7828 1
* 5 2777
= 8050 8051
spec 85 117 7215
spec 8052 7339 8053
subst 8023 8025 7342 8049 8054
refl 8020
law 8056
subst 8022 8014 7342 8055 8057
+ 1 8017
= 8018 8059
= 8016 1
* 1 153
* 5 151
= 8063 59
refl 8062
law 8065
subst 8064 153 2765 2781 8066
spec 8052 5 8053
subst 8061 8062 7338 8067 8068
refl 8015
law 8070
subst 8060 8013 7338 8069 8071
subst 8019 8020 7978 8058 8072
* 7828 25
+ 8016 8050
= 8074 8075
* 17 369
* 8077 8
* 8077 5
* 8077 1
+ 8079 8080
= 8078 8081
all 8082
spec 74 7824 1130
spec 8083 5 8084
spec 8076 7339 8085
subst 8012 8015 7978 8073 8086
refl 8009
law 8088
subst 8011 8003 7978 8087 8089
+ 1 8006
= 8007 8091
refl 8004
law 8093
subst 8092 7720 7710 7725 8094
subst 8008 8009 7979 8090 8095
* 7829 1
+ 59 8050
= 8097 8098
spec 79 7824 6804
spec 8099 7400 8100
subst 7977 8004 7979 8096 8101
subst 7977 7979 7834 8002 8102
refl 7974
law 8104
subst 7976 7968 7834 8103 8105
+ 1 7971
= 7972 8107
= 7970 1
* 51 7339
+ 2559 8110
* 51 7361
+ 2570 8112
= 8113 1
+ 5 8110
+ 17 8112
= 8116 25
spec 56 7339 1130
refl 8115
law 8119
subst 8117 8110 7339 8118 8120
+ 1 8112
= 8113 8122
refl 8111
law 8124
subst 8123 2559 5 2934 8125
subst 8114 8115 7400 8121 8126
* 51 25
+ 2570 55
= 8128 8129
spec 3293 5 3294
spec 8130 7339 8131
subst 8109 8111 7400 8127 8132
refl 7969
law 8134
subst 8108 7967 7400 8133 8135
subst 7973 7974 7835 8106 8136
* 7830 1
+ 55 8097
= 8138 8139
spec 2946 7825 2947
spec 8140 7400 8141
subst 7832 7969 7835 8137 8142
subst 7832 7835 7755 7966 8143
* 7826 450
* 7830 7334
= 8146 8138
refl 8145
law 8148
subst 8147 450 7400 7733 8149
* 1 7334
= 7335 8151
= 671 1
+ 7825 51
+ 7829 51
= 8155 1
+ 51 7824
+ 1 8157
+ 5 221
= 8159 3234
spec 34 1 1130
spec 33 51 8161
spec 8160 7824 8162
+ 7824 51
+ 1 8164
+ 7828 51
+ 5 8166
= 8167 8
+ 7828 1
+ 1 7828
= 8169 8170
spec 15 7824 1130
spec 8171 51 8172
refl 8165
law 8174
subst 8168 8164 8157 8173 8175
+ 7829 1
+ 5 8169
= 8177 8178
spec 22 7824 6681
spec 8179 51 8180
subst 8156 8165 8158 8176 8181
subst 8156 8158 7826 8163 8182
s 7825
= 1 8155
+ 7825 0
s 8186
+ 7829 0
s 8188
= 8189 198
add0 7825
law 8191
refl 8187
law 8193
subst 8190 8186 7825 8192 8194
addS 7825 0
law 8196
subst 8156 8187 8184 8195 8197
refl 8154
law 8199
subst 8185 8154 8184 8198 8200
= 671 198
= 573 1
* 2918 1
* 2920 5
= 8205 1
+ 55 243
+ 2559 1939
= 8208 1
+ 1 243
+ 5 1939
= 8211 8
spec 2779 1 2780
refl 8210
law 8214
subst 8212 243 7824 8213 8215
+ 1 1939
= 8208 8217
refl 8207
law 8219
subst 8218 55 1 2620 8220
subst 8209 8210 7825 8216 8221
spec 2941 1 2948
subst 8206 8207 7825 8222 8223
= 573 64
refl 293
law 8226
subst 8225 288 2918 2977 8227
subst 8203 8204 7825 8224 8228
refl 449
law 8230
subst 8202 293 7825 8229 8231
subst 8153 8184 8154 8201 8232
subst 8153 8154 7826 8183 8233
refl 451
law 8235
subst 8152 449 7826 8234 8236
subst 7823 8145 7827 8150 8237
subst 7823 7827 7755 8144 8238
refl 452
law 8240
subst 7822 451 7755 8239 8241
subst 7337 7756 7348 7821 8242
subst 7337 7348 456 7751 8243
gen 8244
gen 8245
gen 8246
gen 8247
mp 461 7333 8248
intro 8249
imp 428 6079
all 8251
imp 8252 89
all 8253
imp 8254 89
imp 209 8255
all 8256
spec 8256 1 1130
mp 97 8258 2676
intro 8259
imp 292 6079
all 8261
imp 8262 89
all 8263
imp 8264 89
imp 384 8265
imp 8256 8266
all 8267
= 7 0
imp 8269 89
all 8270
imp 8271 89
imp 8272 439
all 8273
imp 8274 89
all 8275
imp 8276 89
imp 102 8277
ind 8256
* 6 117
s 8280
* 8281 1
* 308 0
s 8283
= 8282 8284
imp 8285 89
all 8286
imp 8287 89
imp 8272 8288
all 8289
spec 8275 0 1130
imp 102 191
imp 4566 8292
spec 2585 0 2587
spec 8293 1 8294
mp 8272 8295 1130
mp 102 8296 1794
mp 185 3874 8297
intro 8298
dne 8299
intro 8300
gen 8301
mp 8290 8291 8302
intro 8303
intro 8304
mp 8278 8279 8305
spec 5276 5 5277
mp 107 8307 5279
mp 384 8308 1130
mp 209 1130 8309
= 7 566
imp 8311 89
all 8312
imp 8313 89
* 4701 17
s 8315
= 6089 8316
imp 8317 89
all 8318
imp 8319 89
imp 8314 8320
all 8321
imp 8322 89
all 8323
imp 8324 89
* 389 5
= 8326 6296
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
* 519 5
= 8333 6307
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 1449 8340
imp 2050 8341
imp 4699 8342
imp 4692 8343
imp 4200 4749
imp 234 8345
all 8346
* 690 5
s 6339
= 8348 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 384 8356
imp 4838 8357
imp 8347 8358
imp 4745 8359
all 8360
= 221 524
imp 8362 89
all 8363
imp 8364 89
= 59 695
imp 8366 89
all 8367
imp 8368 89
imp 368 8369
imp 234 8370
all 8371
* 3971 5
* 4930 1
s 8374
= 8373 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 384 8382
imp 380 8383
imp 8372 8384
imp 8365 8385
all 8386
all 8387
spec 405 117 1130
spec 8388 17 8389
spec 8361 17 8390
spec 8344 5 8391
mp 364 8392 1130
mp 376 8393 1130
mp 2046 8394 2087
mp 1086 8395 1130
= 7 568
imp 8397 89
all 8398
imp 8399 89
* 6447 17
s 8401
= 6479 8402
imp 8403 89
all 8404
imp 8405 89
imp 8400 8406
all 8407
imp 8408 89
all 8409
imp 8410 89
= 7 1553
imp 8412 89
all 8413
imp 8414 89
* 5026 1
* 5057 17
s 8417
= 8416 8418
imp 8419 89
all 8420
imp 8421 89
imp 8415 8422
all 8423
imp 8424 89
all 8425
imp 8426 89
* 132 8402
+ 8428 17
* 6447 8429
s 8430
= 6479 8431
imp 8432 89
all 8433
imp 8434 89
imp 8400 8435
all 8436
* 17 6296
+ 8438 1
spec 8425 8439 1130
* 3971 1
= 8441 5
imp 8442 89
all 8443
imp 8444 89
s 6556
* 6138 8446
* 117 8446
+ 8448 5
* 4701 8449
s 8450
= 1 8431
* 6447 1
s 8453
* 132 8454
+ 8455 1
* 6447 8456
s 8457
* 6449 8454
= 8458 8459
* 5057 1
s 8461
* 5 8462
+ 8463 1
* 5057 8464
s 8465
* 5057 5
s 8467
* 8468 8462
= 8466 8469
all 8470
spec 416 4701 1130
spec 8471 117 8472
spec 8460 5 8473
refl 8451
law 8475
subst 8452 8451 8447 8474 8476
imp 1377 89
* 6449 8402
= 6479 8479
imp 8480 89
all 8481
imp 8482 89
* 5057 369
s 8484
= 8441 8485
imp 8486 89
all 8487
imp 8488 89
* 8485 5
= 8441 8490
imp 8491 89
all 8492
imp 8493 89
imp 8489 8494
= 6399 17
imp 8496 89
all 8497
imp 8498 89
= 6399 69
imp 8500 89
all 8501
imp 8502 89
imp 8499 8503
all 8504
* 198 517
s 8506
spec 254 8507 1130
spec 8505 6138 8508
spec 8495 8446 8509
= 7 369
imp 8511 89
all 8512
imp 8513 89
= 8416 8485
imp 8515 89
all 8516
imp 8517 89
imp 6476 8518
spec 8519 1 1130
spec 214 132 2284
spec 256 132 3506
mp 8400 8522 1130
mp 4008 8521 8523
mp 8478 8524 1130
mp 8514 8520 8525
mp 6483 8510 8526
mp 8483 1130 8527
intro 8528
* 5057 117
s 8530
* 8485 8531
= 8416 8532
imp 8533 89
all 8534
imp 8535 89
subst 822 1 132 1130 1843
* 1553 695
s 8538
* 8539 1
= 8540 5
imp 8541 89
all 8542
imp 8543 89
* 8446 6138
= 1 8479
* 6449 1
* 1 6449
= 8547 8548
spec 66 6138 1130
spec 8549 8446 8550
refl 8447
law 8552
subst 8546 8447 8545 8551 8553
* 568 524
s 8555
* 8556 1
= 8557 8402
imp 8558 89
all 8559
imp 8560 89
= 8540 8531
imp 8562 89
all 8563
imp 8564 89
* 8531 5
= 8540 8566
imp 8567 89
all 8568
imp 8569 89
imp 8565 8570
* 3016 3976
s 8572
* 8573 1
= 8574 17
imp 8575 89
all 8576
imp 8577 89
= 8574 69
imp 8579 89
all 8580
imp 8581 89
imp 8578 8582
all 8583
* 566 517
s 8585
spec 254 8586 1130
spec 8584 8446 8587
spec 8571 6138 8588
* 8586 17
= 8590 8446
spec 8559 17 1130
mp 8591 8592 1130
intro 8593
mp 8561 8589 8594
subst 8544 8545 8447 8554 8595
subst 8536 132 1 8537 8596
mp 8483 1130 8597
intro 8598
mp 8478 8529 8599
intro 8600
dne 8601
subst 8445 8447 8451 8477 8602
intro 8603
gen 8604
mp 8437 8440 8605
intro 8606
mp 8427 1130 8607
intro 8608
gen 8609
mp 8329 1130 8610
intro 8611
dne 8612
mp 8411 1130 8613
intro 8614
gen 8615
mp 8332 8396 8616
intro 8617
dne 8618
mp 8325 1130 8619
intro 8620
gen 8621
mp 8254 8310 8622
intro 8623
dne 8624
intro 8625
intro 8626
gen 8627
mp 8268 8306 8628
mp 8257 8260 8629
intro 8630
intro 8631
gen 8632
gen 8633
mp 448 8250 8634
intro 8635
* 17 2731
+ 8637 5
* 117 8638
s 8639
= 8640 1
* 5 980
* 1 8642
+ 1805 1802
+ 8643 8644
+ 51 8645
s 353
* 8647 2731
= 1 8648
= 8648 1
+ 51 1802
+ 51 1805
* 8651 8652
+ 51 7339
* 8654 2766
= 8655 1
+ 8643 1802
+ 8652 8657
* 5 7341
+ 8659 7339
+ 2766 8660
= 8661 1
+ 1805 8657
+ 51 8663
+ 2765 8660
+ 51 8665
= 8666 221
+ 8659 1
+ 2765 8668
+ 2765 1
+ 8659 8670
= 8669 8671
+ 2770 8
+ 5 2771
= 8673 8674
all 8675
spec 34 1805 1130
spec 8676 8643 8677
spec 8672 1802 8678
refl 8664
law 8680
subst 8667 8663 8645 8679 8681
+ 2766 1
+ 51 8670
= 8683 8684
spec 3236 1805 3237
spec 8685 8657 8686
subst 8662 8664 8646 8682 8687
* 51 8652
* 1802 8652
+ 8689 8690
* 51 2766
* 7339 2766
+ 8692 8693
= 8694 1
+ 8652 8690
+ 2766 8693
= 8697 8683
= 8693 1
+ 1802 8643
+ 7339 1
+ 1 7339
= 8701 8702
spec 15 1802 1130
spec 8703 8643 8704
* 1802 1805
+ 7650 8706
* 7339 51
* 7339 2765
+ 8708 8709
= 8710 1
+ 1802 8706
+ 7339 8709
= 8713 8701
= 8709 1
* 1 980
* 5 8716
* 5 1862
* 17 8718
= 8719 1
* 64 980
spec 7659 980 7660
* 59 980
* 69 1862
* 1 1862
= 8724 8725
refl 8723
law 8727
subst 8726 59 64 1808 8728
= 1 8724
* 153 1
* 117 59
= 8731 8732
all 8733
spec 86 5 1130
spec 8734 1 8735
spec 84 980 8736
subst 8730 8723 8717 8737 8728
subst 8720 8723 8721 8729 8738
subst 8720 8721 8643 8722 8739
* 17 1805
* 5 8741
* 117 2765
* 17 8743
= 8744 70
= 8743 1
* 1805 17
* 2765 1
* 5 243
= 8748 8749
spec 85 17 7215
spec 8750 17 8751
* 70 17
* 153 117
= 8754 7824
= 243 7824
spec 66 17 1130
spec 8756 1 8757
refl 8753
law 8759
subst 8755 70 1805 8758 8760
= 1 8754
spec 7589 1 7590
spec 8733 17 8763
subst 8762 8753 8741 8764 8760
subst 8746 8753 8747 8761 8765
subst 8746 8747 8716 8752 8766
refl 8742
law 8768
subst 8745 8741 8716 8767 8769
* 17 243
= 7677 8771
spec 8734 17 8735
spec 8772 1805 8773
subst 8715 8742 8717 8770 8774
subst 8715 8717 8643 8740 8775
refl 8712
law 8777
subst 8714 8706 8643 8776 8778
+ 1 8709
= 8710 8780
spec 53 1802 1130
refl 8707
law 8783
subst 8781 7650 1802 8782 8784
subst 8711 8712 8700 8779 8785
* 7339 221
+ 8708 7677
= 8787 8788
* 7361 8
* 7361 5
+ 8791 7585
= 8790 8792
all 8793
spec 74 1802 1130
spec 8794 51 8795
spec 8789 1805 8796
subst 8699 8707 8700 8786 8797
subst 8699 8700 8657 8705 8798
refl 8696
law 8800
subst 8698 8690 8657 8799 8801
+ 1 8693
= 8694 8803
= 8692 1
* 51 1805
+ 850 8806
* 51 2765
+ 850 8808
= 8809 1
+ 51 8806
+ 51 8808
= 8812 221
spec 56 1805 1130
refl 8811
law 8815
subst 8813 8806 1805 8814 8816
+ 1 8808
= 8809 8818
refl 8807
law 8820
subst 8819 850 51 3284 8821
subst 8810 8811 8652 8817 8822
spec 3289 1805 3295
subst 8805 8807 8652 8823 8824
refl 8691
law 8826
subst 8804 8689 8652 8825 8827
subst 8695 8696 8658 8802 8828
* 8654 1
+ 55 7677
= 8830 8831
spec 2946 1802 2947
spec 8832 8652 8833
subst 8656 8691 8658 8829 8834
subst 8656 8658 8646 8688 8835
* 8651 407
* 8654 2731
= 8838 8830
= 2731 1
+ 1805 51
+ 1 2765
= 8670 8842
spec 15 1805 1130
spec 8843 51 8844
s 1805
= 1 2769
= 2769 1
+ 1805 0
s 8849
= 2792 198
add0 1805
law 8852
refl 8850
law 8854
subst 8851 8849 1805 8853 8855
addS 1805 0
law 8857
subst 8848 8850 8846 8856 8858
refl 8841
law 8860
subst 8847 8841 8846 8859 8861
= 2731 198
refl 407
law 8864
subst 8863 70 1805 8758 8865
subst 8840 8846 8841 8862 8866
subst 8840 8841 8652 8845 8867
refl 8837
law 8869
subst 8839 407 8652 8868 8870
* 1 2731
= 8648 8872
= 8647 1
+ 1802 51
spec 8703 51 8704
s 1802
+ 7339 51
= 1 8878
= 8878 1
+ 1802 0
s 8881
+ 7339 0
s 8883
= 8884 198
add0 1802
law 8886
refl 8882
law 8888
subst 8885 8881 1802 8887 8889
addS 1802 0
law 8891
subst 8880 8882 8877 8890 8892
refl 8875
law 8894
subst 8879 8875 8877 8893 8895
= 8647 198
spec 8756 5 8757
refl 412
law 8899
subst 8897 69 1802 8898 8900
subst 8874 8877 8875 8896 8901
subst 8874 8875 8651 8876 8902
refl 413
law 8904
subst 8873 412 8651 8903 8905
subst 8650 8837 8653 8871 8906
subst 8650 8653 8646 8836 8907
subst 8649 413 8646 8908 8905
+ 8645 51
+ 2765 7339
+ 8659 8911
+ 8912 51
= 8913 1
+ 51 8644
+ 8643 8915
+ 8659 221
+ 51 8668
= 8917 8918
* 17 7363
+ 8920 8
+ 8920 1
+ 5 8922
= 8921 8923
all 8924
spec 34 8643 1130
spec 8925 51 8926
spec 8919 8644 8927
+ 8644 51
+ 8643 8929
+ 8911 51
+ 8659 8931
= 8932 8668
= 8931 1
+ 1805 8651
+ 2765 221
= 8936 8684
spec 8676 51 8677
spec 8937 1802 8938
+ 1805 8875
+ 2765 8878
= 8941 8670
refl 8940
law 8943
subst 8942 8875 8651 8876 8944
+ 8911 1
+ 2765 8701
= 8946 8947
+ 2770 5
+ 8949 1
= 8950 8673
all 8951
spec 23 1805 1130
spec 8952 1802 8953
spec 8948 51 8954
subst 8934 8940 8935 8945 8955
subst 8934 8935 8915 8939 8956
refl 8930
law 8958
subst 8933 8929 8915 8957 8959
+ 8912 1
+ 8659 8946
= 8961 8962
+ 8920 5
+ 8964 1
= 8965 8921
all 8966
spec 23 8643 1130
spec 8967 8644 8968
spec 8963 51 8969
subst 8914 8930 8916 8960 8970
subst 8914 8916 8646 8928 8971
s 8645
= 1 8913
+ 8645 0
s 8975
+ 8912 0
s 8977
= 8978 198
add0 8645
law 8980
refl 8976
law 8982
subst 8979 8975 8645 8981 8983
addS 8645 0
law 8985
subst 8914 8976 8973 8984 8986
refl 8910
law 8988
subst 8974 8910 8973 8987 8989
= 8640 198
= 8639 1
* 1 1802
+ 8993 5
+ 1 8994
* 17 8995
* 5 7339
+ 8997 17
+ 5 8998
* 117 8999
= 9000 1
* 17 8994
+ 70 9002
* 117 8998
+ 153 9004
= 9005 1
+ 1805 9002
+ 2765 9004
= 9008 8670
= 9004 1
* 17 8993
+ 9011 69
* 117 8997
+ 9013 353
= 9014 1
+ 8643 69
+ 8659 353
= 9017 8668
refl 9016
law 9019
subst 9018 69 1802 8898 9020
+ 1 353
= 9014 9022
= 9013 1
* 17 1802
* 1 9025
* 5 8024
= 9027 59
= 8024 1
* 1802 17
spec 8772 17 8773
* 69 17
= 8030 7824
refl 9032
law 9034
subst 9033 69 1802 8898 9035
= 1 8030
* 353 1
* 117 70
= 9038 9039
spec 7589 5 7590
spec 9040 17 9041
subst 9037 9032 9025 9042 9035
subst 9029 9032 9030 9036 9043
subst 9029 9030 8642 9031 9044
refl 9026
law 9046
subst 9028 9025 8642 9045 9047
* 1805 1802
spec 8750 1802 8751
* 70 1802
* 153 7339
= 9052 7340
refl 9051
law 9054
subst 9053 70 1805 8758 9055
= 1 9052
spec 8733 1802 8763
subst 9057 9051 9011 9058 9055
subst 9024 9051 9049 9056 9059
subst 9024 9049 9026 9050 9060
subst 9024 9026 8643 9048 9061
refl 9012
law 9063
subst 9023 9011 8643 9062 9064
subst 9015 9016 8657 9021 9065
+ 8997 1
* 117 9067
+ 9013 243
= 9068 9069
spec 7558 8993 7559
spec 9070 5 9071
subst 9010 9012 8657 9066 9072
refl 9007
law 9074
subst 9009 9002 8657 9073 9075
+ 1 9004
= 9005 9077
refl 9003
law 9079
subst 9078 70 1805 8758 9080
subst 9006 9007 8663 9076 9081
spec 7558 1 7559
spec 6747 8994 9083
subst 9001 9003 8663 9082 9084
subst 9001 8663 8645 8679 9085
= 8639 243
= 8638 1
+ 8994 1
+ 8998 5
= 9090 1
+ 8993 13
+ 8997 8
+ 5 9067
= 9093 9094
* 17 7361
+ 9096 8
+ 9096 1
+ 5 9098
= 9097 9099
all 9100
spec 34 8993 1130
spec 9101 1 9102
spec 9095 5 9103
+ 8993 8
+ 8997 18
= 9106 9067
refl 9105
law 9108
subst 9107 8 13 6930 9109
+ 8998 1
+ 8997 25
= 9111 9112
+ 9096 5
+ 9114 1
= 9115 9097
all 9116
spec 23 8993 1130
spec 9117 5 9118
spec 9113 1 9119
subst 9091 9105 9092 9110 9120
subst 9091 9092 8995 9104 9121
= 8638 13
= 8637 1
* 5 8652
* 17 2766
= 9126 1
+ 5 8993
spec 3578 8993 3579
* 5 1805
+ 3252 9130
* 17 2765
+ 6734 9132
= 9133 1
+ 5 9130
+ 17 9132
= 9136 25
= 9132 1
* 64 17
spec 7659 17 7660
* 59 17
* 69 117
= 9142 7824
refl 9141
law 9144
subst 9143 59 64 1808 9145
= 1 9142
spec 84 17 8736
subst 9147 9141 9130 9148 9145
subst 9138 9141 9139 9146 9149
subst 9138 9139 8993 9140 9150
refl 9135
law 9152
subst 9137 9130 8993 9151 9153
+ 1 9132
= 9133 9155
refl 9131
law 9157
subst 9156 3252 5 1845 9158
subst 9134 9135 9128 9154 9159
spec 6763 1805 6764
subst 9127 9131 9128 9160 9161
subst 9127 9128 8994 9129 9162
= 8637 70
refl 408
law 9165
subst 9164 407 8652 8868 9166
subst 9124 9125 8994 9163 9167
refl 409
law 9169
subst 9123 408 8994 9168 9170
subst 9088 9089 8995 9122 9171
refl 410
law 9173
subst 9087 409 8995 9172 9174
subst 8992 8996 8645 9086 9175
refl 411
law 9177
subst 8991 410 8645 9176 9178
subst 8641 8973 8910 8990 9179
subst 8641 8910 8646 8972 9180
subst 8641 8646 413 8909 9181
gen 9182
gen 9183
gen 9184
mp 417 8636 9185
intro 9186
* 4384 5
* 8586 1
s 9189
= 9188 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
= 58 369
imp 9198 89
all 9199
spec 4698 198 1130
spec 225 1 1130
mp 225 9201 9202
imp 640 191
imp 4533 9204
spec 2585 17 2587
spec 9205 117 9206
+ 198 5
= 9208 17
spec 426 5 1130
+ 6 17
= 9211 1
+ 51 13
+ 173 5
= 1 9214
= 9214 1
+ 3676 5
= 9217 1
+ 51 18
= 9219 221
refl 3234
law 9221
subst 9220 8 13 6930 9222
spec 3690 1 3691
subst 9218 3234 9213 9223 9224
= 9214 13
refl 7
law 9227
subst 9226 6 2942 3748 9228
subst 9216 3233 9213 9225 9229
subst 9215 7 9213 9230 9228
+ 221 5
spec 3235 5 3238
= 9211 42
refl 9208
law 9235
subst 9234 198 221 2627 9236
subst 9212 9232 9213 9233 9237
subst 9212 9213 7 9231 9238
subst 9212 7 17 1130 9239
mp 9209 9210 9240
intro 9241
mp 428 9207 9242
mp 1938 9243 1130
mp 1449 9203 9244
* 4864 5
s 8557
= 9246 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
* 4384 1
* 4383 4383
* 4383 9256
s 9257
= 9255 9258
imp 9259 89
all 9260
= 221 4383
imp 9262 89
all 9263
imp 9264 89
spec 351 385 1130
= 221 573
imp 9267 89
all 9268
imp 9269 89
imp 234 9270
imp 6243 9271
spec 241 173 1130
spec 9272 369 9273
mp 6239 9274 6274
mp 4745 9275 1130
mp 9265 9266 9276
* 568 695
s 9278
* 9279 5
s 8540
= 9280 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
* 566 4863
* 2220 9289
+ 9290 5
* 4864 9291
= 9292 9247
imp 9293 89
all 9294
imp 9295 89
* 288 4383
* 2730 9297
+ 9298 1
spec 9286 9299 1130
* 4384 9299
* 8586 9298
s 9302
= 9301 9303
spec 9294 9298 1130
= 9292 1
* 4384 9298
+ 9307 9255
* 4864 9290
+ 9309 9246
= 9310 1
+ 9307 9258
* 4863 4863
* 4863 9313
s 9314
+ 9309 9315
= 9316 1
* 518 9298
s 9318
+ 9307 9319
* 4753 9290
s 9321
+ 9309 9322
= 9323 1
+ 4384 518
* 9325 9298
s 9326
+ 4864 4753
* 9328 9290
s 9329
* 1 9290
s 9331
= 9330 9332
= 1 8556
= 8556 1
+ 288 173
* 9336 517
s 9337
+ 566 288
* 9339 524
s 9340
= 9341 1
+ 4383 518
s 9343
= 1 9328
+ 4864 1
+ 4863 1
s 9347
= 9346 9348
spec 11 4383 1130
spec 9349 518 9350
refl 9325
law 9352
subst 9345 9325 9344 9351 9353
= 9341 198
* 9339 1
+ 576 293
= 9356 9357
+ 568 5
* 9359 1
+ 5506 59
= 9360 9361
all 9362
spec 80 288 1130
spec 9363 173 9364
spec 9358 517 9365
refl 9338
law 9367
subst 9355 9337 9343 9366 9368
subst 9342 9344 9325 9354 9369
* 1 524
s 9371
= 8556 9372
+ 288 17
s 9374
= 1 9339
addS 288 17
law 9377
refl 9336
law 9379
subst 9376 9336 9375 9378 9380
= 568 198
+ 566 117
= 1 9383
refl 9374
law 9385
subst 9384 9374 132 1130 9386
refl 566
law 9388
subst 9382 132 9374 9387 9389
subst 6896 9375 9336 9381 9390
refl 8586
law 9392
subst 9373 566 9336 9391 9393
subst 9335 9338 9325 9370 9394
subst 9334 8586 9325 9395 9393
refl 9327
law 9397
subst 9333 9325 8586 9396 9398
+ 9307 9318
s 9400
+ 9309 9321
s 9402
= 9403 198
= 1 9329
* 9328 1
* 4864 1
* 4753 1
+ 9407 9408
= 9406 9409
+ 9279 5
* 9411 1
* 9279 1
+ 9413 59
= 9412 9414
all 9415
spec 80 4384 1130
spec 9416 518 9417
spec 9410 9298 9418
refl 9326
law 9420
subst 9405 9326 9400 9419 9421
refl 9401
law 9423
subst 9404 9400 9326 9422 9424
addS 9307 9318
law 9426
subst 9324 9401 9327 9425 9427
subst 9324 9327 9303 9399 9428
+ 9309 198
= 9316 9430
= 1 9321
= 9321 1
* 173 2730
* 517 9297
* 9434 9435
* 524 9289
* 1 9437
= 9438 9314
* 288 2220
= 1 9440
= 9440 1
* 173 5
* 288 9443
* 566 2211
= 9445 576
refl 9444
law 9447
subst 9446 9443 517 1130 9448
+ 8997 2765
+ 1802 9450
+ 5 9451
= 1 9445
= 9445 1
+ 5 1802
* 2918 9455
* 2920 7343
= 9457 1
+ 9455 9450
+ 7343 1
+ 17 8701
= 9460 9461
spec 3588 1802 3589
spec 9462 9450 9463
* 51 9455
* 117 9455
+ 9465 9466
* 51 7343
* 132 7343
+ 9468 9469
= 9470 1
+ 9455 9466
+ 7343 9469
= 9473 9460
= 9469 1
+ 2765 8997
spec 2773 8997 2774
* 117 1802
+ 153 9478
* 132 7339
+ 151 9480
= 9481 1
+ 2765 9478
+ 2770 9480
= 9484 2771
= 9480 1
* 5 353
* 17 1899
= 9488 70
refl 9487
law 9490
subst 9489 353 7339 7729 9491
* 2765 17
* 2770 1
* 17 2777
= 9494 9495
spec 8734 117 8735
spec 9496 17 9497
* 153 17
* 151 117
= 9500 7824
refl 9499
law 9502
subst 9501 153 2765 2781 9503
= 1 9500
* 151 1
* 132 70
= 9506 9507
spec 8040 5 8041
spec 9508 17 9509
subst 9505 9499 9478 9510 9503
subst 9486 9499 9493 9504 9511
subst 9486 9493 9487 9498 9512
subst 9486 9487 8997 9492 9513
refl 9483
law 9515
subst 9485 9478 8997 9514 9516
+ 1 9480
= 9481 9518
refl 9479
law 9520
subst 9519 153 2765 2781 9521
subst 9482 9483 9476 9517 9522
* 132 25
+ 151 2777
= 9524 9525
* 369 8
+ 1950 3818
= 9527 9528
all 9529
spec 74 117 1130
spec 9530 5 9531
spec 9526 1802 9532
subst 9475 9479 9476 9523 9533
subst 9475 9476 9450 9477 9534
refl 9472
law 9536
subst 9474 9466 9450 9535 9537
+ 1 9469
= 9470 9539
= 9468 1
* 51 1802
+ 2559 9542
+ 2570 8110
= 9544 1
+ 5 9542
+ 17 8110
= 9547 25
spec 56 1802 1130
refl 9546
law 9550
subst 9548 9542 1802 9549 9551
+ 1 8110
= 9544 9553
refl 9543
law 9555
subst 9554 2559 5 2934 9556
subst 9545 9546 9455 9552 9557
spec 8130 1802 8131
subst 9541 9543 9455 9558 9559
refl 9467
law 9561
subst 9540 9465 9455 9560 9562
subst 9471 9472 9459 9538 9563
spec 2941 9455 2948
subst 9458 9467 9459 9564 9565
subst 9458 9459 9452 9464 9566
* 2918 9443
* 2920 2211
= 9569 2939
= 2211 1
* 3676 5
* 2918 17
= 9573 1
+ 2559 69
+ 2570 353
= 9576 1
+ 5 69
+ 17 353
= 9579 25
refl 9578
law 9581
subst 9580 69 1802 8898 9582
= 9576 9022
refl 9575
law 9585
subst 9584 2559 5 2934 9586
subst 9577 9578 9455 9583 9587
= 8204 8207
spec 2946 17 2947
spec 9589 5 9590
subst 9574 9575 9455 9588 9591
= 2211 1805
= 288 1
spec 4314 51 4315
= 1 2953
= 2953 1
= 2962 198
add0 17
law 9599
refl 3735
law 9601
subst 9598 3734 17 9600 9602
addS 17 0
law 9604
subst 9597 3735 173 9603 9605
refl 3575
law 9607
subst 9596 3575 173 9606 9608
subst 9594 3575 3676 9595 9609
refl 9443
law 9611
subst 9593 173 3676 9610 9612
subst 9571 9572 9455 9592 9613
refl 9568
law 9615
subst 9570 9443 9455 9614 9616
* 1 2211
= 9445 9618
subst 9619 288 2918 2977 9448
subst 9454 9568 9456 9617 9620
subst 9454 9456 9452 9567 9621
subst 9453 9444 9452 9622 9448
* 3676 2915
+ 17 2770
* 2918 9625
= 9626 1
+ 1802 8997
+ 2915 9628
+ 7339 9096
+ 9625 9630
= 9631 1
+ 2765 9628
+ 5 9633
+ 2770 9630
+ 17 9635
= 9636 25
= 9635 1
+ 1802 9476
+ 2770 9096
+ 7339 9640
= 9641 8701
refl 9639
law 9643
subst 9642 9476 9450 9477 9644
+ 2770 8701
+ 7339 2771
= 9646 9647
+ 7472 8
+ 7472 1
+ 5 9650
= 9649 9651
all 9652
spec 34 2765 1130
spec 9653 1802 9654
spec 9648 8997 9655
subst 9638 9639 9451 9645 9656
refl 9634
law 9658
subst 9637 9633 9451 9657 9659
+ 9625 1
+ 17 2771
= 9661 9662
spec 3588 2765 3589
spec 9663 9628 9664
subst 9632 9634 9452 9660 9665
* 51 2915
* 17 2915
+ 9667 9668
* 51 9625
* 117 9625
+ 9670 9671
= 9672 1
+ 2915 9668
+ 9625 9671
= 9675 9661
= 9671 1
+ 69 9132
* 117 2770
+ 353 9679
= 9680 1
+ 1802 9132
+ 7339 9679
= 9683 8701
= 9679 1
* 1802 117
spec 8772 117 8773
* 353 132
= 9688 2778
refl 9142
law 9690
subst 9689 69 1802 8898 9691
= 1 9688
spec 9040 117 9041
subst 9693 9142 9132 9694 9691
subst 9685 9142 9686 9692 9695
subst 9685 9686 8997 9687 9696
refl 9682
law 9698
subst 9684 9132 8997 9697 9699
+ 1 9679
= 9680 9701
refl 9678
law 9703
subst 9702 69 1802 8898 9704
subst 9681 9682 9628 9700 9705
* 117 25
+ 353 243
= 9707 9708
spec 7558 5 7559
spec 9709 2765 9710
subst 9677 9678 9628 9706 9711
refl 9674
law 9713
subst 9676 9668 9628 9712 9714
+ 1 9671
= 9672 9716
= 9670 1
+ 2559 8808
* 51 2770
+ 2570 9720
= 9721 1
+ 5 8808
+ 17 9720
= 9724 25
spec 56 2765 1130
refl 9723
law 9727
subst 9725 8808 2765 9726 9728
+ 1 9720
= 9721 9730
refl 9719
law 9732
subst 9731 2559 5 2934 9733
subst 9722 9723 2915 9729 9734
spec 8130 2765 8131
subst 9718 9719 2915 9735 9736
refl 9669
law 9738
subst 9717 9667 2915 9737 9739
subst 9673 9674 9629 9715 9740
spec 9589 2915 9590
subst 9627 9669 9629 9741 9742
subst 9627 9629 9452 9666 9743
* 3676 2730
* 2918 2220
= 9746 8204
refl 9745
law 9748
subst 9747 2730 2915 2981 9749
* 1 2220
= 9440 9751
refl 9434
law 9753
subst 9752 173 3676 9610 9754
subst 9442 9745 9624 9750 9755
subst 9442 9624 9452 9744 9756
subst 9442 9452 9444 9623 9757
subst 9442 9444 4383 9449 9758
subst 9441 9434 4383 9759 9754
* 4863 1
= 9761 9314
= 1 9437
= 9437 1
* 517 288
* 9765 4383
* 524 566
* 9767 4863
* 1 4863
= 9768 9769
* 524 1
= 9771 9371
spec 66 517 1130
spec 9772 288 9773
refl 9766
law 9775
subst 9770 9765 4383 9774 9776
= 1 9768
* 9767 1
* 524 576
= 9779 9780
* 695 5
* 9782 1
* 695 59
= 9783 9784
all 9785
spec 86 517 1130
spec 9786 288 9787
spec 9781 4383 9788
subst 9778 9766 9435 9789 9776
subst 9764 9766 9256 9777 9790
refl 9435
law 9792
subst 9763 9435 9256 9791 9793
refl 9257
law 9795
subst 9762 9256 9435 9794 9796
subst 9439 4383 9434 9760 9797
* 2220 1
* 4753 9799
* 9440 9771
= 9800 9801
* 6356 59
* 695 1
* 573 9804
= 9803 9805
all 9806
* 1620 59
* 3951 70
= 9808 9809
all 9810
all 9811
spec 359 173 1130
spec 9812 517 9813
spec 9807 2730 9814
spec 9802 9297 9815
subst 9433 9436 9257 9798 9816
refl 9318
law 9818
subst 9432 9318 9257 9817 9819
refl 9312
law 9821
subst 9431 9257 9318 9820 9822
subst 9317 9320 9303 9429 9823
+ 9309 1
= 9310 9825
refl 9308
law 9827
subst 9826 9255 9258 1130 9828
subst 9311 9312 9303 9824 9829
+ 9290 1
* 4864 9831
+ 9309 9407
= 9832 9833
* 9279 8
+ 9280 9413
= 9835 9836
all 9837
spec 74 4384 1130
spec 9838 9298 9839
spec 9834 1 9840
subst 9306 9308 9303 9830 9841
mp 9304 9305 9842
intro 9843
mp 9296 9300 9844
intro 9845
mp 9288 1130 9846
intro 9847
gen 9848
mp 9261 9277 9849
intro 9850
dne 9851
mp 9254 1130 9852
intro 9853
gen 9854
mp 9200 9245 9855
intro 9856
dne 9857
mp 9197 1130 9858
intro 9859
gen 9860
mp 383 1130 9861
intro 9862
dne 9863
intro 9864
intro 9865
intro 9866
intro 9867
gen 9868
gen 9869
gen 9870
gen 9871
mp 406 9187 9872
intro 9873
* 1899 69
= 9875 1
* 117 83
* 117 69
* 132 9878
= 9879 1
* 117 7658
* 151 153
= 1 9882
spec 9508 70 9509
refl 355
law 9885
subst 9883 355 9881 9884 9886
= 9879 2777
= 9878 1
* 17 153
= 1 9890
= 9890 1
= 9890 70
refl 7658
law 9894
subst 9893 70 1805 8758 9895
subst 9892 9130 8993 9151 9896
subst 9891 7658 8993 9897 9895
* 17 64
= 9478 1
* 1 69
= 9487 59
refl 9901
law 9903
subst 9902 69 1802 8898 9904
* 1805 5
spec 8750 5 8751
* 70 5
= 9499 1805
refl 9908
law 9910
subst 9909 70 1805 8758 9911
= 1 9499
spec 8733 5 8763
subst 9913 9908 9899 9914 9911
subst 9900 9908 9906 9912 9915
subst 9900 9906 9901 9907 9916
subst 9900 9901 8993 9905 9917
= 9878 243
refl 83
law 9920
subst 9919 59 64 1808 9921
subst 9889 9899 8993 9918 9922
subst 9889 8993 7658 9898 9923
refl 9877
law 9925
subst 9888 83 7658 9924 9926
subst 9880 9881 355 9887 9927
spec 8039 59 8042
subst 9876 9877 355 9928 9929
gen 9930
gen 9931
gen 9932
gen 9933
mp 360 9874 9934
intro 9935
mp 234 1411 1130
* 173 1
* 17 980
s 9939
= 9938 9940
imp 9941 89
all 9942
imp 9943 89
s 59
* 6 9945
= 9946 346
spec 9942 9945 1130
s 64
* 198 9949
* 1 1598
s 9951
= 9950 9952
subst 1018 5 198 1130 2271
* 6 5
s 9955
* 3120 9956
= 9957 1
+ 1598 9951
+ 1598 9959
+ 1598 9960
+ 1 9961
+ 1 9962
+ 1 9963
+ 51 9964
+ 51 9965
* 198 2171
s 9967
* 6 860
s 9969
= 1 9970
= 9970 1
+ 9965 51
+ 344 345
+ 344 9974
+ 344 9975
+ 5 9976
+ 5 9977
+ 5 9978
+ 51 9979
+ 9980 51
= 9981 1
+ 9964 51
+ 51 9983
+ 9979 51
+ 51 9985
= 9986 221
= 9985 1
+ 51 9963
+ 1 9989
spec 8160 9963 8162
+ 9963 51
+ 1 9992
+ 9978 51
+ 5 9994
= 9995 8
= 9994 1
+ 51 9962
+ 1 9998
spec 8160 9962 8162
+ 9962 51
+ 1 10001
+ 9977 51
+ 5 10003
= 10004 8
= 10003 1
+ 51 9961
+ 1 10007
spec 8160 9961 8162
+ 9961 51
+ 1 10010
+ 9976 51
+ 5 10012
= 10013 8
= 10012 1
+ 51 9960
+ 1598 10016
+ 344 221
= 10018 3357
spec 3348 51 3349
spec 10019 9960 10020
+ 9960 51
+ 1598 10022
+ 9975 51
+ 344 10024
= 10025 866
= 10024 1
+ 51 9959
+ 1598 10028
spec 10019 9959 10020
+ 9959 51
+ 1598 10031
+ 9974 51
+ 344 10033
= 10034 866
= 10033 1
+ 51 9951
+ 1598 10037
spec 10019 9951 10020
+ 9951 51
+ 1598 10040
+ 345 51
+ 344 10042
= 10043 866
+ 345 1
+ 1 345
= 10045 10046
spec 15 9951 1130
spec 10047 51 10048
refl 10041
law 10050
subst 10044 10040 10037 10049 10051
+ 9974 1
+ 344 10045
= 10053 10054
+ 980 5
+ 10056 1
= 10057 3345
all 10058
spec 23 1598 1130
spec 10059 9951 10060
spec 10055 51 10061
subst 10036 10041 10038 10052 10062
subst 10036 10038 10028 10039 10063
refl 10032
law 10065
subst 10035 10031 10028 10064 10066
+ 9975 1
+ 344 10053
= 10068 10069
spec 10059 9959 10060
spec 10070 51 10071
subst 10027 10032 10029 10067 10072
subst 10027 10029 10016 10030 10073
refl 10023
law 10075
subst 10026 10022 10016 10074 10076
+ 9976 1
+ 344 10068
= 10078 10079
spec 10059 9960 10060
spec 10080 51 10081
subst 10015 10023 10017 10077 10082
subst 10015 10017 10007 10021 10083
refl 10011
law 10085
subst 10014 10010 10007 10084 10086
+ 9977 1
+ 5 10078
= 10088 10089
spec 22 9961 6681
spec 10090 51 10091
subst 10006 10011 10008 10087 10092
subst 10006 10008 9998 10009 10093
refl 10002
law 10095
subst 10005 10001 9998 10094 10096
+ 9978 1
+ 5 10088
= 10098 10099
spec 22 9962 6681
spec 10100 51 10101
subst 9997 10002 9999 10097 10102
subst 9997 9999 9989 10000 10103
refl 9993
law 10105
subst 9996 9992 9989 10104 10106
+ 9979 1
+ 5 10098
= 10108 10109
spec 22 9963 6681
spec 10110 51 10111
subst 9988 9993 9990 10107 10112
subst 9988 9990 9965 9991 10113
refl 9984
law 10115
subst 9987 9983 9965 10114 10116
+ 9980 1
+ 51 10108
= 10118 10119
spec 3236 9964 3237
spec 10120 51 10121
subst 9982 9984 9966 10117 10122
s 9965
= 1 9981
+ 9965 0
s 10126
+ 9980 0
s 10128
= 10129 198
add0 9965
law 10131
refl 10127
law 10133
subst 10130 10126 9965 10132 10134
addS 9965 0
law 10136
subst 9982 10127 10124 10135 10137
refl 9973
law 10139
subst 10125 9973 10124 10138 10140
= 9970 198
= 9969 1
* 221 3227
+ 5 344
+ 5 10145
+ 51 10146
* 2942 10147
= 10148 1
+ 1 9960
+ 3227 10150
+ 5 9975
+ 10147 10152
= 10153 1
+ 3226 10150
+ 51 10155
+ 10146 10152
+ 51 10157
= 10158 221
= 10157 1
+ 3225 10150
+ 1 10161
+ 10145 10152
+ 5 10163
= 10164 8
= 10163 1
+ 1598 10150
+ 1 10167
+ 344 10152
+ 5 10169
= 10170 8
spec 3344 9960 3350
refl 10168
law 10173
subst 10171 10167 9962 10172 10174
+ 10145 1
= 10176 3343
spec 22 1598 6681
spec 10177 10150 10178
subst 10166 10168 9963 10175 10179
refl 10162
law 10181
subst 10165 10161 9963 10180 10182
+ 10146 1
+ 5 10176
= 10184 10185
spec 22 3225 6681
spec 10186 10150 10187
subst 10160 10162 9964 10183 10188
refl 10156
law 10190
subst 10159 10155 9964 10189 10191
+ 10147 1
+ 51 10184
= 10193 10194
spec 3236 3226 3237
spec 10195 10150 10196
subst 10154 10156 9965 10192 10197
* 51 3227
* 1 3227
+ 10199 10200
* 51 10147
* 5 10147
+ 10202 10203
= 10204 1
+ 3227 10200
+ 10147 10203
= 10207 10193
= 10203 1
* 1 3226
+ 52 10210
* 5 10146
+ 3252 10212
= 10213 1
+ 1 10210
+ 5 10212
= 10216 8
= 10212 1
* 1 3225
+ 1598 10219
* 5 10145
+ 344 10221
= 10222 866
* 5 8
+ 344 59
= 10224 10225
spec 73 1 3263
spec 10226 1598 10227
refl 10220
law 10229
subst 10223 10219 9959 10228 10230
spec 10226 3225 10227
subst 10218 10220 9960 10231 10232
refl 10215
law 10234
subst 10217 10210 9960 10233 10235
+ 1 10212
= 10213 10237
refl 10211
law 10239
subst 10238 52 1 3256 10240
subst 10214 10215 10150 10236 10241
spec 3262 3226 3264
subst 10209 10211 10150 10242 10243
refl 10206
law 10245
subst 10208 10200 10150 10244 10246
+ 1 10203
= 10204 10248
= 10202 1
* 51 3226
+ 850 10251
* 51 10146
+ 850 10253
= 10254 1
+ 51 10251
+ 51 10253
= 10257 221
= 10253 1
* 51 3225
+ 55 10260
* 51 10145
+ 2559 10262
= 10263 1
+ 1 10260
+ 5 10262
= 10266 8
= 10262 1
* 51 1598
+ 55 10269
* 51 344
+ 2559 10271
= 10272 1
+ 1 10269
+ 5 10271
= 10275 8
spec 56 1598 1130
refl 10274
law 10278
subst 10276 10269 1598 10277 10279
+ 1 10271
= 10272 10281
refl 10270
law 10283
subst 10282 55 1 2620 10284
subst 10273 10274 3225 10280 10285
spec 3293 1 3294
spec 3292 1598 10287
subst 10268 10270 3225 10286 10288
refl 10265
law 10290
subst 10267 10260 3225 10289 10291
+ 1 10262
= 10263 10293
refl 10261
law 10295
subst 10294 55 1 2620 10296
subst 10264 10265 3226 10292 10297
spec 3292 3225 10287
subst 10259 10261 3226 10298 10299
refl 10256
law 10301
subst 10258 10251 3226 10300 10302
+ 1 10253
= 10254 10304
refl 10252
law 10306
subst 10305 850 51 3284 10307
subst 10255 10256 3227 10303 10308
spec 3289 3226 3295
subst 10250 10252 3227 10309 10310
refl 10201
law 10312
subst 10249 10199 3227 10311 10313
subst 10205 10206 10151 10247 10314
spec 2945 3227 3302
subst 10149 10201 10151 10315 10316
subst 10149 10151 9965 10198 10317
* 221 2171
* 2942 860
= 10320 2943
refl 10319
law 10322
subst 10321 2171 3227 3318 10323
* 1 860
= 9969 10325
refl 9967
law 10327
subst 10326 198 221 2627 10328
subst 10143 10319 10144 10324 10329
subst 10143 10144 9965 10318 10330
refl 9968
law 10332
subst 10142 9967 9965 10331 10333
subst 9972 10124 9973 10141 10334
subst 9972 9973 9966 10123 10335
subst 9971 9968 9966 10336 10333
+ 51 221
+ 51 3225
* 10338 10339
+ 51 2942
+ 51 10145
* 10341 10342
= 10343 1
+ 1 10150
+ 51 10345
+ 10339 10346
+ 5 10152
+ 51 10348
+ 10342 10349
= 10350 1
+ 3225 10346
+ 51 10352
+ 10145 10349
+ 51 10354
= 10355 221
= 10354 1
+ 1598 10346
+ 1 10358
+ 344 10349
+ 5 10360
= 10361 8
= 10360 1
+ 1598 10345
+ 51 10364
+ 344 10348
+ 51 10366
= 10367 221
= 10366 1
spec 3344 10150 3350
subst 10369 10168 9963 10175 10370
refl 10365
law 10372
subst 10368 10364 9963 10371 10373
spec 10019 10345 10020
subst 10363 10365 9989 10374 10375
refl 10359
law 10377
subst 10362 10358 9989 10376 10378
spec 10177 10346 10178
subst 10357 10359 9990 10379 10380
subst 10357 9990 9965 9991 10381
refl 10353
law 10383
subst 10356 10352 9965 10382 10384
+ 10342 1
+ 51 10176
= 10386 10387
spec 3236 3225 3237
spec 10388 10346 10389
subst 10351 10353 9966 10385 10390
* 51 10339
* 221 10339
+ 10392 10393
* 51 10342
* 2942 10342
+ 10395 10396
= 10397 1
+ 10339 10393
+ 10342 10396
= 10400 10386
= 10396 1
+ 1 9959
+ 10339 10403
+ 5 9974
+ 10342 10405
= 10406 1
+ 3225 10403
+ 51 10408
+ 10145 10405
+ 51 10410
= 10411 221
= 10410 1
+ 1598 10403
+ 1 10414
+ 344 10405
+ 5 10416
= 10417 8
spec 3344 9959 3350
refl 10415
law 10420
subst 10418 10414 10150 10419 10421
spec 10177 10403 10178
subst 10413 10415 10345 10422 10423
refl 10409
law 10425
subst 10412 10408 10345 10424 10426
spec 10388 10403 10389
subst 10407 10409 10346 10427 10428
* 1 10339
+ 10392 10430
* 5 10342
+ 10395 10432
= 10433 1
+ 10339 10430
+ 10342 10432
= 10436 10386
= 10432 1
+ 52 10219
+ 3252 10221
= 10440 1
+ 1 10219
+ 5 10221
= 10443 8
refl 10442
law 10445
subst 10444 10219 9959 10228 10446
+ 1 10221
= 10440 10448
refl 10439
law 10450
subst 10449 52 1 3256 10451
subst 10441 10442 10403 10447 10452
spec 3262 3225 3264
subst 10438 10439 10403 10453 10454
refl 10435
law 10456
subst 10437 10430 10403 10455 10457
+ 1 10432
= 10433 10459
= 10395 1
+ 850 10260
+ 850 10262
= 10463 1
+ 51 10260
+ 51 10262
= 10466 221
refl 10465
law 10468
subst 10467 10260 3225 10289 10469
= 10463 10293
refl 10462
law 10472
subst 10471 850 51 3284 10473
subst 10464 10465 10339 10470 10474
spec 3289 3225 3295
subst 10461 10462 10339 10475 10476
refl 10431
law 10478
subst 10460 10392 10339 10477 10479
subst 10434 10435 10404 10458 10480
spec 2945 10339 3302
subst 10402 10431 10404 10481 10482
subst 10402 10404 10346 10429 10483
refl 10399
law 10485
subst 10401 10393 10346 10484 10486
+ 1 10396
= 10397 10488
refl 10394
law 10490
subst 10489 10392 10339 10477 10491
subst 10398 10399 10347 10487 10492
* 10341 1
+ 55 2943
= 10494 10495
spec 2946 221 2947
spec 10496 10339 10497
subst 10344 10394 10347 10493 10498
subst 10344 10347 9966 10391 10499
* 198 1
s 10501
* 10338 10502
* 10341 9956
= 10504 10494
= 9956 1
+ 3225 51
+ 10145 51
= 10508 1
+ 1 3320
spec 8160 1598 8162
+ 1 3365
+ 5 3367
= 10513 8
refl 10512
law 10515
subst 10514 3365 3320 3366 10516
spec 10177 51 10178
subst 10509 10512 10510 10517 10518
subst 10509 10510 10339 10511 10519
s 3225
= 1 10508
+ 3225 0
s 10523
+ 10145 0
s 10525
= 10526 198
add0 3225
law 10528
refl 10524
law 10530
subst 10527 10523 3225 10529 10531
addS 3225 0
law 10533
subst 10509 10524 10521 10532 10534
refl 10507
law 10536
subst 10522 10507 10521 10535 10537
= 9956 198
= 9955 1
* 221 1
* 2942 5
= 10542 1
+ 55 1598
+ 2559 344
= 10545 3254
refl 10544
law 10547
subst 10546 55 1 2620 10548
spec 2945 1 3302
subst 10543 10544 3225 10549 10550
= 9955 64
refl 10501
law 10553
subst 10552 198 221 2627 10554
subst 10540 10541 3225 10551 10555
refl 10502
law 10557
subst 10539 10501 3225 10556 10558
subst 10506 10521 10507 10538 10559
subst 10506 10507 10339 10520 10560
refl 10503
law 10562
subst 10505 10502 10339 10561 10563
* 1 9956
= 9957 10565
s 198
= 3120 1
+ 221 51
+ 2942 51
= 10570 1
+ 51 2597
+ 51 2600
= 10573 221
refl 10572
law 10575
subst 10574 2597 221 2599 10576
spec 3235 51 3238
subst 10571 10572 10338 10577 10578
s 221
= 1 10570
+ 221 0
s 10582
+ 2942 0
s 10584
= 10585 198
add0 221
law 10587
refl 10583
law 10589
subst 10586 10582 221 10588 10590
addS 221 0
law 10592
subst 10571 10583 10580 10591 10593
refl 10569
law 10595
subst 10581 10569 10580 10594 10596
= 3120 198
refl 10567
law 10599
subst 10598 198 221 2627 10600
subst 10568 10580 10569 10597 10601
subst 10568 10569 10338 10579 10602
* 10567 10502
refl 10604
law 10605
subst 10566 10567 10338 10603 10606
subst 9958 10503 10340 10564 10607
subst 9958 10340 9966 10500 10608
subst 9958 9966 9968 10337 10609
subst 9953 198 5 9954 10610
mp 9947 9948 10611
intro 10612
mp 9944 1130 10613
intro 10614
gen 10615
mp 201 9937 10616
intro 10617
dne 10618
intro 10619
gen 10620
mp 352 9936 10621
intro 10622
spec 203 1 1130
spec 1817 1 1818
mp 234 10625 1130
subst 822 1 0 1130 1843
mp 1788 10626 10627
intro 10628
mp 197 10624 10629
intro 10630
gen 10631
mp 343 10623 10632
intro 10633
imp 321 89
all 10635
= 5297 17
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 621 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
* 198 5
spec 305 10647 1130
spec 10646 17 10648
imp 629 89
all 10650
imp 10651 89
spec 10650 1 1130
imp 5304 629
* 386 1
+ 10655 5
= 10656 517
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 4168 10661
imp 10662 89
imp 10663 4581
all 10664
= 314 524
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 312 10670
imp 10671 89
= 524 323
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 312 10677
imp 10678 89
imp 10672 10679
all 10680
all 10681
spec 334 117 1130
spec 10682 17 10683
spec 10665 5 10684
spec 10654 1 10685
mp 321 10686 1130
mp 330 10653 10687
intro 10688
mp 10652 1130 10689
intro 10690
gen 10691
mp 10636 10649 10692
intro 10693
dne 10694
gen 10695
gen 10696
gen 10697
mp 341 10634 10698
intro 10699
mp 320 1130 5443
intro 10701
dne 10702
mp 312 1130 10703
mp 318 1130 1130
intro 10705
intro 10706
mp 320 1130 10707
intro 10708
dne 10709
spec 469 1 1130
= 369 1
= 1 5456
subst 10713 314 132 1130 5467
subst 10712 314 323 5468 10714
mp 324 10711 10715
intro 10716
mp 471 1130 10717
intro 10718
gen 10719
mp 317 10710 10720
intro 10721
dne 10722
mp 327 10704 10723
intro 10724
intro 10725
gen 10726
gen 10727
gen 10728
gen 10729
mp 335 10700 10730
intro 10731
= 294 173
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 292 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 304 10742
all 10743
= 7 173
imp 10745 89
all 10746
imp 10747 89
+ 9938 5
= 10749 0
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10748 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
ind 304
+ 58 0
= 10761 0
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 225 10766
imp 10767 89
spec 10757 0 1130
mp 225 1130 9202
* 198 0
+ 10771 0
= 10772 0
spec 10763 0 1130
* 6 0
+ 10775 0
= 10776 1
mul0 198
law 10778
add0 10771
law 10780
subst 10777 10771 0 10779 10781
mp 10773 10774 10782
intro 10783
mp 10765 10770 10784
intro 10785
mp 10768 10769 10786
intro 10787
mp 10759 10760 10788
+ 576 5
= 10790 288
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 8314 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
mp 298 1130 1130
intro 10801
intro 10802
mp 300 1130 10803
intro 10804
dne 10805
+ 5506 5
= 10807 566
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 8400 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 6 288
imp 10818 89
= 3053 566
imp 10820 89
all 10821
imp 10822 89
+ 576 173
= 10824 288
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10823 10829
imp 10830 89
spec 10815 6 1130
imp 3731 89
imp 10833 3150
imp 1513 10834
spec 215 6 1130
spec 10835 288 10836
mp 4549 10837 1130
mp 10819 10838 1130
mp 10823 1130 10839
+ 293 6
= 10841 173
spec 10826 1 1130
+ 573 173
= 10844 1
s 294
s 5490
= 10847 198
refl 10846
law 10849
subst 10848 294 17 1130 10850
addS 293 5
law 10852
subst 10845 10846 173 10851 10853
mp 10842 10843 10854
intro 10855
mp 10828 10840 10856
intro 10857
mp 10831 10832 10858
intro 10859
mp 10817 1130 10860
intro 10861
+ 576 0
= 10863 288
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 6243 10868
imp 10869 89
spec 10815 0 1130
spec 225 117 1130
mp 6243 1130 10872
* 288 198
+ 10874 0
= 10875 173
spec 10865 198 1130
+ 5930 0
= 10878 1
+ 293 288
= 5776 1
+ 64 1
+ 64 173
= 10882 10883
= 1 566
= 1 173
refl 6
law 10887
subst 10886 6 288 1130 10888
refl 288
law 10890
subst 10885 288 6 10889 10891
+ 58 6
refl 10893
law 10894
subst 10884 6 288 10892 10895
subst 10881 10841 173 10854 10896
mulS 288 1
law 10898
add0 10874
law 10900
subst 10879 10874 10880 10899 10901
subst 10879 10880 173 10897 10902
mp 10876 10877 10903
intro 10904
mp 10867 10873 10905
intro 10906
mp 10870 10871 10907
intro 10908
mp 10817 1130 10909
intro 10910
mp 10819 10862 10911
intro 10912
dne 10913
mp 10817 1130 10914
intro 10915
gen 10916
mp 297 10806 10917
intro 10918
dne 10919
intro 10920
mp 300 1130 5666
intro 10922
dne 10923
mp 292 10921 10924
mp 10800 1130 10925
intro 10926
gen 10927
mp 303 1130 10928
intro 10929
dne 10930
intro 10931
gen 10932
mp 10744 10789 10933
gen 10934
mp 306 10732 10935
intro 10936
imp 3155 273
imp 234 10938
all 10939
imp 10940 277
imp 10941 89
imp 10942 89
imp 234 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 285 10948
all 10949
= 8 0
imp 10951 89
all 10952
imp 10953 89
imp 10954 273
imp 234 10955
all 10956
imp 10957 205
imp 10958 89
imp 10959 89
imp 234 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
ind 285
= 59 173
imp 10967 89
all 10968
imp 10969 89
imp 10954 10970
imp 234 10971
all 10972
imp 107 89
imp 10973 10974
imp 10975 89
imp 10976 89
imp 225 10977
imp 10978 89
spec 10963 198 1130
= 221 0
imp 10981 89
all 10982
imp 10983 89
spec 186 0 1130
spec 1420 1 1421
spec 1419 0 10986
mp 234 10987 1130
mp 10954 10988 1130
mp 10984 10985 10989
intro 10990
dne 10991
intro 10992
intro 10993
gen 10994
mp 10973 1130 10995
mp 107 10996 5279
intro 10997
mp 10976 10770 10998
intro 10999
mp 10979 10980 11000
intro 11001
mp 10965 10966 11002
= 8 566
imp 11004 89
all 11005
imp 11006 89
imp 11007 273
imp 234 11008
all 11009
imp 11010 1978
imp 11011 89
imp 11012 89
imp 234 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
* 5 173
= 221 11019
imp 11020 89
all 11021
imp 11022 89
* 17 288
= 59 11024
imp 11025 89
all 11026
imp 11027 89
imp 3155 11028
imp 234 11029
all 11030
= 118 11019
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
imp 11031 11036
imp 11037 89
imp 11038 89
imp 11023 11039
imp 11040 89
spec 11016 3312 1130
= 221 173
imp 11043 89
all 11044
imp 11045 89
spec 241 1 1130
spec 240 6 11047
mp 234 11048 1130
spec 225 5 1130
mp 11046 11049 11050
mp 11023 1130 11051
imp 10886 89
= 70 153
imp 11054 89
all 11055
imp 11056 89
imp 1206 11057
spec 254 1 1130
spec 253 5 11059
spec 11058 173 11060
imp 368 421
imp 234 11062
spec 11063 1 1130
mp 234 11064 1130
spec 256 17 3506
spec 214 173 2284
mp 3155 11067 1130
mp 11053 11068 1130
mp 292 11066 11069
mp 269 11065 11070
mp 273 11061 11071
mp 11028 1130 11072
intro 11073
= 64 11019
spec 11026 5 1130
= 1805 11024
subst 822 1 173 1130 1843
* 1 288
= 293 11079
spec 66 173 1130
spec 11080 5 11081
subst 11077 173 1 11078 11082
mp 11075 11076 11083
intro 11084
mp 11028 1130 11085
intro 11086
mp 11053 11074 11087
intro 11088
dne 11089
intro 11090
intro 11091
gen 11092
mp 11031 1130 11093
= 8 11019
imp 11095 89
all 11096
imp 11097 89
spec 2369 1 2370
spec 6187 3312 11099
mp 126 11100 1130
spec 264 1 1130
spec 263 6 11102
mp 11046 11103 11050
mp 11098 11101 11104
mp 11035 11094 11105
intro 11106
mp 11038 11052 11107
intro 11108
mp 11041 11042 11109
intro 11110
intro 11111
mp 126 1130 1130
intro 11113
intro 11114
mp 278 1130 11115
intro 11116
dne 11117
mp 126 11112 11118
intro 11119
mp 276 1130 1130
intro 11121
intro 11122
mp 278 1130 11123
intro 11124
dne 11125
mp 276 11120 11126
intro 11127
mp 279 1130 1130
intro 11129
intro 11130
mp 281 1130 11131
intro 11132
dne 11133
mp 279 11128 11134
intro 11135
mp 281 1130 4511
intro 11137
dne 11138
mp 234 11136 11139
intro 11140
mp 282 11141 1130
mp 11018 1130 11142
intro 11143
gen 11144
mp 284 1130 11145
intro 11146
dne 11147
intro 11148
gen 11149
mp 10950 11003 11150
gen 11151
mp 287 10937 11152
intro 11153
+ 6734 1
= 11155 69
imp 11156 89
all 11157
imp 11158 89
= 25 6734
imp 11160 89
all 11161
imp 11162 89
= 118 7545
imp 11164 89
all 11165
imp 11166 89
+ 7545 1
= 11168 5
imp 11169 89
all 11170
imp 11171 89
imp 11172 126
imp 11167 11173
spec 6188 3252 6189
spec 11174 59 11175
= 5 3252
spec 6035 3252 6036
= 1 6734
refl 3252
law 11180
subst 11179 3252 5 1845 11181
mp 11177 11178 11182
mp 11163 11176 11183
= 11168 153
imp 11185 89
all 11186
imp 11187 89
imp 234 11188
imp 2046 11189
= 152 1939
imp 11191 89
all 11192
imp 11193 89
imp 113 11194
imp 2050 11195
all 11196
spec 1972 5 1973
spec 11197 51 11198
spec 11190 1 11199
mp 1934 11200 1984
mp 234 11201 1130
mp 11159 11184 11202
intro 11203
gen 11204
gen 11205
mp 265 11154 11206
intro 11207
+ 3575 1
= 11209 2600
imp 11210 89
all 11211
imp 11212 89
= 7425 18
imp 11214 89
all 11215
imp 11216 89
imp 11217 6185
all 11218
spec 171 5 1130
spec 11219 1 11220
spec 169 51 11221
= 174 2600
imp 11223 89
all 11224
imp 11225 89
= 11209 173
imp 11227 89
all 11228
imp 11229 89
+ 2953 1
= 11231 288
imp 11232 89
all 11233
imp 11234 89
= 11231 5
imp 11236 89
all 11237
imp 11238 89
imp 1513 11239
imp 11235 11240
+ 2958 1
= 11242 17
imp 11243 89
all 11244
imp 11245 89
= 11242 5
imp 11247 89
all 11248
imp 11249 89
imp 113 11250
imp 11246 11251
all 11252
spec 130 2600 1130
spec 11253 6 11254
spec 11241 2597 11255
= 2600 6
imp 3733 11239
spec 115 2600 1130
spec 11258 6 11259
subst 10886 6 2942 3748 10888
subst 3733 2942 6 11261 3580
mp 11257 11260 11262
mp 11230 11256 11263
= 7 2600
imp 11265 89
all 11266
imp 11267 89
spec 1730 2597 1735
mp 178 11269 1130
= 198 2597
spec 2592 2597 2593
subst 2601 2597 221 2599 2617
subst 2591 221 2597 11273 2627
mp 11271 11272 11274
mp 11268 11270 11275
mp 11226 11264 11276
mp 11213 11222 11277
intro 11278
gen 11279
gen 11280
mp 258 11208 11281
intro 11282
= 2777 353
imp 11284 89
all 11285
imp 11286 89
* 117 64
= 11288 69
spec 11285 64 1130
* 132 1802
= 11291 1
* 243 5
* 1939 17
= 11294 1805
refl 11293
law 11296
subst 11295 243 17 1130 11297
= 1 11294
spec 8040 1 8041
spec 7588 5 11300
subst 11299 11293 11288 11301 11297
subst 11292 11293 69 11298 11302
mp 11289 11290 11303
intro 11304
mp 11287 1130 11305
intro 11306
gen 11307
mp 246 1130 11308
intro 11309
dne 11310
intro 11311
gen 11312
gen 11313
gen 11314
mp 255 11283 11315
intro 11316
+ 850 1
= 11318 69
imp 11319 89
all 11320
imp 11321 89
= 11318 5
imp 11323 89
all 11324
imp 11325 89
imp 11326 234
imp 854 11327
spec 1420 850 1421
spec 11328 59 11329
= 51 850
imp 1782 234
spec 115 51 1130
spec 11332 850 11333
mp 11331 11334 3421
mp 854 11330 11335
= 11318 153
imp 11337 89
all 11338
imp 11339 89
imp 234 11340
imp 498 11341
= 6254 1939
imp 11343 89
all 11344
imp 11345 89
imp 113 11346
imp 364 11347
all 11348
spec 6269 5 6270
spec 11349 51 11350
spec 11342 1 11351
mp 230 11352 1130
mp 234 11353 1130
mp 11322 11336 11354
intro 11355
intro 11356
gen 11357
gen 11358
mp 242 11317 11359
intro 11360
imp 102 225
spec 180 0 1130
spec 11362 1 11363
mp 102 11364 1794
gen 11365
mp 226 11361 11366
intro 11367
spec 1733 1 1734
spec 2584 5 11369
spec 5013 1 5014
mp 113 11371 1130
mp 192 11372 1130
mp 191 11370 11373
mp 209 11374 1130
mp 2497 2498 11375
intro 11376
dne 11377
intro 11378
intro 11379
gen 11380
gen 11381
mp 220 11368 11382
intro 11383
mp 197 10624 1130
spec 910 1 1130
+ 566 5
= 11387 1
= 1 138
refl 140
law 11390
subst 11389 140 17 1130 11391
subst 1349 17 140 11392 1455
= 11387 133
+ 51 4313
+ 117 198
+ 132 6
= 1 11397
= 11397 1
+ 117 221
+ 132 2942
= 11401 1
+ 51 118
+ 51 4106
= 11404 221
spec 2955 1 2956
refl 11403
law 11407
subst 11405 118 4313 11406 11408
+ 132 221
+ 51 133
= 11410 11411
spec 7125 51 7126
spec 11412 1 11413
subst 11402 11403 11395 11409 11414
= 11397 133
refl 11396
law 11417
subst 11416 198 221 2627 11418
subst 11399 11400 11395 11415 11419
subst 11398 11396 11395 11420 11418
+ 2918 1
+ 2920 5
= 11423 1
+ 2920 1
= 11425 11411
spec 3236 117 3237
spec 11426 1 11427
subst 11424 11403 11395 11409 11428
= 11387 13
refl 670
law 11431
subst 11430 288 2918 2977 11432
subst 11388 11422 11395 11429 11433
subst 11388 11395 11396 11421 11434
subst 11394 198 5 9954 11435
subst 11388 140 17 11393 11436
mp 1647 11386 11437
intro 11438
mp 912 1130 11439
intro 11440
gen 11441
mp 201 11385 11442
intro 11443
dne 11444
mp 1650 1130 11445
intro 11446
= 117 1
= 117 118
= 1 2961
refl 3734
law 11451
subst 11450 3734 17 9600 11452
subst 11449 0 1 10627 11453
subst 11448 25 5 1130 11454
mp 37 1130 11455
intro 11456
dne 11457
mp 1650 1130 11458
intro 11459
mp 197 11447 11460
intro 11461
dne 11462
mp 1650 1130 11463
intro 11464
gen 11465
mp 112 1130 11466
intro 11467
dne 11468
intro 11469
intro 11470
gen 11471
gen 11472
mp 216 11384 11473
intro 11474
= 8 173
imp 11476 89
all 11477
imp 11478 89
imp 777 11479
all 11480
imp 211 11481
all 11482
imp 102 89
imp 11484 10954
all 11485
ind 211
mp 102 1130 1794
intro 11488
dne 11489
intro 11490
gen 11491
mp 11486 11487 11492
= 25 288
imp 11494 89
all 11495
imp 11496 89
spec 179 17 1457
spec 1979 1 1130
= 567 6
imp 11500 89
all 11501
imp 11502 89
imp 640 11503
spec 180 17 1130
spec 11504 1 11505
mp 126 11506 1130
subst 1609 198 5 9954 11507
mp 1650 1130 11508
intro 11509
mp 277 11499 11510
mp 269 11498 11511
subst 11007 198 5 9954 11512
mp 11497 1130 11513
intro 11514
gen 11515
mp 201 11385 11516
intro 11517
dne 11518
mp 11479 1130 11519
intro 11520
spec 102 6 1130
subst 3155 0 1 10627 11522
mp 11479 1130 11523
intro 11524
mp 197 11521 11525
intro 11526
dne 11527
intro 11528
gen 11529
intro 11530
gen 11531
mp 11483 11493 11532
mp 212 11475 11533
intro 11534
= 198 0
imp 11536 89
= 6 198
imp 11538 89
all 11539
imp 11540 89
imp 11537 11541
imp 203 11542
all 11543
= 0 0
imp 11545 89
= 0 198
imp 11547 89
all 11548
imp 11549 89
imp 11546 11550
ind 203
mp 11545 1130 1829
intro 11553
dne 11554
intro 11555
mp 11551 11552 11556
= 198 198
spec 11539 1 1130
refl 198
law 11560
mp 11558 11559 11561
intro 11562
intro 11563
intro 11564
gen 11565
mp 11544 11557 11566
mp 204 11535 11567
intro 11568
mp 191 11370 1130
spec 115 1 1130
spec 114 5 11571
subst 1018 5 1 1130 2271
mp 822 11572 11573
mp 209 11570 11574
mp 2497 2498 11575
intro 11576
intro 11577
gen 11578
gen 11579
mp 195 11569 11580
intro 11581
nz 1
law 11583
+ 5 198
= 11585 2605
+ 1 6
= 11587 2603
= 6 0
imp 11588 11589
+ 1 173
= 11591 13
= 173 5
imp 11592 11593
all 11594
spec 46 198 1130
spec 11595 0 11596
spec 11590 5 11597
+ 17 6
= 11599 1
= 1 3734
refl 2605
law 11602
subst 11601 2605 5 3738 11603
subst 9216 5 2605 11604 1130
+ 17 2942
= 11606 1
spec 3566 1 3572
subst 11607 3234 9213 9223 11608
= 11599 25
refl 11585
law 11611
subst 11610 198 221 2627 11612
subst 11600 8159 9213 11609 11613
subst 11600 9213 7 9231 11614
subst 11600 7 2605 11605 11615
mp 11586 11598 11616
mp 11536 11584 11617
mp 89 1130 11618
intro 11619
gen 11620
mp 184 1130 11621
intro 11622
dne 11623
intro 11624
gen 11625
mp 187 11582 11626
intro 11627
spec 1726 1 1130
+ 288 5
= 11630 198
= 1 140
refl 25
law 11633
subst 11632 25 5 1130 11634
subst 1018 5 25 11635 2271
= 11630 1
+ 51 42
s 25
s 140
= 1 11640
= 11640 1
+ 42 51
+ 5 117
+ 11644 51
= 11645 1
+ 1 3676
spec 8160 17 8162
+ 1 3575
+ 5 2953
= 11650 8
refl 11649
law 11652
subst 11651 3575 3676 9595 11653
+ 11644 1
= 11655 3568
spec 22 17 6681
spec 11656 51 11657
subst 11646 11649 11647 11654 11658
subst 11646 11647 11638 11648 11659
s 42
= 1 11645
+ 42 0
s 11663
+ 11644 0
s 11665
= 11666 198
add0 42
law 11668
refl 11664
law 11670
subst 11667 11663 42 11669 11671
addS 42 0
law 11673
subst 11646 11664 11661 11672 11674
refl 11643
law 11676
subst 11662 11643 11661 11675 11677
= 11640 198
spec 4314 1 4315
refl 11639
law 11681
subst 11679 25 42 11680 11682
subst 11642 11661 11643 11678 11683
subst 11642 11643 11638 11660 11684
subst 11641 11639 11638 11685 11682
+ 2918 5
= 11687 1
+ 51 140
= 11689 221
refl 3565
law 11691
subst 11690 25 42 11680 11692
= 11422 11403
spec 3236 17 3237
spec 11694 1 11695
subst 11688 3565 11638 11693 11696
= 11630 13
refl 174
law 11699
subst 11698 173 3676 9610 11700
subst 11637 3689 11638 11697 11701
subst 11637 11638 11639 11686 11702
subst 11631 25 5 11636 11703
mp 175 11629 11704
intro 11705
mp 1728 1130 11706
intro 11707
gen 11708
mp 112 1130 11709
intro 11710
dne 11711
intro 11712
gen 11713
gen 11714
mp 181 11628 11715
intro 11716
spec 135 1 1130
+ 118 5
= 11719 18
= 7425 118
= 4106 117
imp 11721 11722
= 3921 8
= 3920 5
imp 11724 11725
all 11726
spec 40 118 1130
spec 11727 17 11728
spec 11723 5 11729
+ 4106 17
= 11731 1
+ 1 11644
+ 138 5
= 1 11734
= 11734 1
+ 17 132
+ 11737 5
= 11738 1
+ 5 4313
spec 32 117 6984
+ 17 4106
= 11742 25
refl 3568
law 11744
subst 11743 118 4313 11406 11745
+ 11737 1
+ 17 133
= 11747 11748
spec 3588 117 3589
spec 11749 1 11750
subst 11739 3568 11740 11746 11751
subst 11739 11740 11733 11741 11752
= 11734 13
spec 2955 5 2956
refl 164
law 11756
subst 11754 140 11644 11755 11757
subst 11736 11655 11733 11753 11758
subst 11735 164 11733 11759 11757
+ 4313 5
+ 5 132
+ 11762 17
= 11763 1
+ 1 140
+ 5 138
= 11766 8
refl 11765
law 11768
subst 11767 140 11644 11755 11769
+ 11762 1
= 11771 7134
spec 22 117 6681
spec 11772 5 11773
subst 11764 11765 11733 11770 11774
= 11731 42
refl 11719
law 11777
subst 11776 118 4313 11406 11778
subst 11732 11761 11733 11775 11779
subst 11732 11733 164 11760 11780
subst 11732 164 18 1130 11781
mp 11720 11730 11782
mp 119 11718 11783
intro 11784
mp 137 1130 11785
intro 11786
gen 11787
mp 167 1130 11788
intro 11789
dne 11790
intro 11791
gen 11792
gen 11793
gen 11794
mp 172 11717 11795
intro 11796
= 2859 151
imp 11798 89
all 11799
imp 11800 89
= 2871 2697
imp 11802 89
all 11803
imp 11804 89
+ 2765 2777
+ 2697 11806
= 11807 151
spec 11803 11806 1130
+ 2770 64
+ 2716 11810
= 11811 7824
= 1 6525
refl 480
law 11814
subst 11813 480 132 1130 11815
subst 5458 132 480 11816 5460
* 6525 5
+ 2770 11818
+ 2716 11819
* 6525 1
= 11820 11821
= 1 4106
refl 118
law 11824
subst 11823 118 17 1130 11825
subst 1349 17 118 11826 1455
= 11820 1
+ 2765 7472
+ 6566 11829
+ 64 11830
* 480 118
* 6525 4106
= 1 11833
= 11833 1
+ 5 369
* 11836 4313
+ 17 517
* 11838 11762
= 11839 1
+ 64 2765
+ 6566 7472
+ 11841 11842
+ 1802 2770
* 132 517
+ 6585 11845
+ 11844 11846
= 11847 1
+ 2765 11842
+ 64 11849
+ 2770 11846
+ 1802 11851
= 11852 7376
+ 2770 6612
+ 6585 2771
= 11854 11855
spec 9653 6566 9654
spec 11856 7472 11857
refl 11850
law 11859
subst 11853 11849 11830 11858 11860
+ 11844 1
+ 1802 2771
= 11862 11863
spec 7492 2765 7493
spec 11864 11842 11865
subst 11848 11850 11831 11861 11866
* 5 4313
* 369 4313
+ 11868 11869
* 17 11762
* 517 11762
+ 11871 11872
= 11873 1
+ 11841 11869
+ 11844 11872
= 11876 11862
= 11872 1
+ 3818 2697
+ 3840 2716
= 11880 1
+ 6566 2697
+ 6585 2716
= 11883 6612
spec 7199 117 7200
refl 11882
law 11886
subst 11884 2697 7472 11885 11887
+ 1 2716
= 11880 11889
refl 11879
law 11891
subst 11890 3818 6566 7201 11892
subst 11881 11882 11842 11888 11893
* 517 8
+ 3840 7198
= 11895 11896
* 524 8
* 524 5
+ 11899 9771
= 11898 11900
all 11901
spec 74 369 1130
spec 11902 1 11903
spec 11897 117 11904
subst 11878 11879 11842 11894 11905
refl 11875
law 11907
subst 11877 11869 11842 11906 11908
+ 1 11872
= 11873 11910
= 11871 1
+ 59 2765
+ 69 2770
= 11914 2772
refl 11913
law 11916
subst 11915 59 64 1808 11917
spec 6748 1 6749
spec 72 117 11919
subst 11912 11913 11841 11918 11920
refl 11870
law 11922
subst 11911 11868 11841 11921 11923
subst 11874 11875 11843 11909 11924
* 11838 1
+ 70 7198
= 11926 11927
* 140 1
+ 243 59
= 11929 11930
all 11931
spec 80 5 1130
spec 11932 369 11933
spec 11928 4313 11934
subst 11840 11870 11843 11925 11935
subst 11840 11843 11831 11867 11936
* 11836 118
* 11838 4106
= 11939 11926
refl 11938
law 11941
subst 11940 118 4313 11406 11942
* 1 4106
= 11833 11944
spec 6835 5 6836
refl 11832
law 11947
subst 11945 480 11836 11946 11948
subst 11835 11938 11837 11943 11949
subst 11835 11837 11831 11937 11950
subst 11834 11832 11831 11951 11948
+ 6566 2765
+ 64 11953
+ 7472 11954
+ 6585 2770
+ 1802 11956
+ 11845 11957
= 11958 1
+ 7472 11953
+ 64 11960
+ 11845 11956
+ 1802 11962
= 11963 7376
= 11962 1
+ 7472 2765
+ 6566 11966
+ 11845 2770
+ 6585 11968
= 11969 6612
+ 11845 1
+ 1 11845
= 11971 11972
spec 15 7472 1130
spec 11973 2765 11974
refl 11967
law 11976
subst 11970 11966 11829 11975 11977
+ 11845 6612
+ 6585 11971
= 11979 11980
* 369 524
+ 11982 8
+ 11982 1
+ 5 11984
= 11983 11985
all 11986
spec 34 7472 1130
spec 11987 6566 11988
spec 11981 2765 11989
subst 11965 11967 11830 11978 11990
refl 11961
law 11992
subst 11964 11960 11830 11991 11993
+ 11845 7376
+ 1802 11971
= 11995 11996
spec 11987 64 11988
spec 11997 11953 11998
subst 11959 11961 11831 11994 11999
* 480 1
+ 2765 12001
+ 7472 12002
+ 11845 11819
= 12004 11971
= 11819 1
+ 64 6566
+ 2765 12007
+ 1802 6585
+ 2770 12009
= 12010 1
+ 2765 6566
+ 64 12012
+ 2770 6585
+ 1802 12014
= 12015 7376
spec 2773 6566 2774
refl 12013
law 12018
subst 12016 12012 11953 12017 12019
+ 2770 7376
= 12021 11863
spec 9653 64 9654
spec 12022 6566 12023
subst 12011 12013 11954 12020 12024
= 11819 2771
= 11818 1
* 11836 1
* 11838 5
= 12029 1
+ 59 3818
+ 69 3840
= 12032 1
+ 64 3818
+ 1802 3840
= 12035 7376
refl 12034
law 12037
subst 12036 3818 6566 7201 12038
= 12032 7205
refl 12031
law 12041
subst 12040 59 64 1808 12042
subst 12033 12034 12007 12039 12043
spec 11928 1 11934
subst 12030 12031 12007 12044 12045
= 11818 64
refl 12001
law 12048
subst 12047 480 11836 11946 12049
subst 12027 12028 12007 12046 12050
refl 12002
law 12052
subst 12026 12001 12007 12051 12053
subst 12006 12008 11954 12025 12054
refl 12003
law 12056
subst 12005 12002 11954 12055 12057
+ 1 11819
= 11820 12059
+ 2697 12002
refl 12061
law 12062
subst 12060 2697 7472 11885 12063
subst 11828 12003 11955 12058 12064
subst 11828 11955 11831 12000 12065
subst 11828 11831 11832 11952 12066
subst 11822 118 17 11827 12067
subst 11812 480 132 11817 12068
mp 11808 11809 12069
intro 12070
mp 11805 1130 12071
intro 12072
gen 12073
mp 121 1130 12074
intro 12075
dne 12076
mp 11801 1130 12077
intro 12078
gen 12079
mp 136 1130 12080
intro 12081
dne 12082
intro 12083
intro 12084
gen 12085
gen 12086
gen 12087
gen 12088
mp 163 11797 12089
intro 12090
+ 369 117
+ 12092 1
= 12093 138
imp 12094 89
all 12095
imp 12096 89
+ 517 132
+ 12098 1
= 12099 12092
imp 12100 89
all 12101
imp 12102 89
+ 12092 8
= 12104 138
spec 12101 8 1130
+ 12098 18
= 12107 4313
+ 6525 1
= 12107 12109
= 12107 1
+ 117 369
+ 5 12112
+ 1 12113
+ 480 118
+ 6525 4106
= 1 12116
= 12116 1
+ 11836 4313
+ 11838 11762
= 12120 1
+ 1 12112
+ 5 12122
spec 32 12112 6984
+ 369 4313
+ 5 12125
+ 517 11762
+ 17 12127
= 12128 25
= 12127 1
+ 1 12092
+ 5 12098
= 12132 8
spec 6835 117 6836
refl 12131
law 12135
subst 12133 12092 12112 12134 12136
+ 517 8
+ 5 2068
= 12138 12139
+ 524 8
+ 5 4026
= 12141 12142
all 12143
spec 34 369 1130
spec 12144 1 12145
spec 12140 117 12146
subst 12130 12131 12122 12137 12147
refl 12126
law 12149
subst 12129 12125 12122 12148 12150
+ 11838 1
+ 17 2068
= 12152 12153
spec 3588 369 3589
spec 12154 4313 12155
subst 12121 12126 12123 12151 12156
subst 12121 12123 12114 12124 12157
+ 11836 118
+ 11838 4106
= 12160 12152
refl 12159
law 12162
subst 12161 118 4313 11406 12163
+ 1 4106
= 12116 12165
refl 12115
law 12167
subst 12166 480 11836 11946 12168
subst 12118 12159 12119 12164 12169
subst 12118 12119 12114 12158 12170
subst 12117 12115 12114 12171 12168
+ 12112 13
+ 132 517
+ 12174 6690
= 12175 1
+ 1 11836
+ 117 12177
+ 5 11838
+ 132 12179
= 12180 1
+ 117 11836
+ 1 12182
+ 132 11838
+ 5 12184
= 12185 8
+ 132 25
= 12187 11748
spec 7125 5 7126
spec 12188 369 12189
refl 12183
law 12191
subst 12186 12182 12113 12190 12192
spec 7135 11836 7136
subst 12181 12183 12114 12193 12194
+ 369 13
+ 117 12196
+ 517 6690
+ 132 12198
= 12199 133
= 12198 1
+ 1 480
+ 5 6525
= 12203 8
refl 12202
law 12205
subst 12204 480 11836 11946 12206
spec 12140 5 12146
subst 12201 12202 12177 12207 12208
refl 12197
law 12210
subst 12200 12196 12177 12209 12211
+ 12174 1
+ 132 2068
= 12213 12214
+ 480 1
= 12216 7122
all 12217
spec 23 117 1130
spec 12218 369 12219
spec 12215 13 12220
subst 12176 12197 12178 12212 12221
subst 12176 12178 12114 12195 12222
+ 12112 8
+ 12174 18
= 12225 12213
refl 12224
law 12227
subst 12226 8 13 6930 12228
+ 1 18
= 12107 12230
refl 12104
law 12232
subst 12231 12092 12112 12134 12233
subst 12111 12224 12173 12229 12234
subst 12111 12173 12114 12223 12235
subst 12111 12114 12115 12172 12236
subst 12110 118 17 11827 12237
subst 12108 480 132 11817 12238
mp 12105 12106 12239
intro 12240
mp 12103 1130 12241
intro 12242
gen 12243
mp 121 1130 12244
intro 12245
dne 12246
mp 12097 1130 12247
intro 12248
gen 12249
mp 136 1130 12250
intro 12251
dne 12252
intro 12253
intro 12254
gen 12255
gen 12256
gen 12257
gen 12258
mp 150 12091 12259
intro 12260
= 7133 17
spec 1960 8 1130
+ 369 18
= 12264 1
= 12264 13
= 1 3920
subst 12267 4106 117 1130 4113
refl 117
law 12269
subst 1377 117 4106 12268 12270
+ 1 11762
+ 3920 5
= 1 12273
= 12273 1
+ 4310 5
= 12276 1
+ 5 2954
spec 32 132 6984
+ 17 480
= 12280 25
spec 6897 1 6898
refl 7134
law 12283
subst 12281 133 2954 12282 12284
+ 4310 1
+ 17 1958
= 12286 12287
spec 3588 132 3589
spec 12288 1 12289
subst 12277 7134 12278 12285 12290
subst 12277 12278 12272 12279 12291
= 12273 13
spec 6897 5 6898
refl 7425
law 12295
subst 12293 4106 11762 12294 12296
subst 12275 11771 12272 12292 12297
subst 12274 7425 12272 12298 12296
+ 132 13
+ 369 6690
= 12301 1
+ 5 3920
= 12303 8
refl 12165
law 12305
subst 12304 4106 11762 12294 12306
all 12140
spec 34 132 1130
spec 12308 1 12309
spec 7124 5 12310
subst 12302 12165 12272 12307 12311
= 12264 1958
refl 7133
law 12314
subst 12313 8 13 6930 12315
subst 12265 12300 12272 12312 12316
subst 12265 12272 7425 12299 12317
subst 12266 4106 117 12271 12318
subst 12265 118 17 11827 12319
mp 12262 12263 12320
intro 12321
mp 1962 1130 12322
intro 12323
gen 12324
mp 121 1130 12325
intro 12326
dne 12327
mp 6185 1130 12328
intro 12329
gen 12330
mp 121 1130 12331
intro 12332
dne 12333
intro 12334
intro 12335
gen 12336
gen 12337
gen 12338
mp 131 12261 12339
intro 12340
= 2605 1
spec 111 0 1130
= 3734 1
subst 12344 5 1 1130 3738
mp 12342 12343 12345
intro 12346
intro 12347
gen 12348
gen 12349
mp 116 12341 12350
intro 12351
= 2597 198
spec 105 51 1130
= 1 6
subst 12355 198 221 2627 11561
subst 2602 221 198 12356 2599
mp 12353 12354 12357
intro 12358
gen 12359
mp 108 12352 12360
intro 12361
spec 100 1 1130
spec 3 1 1130
mp 3 12363 12364
intro 12365
gen 12366
mp 103 12362 12367
intro 12368
= 2603 1
spec 95 0 1130
mp 12370 12371 2609
intro 12372
gen 12373
mp 98 12369 12374
intro 12375
spec 90 51 1130
mp 53 12377 3256
intro 12378
gen 12379
mp 93 12376 12380
intro 12381
* 69 198
* 5 198
* 17 12384
= 12383 12385
imp 84 12386
all 12387
* 59 0
* 1 0
* 5 12390
= 12389 12391
ind 84
* 69 0
= 12394 1
* 5 0
= 2392 70
= 1 12396
mul0 1
law 12399
refl 12390
law 12401
subst 12398 12390 0 12400 12402
refl 12396
law 12404
subst 12397 0 12390 12403 12405
= 1 2392
mul0 5
law 12408
subst 12407 12396 0 12409 12405
subst 1788 12396 12391 12406 12410
mul0 59
law 12412
subst 12395 0 12391 12411 12413
mp 12392 12393 12414
* 353 6
= 12416 1
+ 82 69
* 353 5
+ 12419 353
= 12420 1
+ 83 69
+ 9878 353
= 12423 1
+ 59 5
* 17 12425
+ 69 17
* 117 12427
= 12428 243
* 17 6
= 1 12430
mulS 5 1
law 12432
refl 12384
law 12434
subst 12431 12384 12425 12433 12435
refl 12426
law 12437
subst 12429 12425 12384 12436 12438
= 1 12428
+ 69 1
* 117 12441
+ 9878 243
= 12442 12443
spec 7558 59 7559
spec 12444 5 12445
subst 12440 12426 12422 12446 12438
subst 12424 12426 12385 12439 12447
= 12420 9022
refl 12418
law 12450
subst 12449 82 83 1130 12451
subst 12421 12422 12385 12448 12452
mulS 69 1
law 12454
subst 12417 12418 12385 12453 12455
intro 12456
gen 12457
mp 12388 12415 12458
gen 12459
gen 12460
mp 87 12382 12461
intro 12462
+ 117 17
* 12464 5
= 12465 1
* 1 18
* 5 12464
= 12468 1
+ 1805 64
+ 2765 1802
= 12471 1
+ 70 64
+ 153 1802
= 12474 2340
spec 66 1 1130
spec 65 5 12476
refl 12473
law 12478
subst 12475 64 59 12477 12479
+ 1 1802
= 12471 12481
spec 65 17 12476
refl 12470
law 12484
subst 12482 1805 70 12483 12485
subst 12472 12473 77 12480 12486
* 5 118
+ 2765 59
= 12488 12489
spec 73 17 3263
spec 12490 5 12491
subst 12469 12470 77 12487 12492
* 12464 1
* 1 12464
= 12494 12495
spec 66 18 1130
spec 12496 1 12497
subst 12466 12467 77 12493 12498
gen 12499
gen 12500
gen 12501
mp 81 12463 12502
intro 12503
* 17 11585
* 17 198
+ 69 12506
= 12505 12507
imp 72 12508
all 12509
* 5 2603
+ 59 12396
= 12511 12512
ind 72
* 17 2605
= 12515 1
= 69 1
+ 59 0
+ 69 0
= 12519 12441
refl 12518
law 12521
subst 12520 0 12396 12410 12522
= 1 12519
add0 59
law 12525
subst 12524 12518 59 12526 12522
subst 12517 12518 12512 12523 12527
= 12515 70
refl 12511
law 12530
subst 12529 2603 1 2609 12531
subst 12516 59 12512 12528 12532
mp 12513 12514 12533
* 117 11599
= 12535 1
* 17 9
s 18
* 117 12538
= 12539 1
+ 68 17
* 117 18
+ 12542 117
= 12543 1
+ 71 17
+ 353 153
+ 12546 117
= 12547 1
+ 70 17
+ 69 12549
+ 153 117
+ 353 12551
= 12552 1890
* 117 6
= 1 12554
mulS 17 1
law 12556
refl 12506
law 12558
subst 12555 12506 12549 12557 12559
refl 12550
law 12561
subst 12553 12549 12506 12560 12562
+ 12546 1
+ 353 2340
= 12564 12565
+ 1899 5
+ 12567 1
+ 1899 8
= 12568 12569
all 12570
spec 23 69 1130
spec 12571 70 12572
spec 12566 17 12573
subst 12548 12550 12507 12563 12574
= 12543 4313
refl 12541
law 12577
subst 12576 68 71 1130 12578
subst 12544 12545 12507 12575 12579
mulS 17 8
law 12581
subst 12540 12541 12507 12580 12582
= 12535 243
addS 5 1
law 12585
refl 12505
law 12587
subst 12584 11585 9 12586 12588
subst 12536 12537 12507 12583 12589
intro 12590
gen 12591
mp 12510 12534 12592
gen 12593
gen 12594
mp 75 12504 12595
intro 12596
= 12384 10647
imp 65 12598
all 12599
= 12390 48
ind 65
= 12396 1
subst 2431 48 0 2429 2433
subst 12603 0 48 12604 12400
mp 12601 12602 12605
= 12430 1
= 12427 1
+ 64 5
* 6 17
= 1 12610
spec 62 1 1130
spec 61 5 12612
refl 10647
law 12614
subst 12611 10647 12609 12613 12615
= 12427 42
refl 12425
law 12618
subst 12617 59 64 1130 12619
subst 12608 12609 10647 12616 12620
subst 12607 12425 10647 12621 12433
intro 12622
gen 12623
mp 12600 12606 12624
gen 12625
mp 67 12597 12626
intro 12627
* 6 198
+ 12384 198
= 12629 12630
imp 61 12631
all 12632
+ 12390 0
= 10771 12634
ind 61
= 10775 1
+ 12396 0
= 1 12638
add0 12390
law 12640
refl 12634
law 12642
subst 12639 12634 12390 12641 12643
subst 1788 12390 12634 12644 12403
subst 12637 0 12634 12645 10779
mp 12635 12636 12646
* 173 6
= 12648 1
+ 9443 173
= 12650 1
+ 60 6
+ 69 5
+ 12653 173
= 12654 1
+ 60 5
s 12656
+ 12653 17
s 12658
= 12659 1
+ 12425 1
s 12661
+ 12427 5
s 12663
= 12664 1
+ 12425 198
+ 12427 6
= 12667 11587
refl 12666
law 12669
subst 12668 12425 12384 12436 12670
= 1 12667
addS 12425 1
law 12673
subst 12672 12666 12662 12674 12670
subst 12665 12666 12630 12671 12675
= 12659 198
+ 12653 1
+ 12441 5
= 12678 12679
+ 450 1
+ 1890 5
= 12681 12682
all 12683
spec 29 59 1130
spec 12684 1 12685
spec 12680 5 12686
refl 12657
law 12688
subst 12677 12656 12661 12687 12689
subst 12660 12662 12630 12676 12690
addS 60 5
law 12692
subst 12655 12657 12630 12691 12693
= 12650 11591
subst 12695 58 60 1130 10895
subst 12651 12652 12630 12694 12696
mulS 6 1
law 12698
subst 12649 10893 12630 12697 12699
intro 12700
gen 12701
mp 12633 12647 12702
gen 12703
mp 63 12628 12704
intro 12705
* 51 198
= 12707 198
imp 56 12708
all 12709
* 51 0
= 12711 0
ind 56
mul0 51
law 12714
mp 12712 12713 12715
* 51 6
= 12717 1
+ 55 51
+ 2559 51
= 12720 1
+ 55 0
s 12722
+ 2559 0
s 12724
= 12725 1
subst 2619 55 1 1130 2622
= 12725 198
add0 55
law 12729
refl 12723
law 12731
subst 12728 12722 55 12730 12732
subst 12726 2586 198 12727 12733
addS 55 0
law 12735
subst 12721 12723 198 12734 12736
mulS 51 1
law 12738
subst 12718 12719 198 12737 12739
intro 12740
gen 12741
mp 12710 12716 12742
mp 57 12706 12743
intro 12744
= 3252 1
+ 12390 1
+ 12396 5
= 12748 1
= 12748 13
refl 12747
law 12751
subst 12750 12390 0 12400 12752
subst 12749 2 1 12364 12753
mulS 1 0
law 12755
subst 12746 12747 1 12754 12756
gen 12757
mp 54 12745 12758
intro 12759
* 0 198
= 12761 0
imp 49 12762
all 12763
= 844 0
ind 49
mp 12765 12766 3406
* 0 6
= 12768 1
+ 48 0
+ 2430 0
= 12771 1
add0 48
law 12773
subst 12772 48 0 1130 12774
mulS 0 1
law 12776
subst 12769 12770 0 12775 12777
intro 12778
gen 12779
mp 12764 12767 12780
mp 50 12760 12781
intro 12782
= 118 25
imp 12784 5489
= 133 8
= 132 5
imp 12786 12787
all 12788
spec 40 17 1130
spec 12789 5 12790
spec 12785 1 12791
= 140 1
= 11644 1
spec 14 5 2598
subst 12794 13 8 12795 1130
subst 12793 42 8 12796 11680
mp 36 12792 12797
intro 12798
gen 12799
gen 12800
gen 12801
mp 47 12783 12802
intro 12803
+ 17 198
= 12805 11585
imp 12806 37
imp 38 12807
all 12808
= 2605 2603
imp 12810 109
ind 38
subst 12344 2603 1 2609 1130
subst 1836 2605 1 12813 11604
intro 12814
mp 12811 12812 12815
= 11639 9
inj 25 8
law 12818
+ 117 6
= 12820 1
subst 12821 11585 9 12586 1130
= 1 12820
addS 17 1
law 12824
refl 12805
law 12826
subst 12823 12805 11639 12825 12827
subst 11642 12805 9 12822 12828
mp 12817 12819 12829
mp 36 1130 12830
intro 12831
intro 12832
gen 12833
mp 12809 12816 12834
gen 12835
gen 12836
mp 41 12804 12837
intro 12838
+ 117 18
= 12840 1
+ 12464 5
= 12842 1
+ 6690 1
+ 17 117
+ 12845 1
= 12846 7403
spec 3588 17 3589
spec 12847 1 12848
= 12842 13
spec 4314 5 4315
refl 19
law 12852
subst 12850 18 6690 12851 12853
subst 12843 12844 31 12849 12854
= 1 12842
+ 12464 1
= 12857 7402
spec 7427 5 7428
spec 12858 1 12859
subst 12856 19 20 12860 12853
subst 12841 19 31 12855 12861
gen 12862
gen 12863
gen 12864
mp 35 12839 12865
intro 12866
+ 17 13
+ 140 17
= 1 12869
spec 7427 1 7428
spec 3587 5 12871
refl 26
law 12873
subst 12870 26 12868 12872 12874
= 12840 118
refl 20
law 12877
subst 12876 8 13 6930 12878
subst 12841 12868 26 12875 12879
subst 12843 20 26 12880 12860
gen 12881
gen 12882
gen 12883
mp 30 12867 12884
intro 12885
+ 18 198
+ 17 11585
= 12887 12888
imp 21 12889
all 12890
+ 8 0
+ 5 2603
= 12892 12893
ind 21
+ 18 0
= 12896 1
= 18 25
= 1 2605
refl 2603
law 12900
subst 12899 2603 1 2609 12901
refl 8
law 12903
subst 12898 1 2603 12902 12904
add0 8
law 12906
subst 12897 8 12893 12905 12907
mp 12894 12895 12908
+ 12464 6
= 12910 1
s 19
s 12842
= 12913 1
s 20
s 12840
= 12916 1
+ 17 9
+ 117 12538
= 12919 118
= 1 11599
subst 12921 11585 9 12586 11612
refl 12918
law 12923
subst 12920 9 11585 12922 12924
= 1 12919
addS 17 8
law 12927
subst 12926 12918 12915 12928 12924
subst 12917 12918 12888 12925 12929
= 12913 198
refl 12912
law 12932
subst 12931 19 20 1130 12933
subst 12914 12915 12888 12930 12934
addS 18 1
law 12936
subst 12911 12912 12888 12935 12937
intro 12938
gen 12939
mp 12891 12909 12940
gen 12941
gen 12942
mp 24 12886 12943
intro 12944
= 11585 9208
imp 14 12946
all 12947
= 2603 2
ind 14
+ 0 5
= 1 12951
refl 2
law 12953
subst 12952 2 1 12364 12954
subst 12342 1 2 12955 2609
mp 12949 12950 12956
= 12538 1
s 13
= 1 9211
spec 11 1 1130
spec 10 5 12961
subst 12960 9208 12959 12962 9236
= 12538 198
refl 9
law 12965
subst 12964 8 13 1130 12966
subst 12958 12959 9208 12963 12967
subst 11600 9 9208 12968 12586
intro 12969
gen 12970
mp 12948 12957 12971
gen 12972
mp 16 12945 12973
intro 12974
+ 6 198
s 11585
= 12976 12977
imp 10 12978
all 12979
+ 198 0
= 12981 2604
ind 10
+ 6 0
= 12984 1
subst 11538 1 2603 12902 11561
add0 198
law 12987
subst 12985 198 2604 12986 12988
mp 12982 12983 12989
+ 173 6
= 12991 1
s 7
s 9214
= 12994 1
s 9
s 12538
= 12997 198
refl 12996
law 12999
subst 12998 9 11585 12922 13000
= 12994 198
refl 12993
law 13003
subst 13002 7 9 1130 13004
subst 12995 12996 12977 13001 13005
addS 6 1
law 13007
subst 12992 12993 12977 13006 13008
intro 13009
gen 13010
mp 12980 12990 13011
gen 13012
mp 12 12975 13013
intro 13014
+ 0 198
= 13016 198
imp 3 13017
all 13018
= 3401 0
ind 3
mp 13020 13021 3403
+ 0 6
= 13023 1
s 2
s 12951
= 13026 198
refl 13025
law 13028
subst 13027 2 1 1130 13029
addS 0 1
law 13031
subst 13024 13025 198 13030 13032
intro 13033
gen 13034
mp 13019 13022 13035
mp 4 13015 13036"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 13
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 13 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n6) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → False)))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n6)) → ((∃ n9 : Nat, ((n8 * n9) = n7)) → False))))))))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))))))))))))))))) :=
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
