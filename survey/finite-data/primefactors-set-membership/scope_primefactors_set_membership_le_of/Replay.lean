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
imp 640 10
+ 14 2
= 663 6
imp 664 10
all 665
imp 666 10
imp 662 667
imp 212 668
all 669
all 670
* 0 2
= 672 14
imp 673 10
all 674
imp 675 10
= 672 6
imp 677 10
all 678
imp 679 10
imp 212 680
imp 676 681
all 682
all 683
all 684
imp 685 10
imp 671 686
imp 687 10
imp 688 10
imp 661 689
imp 690 10
imp 691 10
imp 659 692
imp 693 10
imp 694 10
imp 635 695
imp 696 10
imp 697 10
imp 630 698
imp 699 10
imp 700 10
imp 625 701
imp 702 10
imp 703 10
imp 614 704
imp 705 10
imp 706 10
imp 525 707
imp 708 10
imp 709 10
imp 507 710
imp 711 10
imp 712 10
imp 472 713
imp 714 10
imp 715 10
imp 435 716
imp 717 10
imp 718 10
imp 416 719
imp 720 10
imp 721 10
imp 391 722
imp 723 10
imp 724 10
imp 283 725
imp 726 10
imp 727 10
imp 81 728
imp 729 10"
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
imp 1159 89
imp 1348 1976
imp 1977 89
imp 1978 89
imp 1975 1979
imp 1980 89
imp 1981 89
imp 1973 1982
imp 1983 89
imp 1984 89
imp 1961 1985
imp 1986 89
imp 1987 89
imp 1956 1988
imp 1989 89
imp 1990 89
imp 1951 1991
imp 1992 89
imp 1993 89
imp 1945 1994
imp 1995 89
imp 1996 89
imp 1463 1997
imp 1998 89
imp 1999 89
imp 1442 2000
imp 2001 89
imp 2002 89
imp 1200 2003
imp 2004 89
imp 2005 89
imp 1150 2006
imp 2007 89
imp 2008 89
imp 1131 2009
imp 2010 89
imp 2011 89
imp 1110 2012
imp 2013 89
imp 2014 89
imp 1013 2015
imp 2016 89
hyp
mp 746 2018 2018
mp 1013 2018 2018
mp 1110 2018 2018
mp 1131 2018 2018
mp 1150 2018 2018
mp 1200 2018 2018
mp 1442 2018 2018
mp 1463 2018 2018
mp 1945 2018 2018
mp 1951 2018 2018
mp 1956 2018 2018
mp 1961 2018 2018
mp 1973 2018 2018
mp 1975 2018 2018
mp 1348 2018 2018
mp 1159 2033 2018
intro 2034
mp 1978 2032 2035
intro 2036
mp 1981 2031 2037
intro 2038
mp 1984 2030 2039
intro 2040
mp 1987 2029 2041
intro 2042
mp 1990 2028 2043
intro 2044
mp 1993 2027 2045
intro 2046
mp 1996 2026 2047
intro 2048
mp 1999 2025 2049
intro 2050
mp 2002 2024 2051
intro 2052
mp 2005 2023 2053
intro 2054
mp 2008 2022 2055
intro 2056
mp 2011 2021 2057
intro 2058
mp 2014 2020 2059
intro 2060
mp 2017 2019 2061
intro 2062
intro 2063
imp 207 136
imp 1154 2065
spec 1347 5 2018
spec 2066 1 2067
mp 944 2068 2018
mp 207 2069 2018
intro 2070
intro 2071
gen 2072
gen 2073
mp 1348 2064 2074
intro 2075
refl 1
law 2077
gen 2078
mp 1975 2076 2079
intro 2080
imp 665 89
imp 2082 786
spec 589 17 2018
spec 2083 1 2084
= 695 127
imp 2086 89
all 2087
imp 2088 89
spec 196 17 2018
= 695 69
imp 2091 89
all 2092
imp 2093 89
= 592 378
imp 2095 89
all 2096
imp 2097 89
= 787 5
imp 2099 89
all 2100
imp 2101 89
= 592 5
imp 2103 89
all 2104
imp 2105 89
imp 2102 2106
imp 2098 2107
+ 593 1
= 2109 17
imp 2110 89
all 2111
imp 2112 89
= 2109 5
imp 2114 89
all 2115
imp 2116 89
imp 123 2117
imp 2113 2118
all 2119
spec 140 183 2018
spec 2120 59 2121
spec 2108 17 2122
* 51 127
s 2124
+ 2125 1
= 2126 69
imp 2127 89
all 2128
imp 2129 89
= 695 2125
imp 2131 89
all 2132
imp 2133 89
= 592 863
imp 2135 89
all 2136
imp 2137 89
+ 863 1
= 2139 5
imp 2140 89
all 2141
imp 2142 89
imp 2143 2106
imp 2138 2144
* 51 17
s 2146
spec 2120 2147 2121
spec 2145 59 2148
= 183 2147
= 313 1
imp 2151 2106
spec 125 183 2018
spec 2152 2147 2153
+ 51 17
= 1 2125
= 2125 1
+ 17 51
+ 1 127
= 128 2159
spec 15 17 2018
spec 2160 51 2161
+ 127 51
= 1 2163
= 2163 1
+ 17 0
s 2166
+ 127 0
s 2168
= 2169 208
add0 17
law 2171
refl 2167
law 2173
subst 2170 2166 17 2172 2174
addS 17 0
law 2176
subst 2165 2167 183 2175 2177
refl 2158
law 2179
subst 2164 2158 183 2178 2180
= 2125 208
spec 56 17 2018
refl 2147
law 2184
subst 2182 2146 17 2183 2185
subst 2157 183 2158 2181 2186
subst 2157 2158 2155 2162 2187
subst 2156 2147 2155 2188 2185
subst 2151 2158 2155 2162 2181
subst 2151 2155 2147 2189 2190
mp 2150 2154 2191
mp 2134 2149 2192
= 818 69
imp 2194 89
all 2195
imp 2196 89
= 2139 378
imp 2198 89
all 2199
imp 2200 89
imp 2102 2143
imp 2201 2202
+ 1015 1
= 2204 17
imp 2205 89
all 2206
imp 2207 89
= 2204 5
imp 2209 89
all 2210
imp 2211 89
imp 123 2212
imp 2208 2213
all 2214
spec 140 2147 2018
spec 2215 59 2216
spec 2203 59 2217
= 2139 163
imp 2219 89
all 2220
imp 2221 89
imp 665 2222
imp 389 2223
imp 1861 2224
= 846 142
imp 2226 89
all 2227
imp 2228 89
+ 2147 1
= 2230 761
imp 2231 89
all 2232
imp 2233 89
imp 123 2234
imp 255 2235
imp 2229 2236
all 2237
= 2230 163
imp 2239 89
all 2240
imp 2241 89
imp 123 2242
imp 255 2243
imp 1861 2244
all 2245
all 2246
spec 1306 51 2018
spec 2247 5 2248
spec 2238 17 2249
spec 2225 1 2250
mp 1221 2251 2018
= 246 51
imp 2253 89
all 2254
imp 2255 89
imp 259 259
imp 2256 2257
imp 123 259
imp 255 2259
all 2260
spec 140 51 2018
spec 2261 51 2262
spec 2258 17 2263
spec 107 51 2018
mp 2256 2264 2265
= 246 845
imp 2267 89
all 2268
imp 2269 89
imp 1120 259
imp 2270 2271
spec 2261 845 2262
spec 2272 17 2273
spec 117 51 2018
mp 2270 2274 2275
mp 1861 2276 2018
mp 523 2266 2277
mp 523 2252 2278
mp 136 2279 2018
mp 2130 2218 2280
= 59 59
= 69 1
imp 2283 2102
spec 125 59 2018
spec 2284 59 2285
refl 59
law 2287
mp 2282 2286 2288
mp 2197 2281 2289
mp 2130 2193 2290
mp 2094 2123 2291
all 802
imp 2293 89
imp 811 2294
= 818 394
imp 2296 89
imp 453 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 255 2302
imp 2303 89
imp 1678 2304
imp 2305 89
all 2297
imp 2307 89
imp 2306 2308
all 2309
spec 1966 17 2018
spec 2310 5 2311
spec 2295 1 2312
mp 1682 2313 2018
mp 1963 2292 2314
mp 2089 2090 2315
intro 2316
mp 302 2085 2317
intro 2318
intro 2319
intro 2320
gen 2321
gen 2322
gen 2323
mp 1973 2081 2324
intro 2325
imp 1514 89
all 2327
= 1 142
imp 781 2329
= 1521 394
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 409 2335
imp 2336 89
imp 255 2337
imp 2338 89
imp 2330 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
spec 1536 17 2018
spec 2344 5 2345
all 789
imp 2347 89
spec 789 1 2018
imp 1713 780
+ 751 1
= 2351 394
imp 2352 89
imp 760 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 389 2358
imp 2359 89
imp 2350 2360
imp 2361 89
imp 1713 2329
+ 1620 5
= 2364 394
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 786 2369
imp 2370 89
imp 389 2371
imp 2372 89
imp 2363 2373
imp 2374 89
imp 2375 788
imp 2362 2376
= 142 0
imp 2378 781
= 246 394
imp 2380 89
all 2381
imp 2382 89
= 7 542
imp 2384 89
all 2385
imp 2386 89
* 394 17
+ 2388 1
= 2389 542
imp 2390 89
imp 2387 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2383 2396
imp 2397 89
imp 2379 2398
imp 2399 89
= 1 394
imp 2378 2401
+ 1588 5
= 2403 542
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 760 2408
imp 2409 89
imp 2383 2410
imp 2411 89
imp 2402 2412
imp 2413 89
imp 2414 763
imp 2400 2415
all 2416
= 787 549
imp 2418 89
imp 786 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 523 2424
imp 2425 89
imp 782 2426
imp 2427 89
= 1 542
imp 780 2429
= 1503 549
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 453 2435
imp 2436 89
imp 523 2437
imp 2438 89
imp 2430 2439
imp 2440 89
= 818 542
imp 2441 2442
imp 2428 2443
all 2444
all 2445
spec 1699 127 2018
spec 2446 17 2447
spec 2417 5 2448
spec 2377 1 2449
mp 798 2450 2018
mp 1514 2451 2018
mp 819 2349 2452
intro 2453
mp 2348 2018 2454
intro 2455
gen 2456
mp 2328 2346 2457
intro 2458
dne 2459
intro 2460
gen 2461
gen 2462
gen 2463
mp 1967 2326 2464
intro 2465
spec 196 51 2018
mp 1960 2467 2018
intro 2468
mp 1961 2466 2469
intro 2470
= 2 51
imp 2472 89
all 2473
imp 2474 89
imp 112 1120
imp 1955 2476
imp 123 1120
imp 1221 2478
all 2479
spec 140 845 2018
spec 2480 0 2481
spec 2477 51 2482
mp 1955 2483 2018
spec 112 51 2018
mp 2475 2484 2485
mp 1960 2467 2486
intro 2487
mp 1956 2471 2488
intro 2489
= 127 208
imp 2491 89
all 2492
spec 213 17 2018
= 0 17
= 0 1
imp 2496 89
imp 259 2497
spec 204 0 2018
spec 2498 17 2499
mp 523 2500 2018
refl 17
law 2502
subst 1501 17 0 2018 2503
mp 2495 2501 2504
intro 2505
mp 1760 2494 2506
* 127 208
= 2508 235
= 127 17
imp 2509 2510
* 142 208
= 2512 236
= 142 5
imp 2513 2514
all 2515
spec 244 17 2018
spec 2516 5 2517
spec 2511 1 2518
= 268 70
* 127 142
= 2521 1
* 5 127
= 751 1
* 1 142
= 1620 2525
spec 66 127 2018
spec 2526 5 2527
subst 2524 163 2523 2528 2018
= 1 751
spec 2526 17 2527
refl 378
law 2532
subst 2530 378 929 2531 2533
subst 2522 378 2523 2529 2534
subst 2520 127 208 2018 2535
mp 237 2519 2536
mp 37 2018 2537
intro 2538
gen 2539
mp 2493 2507 2540
intro 2541
dne 2542
intro 2543
intro 2544
gen 2545
gen 2546
gen 2547
mp 1951 2490 2548
intro 2549
* 183 720
s 2551
= 7 2552
imp 2553 89
all 2554
imp 2555 89
* 1 2552
+ 2557 5
= 896 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
= 1620 5
imp 2566 89
all 2567
imp 2568 89
* 6 549
s 2570
= 2109 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 394
= 720 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 89
imp 453 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2569 2590
imp 2565 2591
all 2592
imp 393 2593
all 2594
* 591 549
s 2596
= 7 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 5
= 720 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
* 6 542
s 2611
= 592 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 142
= 549 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
imp 760 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 1154 2631
imp 2610 2632
= 128 127
imp 2634 89
all 2635
imp 2636 89
spec 2594 17 2018
spec 107 17 2018
mp 2637 2638 2639
spec 2633 1 2640
mp 1068 2641 2018
mp 944 2642 2018
intro 2643
s 183
* 2645 720
s 2646
= 7 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 5
= 896 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 317 2585
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2569 2665
imp 2660 2666
all 2667
imp 786 2668
imp 2594 2669
all 2670
= 2 127
imp 2672 89
all 2673
imp 2674 89
* 51 549
s 2676
= 7 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 5
= 720 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
= 7 0
imp 2691 89
all 2692
imp 2693 89
imp 2694 2626
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 1154 2699
imp 2690 2700
all 2701
imp 2675 2702
ind 2594
= 268 51
imp 2705 89
all 2706
imp 2707 89
spec 1475 17 2018
mp 1867 2709 2018
= 846 2677
imp 2711 89
all 2712
imp 2713 89
+ 2682 51
= 720 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
* 51 720
s 2723
= 184 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 17
= 896 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
= 7 2724
imp 2738 89
all 2739
imp 2740 89
+ 2729 5
= 896 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 119
imp 2737 2750
* 51 896
s 2752
= 184 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 17
= 903 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
= 7 2753
imp 2767 89
all 2768
imp 2769 89
+ 2758 5
= 903 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 119
imp 2766 2779
all 2780
* 313 903
s 2782
= 184 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 17
= 949 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
= 7 2783
imp 2797 89
all 2798
imp 2799 89
+ 2788 5
= 949 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 2808 119
imp 2796 2809
all 2810
all 2811
= 956 492
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 490 2817
imp 2818 89
= 956 647
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 646 2824
imp 2825 89
imp 2826 119
imp 2819 2827
all 2828
all 2829
all 2830
spec 660 549 2018
spec 2831 542 2832
spec 2812 0 2833
spec 2781 1 2834
spec 2751 51 2835
mp 2690 2836 2018
mp 2722 2837 2018
subst 2569 1 51 2838 2018
mp 2708 2710 2839
intro 2840
dne 2841
intro 2842
intro 2843
gen 2844
intro 2845
mp 2703 2704 2846
= 7 898
imp 2848 89
all 2849
imp 2850 89
+ 904 5
= 903 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
all 2860
* 183 903
s 2862
= 7 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 5
= 949 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 956 348
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 337 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
all 2889
spec 365 720 2018
spec 2890 549 2891
spec 2879 5 2892
= 7 591
imp 2894 89
all 2895
imp 2896 89
s 542
+ 2898 1
* 6 720
s 2900
= 2899 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 542
= 896 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
imp 2897 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
* 591 720
s 2921
= 7 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 5
= 896 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 89
all 2936
* 183 896
s 2938
= 7 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 5
= 903 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 949 348
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 337 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
all 2965
spec 365 549 2018
spec 2966 542 2967
spec 2955 17 2968
= 7 593
imp 2970 89
all 2971
imp 2972 89
s 549
+ 2974 1
* 6 896
s 2976
= 2975 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 549
= 903 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2973 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
* 542 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 760 2991
imp 3003 89
imp 3004 89
all 3005
= 2997 17
imp 3007 89
all 3008
imp 3009 89
* 591 903
s 3011
= 184 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 17
= 949 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
* 593 949
s 3026
= 7 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 5
= 956 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
* 549 1
= 3041 5
imp 3042 89
all 3043
imp 3044 89
s 720
+ 3046 1
* 6 903
s 3048
= 3047 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 720
= 949 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 2387 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3045 3068
imp 3040 3069
= 143 549
imp 3071 89
all 3072
imp 3073 89
= 592 549
imp 3075 89
all 3076
imp 3077 89
= 143 591
imp 3079 89
all 3080
imp 3081 89
+ 394 1
= 3083 593
imp 3084 89
all 3085
imp 3086 89
= 3083 5
imp 3088 89
all 3089
imp 3090 89
imp 2117 3091
imp 3087 3092
+ 542 1
= 3094 17
imp 3095 89
all 3096
imp 3097 89
= 3094 5
imp 3099 89
all 3100
imp 3101 89
imp 123 3102
imp 3098 3103
all 3104
spec 140 127 2018
spec 3105 313 3106
spec 3093 542 3107
spec 117 127 2018
mp 3082 3108 3109
mp 3078 3110 2018
mp 3074 2018 3111
spec 3070 5 3112
mp 3025 3113 2018
= 2997 1069
imp 3115 89
all 3116
imp 3117 89
imp 3002 3010
imp 3118 3119
imp 3119 3118
imp 3121 89
imp 3120 3122
= 846 542
imp 3124 89
all 3125
imp 3126 89
= 59 549
imp 3128 89
all 3129
imp 3130 89
imp 1204 2429
imp 3131 3132
all 3133
imp 3134 89
imp 3127 3135
imp 3136 89
= 846 549
imp 3138 89
all 3139
imp 3140 89
= 59 720
imp 3142 89
all 3143
imp 3144 89
= 1 549
imp 1204 3146
imp 3145 3147
all 3148
imp 3149 89
imp 3141 3150
imp 3151 89
= 3041 69
imp 3153 89
all 3154
imp 3155 89
= 3041 17
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3161 3045
imp 3156 3162
imp 3162 3156
imp 3164 89
imp 3163 3165
imp 3166 89
imp 3152 3167
= 846 720
imp 3169 89
all 3170
imp 3171 89
= 59 896
imp 3173 89
all 3174
imp 3175 89
= 1 720
imp 1204 3177
imp 3176 3178
all 3179
imp 3180 89
imp 3172 3181
imp 3182 89
* 720 1
= 3184 69
imp 3185 89
all 3186
imp 3187 89
= 3184 17
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
= 3184 5
imp 3194 89
all 3195
imp 3196 89
imp 3193 3197
imp 3188 3198
imp 3198 3188
imp 3200 89
imp 3199 3201
imp 3202 89
imp 3183 3203
all 3204
spec 1877 394 2018
spec 3205 1 3206
spec 3168 5 3207
mp 3137 3208 2018
mp 3120 2018 2018
intro 3210
intro 3211
mp 3123 3209 3212
intro 3213
dne 3214
= 1 1069
s 591
* 3217 903
s 3218
= 695 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 127
= 949 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
= 1071 3219
imp 3233 89
all 3234
imp 3235 89
+ 3224 1069
= 949 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3236 3242
imp 3243 89
s 929
+ 3245 1
= 3246 951
imp 3247 89
all 3248
imp 3249 89
+ 957 929
= 956 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
= 7 951
imp 3259 89
all 3260
imp 3261 89
+ 957 5
= 956 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
= 1069 1
imp 3270 3271
imp 3258 3272
s 2898
* 3274 956
s 3275
= 184 3276
imp 3277 89
all 3278
imp 3279 89
v n13
* 1 3276
+ 3282 17
= 3281 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3280 3288
imp 3289 89
= 7 3276
imp 3291 89
all 3292
imp 3293 89
+ 3282 5
= 3281 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
imp 3302 119
imp 3290 3303
all 3304
* 313 3281
s 3306
= 184 3307
imp 3308 89
all 3309
imp 3310 89
v n14
* 1 3307
+ 3313 17
= 3312 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3311 3319
imp 3320 89
= 7 3307
imp 3322 89
all 3323
imp 3324 89
+ 3313 5
= 3312 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 119
imp 3321 3334
all 3335
all 3336
v n15
= 3338 492
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 490 3343
imp 3344 89
= 3338 647
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 646 3350
imp 3351 89
imp 3352 119
imp 3345 3353
all 3354
all 3355
all 3356
spec 660 903 2018
spec 3357 896 3358
spec 3337 313 3359
spec 3305 64 3360
spec 3273 17 3361
= 2109 720
imp 3363 89
all 3364
imp 3365 89
= 695 3027
imp 3367 89
all 3368
imp 3369 89
+ 3032 127
= 956 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
* 593 896
s 3379
= 7 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 5
= 903 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
s 2523
+ 3394 1
= 3395 951
imp 3396 89
all 3397
imp 3398 89
+ 957 2523
= 956 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3393 3407
imp 3378 3408
imp 3366 3409
= 2899 896
imp 3411 89
all 3412
imp 3413 89
* 2898 956
s 3415
= 184 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 17
= 3281 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
* 2898 903
s 3430
= 7 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 5
= 949 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
= 1071 3276
imp 3445 89
all 3446
imp 3447 89
+ 3282 1069
= 3281 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3444 3456
imp 3429 3457
imp 3414 3458
all 3459
= 695 903
imp 3461 89
all 3462
imp 3463 89
* 313 949
s 3465
= 7 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 5
= 956 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
* 1072 3281
s 3480
= 1071 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 1069
= 3312 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3479 3494
imp 3321 3495
imp 3464 3496
all 3497
all 3498
spec 3499 127 2018
spec 3460 5 3500
spec 3410 1 3501
mp 3078 3502 2018
mp 3025 3503 2018
mp 2935 3504 2018
mp 3244 3362 3505
mp 3232 3506 2018
refl 64
law 3508
subst 3216 64 17 3507 3509
subst 3045 17 64 3510 2018
mp 3118 3215 3511
mp 3002 3512 2018
mp 3010 3114 3513
= 7 2898
imp 3515 89
all 3516
imp 3517 89
imp 3518 3063
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
spec 3521 1 2018
imp 3102 201
imp 713 3525
= 695 17
imp 3527 89
all 3528
imp 3529 89
= 695 5
imp 3531 89
all 3532
imp 3533 89
imp 123 3534
imp 3530 3535
all 3536
spec 140 208 2018
spec 3537 142 3538
spec 3526 591 3539
mp 760 3540 2018
spec 117 142 2018
mp 3087 3541 3542
mp 2973 2018 3543
mp 2990 3544 2018
intro 3545
mp 2993 3524 3546
intro 3547
intro 3548
mp 2990 2018 2018
intro 3550
intro 3551
mp 3003 2018 3552
intro 3553
dne 3554
mp 2990 3549 3555
intro 3556
mp 760 2018 2018
intro 3558
intro 3559
mp 3003 2018 3560
intro 3561
dne 3562
mp 760 3557 3563
intro 3564
mp 3004 3565 2018
mp 3523 2018 3566
intro 3567
gen 3568
mp 3006 3514 3569
intro 3570
dne 3571
mp 2996 2018 3572
intro 3573
= 592 591
imp 3575 89
all 3576
imp 3577 89
= 2899 2922
imp 3579 89
all 3580
imp 3581 89
+ 2927 542
= 896 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 3578 3591
imp 3592 89
spec 2994 127 2018
spec 107 313 2018
mp 3578 2018 3595
= 394 1
imp 3001 3597
imp 3597 3001
imp 3599 89
imp 3598 3600
= 542 1
imp 3045 3602
imp 3602 3045
imp 3604 89
imp 3603 3605
imp 3606 89
imp 1211 3607
imp 3152 3608
spec 1885 394 2018
spec 3609 1 3610
mp 3137 3611 2018
imp 3393 1211
imp 3366 3613
= 184 896
imp 3615 89
all 3616
imp 3617 89
imp 2876 1211
imp 3618 3619
all 3620
spec 3621 127 2018
spec 3614 1 3622
mp 3078 3623 2018
mp 2935 3624 2018
mp 1211 3612 3625
mp 3598 2018 2018
intro 3627
intro 3628
mp 3601 3626 3629
intro 3630
dne 3631
mp 3001 3632 2018
refl 394
law 3634
subst 2429 394 1 3633 3635
subst 3393 1 394 3636 2018
mp 3590 3596 3637
intro 3638
mp 3593 3594 3639
intro 3640
mp 2996 2018 3641
intro 3642
mp 3002 3574 3643
intro 3644
dne 3645
mp 2996 2018 3646
intro 3647
gen 3648
mp 2937 2969 3649
intro 3650
dne 3651
mp 2920 2018 3652
intro 3653
gen 3654
mp 2861 2893 3655
intro 3656
dne 3657
intro 3658
intro 3659
gen 3660
intro 3661
intro 3662
gen 3663
mp 2671 2847 3664
mp 2595 2644 3665
intro 3666
intro 3667
intro 3668
intro 3669
intro 3670
intro 3671
gen 3672
gen 3673
gen 3674
gen 3675
gen 3676
gen 3677
gen 3678
mp 1945 2550 3679
intro 3680
mp 1208 2018 2018
intro 3682
intro 3683
mp 1210 2018 3684
intro 3685
dne 3686
spec 1207 5 3687
mp 944 3688 2018
= 51 5
= 51 1
imp 3691 89
imp 1120 3692
spec 204 51 2018
spec 3693 5 3694
mp 1221 2018 2018
intro 3696
intro 3697
mp 1404 2018 3698
intro 3699
dne 3700
mp 1221 3695 3701
refl 5
law 3703
subst 1399 5 51 2018 3704
mp 3690 3702 3705
intro 3706
mp 1202 3689 3707
intro 3708
mp 1879 2018 3709
spec 92 5 2018
subst 1154 5 1 2018 3711
intro 3712
mp 1808 3710 3713
intro 3714
intro 3715
intro 3716
gen 3717
gen 3718
mp 1886 3681 3719
intro 3720
imp 276 1154
imp 1154 276
imp 3723 89
imp 3722 3724
imp 527 1830
all 3726
imp 398 1203
imp 298 3728
all 3729
= 59 161
imp 3731 89
all 3732
imp 3733 89
imp 3734 298
imp 298 3734
imp 3736 89
imp 3735 3737
imp 3738 89
imp 3730 3739
all 3740
spec 1856 5 2018
spec 3741 1 3742
spec 1854 17 3743
imp 1204 2329
imp 398 3745
all 3746
imp 3747 89
imp 2229 3748
mp 3747 2018 2018
intro 3750
intro 3751
mp 3749 2018 3752
intro 3753
dne 3754
spec 3746 1 3755
mp 527 3756 2018
mp 1204 3757 2018
subst 527 1 127 3758 2018
mp 1645 2018 3759
intro 3760
dne 3761
intro 3762
intro 3763
gen 3764
mp 3727 3744 3765
mp 3722 2018 2018
intro 3767
intro 3768
mp 3725 3766 3769
intro 3770
dne 3771
mp 276 3772 2018
intro 3773
intro 3774
mp 1870 2018 3775
= 1 69
* 1 17
= 70 3778
spec 66 5 2018
spec 3779 1 3780
subst 3777 59 64 3781 2288
= 1620 17
imp 3783 89
all 3784
imp 3785 89
= 1620 69
imp 3787 89
all 3788
imp 3789 89
imp 3786 3790
= 1588 17
imp 3792 89
all 3793
imp 3794 89
= 1588 69
imp 3796 89
all 3797
imp 3798 89
imp 3795 3799
all 3800
spec 279 17 2018
spec 3801 1 3802
spec 3791 5 3803
mp 1868 2018 2018
mp 1154 3804 3805
subst 2569 64 59 3782 3806
mp 276 2018 3807
intro 3808
= 1620 163
imp 3810 89
all 3811
imp 3812 89
imp 1645 3813
spec 3801 5 3802
spec 3814 1 3815
mp 272 3816 2018
mp 276 2018 3817
intro 3818
mp 1868 3809 3819
intro 3820
dne 3821
intro 3822
mp 1871 3776 3823
intro 3824
intro 3825
gen 3826
gen 3827
gen 3828
mp 1878 3721 3829
intro 3830
imp 1799 298
imp 298 1799
imp 3833 89
imp 3832 3834
= 59 2521
imp 3836 89
all 3837
imp 3838 89
imp 3839 446
imp 446 3839
imp 3841 89
imp 3840 3842
imp 3843 89
imp 3730 3844
imp 3734 527
imp 527 3734
imp 3847 89
imp 3846 3848
imp 3849 89
imp 1832 3850
all 3851
spec 1844 5 2018
spec 3852 17 3853
spec 3845 1 3854
mp 1848 3855 2018
mp 3832 2018 2018
intro 3857
intro 3858
mp 3835 3856 3859
intro 3860
dne 3861
* 1 127
= 268 3863
spec 66 17 2018
spec 3864 5 3865
subst 944 69 1069 3866 2018
mp 1799 3862 3867
intro 3868
mp 1849 2018 3869
= 1 378
refl 69
law 3872
subst 3871 69 1069 3866 3873
= 70 127
imp 3875 89
all 3876
imp 3877 89
= 70 163
imp 3879 89
all 3880
imp 3881 89
imp 3878 3882
spec 279 1 2018
spec 278 5 3884
spec 3883 17 3885
mp 298 3886 2018
subst 944 1069 69 3874 3887
intro 3888
mp 1850 3870 3889
intro 3890
intro 3891
gen 3892
gen 3893
gen 3894
mp 1857 3831 3895
intro 3896
* 17 51
spec 53 17 2018
= 59 163
imp 3900 89
all 3901
imp 3902 89
imp 446 1471
imp 298 3904
all 3905
imp 3906 89
imp 1817 3907
imp 3908 89
imp 3909 89
imp 97 3910
imp 3911 89
= 55 127
imp 3913 89
all 3914
imp 3915 89
imp 527 1471
imp 446 3917
all 3918
imp 3919 89
imp 3916 3920
imp 3921 89
imp 3922 89
imp 1817 3923
imp 3924 89
= 59 751
imp 3926 89
all 3927
imp 3928 89
* 142 51
= 59 3930
imp 3931 89
all 3932
imp 3933 89
imp 3929 3934
imp 3734 3935
imp 3925 3936
= 55 142
imp 3938 89
all 3939
imp 3940 89
imp 398 1471
imp 527 3942
all 3943
imp 3944 89
imp 3941 3945
imp 3946 89
imp 3947 89
imp 3916 3948
imp 3949 89
= 59 3898
imp 3951 89
all 3952
imp 3953 89
imp 1795 3954
imp 1799 3955
imp 3950 3956
all 3957
imp 1777 527
imp 398 3959
all 3960
imp 3961 89
imp 1769 3962
imp 3963 89
imp 3964 89
imp 1773 3965
imp 3966 89
imp 1791 1799
imp 1795 3968
imp 3967 3969
all 3970
all 3971
spec 1806 1 2018
spec 1805 5 3973
spec 3972 51 3974
spec 3958 17 3975
spec 3937 1 3976
spec 1828 1 2018
spec 1827 5 3978
mp 1832 3979 2018
mp 3912 3977 3980
= 3778 70
spec 3901 17 2018
= 1 163
spec 3864 1 3865
refl 70
law 3986
subst 3984 70 3778 3985 3987
mp 3982 3983 3988
intro 3989
mp 3903 3981 3990
mp 1836 3991 2018
subst 944 3898 17 3899 3992
intro 3993
mp 1837 2018 3994
= 70 142
imp 3996 89
all 3997
imp 3998 89
= 70 761
imp 4000 89
all 4001
imp 4002 89
imp 3999 4003
spec 278 17 3884
spec 4004 5 4005
mp 446 4006 2018
intro 4007
mp 1838 3995 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
mp 1845 3897 4014
intro 4015
spec 97 5 2018
mp 1817 2018 4017
spec 97 1 2018
mp 97 2018 4019
spec 1809 1 2018
spec 1808 51 4021
spec 3726 1 2018
mp 446 4023 2018
mp 298 4024 2018
mp 1203 4022 4025
intro 4026
intro 4027
gen 4028
mp 1820 4020 4029
intro 4030
mp 1823 4018 4031
intro 4032
intro 4033
gen 4034
gen 4035
mp 1829 4016 4036
intro 4037
gen 3713
gen 4039
mp 1810 4038 4040
intro 4041
* 127 542
= 59 4043
imp 4044 89
all 4045
imp 4046 89
* 127 394
= 59 4048
imp 4049 89
all 4050
imp 4051 89
* 142 549
= 59 4053
imp 4054 89
all 4055
imp 4056 89
* 142 542
= 59 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 298
imp 4057 4063
all 4064
imp 4065 89
imp 4052 4066
imp 4067 89
imp 4068 89
imp 4047 4069
imp 4070 89
imp 4071 89
all 4072
* 394 720
= 59 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 1538
all 4079
imp 4080 89
imp 298 4081
imp 4082 89
imp 4083 89
imp 4057 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
* 5 142
spec 1749 4090 2018
spec 4089 2523 4091
= 70 2521
imp 4093 89
all 4094
imp 4095 89
= 268 4048
imp 4097 89
all 4098
imp 4099 89
= 268 4043
imp 4101 89
all 4102
imp 4103 89
mp 4068 2018 2018
intro 4105
intro 4106
mp 4070 2018 4107
intro 4108
dne 4109
mp 4065 2018 2018
intro 4111
intro 4112
mp 4067 4110 4113
intro 4114
dne 4115
spec 4064 17 4116
= 1787 1787
spec 4102 394 2018
refl 1787
law 4120
mp 4118 4119 4121
intro 4122
mp 4104 4117 4123
= 945 945
spec 4098 142 2018
refl 945
law 4127
mp 4125 4126 4128
intro 4129
mp 4100 4124 4130
* 142 394
= 268 4132
imp 4133 89
all 4134
imp 4135 89
= 70 4132
imp 4137 89
all 4138
imp 4139 89
imp 1154 2569
imp 1645 4141
= 1588 5
imp 4143 89
all 4144
imp 4145 89
imp 944 4146
imp 3795 4147
all 4148
spec 1158 17 2018
spec 4149 5 4150
spec 4142 2521 4151
= 268 4058
imp 4153 89
all 4154
imp 4155 89
= 268 4053
imp 4157 89
all 4158
imp 4159 89
* 394 549
= 59 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 446
imp 4078 4166
= 70 4058
imp 4168 89
all 4169
imp 4170 89
all 4167
imp 4172 89
imp 4171 4173
= 70 4053
imp 4175 89
all 4176
imp 4177 89
imp 4174 89
imp 4179 89
imp 4178 4180
mp 4179 2018 2018
intro 4182
intro 4183
mp 4181 2018 4184
intro 4185
dne 4186
mp 4172 2018 2018
intro 4188
intro 4189
mp 4174 4187 4190
intro 4191
dne 4192
spec 4167 17 4193
mp 4160 4194 2018
mp 4156 4195 2018
mp 272 4152 4196
* 394 542
= 59 4198
imp 4199 89
all 4200
imp 4201 89
* 2388 1
= 4203 1586
imp 4204 89
all 4205
imp 4206 89
imp 944 4207
* 542 17
* 4209 1
* 542 5
= 4210 4211
imp 4212 89
all 4213
imp 4214 89
imp 944 4215
all 4216
spec 1758 127 2018
spec 4217 1 4218
spec 4208 142 4219
imp 3131 1777
imp 3145 4221
= 1588 542
imp 4223 89
all 4224
imp 4225 89
all 4222
imp 4227 89
imp 4226 4228
= 1588 549
imp 4230 89
all 4231
imp 4232 89
imp 4229 89
imp 4234 89
imp 4233 4235
mp 4234 2018 2018
intro 4237
intro 4238
mp 4236 2018 4239
intro 4240
dne 4241
mp 4227 2018 2018
intro 4243
intro 4244
mp 4229 4242 4245
intro 4246
dne 4247
spec 4222 1 4248
* 761 1
= 4250 4053
imp 4251 89
all 4252
imp 4253 89
imp 1713 89
imp 2378 89
imp 4207 944
imp 4256 4257
= 394 0
imp 4259 89
imp 4215 944
imp 4260 4261
all 4262
spec 1764 127 2018
spec 4263 1 4264
spec 4258 542 4265
mp 4255 4266 2018
= 1 761
refl 268
law 4269
subst 4268 268 5 2018 4270
mp 4178 2018 2018
intro 4272
intro 4273
mp 4181 2018 4274
intro 4275
dne 4276
subst 4078 5 268 4271 4277
mp 4254 4267 4278
mp 3131 4249 4279
= 4250 4058
imp 4281 89
all 4282
imp 4283 89
spec 4258 394 4265
mp 4255 4285 2018
mp 4171 2018 2018
intro 4287
intro 4288
mp 4174 4187 4289
intro 4290
dne 4291
subst 4165 5 268 4271 4292
mp 4284 4286 4293
mp 1777 4280 4294
mp 398 4220 4295
subst 4202 268 5 2018 4296
mp 4140 4197 4297
mp 4136 2018 4298
intro 4299
gen 4300
mp 1153 4131 4301
intro 4302
dne 4303
mp 4096 2018 4304
intro 4305
gen 4306
mp 4073 4092 4307
intro 4308
dne 4309
mp 1799 2018 4310
intro 4311
= 1 929
= 3863 0
subst 1399 5 0 2018 3704
spec 49 17 2018
subst 4314 0 5 4315 4316
refl 1069
law 4318
subst 4313 1069 0 4317 4319
spec 102 1 2018
subst 944 0 1069 4320 4321
mp 1799 2018 4322
intro 4323
mp 1340 4312 4324
intro 4325
dne 4326
intro 4327
intro 4328
intro 4329
gen 4330
gen 4331
gen 4332
gen 4333
gen 4334
mp 1807 4042 4335
intro 4336
spec 270 1 2018
= 142 208
imp 4339 89
all 4340
spec 213 127 2018
mp 4255 4342 2018
= 163 17
* 163 208
= 4345 235
* 161 208
= 4347 2508
= 161 127
imp 4348 4349
* 394 127
* 4351 208
= 4352 236
= 4351 5
imp 4353 4354
all 4355
spec 244 163 2018
spec 4356 17 4357
spec 4350 1 4358
* 161 1
= 4360 268
* 161 394
= 4362 1
* 751 5
* 394 142
* 4365 17
= 4366 1
* 1 394
= 1588 4368
spec 66 142 2018
spec 4369 17 4370
subst 4367 161 945 4371 2018
* 5 2521
= 1 4366
* 2521 5
* 4132 17
= 4376 1
* 127 4090
* 142 1787
= 4379 1
* 2523 142
* 945 1
* 17 1620
= 4382 4383
* 163 1
* 127 59
= 4385 4386
all 4387
spec 86 5 2018
spec 4388 127 4389
spec 4384 142 4390
* 163 142
= 4362 4368
refl 4392
law 4394
subst 4393 163 2523 2528 4395
= 1 4362
* 142 70
= 4360 4398
* 1586 1
* 394 59
= 4400 4401
all 4402
spec 86 127 2018
spec 4403 5 4404
spec 4399 142 4405
subst 4397 4392 4378 4406 4395
subst 4380 4392 4381 4396 4407
subst 4380 4381 4373 4391 4408
* 127 761
* 142 2388
= 4411 1620
spec 4369 5 4370
refl 4410
law 4414
subst 4412 761 4090 4413 4415
* 4132 1
* 142 1588
= 4417 4418
spec 4403 142 4404
spec 4419 5 4420
subst 4377 4410 4378 4416 4421
subst 4377 4378 4373 4409 4422
= 4366 3778
spec 4369 127 4370
refl 4364
law 4426
subst 4424 751 2521 4425 4427
subst 4367 4375 4373 4423 4428
subst 4374 4364 4373 4429 4427
subst 4363 4381 4373 4391 4396
subst 4363 4373 4364 4430 4431
subst 4363 4364 945 4372 4432
subst 4361 142 208 2018 4433
mp 4346 4359 4434
mp 4344 2018 4435
intro 4436
gen 4437
mp 4341 4343 4438
intro 4439
dne 4440
mp 839 4338 4441
intro 4442
mp 272 2018 4443
intro 4444
gen 4445
mp 1754 2018 4446
intro 4447
dne 4448
intro 4449
intro 4450
gen 4451
gen 4452
gen 4453
mp 1765 4337 4454
intro 4455
* 751 1
= 4457 161
imp 4458 89
all 4459
imp 4460 89
spec 4459 1 2018
= 4364 1
* 127 70
* 142 163
= 4465 1620
refl 4464
law 4467
subst 4466 70 5 2018 4468
* 1 929
= 1 4465
= 4465 1
* 127 3778
* 142 2523
= 4474 1
* 1 378
* 5 751
= 4477 59
refl 4476
law 4479
subst 4478 378 929 2531 4480
* 3863 17
* 4090 1
* 5 1620
= 4483 4484
spec 86 1 2018
spec 85 127 4486
spec 4485 17 4487
* 268 17
* 761 127
= 4490 3863
spec 2526 1 2527
refl 4489
law 4493
subst 4491 268 3863 4492 4494
= 1 4490
* 142 59
= 4250 4497
spec 4403 1 4404
spec 4498 17 4499
subst 4496 4489 4473 4500 4494
subst 4475 4489 4482 4495 4501
subst 4475 4482 4476 4488 4502
subst 4475 4476 4470 4481 4503
subst 4466 70 3778 3985 4468
subst 4472 4473 4470 4504 4505
subst 4471 4464 4470 4506 4468
* 929 1
= 4375 1
* 17 3863
= 4378 1
* 3778 127
* 2523 1
* 5 268
= 4513 4514
spec 85 17 4486
spec 4515 127 4516
* 70 127
= 4392 2525
refl 4518
law 4520
subst 4519 70 3778 3985 4521
= 1 4392
all 4498
spec 86 17 2018
spec 4524 1 4525
spec 4387 127 4526
subst 4523 4518 4510 4527 4521
subst 4511 4518 4512 4522 4528
subst 4511 4512 4470 4517 4529
* 17 268
= 4410 268
refl 4531
law 4533
subst 4532 268 3863 4492 4534
* 2521 1
* 127 1620
= 4536 4537
spec 4524 127 4525
spec 4538 1 4539
subst 4509 4531 4510 4535 4540
subst 4509 4510 4470 4530 4541
= 4364 64
refl 1751
law 4544
subst 4543 378 929 2531 4545
subst 4463 4508 4470 4542 4546
subst 4463 4470 4464 4507 4547
subst 4463 4464 163 4469 4548
mp 1752 4462 4549
intro 4550
mp 4461 2018 4551
intro 4552
gen 4553
mp 943 2018 4554
intro 4555
dne 4556
intro 4557
gen 4558
gen 4559
gen 4560
mp 1759 4456 4561
intro 4562
= 25 17
imp 4564 89
all 4565
imp 4566 89
imp 398 1538
all 4568
imp 4569 89
imp 298 4570
imp 4571 89
imp 4572 89
imp 527 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 2637 4578
= 25 142
imp 4580 89
all 4581
imp 4582 89
imp 4583 1744
all 4584
spec 1747 5 2018
spec 4585 5 4586
spec 4579 1 4587
spec 107 5 2018
mp 4567 4588 4589
gen 4590
gen 4591
mp 1750 4563 4592
intro 4593
= 25 313
imp 4595 89
all 4596
imp 4597 89
imp 4598 1744
all 4599
all 4600
imp 1747 4601
all 4602
= 25 0
imp 4604 89
all 4605
imp 4606 89
imp 4607 1744
all 4608
all 4609
ind 1747
imp 446 1482
all 4612
imp 4613 89
imp 92 4614
imp 4615 89
imp 4616 89
imp 298 4617
imp 4618 89
spec 1742 1 2018
imp 446 446
imp 298 4621
all 4622
imp 4623 89
imp 1427 4624
imp 4625 89
imp 4626 89
imp 944 4627
imp 4628 89
spec 1480 5 2018
mp 4607 4630 2018
subst 1399 5 0 4631 3704
spec 1490 1 2018
subst 4629 0 5 4632 4633
mp 4619 4620 4634
intro 4635
intro 4636
gen 4637
gen 4638
mp 4610 4611 4639
imp 780 1205
= 1503 17
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 453 4646
imp 4647 89
imp 523 4648
imp 4649 89
imp 4641 4650
imp 4651 89
imp 4652 89
all 4653
spec 1536 1 2018
spec 1535 5 4655
imp 1735 89
all 4657
imp 4658 89
imp 1671 89
all 4660
= 25 394
imp 4662 89
all 4663
imp 4664 89
imp 4665 1744
= 25 542
imp 4667 89
all 4668
imp 4669 89
imp 4670 1744
all 4671
spec 4672 1 2018
spec 4666 17 4673
spec 282 1 2018
spec 281 127 4675
= 128 591
imp 4677 89
all 4678
imp 4679 89
imp 665 201
imp 1097 4681
spec 3537 17 3538
spec 4682 313 4683
mp 4649 2018 2018
intro 4685
intro 4686
mp 4651 2018 4687
intro 4688
dne 4689
imp 2495 89
imp 2497 259
imp 112 4692
spec 225 0 2018
spec 4693 17 4694
spec 112 17 2018
mp 2675 4695 4696
refl 0
law 4698
subst 206 0 17 2018 4699
mp 780 2018 4700
intro 4701
mp 4691 4697 4702
mp 523 4690 4703
mp 453 2018 2018
intro 4705
intro 4706
mp 4647 4704 4707
intro 4708
dne 4709
mp 453 4684 4710
mp 4680 4711 2018
mp 2897 4676 4712
mp 393 4674 4713
imp 1777 1655
all 4715
imp 4716 89
imp 527 4717
imp 4718 89
imp 4719 89
imp 398 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
spec 4723 1 2018
= 17 127
imp 2378 4727
+ 1588 127
= 4729 142
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 750 4734
imp 4735 89
imp 2383 4736
imp 4737 89
imp 4728 4738
imp 4739 89
imp 1777 298
imp 527 4741
all 4742
imp 4743 89
imp 398 4744
imp 4745 89
imp 4746 89
imp 446 4747
imp 4748 89
imp 4749 4722
imp 4740 4750
= 5 142
imp 4259 4752
= 246 542
imp 4754 89
all 4755
imp 4756 89
+ 2997 17
= 4758 394
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 713 4763
imp 4764 89
imp 4757 4765
imp 4766 89
imp 4753 4767
imp 4768 89
imp 3131 298
imp 446 4770
all 4771
imp 4772 89
imp 1777 4773
imp 4774 89
imp 4775 89
imp 298 4776
imp 4777 89
imp 3131 4741
all 4779
imp 4780 89
imp 398 4781
imp 4782 89
imp 4783 89
imp 1777 4784
imp 4785 89
imp 4778 4786
imp 4769 4787
all 4788
= 542 0
imp 4790 1714
= 246 549
imp 4792 89
all 4793
imp 4794 89
= 184 549
imp 4796 89
all 4797
imp 4798 89
+ 3041 17
= 4800 127
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4799 4805
imp 4806 89
imp 4795 4807
imp 4808 89
imp 4791 4809
imp 4810 89
imp 3145 298
imp 446 4812
all 4813
imp 4814 89
imp 3131 4815
imp 4816 89
imp 4817 89
imp 298 4818
imp 4819 89
imp 3145 1547
all 4821
imp 4822 89
imp 446 4823
imp 4824 89
imp 4825 89
imp 3131 4826
imp 4827 89
imp 4820 4828
imp 4811 4829
all 4830
all 4831
spec 1740 127 2018
spec 4832 17 4833
spec 4789 5 4834
spec 4751 1 4835
mp 1727 4836 2018
mp 1671 4837 2018
mp 1735 4726 4838
intro 4839
mp 4725 2018 4840
intro 4841
gen 4842
mp 4661 4714 4843
intro 4844
dne 4845
mp 4659 2018 4846
intro 4847
gen 4848
mp 4654 4656 4849
intro 4850
dne 4851
mp 1744 2018 4852
intro 4853
subst 4629 0 5 4315 4633
mp 4619 4620 4855
intro 4856
mp 1744 2018 4857
intro 4858
mp 1340 4854 4859
intro 4860
dne 4861
intro 4862
gen 4863
gen 4864
intro 4865
gen 4866
mp 4603 4640 4867
mp 1748 4594 4868
intro 4869
imp 398 4741
all 4871
imp 4872 89
imp 398 4873
imp 4874 89
imp 4875 89
imp 527 4876
imp 4877 89
imp 4878 4722
imp 1777 1538
all 4880
imp 4881 89
imp 298 4882
imp 4883 89
imp 4884 89
imp 398 4885
imp 4886 89
imp 446 4741
all 4888
imp 4889 89
imp 398 4890
imp 4891 89
imp 4892 89
imp 298 4893
imp 4894 89
imp 4887 4895
all 4896
spec 1558 17 2018
spec 4897 127 4898
spec 4879 1 4899
+ 142 1588
= 1597 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
+ 142 4211
+ 394 2997
= 4909 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4749 4878
imp 4917 4918
* 549 5
+ 394 4920
+ 127 3041
= 4921 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 398 4770
all 4930
imp 4931 89
imp 1777 4932
imp 4933 89
imp 4934 89
imp 527 4935
imp 4936 89
imp 4937 4778
imp 4929 4938
all 4939
* 720 5
+ 142 4941
+ 127 3184
= 4942 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 527 4812
all 4951
imp 4952 89
imp 3131 4953
imp 4954 89
imp 4955 89
imp 446 4956
imp 4957 89
imp 4958 4820
imp 4950 4959
all 4960
all 4961
spec 1676 127 2018
spec 4962 5 4963
spec 4940 17 4964
spec 4919 1 4965
imp 2378 1501
= 2403 142
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 760 4972
imp 4973 89
imp 2383 4974
imp 4975 89
imp 4967 4976
imp 4977 89
+ 17 4211
= 4979 4910
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4978 4986
+ 542 268
= 1574 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 2341 4995
all 4996
spec 1711 17 2018
spec 4997 127 4998
spec 4987 5 4999
mp 1727 5000 2018
mp 4908 4966 5001
mp 1671 5002 2018
mp 1663 4900 5003
intro 5004
intro 5005
gen 5006
gen 5007
gen 5008
gen 5009
mp 1741 4870 5010
intro 5011
imp 811 89
all 5013
imp 2306 89
all 5015
imp 5016 89
spec 1686 17 2018
spec 5017 5 5018
+ 394 1620
= 1619 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
spec 5025 1 2018
+ 5 70
* 17 0
+ 127 5030
= 5029 5031
spec 1703 0 2018
= 1574 1
+ 163 17
= 5035 1
* 127 0
+ 142 5037
= 1 5038
= 5038 1
add0 127
law 5041
= 5038 143
mul0 17
law 5044
refl 5031
law 5046
subst 5043 5030 0 5045 5047
subst 5040 2168 127 5042 5048
subst 5039 5031 127 5049 5047
= 5 127
imp 780 5051
= 184 127
imp 5053 89
all 5054
imp 5055 89
+ 268 17
= 5057 142
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
imp 523 5064
imp 5065 89
imp 5052 5066
imp 5067 89
imp 1713 781
= 162 394
imp 5070 89
imp 760 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 389 5076
imp 5077 89
imp 5069 5078
imp 5079 89
imp 2375 801
imp 5080 5081
spec 2417 1 2448
spec 5082 5 5083
mp 811 5084 2018
mp 5068 5085 2018
subst 5036 127 5031 5050 5086
+ 3778 5
= 1 5035
= 5035 42
refl 1521
law 5091
subst 5090 70 3778 3985 5092
subst 5089 1521 5088 5093 5092
+ 5 3778
= 25 42
spec 15 5 2018
spec 5096 3778 5097
= 1574 25
refl 5029
law 5100
subst 5099 70 3778 3985 5101
subst 5034 5095 5088 5098 5102
subst 5034 5088 1521 5094 5103
subst 5034 1521 5031 5087 5104
mp 5032 5033 5105
intro 5106
mp 1705 5028 5107
intro 5108
mp 5027 2018 5109
intro 5110
gen 5111
mp 5014 5019 5112
intro 5113
dne 5114
intro 5115
gen 5116
gen 5117
gen 5118
mp 1712 5012 5119
intro 5120
imp 2375 791
imp 2362 5122
imp 389 5123
imp 2414 766
imp 2400 5125
imp 2383 5126
all 5127
imp 2442 89
imp 453 5129
imp 5130 89
imp 2441 5131
imp 2428 5132
imp 523 5133
all 5134
all 5135
spec 1693 127 2018
spec 5136 17 5137
spec 5128 5 5138
spec 5124 1 5139
mp 523 5140 4703
mp 798 5141 2018
mp 1514 5142 2018
mp 819 2018 2018
intro 5144
intro 5145
mp 821 5143 5146
intro 5147
dne 5148
mp 819 2018 5149
intro 5150
= 475 1
mp 1502 2018 2018
intro 5153
intro 5154
mp 1513 2018 5155
intro 5156
dne 5157
mp 780 5158 2018
spec 3 1 2018
= 475 13
= 378 1
* 0 5
spec 49 5 2018
= 378 3778
subst 5165 17 0 2018 3873
subst 5162 5163 0 5164 5166
refl 818
law 5168
subst 5161 69 0 5167 5169
subst 5152 2 1 5160 5170
subst 5152 1 127 5159 5171
mp 819 2018 5172
intro 5173
mp 1760 5151 5174
intro 5175
dne 5176
intro 5177
intro 5178
gen 5179
gen 5180
gen 5181
gen 5182
mp 1700 5121 5183
intro 5184
mp 795 2018 2018
intro 5186
intro 5187
mp 797 2018 5188
intro 5189
dne 5190
mp 523 5191 2018
= 475 142
imp 5193 89
imp 1097 5194
imp 5195 89
= 1716 394
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 1097 5201
imp 5202 89
imp 750 5198
imp 5204 89
+ 4365 1
= 5206 542
imp 5207 89
imp 2387 5208
imp 5209 89
= 127 1
imp 1714 89
imp 5211 5212
+ 751 5
= 5214 394
imp 5215 89
imp 541 5216
imp 5217 89
+ 4365 17
= 5219 542
imp 5220 89
imp 895 5221
imp 5222 89
+ 1586 1
= 5224 542
imp 5225 89
imp 2387 5226
imp 5227 89
imp 2514 769
imp 5229 89
imp 5228 5230
imp 5223 5231
* 542 394
+ 5233 127
= 5234 549
imp 5235 89
imp 3078 5236
imp 5237 89
= 7 549
imp 5239 89
all 5240
imp 5241 89
+ 4211 1
= 5243 549
imp 5244 89
imp 5242 5245
imp 5246 89
= 394 5
imp 5211 89
imp 5248 5249
imp 5250 89
imp 5247 5251
imp 5238 5252
all 5253
= 695 720
imp 5255 89
all 5256
imp 5257 89
* 549 542
+ 5259 17
= 5260 720
imp 5261 89
imp 5258 5262
imp 5263 89
= 7 720
imp 5265 89
all 5266
imp 5267 89
+ 4920 1
= 5269 720
imp 5270 89
imp 5268 5271
imp 5272 89
= 542 5
imp 5274 769
imp 5275 89
imp 5273 5276
imp 5264 5277
all 5278
all 5279
= 695 896
imp 5281 89
all 5282
imp 5283 89
* 720 127
+ 5285 17
= 5286 896
imp 5287 89
imp 5284 5288
imp 5289 89
= 7 896
imp 5291 89
all 5292
imp 5293 89
+ 4941 1
= 5295 896
imp 5296 89
imp 5294 5297
imp 5298 89
imp 5299 771
imp 5290 5300
all 5301
all 5302
all 5303
= 752 903
imp 5305 89
imp 750 5306
imp 5307 89
= 762 903
imp 5309 89
imp 760 5310
imp 5311 89
imp 5312 771
imp 5308 5313
all 5314
all 5315
all 5316
all 5317
spec 778 394 2018
spec 5318 142 5319
spec 5304 127 5320
spec 5280 5 5321
spec 5254 1 5322
spec 5232 17 5323
mp 5218 5324 2018
mp 5205 5325 2018
mp 1714 2018 2018
intro 5327
intro 5328
mp 5213 5326 5329
intro 5330
dne 5331
subst 5210 5 17 5332 2018
intro 5333
mp 750 2018 2018
mp 5197 5335 2018
intro 5336
mp 5205 5334 5337
mp 756 2018 5338
intro 5339
gen 5340
mp 5199 2018 5341
intro 5342
dne 5343
intro 5344
mp 5200 2018 2018
intro 5346
intro 5347
mp 5202 2018 5348
intro 5349
dne 5350
mp 5200 5345 5351
intro 5352
mp 1097 2018 2018
intro 5354
intro 5355
mp 5202 2018 5356
intro 5357
dne 5358
mp 1097 5353 5359
intro 5360
imp 1713 4752
imp 389 5203
imp 5363 89
imp 5362 5364
mp 5363 2018 2018
intro 5366
intro 5367
mp 5365 2018 5368
intro 5369
dne 5370
mp 389 5371 2018
mp 5203 5361 5372
intro 5373
mp 788 2018 2018
intro 5375
intro 5376
mp 790 2018 5377
intro 5378
dne 5379
mp 788 5374 5380
intro 5381
mp 786 2018 2018
intro 5383
intro 5384
mp 790 2018 5385
intro 5386
dne 5387
mp 786 5382 5388
intro 5389
mp 791 5390 2018
mp 5196 2018 5391
intro 5392
gen 5393
mp 793 5192 5394
intro 5395
dne 5396
intro 5397
intro 5398
intro 5399
gen 5400
gen 5401
gen 5402
gen 5403
mp 1694 5185 5404
intro 5405
= 818 142
imp 5407 89
imp 453 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 259 5416
spec 1499 5 2018
spec 5417 1 5418
spec 4693 1 4694
spec 112 1 2018
mp 112 5420 5421
subst 206 0 1 2018 4699
mp 206 2018 5423
intro 5424
mp 2497 5422 5425
mp 259 5419 5426
imp 5014 89
imp 1713 206
imp 766 89
all 5430
imp 5431 89
imp 389 5432
imp 5433 89
imp 5429 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
spec 5437 5 2018
imp 791 2362
imp 766 2400
all 5442
imp 5131 2428
all 5444
all 5445
spec 826 127 2018
spec 5446 17 5447
spec 5443 5 5448
spec 5441 1 5449
mp 822 5450 2018
mp 798 5440 5451
intro 5452
mp 5439 2018 5453
intro 5454
gen 5455
mp 1493 2018 5456
intro 5457
dne 5458
mp 5428 2018 5459
intro 5460
gen 5461
mp 1496 5427 5462
intro 5463
dne 5464
mp 1685 2018 5465
intro 5466
= 0 0
imp 206 5468
* 5 0
+ 5470 1
= 5471 17
imp 5472 89
imp 409 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 259 5478
imp 5479 89
imp 5469 5480
imp 5481 89
spec 1683 0 2018
intro 4699
mp 5469 2018 5484
spec 2498 1 2499
mp 259 5486 2018
subst 1205 1 0 2018 2078
mp 2496 5487 5488
intro 5489
dne 5490
intro 5491
mp 5479 5485 5492
intro 5493
mp 5482 5483 5494
intro 5495
mp 1685 2018 5496
intro 5497
mp 207 5467 5498
intro 5499
dne 5500
gen 5501
gen 5502
mp 1687 5406 5503
intro 5504
+ 127 69
+ 0 70
= 5506 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
spec 1584 1 2018
spec 1583 5 5515
+ 142 69
= 5517 5507
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
+ 142 70
= 5506 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
+ 142 163
+ 394 268
= 5533 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
+ 394 163
+ 17 268
= 5542 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
= 5533 5543
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5550 5557
imp 5541 5558
+ 394 761
= 5560 1630
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
= 5560 1621
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 1628 5574
imp 5567 5575
all 5576
spec 1617 1 2018
spec 1616 5 5578
spec 5577 17 5579
spec 5559 0 5580
+ 127 70
= 5517 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
= 1574 5534
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5550 5596
spec 1640 1 2018
spec 1639 17 5598
spec 5597 5 5599
= 70 394
imp 5601 89
all 5602
imp 5603 89
+ 394 4211
+ 17 2997
= 5605 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 5550
imp 5604 5614
= 268 542
imp 5616 89
all 5617
imp 5618 89
+ 127 4920
+ 17 3041
= 5620 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 1628
imp 5619 5629
all 5630
spec 1650 1 2018
spec 1649 127 5632
spec 5631 17 5633
spec 5615 5 5634
mp 1660 2018 2018
intro 5636
intro 5637
mp 1662 2018 5638
intro 5639
dne 5640
mp 527 2018 2018
intro 5642
intro 5643
mp 1659 5641 5644
intro 5645
dne 5646
mp 527 5635 5647
mp 1596 5648 2018
mp 5589 5600 5649
mp 5532 5581 5650
spec 1653 1 2018
spec 1652 17 5652
mp 446 2018 2018
intro 5654
intro 5655
mp 1662 2018 5656
intro 5657
dne 5658
mp 446 5653 5659
mp 5524 5651 5660
mp 5514 5516 5661
mp 298 2018 5662
mp 527 2018 5647
imp 1777 446
imp 398 5665
all 5666
imp 5667 89
imp 5604 5668
imp 5669 89
imp 5670 89
imp 3999 5671
mp 5670 2018 2018
intro 5673
intro 5674
mp 5672 2018 5675
intro 5676
dne 5677
mp 5667 2018 2018
intro 5679
intro 5680
mp 5669 5678 5681
intro 5682
dne 5683
spec 5666 1 5684
+ 394 69
= 5686 5507
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
spec 1583 127 5515
= 5686 5525
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
+ 542 163
= 5702 5534
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 5702 5543
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5550 5716
imp 5709 5717
+ 549 761
= 5719 1630
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
= 5719 1621
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 1628 5733
imp 5726 5734
all 5735
spec 1616 127 5578
spec 5736 17 5737
spec 5718 0 5738
+ 394 70
= 5517 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
spec 5597 127 5599
= 70 542
imp 5749 89
all 5750
imp 5751 89
= 4921 5621
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 5550
imp 5752 5760
= 268 549
imp 5762 89
all 5763
imp 5764 89
+ 127 4941
+ 17 3184
= 5766 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 1628
imp 5765 5775
all 5776
spec 1649 142 5632
spec 5777 17 5778
spec 5761 127 5779
mp 398 5780 2018
+ 142 2997
= 5605 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
+ 542 4920
= 5790 5621
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 17 4920
+ 542 3041
= 5798 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5797 5806
+ 17 4941
= 5808 4943
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5774 5815
all 5816
spec 1640 142 2018
spec 5817 127 5818
spec 5807 17 5819
mp 5789 5820 2018
mp 4917 5781 5821
mp 5747 5748 5822
mp 5701 5739 5823
mp 446 5653 2018
mp 5524 5824 5825
mp 5693 5694 5826
mp 527 5685 5827
mp 398 5828 2018
intro 5829
intro 5830
gen 5831
mp 1665 5664 5832
intro 5833
mp 1668 5663 5834
intro 5835
intro 5836
intro 5837
gen 5838
gen 5839
gen 5840
gen 5841
mp 1677 5505 5842
intro 5843
+ 0 1620
= 1619 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
+ 17 5037
= 5853 1575
imp 5854 89
all 5855
imp 5856 89
spec 5850 0 2018
+ 5 5030
= 5859 5507
spec 5855 1 2018
= 5853 1
= 163 1
+ 0 163
= 1 5864
= 5864 1
+ 0 3778
spec 3 3778 2018
= 5864 2
refl 5507
law 5870
subst 5869 70 3778 3985 5871
subst 5866 5867 3778 5868 5872
subst 5865 5507 3778 5873 5871
subst 5863 3778 5507 5874 3985
subst 3984 70 5 2018 3987
subst 768 70 5507 5875 5876
+ 5 0
add0 5
law 5879
= 5853 25
refl 5859
law 5882
subst 5881 5030 0 5045 5883
subst 5862 5878 5 5880 5884
subst 5862 5 5507 5877 5885
mp 5860 5861 5886
intro 5887
mp 5857 5858 5888
intro 5889
mp 5852 2018 5890
intro 5891
gen 5892
mp 943 2018 5893
intro 5894
dne 5895
intro 5896
gen 5897
gen 5898
mp 1654 5844 5899
intro 5900
+ 127 2997
= 4909 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
+ 142 3041
= 4921 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
+ 542 4941
+ 394 3184
= 5918 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
* 549 378
+ 394 5927
= 5928 5910
imp 5929 89
all 5930
imp 5931 89
spec 5924 69 2018
* 542 69
+ 142 5934
* 542 70
+ 127 5936
= 5935 5937
spec 5930 70 2018
= 5928 1
* 4209 5
+ 142 5941
* 549 127
* 5943 17
+ 394 5944
= 5945 1
+ 394 4209
= 5947 1
= 4909 1
+ 127 4210
* 5943 5
+ 142 5951
= 5952 1
* 17 542
* 1 5954
+ 5955 127
* 549 163
+ 142 5957
= 1 5958
= 5958 1
+ 127 5955
+ 1 142
= 143 5962
spec 15 127 2018
spec 5963 5955 5964
= 5958 143
= 5957 1
* 542 3778
* 549 2523
= 5969 1
* 1 4209
* 5 5943
= 5972 59
* 1 549
= 3041 5974
spec 66 542 2018
spec 5975 17 5976
refl 5971
law 5978
subst 5973 4209 5954 5977 5979
* 1 542
* 5981 17
* 5 549
* 5983 1
* 5 3041
= 5984 5985
spec 85 542 4486
spec 5986 17 5987
* 2997 17
* 4920 127
= 5990 3863
spec 5975 1 5976
refl 5989
law 5993
subst 5991 2997 5981 5992 5994
= 1 5990
* 4920 1
* 549 59
= 5997 5998
* 4941 1
* 720 59
= 6000 6001
all 6002
spec 86 542 2018
spec 6003 1 6004
spec 5999 17 6005
subst 5996 5989 5968 6006 5994
subst 5970 5989 5982 5995 6007
subst 5970 5982 5971 5988 6008
subst 5970 5971 5955 5980 6009
= 5957 3041
refl 5936
law 6012
subst 6011 70 3778 3985 6013
subst 5967 5968 5955 6010 6014
refl 5937
law 6016
subst 5966 5936 5955 6015 6017
subst 5960 5961 5956 5965 6018
subst 5959 5937 5956 6019 6017
= 5952 143
= 5951 1
* 5954 1
* 127 549
* 6024 5
= 6025 1
* 17 5981
* 127 5983
= 6028 1
* 3778 542
spec 4515 542 4516
* 70 542
* 163 549
= 6033 5974
refl 6032
law 6035
subst 6034 70 3778 3985 6036
= 1 6033
spec 4387 542 4526
subst 6038 6032 6027 6039 6036
subst 6029 6032 6030 6037 6040
subst 6029 6030 5955 6031 6041
* 17 2997
* 127 4920
= 6044 268
refl 6043
law 6046
subst 6045 2997 5981 5992 6047
* 6024 1
* 127 3041
= 6049 6050
spec 4524 542 4525
spec 6051 1 6052
subst 6026 6043 6027 6048 6053
subst 6026 6027 5955 6042 6054
= 5951 64
refl 4210
law 6057
subst 6056 4209 5954 5977 6058
subst 6022 6023 5955 6055 6059
refl 5950
law 6061
subst 6021 4210 5955 6060 6062
subst 5953 5961 5956 5965 6063
subst 5953 5956 5937 6020 6064
+ 142 64
= 4909 6066
= 1 5943
refl 4209
law 6069
subst 6068 4209 394 2018 6070
refl 1589
law 6072
subst 6067 394 4209 6071 6073
subst 5949 5950 5937 6065 6074
subst 5948 1589 5937 6075 2018
+ 394 3778
= 5945 6077
refl 5942
law 6079
subst 6078 4209 394 2018 6080
subst 5946 1587 5937 6076 6081
* 5 5954
+ 6083 142
= 1 5945
+ 142 6083
+ 1 394
= 3083 6087
spec 15 142 2018
spec 6088 6083 6089
= 5945 3083
= 5944 1
* 5954 5
* 6024 17
= 6094 1
* 5 542
* 17 6096
* 17 549
* 127 6098
= 6099 1
* 1069 542
= 4508 4531
spec 4388 17 4389
spec 6102 542 6103
* 69 542
* 378 549
= 6106 5974
refl 6105
law 6108
subst 6107 69 1069 3866 6109
= 1 6106
= 1751 4464
spec 4524 5 4525
spec 6112 542 6113
subst 6111 6105 6097 6114 6109
subst 6100 6105 6101 6110 6115
subst 6100 6101 6083 6104 6116
* 17 4211
* 549 17
* 127 6119
= 6120 268
spec 5975 5 5976
refl 6118
law 6123
subst 6121 4211 6096 6122 6124
spec 6051 5 6052
subst 6095 6118 6097 6125 6126
subst 6095 6097 6083 6117 6127
= 5944 3778
refl 5941
law 6130
subst 6129 4209 5954 5977 6131
subst 6092 6093 6083 6128 6132
subst 6091 5941 6083 6133 6080
subst 5946 6086 6084 6090 6134
subst 6085 5942 6084 6135 6080
= 5928 3083
= 5927 1
* 542 1069
* 549 929
= 6140 1
* 5 4209
* 17 5943
= 6143 70
refl 6142
law 6145
subst 6144 4209 5954 5977 6146
* 6096 17
* 6098 1
* 17 3041
= 6149 6150
spec 4388 542 4389
spec 6151 17 6152
* 4211 17
* 6119 127
= 6155 3863
refl 6154
law 6157
subst 6156 4211 6096 6122 6158
= 1 6155
* 6119 1
* 549 70
= 6161 6162
spec 6003 5 6004
spec 6163 17 6164
subst 6160 6154 6139 6165 6158
subst 6141 6154 6148 6159 6166
subst 6141 6148 6142 6153 6167
subst 6141 6142 6083 6147 6168
= 5927 3041
refl 5934
law 6171
subst 6170 69 1069 3866 6172
subst 6138 6139 6083 6169 6173
refl 5935
law 6175
subst 6137 5934 6083 6174 6176
subst 5940 6086 6084 6090 6177
subst 5940 6084 5942 6136 6178
subst 5940 5942 5937 6082 6179
mp 5938 5939 6180
intro 6181
mp 5932 5933 6182
intro 6183
mp 5926 2018 6184
intro 6185
gen 6186
mp 1592 2018 6187
intro 6188
dne 6189
mp 5917 2018 6190
intro 6191
gen 6192
mp 1595 2018 6193
intro 6194
dne 6195
mp 5909 2018 6196
intro 6197
gen 6198
mp 1644 2018 6199
intro 6200
dne 6201
intro 6202
intro 6203
gen 6204
gen 6205
gen 6206
gen 6207
mp 1651 5901 6208
intro 6209
spec 4915 1 2018
= 1621 1619
spec 4903 5 2018
+ 142 2388
= 1 6214
refl 1619
law 6216
subst 6215 1619 1621 2018 6217
mp 6212 6213 6218
intro 6219
mp 4905 6211 6220
intro 6221
mp 4917 2018 6222
intro 6223
gen 6224
mp 1624 2018 6225
intro 6226
dne 6227
mp 4908 2018 6228
intro 6229
gen 6230
mp 1627 2018 6231
intro 6232
dne 6233
intro 6234
gen 6235
gen 6236
gen 6237
mp 1641 6210 6238
intro 6239
= 5605 5902
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
= 5790 5910
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
+ 549 4941
= 6255 5919
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
* 896 5
+ 720 6263
* 896 1
+ 542 6265
= 6264 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
* 720 148
+ 549 6274
= 6275 5919
imp 6276 89
all 6277
imp 6278 89
spec 6271 150 2018
* 549 150
+ 542 6281
* 549 25
+ 142 6283
= 6282 6284
spec 6277 25 2018
= 6275 1
+ 542 5943
+ 6288 4920
* 720 142
+ 549 6290
* 720 17
+ 6291 6292
= 6293 1
+ 394 6119
+ 6295 4920
+ 542 5285
+ 6297 6292
= 6298 1
+ 4921 6119
+ 542 6292
+ 6301 5285
= 6302 1
+ 5910 6119
+ 394 4941
+ 6305 5285
= 6306 1
+ 6098 142
+ 5974 6308
* 720 150
+ 394 6310
= 1 6311
= 6311 1
+ 5974 6098
+ 142 6314
* 5 720
* 127 720
+ 6316 6317
+ 394 6318
= 6319 1
+ 142 6098
+ 5974 6321
+ 394 6317
+ 6316 6323
+ 6316 1
= 6324 6325
spec 6088 6098 6089
refl 6322
law 6328
subst 6326 6321 6308 6327 6329
+ 394 6325
+ 6316 3083
= 6331 6332
+ 542 8
+ 5 3094
= 6334 6335
all 6336
spec 34 142 2018
spec 6337 5974 6338
spec 6333 6098 6339
subst 6320 6322 6309 6330 6340
= 6311 3083
= 6310 1
* 549 42
+ 5 127
* 720 6345
= 6346 1
+ 3041 6119
+ 4941 5285
= 6349 1
+ 5974 6119
+ 6316 5285
= 6352 6325
* 1 720
= 3184 6354
spec 66 549 2018
spec 6355 17 6356
refl 6351
law 6358
subst 6353 6119 6098 6357 6359
+ 1 5285
= 6349 6361
spec 6355 1 6356
refl 6348
law 6364
subst 6362 3041 5974 6363 6365
subst 6350 6351 6314 6360 6366
* 720 8
+ 4941 3184
= 6368 6369
* 896 8
+ 6263 6265
= 6371 6372
all 6373
spec 74 549 2018
spec 6374 1 6375
spec 6370 17 6376
subst 6347 6348 6314 6367 6377
= 6310 3184
spec 2160 1 2161
refl 6283
law 6381
subst 6379 25 42 6380 6382
subst 6343 6344 6314 6378 6383
refl 6284
law 6385
subst 6342 6283 6314 6384 6386
subst 6313 6315 6309 6341 6387
subst 6312 6284 6309 6388 6386
+ 5974 142
+ 6390 6098
+ 6316 394
+ 6392 6317
= 6393 1
+ 6392 1
= 6395 6332
* 17 896
+ 6397 5
+ 6398 1
+ 6397 8
= 6399 6400
all 6401
spec 23 5974 2018
spec 6402 142 6403
spec 6396 6098 6404
subst 6394 6322 6309 6330 6405
+ 6390 6119
+ 6392 5285
= 6408 6395
refl 6407
law 6410
subst 6409 6119 6098 6357 6411
= 6306 6361
= 6305 1
+ 142 5974
spec 6088 5974 6089
= 6305 3083
refl 5910
law 6418
subst 6417 3041 5974 6363 6419
subst 6414 6415 6390 6416 6420
refl 6304
law 6422
subst 6413 5910 6390 6421 6423
subst 6307 6407 6391 6412 6424
subst 6307 6391 6309 6406 6425
subst 6307 6309 6284 6389 6426
= 6302 6361
refl 6300
law 6429
subst 6428 4921 5910 2018 6430
subst 6303 6304 6284 6427 6431
+ 6098 394
+ 5983 6433
= 1 6302
+ 5983 394
+ 6436 6098
* 17 720
+ 6438 542
+ 6439 6317
= 6440 1
+ 394 6098
+ 5983 6442
+ 542 6317
+ 6438 6444
+ 6438 1
= 6445 6446
+ 1 542
= 3094 6448
spec 15 394 2018
spec 6449 6098 6450
refl 6443
law 6452
subst 6447 6442 6433 6451 6453
+ 6439 1
+ 6438 3094
= 6455 6456
* 127 896
+ 6458 5
+ 6459 1
+ 6458 8
= 6460 6461
all 6462
spec 23 5983 2018
spec 6463 394 6464
spec 6457 6098 6465
subst 6441 6443 6434 6454 6466
+ 6436 6119
+ 6439 5285
= 6469 6455
refl 6468
law 6471
subst 6470 6119 6098 6357 6472
= 6301 1
+ 394 5983
spec 6449 5983 6450
= 6301 3094
spec 6355 5 6356
refl 4921
law 6479
subst 6477 4920 5983 6478 6480
subst 6474 6475 6436 6476 6481
subst 6428 4921 6436 6482 6430
subst 6303 6468 6437 6473 6483
subst 6303 6437 6434 6467 6484
subst 6435 6300 6434 6485 6430
+ 6433 5983
+ 6317 542
+ 6488 6438
= 6489 1
+ 6098 6436
+ 6317 6446
+ 6317 1
+ 6438 6493
= 6492 6494
* 142 896
+ 6496 8
+ 6496 1
+ 5 6498
= 6497 6499
all 6500
spec 34 6098 2018
spec 6501 5983 6502
spec 6495 394 6503
+ 6098 6475
+ 542 6438
+ 6317 6506
= 6507 6493
refl 6505
law 6509
subst 6508 6475 6436 6476 6510
+ 6488 1
+ 6317 3094
= 6512 6513
+ 6496 5
+ 6515 1
= 6516 6497
all 6517
spec 23 6098 2018
spec 6518 394 6519
spec 6514 5983 6520
subst 6490 6505 6491 6511 6521
subst 6490 6491 6434 6504 6522
+ 6433 4920
+ 6488 6292
= 6525 6512
refl 6524
law 6527
subst 6526 4920 5983 6478 6528
+ 1 6292
= 6298 6530
= 6297 1
= 6297 3094
refl 6295
law 6534
subst 6533 6119 6098 6357 6535
subst 6532 6442 6433 6451 6536
refl 6296
law 6538
subst 6531 6295 6433 6537 6539
subst 6299 6524 6487 6529 6540
subst 6299 6487 6434 6523 6541
subst 6299 6434 6300 6486 6542
subst 6299 6300 6284 6432 6543
= 6293 6530
refl 6289
law 6546
subst 6545 6288 6295 2018 6547
subst 6294 6296 6284 6544 6548
+ 6024 542
+ 5983 6550
= 1 6293
+ 6550 5983
* 142 720
+ 6554 549
+ 6555 6438
= 6556 1
+ 5983 542
+ 6024 6558
+ 6554 6446
+ 6554 1
+ 6438 6561
= 6560 6562
* 394 896
+ 6564 8
+ 6564 1
+ 5 6566
= 6565 6567
all 6568
spec 34 6024 2018
spec 6569 5983 6570
spec 6563 542 6571
+ 542 5983
+ 6024 6573
+ 549 6438
+ 6554 6575
= 6576 6561
+ 549 1
+ 1 549
= 6578 6579
spec 15 542 2018
spec 6580 5983 6581
refl 6574
law 6583
subst 6577 6573 6558 6582 6584
+ 6555 1
+ 6554 6578
= 6586 6587
+ 6564 5
+ 6589 1
= 6590 6565
all 6591
spec 23 6024 2018
spec 6592 542 6593
spec 6588 5983 6594
subst 6557 6574 6559 6585 6595
subst 6557 6559 6551 6572 6596
+ 6550 4920
+ 6555 6292
= 6599 6586
refl 6598
law 6601
subst 6600 4920 5983 6478 6602
= 6291 1
+ 542 6024
spec 6580 6024 6581
= 6291 6578
spec 6355 127 6356
refl 6288
law 6609
subst 6607 5943 6024 6608 6610
subst 6604 6605 6550 6606 6611
subst 6545 6288 6550 6612 6547
subst 6294 6598 6553 6603 6613
subst 6294 6553 6551 6597 6614
subst 6552 6289 6551 6615 6547
+ 5983 6024
+ 542 6617
+ 6438 6554
+ 549 6619
= 6620 1
+ 5983 6605
+ 549 6554
+ 6438 6623
= 6624 6446
refl 6622
law 6626
subst 6625 6605 6550 6606 6627
+ 549 6446
+ 6438 6578
= 6629 6630
+ 720 8
+ 720 1
+ 5 6633
= 6632 6634
all 6635
spec 34 542 2018
spec 6636 5983 6637
spec 6631 6024 6638
subst 6621 6622 6551 6628 6639
= 6275 6578
= 6274 1
* 549 6345
+ 17 142
* 720 6644
= 6645 1
+ 4920 5943
+ 6292 6290
= 6648 1
+ 5983 5943
+ 6438 6290
= 6651 6446
refl 6650
law 6653
subst 6652 5943 6024 6608 6654
+ 1 6290
= 6648 6656
refl 6647
law 6658
subst 6657 4920 5983 6478 6659
subst 6649 6650 6617 6655 6660
* 720 25
+ 6292 3184
= 6662 6663
spec 6374 5 6375
spec 6664 127 6665
subst 6646 6647 6617 6661 6666
= 6274 3184
spec 5963 5 5964
refl 6281
law 6670
subst 6668 150 6345 6669 6671
subst 6642 6643 6617 6667 6672
refl 6282
law 6674
subst 6641 6281 6617 6673 6675
subst 6287 6618 6551 6640 6676
subst 6287 6551 6289 6616 6677
subst 6287 6289 6284 6549 6678
mp 6285 6286 6679
intro 6680
mp 6279 6280 6681
intro 6682
mp 6273 2018 6683
intro 6684
gen 6685
mp 5913 2018 6686
intro 6687
dne 6688
mp 6262 2018 6689
intro 6690
gen 6691
mp 5916 2018 6692
intro 6693
dne 6694
mp 6254 2018 6695
intro 6696
gen 6697
mp 1592 2018 6698
intro 6699
dne 6700
mp 6247 2018 6701
intro 6702
gen 6703
mp 1595 2018 6704
intro 6705
dne 6706
intro 6707
intro 6708
gen 6709
gen 6710
gen 6711
gen 6712
mp 1618 6240 6713
intro 6714
+ 127 161
= 1620 6716
imp 6717 89
all 6718
imp 6719 89
= 1620 161
imp 6721 89
all 6722
imp 6723 89
+ 142 5
= 1588 6725
imp 6726 89
all 6727
imp 6728 89
= 1588 142
imp 6730 89
all 6731
imp 6732 89
imp 6729 6733
imp 4146 6734
= 2997 18
imp 6736 89
all 6737
imp 6738 89
imp 6739 3010
imp 3001 6740
all 6741
spec 1572 127 2018
spec 6742 17 6743
spec 6735 163 6744
= 163 163
spec 6722 5 2018
refl 163
law 6748
mp 6746 6747 6749
intro 6750
mp 6724 6745 6751
= 268 1574
spec 6718 1 2018
= 761 1
= 1 6716
refl 1574
law 6757
subst 6756 1574 1575 2018 6758
+ 0 761
= 1 6760
= 6760 1
+ 0 3863
spec 3 3863 2018
= 6760 2
refl 1575
law 6766
subst 6765 268 3863 4492 6767
subst 6762 6763 3863 6764 6768
subst 6761 1575 3863 6769 6767
subst 6755 3863 1575 6770 4492
subst 6755 1575 1574 6759 6771
mp 6753 6754 6772
intro 6773
mp 6720 6752 6774
mp 1645 2018 6775
intro 6776
gen 6777
mp 1578 2018 6778
intro 6779
dne 6780
mp 272 2018 6781
intro 6782
gen 6783
mp 1581 2018 6784
intro 6785
dne 6786
intro 6787
gen 6788
gen 6789
mp 1585 6715 6790
intro 6791
+ 5 17
= 268 6793
imp 6794 89
all 6795
imp 6796 89
= 1620 18
imp 6798 89
all 6799
imp 6800 89
imp 6801 2569
imp 3786 6802
= 1588 18
imp 6804 89
all 6805
imp 6806 89
imp 6807 4146
imp 3795 6808
all 6809
spec 1567 17 2018
spec 6810 1 6811
spec 6803 5 6812
mp 1154 6813 2018
spec 5096 1 5097
subst 2569 8 13 6815 2018
mp 6797 6814 6816
intro 6817
intro 6818
gen 6819
gen 6820
gen 6821
mp 1573 6792 6822
intro 6823
+ 127 17
= 1620 6825
imp 6826 89
all 6827
= 1588 127
imp 6829 89
all 6830
imp 6831 89
+ 142 127
+ 6833 1
= 6834 142
imp 6835 89
all 6836
imp 6837 89
spec 102 142 2018
subst 3001 0 17 2504 6839
intro 6840
= 128 0
imp 6842 89
all 6843
imp 6844 89
spec 1480 17 2018
+ 127 142
+ 6847 1
+ 0 142
= 6848 6849
imp 6850 89
all 6851
imp 6852 89
+ 6725 1
+ 0 5
= 6854 6855
imp 6856 89
all 6857
imp 6858 89
= 143 0
imp 6860 89
all 6861
imp 6862 89
imp 6859 6863
+ 505 1
= 6865 18
imp 6866 89
all 6867
imp 6868 89
= 3083 17
imp 6870 89
all 6871
imp 6872 89
imp 6869 6873
all 6874
spec 181 17 2018
spec 6875 0 6876
spec 6864 127 6877
= 6834 6849
imp 6879 89
all 6880
imp 6881 89
= 6848 6833
imp 6883 89
all 6884
imp 6885 89
+ 142 394
+ 6887 1
+ 394 142
= 6888 6889
imp 6890 89
all 6891
imp 6892 89
+ 6889 1
= 6894 5
imp 6895 89
all 6896
imp 6897 89
= 6888 5
imp 6899 89
all 6900
imp 6901 89
imp 6898 6902
imp 6893 6903
+ 0 127
+ 394 542
+ 6906 1
= 6907 17
imp 6908 89
all 6909
imp 6910 89
= 6907 5
imp 6912 89
all 6913
imp 6914 89
imp 123 6915
imp 6911 6916
all 6917
+ 17 127
spec 140 6919 2018
spec 6918 6825 6920
spec 6904 6905 6921
= 6919 6825
= 6847 1
imp 6924 6902
spec 125 6919 2018
spec 6925 6825 6926
= 1 6833
spec 5963 17 5964
refl 6825
law 6930
subst 6928 6825 6919 6929 6931
mp 6923 6927 6932
mp 6886 6922 6933
= 143 6849
imp 6935 89
all 6936
imp 6937 89
= 6894 394
imp 6939 89
all 6940
imp 6941 89
imp 3091 6898
imp 6942 6943
+ 542 394
+ 6945 1
= 6946 17
imp 6947 89
all 6948
imp 6949 89
= 6946 5
imp 6951 89
all 6952
imp 6953 89
imp 123 6954
imp 6950 6955
all 6956
spec 140 6825 2018
spec 6957 127 6958
spec 6944 6905 6959
mp 6838 6960 2018
= 127 6905
= 142 1
imp 6963 3091
spec 125 127 2018
spec 6964 6905 6965
= 1 6849
spec 3 127 2018
refl 6905
law 6969
subst 6967 6905 127 6968 6970
mp 6962 6966 6971
mp 6938 6961 6972
mp 6882 6934 6973
mp 6853 6878 6974
mp 6845 6846 6975
mp 780 6841 6976
intro 6977
= 5224 142
imp 6979 89
all 6980
imp 6981 89
= 6834 1586
imp 6983 89
all 6984
imp 6985 89
= 6894 4209
imp 6987 89
all 6988
imp 6989 89
+ 4209 1
= 6991 5
imp 6992 89
all 6993
imp 6994 89
imp 6995 6898
imp 6990 6996
spec 6957 1620 6958
spec 6997 127 6998
= 6825 1620
= 6833 1
imp 7001 6898
spec 125 6825 2018
spec 7002 1620 7003
= 1 1586
refl 1620
law 7006
subst 7005 1620 6825 2018 7007
mp 7000 7004 7008
mp 6986 6999 7009
= 2389 142
imp 7011 89
all 7012
imp 7013 89
= 5224 2388
imp 7015 89
all 7016
imp 7017 89
* 542 127
= 6991 7019
imp 7020 89
all 7021
imp 7022 89
+ 7019 1
= 7024 5
imp 7025 89
all 7026
imp 7027 89
imp 7028 6995
imp 7023 7029
+ 5943 1
= 7031 17
imp 7032 89
all 7033
imp 7034 89
= 7031 5
imp 7036 89
all 7037
imp 7038 89
imp 123 7039
imp 7035 7040
all 7041
spec 140 1620 2018
spec 7042 761 7043
spec 7030 127 7044
= 3083 394
imp 7046 89
all 7047
imp 7048 89
= 3094 542
imp 7050 89
all 7051
imp 7052 89
= 6991 4211
imp 7054 89
all 7055
imp 7056 89
imp 123 7057
imp 7053 7058
= 6578 549
imp 7060 89
all 7061
imp 7062 89
+ 6119 1
= 7064 4920
imp 7065 89
all 7066
imp 7067 89
imp 123 7068
imp 7063 7069
all 7070
= 6633 127
imp 7072 89
all 7073
imp 7074 89
+ 6292 1
= 7076 163
imp 7077 89
all 7078
imp 7079 89
imp 123 7080
imp 7075 7081
all 7082
all 7083
spec 172 142 2018
spec 7084 142 7085
spec 7071 1 7086
spec 7059 5 7087
spec 107 142 2018
mp 7049 7088 7089
imp 302 294
spec 221 5 2018
spec 7091 1 7092
mp 215 7093 2018
mp 219 7090 7094
mp 7018 7045 7095
= 761 127
= 2388 1
imp 7098 7028
spec 125 761 2018
spec 7099 127 7100
mp 7097 7101 2018
mp 7014 7096 7102
mp 6982 7010 7103
mp 6838 6978 7104
mp 6832 2018 7105
intro 7106
= 2997 142
imp 7108 89
all 7109
imp 7110 89
spec 7109 1 2018
= 4901 6833
+ 1 4211
= 7114 5962
= 4211 142
imp 7115 7116
+ 1 6119
= 7118 13
= 6119 5
imp 7119 7120
all 7121
spec 46 1588 2018
spec 7122 127 7123
spec 7117 142 7124
= 5605 1
+ 2388 1588
+ 7019 4211
= 7128 1
* 394 25
* 542 150
= 7131 1
= 7131 2997
refl 7130
law 7134
subst 7133 25 5 2018 7135
subst 7132 1586 6833 2018 7136
= 1 7131
* 542 128
+ 7019 2997
= 7139 7140
* 549 8
+ 4920 3041
= 7142 7143
all 7144
spec 74 394 2018
spec 7145 17 7146
spec 7141 1 7147
subst 7138 7130 7127 7148 7135
subst 7129 7130 6833 7137 7149
= 5605 7114
= 1 7019
refl 2388
law 7153
subst 7152 2388 142 2018 7154
refl 4901
law 7156
subst 7151 142 2388 7155 7157
subst 7126 7127 6833 7150 7158
mp 7113 7125 7159
mp 6829 7112 7160
intro 7161
mp 7111 2018 7162
intro 7163
gen 7164
mp 122 2018 7165
intro 7166
dne 7167
mp 6832 2018 7168
intro 7169
mp 215 7107 7170
intro 7171
dne 7172
mp 6832 2018 7173
intro 7174
gen 7175
mp 6828 2018 7176
intro 7177
dne 7178
mp 3786 2018 7179
intro 7180
gen 7181
mp 271 2018 7182
intro 7183
dne 7184
intro 7185
intro 7186
gen 7187
gen 7188
gen 7189
mp 1568 6824 7190
intro 7191
mp 1543 2018 2018
intro 7193
intro 7194
mp 1545 2018 7195
intro 7196
dne 7197
mp 298 2018 2018
intro 7199
intro 7200
mp 1542 7198 7201
intro 7202
dne 7203
mp 298 2018 7204
mp 1545 2018 5656
intro 7206
dne 7207
mp 446 2018 7208
imp 527 446
imp 398 7210
all 7211
imp 7212 89
imp 3878 7213
imp 7214 89
imp 7215 89
imp 3999 7216
mp 7215 2018 2018
intro 7218
intro 7219
mp 7217 2018 7220
intro 7221
dne 7222
mp 7212 2018 2018
intro 7224
intro 7225
mp 7214 7223 7226
intro 7227
dne 7228
spec 7211 1 7229
mp 527 7230 2018
mp 446 7231 2018
intro 7232
intro 7233
gen 7234
mp 1549 7209 7235
intro 7236
mp 1552 7205 7237
intro 7238
intro 7239
gen 7240
gen 7241
gen 7242
mp 1559 7192 7243
intro 7244
imp 2328 89
imp 2375 89
all 7247
imp 7248 89
spec 7247 1 2018
imp 791 2375
imp 766 2414
all 7252
imp 5131 2441
all 7254
all 7255
spec 1518 127 2018
spec 7256 17 7257
spec 7253 5 7258
spec 7251 1 7259
mp 822 7260 2018
mp 1514 7250 7261
intro 7262
mp 7249 2018 7263
intro 7264
gen 7265
mp 1493 2018 7266
intro 7267
dne 7268
mp 7246 2018 7269
intro 7270
gen 7271
mp 1496 5427 7272
intro 7273
dne 7274
mp 1535 2018 7275
intro 7276
= 5 5
imp 206 7278
+ 59 17
= 7280 17
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 201 7285
imp 7286 89
imp 259 7287
imp 7288 89
imp 7279 7289
imp 7290 89
spec 1533 5 2018
intro 3704
mp 7279 2018 7293
mp 7288 7294 5492
intro 7295
mp 7291 7292 7296
intro 7297
mp 1535 2018 7298
intro 7299
mp 207 7277 7300
intro 7301
dne 7302
gen 7303
gen 7304
mp 1537 7245 7305
intro 7306
= 246 183
imp 7308 89
all 7309
imp 7310 89
imp 201 259
imp 7311 7312
spec 2261 208 2262
spec 7313 17 7314
imp 112 250
spec 190 0 2018
spec 7316 1 7317
mp 112 7318 5421
mp 250 7315 7319
mp 821 2018 4707
intro 7321
dne 7322
mp 453 7320 7323
mp 523 2500 7324
mp 2495 7325 2504
intro 7326
dne 7327
intro 7328
mp 1502 2018 7329
mp 453 2018 7323
spec 1505 5 2018
mp 821 2018 5146
intro 7333
dne 7334
mp 819 7332 7335
intro 7336
mp 1507 7331 7337
intro 7338
intro 7339
mp 1511 7330 7340
intro 7341
intro 7342
gen 7343
gen 7344
gen 7345
gen 7346
mp 1519 7307 7347
intro 7348
spec 367 1 2018
mp 259 7350 2018
imp 807 89
all 7352
imp 7353 89
imp 2302 89
all 7355
imp 7356 89
subst 1399 5 208 2018 3704
= 7 183
imp 7359 89
all 7360
imp 7361 89
* 183 1
+ 7363 5
= 7364 142
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7362 7369
imp 7370 89
imp 7371 89
all 7372
spec 330 1 2018
spec 329 17 7374
* 313 5
+ 7376 1
= 7377 394
imp 7378 89
imp 2897 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
+ 598 1
= 7388 542
imp 7389 89
imp 2973 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
spec 7396 1 2018
imp 616 7366
imp 7400 89
spec 7382 5 2018
mp 616 2018 2018
mp 7365 7403 2018
intro 7404
mp 7401 7402 7405
intro 7406
mp 7384 7399 7407
intro 7408
mp 7398 2018 7409
intro 7410
gen 7411
mp 7367 2018 7412
intro 7413
dne 7414
intro 7415
mp 7368 2018 2018
intro 7417
intro 7418
mp 7370 2018 7419
intro 7420
dne 7421
mp 7368 7416 7422
intro 7423
mp 7362 2018 2018
intro 7425
intro 7426
mp 7370 2018 7427
intro 7428
dne 7429
mp 7362 7424 7430
intro 7431
mp 7371 7432 2018
mp 7387 2018 7433
intro 7434
gen 7435
mp 7373 7375 7436
intro 7437
dne 7438
subst 7357 208 5 7358 7439
mp 7354 2018 7440
intro 7441
gen 7442
mp 211 7351 7443
intro 7444
dne 7445
intro 7446
gen 7447
gen 7448
mp 1500 7349 7449
intro 7450
mp 102 2018 4321
spec 92 1 2018
mp 92 2018 7453
intro 2018
intro 7455
gen 7456
mp 1484 7454 7457
intro 7458
mp 1487 7452 7459
intro 7460
gen 7461
mp 1491 7451 7462
intro 7463
spec 229 1 2018
spec 228 0 7465
mp 1479 7466 2018
mp 112 7467 5421
intro 7468
gen 7469
mp 1481 7464 7470
intro 7471
spec 3693 1 3694
mp 1120 2018 2018
intro 7474
intro 7475
mp 1210 2018 7476
intro 7477
dne 7478
mp 1120 7473 7479
subst 1205 1 51 2018 2078
mp 3691 7480 7481
intro 7482
spec 1472 1 2018
mp 1471 7484 2018
mp 1203 7483 7485
intro 7486
intro 7487
gen 7488
mp 1476 7472 7489
intro 7490
spec 1466 1 2018
spec 1465 51 7492
mp 1471 7493 2018
mp 97 7494 4019
intro 7495
gen 7496
mp 1473 7491 7497
intro 7498
imp 294 768
imp 136 7500
spec 229 5 2018
spec 7501 1 7502
mp 123 7503 2070
spec 1347 1 2018
spec 1346 5 7505
mp 298 7506 2018
mp 1340 7507 2018
mp 219 7504 7508
mp 119 2018 7509
intro 7510
subst 119 0 5 4315 2018
intro 7512
= 48 17
imp 7514 89
all 7515
imp 7516 89
spec 1338 5 2018
subst 446 1 0 2018 2018
mp 7517 7518 7519
mp 781 7513 7520
subst 1205 1 5 7521 2078
mp 119 2018 7522
intro 7523
mp 207 7511 7524
intro 7525
dne 7526
mp 119 2018 7527
intro 7528
subst 768 0 1 5488 2018
intro 7530
spec 1338 1 2018
subst 298 5 0 2018 2018
mp 1337 7532 7533
mp 206 7531 7534
mp 119 2018 7535
intro 7536
mp 1340 7529 7537
intro 7538
dne 7539
intro 7540
intro 7541
gen 7542
gen 7543
mp 1467 7499 7544
intro 7545
spec 1453 1 2018
mp 1450 2018 2018
intro 7548
intro 7549
mp 1452 7547 7550
intro 7551
dne 7552
imp 527 89
imp 453 7554
imp 1120 7555
spec 7556 1 2018
mp 1120 7557 2018
mp 409 7558 2018
imp 1154 944
imp 3878 7560
spec 1158 1 2018
spec 1157 5 7562
spec 7561 17 7563
mp 298 7564 2018
mp 3878 7565 2018
mp 446 7559 7566
intro 7567
intro 7568
intro 7569
gen 7570
mp 1445 7474 7571
intro 7572
mp 1448 7553 7573
intro 7574
mp 1417 2018 2018
intro 7576
intro 7577
mp 1456 2018 7578
intro 7579
dne 7580
mp 1417 7575 7581
intro 7582
mp 1456 2018 7201
intro 7584
dne 7585
mp 298 7583 7586
intro 7587
mp 1457 2018 2018
intro 7589
intro 7590
mp 1459 2018 7591
intro 7592
dne 7593
mp 1457 7588 7594
intro 7595
mp 1459 2018 7476
intro 7597
dne 7598
mp 1120 7596 7599
intro 7600
mp 1460 7601 2018
intro 7602
gen 7603
gen 7604
mp 1463 7546 7605
intro 7606
mp 1120 2018 7479
spec 1225 1 2018
spec 1224 5 7609
mp 298 7610 2018
mp 1120 7611 2018
mp 409 7612 2018
mp 1405 7613 2018
intro 7614
intro 7615
intro 7616
gen 7617
mp 1445 7608 7618
intro 7619
intro 7620
mp 1449 2018 7621
spec 1359 1 2018
mp 1120 7623 2018
mp 1212 7624 2018
spec 1429 1 2018
mp 1120 7626 2018
mp 409 7627 2018
mp 298 7628 2018
intro 7629
mp 409 2018 2018
intro 7631
intro 7632
mp 1350 2018 7633
intro 7634
dne 7635
mp 409 7630 7636
intro 7637
mp 1350 2018 7476
intro 7639
dne 7640
mp 1120 7638 7641
intro 7642
mp 1351 2018 2018
intro 7644
intro 7645
mp 1353 2018 7646
intro 7647
dne 7648
mp 1351 7643 7649
intro 7650
mp 1353 2018 7201
intro 7652
dne 7653
mp 298 7651 7654
intro 7655
mp 1354 7656 2018
mp 89 2018 7657
intro 7658
gen 7659
mp 1356 7625 7660
intro 7661
dne 7662
intro 7663
dne 7664
intro 7665
mp 1445 2018 2018
intro 7667
intro 7668
mp 1447 2018 7669
intro 7670
dne 7671
mp 1445 7666 7672
intro 7673
mp 1447 2018 7476
intro 7675
dne 7676
mp 1120 7674 7677
intro 7678
mp 1448 7679 2018
intro 7680
mp 1450 7622 7681
intro 7682
gen 7683
mp 1454 7607 7684
intro 7685
mp 1427 2018 3711
spec 1224 17 7609
mp 446 7688 2018
mp 1120 7689 2018
mp 453 7690 2018
all 7556
= 695 1361
imp 7693 89
all 7694
imp 7695 89
= 592 369
imp 7697 89
all 7698
imp 7699 89
imp 398 89
imp 409 7701
imp 1120 7702
all 7703
imp 3749 89
imp 7704 7705
imp 7700 7706
imp 1120 7707
imp 2229 7708
spec 1422 17 2018
spec 7709 5 7710
mp 1861 7711 2018
mp 1221 7712 2018
mp 7696 7713 2018
mp 7692 7714 2018
mp 1867 7691 7715
intro 7716
intro 7717
intro 7718
gen 7719
mp 1430 7687 7720
intro 7721
mp 1433 3696 7722
intro 7723
intro 7724
intro 7725
intro 7726
intro 7727
gen 7728
gen 7729
mp 1442 7686 7730
intro 7731
spec 2272 1 2273
mp 2270 7733 2275
mp 1120 7734 2018
mp 259 7350 7735
imp 219 7554
imp 1120 7737
all 7738
= 592 1243
imp 7740 89
all 7741
imp 7742 89
imp 219 7701
imp 1120 7744
all 7745
imp 7746 7705
imp 7743 7747
imp 2229 7748
spec 1409 17 2018
spec 7749 1 7750
mp 1861 7751 2018
subst 7700 5 208 2018 2018
mp 1374 7752 7753
imp 786 7701
imp 1120 7755
spec 7756 1 2018
mp 1120 7757 2018
subst 1501 17 6 2018 2503
spec 190 1 2018
spec 189 5 7760
mp 219 7761 2018
subst 201 6 17 7759 7762
mp 453 7758 7763
intro 7764
intro 7765
gen 7766
mp 7739 7754 7767
mp 1867 2018 7768
intro 7769
gen 7770
mp 211 7736 7771
intro 7772
dne 7773
intro 7774
intro 7775
intro 7776
intro 7777
gen 7778
gen 7779
mp 1423 7732 7780
intro 7781
= 1249 142
imp 7783 89
all 7784
imp 7785 89
imp 7743 89
imp 7786 7787
imp 7788 89
imp 7789 123
all 7790
imp 7791 1170
imp 1120 7792
all 7793
imp 7794 89
imp 1221 7795
imp 7796 89
imp 1405 7797
imp 7797 1405
imp 7799 89
imp 7798 7800
spec 1394 5 2018
mp 7799 2018 2018
intro 7803
intro 7804
mp 7801 7802 7805
intro 7806
dne 7807
imp 294 7554
imp 1120 7809
spec 7810 1 2018
mp 1120 7811 2018
imp 3534 89
imp 7813 294
spec 1162 5 2018
spec 7814 1 7815
imp 7789 89
all 7817
spec 1289 17 2018
= 592 142
imp 7820 89
all 7821
imp 7822 89
spec 196 127 2018
* 313 313
+ 7825 1
= 7826 142
imp 7827 89
all 7828
imp 7829 89
= 592 7825
imp 7831 89
all 7832
imp 7833 89
* 591 591
= 2109 7835
imp 7836 89
all 7837
imp 7838 89
+ 7835 1
= 7840 5
imp 7841 89
all 7842
imp 7843 89
imp 7844 2117
imp 7839 7845
= 2899 17
imp 7847 89
all 7848
imp 7849 89
= 2899 5
imp 7851 89
all 7852
imp 7853 89
imp 123 7854
imp 7850 7855
all 7856
* 183 183
spec 140 313 2018
spec 7857 7858 7859
spec 7846 127 7860
mp 7834 7861 2018
= 7826 369
imp 7863 89
all 7864
imp 7865 89
= 7840 1361
imp 7867 89
all 7868
imp 7869 89
= 1362 5
imp 7871 89
all 7872
imp 7873 89
imp 7874 7844
imp 7870 7875
* 593 593
+ 7877 1
= 7878 17
imp 7879 89
all 7880
imp 7881 89
= 7878 5
imp 7883 89
all 7884
imp 7885 89
imp 123 7886
imp 7882 7887
all 7888
* 1 1
spec 140 7858 2018
spec 7889 7890 7891
spec 7876 127 7892
= 592 17
imp 7894 89
all 7895
imp 7896 89
= 7840 69
imp 7898 89
all 7899
imp 7900 89
imp 2106 7901
imp 7897 7902
= 2109 127
imp 7904 89
all 7905
imp 7906 89
* 593 17
+ 7908 1
= 7909 163
imp 7910 89
all 7911
imp 7912 89
imp 123 7913
imp 7907 7914
all 7915
= 2899 127
imp 7917 89
all 7918
imp 7919 89
* 2898 17
+ 7921 1
= 7922 163
imp 7923 89
all 7924
imp 7925 89
imp 123 7926
imp 7920 7927
all 7928
all 7929
spec 172 183 2018
spec 7930 1 7931
spec 7916 183 7932
spec 7903 1 7933
imp 136 2106
imp 1294 7935
spec 2120 5 2121
spec 7936 1 7937
mp 3530 7938 2018
= 1249 394
imp 7940 89
all 7941
imp 7942 89
= 2109 1243
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7943 7948
imp 7949 89
imp 7950 136
spec 7951 1 2018
mp 7789 7952 2018
mp 123 7939 7953
mp 3534 7934 7954
mp 3534 7955 7954
mp 7866 7893 7956
mp 7786 2018 2018
intro 7958
intro 7959
mp 7788 2018 7960
intro 7961
dne 7962
mp 7786 7957 7963
mp 7830 7862 7964
mp 7823 7824 7965
mp 89 2018 7966
intro 7967
gen 7968
mp 7818 7819 7969
intro 7970
dne 7971
intro 7972
mp 1160 7816 7973
mp 219 7812 7974
mp 446 7975 2018
intro 7976
intro 7977
intro 7978
gen 7979
mp 7794 3696 7980
intro 7981
mp 7797 7808 7982
intro 7983
intro 7984
intro 7985
gen 7986
gen 7987
mp 1410 7782 7988
intro 7989
imp 1377 89
all 7991
spec 1289 5 2018
imp 3534 1212
imp 1861 7994
imp 1154 7995
spec 1225 5 2018
spec 7996 17 7997
mp 3878 7998 2018
mp 1221 7999 2018
= 695 183
imp 8001 89
all 8002
imp 8003 89
imp 201 3534
imp 8004 8005
imp 123 2106
imp 7897 8007
all 8008
spec 140 6 2018
spec 8009 208 8010
spec 8006 17 8011
= 695 6
imp 8013 89
all 8014
imp 8015 89
imp 136 8016
spec 190 5 2018
spec 8017 1 8018
imp 7789 136
spec 8020 1 2018
mp 1377 8021 2018
mp 123 8019 8022
mp 188 8012 8023
imp 7789 786
spec 1319 17 2018
mp 1861 2018 2018
intro 8027
intro 8028
mp 1866 2018 8029
intro 8030
dne 8031
mp 1861 8026 8032
spec 8025 1 8033
mp 1377 8034 2018
mp 453 8024 8035
mp 5056 8000 8036
mp 1867 8037 2018
mp 89 2018 8038
intro 8039
gen 8040
mp 7992 7993 8041
intro 8042
dne 8043
intro 8044
intro 8045
intro 8046
gen 8047
mp 1386 7608 8048
intro 8049
intro 8050
mp 1390 2018 8051
imp 7950 123
all 8053
imp 8054 7554
imp 1120 8055
spec 8056 1 2018
imp 3692 1120
imp 259 8058
spec 225 51 2018
spec 8059 1 8060
spec 1343 1 2018
spec 1342 17 8062
= 64 17
spec 444 5 2018
subst 3271 59 17 2018 3782
mp 8064 8065 8066
intro 8067
mp 446 8063 8068
mp 523 2500 2277
mp 2495 8070 2504
intro 8071
mp 1760 8069 8072
mp 206 8073 5423
intro 8074
mp 2497 5422 8075
mp 259 8061 8076
imp 3534 769
spec 204 5 2018
spec 8078 17 8079
mp 5056 8080 2018
spec 53 5 2018
subst 1424 51 1 7481 8082
subst 3777 59 5 8083 2288
subst 768 59 17 2018 8084
mp 1714 8081 8085
intro 8086
refl 51
law 8088
subst 1203 51 1 2018 8089
mp 1203 8087 8090
intro 8091
mp 3692 8077 8092
mp 1120 8057 8093
= 1362 142
imp 8095 89
all 8096
imp 8097 89
* 127 127
+ 8099 1
= 8100 394
imp 8101 89
all 8102
imp 8103 89
imp 8104 7951
= 1362 542
imp 8106 89
all 8107
imp 8108 89
= 1249 542
imp 8110 89
all 8111
imp 8112 89
= 2899 1243
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8113 8118
imp 8119 89
imp 8120 123
imp 8109 8121
all 8122
spec 1381 127 2018
spec 8123 5 8124
spec 8105 1 8125
= 1362 378
imp 8127 89
all 8128
imp 8129 89
= 8100 751
imp 8131 89
all 8132
imp 8133 89
= 2351 5
imp 8135 89
all 8136
imp 8137 89
= 8100 5
imp 8139 89
all 8140
imp 8141 89
imp 8138 8142
imp 8134 8143
* 142 142
+ 8145 1
= 8146 17
imp 8147 89
all 8148
imp 8149 89
= 8146 5
imp 8151 89
all 8152
imp 8153 89
imp 123 8154
imp 8150 8155
all 8156
spec 140 369 2018
spec 8157 69 8158
spec 8144 127 8159
= 128 142
imp 8161 89
all 8162
imp 8163 89
= 8100 761
imp 8165 89
all 8166
imp 8167 89
imp 136 8168
imp 8164 8169
= 143 394
imp 8171 89
all 8172
imp 8173 89
= 162 1586
imp 8175 89
all 8176
imp 8177 89
imp 123 8178
imp 8174 8179
all 8180
= 3083 127
imp 8182 89
all 8183
imp 8184 89
= 2389 163
imp 8186 89
all 8187
imp 8188 89
imp 123 8189
imp 8185 8190
all 8191
all 8192
spec 172 5 2018
spec 8193 17 8194
spec 8181 5 8195
spec 8170 5 8196
imp 132 89
imp 2082 393
spec 221 17 2018
spec 8199 5 8200
mp 8198 8201 2018
mp 405 8197 8202
mp 4567 8203 4589
mp 8130 8160 8204
= 69 127
imp 5162 8138
spec 125 69 2018
spec 8207 127 8208
mp 8206 8209 2018
mp 2348 8205 8210
mp 8098 8126 8211
mp 7789 8212 2018
intro 8213
gen 8214
mp 7791 8094 8215
mp 446 8216 8068
mp 89 2018 8217
intro 8218
all 8020
spec 8056 5 2018
mp 1221 8221 2018
= 8100 142
imp 8223 89
all 8224
imp 8225 89
= 8146 394
imp 8227 89
all 8228
imp 8229 89
imp 7950 665
imp 8230 8231
spec 8123 17 8124
spec 8232 1 8233
= 8100 378
imp 8235 89
all 8236
imp 8237 89
= 8146 751
imp 8239 89
all 8240
imp 8241 89
imp 8138 8154
imp 8242 8243
* 394 394
+ 8245 1
= 8246 17
imp 8247 89
all 8248
imp 8249 89
= 8246 5
imp 8251 89
all 8252
imp 8253 89
imp 123 8254
imp 8250 8255
all 8256
spec 140 1361 2018
spec 8257 69 8258
spec 8244 127 8259
= 143 142
imp 8261 89
all 8262
imp 8263 89
= 8146 761
imp 8265 89
all 8266
imp 8267 89
imp 665 8268
imp 8264 8269
= 2389 1586
imp 8271 89
all 8272
imp 8273 89
imp 123 8274
imp 7049 8275
all 8276
= 3094 127
imp 8278 89
all 8279
imp 8280 89
= 6991 163
imp 8282 89
all 8283
imp 8284 89
imp 123 8285
imp 8281 8286
all 8287
all 8288
spec 172 17 2018
spec 8289 17 8290
spec 8277 17 8291
spec 8270 5 8292
mp 2637 8293 2639
mp 132 8294 2018
mp 8238 8260 8295
mp 2348 8296 8210
mp 8226 8234 8297
mp 7789 8298 2018
intro 8299
gen 8300
mp 8220 8222 8301
mp 3878 8302 2018
mp 89 2018 8303
intro 8304
mp 215 8219 8305
intro 8306
dne 8307
mp 89 2018 8308
intro 8309
gen 8310
mp 297 2018 8311
intro 8312
dne 8313
intro 8314
mp 409 8315 7636
intro 8316
mp 1120 8317 7641
intro 8318
mp 1351 8319 7649
intro 8320
mp 298 8321 7654
intro 8322
mp 1354 8323 2018
mp 89 2018 8324
intro 8325
gen 8326
mp 1356 7625 8327
intro 8328
dne 8329
intro 8330
dne 8331
intro 8332
mp 1386 2018 2018
intro 8334
intro 8335
mp 1388 2018 8336
intro 8337
dne 8338
mp 1386 8333 8339
intro 8340
mp 1388 2018 7476
intro 8342
dne 8343
mp 1120 8341 8344
intro 8345
mp 1389 8346 2018
intro 8347
mp 1391 8052 8348
intro 8349
gen 8350
mp 1395 7990 8351
intro 8352
spec 1162 1 2018
spec 1161 5 8354
+ 1243 1
= 8356 127
imp 8357 89
all 8358
imp 8359 89
= 592 7858
imp 8361 89
all 8362
imp 8363 89
+ 7858 1
= 8365 5
imp 8366 89
all 8367
imp 8368 89
imp 8369 2106
imp 8364 8370
* 208 208
spec 2120 8372 2121
spec 8371 17 8373
mp 1374 2018 2018
intro 8375
intro 8376
mp 1376 2018 8377
intro 8378
dne 8379
mp 1374 8374 8380
= 8356 1361
imp 8382 89
all 8383
imp 8384 89
= 8365 8099
imp 8386 89
all 8387
imp 8388 89
imp 8142 8369
imp 8389 8390
= 7826 17
imp 8392 89
all 8393
imp 8394 89
= 7826 5
imp 8396 89
all 8397
imp 8398 89
imp 123 8399
imp 8395 8400
all 8401
spec 140 8372 2018
spec 8402 369 8403
spec 8391 17 8404
= 8365 163
imp 8406 89
all 8407
imp 8408 89
imp 201 8409
imp 5056 8410
= 695 142
imp 8412 89
all 8413
imp 8414 89
* 313 17
+ 8416 1
= 8417 761
imp 8418 89
all 8419
imp 8420 89
imp 123 8421
imp 8415 8422
all 8423
* 591 17
+ 8425 1
= 8426 163
imp 8427 89
all 8428
imp 8429 89
imp 123 8430
imp 1294 8431
all 8432
all 8433
spec 172 208 2018
spec 8434 5 8435
spec 8424 208 8436
spec 8411 5 8437
mp 409 8438 2018
mp 409 8439 2018
mp 8385 8405 8440
mp 1366 8441 2018
mp 8360 8381 8442
mp 2089 2090 8443
intro 8444
mp 1349 8355 8445
intro 8446
intro 8447
gen 8448
gen 8449
gen 8450
mp 1382 8353 8451
intro 8452
spec 1332 1 2018
mp 1120 8454 2018
mp 1212 8455 2018
imp 453 89
imp 1120 8457
imp 8458 89
imp 8459 89
imp 446 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
spec 8463 1 2018
spec 1342 5 8062
mp 298 8467 2018
= 0 5
spec 2498 5 2499
spec 2272 5 2273
mp 2270 8471 2275
mp 1221 8472 2018
mp 255 8470 8473
mp 8469 8474 4315
intro 8475
mp 1340 8468 8476
mp 206 8477 5423
intro 8478
mp 2497 5422 8479
mp 259 8061 8480
mp 1203 2018 8090
intro 8482
mp 3692 8481 8483
mp 1120 2018 8484
spec 225 1 2018
spec 224 5 8486
mp 1340 7507 8476
mp 219 8487 8488
mp 1321 8489 2018
mp 409 8485 8490
intro 8491
mp 1351 7199 8492
intro 8493
mp 1354 8466 8494
intro 8495
intro 8496
mp 1321 2018 2018
intro 8498
intro 8499
mp 1323 2018 8500
intro 8501
dne 8502
mp 1321 8497 8503
intro 8504
mp 1204 2018 2018
intro 8506
intro 8507
mp 1323 2018 8508
intro 8509
dne 8510
mp 1204 8505 8511
intro 8512
mp 1324 2018 2018
intro 8514
intro 8515
mp 1326 2018 8516
intro 8517
dne 8518
mp 1324 8513 8519
intro 8520
mp 1326 2018 7201
intro 8522
dne 8523
mp 298 8521 8524
intro 8525
mp 1327 8526 2018
mp 8465 2018 8527
intro 8528
gen 8529
mp 1329 8456 8530
intro 8531
dne 8532
intro 8533
intro 8534
gen 8535
mp 1360 8453 8536
intro 8537
all 829
imp 8539 89
= 128 163
imp 8541 89
all 8542
imp 8543 89
= 143 161
imp 8545 89
all 8546
imp 8547 89
= 162 5
imp 8549 89
all 8550
imp 8551 89
imp 8552 665
imp 8548 8553
imp 123 3091
imp 6873 8555
all 8556
spec 140 17 2018
spec 8557 70 8558
spec 8554 5 8559
= 143 761
imp 8561 89
all 8562
imp 8563 89
imp 259 8564
spec 289 17 2018
spec 8565 1 8566
mp 259 8567 5426
mp 8544 8560 8568
imp 5863 8552
spec 125 70 2018
spec 8570 5 8571
mp 839 8572 2018
mp 8540 8569 8573
intro 8574
= 163 268
subst 8576 1 0 2018 3987
subst 5863 5030 0 5045 8577
subst 768 70 0 8578 5876
mp 781 2018 8579
intro 8580
mp 207 8575 8581
mp 132 2018 8582
intro 8583
gen 8584
mp 943 2018 8585
intro 8586
dne 8587
intro 8588
intro 8589
gen 8590
gen 8591
mp 1348 8538 8592
intro 8593
mp 206 2018 7534
intro 8595
intro 8596
intro 8597
gen 8598
gen 8599
mp 1344 8594 8600
intro 8601
spec 49 1 2018
= 1 5163
refl 48
law 8605
subst 8604 48 5 2018 8606
subst 768 48 0 8603 8607
mp 781 2018 8608
intro 8609
gen 8610
mp 1336 2018 8611
intro 8612
dne 8613
intro 8614
gen 8615
mp 1339 8602 8616
intro 8617
imp 1399 89
imp 8619 89
imp 1204 8620
imp 8621 89
imp 8622 89
imp 446 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
spec 8626 1 2018
mp 1321 8506 2018
intro 8630
mp 1324 7199 8631
intro 8632
mp 1327 8629 8633
intro 8634
mp 8628 2018 8635
intro 8636
dne 8637
intro 8638
intro 8639
gen 8640
mp 1208 7474 8641
intro 8642
mp 1211 2018 8643
intro 8644
dne 8645
intro 8646
intro 8647
gen 8648
mp 1333 8618 8649
intro 8650
imp 1377 453
imp 1861 8652
spec 1316 5 2018
spec 8653 1 8654
mp 1221 8655 2018
mp 1268 8656 2018
intro 8657
gen 8658
intro 8659
gen 8660
mp 1320 8651 8661
intro 8662
imp 302 453
spec 589 5 2018
spec 8664 1 8665
= 184 17
imp 8667 89
all 8668
imp 8669 89
spec 196 5 2018
= 1362 17
imp 8672 89
all 8673
imp 8674 89
= 184 1361
imp 8676 89
all 8677
imp 8678 89
= 695 8099
imp 8680 89
all 8681
imp 8682 89
imp 8142 3534
imp 8683 8684
spec 8009 369 8010
spec 8685 5 8686
spec 1312 5 2018
mp 1221 8688 2018
mp 8679 8687 8689
= 1362 369
imp 8691 89
all 8692
imp 8693 89
= 8100 1361
imp 8695 89
all 8696
imp 8697 89
imp 7874 8142
imp 8698 8699
spec 8157 7890 8158
spec 8700 5 8701
= 8100 69
imp 8703 89
all 8704
imp 8705 89
imp 136 8706
imp 132 8707
spec 8193 1 8194
spec 170 5 8709
spec 8708 1 8710
mp 123 8711 2018
mp 123 8712 2018
mp 8694 8702 8713
mp 1261 2018 2018
intro 8715
intro 8716
mp 1267 2018 8717
intro 8718
dne 8719
mp 1261 8714 8720
mp 8675 8690 8721
mp 8670 8671 8722
intro 8723
mp 215 8666 8724
intro 8725
intro 8726
gen 8727
gen 8728
mp 1317 8663 8729
intro 8730
* 51 5
s 8732
+ 8733 1
= 8734 369
imp 8735 89
all 8736
imp 8737 89
= 7 8733
imp 8739 89
all 8740
imp 8741 89
= 184 2147
imp 8743 89
all 8744
imp 8745 89
= 2230 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 201
imp 8746 8751
s 55
spec 3537 8753 3538
spec 8752 7890 8754
= 208 8753
= 6 1
imp 8757 201
spec 125 208 2018
spec 8758 8753 8759
= 1 8733
= 8733 1
+ 1 51
spec 15 1 2018
spec 14 51 8764
+ 5 51
= 1 8766
= 8766 1
+ 1 0
s 8769
s 5878
= 8771 208
add0 1
law 8773
refl 8770
law 8775
subst 8772 8769 1 8774 8776
addS 1 0
law 8778
subst 8768 8770 208 8777 8779
refl 8763
law 8781
subst 8767 8763 208 8780 8782
= 8733 208
spec 56 1 2018
refl 8753
law 8786
subst 8784 55 1 8785 8787
subst 8762 208 8763 8783 8788
subst 8762 8763 246 8765 8789
subst 8761 8753 246 8790 8787
subst 8757 8763 246 8765 8783
subst 8757 246 8753 8791 8792
mp 8756 8760 8793
mp 8742 8755 8794
= 2230 1361
imp 8796 89
all 8797
imp 8798 89
imp 7874 8750
imp 8799 8800
= 2126 17
imp 8802 89
all 8803
imp 8804 89
= 2126 5
imp 8806 89
all 8807
imp 8808 89
imp 123 8809
imp 8805 8810
all 8811
spec 140 8753 2018
spec 8812 7890 8813
spec 8801 7890 8814
= 2230 69
imp 8816 89
all 8817
imp 8818 89
imp 123 8819
imp 255 8820
imp 1221 8821
spec 2247 1 2248
spec 2246 1 8823
spec 8822 1 8824
mp 1120 8825 2018
mp 259 8826 7735
spec 107 1 2018
mp 107 8827 8828
mp 8738 8815 8829
= 7890 7890
= 369 1
imp 8832 7874
spec 125 7890 2018
spec 8833 7890 8834
refl 7890
law 8836
mp 8831 8835 8837
mp 1253 8830 8838
mp 8738 8795 8839
intro 8840
gen 8841
mp 1313 8731 8842
intro 8843
= 1296 8425
imp 8845 89
all 8846
imp 8847 89
s 4351
+ 8849 1
* 593 127
= 8850 8851
imp 8852 89
all 8853
imp 8854 89
+ 8851 1
= 8856 5
imp 8857 89
all 8858
imp 8859 89
= 8850 5
imp 8861 89
all 8862
imp 8863 89
imp 8860 8864
imp 8855 8865
* 542 142
s 8867
+ 8868 1
= 8869 17
imp 8870 89
all 8871
imp 8872 89
= 8869 5
imp 8874 89
all 8875
imp 8876 89
imp 123 8877
imp 8873 8878
all 8879
s 163
spec 140 8881 2018
spec 8880 7376 8882
spec 8866 70 8883
+ 161 51
+ 8885 1
= 8886 8425
imp 8887 89
all 8888
imp 8889 89
= 1296 8885
imp 8891 89
all 8892
imp 8893 89
+ 4351 51
= 8850 8895
imp 8896 89
all 8897
imp 8898 89
+ 8895 1
= 8900 5
imp 8901 89
all 8902
imp 8903 89
imp 8904 8864
imp 8899 8905
+ 163 51
spec 8880 8907 8882
spec 8906 7376 8908
= 8881 8907
= 1295 1
imp 8911 8864
spec 125 8881 2018
spec 8912 8907 8913
+ 51 2523
= 1 8885
= 8885 1
+ 2523 51
+ 945 1
+ 1 945
= 8919 8920
spec 15 2523 2018
spec 8921 51 8922
= 8885 8763
refl 8907
law 8925
subst 8924 163 2523 2528 8926
subst 8917 8918 8915 8923 8927
subst 8916 8907 8915 8928 8926
+ 945 51
= 1 8930
= 8930 1
+ 2523 0
s 8933
+ 945 0
s 8935
= 8936 208
add0 2523
law 8938
refl 8934
law 8940
subst 8937 8933 2523 8939 8941
addS 2523 0
law 8943
subst 8932 8934 3394 8942 8944
refl 8918
law 8946
subst 8931 8918 3394 8945 8947
= 1295 208
refl 8881
law 8950
subst 8949 163 2523 2528 8951
subst 8911 3394 8918 8948 8952
subst 8911 8918 8915 8923 8953
subst 8911 8915 8907 8929 8954
mp 8910 8914 8955
mp 8894 8909 8956
+ 161 17
+ 8958 1
= 8959 8425
imp 8960 89
all 8961
imp 8962 89
= 8886 8958
imp 8964 89
all 8965
imp 8966 89
+ 4351 127
= 8900 8968
imp 8969 89
all 8970
imp 8971 89
+ 8968 1
= 8973 5
imp 8974 89
all 8975
imp 8976 89
imp 8977 8904
imp 8972 8978
+ 8867 51
+ 8980 1
= 8981 17
imp 8982 89
all 8983
imp 8984 89
= 8981 5
imp 8986 89
all 8987
imp 8988 89
imp 123 8989
imp 8985 8990
all 8991
+ 163 5
spec 140 8907 2018
spec 8992 8993 8994
spec 8979 7376 8995
= 162 161
imp 8997 89
all 8998
imp 8999 89
+ 4351 1
= 9001 4351
imp 9002 89
all 9003
imp 9004 89
+ 4351 5
= 8900 9006
imp 9007 89
all 9008
imp 9009 89
imp 259 9010
imp 9005 9011
+ 8867 1
= 9013 8867
imp 9014 89
all 9015
imp 9016 89
+ 8867 17
+ 9018 1
+ 8867 5
= 9019 9020
imp 9021 89
all 9022
imp 9023 89
imp 123 9024
imp 9017 9025
all 9026
* 549 394
+ 9028 1
= 9029 127
imp 9030 89
all 9031
imp 9032 89
+ 9028 17
+ 9034 1
= 9035 150
imp 9036 89
all 9037
imp 9038 89
imp 123 9039
imp 9033 9040
all 9041
all 9042
spec 159 163 2018
spec 9043 163 9044
spec 9027 51 9045
spec 9012 5 9046
spec 107 163 2018
mp 9000 9047 9048
mp 255 9049 2018
mp 8967 8996 9050
= 8993 7376
= 8958 1
imp 9053 8977
spec 125 8993 2018
spec 9054 7376 9055
+ 5 2523
= 1 8425
= 8425 1
+ 51 127
* 9060 5
+ 51 142
* 9062 17
= 9063 1
+ 8732 163
+ 2146 161
= 9066 1
+ 5 163
+ 17 161
= 9069 25
refl 9068
law 9071
subst 9070 163 2523 2528 9072
+ 1 161
= 9066 9074
spec 56 5 2018
refl 9065
law 9077
subst 9075 8732 5 9076 9078
subst 9067 9068 9057 9073 9079
* 9062 1
+ 55 1620
= 9081 9082
+ 51 5
* 9084 1
+ 55 59
= 9085 9086
all 9087
spec 80 51 2018
spec 9088 127 9089
spec 9083 5 9090
subst 9064 9065 9057 9080 9091
= 8425 3778
= 591 1
spec 5963 51 5964
+ 142 51
= 1 9096
= 9096 1
+ 142 0
s 9099
= 9100 208
refl 2169
law 9102
subst 9101 2168 127 5042 9103
addS 127 0
law 9105
subst 9098 2169 313 9104 9106
refl 2163
law 9108
subst 9097 2163 313 9107 9109
subst 9094 2163 9060 9095 9110
refl 7376
law 9112
subst 9093 313 9060 9111 9113
subst 9059 9061 9057 9092 9114
subst 9058 7376 9057 9115 9113
+ 2523 5
spec 8921 5 8922
= 8958 42
refl 8993
law 9120
subst 9119 163 2523 2528 9121
subst 9053 9117 9057 9118 9122
subst 9053 9057 7376 9116 9123
mp 9052 9056 9124
mp 8963 9051 9125
mp 8890 8957 9126
mp 8848 8884 9127
= 2109 142
imp 9129 89
all 9130
imp 9131 89
= 8856 761
imp 9133 89
all 9134
imp 9135 89
imp 136 9136
imp 9132 9137
= 2899 394
imp 9139 89
all 9140
imp 9141 89
= 7922 1586
imp 9143 89
all 9144
imp 9145 89
imp 123 9146
imp 9142 9147
all 9148
= 2975 127
imp 9150 89
all 9151
imp 9152 89
* 2974 17
+ 9154 1
= 9155 163
imp 9156 89
all 9157
imp 9158 89
imp 123 9159
imp 9153 9160
all 9161
all 9162
spec 172 313 2018
spec 9163 17 9164
spec 9149 5 9165
spec 9138 1 9166
mp 1294 9167 2018
mp 123 9168 2018
mp 8430 9128 9169
intro 9170
intro 9171
intro 9172
gen 9173
gen 9174
gen 9175
gen 9176
mp 1307 8844 9177
intro 9178
= 1249 183
imp 9180 89
all 9181
imp 9182 89
+ 2645 1
= 9184 1243
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9183 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 1289 9194
all 9195
= 1249 0
imp 9197 89
all 9198
imp 9199 89
= 246 1243
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9200 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
ind 1289
spec 9208 0 2018
mp 1240 9212 2018
intro 9213
mp 9210 9211 9214
= 1249 591
imp 9216 89
all 9217
imp 9218 89
+ 3217 1
= 9220 1243
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9219 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 1377 9230
spec 1285 5 2018
spec 9231 1 9232
mp 1268 9233 2018
mp 1283 2018 9234
intro 9235
gen 9236
mp 1288 2018 9237
intro 9238
dne 9239
intro 9240
gen 9241
mp 9196 9215 9242
mp 1290 9179 9243
intro 9244
= 8356 183
imp 9246 89
all 9247
imp 9248 89
s 6
* 9250 9250
= 9184 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9249 9256
imp 9257 89
spec 1281 208 2018
* 2645 2645
= 7 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 8369 9265
imp 9266 89
= 8 7858
imp 9268 89
all 9269
imp 9270 89
= 1243 1
imp 9271 9272
imp 8369 9273
spec 229 8372 2018
spec 9274 6 9275
= 1273 5
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
= 8 313
imp 9282 89
all 9283
imp 9284 89
imp 9281 9285
spec 1162 6 2018
spec 9286 8372 9287
mp 9189 9288 2018
mp 9249 9276 9289
mp 1265 2018 2018
intro 9291
intro 9292
mp 1267 2018 9293
intro 9294
dne 9295
mp 1265 9290 9296
spec 1256 208 2018
subst 9267 8372 6 9297 9298
mp 9258 9259 9299
intro 9300
mp 1283 2018 9301
intro 9302
spec 1281 1 2018
= 25 183
imp 9305 89
all 9306
imp 9307 89
imp 136 7874
imp 1366 9309
= 8100 17
imp 9311 89
all 9312
imp 9313 89
imp 123 8142
imp 9314 9315
all 9316
spec 140 7890 2018
spec 9317 5 9318
spec 9310 6 9319
mp 1261 9320 8720
spec 117 5 2018
mp 9308 9321 9322
mp 9183 2018 9323
mp 9188 9324 2018
intro 9325
mp 9191 9304 9326
intro 9327
mp 1283 2018 9328
intro 9329
mp 9189 9303 9330
intro 9331
dne 9332
intro 9333
gen 9334
gen 9335
mp 1286 9245 9336
intro 9337
spec 107 7890 2018
mp 1253 2018 9339
spec 1247 1 2018
mp 1247 9340 9341
intro 9342
gen 9343
mp 1257 9338 9344
intro 9345
s 7890
+ 1 1
+ 9347 9348
= 9349 8372
spec 1245 9348 2018
+ 5 5
+ 1241 9352
= 9353 1
+ 1 7890
+ 1 9355
+ 51 9356
= 1 1243
* 246 246
* 9084 9084
= 9360 1
+ 246 9355
+ 9084 1
+ 51 8
= 9363 9364
all 9365
spec 23 51 2018
spec 9366 1 9367
spec 9365 9355 9368
* 51 246
* 1 246
+ 9370 9371
* 51 9084
* 5 9084
+ 9373 9374
= 9375 1
+ 246 9371
+ 9084 9374
= 9378 9363
= 9374 1
+ 52 7890
* 5 51
+ 9382 369
+ 1 369
= 9383 9384
spec 53 1 2018
refl 9381
law 9387
subst 9385 52 1 9386 9388
* 5 246
+ 9382 59
= 9390 9391
spec 74 1 2018
spec 73 51 9393
spec 9392 1 9394
subst 9380 9381 9355 9389 9395
refl 9377
law 9397
subst 9379 9371 9355 9396 9398
+ 1 9374
= 9375 9400
= 9373 1
+ 1233 55
+ 1233 8732
= 9404 1
+ 51 55
+ 51 8732
= 9407 246
refl 9406
law 9409
subst 9408 55 1 8785 9410
+ 1 8732
= 9404 9412
spec 56 51 2018
refl 9403
law 9415
subst 9413 1233 51 9414 9416
subst 9405 9406 246 9411 9417
= 9370 9403
* 51 8
+ 8732 55
= 9420 9421
all 9422
spec 74 51 2018
spec 9423 51 9424
spec 9419 1 9425
subst 9402 9403 246 9418 9426
refl 9372
law 9428
subst 9401 9370 246 9427 9429
subst 9376 9377 9362 9399 9430
spec 9088 1 9089
spec 9087 246 9432
subst 9361 9372 9362 9431 9433
subst 9361 9362 9357 9369 9434
* 246 208
* 9084 6
= 9437 9085
refl 9436
law 9439
subst 9438 208 246 8792 9440
* 1 6
= 1243 9442
refl 8372
law 9444
subst 9443 208 246 8792 9445
subst 9272 9436 9359 9441 9446
subst 9272 9359 9357 9435 9447
subst 9358 8372 9357 9448 9445
+ 51 7890
+ 9450 9348
+ 51 369
+ 9452 9352
= 9453 1
+ 7890 9348
+ 51 9455
+ 369 9352
+ 51 9457
= 9458 246
= 9457 1
+ 7890 1
+ 1 9461
+ 369 5
+ 5 9463
= 9464 8
= 1249 9384
spec 15 7890 2018
spec 9466 1 9467
refl 9462
law 9469
subst 9465 9461 9355 9468 9470
+ 369 8
+ 5 1249
= 9472 9473
+ 1361 8
+ 5 1362
= 9475 9476
all 9477
spec 34 7890 2018
spec 9478 1 9479
spec 9474 1 9480
subst 9460 9462 9356 9471 9481
refl 9456
law 9483
subst 9459 9455 9356 9482 9484
+ 9452 1
+ 51 1249
= 9486 9487
spec 9366 7890 9367
spec 9488 9348 9489
subst 9454 9456 9357 9485 9490
+ 1 9352
= 9353 9492
= 1241 1
+ 7890 51
spec 9466 51 9467
+ 369 51
= 1 9497
= 9497 1
+ 7890 0
s 9500
+ 369 0
s 9502
= 9503 208
add0 7890
law 9505
refl 9501
law 9507
subst 9504 9500 7890 9506 9508
addS 7890 0
law 9510
subst 9499 9501 9347 9509 9511
refl 9495
law 9513
subst 9498 9495 9347 9512 9514
subst 9494 9495 9450 9496 9515
refl 9349
law 9517
subst 9493 9347 9450 9516 9518
subst 9354 9451 9357 9491 9519
subst 9354 9357 8372 9449 9520
mp 9350 9351 9521
intro 9522
gen 9523
mp 1248 9346 9524
intro 9525
+ 1227 0
= 9527 0
spec 1230 0 2018
= 9527 1
+ 0 0
add0 0
law 9532
= 9527 8769
mul0 0
law 9535
refl 9527
law 9537
subst 9534 1227 0 9536 9538
subst 9530 9531 0 9533 9539
mp 9528 9529 9540
intro 9541
mp 1232 2018 9542
+ 51 0
= 9544 1233
spec 1235 0 2018
= 9544 1
= 1 1233
refl 1233
law 9549
subst 9548 1233 51 9414 9550
add0 51
law 9552
subst 9547 51 1233 9551 9553
mp 9545 9546 9554
intro 9555
mp 1237 9543 9556
intro 9557
mp 1240 9526 9558
intro 9559
= 17 51
imp 9561 89
imp 769 1212
imp 9562 9563
imp 1154 9564
spec 1216 5 2018
spec 9565 1 9566
mp 944 9567 2018
mp 1221 3695 2018
mp 3690 9569 3705
intro 9570
mp 1202 9568 9571
spec 8078 1 8079
mp 201 9573 2018
mp 202 9572 9574
intro 9575
intro 9576
intro 9577
gen 9578
gen 9579
mp 1226 9560 9580
intro 9581
mp 1202 3689 2018
mp 119 2018 9583
intro 9584
intro 9585
intro 9586
intro 9587
gen 9588
gen 9589
mp 1217 9582 9590
intro 9591
imp 1169 89
= 1 1175
imp 9594 89
= 1111 127
imp 9596 89
all 9597
imp 9598 89
imp 944 1115
imp 1185 9600
all 9601
spec 1158 845 2018
spec 9602 1 9603
spec 9601 17 9604
* 845 6
= 9606 1
spec 1113 6 2018
* 845 183
= 9609 1
s 1175
+ 1187 1
= 9612 5
imp 9613 89
all 9614
imp 9615 89
= 8 1187
imp 9617 89
all 9618
imp 9619 89
spec 228 9611 7465
spec 281 9611 4675
mp 1192 9622 2018
mp 9620 9621 9623
= 1175 1
imp 9625 89
+ 1165 1
= 9627 5
imp 9628 89
all 9629
imp 9630 89
* 845 127
+ 9632 51
+ 9633 1
= 9634 5
imp 9635 89
all 9636
imp 9637 89
= 1165 1
imp 9639 89
s 9633
+ 9641 1
= 9642 5
imp 9643 89
all 9644
imp 9645 89
imp 9640 9646
imp 9638 9647
spec 225 1175 2018
spec 9648 1 9649
spec 1161 1175 8354
mp 9593 9651 2018
mp 9631 9650 9652
= 1 1165
refl 1175
law 9655
subst 9654 1175 1 2018 9656
mp 9594 2018 9657
intro 9658
mp 9626 9653 9659
mp 9616 9624 9660
subst 1205 1 9611 9661 2078
+ 51 9352
+ 51 9663
= 1 1187
= 1187 1
+ 9663 51
+ 17 17
+ 51 9668
+ 9669 51
= 9670 1
+ 9352 51
+ 51 9672
+ 9668 51
+ 51 9674
= 9675 246
= 9674 1
+ 5 9084
+ 17 246
+ 51 25
= 9679 9680
+ 127 8
+ 5 128
= 9682 9683
all 9684
spec 34 5 2018
spec 9685 51 9686
spec 9681 5 9687
+ 5 8766
+ 17 2158
= 9690 25
spec 5096 51 5097
refl 9689
law 9693
subst 9691 8766 9084 9692 9694
+ 9668 1
+ 17 25
= 9696 9697
= 174 9682
all 9699
spec 23 5 2018
spec 9700 5 9701
spec 9698 51 9702
subst 9677 9689 9678 9695 9703
subst 9677 9678 9663 9688 9704
refl 9673
law 9706
subst 9676 9672 9663 9705 9707
+ 9669 1
+ 51 9696
= 9709 9710
spec 9366 9352 9367
spec 9711 51 9712
subst 9671 9673 9664 9708 9713
s 9663
= 1 9670
+ 9663 0
s 9717
+ 9669 0
s 9719
= 9720 208
add0 9663
law 9722
refl 9718
law 9724
subst 9721 9717 9663 9723 9725
addS 9663 0
law 9727
subst 9671 9718 9715 9726 9728
refl 9667
law 9730
subst 9716 9667 9715 9729 9731
= 1187 208
= 1165 8763
= 1164 1
+ 51 51
* 9736 5
* 9736 17
= 9738 1
+ 8732 8732
+ 2146 2146
= 9741 1
+ 5 8732
+ 17 2146
= 9744 25
refl 9743
law 9746
subst 9745 8732 5 9076 9747
+ 1 2146
= 9741 9749
refl 9740
law 9751
subst 9750 8732 5 9076 9752
subst 9742 9743 9352 9748 9753
* 9736 1
+ 55 55
= 9755 9756
spec 9088 51 9089
spec 9757 5 9758
subst 9739 9740 9352 9754 9759
= 1164 3778
= 1 9736
= 9736 1
s 9544
= 9764 208
refl 9764
law 9766
subst 9765 9544 51 9553 9767
addS 51 0
law 9769
subst 9763 9764 845 9768 9770
refl 9736
law 9772
subst 9762 9736 845 9771 9773
refl 1174
law 9775
subst 9761 845 9736 9774 9776
subst 9735 9737 9352 9760 9777
subst 9734 1174 9352 9778 9656
subst 9639 9672 9663 9705 9779
refl 9611
law 9781
subst 9733 1175 9663 9780 9782
subst 9666 9715 9667 9732 9783
subst 9666 9667 9664 9714 9784
subst 9665 9611 9664 9785 9782
* 9736 9084
* 9736 2155
= 9788 1
+ 9084 9084
+ 2155 2155
= 9791 1
+ 51 9678
+ 17 2155
+ 51 9794
= 9795 246
refl 9793
law 9797
subst 9796 9678 9663 9688 9798
+ 2155 1
= 9800 9680
spec 9366 5 9367
spec 9801 9084 9802
subst 9792 9793 9664 9799 9803
+ 9373 9373
* 51 2155
+ 9806 9806
= 9807 1
+ 9084 9373
+ 2155 9806
= 9810 9800
= 9806 1
+ 1233 2146
= 9813 1
+ 51 2146
= 9815 246
refl 9407
law 9817
subst 9816 8732 5 9076 9818
= 9813 9749
refl 9404
law 9821
subst 9820 1233 51 9414 9822
subst 9814 9407 9084 9819 9823
spec 9419 5 9425
subst 9812 9404 9084 9824 9825
refl 9809
law 9827
subst 9811 9373 9084 9826 9828
+ 1 9806
= 9807 9830
refl 9805
law 9832
subst 9831 9373 9084 9826 9833
subst 9808 9809 9790 9829 9834
spec 9757 9084 9758
subst 9789 9805 9790 9835 9836
subst 9789 9790 9664 9804 9837
* 9736 6
* 9736 183
= 9840 9755
= 183 1
= 1 2158
= 2158 1
= 2167 208
refl 8771
law 9846
subst 9845 5878 5 5880 9847
addS 5 0
law 9849
subst 9844 8771 6 9848 9850
refl 8766
law 9852
subst 9843 8766 6 9851 9853
subst 9842 8766 9084 9692 9854
refl 9839
law 9856
subst 9841 6 9084 9855 9857
* 1 183
= 9609 9859
refl 9606
law 9861
subst 9860 845 9736 9774 9862
subst 9610 9839 9787 9858 9863
subst 9610 9787 9664 9838 9864
subst 9610 9664 9611 9786 9865
subst 9610 9611 1 9662 9866
mp 9607 9608 9867
intro 9868
mp 1115 9605 9869
mp 446 9870 2018
mp 9599 2018 9871
intro 9872
mp 1170 2018 9873
intro 9874
subst 1205 1 1175 2018 2078
subst 7554 1175 1 9876 2018
mp 1170 2018 9877
intro 9878
mp 9595 9875 9879
intro 9880
dne 9881
mp 1170 2018 9882
intro 9883
= 7 9633
imp 9885 89
all 9886
imp 9887 89
imp 9888 7554
imp 1120 9889
spec 9890 1 2018
mp 1120 9891 2018
mp 1169 9892 2018
mp 1170 2018 9893
intro 9894
mp 9593 9884 9895
intro 9896
dne 9897
intro 9898
intro 9899
gen 9900
intro 9901
intro 9902
intro 9903
gen 9904
gen 9905
mp 1200 9592 9906
intro 9907
imp 219 89
spec 589 1 2018
spec 588 5 9910
mp 9909 9911 2018
mp 201 2018 9912
intro 9913
dne 9914
intro 9915
gen 9916
gen 9917
mp 1163 9908 9918
intro 9919
= 4497 17
spec 6830 59 2018
* 394 69
= 9923 1
* 2388 5
= 9925 1
= 9925 64
refl 4250
law 9928
subst 9927 761 127 2018 9929
subst 9926 268 17 2018 9930
= 1 9925
* 394 70
= 4203 9933
* 4211 1
* 542 59
= 9935 9936
all 9937
spec 86 142 2018
spec 9938 5 9939
spec 9934 1 9940
subst 9932 4250 4497 9941 9929
subst 9924 4250 17 9931 9942
mp 9921 9922 9943
intro 9944
mp 6832 2018 9945
intro 9946
gen 9947
mp 271 2018 9948
intro 9949
dne 9950
mp 3786 2018 9951
intro 9952
gen 9953
mp 271 2018 9954
intro 9955
dne 9956
intro 9957
intro 9958
gen 9959
gen 9960
gen 9961
mp 1159 9920 9962
intro 9963
spec 107 845 2018
mp 1135 2018 9965
mp 1115 2018 2018
spec 196 1 2018
= 184 845
imp 9969 89
all 9970
imp 9971 89
imp 1120 201
imp 9972 9973
spec 3537 845 3538
spec 9974 1 9975
mp 1139 9976 2018
mp 1120 9977 2018
mp 195 9968 9978
intro 9979
dne 9980
intro 9981
intro 9982
gen 9983
mp 1142 9967 9984
intro 9985
mp 1145 9966 9986
intro 9987
intro 9988
gen 9989
mp 1150 9964 9990
intro 9991
= 8 845
imp 9993 89
all 9994
imp 9995 89
spec 228 845 7465
spec 281 845 4675
mp 1125 9998 2018
mp 9996 9997 9999
mp 1120 10000 2018
subst 1205 1 845 10001 2078
subst 1170 845 1 10002 2018
intro 10003
intro 10004
gen 10005
intro 10006
gen 10007
mp 1131 9992 10008
intro 10009
imp 729 446
imp 1097 10011
all 10012
all 10013
imp 729 10014
all 10015
imp 294 10016
all 10017
imp 558 446
imp 541 10019
all 10020
all 10021
imp 1068 10022
spec 10017 5 2018
mp 4567 10024 4589
spec 10023 1 10025
mp 1041 10026 2018
intro 10027
* 2645 549
s 10029
= 7 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 5
= 720 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
= 184 591
imp 10044 89
all 10045
imp 10046 89
imp 10047 10011
all 10048
all 10049
imp 10043 10050
all 10051
imp 453 10052
imp 10017 10053
all 10054
= 2 17
imp 10056 89
all 10057
imp 10058 89
= 7 848
imp 10060 89
all 10061
imp 10062 89
+ 853 5
= 549 10064
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 10063 10069
imp 10070 89
= 184 0
imp 10072 89
all 10073
imp 10074 89
imp 10075 10019
all 10076
all 10077
imp 10071 10078
all 10079
imp 10059 10080
ind 10017
= 695 0
imp 10083 89
all 10084
imp 10085 89
imp 112 3534
imp 10086 10087
spec 8009 0 8010
spec 10088 5 10089
mp 10075 10090 2018
spec 112 5 2018
mp 10059 10091 10092
mp 8670 8671 10093
intro 10094
dne 10095
intro 10096
intro 10097
gen 10098
gen 10099
intro 10100
gen 10101
intro 10102
mp 10081 10082 10103
* 593 903
s 10105
= 7 10106
imp 10107 89
all 10108
imp 10109 89
* 1 10106
+ 10111 5
= 949 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10110 10117
imp 10118 89
imp 10119 89
all 10120
* 183 949
s 10122
= 7 10123
imp 10124 89
all 10125
imp 10126 89
* 1 10123
+ 10128 5
= 956 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10127 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
= 3281 348
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 337 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
all 10149
spec 365 896 2018
spec 10150 720 10151
spec 10139 127 10152
* 2898 896
s 10154
= 7 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 5
= 903 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
imp 10168 89
all 10169
spec 2879 142 2892
= 127 394
imp 10172 89
* 3274 949
s 10174
= 2109 10175
imp 10176 89
all 10177
imp 10178 89
* 1 10175
+ 10180 394
= 956 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
= 1071 10175
imp 10189 89
all 10190
imp 10191 89
+ 10180 1069
= 956 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10192 10198
imp 10199 89
s 2974
* 10201 956
s 10202
= 3246 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 929
= 3281 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
= 7 10203
imp 10217 89
all 10218
imp 10219 89
+ 10208 5
= 3281 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 3271
imp 10216 10229
s 3046
* 10231 3281
s 10232
= 184 10233
imp 10234 89
all 10235
imp 10236 89
* 1 10233
+ 10238 17
= 3312 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10237 10244
imp 10245 89
= 7 10233
imp 10247 89
all 10248
imp 10249 89
+ 10238 5
= 3312 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
imp 10258 119
imp 10246 10259
all 10260
* 313 3312
s 10262
= 184 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 17
= 3338 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
= 7 10263
imp 10277 89
all 10278
imp 10279 89
+ 10268 5
= 3338 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
imp 10288 119
imp 10276 10289
all 10290
all 10291
v n16
= 10293 492
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 490 10298
imp 10299 89
= 10293 647
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 646 10305
imp 10306 89
imp 10307 119
imp 10300 10308
all 10309
all 10310
all 10311
spec 660 949 2018
spec 10312 903 10313
spec 10292 593 10314
spec 10261 64 10315
spec 10230 142 10316
* 2898 949
s 10318
= 184 10319
imp 10320 89
all 10321
imp 10322 89
* 1 10319
+ 10324 17
= 956 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10323 10330
imp 10331 89
= 2899 720
imp 10333 89
all 10334
imp 10335 89
= 2975 896
imp 10337 89
all 10338
imp 10339 89
* 2974 956
s 10341
= 695 10342
imp 10343 89
all 10344
imp 10345 89
* 1 10342
+ 10347 127
= 3281 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10346 10353
imp 10354 89
* 2974 903
s 10356
= 7 10357
imp 10358 89
all 10359
imp 10360 89
* 1 10357
+ 10362 5
= 949 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10361 10368
imp 10369 89
= 3395 10203
imp 10371 89
all 10372
imp 10373 89
+ 10208 2523
= 3281 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10370 10382
imp 10355 10383
imp 10340 10384
= 3047 903
imp 10386 89
all 10387
imp 10388 89
* 3046 3281
s 10390
= 184 10391
imp 10392 89
all 10393
imp 10394 89
* 1 10391
+ 10396 17
= 3312 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10395 10402
imp 10403 89
* 3046 949
s 10405
= 7 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 5
= 956 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
= 1071 10233
imp 10420 89
all 10421
imp 10422 89
+ 10238 1069
= 3312 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
imp 10419 10431
imp 10404 10432
imp 10389 10433
all 10434
= 695 949
imp 10436 89
all 10437
imp 10438 89
* 313 956
s 10440
= 7 10441
imp 10442 89
all 10443
imp 10444 89
* 1 10441
+ 10446 5
= 3281 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10445 10452
imp 10453 89
* 1072 3312
s 10455
= 1071 10456
imp 10457 89
all 10458
imp 10459 89
* 1 10456
+ 10461 1069
= 3338 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10460 10467
imp 10468 89
imp 10454 10469
imp 10276 10470
imp 10439 10471
all 10472
all 10473
spec 10474 394 2018
spec 10435 5 10475
spec 10385 1 10476
mp 10336 10477 2018
mp 10332 10478 2018
mp 10168 10479 2018
mp 10200 10317 10480
mp 10188 10481 2018
* 591 896
s 10483
= 695 10484
imp 10485 89
all 10486
imp 10487 89
* 1 10484
+ 10489 127
= 903 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10488 10495
imp 10496 89
= 592 542
imp 10498 89
all 10499
imp 10500 89
= 2109 549
imp 10502 89
all 10503
imp 10504 89
imp 10119 446
imp 10505 10506
= 184 720
imp 10508 89
all 10509
imp 10510 89
imp 10136 527
imp 10511 10512
all 10513
= 7 10342
imp 10515 89
all 10516
imp 10517 89
+ 10347 5
= 3281 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
* 183 956
s 10527
= 7 10528
imp 10529 89
all 10530
imp 10531 89
* 1 10528
+ 10533 5
= 3281 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10532 10539
imp 10540 89
imp 10541 446
imp 3618 10542
all 10543
all 10544
imp 10526 10545
= 3094 720
imp 10547 89
all 10548
imp 10549 89
= 3094 2898
imp 10551 89
all 10552
imp 10553 89
= 6578 2974
imp 10555 89
all 10556
imp 10557 89
= 2975 5
imp 10559 89
all 10560
imp 10561 89
= 6578 5
imp 10563 89
all 10564
imp 10565 89
imp 10562 10566
imp 10558 10567
= 6633 17
imp 10569 89
all 10570
imp 10571 89
= 6633 5
imp 10573 89
all 10574
imp 10575 89
imp 123 10576
imp 10572 10577
all 10578
spec 140 394 2018
spec 10579 593 10580
spec 10568 549 10581
spec 117 394 2018
mp 10554 10582 10583
mp 10336 10584 2018
mp 10550 2018 10585
spec 10546 5 10586
mp 10332 10587 2018
spec 10514 127 10588
spec 10507 17 10589
= 143 542
imp 10591 89
all 10592
imp 10593 89
imp 6963 89
imp 10595 2117
imp 3091 10596
spec 225 127 2018
spec 10597 394 10598
= 592 2898
imp 10600 89
all 10601
imp 10602 89
= 2109 6
imp 10604 89
all 10605
imp 10606 89
imp 10607 3091
spec 282 127 2018
spec 10608 394 10609
mp 10603 10610 2018
mp 10594 10599 10611
mp 10173 10612 2018
mp 10501 10590 10613
mp 10497 10614 2018
mp 272 3816 10615
subst 2569 59 64 3781 10616
subst 2569 64 142 10482 10617
mp 1769 2018 10618
intro 10619
= 695 10155
imp 10621 89
all 10622
imp 10623 89
+ 10160 127
= 903 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
= 592 10357
imp 10633 89
all 10634
imp 10635 89
+ 10362 142
= 949 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10370 5211
imp 10644 10645
= 184 10406
imp 10647 89
all 10648
imp 10649 89
+ 10411 17
= 956 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10650 10656
imp 10657 89
imp 10419 119
imp 10658 10659
all 10660
= 184 10441
imp 10662 89
all 10663
imp 10664 89
+ 10446 17
= 3281 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10665 10671
imp 10672 89
imp 10454 119
imp 10673 10674
all 10675
all 10676
= 3312 492
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 490 10682
imp 10683 89
= 3312 647
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 646 10689
imp 10690 89
imp 10691 119
imp 10684 10692
all 10693
all 10694
all 10695
spec 660 896 2018
spec 10696 720 10697
spec 10677 394 10698
spec 10661 17 10699
spec 10646 1 10700
= 592 3049
imp 10702 89
all 10703
imp 10704 89
+ 3054 142
= 949 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10705 10711
imp 10712 89
subst 10713 127 394 2018 2018
mp 10632 10701 10714
mp 10168 10715 2018
subst 1501 17 1 10716 2503
= 64 64
= 59 1069
imp 10719 89
spec 10720 5 2018
mp 10718 10721 3509
intro 10722
subst 944 64 142 10482 10723
subst 1777 1 17 10717 10724
mp 1769 2018 10725
intro 10726
mp 10173 10620 10727
intro 10728
dne 10729
mp 1769 2018 10730
intro 10731
gen 10732
mp 10170 10171 10733
intro 10734
dne 10735
mp 3999 2018 10736
intro 10737
gen 10738
mp 10121 10153 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
gen 10745
intro 10746
gen 10747
intro 10748
intro 10749
gen 10750
mp 10055 10104 10751
mp 10018 10028 10752
intro 10753
intro 10754
intro 10755
gen 10756
gen 10757
gen 10758
gen 10759
gen 10760
gen 10761
mp 1110 10010 10762
intro 10763
imp 927 119
imp 912 10765
all 10766
all 10767
imp 393 10768
all 10769
= 695 2597
imp 10771 89
all 10772
imp 10773 89
+ 2602 127
= 720 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10774 10780
imp 10781 89
* 591 394
s 10783
= 7 10784
imp 10785 89
all 10786
imp 10787 89
* 1 10784
+ 10789 5
= 542 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10788 10795
imp 10796 89
imp 10797 768
imp 10782 10798
* 593 720
s 10800
= 184 10801
imp 10802 89
all 10803
imp 10804 89
* 1 10801
+ 10806 17
= 896 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10805 10812
imp 10813 89
* 593 542
s 10815
= 7 10816
imp 10817 89
all 10818
imp 10819 89
* 1 10816
+ 10821 5
= 549 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10820 10827
imp 10828 89
imp 10829 119
imp 10814 10830
all 10831
spec 10769 17 2018
mp 2637 10833 2639
spec 10832 5 10834
spec 10799 1 10835
mp 891 10836 2018
mp 654 10837 2018
intro 10838
= 184 1888
imp 10840 89
all 10841
imp 10842 89
+ 1893 17
= 903 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10843 10849
imp 10850 89
* 1072 549
s 10852
= 7 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 5
= 720 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10866 119
imp 10851 10867
all 10868
all 10869
imp 786 10870
imp 10769 10871
all 10872
imp 10071 119
imp 2737 10874
all 10875
all 10876
imp 2675 10877
ind 10769
= 184 2677
imp 10880 89
all 10881
imp 10882 89
+ 2682 17
= 720 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10883 10889
imp 10890 89
imp 2690 119
imp 10891 10892
all 2751
imp 2859 119
imp 912 10895
all 10896
all 10897
= 949 492
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 490 10903
imp 10904 89
= 949 647
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 646 10910
imp 10911 89
imp 10912 119
imp 10905 10913
all 10914
all 10915
all 10916
spec 660 542 2018
spec 10917 394 10918
spec 10898 0 10919
spec 10894 1 10920
spec 10893 51 10921
mp 10071 10922 2018
mp 861 10923 2018
subst 1205 1 51 10924 2078
= 846 2724
imp 10926 89
all 10927
imp 10928 89
+ 2729 51
= 896 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
= 695 2753
imp 10938 89
all 10939
imp 10940 89
+ 2758 127
= 903 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 2778 768
imp 10949 10950
* 51 903
s 10952
= 184 10953
imp 10954 89
all 10955
imp 10956 89
* 1 10953
+ 10958 17
= 949 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10957 10964
imp 10965 89
= 7 10953
imp 10967 89
all 10968
imp 10969 89
+ 10958 5
= 949 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
imp 10978 119
imp 10966 10979
all 10980
= 184 3466
imp 10982 89
all 10983
imp 10984 89
+ 3471 17
= 956 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10985 10991
imp 10992 89
imp 3479 119
imp 10993 10994
all 10995
all 10996
= 3281 492
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 490 11002
imp 11003 89
= 3281 647
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 646 11009
imp 11010 89
imp 11011 119
imp 11004 11012
all 11013
all 11014
all 11015
spec 660 720 2018
spec 11016 549 11017
spec 10997 0 11018
spec 10981 5 11019
spec 10951 51 11020
mp 2737 11021 2018
mp 10937 11022 2018
subst 768 51 1 10925 11023
intro 11024
intro 11025
gen 11026
gen 11027
intro 11028
mp 10878 10879 11029
= 7 3012
imp 11031 89
all 11032
imp 11033 89
+ 3017 5
= 949 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11034 11040
imp 11041 89
imp 11042 89
all 11043
spec 10139 17 10152
imp 3393 89
all 11046
spec 2879 127 2892
* 10201 3281
s 11049
= 947 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 945
= 3312 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
* 10201 949
s 11064
= 7 11065
imp 11066 89
all 11067
imp 11068 89
* 1 11065
+ 11070 5
= 956 11071
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11069 11076
imp 11077 89
imp 11078 89
imp 11063 11079
imp 11080 89
imp 11081 89
imp 944 11082
imp 11083 89
imp 11084 89
imp 941 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
= 184 3027
imp 11093 89
all 11094
imp 11095 89
+ 3032 17
= 956 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
= 695 3416
imp 11105 89
all 11106
imp 11107 89
+ 3421 127
= 3281 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
s 1787
+ 11117 1
* 10231 3312
s 11119
= 11118 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 1787
= 3338 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
* 10231 956
s 11134
= 7 11135
imp 11136 89
all 11137
imp 11138 89
* 1 11135
+ 11140 5
= 3281 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11139 11146
imp 11147 89
imp 11148 89
imp 11133 11149
imp 11150 89
imp 11151 89
imp 944 11152
imp 11153 89
imp 11154 89
imp 941 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 3444 11163
imp 11116 11164
imp 3414 11165
= 2975 903
imp 11167 89
all 11168
imp 11169 89
* 2974 3281
s 11171
= 184 11172
imp 11173 89
all 11174
imp 11175 89
* 1 11172
+ 11177 17
= 3312 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11176 11183
imp 11184 89
* 2974 949
s 11186
= 7 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 5
= 956 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
s 896
s 11201
* 11202 3338
s 11203
= 947 11204
imp 11205 89
all 11206
imp 11207 89
* 1 11204
+ 11209 945
= 10293 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11208 11215
imp 11216 89
* 11202 3281
s 11218
= 7 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 5
= 3312 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
imp 11232 89
imp 11217 11233
imp 11234 89
imp 11235 89
imp 944 11236
imp 11237 89
imp 11238 89
imp 941 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11200 11247
imp 11185 11248
imp 11170 11249
all 11250
* 948 10293
s 11252
= 947 11253
imp 11254 89
all 11255
imp 11256 89
v n17
* 1 11253
+ 11259 945
= 11258 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 11257 11265
imp 11266 89
* 948 3312
s 11268
= 7 11269
imp 11270 89
all 11271
imp 11272 89
* 1 11269
+ 11274 5
= 3338 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11273 11280
imp 11281 89
imp 11282 89
imp 11267 11283
imp 11284 89
imp 11285 89
imp 944 11286
imp 11287 89
imp 11288 89
imp 941 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 10454 11297
imp 10276 11298
imp 10439 11299
all 11300
all 11301
spec 11302 142 2018
spec 11251 5 11303
spec 11166 1 11304
mp 3366 11305 2018
mp 11104 11306 2018
mp 3393 11307 2018
= 142 127
= 394 142
= 945 1
= 929 1
= 2109 11065
imp 11313 89
all 11314
imp 11315 89
+ 11070 394
= 956 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
= 184 11135
imp 11325 89
all 11326
imp 11327 89
+ 11140 17
= 3281 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11328 11334
imp 11335 89
imp 11148 119
imp 11336 11337
= 184 11219
imp 11339 89
all 11340
imp 11341 89
+ 11224 17
= 3312 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11342 11348
imp 11349 89
imp 11232 119
imp 11350 11351
all 11352
spec 10292 2898 10314
spec 11353 1 11354
spec 11338 142 11355
mp 11078 11356 2018
mp 11324 11357 2018
= 762 17
imp 11359 89
imp 760 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 389 11365
imp 11366 89
imp 5429 11367
imp 11368 89
imp 11369 1151
imp 3786 11370
all 11371
spec 843 5 2018
spec 11372 1 11373
spec 841 17 11374
mp 944 11375 2018
mp 941 11376 2018
subst 11312 1 142 11358 11377
= 70 929
= 695 11187
imp 11380 89
all 11381
imp 11382 89
+ 11192 127
= 956 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11383 11389
imp 11390 89
= 592 11172
imp 11392 89
all 11393
imp 11394 89
+ 11177 142
= 3312 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
* 3046 3312
s 11404
= 2109 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 394
= 3338 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
* 3046 956
s 11419
= 7 11420
imp 11421 89
all 11422
imp 11423 89
* 1 11420
+ 11425 5
= 3281 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11424 11431
imp 11432 89
imp 11433 6963
imp 11418 11434
* 11201 3338
s 11436
= 184 11437
imp 11438 89
all 11439
imp 11440 89
* 1 11437
+ 11442 17
= 10293 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11441 11448
imp 11449 89
* 11201 3281
s 11451
= 7 11452
imp 11453 89
all 11454
imp 11455 89
* 1 11452
+ 11457 5
= 3312 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 11456 11463
imp 11464 89
imp 11465 119
imp 11450 11466
all 11467
= 6578 903
imp 11469 89
all 11470
imp 11471 89
= 6633 3046
imp 11473 89
all 11474
imp 11475 89
= 3047 5
imp 11477 89
all 11478
imp 11479 89
imp 11480 10576
imp 11476 11481
+ 896 1
= 11483 17
imp 11484 89
all 11485
imp 11486 89
= 11483 5
imp 11488 89
all 11489
imp 11490 89
imp 123 11491
imp 11487 11492
all 11493
spec 140 542 2018
spec 11494 2898 11495
spec 11482 896 11496
spec 117 542 2018
mp 10558 11497 11498
mp 11170 11499 2018
mp 11472 2018 11500
spec 11468 127 11501
spec 11435 17 11502
mp 11403 11503 2018
mp 11391 11504 2018
refl 127
law 11506
subst 2329 127 17 11505 11507
subst 11379 17 127 11508 4319
subst 11311 1069 142 11378 11509
= 2899 11050
imp 11511 89
all 11512
imp 11513 89
+ 11055 542
= 3312 11515
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 11514 11520
imp 11521 89
= 2975 11120
imp 11523 89
all 11524
imp 11525 89
+ 11125 549
= 3338 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11526 11532
imp 11533 89
= 7 11120
imp 11535 89
all 11536
imp 11537 89
+ 11125 5
= 3338 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 3602
imp 11534 11547
= 184 11204
imp 11549 89
all 11550
imp 11551 89
+ 11209 17
= 10293 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11552 11558
imp 11559 89
= 7 11204
imp 11561 89
all 11562
imp 11563 89
+ 11209 5
= 10293 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 119
imp 11560 11573
all 11574
* 313 10293
s 11576
= 184 11577
imp 11578 89
all 11579
imp 11580 89
* 1 11577
+ 11582 17
= 11258 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11581 11588
imp 11589 89
= 7 11577
imp 11591 89
all 11592
imp 11593 89
+ 11582 5
= 11258 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11594 11600
imp 11601 89
imp 11602 119
imp 11590 11603
all 11604
all 11605
v n18
= 11607 492
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 490 11612
imp 11613 89
= 11607 647
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 646 11619
imp 11620 89
imp 11621 119
imp 11614 11622
all 11623
all 11624
all 11625
spec 660 3281 2018
spec 11626 956 11627
spec 11606 2898 11628
spec 11575 394 11629
spec 11548 2523 11630
mp 11522 11631 2018
mp 11063 11632 2018
subst 3602 2523 142 11510 11633
intro 11634
mp 11078 2018 2018
intro 11636
intro 11637
mp 11080 2018 11638
intro 11639
dne 11640
mp 11078 11635 11641
intro 11642
mp 11063 2018 2018
intro 11644
intro 11645
mp 11080 2018 11646
intro 11647
dne 11648
mp 11063 11643 11649
intro 11650
mp 11081 2018 2018
intro 11652
intro 11653
mp 11083 2018 11654
intro 11655
dne 11656
mp 11081 11651 11657
intro 11658
mp 944 2018 2018
intro 11660
intro 11661
mp 11083 2018 11662
intro 11663
dne 11664
mp 944 11659 11665
intro 11666
mp 11084 2018 2018
intro 11668
intro 11669
mp 11086 2018 11670
intro 11671
dne 11672
mp 11084 11667 11673
intro 11674
mp 941 2018 2018
intro 11676
intro 11677
mp 11086 2018 11678
intro 11679
dne 11680
mp 941 11675 11681
intro 11682
mp 11087 11683 2018
mp 11310 2018 11684
intro 11685
gen 11686
mp 11089 2018 11687
intro 11688
dne 11689
mp 11309 2018 11690
intro 11691
gen 11692
mp 11092 11308 11693
intro 11694
dne 11695
mp 2510 2018 11696
intro 11697
gen 11698
mp 11047 11048 11699
intro 11700
dne 11701
mp 37 2018 11702
intro 11703
gen 11704
mp 11044 11045 11705
intro 11706
dne 11707
intro 11708
intro 11709
gen 11710
gen 11711
intro 11712
intro 11713
gen 11714
mp 10873 11030 11715
mp 10770 10839 11716
intro 11717
intro 11718
intro 11719
intro 11720
intro 11721
gen 11722
gen 11723
gen 11724
gen 11725
gen 11726
gen 11727
gen 11728
mp 1013 10764 11729
intro 11730
= 161 1
= 161 1620
= 762 127
imp 11734 89
imp 760 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 389 11740
imp 11741 89
imp 5429 11742
imp 11743 89
= 162 127
imp 11745 89
imp 760 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 389 11751
imp 11752 89
imp 5069 11753
imp 11754 89
imp 2378 780
= 9001 142
imp 11757 89
imp 2387 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 2383 11763
imp 11764 89
imp 11756 11765
imp 11766 89
imp 2378 206
imp 2387 6980
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 2383 11773
imp 11774 89
imp 11768 11775
imp 11776 89
imp 11777 768
imp 11767 11778
imp 4259 781
= 6991 394
imp 11781 89
imp 5242 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 4757 11787
imp 11788 89
imp 11780 11789
imp 11790 89
imp 4259 206
= 5243 394
imp 11793 89
imp 5242 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 4757 11799
imp 11800 89
imp 11792 11801
imp 11802 89
imp 11803 119
imp 11791 11804
all 11805
= 787 542
imp 11807 89
imp 786 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 523 11813
imp 11814 89
imp 782 11815
imp 11816 89
= 800 542
imp 11818 89
imp 786 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 523 11824
imp 11825 89
imp 799 11826
imp 11827 89
imp 11828 119
imp 11817 11829
all 11830
all 11831
spec 816 17 2018
spec 11832 127 11833
spec 11806 5 11834
spec 11779 1 11835
mp 11755 11836 2018
+ 268 0
= 11838 17
imp 11839 89
imp 389 11840
imp 11841 89
imp 2387 7012
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 2383 11847
imp 11848 89
imp 2379 11849
imp 11850 89
imp 11737 11851
imp 11770 11791
all 11853
imp 2299 11817
all 11855
all 11856
spec 826 17 2018
spec 11857 127 11858
spec 11854 1 11859
spec 11852 0 11860
= 0 127
imp 11862 89
= 2 142
imp 11864 89
all 11865
imp 11866 89
spec 4693 127 4694
spec 112 127 2018
mp 11867 11868 11869
subst 206 0 127 2018 4699
mp 1713 2018 11871
intro 11872
mp 11863 11870 11873
mp 389 2018 11874
+ 761 0
= 11876 1
subst 4268 268 3863 4492 4270
+ 3863 0
add0 3863
law 11880
= 11876 8769
refl 11838
law 11883
subst 11882 268 3863 4492 11884
subst 11877 11879 3863 11881 11885
subst 11877 3863 268 11878 11886
subst 11877 268 17 2018 11887
mp 11839 11875 11888
intro 11889
mp 11842 11861 11890
mp 11744 11837 11891
subst 11733 5 1 11892 6749
subst 11732 268 17 2018 11893
mp 4344 2018 11894
intro 11895
* 0 17
= 11897 1
= 5163 1
= 5163 64
subst 2329 127 0 2018 11507
subst 11900 0 127 11901 8606
subst 11899 268 17 2018 11902
subst 8604 48 0 8603 8606
subst 11898 0 48 11904 5164
subst 11898 48 17 11903 11905
= 161 3778
subst 11907 127 0 2018 6749
subst 11732 5163 17 11906 11908
mp 4344 2018 11909
intro 11910
mp 4255 11896 11911
intro 11912
dne 11913
mp 4344 2018 11914
intro 11915
gen 11916
mp 271 2018 11917
intro 11918
dne 11919
intro 11920
intro 11921
gen 11922
gen 11923
gen 11924
mp 844 11731 11925
intro 11926
mp 782 2018 7329
spec 792 1 2018
mp 822 11929 2018
intro 11930
intro 11931
mp 795 11928 11932
intro 11933
intro 11934
gen 11935
gen 11936
gen 11937
gen 11938
mp 827 11927 11939
intro 11940
mp 523 5191 4703
mp 5077 2018 2018
intro 11943
intro 11944
mp 5079 2018 11945
intro 11946
dne 11947
mp 389 11948 11874
imp 2510 202
= 9001 542
imp 11951 89
imp 2387 11952
imp 11953 89
imp 11309 769
imp 11955 89
imp 11954 11956
imp 5223 11957
spec 5254 17 5322
spec 11958 1 11959
mp 5218 11960 2018
mp 5073 11961 2018
mp 2510 2018 2018
intro 11963
intro 11964
mp 11950 11962 11965
intro 11966
dne 11967
intro 11968
mp 5070 2018 2018
intro 11970
intro 11971
mp 5072 2018 11972
intro 11973
dne 11974
mp 5070 11969 11975
intro 11976
mp 5072 2018 3560
intro 11978
dne 11979
mp 760 11977 11980
intro 11981
mp 5073 11982 2018
mp 2510 2018 11983
intro 11984
gen 11985
mp 5075 11949 11986
intro 11987
dne 11988
intro 11989
mp 788 11990 5380
intro 11991
mp 786 11992 5388
intro 11993
mp 791 11994 2018
mp 37 2018 11995
intro 11996
gen 11997
mp 793 11942 11998
intro 11999
dne 12000
mp 119 2018 12001
intro 12002
mp 799 2018 2018
intro 12004
intro 12005
mp 810 2018 12006
intro 12007
dne 12008
mp 780 12009 2018
subst 1205 1 0 12010 2078
mp 782 2018 2018
intro 12012
intro 12013
mp 797 2018 12014
intro 12015
dne 12016
mp 780 12017 2018
subst 768 0 1 12011 12018
mp 119 2018 12019
intro 12020
mp 1760 12003 12021
intro 12022
dne 12023
intro 12024
intro 12025
gen 12026
gen 12027
gen 12028
gen 12029
mp 817 11941 12030
intro 12031
= 394 208
imp 12033 89
all 12034
spec 367 142 2018
= 246 313
imp 12037 89
all 12038
imp 12039 89
= 246 591
imp 12041 89
all 12042
imp 12043 89
imp 2106 259
imp 12044 12045
spec 2261 183 2262
spec 12046 142 12047
spec 7316 17 7317
mp 2675 12049 4696
mp 12040 12048 12050
intro 5335
intro 12052
mp 755 2018 12053
intro 12054
dne 12055
mp 750 12051 12056
mp 2383 12036 12057
= 142 17
imp 767 89
imp 12059 12060
imp 12061 89
= 592 6
imp 12063 89
all 12064
imp 12065 89
* 208 142
+ 12067 127
= 12068 542
imp 12069 89
imp 12066 12070
imp 12071 89
* 208 17
+ 12073 5
= 12074 542
imp 12075 89
imp 188 12076
imp 12077 89
= 128 394
imp 12079 89
all 12080
imp 12081 89
= 8 542
imp 12083 89
all 12084
imp 12085 89
imp 12086 3597
imp 3102 12087
spec 229 142 2018
spec 12088 17 12089
* 6 127
+ 12091 17
= 12092 549
+ 58 142
= 12094 549
imp 12095 393
imp 12093 12096
imp 8004 12097
= 592 313
imp 12099 89
all 12100
imp 12101 89
* 183 5
+ 12103 127
= 12104 720
+ 7363 394
= 12106 720
imp 12107 219
imp 12105 12108
imp 12102 12109
all 12110
= 2109 591
imp 12112 89
all 12113
imp 12114 89
+ 7376 142
= 12116 896
= 617 896
imp 12118 219
imp 12117 12119
imp 12115 12120
all 12121
all 12122
= 599 903
= 602 903
imp 12125 219
imp 12124 12126
imp 597 12127
all 12128
all 12129
all 12130
= 599 949
= 602 949
imp 12133 219
imp 12132 12134
imp 597 12135
all 12136
all 12137
all 12138
all 12139
spec 611 542 2018
spec 12140 1 12141
spec 12131 5 12142
spec 12123 127 12143
spec 12111 17 12144
spec 12098 142 12145
mp 188 12146 2018
mp 12075 12147 2018
mp 12069 12148 2018
mp 8185 12090 12149
= 2109 183
imp 12151 89
all 12152
imp 12153 89
+ 1912 142
= 12155 549
+ 58 17
= 12157 549
imp 12158 12086
imp 12156 12159
imp 12154 12160
= 2899 313
imp 12162 89
all 12163
imp 12164 89
+ 12103 394
= 12166 720
+ 7363 127
= 12168 720
imp 12169 219
imp 12167 12170
imp 12165 12171
all 12172
= 2975 591
imp 12174 89
all 12175
imp 12176 89
+ 7376 542
= 12178 896
imp 12179 12119
imp 12177 12180
all 12181
all 12182
spec 12131 127 12142
spec 12183 5 12184
spec 12173 142 12185
spec 12161 17 12186
mp 12066 12187 2018
mp 12069 12188 2018
mp 12075 12189 2018
mp 12082 12150 12190
mp 12059 2018 12191
+ 12067 5
= 12068 12193
= 5962 42
imp 12195 12059
= 6087 13
imp 12197 5248
all 12198
spec 46 127 2018
spec 12199 5 12200
spec 12196 12067 12201
= 12155 1
= 549 1
= 12092 12157
refl 142
law 12206
subst 2401 142 17 12191 12207
refl 12074
law 12209
subst 12205 17 142 12208 12210
= 1 12092
subst 12212 12074 542 2018 12210
subst 12204 12074 12193 12211 12213
subst 12203 542 12193 12214 2018
mp 12194 12202 12215
mp 767 12192 12216
intro 12217
intro 12218
mp 12075 2018 2018
intro 12220
intro 12221
mp 12077 2018 12222
intro 12223
dne 12224
mp 12075 12219 12225
intro 12226
mp 188 2018 2018
intro 12228
intro 12229
mp 12077 2018 12230
intro 12231
dne 12232
mp 188 12227 12233
intro 12234
+ 3863 17
= 12236 549
imp 12237 89
imp 3534 12238
imp 12239 89
subst 12240 394 208 2018 2018
mp 12078 12235 12241
intro 12242
mp 12069 2018 2018
intro 12244
intro 12245
mp 12071 2018 12246
intro 12247
dne 12248
mp 12069 12243 12249
intro 12250
mp 12066 2018 2018
intro 12252
intro 12253
mp 12071 2018 12254
intro 12255
dne 12256
mp 12066 12251 12257
intro 12258
+ 4368 142
= 12260 549
imp 12261 89
imp 2117 12262
imp 12263 89
subst 12264 394 208 2018 2018
mp 12072 12259 12265
mp 12062 2018 12266
intro 12267
gen 12268
mp 12035 12058 12269
intro 12270
dne 12271
intro 12272
intro 12273
gen 12274
gen 12275
gen 12276
gen 12277
gen 12278
gen 12279
mp 779 12032 12280
intro 12281
imp 393 298
imp 259 12283
all 12284
+ 394 17
+ 12286 1
= 12287 5
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 12294 89
imp 259 12295
imp 12296 89
imp 12297 89
all 12298
+ 542 127
+ 12300 1
= 12301 5
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 301 12306
imp 12307 89
imp 12308 89
imp 259 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
spec 311 128 2018
spec 12314 5 12315
* 593 5
s 12317
= 592 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 142
= 17 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
imp 2565 355
imp 4799 12332
all 12333
all 12334
imp 12335 89
imp 12331 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 729 680
imp 713 12345
all 12346
all 12347
imp 12348 89
all 12349
= 8 394
imp 12351 89
all 12352
imp 12353 89
imp 12354 298
imp 259 12355
all 12356
imp 2565 680
imp 4799 12358
all 12359
all 12360
imp 12361 89
all 12362
imp 12363 89
imp 3102 12364
imp 12357 12365
imp 259 12366
imp 2952 680
imp 541 12368
all 12369
all 12370
imp 12371 89
all 12372
imp 12373 89
imp 10566 12374
imp 301 12375
imp 259 12376
all 12377
= 949 551
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 548 12383
imp 12384 89
imp 12385 680
imp 541 12386
all 12387
all 12388
imp 12389 89
all 12390
imp 12391 89
imp 10576 12392
imp 301 12393
imp 259 12394
all 12395
all 12396
spec 693 142 2018
spec 12397 127 12398
spec 12378 17 12399
spec 12367 1 12400
mp 259 12401 2018
mp 12285 12402 2018
= 3083 12286
imp 12404 89
all 12405
imp 12406 89
= 3094 12300
imp 12408 89
all 12409
imp 12410 89
imp 12305 3102
imp 12411 12412
= 6578 17
imp 12414 89
all 12415
imp 12416 89
imp 123 10566
imp 12417 12418
all 12419
spec 140 142 2018
spec 12420 6725 12421
spec 12413 1 12422
= 6725 6725
spec 12405 5 2018
refl 6725
law 12426
mp 12424 12425 12427
intro 12428
mp 12407 12423 12429
mp 12291 12430 2018
mp 3091 12403 12431
* 2898 5
s 12433
= 2109 12434
imp 12435 89
all 12436
imp 12437 89
* 1 12434
+ 12439 394
= 17 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12438 12445
imp 12446 89
imp 2952 355
imp 10511 12448
all 12449
all 12450
imp 12451 89
imp 12447 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
s 8851
= 592 12461
imp 12462 89
all 12463
imp 12464 89
* 1 12461
+ 12466 142
= 5 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12465 12472
imp 12473 89
= 142 1034
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 1032 12479
imp 12480 89
= 127 1034
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 1032 12486
imp 12487 89
imp 12481 12488
imp 4799 12489
all 12490
all 12491
imp 12492 89
imp 12474 12493
imp 12494 89
imp 12495 89
all 12496
imp 12354 446
imp 259 12498
all 12499
imp 12086 527
imp 259 12501
all 12502
* 2898 142
s 12504
= 184 12505
imp 12506 89
all 12507
imp 12508 89
* 1 12505
+ 12510 17
= 5 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
= 394 551
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 548 12523
imp 12524 89
imp 12525 565
imp 10511 12526
all 12527
all 12528
imp 12529 89
imp 12518 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 294 12535
imp 12503 12536
imp 523 12537
imp 294 398
imp 259 12539
all 12540
= 184 414
imp 12542 89
all 12543
imp 12544 89
* 1 414
+ 12546 17
= 5 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12545 12552
imp 12553 89
= 542 722
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 719 12559
imp 12560 89
= 127 722
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 719 12566
imp 12567 89
imp 12561 12568
imp 541 12569
all 12570
all 12571
imp 12572 89
imp 12554 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 393 12578
imp 12541 12579
imp 389 12580
all 12581
spec 581 1 2018
spec 580 5 12583
spec 12582 127 12584
spec 12538 17 12585
mp 255 12586 2018
mp 12500 12587 2018
= 12301 17
imp 12589 89
all 12590
imp 12591 89
= 128 12300
imp 12593 89
all 12594
imp 12595 89
+ 549 142
= 143 12597
imp 12598 89
all 12599
imp 12600 89
+ 12597 1
= 12602 5
imp 12603 89
all 12604
imp 12605 89
imp 12606 665
imp 12601 12607
spec 8557 12286 8558
spec 12608 5 12609
+ 17 394
= 12611 12286
spec 12594 394 2018
spec 2160 394 2161
mp 12612 12613 12614
intro 12615
mp 12596 12610 12616
mp 12592 12617 2018
mp 132 12588 12618
* 2974 5
s 12620
= 2899 12621
imp 12622 89
all 12623
imp 12624 89
* 1 12621
+ 12626 542
= 17 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12625 12632
imp 12633 89
imp 2876 355
imp 3618 12635
all 12636
all 12637
imp 12638 89
imp 12634 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
spec 12645 1 2018
imp 2565 12488
imp 4799 12649
all 12650
all 12651
imp 12652 89
imp 12474 12653
imp 12654 89
spec 12455 17 2018
mp 12474 2018 2018
= 394 1061
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
imp 1060 12662
imp 12663 89
= 142 1061
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 1060 12669
imp 12670 89
imp 12664 12671
imp 5258 12672
= 394 722
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 719 12678
imp 12679 89
imp 12561 12680
imp 3618 12681
all 12682
spec 12683 5 2018
spec 12673 1 12684
mp 4799 12685 2018
imp 2859 12664
imp 5258 12687
imp 2876 12561
imp 3618 12689
all 12690
spec 12691 5 2018
spec 12688 1 12692
mp 4799 12693 2018
mp 2565 12694 2018
mp 12481 12686 12695
intro 12696
intro 12697
gen 12698
gen 12699
mp 12652 12657 12700
intro 12701
mp 12655 12656 12702
intro 12703
mp 12457 12648 12704
intro 12705
intro 12706
mp 12492 2018 2018
intro 12708
intro 12709
mp 12494 2018 12710
intro 12711
dne 12712
mp 12492 12707 12713
intro 12714
intro 12657
intro 12716
mp 12494 2018 12717
intro 12718
dne 12719
mp 12474 12715 12720
intro 12721
mp 12495 12722 2018
mp 12647 2018 12723
intro 12724
gen 12725
mp 12497 12619 12726
intro 12727
dne 12728
mp 12460 2018 12729
intro 12730
gen 12731
mp 12350 12432 12732
intro 12733
dne 12734
intro 12735
mp 12291 2018 2018
intro 12737
intro 12738
mp 12293 2018 12739
intro 12740
dne 12741
mp 12291 12736 12742
intro 12743
mp 12285 2018 2018
intro 12745
intro 12746
mp 12293 2018 12747
intro 12748
dne 12749
mp 12285 12744 12750
intro 12751
mp 12294 2018 2018
intro 12753
intro 12754
mp 12296 2018 12755
intro 12756
dne 12757
mp 12294 12752 12758
intro 12759
mp 259 2018 2018
intro 12761
intro 12762
mp 12296 2018 12763
intro 12764
dne 12765
mp 259 12760 12766
intro 12767
mp 12297 12768 2018
mp 12344 2018 12769
intro 12770
gen 12771
mp 12299 12316 12772
intro 12773
dne 12774
gen 12775
gen 12776
gen 12777
gen 12778
mp 746 12282 12779
intro 12780
imp 729 12488
imp 1097 12782
all 12783
all 12784
imp 12785 89
all 12786
imp 12787 89
imp 294 12788
all 12789
spec 12789 5 2018
mp 4567 12791 4589
intro 12792
imp 10047 12782
all 12794
all 12795
imp 12796 89
all 12797
imp 12798 89
imp 453 12799
imp 12789 12800
all 12801
imp 10075 681
all 12803
all 12804
imp 12805 89
all 12806
imp 12807 89
imp 10059 12808
ind 12789
= 0 348
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 337 12815
imp 12816 89
imp 1041 12817
imp 10075 12818
all 12819
all 12820
spec 12806 0 2018
mp 12821 12822 10100
intro 12823
intro 12824
mp 12809 12810 12825
mp 294 2018 2018
= 184 593
imp 12828 89
all 12829
imp 12830 89
imp 2565 565
imp 12831 12832
all 12833
all 12834
imp 12835 89
all 12836
imp 12837 89
imp 1068 89
all 12839
imp 729 89
all 12841
imp 12842 89
= 896 348
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 337 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
all 12853
spec 365 394 2018
spec 12854 142 12855
spec 12843 5 12856
= 184 2898
imp 12858 89
all 12859
imp 12860 89
imp 2952 12568
imp 12861 12862
all 12863
all 12864
imp 12865 89
all 12866
imp 12867 89
= 184 10784
imp 12869 89
all 12870
imp 12871 89
+ 10789 17
= 5 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12872 12878
imp 12879 89
imp 12680 12568
imp 713 12881
all 12882
all 12883
imp 12884 89
imp 12880 12885
imp 12886 89
imp 12887 89
all 12888
imp 12354 1777
imp 259 12890
all 12891
= 184 10816
imp 12893 89
all 12894
imp 12895 89
+ 10821 17
= 5 12897
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12896 12902
imp 12903 89
= 542 2558
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 2556 12909
imp 12910 89
= 127 2558
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 2556 12916
imp 12917 89
imp 12911 12918
imp 4799 12919
all 12920
all 12921
imp 12922 89
imp 12904 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12354 12928
imp 12892 12929
imp 2383 12930
imp 294 3131
imp 259 12932
all 12933
= 184 914
imp 12935 89
all 12936
imp 12937 89
+ 919 17
= 5 12939
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 12938 12944
imp 12945 89
= 549 2945
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 2943 12951
imp 12952 89
= 127 2945
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 2943 12958
imp 12959 89
imp 12953 12960
imp 541 12961
all 12962
all 12963
imp 12964 89
imp 12946 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12086 12970
imp 12934 12971
imp 4757 12972
all 12973
= 720 551
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 548 12979
imp 12980 89
imp 12981 565
imp 541 12982
all 12983
all 12984
imp 12985 89
imp 537 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 294 12991
imp 530 12992
imp 523 12993
all 12994
all 12995
spec 581 5 2018
spec 12996 127 12997
spec 12974 17 12998
spec 12931 1 12999
mp 389 13000 2018
= 8 549
imp 13002 89
all 13003
imp 13004 89
imp 13005 1777
imp 259 13006
spec 13007 1 2018
mp 259 13008 2018
imp 3091 123
imp 4665 13010
spec 140 1 2018
spec 139 127 13012
spec 13011 394 13013
mp 393 13014 2018
mp 10594 13015 2018
mp 12086 13009 13016
intro 13017
intro 13018
gen 13019
mp 401 13001 13020
= 6578 142
imp 13022 89
all 13023
imp 13024 89
= 25 720
imp 13026 89
all 13027
imp 13028 89
imp 10576 123
imp 13029 13030
spec 139 542 13012
spec 13031 127 13032
= 8 720
imp 13034 89
all 13035
imp 13036 89
imp 2610 13037
= 8 896
imp 13039 89
all 13040
imp 13041 89
imp 2565 13042
all 13043
= 903 348
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 337 13049
imp 13050 89
= 8 903
imp 13052 89
all 13053
imp 13054 89
imp 13051 13055
all 13056
all 13057
spec 586 542 2018
spec 13058 394 13059
spec 13044 17 13060
spec 13038 1 13061
mp 1068 13062 2018
mp 13005 13033 13063
mp 13025 13064 2018
mp 393 13021 13065
= 184 2974
imp 13067 89
all 13068
imp 13069 89
imp 2876 12918
imp 13070 13071
all 13072
all 13073
imp 13074 89
all 13075
imp 13076 89
spec 13075 1 2018
= 5 394
imp 13079 89
= 695 549
imp 13081 89
all 13082
imp 13083 89
= 7 1043
imp 13085 89
all 13086
imp 13087 89
+ 1048 5
= 542 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
= 142 13089
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13088 13101
imp 13102 89
imp 13096 13103
imp 13084 13104
= 394 2945
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 2943 13110
imp 13111 89
imp 12953 13112
imp 10511 13113
all 13114
spec 13115 5 2018
spec 13105 1 13116
mp 713 13117 2018
imp 2808 13096
imp 13084 13119
imp 10136 12953
imp 10511 13121
all 13122
spec 13123 5 2018
spec 13120 1 13124
mp 713 13125 2018
mp 2952 13126 2018
mp 12680 13118 13127
intro 13128
imp 769 3534
imp 136 13130
spec 225 5 2018
spec 13131 394 13132
imp 8016 136
spec 282 5 2018
spec 13134 394 13135
mp 12861 13136 2018
mp 4670 13133 13137
mp 13080 13138 2018
mp 713 13129 13139
mp 12568 2018 13140
intro 13141
= 184 2901
imp 13143 89
all 13144
imp 13145 89
+ 2906 17
= 142 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
subst 1399 5 394 2018 3704
* 2974 720
s 13156
= 7 13157
imp 13158 89
all 13159
imp 13160 89
* 1 13157
+ 13162 5
= 142 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 13161 13168
imp 13169 89
= 592 10155
imp 13171 89
all 13172
imp 13173 89
+ 10160 142
= 903 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
= 2109 10357
imp 13183 89
all 13184
imp 13185 89
+ 10362 394
= 949 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
imp 10370 6963
imp 13194 13195
spec 10661 127 10699
spec 13196 1 13197
mp 13182 13198 2018
mp 10168 13199 2018
subst 13170 127 1 13200 2018
intro 13201
= 184 3049
imp 13203 89
all 13204
imp 13205 89
+ 3054 17
= 949 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13206 13212
imp 13213 89
subst 2429 394 5 13155 3635
subst 13214 5 394 13215 2018
mp 10168 13202 13216
subst 13154 394 5 13155 13217
mp 12568 2018 13218
intro 13219
mp 13080 13142 13220
intro 13221
dne 13222
intro 13223
intro 13224
gen 13225
gen 13226
mp 12865 13078 13227
intro 13228
intro 13229
mp 12884 2018 2018
intro 13231
intro 13232
mp 12886 2018 13233
intro 13234
dne 13235
mp 12884 13230 13236
intro 13237
mp 12880 2018 2018
intro 13239
intro 13240
mp 12886 2018 13241
intro 13242
dne 13243
mp 12880 13238 13244
intro 13245
mp 12887 13246 2018
mp 13077 2018 13247
intro 13248
gen 13249
mp 12889 13066 13250
intro 13251
dne 13252
mp 12868 2018 13253
intro 13254
gen 13255
mp 12840 12857 13256
intro 13257
dne 13258
mp 12838 2018 13259
intro 13260
gen 13261
mp 12787 12827 13262
intro 13263
dne 13264
intro 13265
imp 201 123
imp 9308 13267
spec 139 208 13012
spec 13268 17 13269
spec 117 1 2018
mp 117 13270 13271
mp 453 13272 2018
mp 294 13266 13273
intro 13274
intro 13275
gen 13276
mp 12802 12826 13277
mp 12790 12793 13278
intro 13279
intro 13280
intro 13281
gen 13282
gen 13283
gen 13284
gen 13285
mp 694 12781 13286
intro 13287
+ 500 5
= 13289 394
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 646 13294
imp 13295 89
+ 500 17
= 13297 394
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 490 13302
imp 13303 89
= 695 10784
imp 13305 89
all 13306
imp 13307 89
* 10784 1
+ 13309 127
= 13310 542
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13308 13315
imp 13316 89
+ 13309 5
= 13318 542
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 10788 13323
imp 13324 89
imp 13325 768
imp 13317 13326
* 10816 1
+ 13328 17
= 13329 549
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 12896 13334
imp 13335 89
+ 13328 5
= 13337 549
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 10820 13342
imp 13343 89
imp 13344 119
imp 13336 13345
all 13346
= 617 720
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 616 13352
imp 13353 89
= 319 720
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 317 13359
imp 13360 89
imp 13361 119
imp 13354 13362
all 13363
all 13364
spec 636 142 2018
spec 13365 332 13366
spec 13347 5 13367
spec 13327 1 13368
imp 10797 13325
* 544 1
+ 13371 5
= 13372 549
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 548 13377
imp 13378 89
imp 558 13379
all 13380
= 720 348
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 337 13386
imp 13387 89
= 339 720
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 337 13393
imp 13394 89
imp 13388 13395
all 13396
all 13397
spec 641 142 2018
spec 13398 127 13399
spec 13381 17 13400
spec 13370 5 13401
mp 499 13402 2018
mp 13304 13369 13403
spec 13370 1 13401
mp 654 13405 2018
mp 13296 13404 13406
intro 13407
intro 13408
gen 13409
gen 13410
gen 13411
gen 13412
gen 13413
mp 661 13288 13414
intro 13415
mp 337 2018 2018
intro 13417
intro 13418
mp 354 2018 13419
intro 13420
dne 13421
mp 337 2018 13422
mp 352 2018 2018
intro 13424
intro 13425
mp 354 2018 13426
intro 13427
dne 13428
spec 13299 1 2018
* 458 5
+ 13431 17
= 13432 1
subst 2401 142 348 2018 12207
= 13432 42
= 500 491
spec 66 333 2018
spec 13436 1 13437
refl 339
law 13439
subst 13435 338 347 13438 13440
subst 13433 348 142 13434 13441
mp 340 13430 13442
intro 13443
mp 13301 2018 13444
intro 13445
gen 13446
mp 351 13429 13447
intro 13448
dne 13449
mp 343 13423 13450
intro 13451
intro 13452
gen 13453
gen 13454
gen 13455
gen 13456
mp 642 13416 13457
intro 13458
imp 603 89
all 13460
+ 598 17
= 599 13462
= 5962 2159
imp 13464 11309
spec 12199 17 12200
spec 13465 598 13466
+ 7908 142
= 13468 1
* 593 1
+ 13470 127
+ 7908 127
= 13471 13472
= 695 593
imp 13474 89
all 13475
imp 13476 89
+ 12317 127
= 13478 542
+ 13470 142
= 13480 542
imp 13481 219
imp 13479 13482
imp 10603 13483
= 2109 2974
imp 13485 89
all 13486
imp 13487 89
+ 12433 142
= 13489 549
* 2898 1
+ 13491 394
= 13492 549
imp 13493 219
imp 13490 13494
imp 13488 13495
all 13496
= 2899 3046
imp 13498 89
all 13499
imp 13500 89
+ 12620 394
= 13502 720
* 2974 1
+ 13504 17
= 13505 720
imp 13506 219
imp 13503 13507
imp 13501 13508
all 13509
all 13510
= 592 11201
imp 13512 89
all 13513
imp 13514 89
* 3046 5
+ 13516 127
= 13517 896
* 3046 1
+ 13519 17
= 13520 896
imp 13521 219
imp 13518 13522
imp 13515 13523
all 13524
all 13525
all 13526
all 12131
spec 611 394 2018
spec 13528 142 13529
spec 13527 17 13530
spec 13511 127 13531
spec 13497 1 13532
spec 13484 5 13533
mp 13477 13534 2018
mp 603 13535 2018
mp 600 13536 2018
mp 123 7503 13537
= 2109 2898
imp 13539 89
all 13540
imp 13541 89
= 13468 542
= 13471 542
imp 13544 294
imp 13543 13545
imp 13542 13546
= 2899 2974
imp 13548 89
all 13549
imp 13550 89
+ 12433 394
= 13552 549
+ 13491 142
= 13554 549
imp 13555 219
imp 13553 13556
imp 13551 13557
all 13558
= 2975 3046
imp 13560 89
all 13561
imp 13562 89
+ 12620 542
= 13564 720
imp 13565 13507
imp 13563 13566
all 13567
all 13568
spec 13527 127 13530
spec 13569 17 13570
spec 13559 5 13571
spec 13547 1 13572
mp 597 13573 2018
mp 600 13574 2018
mp 603 13575 2018
mp 219 13538 13576
subst 1399 5 1 13577 3704
subst 1205 1 5 13578 2078
refl 13462
law 13580
subst 13473 5 1 13579 13581
= 1 13478
refl 602
law 13584
subst 13583 602 394 2018 13585
subst 3602 602 13462 13582 13586
subst 13469 394 13462 13587 2018
mp 13463 13467 13588
mp 2510 2018 13589
intro 13590
gen 13591
mp 13461 2018 13592
intro 13593
dne 13594
mp 37 2018 13595
intro 13596
gen 13597
mp 620 2018 13598
intro 13599
dne 13600
intro 13601
mp 628 2018 2018
intro 13603
intro 13604
mp 630 2018 13605
intro 13606
dne 13607
mp 628 13602 13608
intro 13609
mp 317 2018 2018
intro 13611
intro 13612
mp 630 2018 13613
intro 13614
dne 13615
mp 317 13610 13616
intro 13617
mp 631 13618 2018
intro 13619
mp 621 2018 2018
intro 13621
intro 13622
mp 623 2018 13623
intro 13624
dne 13625
mp 621 13620 13626
intro 13627
intro 7403
intro 13629
mp 623 2018 13630
intro 13631
dne 13632
mp 616 13628 13633
intro 13634
mp 624 13635 2018
intro 13636
intro 13637
gen 13638
gen 13639
gen 13640
gen 13641
mp 637 13459 13642
intro 13643
s 13468
+ 13645 1
= 13646 13468
imp 13647 89
all 13648
imp 13649 89
spec 196 599 2018
+ 13478 1
= 13652 13468
imp 13653 89
all 13654
imp 13655 89
= 13646 13478
imp 13657 89
all 13658
imp 13659 89
* 2898 127
+ 13661 394
s 13662
+ 13663 1
+ 7921 142
= 13664 13665
imp 13666 89
all 13667
imp 13668 89
+ 13665 1
= 13670 5
imp 13671 89
all 13672
imp 13673 89
= 13664 5
imp 13675 89
all 13676
imp 13677 89
imp 13674 13678
imp 13669 13679
* 2974 142
+ 13681 542
s 13682
+ 13683 1
= 13684 17
imp 13685 89
all 13686
imp 13687 89
= 13684 5
imp 13689 89
all 13690
imp 13691 89
imp 123 13692
imp 13688 13693
all 13694
s 599
spec 140 13696 2018
spec 13695 602 13697
spec 13680 599 13698
+ 7908 593
+ 13700 1
= 13701 13478
imp 13702 89
all 13703
imp 13704 89
= 13646 13700
imp 13706 89
all 13707
imp 13708 89
+ 13661 2898
= 13664 13710
imp 13711 89
all 13712
imp 13713 89
+ 13710 1
= 13715 5
imp 13716 89
all 13717
imp 13718 89
imp 13719 13678
imp 13714 13720
+ 598 591
spec 13695 13722 13697
spec 13721 602 13723
+ 7908 591
+ 13725 1
= 13726 13700
imp 13727 89
all 13728
imp 13729 89
= 13646 13725
imp 13731 89
all 13732
imp 13733 89
+ 13661 593
= 13664 13735
imp 13736 89
all 13737
imp 13738 89
+ 13735 1
= 13740 5
imp 13741 89
all 13742
imp 13743 89
imp 13744 13678
imp 13739 13745
+ 598 313
spec 13695 13747 13697
spec 13746 13722 13748
= 13696 13747
= 13645 1
imp 13751 13678
spec 125 13696 2018
spec 13752 13747 13753
= 1 13725
addS 598 127
law 13756
refl 13747
law 13758
subst 13755 13747 13696 13757 13759
mp 13750 13754 13760
mp 13734 13749 13761
= 7909 7908
imp 13763 89
all 13764
imp 13765 89
+ 13661 1
= 13767 13661
imp 13768 89
all 13769
imp 13770 89
+ 13661 5
= 13740 13772
imp 13773 89
all 13774
imp 13775 89
imp 2117 13776
imp 13771 13777
+ 13681 1
= 13779 13681
imp 13780 89
all 13781
imp 13782 89
+ 13681 17
+ 13784 1
+ 13681 5
= 13785 13786
imp 13787 89
all 13788
imp 13789 89
imp 123 13790
imp 13783 13791
all 13792
* 3046 394
+ 13794 1
= 13795 127
imp 13796 89
all 13797
imp 13798 89
+ 13794 17
+ 13800 1
= 13801 150
imp 13802 89
all 13803
imp 13804 89
imp 123 13805
imp 13799 13806
all 13807
all 13808
spec 159 598 2018
spec 13809 598 13810
spec 13793 313 13811
spec 13778 591 13812
spec 107 598 2018
mp 13766 13813 13814
mp 597 13815 2018
mp 13730 13762 13816
mp 13709 13724 13817
+ 12317 1
= 13819 13478
imp 13820 89
all 13821
imp 13822 89
= 13701 12317
imp 13824 89
all 13825
imp 13826 89
= 13715 7921
imp 13828 89
all 13829
imp 13830 89
= 7922 5
imp 13832 89
all 13833
imp 13834 89
imp 13835 13719
imp 13831 13836
+ 13681 2974
+ 13838 1
= 13839 17
imp 13840 89
all 13841
imp 13842 89
= 13839 5
imp 13844 89
all 13845
imp 13846 89
imp 123 13847
imp 13843 13848
all 13849
spec 140 13722 2018
spec 13850 601 13851
spec 13837 602 13852
* 593 183
+ 13854 1
= 13855 12317
imp 13856 89
all 13857
imp 13858 89
= 13701 13854
imp 13860 89
all 13861
imp 13862 89
* 2898 313
= 13715 13864
imp 13865 89
all 13866
imp 13867 89
+ 13864 1
= 13869 5
imp 13870 89
all 13871
imp 13872 89
imp 13873 13719
imp 13868 13874
* 591 6
spec 13850 13876 13851
spec 13875 601 13877
= 13722 13876
= 13700 1
imp 13880 13719
spec 125 13722 2018
spec 13881 13876 13882
= 1 13854
mulS 591 5
law 13885
refl 13876
law 13887
subst 13884 13876 13722 13886 13888
mp 13879 13883 13889
mp 13863 13878 13890
= 2109 593
imp 13892 89
all 13893
imp 13894 89
= 2899 2898
imp 13896 89
all 13897
imp 13898 89
= 13869 12433
imp 13900 89
all 13901
imp 13902 89
imp 3534 13903
imp 13899 13904
= 2975 2974
imp 13906 89
all 13907
imp 13908 89
= 9155 12620
imp 13910 89
all 13911
imp 13912 89
imp 123 13913
imp 13909 13914
all 13915
= 3047 127
imp 13917 89
all 13918
imp 13919 89
* 3046 17
+ 13921 1
= 13922 163
imp 13923 89
all 13924
imp 13925 89
imp 123 13926
imp 13920 13927
all 13928
all 13929
spec 172 591 2018
spec 13930 591 13931
spec 13916 6 13932
spec 13905 1 13933
spec 107 591 2018
mp 13895 13934 13935
mp 201 13936 2018
mp 13859 13891 13937
mp 13827 13853 13938
= 602 602
spec 13821 17 2018
mp 13940 13941 13585
intro 13942
mp 13823 13939 13943
mp 13705 13818 13944
mp 13660 13699 13945
= 602 599
= 13478 1
imp 13948 13674
spec 125 602 2018
spec 13949 599 13950
= 1 13468
refl 599
law 13953
subst 13952 599 394 2018 13954
subst 13948 394 599 13955 2018
mp 13947 13951 13956
mp 13656 13946 13957
mp 13650 13651 13958
intro 13959
mp 201 13960 9912
intro 13961
dne 13962
intro 13963
intro 13964
intro 13965
gen 13966
gen 13967
gen 13968
gen 13969
gen 13970
gen 13971
mp 612 13644 13972
intro 13973
mp 219 8487 7094
imp 768 136
spec 125 5 2018
spec 13976 1 13977
subst 1205 1 5 2018 2078
mp 119 13978 13979
mp 123 2018 13980
intro 13981
mp 1321 13975 13982
intro 13983
gen 13984
gen 13985
mp 590 13974 13986
intro 13987
+ 5 347
= 13989 142
spec 4663 347 2018
* 5 458
+ 17 13992
= 13993 1
spec 5096 347 5097
subst 13994 348 142 13434 13995
mp 13990 13991 13996
intro 13997
mp 4665 2018 13998
intro 13999
gen 14000
mp 351 13429 14001
intro 14002
dne 14003
intro 14004
gen 14005
gen 14006
gen 14007
gen 14008
mp 587 13988 14009
intro 14010
* 1913 1
* 10784 17
s 14013
= 14012 14014
imp 14015 89
all 14016
imp 14017 89
imp 786 14018
all 14019
imp 14020 89
all 14021
imp 219 398
imp 259 14023
all 14024
* 2612 1
* 878 17
s 14027
= 14026 14028
imp 14029 89
all 14030
imp 14031 89
imp 453 14032
all 14033
imp 14034 89
all 14035
imp 14036 89
imp 14025 14037
imp 389 14038
spec 472 17 2018
spec 14039 5 14040
mp 523 14041 2018
mp 530 14042 2018
+ 10789 127
= 5 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 13308 14049
imp 14050 89
imp 729 12568
imp 713 14052
all 14053
all 14054
imp 14055 89
imp 14051 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
s 13431
* 457 394
+ 14063 17
* 14062 14064
+ 394 14065
= 14066 492
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 490 14071
imp 14072 89
* 10816 127
s 14074
* 10815 549
+ 14076 142
* 14075 14077
+ 549 14078
= 14079 551
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 548 14084
imp 14085 89
imp 558 14086
imp 541 14087
all 14088
all 14089
imp 14090 89
imp 14073 14091
imp 14092 89
s 338
* 332 142
+ 14095 5
* 14094 14096
+ 142 14097
spec 14059 14098 2018
= 25 457
imp 14100 89
all 14101
imp 14102 89
spec 8017 332 8018
= 143 457
imp 14105 89
all 14106
imp 14107 89
imp 3091 136
imp 12082 14109
= 143 17
imp 14111 89
all 14112
imp 14113 89
imp 123 665
imp 14114 14115
all 14116
spec 140 5 2018
spec 14117 127 14118
spec 14110 332 14119
mp 4583 14120 2018
+ 862 1
= 14122 457
imp 14123 89
all 14124
imp 14125 89
= 143 862
imp 14127 89
all 14128
imp 14129 89
= 3083 1014
imp 14131 89
all 14132
imp 14133 89
+ 1014 1
= 14135 5
imp 14136 89
all 14137
imp 14138 89
imp 14139 3091
imp 14134 14140
spec 3105 2124 3106
spec 14141 332 14142
= 127 2124
spec 6964 2124 6965
= 1 862
spec 56 127 2018
refl 2124
law 14148
subst 14146 2124 127 14147 14149
mp 14144 14145 14150
mp 14130 14143 14151
= 14135 598
imp 14153 89
all 14154
imp 14155 89
imp 3091 14156
imp 12044 14157
= 246 593
imp 14159 89
all 14160
imp 14161 89
+ 2146 1
= 14163 12317
imp 14164 89
all 14165
imp 14166 89
imp 123 14167
imp 14162 14168
all 14169
= 14163 163
imp 14171 89
all 14172
imp 14173 89
imp 123 14174
imp 523 14175
all 14176
all 14177
spec 172 51 2018
spec 14178 183 14179
spec 14170 127 14180
spec 14158 127 14181
spec 250 17 2018
mp 12040 14182 14183
spec 107 127 2018
mp 8264 14184 14185
mp 14126 14152 14186
mp 14108 14121 14187
mp 14103 14104 14188
mp 490 2018 14189
* 1 14096
+ 14191 142
* 14192 333
+ 14193 5
= 14098 14194
spec 14068 14192 2018
s 500
* 14197 14064
+ 394 14198
* 1 14064
+ 14200 394
* 14201 458
+ 14202 17
= 14199 14203
s 13309
* 10783 542
+ 14206 5
* 14205 14207
+ 542 14208
* 1 14207
+ 14210 542
* 14211 10784
+ 14212 5
= 14209 14213
all 14214
s 13328
* 10815 17
+ 14217 5
* 14216 14218
+ 17 14219
* 1 14218
+ 14221 17
* 14222 10816
+ 14223 5
= 14220 14224
all 14225
all 14226
spec 485 332 2018
spec 14227 142 14228
spec 14215 5 14229
spec 14204 1 14230
mp 14195 14196 14231
intro 14232
mp 14070 14190 14233
intro 14234
mp 14073 2018 14235
= 13371 14078
imp 14237 89
all 14238
imp 14239 89
= 720 12939
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 12938 14245
imp 14246 89
* 914 1
= 14248 5
imp 14249 89
all 14250
imp 14251 89
+ 720 5
= 14253 12939
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 12938 14258
imp 14259 89
imp 14252 14260
imp 14247 14261
+ 14206 127
* 14014 14263
= 184 2922
imp 14265 89
all 14266
imp 14267 89
+ 2927 17
= 896 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 14268 14274
imp 14275 89
* 2922 1
= 14277 5
imp 14278 89
all 14279
imp 14280 89
+ 896 5
= 14282 14269
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14268 14287
imp 14288 89
imp 14281 14289
imp 14276 14290
all 14291
* 898 1
= 14293 5
imp 14294 89
all 14295
imp 14296 89
+ 903 5
= 14298 905
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 902 14303
imp 14304 89
imp 14297 14305
imp 912 14306
all 14307
all 14308
+ 949 5
= 14310 492
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 490 14315
imp 14316 89
imp 504 14317
imp 10905 14318
all 14319
all 14320
all 14321
spec 518 542 2018
spec 14322 394 14323
spec 14309 5 14324
spec 14292 1 14325
spec 14262 14264 14326
mp 558 14327 2018
= 13371 14075
imp 14329 89
all 14330
imp 14331 89
* 2898 549
s 14333
* 14334 142
s 14335
= 14248 14336
imp 14337 89
all 14338
imp 14339 89
* 14336 5
= 14248 14341
imp 14342 89
all 14343
imp 14344 89
imp 14340 14345
= 14277 17
imp 14347 89
all 14348
imp 14349 89
= 14277 69
imp 14351 89
all 14352
imp 14353 89
imp 14350 14354
all 14355
spec 279 1913 2018
spec 14356 14014 14357
spec 14346 14263 14358
* 2571 1
= 14360 14336
imp 14361 89
all 14362
imp 14363 89
imp 2387 14364
spec 14365 5 2018
mp 541 14366 2018
mp 14332 14359 14367
mp 14240 14328 14368
intro 14369
intro 14370
gen 14371
gen 14372
mp 14090 14236 14373
intro 14374
mp 14093 14099 14375
intro 14376
mp 14061 2018 14377
intro 14378
gen 14379
mp 14022 14043 14380
intro 14381
dne 14382
intro 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
mp 582 14011 14390
intro 14391
mp 490 2018 2018
intro 14393
intro 14394
mp 498 2018 14395
intro 14396
dne 14397
mp 490 2018 14398
mp 496 2018 2018
intro 14400
intro 14401
mp 498 2018 14402
intro 14403
dne 14404
+ 542 17
= 14406 14044
imp 14407 89
all 14408
imp 14409 89
= 13309 17
imp 14411 89
all 14412
+ 549 127
+ 10821 142
= 14414 14415
imp 14416 89
all 14417
imp 14418 89
* 8 10784
+ 14420 127
= 14406 14421
spec 14417 8 2018
* 18 10816
+ 14424 142
= 2159 14425
* 5 10784
+ 14427 127
refl 542
law 14429
subst 3146 542 14428 2018 14430
* 17 10816
+ 14432 142
+ 14433 1
= 14434 14425
* 10816 5
= 1 14436
refl 13309
law 14438
subst 14437 13309 17 2018 14439
subst 1501 17 13309 14440 2503
+ 14433 14436
= 14442 1
* 1 4132
* 5 4132
* 5 394
+ 14446 127
+ 14445 14447
+ 5 14448
+ 4368 14449
+ 14444 14450
+ 1 14451
= 1 14425
= 14425 1
+ 14445 14446
+ 5 14455
+ 4368 14456
+ 14444 14457
+ 1 14458
+ 14459 127
* 5 4198
* 17 4198
+ 14462 5954
+ 17 14463
+ 6096 14464
+ 14461 14465
+ 5 14466
+ 14467 142
= 14468 1
+ 14458 127
+ 1 14470
+ 14466 142
+ 5 14472
= 14473 8
= 14472 1
+ 14457 127
+ 14444 14476
+ 14465 142
+ 14461 14478
+ 14461 1
= 14479 14480
= 14478 1
+ 14456 127
+ 4368 14483
+ 14464 142
+ 6096 14485
+ 6096 1
= 14486 14487
= 14485 1
+ 14455 127
+ 5 14490
+ 14463 142
+ 17 14492
= 14493 25
+ 14463 1
+ 5954 1
+ 14462 14496
= 14495 14497
* 542 549
* 127 14499
+ 14500 5
+ 14501 1
+ 14500 8
= 14502 14503
all 14504
spec 23 14445 2018
spec 14505 14446 14506
spec 14498 127 14507
refl 14491
law 14509
subst 14494 14490 14448 14508 14510
+ 14464 1
+ 17 14495
= 14512 14513
spec 9700 14455 9701
spec 14514 127 14515
subst 14489 14491 14449 14511 14516
refl 14484
law 14518
subst 14488 14483 14449 14517 14519
+ 14465 1
+ 6096 14512
= 14521 14522
+ 6098 5
+ 14524 1
+ 6098 8
= 14525 14526
all 14527
spec 23 4368 2018
spec 14528 14456 14529
spec 14523 127 14530
subst 14482 14484 14450 14520 14531
refl 14477
law 14533
subst 14481 14476 14450 14532 14534
+ 14466 1
+ 14461 14521
= 14536 14537
* 17 14499
+ 14539 5
+ 14540 1
+ 14539 8
= 14541 14542
all 14543
spec 23 14444 2018
spec 14544 14457 14545
spec 14538 127 14546
subst 14475 14477 14451 14535 14547
refl 14471
law 14549
subst 14474 14470 14451 14548 14550
+ 14467 1
+ 5 14536
= 14552 14553
spec 23 1 2018
spec 22 14458 14555
spec 14554 127 14556
subst 14469 14471 14452 14551 14557
= 14425 5962
= 14424 1
+ 4132 394
+ 51 14561
* 13 14562
+ 4198 542
+ 51 14564
* 6793 14565
= 14566 1
+ 14444 4368
+ 1 14568
+ 14569 14456
+ 14461 6096
+ 5 14571
+ 14572 14464
= 14573 1
+ 14568 14456
+ 1 14575
+ 14571 14464
+ 5 14577
= 14578 8
+ 14571 1
+ 14461 14487
= 14580 14581
spec 14544 4368 14545
spec 14582 14456 14583
refl 14576
law 14585
subst 14579 14575 14458 14584 14586
+ 14572 1
+ 5 14580
= 14588 14589
spec 22 14568 14555
spec 14590 14456 14591
subst 14574 14576 14459 14587 14592
* 1 14562
* 5 14562
+ 14594 14595
* 5 14565
* 17 14565
+ 14597 14598
= 14599 1
+ 14569 14595
+ 14572 14598
= 14602 14588
= 14598 1
* 5 14561
+ 9382 14605
* 17 14564
+ 3898 14607
= 14608 1
+ 5 14605
+ 17 14607
= 14611 25
+ 4198 1
* 17 14613
+ 14462 70
= 14614 14615
* 127 8
+ 163 268
= 14617 14618
all 14619
spec 74 5 2018
spec 14620 4132 14621
spec 14616 394 14622
refl 14610
law 14624
subst 14612 14605 14455 14623 14625
+ 1 14607
= 14608 14627
refl 14606
law 14629
subst 14628 9382 5 8082 14630
subst 14609 14610 14456 14626 14631
* 17 246
+ 3898 70
= 14633 14634
spec 14620 51 14621
spec 14635 14561 14636
subst 14604 14606 14456 14632 14637
refl 14601
law 14639
subst 14603 14595 14456 14638 14640
+ 1 14598
= 14599 14642
= 14597 1
* 1 14561
+ 52 14645
* 5 14564
+ 9382 14647
= 14648 1
+ 1 14645
+ 5 14647
= 14651 8
* 5 14613
+ 14461 59
= 14653 14654
spec 73 4132 9393
spec 14655 394 14656
refl 14650
law 14658
subst 14652 14645 14568 14657 14659
+ 1 14647
= 14648 14661
refl 14646
law 14663
subst 14662 52 1 9386 14664
subst 14649 14650 14569 14660 14665
spec 9392 14561 9394
subst 14644 14646 14569 14666 14667
refl 14596
law 14669
subst 14643 14594 14569 14668 14670
subst 14600 14601 14570 14641 14671
* 6793 1
+ 59 70
= 14673 14674
spec 80 1 2018
spec 79 5 14676
spec 14675 14562 14677
subst 14567 14596 14570 14672 14678
subst 14567 14570 14459 14593 14679
* 13 10784
* 6793 10816
= 14682 14673
= 10816 1
+ 14561 51
+ 14564 51
= 14686 1
+ 51 394
+ 4132 14688
+ 4198 246
+ 51 14613
= 14690 14691
+ 14499 8
+ 14499 1
+ 5 14694
= 14693 14695
all 14696
spec 34 4132 2018
spec 14697 51 14698
spec 14692 394 14699
+ 394 51
+ 4132 14701
+ 542 51
+ 4198 14703
= 14704 14613
spec 6449 51 6450
refl 14702
law 14707
subst 14705 14701 14688 14706 14708
+ 14564 1
+ 4198 3094
= 14710 14711
+ 14499 5
+ 14713 1
= 14714 14693
all 14715
spec 23 4132 2018
spec 14716 394 14717
spec 14712 51 14718
subst 14687 14702 14689 14709 14719
subst 14687 14689 14562 14700 14720
s 14561
= 1 14686
+ 14561 0
s 14724
+ 14564 0
s 14726
= 14727 208
add0 14561
law 14729
refl 14725
law 14731
subst 14728 14724 14561 14730 14732
addS 14561 0
law 14734
subst 14687 14725 14722 14733 14735
refl 14685
law 14737
subst 14723 14685 14722 14736 14738
= 10816 208
= 10815 1
* 9062 394
* 14688 542
= 14743 1
+ 394 4132
spec 6449 4132 6450
+ 1014 4132
+ 847 4198
+ 1 4198
= 14748 14749
spec 56 394 2018
refl 14747
law 14752
subst 14750 1014 394 14751 14753
* 14688 1
+ 55 1588
= 14755 14756
spec 9088 142 9089
spec 14757 394 14758
subst 14744 14747 14745 14754 14759
subst 14744 14745 14561 14746 14760
= 10815 5981
= 593 1
spec 6088 51 6089
= 1 14701
= 14701 1
+ 394 0
s 14767
= 14768 208
add0 142
law 14770
refl 9100
law 14772
subst 14769 9099 142 14771 14773
addS 142 0
law 14775
subst 14766 9100 591 14774 14776
refl 9096
law 14778
subst 14765 9096 591 14777 14779
subst 14763 9096 9062 14764 14780
refl 10783
law 14782
subst 14762 591 9062 14781 14783
subst 14741 14742 14561 14761 14784
refl 10784
law 14786
subst 14740 10783 14561 14785 14787
subst 14684 14722 14685 14739 14788
subst 14684 14685 14562 14721 14789
refl 14681
law 14791
subst 14683 10784 14562 14790 14792
= 14424 10821
refl 14420
law 14795
subst 14794 8 13 6815 14796
subst 14560 14681 14563 14793 14797
subst 14560 14563 14459 14680 14798
refl 14421
law 14800
subst 14559 14420 14459 14799 14801
subst 14454 14460 14452 14558 14802
subst 14453 14421 14452 14803 14801
+ 14449 14569
+ 5954 142
+ 14462 14806
+ 17 14807
+ 14808 14572
= 14809 1
+ 4368 14448
+ 14444 14811
+ 1 14812
+ 5 14813
+ 6096 14807
+ 14461 14815
+ 5 14816
+ 17 14817
= 14818 1
+ 5 14812
+ 1 14820
+ 17 14816
+ 5 14822
= 14823 8
= 14822 1
+ 5 14811
+ 14444 14826
+ 17 14815
+ 14461 14828
= 14829 14480
+ 17 14487
+ 6096 25
= 14831 14832
spec 9685 4368 9686
spec 14833 14448 14834
refl 14827
law 14836
subst 14830 14826 14450 14835 14837
+ 17 14480
+ 14461 25
= 14839 14840
spec 9685 14444 9686
spec 14841 14811 14842
subst 14825 14827 14451 14838 14843
refl 14821
law 14845
subst 14824 14820 14451 14844 14846
spec 9685 1 9686
spec 32 14812 14848
subst 14819 14821 14452 14847 14849
+ 14448 14569
+ 5 14851
+ 14807 14572
+ 17 14853
= 14854 25
= 14853 1
+ 4368 14447
+ 14444 14857
+ 1 14858
+ 14445 14859
+ 6096 14806
+ 14461 14861
+ 5 14862
+ 14462 14863
= 14864 1
+ 14445 14858
+ 1 14866
+ 14462 14862
+ 5 14868
= 14869 8
= 14868 1
+ 14445 14857
+ 14444 14872
+ 14462 14861
+ 14461 14874
= 14875 14480
+ 14462 14487
+ 14462 1
+ 6096 14878
= 14877 14879
+ 14500 1
+ 5 14881
= 14503 14882
all 14883
spec 34 14445 2018
spec 14884 4368 14885
spec 14880 14447 14886
refl 14873
law 14888
subst 14876 14872 14811 14887 14889
+ 14462 14480
+ 14461 14878
= 14891 14892
spec 14884 14444 14885
spec 14893 14857 14894
subst 14871 14873 14812 14890 14895
refl 14867
law 14897
subst 14870 14866 14812 14896 14898
+ 14462 8
+ 5 14878
= 14900 14901
spec 14884 1 14885
spec 14902 14858 14903
subst 14865 14867 14813 14899 14904
+ 14447 14569
+ 14445 14906
+ 14806 14572
+ 14462 14908
= 14909 14878
= 14908 1
+ 4368 127
+ 14444 14912
+ 1 14913
+ 14446 14914
+ 6096 142
+ 14461 14916
+ 5 14917
+ 5954 14918
= 14919 1
+ 14446 14913
+ 1 14921
+ 5954 14917
+ 5 14923
= 14924 8
= 14923 1
+ 14446 14912
+ 14444 14927
+ 5954 14916
+ 14461 14929
= 14930 14480
+ 5954 14487
+ 6096 14496
= 14932 14933
+ 6024 8
+ 6024 1
+ 5 14936
= 14935 14937
all 14938
spec 34 14446 2018
spec 14939 4368 14940
spec 14934 127 14941
refl 14928
law 14943
subst 14931 14927 14857 14942 14944
+ 5954 14480
+ 14461 14496
= 14946 14947
spec 14939 14444 14940
spec 14948 14912 14949
subst 14926 14928 14858 14945 14950
refl 14922
law 14952
subst 14925 14921 14858 14951 14953
+ 5954 8
+ 5 14496
= 14955 14956
spec 14939 1 14940
spec 14957 14913 14958
subst 14920 14922 14859 14954 14959
+ 127 14569
+ 14446 14961
+ 142 14572
+ 5954 14963
= 14964 14496
= 14963 1
+ 127 14568
+ 1 14967
+ 142 14571
+ 5 14969
= 14970 8
= 14969 1
+ 127 4368
+ 14444 14973
+ 142 6096
+ 14461 14975
= 14976 14480
spec 5963 4368 5964
refl 14974
law 14979
subst 14977 14973 14912 14978 14980
+ 142 14480
+ 14461 143
= 14982 14983
+ 394 8
+ 5 3083
= 14985 14986
all 14987
spec 34 127 2018
spec 14988 14444 14989
spec 14984 4368 14990
subst 14972 14974 14913 14981 14991
refl 14968
law 14993
subst 14971 14967 14913 14992 14994
+ 142 8
+ 5 143
= 14996 14997
spec 14988 1 14989
spec 14998 14568 14999
subst 14966 14968 14914 14995 15000
refl 14962
law 15002
subst 14965 14961 14914 15001 15003
+ 14806 1
+ 5954 143
= 15005 15006
+ 6024 5
+ 15008 1
= 15009 14935
all 15010
spec 23 14446 2018
spec 15011 127 15012
spec 15007 14569 15013
subst 14911 14962 14915 15004 15014
subst 14911 14915 14859 14960 15015
refl 14907
law 15017
subst 14910 14906 14859 15016 15018
+ 14807 1
+ 14462 15005
= 15020 15021
spec 14505 14447 14506
spec 15022 14569 15023
subst 14856 14907 14860 15019 15024
subst 14856 14860 14813 14905 15025
refl 14852
law 15027
subst 14855 14851 14813 15026 15028
+ 14808 1
+ 17 15020
= 15030 15031
spec 9700 14448 9701
spec 15032 14569 15033
subst 14810 14852 14814 15029 15034
subst 14810 14814 14452 14850 15035
+ 14449 13309
+ 14808 14436
= 15038 15030
= 14436 1
* 14562 1
* 14565 5
= 15042 1
* 14561 1
+ 55 15044
* 14564 5
+ 8732 15046
= 15047 1
+ 1 15044
+ 5 15046
= 15050 8
= 15046 1
+ 4417 1588
* 4198 5
+ 15054 4211
= 15055 1
+ 14444 1588
+ 14461 4211
= 15058 14480
= 2997 5981
spec 66 394 2018
spec 15060 1 15061
refl 15057
law 15063
subst 15059 1588 4368 15062 15064
= 15055 7114
= 15054 1
* 142 4368
* 394 6096
= 15069 1
* 2525 394
* 14446 1
* 5 1588
= 15072 15073
spec 85 142 4486
spec 15074 394 15075
* 1620 394
* 1586 542
= 15078 5981
spec 4369 1 4370
refl 15077
law 15081
subst 15079 1620 2525 15080 15082
= 1 15078
spec 9938 1 9939
spec 4402 394 15085
subst 15084 15077 15068 15086 15082
subst 15070 15077 15071 15083 15087
subst 15070 15071 14444 15076 15088
* 394 4211
= 15090 1588
refl 4418
law 15092
subst 15091 1588 4368 15062 15093
* 4198 1
* 394 2997
= 15095 15096
spec 9938 394 9939
spec 15097 1 15098
subst 15067 4418 15068 15094 15099
subst 15067 15068 14444 15089 15100
refl 15053
law 15102
subst 15066 4417 14444 15101 15103
subst 15056 15057 14568 15065 15104
* 14564 1
+ 15095 2997
= 15106 15107
* 14713 1
* 14499 1
+ 15110 59
= 15109 15111
all 15112
spec 80 4132 2018
spec 15113 394 15114
spec 15108 1 15115
subst 15052 15053 14568 15105 15116
refl 15049
law 15118
subst 15051 15044 14568 15117 15119
+ 1 15046
= 15047 15121
refl 15045
law 15123
subst 15122 55 1 8785 15124
subst 15048 15049 14569 15120 15125
* 14565 1
+ 55 15106
= 15127 15128
spec 9088 14561 9089
spec 15129 1 15130
subst 15043 15045 14569 15126 15131
= 14436 64
subst 15133 10784 14562 14790 14439
subst 15040 15041 14569 15132 15134
refl 15037
law 15136
subst 15039 13309 14569 15135 15137
+ 1 14436
= 14442 15139
= 14433 1
= 14433 5962
= 14432 1
= 14432 70
refl 14427
law 15145
subst 15144 10784 14562 14790 15146
subst 15143 14595 14456 14638 15147
refl 14428
law 15149
subst 15142 14427 14456 15148 15150
subst 15141 14483 14449 14517 15151
+ 14428 13309
refl 15153
law 15154
subst 15140 14428 14449 15152 15155
subst 14443 15037 14805 15138 15156
subst 14443 14805 14452 15036 15157
subst 14443 14452 14421 14804 15158
subst 14435 13309 17 14441 15159
subst 14426 14428 542 14431 15160
mp 14422 14423 15161
intro 15162
mp 14419 2018 15163
intro 15164
gen 15165
mp 14413 2018 15166
intro 15167
dne 15168
mp 14410 2018 15169
intro 15170
gen 15171
mp 495 14405 15172
intro 15173
dne 15174
mp 509 14399 15175
intro 15176
intro 15177
intro 15178
gen 15179
gen 15180
gen 15181
gen 15182
gen 15183
mp 519 14392 15184
intro 15185
* 696 752
+ 127 15187
= 15188 1
* 1 2523
* 17 8099
* 1 15191
+ 17 929
+ 5 15193
+ 15192 15194
+ 4470 15195
+ 15190 15196
+ 64 15197
* 5 752
+ 15199 127
* 15200 591
+ 15201 17
= 1 15202
= 15202 1
+ 15192 15193
+ 4470 15205
+ 15190 15206
+ 64 15207
+ 15208 5
* 5 945
* 127 8145
* 5 15211
+ 127 2521
+ 15212 15213
+ 4373 15214
+ 15210 15215
+ 1069 15216
+ 15217 17
= 15218 1
+ 15207 5
+ 64 15220
+ 15216 17
+ 1069 15222
+ 1069 1
= 15223 15224
= 15222 1
+ 15206 5
+ 15190 15227
+ 15215 17
+ 15210 15229
+ 15210 1
= 15230 15231
= 15229 1
+ 15205 5
+ 4470 15234
+ 15214 17
+ 4373 15236
+ 4373 1
= 15237 15238
= 15236 1
+ 15193 5
+ 15192 15241
+ 15213 17
+ 15212 15243
+ 15212 1
= 15244 15245
= 15243 1
+ 5 929
+ 17 15248
+ 127 25
+ 17 128
= 15250 15251
all 14998
spec 34 17 2018
spec 15253 5 15254
spec 15252 929 15255
+ 929 5
+ 17 15257
+ 2521 17
+ 127 15259
= 15260 128
+ 2521 1
+ 1 2521
= 15262 15263
spec 15 929 2018
spec 15264 5 15265
refl 15258
law 15267
subst 15261 15257 15248 15266 15268
+ 15213 1
+ 127 15262
= 15270 15271
= 6854 14996
all 15273
spec 23 17 2018
spec 15274 929 15275
spec 15272 5 15276
subst 15247 15258 15249 15269 15277
subst 15247 15249 15194 15256 15278
refl 15242
law 15280
subst 15246 15241 15194 15279 15281
+ 15214 1
+ 15212 15270
= 15283 15284
* 142 8245
* 17 15286
+ 15287 5
+ 15288 1
+ 15287 8
= 15289 15290
all 15291
spec 23 15192 2018
spec 15292 15193 15293
spec 15285 5 15294
subst 15240 15242 15195 15282 15295
refl 15235
law 15297
subst 15239 15234 15195 15296 15298
+ 15215 1
+ 4373 15283
= 15300 15301
* 17 4132
+ 15303 5
+ 15304 1
+ 15303 8
= 15305 15306
all 15307
spec 23 4470 2018
spec 15308 15205 15309
spec 15302 5 15310
subst 15233 15235 15196 15299 15311
refl 15228
law 15313
subst 15232 15227 15196 15312 15314
+ 15216 1
+ 15210 15300
= 15316 15317
* 17 4048
+ 15319 5
+ 15320 1
+ 15319 8
= 15321 15322
all 15323
spec 23 15190 2018
spec 15324 15206 15325
spec 15318 5 15326
subst 15226 15228 15197 15315 15327
refl 15221
law 15329
subst 15225 15220 15197 15328 15330
+ 15217 1
+ 1069 15316
= 15332 15333
+ 15257 1
+ 929 8
= 15335 15336
all 15337
spec 23 64 2018
spec 15338 15207 15339
spec 15334 5 15340
subst 15219 15221 15198 15331 15341
= 15202 42
= 15201 1
+ 4470 17
+ 64 15345
* 15346 9060
+ 4373 127
+ 1069 15348
* 15349 9062
= 15350 1
+ 64 15190
+ 15352 15206
+ 1069 15210
+ 15354 1
+ 1069 15231
= 15355 15356
spec 15338 15190 15339
spec 15357 15206 15358
* 64 9060
* 15345 9060
+ 15360 15361
* 1069 9062
* 15348 9062
+ 15363 15364
= 15365 1
+ 15352 15361
+ 15354 15364
= 15368 15355
= 15364 1
+ 4470 15192
+ 15371 15193
+ 4373 15212
+ 15373 1
+ 4373 15245
= 15374 15375
spec 15308 15192 15309
spec 15376 15193 15377
* 4470 9060
* 17 9060
+ 15379 15380
* 4373 9062
* 127 9062
+ 15382 15383
= 15384 1
+ 15371 15380
+ 15373 15383
= 15387 15374
= 15383 1
+ 3898 929
* 127 51
+ 15391 2521
= 15392 15263
refl 15390
law 15394
subst 15393 3898 17 3899 15395
* 127 246
+ 15391 268
= 15397 15398
* 142 8
+ 761 1620
= 15400 15401
all 15402
spec 74 17 2018
spec 15403 51 15404
spec 15399 127 15405
subst 15389 15390 15193 15396 15406
refl 15386
law 15408
subst 15388 15380 15193 15407 15409
+ 1 15383
= 15384 15411
= 15382 1
* 4470 51
* 4470 127
+ 15414 15415
* 4373 51
* 4373 142
+ 15417 15418
= 15419 1
+ 4470 15415
+ 4373 15418
= 15422 15238
= 15418 1
* 929 127
* 1 15425
* 2521 142
* 5 15427
= 15428 59
spec 4538 127 4539
refl 15426
law 15431
subst 15429 15425 15191 15430 15432
* 4373 1
* 5 4536
= 15434 15435
spec 85 929 4486
spec 15436 127 15437
subst 15424 15426 15192 15433 15438
refl 15421
law 15440
subst 15423 15415 15192 15439 15441
+ 1 15418
= 15419 15443
spec 53 4470 2018
refl 15416
law 15446
subst 15444 15414 4470 15445 15447
subst 15420 15421 15371 15442 15448
* 4373 246
+ 15417 15434
= 15450 15451
* 15303 8
* 15303 5
* 15303 1
+ 15454 15455
= 15453 15456
all 15457
spec 74 4470 2018
spec 15458 51 15459
spec 15452 127 15460
subst 15413 15416 15371 15449 15461
refl 15381
law 15463
subst 15412 15379 15371 15462 15464
subst 15385 15386 15372 15410 15465
* 15348 1
+ 15434 268
= 15467 15468
* 15304 1
+ 15455 59
= 15470 15471
all 15472
spec 80 4470 2018
spec 15473 17 15474
spec 15469 9060 15475
subst 15370 15381 15372 15466 15476
subst 15370 15372 15206 15378 15477
refl 15367
law 15479
subst 15369 15361 15206 15478 15480
+ 1 15364
= 15365 15482
= 15363 1
* 64 51
* 64 127
+ 15485 15486
* 1069 51
* 1069 142
+ 15488 15489
= 15490 1
+ 64 15486
+ 1069 15489
= 15493 15224
* 1069 1
* 5 70
= 15495 15496
spec 85 5 4486
spec 15497 127 15498
refl 15492
law 15500
subst 15494 15486 15190 15499 15501
+ 1 15489
= 15490 15503
spec 53 64 2018
refl 15487
law 15506
subst 15504 15485 64 15505 15507
subst 15491 15492 15352 15502 15508
* 1069 246
+ 15488 15495
= 15510 15511
* 929 8
* 929 5
+ 15514 4508
= 15513 15515
all 15516
spec 74 64 2018
spec 15517 51 15518
spec 15512 127 15519
subst 15484 15487 15352 15509 15520
refl 15362
law 15522
subst 15483 15360 15352 15521 15523
subst 15366 15367 15353 15481 15524
* 15349 1
+ 15495 15467
= 15526 15527
* 15257 1
+ 4508 59
= 15529 15530
all 15531
spec 80 64 2018
spec 15532 15345 15533
spec 15528 9060 15534
subst 15351 15362 15353 15525 15535
subst 15351 15353 15208 15359 15536
* 15346 313
* 15349 591
= 15539 15526
refl 15538
law 15541
subst 15540 313 9060 9111 15542
* 1 591
= 15201 15544
= 15200 1
+ 64 4470
+ 15547 17
+ 1069 4373
+ 15549 1
+ 1069 15238
= 15550 15551
spec 15338 4470 15339
spec 15552 17 15553
= 15200 2159
= 15199 1
* 1 15248
* 5 25
+ 1069 59
= 15558 15559
spec 73 5 9393
spec 15560 929 15561
= 15199 59
= 752 1
= 752 42
refl 475
law 15566
subst 15565 378 929 2531 15567
subst 15564 15257 15248 15266 15568
refl 478
law 15570
subst 15563 475 15248 15569 15571
subst 15556 15557 15547 15562 15572
refl 479
law 15574
subst 15555 478 15547 15573 15575
subst 15546 15548 15346 15554 15576
refl 480
law 15578
subst 15545 479 15346 15577 15579
subst 15344 15538 15347 15543 15580
subst 15344 15347 15208 15537 15581
refl 481
law 15583
subst 15343 480 15208 15582 15584
subst 15204 15209 15198 15342 15585
subst 15203 481 15198 15586 15584
+ 15192 15248
+ 4470 15588
+ 15190 15589
+ 64 15590
+ 17 15591
+ 17 2521
+ 15212 15593
+ 4373 15594
+ 15210 15595
+ 1069 15596
+ 127 15597
= 15598 1
+ 17 15590
+ 64 15600
+ 127 15596
+ 1069 15602
= 15603 15224
= 15602 1
+ 17 15589
+ 15190 15606
+ 127 15595
+ 15210 15608
= 15609 15231
= 15608 1
+ 17 15588
+ 4470 15612
+ 127 15594
+ 4373 15614
= 15615 15238
= 15614 1
+ 15192 15249
+ 127 15593
+ 15212 15619
= 15620 15245
refl 15618
law 15622
subst 15621 15249 15194 15256 15623
+ 127 15245
+ 15212 128
= 15625 15626
spec 15253 15192 15254
spec 15627 15248 15628
subst 15617 15618 15195 15624 15629
refl 15613
law 15631
subst 15616 15612 15195 15630 15632
+ 127 15238
+ 4373 128
= 15634 15635
spec 15253 4470 15254
spec 15636 15588 15637
subst 15611 15613 15196 15633 15638
refl 15607
law 15640
subst 15610 15606 15196 15639 15641
+ 127 15231
+ 15210 128
= 15643 15644
spec 15253 15190 15254
spec 15645 15589 15646
subst 15605 15607 15197 15642 15647
refl 15601
law 15649
subst 15604 15600 15197 15648 15650
+ 127 15224
+ 1069 128
= 15652 15653
spec 15253 64 15254
spec 15654 15590 15655
subst 15599 15601 15198 15651 15656
= 15188 128
= 15187 1
+ 1 3863
+ 51 15660
* 15661 15248
+ 5 4090
+ 51 15663
* 15664 15593
= 15665 1
+ 15190 15371
+ 64 15667
+ 15248 15668
+ 15210 15373
+ 1069 15670
+ 15593 15671
= 15672 1
+ 15192 929
+ 4470 15674
+ 15190 15675
+ 64 15676
+ 5 15677
+ 15212 2521
+ 4373 15679
+ 15210 15680
+ 1069 15681
+ 17 15682
= 15683 1
+ 5 15676
+ 64 15685
+ 17 15681
+ 1069 15687
= 15688 15224
= 15687 1
+ 5 15675
+ 15190 15691
+ 17 15680
+ 15210 15693
= 15694 15231
= 15693 1
+ 5 15674
+ 4470 15697
+ 17 15679
+ 4373 15699
= 15700 15238
+ 17 15245
+ 15212 25
= 15702 15703
spec 9685 15192 9686
spec 15704 929 15705
refl 15698
law 15707
subst 15701 15697 15588 15706 15708
+ 17 15238
+ 4373 25
= 15710 15711
spec 9685 4470 9686
spec 15712 15674 15713
subst 15696 15698 15589 15709 15714
refl 15692
law 15716
subst 15695 15691 15589 15715 15717
+ 17 15231
+ 15210 25
= 15719 15720
spec 9685 15190 9686
spec 15721 15675 15722
subst 15690 15692 15590 15718 15723
refl 15686
law 15725
subst 15689 15685 15590 15724 15726
+ 17 15224
+ 1069 25
= 15728 15729
spec 9685 64 9686
spec 15730 15676 15731
subst 15684 15686 15591 15727 15732
+ 929 15668
+ 5 15734
+ 2521 15671
+ 17 15736
= 15737 25
= 15736 1
+ 929 15667
+ 64 15740
+ 2521 15670
+ 1069 15742
= 15743 15224
= 15742 1
+ 929 15371
+ 15190 15746
+ 2521 15373
+ 15210 15748
= 15749 15231
= 15748 1
+ 929 15192
+ 4470 15752
+ 2521 15212
+ 4373 15754
= 15755 15238
spec 15264 15192 15265
refl 15753
law 15758
subst 15756 15752 15674 15757 15759
+ 2521 15238
+ 4373 15262
= 15761 15762
+ 4132 8
+ 4132 1
+ 5 15765
= 15764 15766
all 15767
spec 34 929 2018
spec 15768 4470 15769
spec 15763 15192 15770
subst 15751 15753 15675 15760 15771
refl 15747
law 15773
subst 15750 15746 15675 15772 15774
+ 2521 15231
+ 15210 15262
= 15776 15777
spec 15768 15190 15769
spec 15778 15371 15779
subst 15745 15747 15676 15775 15780
refl 15741
law 15782
subst 15744 15740 15676 15781 15783
+ 2521 15224
+ 1069 15262
= 15785 15786
spec 15768 64 15769
spec 15787 15667 15788
subst 15739 15741 15677 15784 15789
refl 15735
law 15791
subst 15738 15734 15677 15790 15792
+ 15593 1
+ 17 15262
= 15794 15795
spec 9700 929 9701
spec 15796 15668 15797
subst 15673 15735 15678 15793 15798
subst 15673 15678 15591 15733 15799
* 51 15248
* 15660 15248
+ 15801 15802
* 51 15593
* 15663 15593
+ 15804 15805
= 15806 1
+ 15248 15802
+ 15593 15805
= 15809 15794
= 15805 1
+ 15190 15192
+ 15547 15812
+ 15210 15212
+ 15549 15814
= 15815 1
+ 4470 15812
+ 64 15817
+ 4373 15814
+ 1069 15819
= 15820 15224
+ 4373 15231
+ 15210 15238
= 15822 15823
+ 15303 1
+ 5 15825
= 15306 15826
all 15827
spec 34 4470 2018
spec 15828 15190 15829
spec 15824 15192 15830
refl 15818
law 15832
subst 15821 15817 15667 15831 15833
spec 15552 15812 15553
subst 15816 15818 15668 15834 15835
* 3863 15248
+ 15557 15837
* 5 15593
* 4090 15593
+ 15839 15840
= 15841 1
+ 15547 15837
+ 15549 15840
= 15844 15550
= 15840 1
* 3863 5
* 3863 929
+ 15847 15848
* 4090 17
* 4090 2521
+ 15850 15851
= 15852 1
+ 15190 15848
+ 15210 15851
= 15855 15231
= 15851 1
* 127 929
* 1 15858
* 142 2521
* 5 15860
= 15861 59
= 15860 1
* 378 127
* 751 142
= 15865 2525
refl 15864
law 15867
subst 15866 378 929 2531 15868
= 1 15865
* 142 268
= 4457 15871
spec 4403 17 4404
spec 15872 127 15873
subst 15870 15864 15858 15874 15868
subst 15863 15864 15425 15869 15875
subst 15863 15425 15191 15430 15876
refl 15859
law 15878
subst 15862 15858 15191 15877 15879
spec 4485 929 4487
subst 15857 15859 15192 15880 15881
refl 15854
law 15883
subst 15856 15848 15192 15882 15884
+ 1 15851
= 15852 15886
= 15850 1
* 1 163
* 5 161
= 15890 59
refl 15889
law 15892
subst 15891 163 2523 2528 15893
spec 4485 5 4487
subst 15888 15889 15190 15894 15895
refl 15849
law 15897
subst 15887 15847 15190 15896 15898
subst 15853 15854 15812 15885 15899
* 4090 25
+ 15850 4483
= 15901 15902
* 1787 8
* 1787 5
* 1787 1
+ 15905 15906
= 15904 15907
all 15908
spec 74 3863 2018
spec 15909 5 15910
spec 15903 929 15911
subst 15846 15849 15812 15900 15912
refl 15843
law 15914
subst 15845 15837 15812 15913 15915
+ 1 15840
= 15841 15917
refl 15838
law 15919
subst 15918 15557 15547 15562 15920
subst 15842 15843 15813 15916 15921
* 15663 1
+ 59 4483
= 15923 15924
spec 79 3863 14676
spec 15925 15248 15926
subst 15811 15838 15813 15922 15927
subst 15811 15813 15668 15836 15928
refl 15808
law 15930
subst 15810 15802 15668 15929 15931
+ 1 15805
= 15806 15933
= 15804 1
* 51 929
+ 8732 15936
* 51 2521
+ 2146 15938
= 15939 1
+ 5 15936
+ 17 15938
= 15942 25
spec 56 929 2018
refl 15941
law 15945
subst 15943 15936 929 15944 15946
+ 1 15938
= 15939 15948
refl 15937
law 15950
subst 15949 8732 5 9076 15951
subst 15940 15941 15248 15947 15952
* 51 25
+ 2146 55
= 15954 15955
spec 9423 5 9424
spec 15956 929 15957
subst 15935 15937 15248 15953 15958
refl 15803
law 15960
subst 15934 15801 15248 15959 15961
subst 15807 15808 15669 15932 15962
* 15664 1
+ 55 15923
= 15964 15965
spec 9088 15660 9089
spec 15966 15248 15967
subst 15666 15803 15669 15963 15968
subst 15666 15669 15591 15800 15969
* 15661 475
* 15664 752
= 15972 15964
refl 15971
law 15974
subst 15973 475 15248 15569 15975
* 1 752
= 15187 15977
= 696 1
+ 15660 51
+ 15663 51
= 15981 1
+ 51 3863
+ 1 15983
+ 5 246
= 15985 9364
spec 34 1 2018
spec 33 51 15987
spec 15986 3863 15988
+ 3863 51
+ 1 15990
+ 4090 51
+ 5 15992
= 15993 8
+ 4090 1
+ 1 4090
= 15995 15996
spec 15 3863 2018
spec 15997 51 15998
refl 15991
law 16000
subst 15994 15990 15983 15999 16001
+ 15663 1
+ 5 15995
= 16003 16004
spec 22 3863 14555
spec 16005 51 16006
subst 15982 15991 15984 16002 16007
subst 15982 15984 15661 15989 16008
s 15660
= 1 15981
+ 15660 0
s 16012
+ 15663 0
s 16014
= 16015 208
add0 15660
law 16017
refl 16013
law 16019
subst 16016 16012 15660 16018 16020
addS 15660 0
law 16022
subst 15982 16013 16010 16021 16023
refl 15980
law 16025
subst 16011 15980 16010 16024 16026
= 696 208
= 598 1
* 9060 1
* 9062 5
= 16031 1
+ 55 268
+ 8732 761
= 16034 1
+ 1 268
+ 5 761
= 16037 8
refl 16036
law 16039
subst 16038 268 3863 4492 16040
+ 1 761
= 16034 16042
refl 16033
law 16044
subst 16043 55 1 8785 16045
subst 16035 16036 15660 16041 16046
spec 9083 1 9090
subst 16032 16033 15660 16047 16048
= 598 64
refl 318
law 16051
subst 16050 313 9060 9111 16052
subst 16029 16030 15660 16049 16053
refl 474
law 16055
subst 16028 318 15660 16054 16056
subst 15979 16010 15980 16027 16057
subst 15979 15980 15661 16009 16058
refl 476
law 16060
subst 15978 474 15661 16059 16061
subst 15659 15971 15662 15976 16062
subst 15659 15662 15591 15970 16063
refl 477
law 16065
subst 15658 476 15591 16064 16066
subst 15189 15592 15198 15657 16067
subst 15189 15198 481 15587 16068
gen 16069
gen 16070
gen 16071
gen 16072
mp 486 15186 16073
intro 16074
imp 453 14018
all 16076
imp 16077 89
all 16078
imp 16079 89
imp 219 16080
all 16081
spec 16081 1 2018
mp 107 16083 8828
intro 16084
imp 317 14018
all 16086
imp 16087 89
all 16088
imp 16089 89
imp 409 16090
imp 16081 16091
all 16092
imp 2694 464
all 16094
imp 16095 89
all 16096
imp 16097 89
imp 112 16098
ind 16081
s 12091
* 16101 1
* 333 0
s 16103
= 16102 16104
imp 16105 89
all 16106
imp 16107 89
imp 2694 16108
all 16109
spec 16096 0 2018
imp 112 201
imp 10075 16112
spec 3537 0 3538
spec 16113 1 16114
mp 2694 16115 2018
mp 112 16116 5421
mp 195 9968 16117
intro 16118
dne 16119
intro 16120
gen 16121
mp 16110 16111 16122
intro 16123
intro 16124
mp 16099 16100 16125
spec 13268 5 13269
mp 117 16127 13271
mp 409 16128 2018
mp 219 2018 16129
* 10816 17
s 16131
= 14026 16132
imp 16133 89
all 16134
imp 16135 89
imp 2897 16136
all 16137
imp 16138 89
all 16139
imp 16140 89
* 414 5
= 16142 14205
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
* 544 5
= 16149 14216
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 786 16156
imp 8264 16157
imp 12892 16158
imp 2383 16159
imp 12086 3131
imp 259 16161
all 16162
* 715 5
s 14248
= 16164 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 409 16172
imp 4665 16173
imp 16163 16174
imp 4757 16175
all 16176
imp 393 3145
imp 259 16178
all 16179
* 2552 5
* 1043 1
s 16182
= 16181 16183
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 409 16190
imp 405 16191
imp 16180 16192
imp 4795 16193
all 16194
all 16195
spec 430 127 2018
spec 16196 17 16197
spec 16177 17 16198
spec 16160 5 16199
mp 389 16200 2018
mp 401 16201 2018
mp 2637 16202 2639
mp 5056 16203 2018
* 14334 17
s 16205
= 14360 16206
imp 16207 89
all 16208
imp 16209 89
imp 2973 16210
all 16211
imp 16212 89
all 16213
imp 16214 89
* 2901 1
* 13157 17
s 16217
= 16216 16218
imp 16219 89
all 16220
imp 16221 89
imp 3518 16222
all 16223
imp 16224 89
all 16225
imp 16226 89
* 142 16206
+ 16228 17
* 14334 16229
s 16230
= 14360 16231
imp 16232 89
all 16233
imp 16234 89
imp 2973 16235
all 16236
* 17 14205
+ 16238 1
spec 16225 16239 2018
* 2552 1
= 16241 5
imp 16242 89
all 16243
imp 16244 89
s 14436
* 14075 16246
* 127 16246
+ 16248 5
* 10816 16249
s 16250
= 1 16231
* 14334 1
s 16253
* 142 16254
+ 16255 1
* 14334 16256
s 16257
* 14336 16254
= 16258 16259
* 13157 1
s 16261
* 5 16262
+ 16263 1
* 13157 16264
s 16265
* 13157 5
s 16267
* 16268 16262
= 16266 16269
all 16270
spec 441 10816 2018
spec 16271 127 16272
spec 16260 5 16273
refl 16251
law 16275
subst 16252 16251 16247 16274 16276
imp 2329 89
* 14336 16206
= 14360 16279
imp 16280 89
all 16281
imp 16282 89
* 13157 394
s 16284
= 16241 16285
imp 16286 89
all 16287
imp 16288 89
* 16285 5
= 16241 16290
imp 16291 89
all 16292
imp 16293 89
imp 16289 16294
= 14293 17
imp 16296 89
all 16297
imp 16298 89
= 14293 69
imp 16300 89
all 16301
imp 16302 89
imp 16299 16303
all 16304
* 208 542
s 16306
spec 279 16307 2018
spec 16305 14075 16308
spec 16295 16246 16309
= 16216 16285
imp 16311 89
all 16312
imp 16313 89
imp 2387 16314
spec 16315 1 2018
spec 224 142 8486
spec 281 142 4675
mp 2973 16318 2018
mp 12354 16317 16319
mp 16278 16320 2018
mp 760 16316 16321
mp 14364 16310 16322
mp 16283 2018 16323
intro 16324
* 13157 127
s 16326
* 16285 16327
= 16216 16328
imp 16329 89
all 16330
imp 16331 89
subst 1205 1 142 2018 2078
* 2898 720
s 16334
* 16335 1
= 16336 5
imp 16337 89
all 16338
imp 16339 89
* 16246 14075
= 1 16279
* 14336 1
* 1 14336
= 16343 16344
spec 66 14075 2018
spec 16345 16246 16346
refl 16247
law 16348
subst 16342 16247 16341 16347 16349
* 593 549
s 16351
* 16352 1
= 16353 16206
imp 16354 89
all 16355
imp 16356 89
= 16336 16327
imp 16358 89
all 16359
imp 16360 89
* 16327 5
= 16336 16362
imp 16363 89
all 16364
imp 16365 89
imp 16361 16366
* 2974 896
s 16368
* 16369 1
= 16370 17
imp 16371 89
all 16372
imp 16373 89
= 16370 69
imp 16375 89
all 16376
imp 16377 89
imp 16374 16378
all 16379
* 591 542
s 16381
spec 279 16382 2018
spec 16380 16246 16383
spec 16367 14075 16384
* 16382 17
= 16386 16246
spec 16355 17 2018
mp 16387 16388 2018
intro 16389
mp 16357 16385 16390
subst 16340 16341 16247 16350 16391
subst 16332 142 1 16333 16392
mp 16283 2018 16393
intro 16394
mp 16278 16325 16395
intro 16396
dne 16397
subst 16245 16247 16251 16277 16398
intro 16399
gen 16400
mp 16237 16240 16401
intro 16402
mp 16227 2018 16403
intro 16404
gen 16405
mp 16145 2018 16406
intro 16407
dne 16408
mp 16215 2018 16409
intro 16410
gen 16411
mp 16148 16204 16412
intro 16413
dne 16414
mp 16141 2018 16415
intro 16416
gen 16417
mp 16079 16130 16418
intro 16419
dne 16420
intro 16421
intro 16422
gen 16423
mp 16093 16126 16424
mp 16082 16085 16425
intro 16426
intro 16427
gen 16428
gen 16429
mp 473 16075 16430
intro 16431
* 17 8881
+ 16433 5
* 127 16434
s 16435
= 16436 1
* 5 1361
* 1 16438
+ 3778 1069
+ 16439 16440
+ 51 16441
s 378
* 16443 8881
= 1 16444
= 16444 1
+ 51 1069
+ 51 3778
* 16447 16448
+ 51 929
* 16450 8915
= 16451 1
+ 16439 1069
+ 16448 16453
* 5 15191
+ 16455 929
+ 8915 16456
= 16457 1
+ 3778 16453
+ 51 16459
+ 2523 16456
+ 51 16461
= 16462 246
+ 16455 1
+ 2523 16464
+ 2523 1
+ 16455 16466
= 16465 16467
+ 945 8
+ 5 8919
= 16469 16470
all 16471
spec 34 3778 2018
spec 16472 16439 16473
spec 16468 1069 16474
refl 16460
law 16476
subst 16463 16459 16441 16475 16477
+ 8915 1
+ 51 16466
= 16479 16480
spec 9366 3778 9367
spec 16481 16453 16482
subst 16458 16460 16442 16478 16483
* 51 16448
* 1069 16448
+ 16485 16486
* 51 8915
* 929 8915
+ 16488 16489
= 16490 1
+ 16448 16486
+ 8915 16489
= 16493 16479
= 16489 1
+ 1069 16439
+ 1 929
= 930 16497
spec 15 1069 2018
spec 16498 16439 16499
* 1069 3778
+ 15488 16501
* 929 51
* 929 2523
+ 16503 16504
= 16505 1
+ 1069 16501
+ 929 16504
= 16508 930
= 16504 1
* 1 1361
* 5 16511
* 5 8099
* 17 16513
= 16514 1
* 64 1361
spec 15497 1361 15498
* 59 1361
* 69 8099
* 1 8099
= 16519 16520
refl 16518
law 16522
subst 16521 59 64 3781 16523
= 1 16519
spec 4388 1 4389
spec 84 1361 16526
subst 16525 16518 16512 16527 16523
subst 16515 16518 16516 16524 16528
subst 16515 16516 16439 16517 16529
* 17 3778
* 5 16531
* 127 2523
* 17 16533
= 16534 70
= 16533 1
* 3778 17
spec 4515 17 4516
* 70 17
* 163 127
= 16540 3863
refl 16539
law 16542
subst 16541 70 3778 3985 16543
= 1 16540
spec 4387 17 4526
subst 16545 16539 16531 16546 16543
subst 16536 16539 16537 16544 16547
subst 16536 16537 16511 16538 16548
refl 16532
law 16550
subst 16535 16531 16511 16549 16551
spec 6102 3778 6103
subst 16510 16532 16512 16552 16553
subst 16510 16512 16439 16530 16554
refl 16507
law 16556
subst 16509 16501 16439 16555 16557
+ 1 16504
= 16505 16559
spec 53 1069 2018
refl 16502
law 16562
subst 16560 15488 1069 16561 16563
subst 16506 16507 16496 16558 16564
* 929 246
+ 16503 4508
= 16566 16567
* 2521 8
+ 4375 4536
= 16569 16570
all 16571
spec 74 1069 2018
spec 16572 51 16573
spec 16568 3778 16574
subst 16495 16502 16496 16565 16575
subst 16495 16496 16453 16500 16576
refl 16492
law 16578
subst 16494 16486 16453 16577 16579
+ 1 16489
= 16490 16581
= 16488 1
* 51 3778
+ 1233 16584
* 51 2523
+ 1233 16586
= 16587 1
+ 51 16584
+ 51 16586
= 16590 246
spec 56 3778 2018
refl 16589
law 16593
subst 16591 16584 3778 16592 16594
+ 1 16586
= 16587 16596
refl 16585
law 16598
subst 16597 1233 51 9414 16599
subst 16588 16589 16448 16595 16600
spec 9419 3778 9425
subst 16583 16585 16448 16601 16602
refl 16487
law 16604
subst 16582 16485 16448 16603 16605
subst 16491 16492 16454 16580 16606
* 16450 1
+ 55 4508
= 16608 16609
spec 9088 1069 9089
spec 16610 16448 16611
subst 16452 16487 16454 16607 16612
subst 16452 16454 16442 16484 16613
* 16447 432
* 16450 8881
= 16616 16608
= 8881 1
+ 3778 51
+ 1 2523
= 16466 16620
spec 15 3778 2018
spec 16621 51 16622
s 3778
= 1 8918
= 8918 1
+ 3778 0
s 16627
= 8934 208
add0 3778
law 16630
refl 16628
law 16632
subst 16629 16627 3778 16631 16633
addS 3778 0
law 16635
subst 16626 16628 16624 16634 16636
refl 16619
law 16638
subst 16625 16619 16624 16637 16639
= 8881 208
refl 432
law 16642
subst 16641 70 3778 3985 16643
subst 16618 16624 16619 16640 16644
subst 16618 16619 16448 16623 16645
refl 16615
law 16647
subst 16617 432 16448 16646 16648
* 1 8881
= 16444 16650
= 16443 1
+ 1069 51
spec 16498 51 16499
+ 929 51
= 1 16655
= 16655 1
+ 1069 0
s 16658
+ 929 0
s 16660
= 16661 208
add0 1069
law 16663
refl 16659
law 16665
subst 16662 16658 1069 16664 16666
addS 1069 0
law 16668
subst 16657 16659 1070 16667 16669
refl 16653
law 16671
subst 16656 16653 1070 16670 16672
= 16443 208
refl 437
law 16675
subst 16674 69 1069 3866 16676
subst 16652 1070 16653 16673 16677
subst 16652 16653 16447 16654 16678
refl 438
law 16680
subst 16651 437 16447 16679 16681
subst 16446 16615 16449 16649 16682
subst 16446 16449 16442 16614 16683
subst 16445 438 16442 16684 16681
+ 16441 51
+ 2523 929
+ 16455 16687
+ 16688 51
= 16689 1
+ 51 16440
+ 16439 16691
+ 16455 246
+ 51 16464
= 16693 16694
* 17 15211
+ 16696 8
+ 16696 1
+ 5 16698
= 16697 16699
all 16700
spec 34 16439 2018
spec 16701 51 16702
spec 16695 16440 16703
+ 16440 51
+ 16439 16705
+ 16687 51
+ 16455 16707
= 16708 16464
= 16707 1
+ 3778 16447
+ 2523 246
= 16712 16480
spec 16472 51 16473
spec 16713 1069 16714
+ 3778 16653
+ 2523 16655
= 16717 16466
refl 16716
law 16719
subst 16718 16653 16447 16654 16720
+ 16687 1
+ 2523 930
= 16722 16723
+ 945 5
+ 16725 1
= 16726 16469
all 16727
spec 23 3778 2018
spec 16728 1069 16729
spec 16724 51 16730
subst 16710 16716 16711 16721 16731
subst 16710 16711 16691 16715 16732
refl 16706
law 16734
subst 16709 16705 16691 16733 16735
+ 16688 1
+ 16455 16722
= 16737 16738
+ 16696 5
+ 16740 1
= 16741 16697
all 16742
spec 23 16439 2018
spec 16743 16440 16744
spec 16739 51 16745
subst 16690 16706 16692 16736 16746
subst 16690 16692 16442 16704 16747
s 16441
= 1 16689
+ 16441 0
s 16751
+ 16688 0
s 16753
= 16754 208
add0 16441
law 16756
refl 16752
law 16758
subst 16755 16751 16441 16757 16759
addS 16441 0
law 16761
subst 16690 16752 16749 16760 16762
refl 16686
law 16764
subst 16750 16686 16749 16763 16765
= 16436 208
= 16435 1
* 1 1069
+ 16769 5
+ 1 16770
* 17 16771
* 5 929
+ 16773 17
+ 5 16774
* 127 16775
= 16776 1
* 17 16770
+ 70 16778
* 127 16774
+ 163 16780
= 16781 1
+ 3778 16778
+ 2523 16780
= 16784 16466
= 16780 1
* 17 16769
+ 16787 69
* 127 16773
+ 16789 378
= 16790 1
+ 16439 69
+ 16455 378
= 16793 16464
refl 16792
law 16795
subst 16794 69 1069 3866 16796
+ 1 378
= 16790 16798
= 16789 1
* 17 1069
* 1 16801
* 5 15858
= 16803 59
= 15858 1
* 1069 17
spec 6102 17 6103
* 69 17
= 15864 3863
refl 16808
law 16810
subst 16809 69 1069 3866 16811
= 1 15864
spec 6112 17 6113
subst 16813 16808 16801 16814 16811
subst 16805 16808 16806 16812 16815
subst 16805 16806 16438 16807 16816
refl 16802
law 16818
subst 16804 16801 16438 16817 16819
* 3778 1069
spec 4515 1069 4516
* 70 1069
* 163 929
= 16824 4470
refl 16823
law 16826
subst 16825 70 3778 3985 16827
= 1 16824
spec 4387 1069 4526
subst 16829 16823 16787 16830 16827
subst 16800 16823 16821 16828 16831
subst 16800 16821 16802 16822 16832
subst 16800 16802 16439 16820 16833
refl 16788
law 16835
subst 16799 16787 16439 16834 16836
subst 16791 16792 16453 16797 16837
+ 16773 1
* 127 16839
+ 16789 268
= 16840 16841
spec 15403 16769 15404
spec 16842 5 16843
subst 16786 16788 16453 16838 16844
refl 16783
law 16846
subst 16785 16778 16453 16845 16847
+ 1 16780
= 16781 16849
refl 16779
law 16851
subst 16850 70 3778 3985 16852
subst 16782 16783 16459 16848 16853
spec 15403 1 15404
spec 14619 16770 16855
subst 16777 16779 16459 16854 16856
subst 16777 16459 16441 16475 16857
= 16435 268
= 16434 1
+ 16770 1
+ 16774 5
= 16862 1
+ 16769 13
+ 16773 8
+ 5 16839
= 16865 16866
* 17 2521
+ 16868 8
+ 16868 1
+ 5 16870
= 16869 16871
all 16872
spec 34 16769 2018
spec 16873 1 16874
spec 16867 5 16875
+ 16769 8
+ 16773 18
= 16878 16839
refl 16877
law 16880
subst 16879 8 13 6815 16881
+ 16774 1
+ 16773 25
= 16883 16884
+ 16868 5
+ 16886 1
= 16887 16869
all 16888
spec 23 16769 2018
spec 16889 5 16890
spec 16885 1 16891
subst 16863 16877 16864 16882 16892
subst 16863 16864 16771 16876 16893
= 16434 13
= 16433 1
* 5 16448
* 17 8915
= 16898 1
+ 5 16769
spec 5096 16769 5097
* 5 3778
+ 9382 16902
* 17 2523
+ 3898 16904
= 16905 1
+ 5 16902
+ 17 16904
= 16908 25
= 16904 1
* 64 17
spec 15497 17 15498
* 59 17
* 69 127
= 16914 3863
refl 16913
law 16916
subst 16915 59 64 3781 16917
= 1 16914
spec 84 17 16526
subst 16919 16913 16902 16920 16917
subst 16910 16913 16911 16918 16921
subst 16910 16911 16769 16912 16922
refl 16907
law 16924
subst 16909 16902 16769 16923 16925
+ 1 16904
= 16905 16927
refl 16903
law 16929
subst 16928 9382 5 8082 16930
subst 16906 16907 16900 16926 16931
spec 14635 3778 14636
subst 16899 16903 16900 16932 16933
subst 16899 16900 16770 16901 16934
= 16433 70
refl 433
law 16937
subst 16936 432 16448 16646 16938
subst 16896 16897 16770 16935 16939
refl 434
law 16941
subst 16895 433 16770 16940 16942
subst 16860 16861 16771 16894 16943
refl 435
law 16945
subst 16859 434 16771 16944 16946
subst 16768 16772 16441 16858 16947
refl 436
law 16949
subst 16767 435 16441 16948 16950
subst 16437 16749 16686 16766 16951
subst 16437 16686 16442 16748 16952
subst 16437 16442 438 16685 16953
gen 16954
gen 16955
gen 16956
mp 442 16432 16957
intro 16958
* 878 5
* 16382 1
s 16961
= 16960 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
= 58 394
imp 16970 89
all 16971
spec 12891 208 2018
spec 250 1 2018
mp 250 16973 16974
spec 4682 127 4683
+ 208 5
= 16977 17
spec 451 5 2018
+ 6 17
= 16980 1
+ 51 13
+ 183 5
= 1 16983
= 16983 1
+ 2155 5
= 16986 1
+ 51 18
= 16988 246
refl 9364
law 16990
subst 16989 8 13 6815 16991
spec 9801 1 9802
subst 16987 9364 16982 16992 16993
= 16983 13
refl 7
law 16996
subst 16995 6 9084 9855 16997
subst 16985 9363 16982 16994 16998
subst 16984 7 16982 16999 16997
+ 246 5
spec 9365 5 9368
= 16980 42
refl 16977
law 17004
subst 17003 208 246 8792 17005
subst 16981 17001 16982 17002 17006
subst 16981 16982 7 17000 17007
subst 16981 7 17 2018 17008
mp 16978 16979 17009
intro 17010
mp 453 16976 17011
mp 8164 17012 2018
mp 786 16975 17013
* 2597 5
s 16353
= 17015 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
* 878 1
* 877 877
* 877 17025
s 17026
= 17024 17027
imp 17028 89
all 17029
= 246 877
imp 17031 89
all 17032
imp 17033 89
spec 376 410 2018
= 246 598
imp 17036 89
all 17037
imp 17038 89
imp 259 17039
imp 12044 17040
spec 266 183 2018
spec 17041 394 17042
mp 12040 17043 14183
mp 4757 17044 2018
mp 17034 17035 17045
* 10801 5
s 16336
= 17047 17048
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
* 591 2596
* 8425 17056
+ 17057 5
* 2597 17058
= 17059 17016
imp 17060 89
all 17061
imp 17062 89
* 313 877
* 7376 17064
+ 17065 1
spec 17053 17066 2018
* 878 17066
* 16382 17065
s 17069
= 17068 17070
spec 17061 17065 2018
= 17059 1
* 878 17065
+ 17074 17024
* 2597 17057
+ 17076 17015
= 17077 1
+ 17074 17027
* 2596 2596
* 2596 17080
s 17081
+ 17076 17082
= 17083 1
* 543 17065
s 17085
+ 17074 17086
* 913 17057
s 17088
+ 17076 17089
= 17090 1
+ 878 543
* 17092 17065
s 17093
+ 2597 913
* 17095 17057
s 17096
* 1 17057
s 17098
= 17097 17099
= 1 16352
= 16352 1
+ 313 183
* 17103 542
s 17104
+ 591 313
* 17106 549
s 17107
= 17108 1
+ 877 543
s 17110
= 1 17095
+ 2597 1
+ 2596 1
s 17114
= 17113 17115
spec 11 877 2018
spec 17116 543 17117
refl 17092
law 17119
subst 17112 17092 17111 17118 17120
= 17108 208
* 17106 1
+ 601 318
= 17123 17124
+ 593 5
* 17126 1
+ 13470 59
= 17127 17128
all 17129
spec 80 313 2018
spec 17130 183 17131
spec 17125 542 17132
refl 17105
law 17134
subst 17122 17104 17110 17133 17135
subst 17109 17111 17092 17121 17136
s 5974
= 16352 17138
+ 313 17
s 17140
= 1 17106
addS 313 17
law 17143
refl 17103
law 17145
subst 17142 17103 17141 17144 17146
= 593 208
+ 591 127
= 1 17149
refl 17140
law 17151
subst 17150 17140 142 2018 17152
refl 591
law 17154
subst 17148 142 17140 17153 17155
subst 14763 17141 17103 17147 17156
refl 16382
law 17158
subst 17139 591 17103 17157 17159
subst 17102 17105 17092 17137 17160
subst 17101 16382 17092 17161 17159
refl 17094
law 17163
subst 17100 17092 16382 17162 17164
+ 17074 17085
s 17166
+ 17076 17088
s 17168
= 17169 208
= 1 17096
* 17095 1
* 2597 1
* 913 1
+ 17173 17174
= 17172 17175
+ 10801 5
* 17177 1
* 10801 1
+ 17179 59
= 17178 17180
all 17181
spec 80 878 2018
spec 17182 543 17183
spec 17176 17065 17184
refl 17093
law 17186
subst 17171 17093 17166 17185 17187
refl 17167
law 17189
subst 17170 17166 17093 17188 17190
addS 17074 17085
law 17192
subst 17091 17167 17094 17191 17193
subst 17091 17094 17070 17165 17194
+ 17076 208
= 17083 17196
= 1 17088
= 17088 1
* 183 7376
* 542 17064
* 17200 17201
* 549 17056
* 1 17203
= 17204 17081
* 313 8425
= 1 17206
= 17206 1
* 313 12103
* 591 8416
= 17210 601
refl 17209
law 17212
subst 17211 12103 542 2018 17213
+ 16773 2523
+ 1069 17215
+ 5 17216
= 1 17210
= 17210 1
+ 5 1069
* 9060 17220
* 9062 15193
= 17222 1
+ 17220 17215
+ 15193 1
+ 17 930
= 17225 17226
spec 9700 1069 9701
spec 17227 17215 17228
* 51 17220
* 127 17220
+ 17230 17231
* 51 15193
* 142 15193
+ 17233 17234
= 17235 1
+ 17220 17231
+ 15193 17234
= 17238 17225
= 17234 1
+ 2523 16773
spec 8921 16773 8922
* 127 1069
+ 163 17243
* 142 929
+ 161 17245
= 17246 1
+ 2523 17243
+ 945 17245
= 17249 8919
= 17245 1
* 5 378
* 17 751
= 17253 70
refl 17252
law 17255
subst 17254 378 929 2531 17256
* 2523 17
spec 4384 17 4390
* 163 17
* 161 127
= 17261 3863
refl 17260
law 17263
subst 17262 163 2523 2528 17264
= 1 17261
spec 4399 17 4405
subst 17266 17260 17243 17267 17264
subst 17251 17260 17258 17265 17268
subst 17251 17258 17252 17259 17269
subst 17251 17252 16773 17257 17270
refl 17248
law 17272
subst 17250 17243 16773 17271 17273
+ 1 17245
= 17246 17275
refl 17244
law 17277
subst 17276 163 2523 2528 17278
subst 17247 17248 17241 17274 17279
* 142 25
+ 161 1620
= 17281 17282
* 394 8
+ 1586 1588
= 17284 17285
all 17286
spec 74 127 2018
spec 17287 5 17288
spec 17283 1069 17289
subst 17240 17244 17241 17280 17290
subst 17240 17241 17215 17242 17291
refl 17237
law 17293
subst 17239 17231 17215 17292 17294
+ 1 17234
= 17235 17296
= 17233 1
* 51 1069
+ 8732 17299
+ 2146 15936
= 17301 1
+ 5 17299
+ 17 15936
= 17304 25
spec 56 1069 2018
refl 17303
law 17307
subst 17305 17299 1069 17306 17308
+ 1 15936
= 17301 17310
refl 17300
law 17312
subst 17311 8732 5 9076 17313
subst 17302 17303 17220 17309 17314
spec 15956 1069 15957
subst 17298 17300 17220 17315 17316
refl 17232
law 17318
subst 17297 17230 17220 17317 17319
subst 17236 17237 17224 17295 17320
spec 9083 17220 9090
subst 17223 17232 17224 17321 17322
subst 17223 17224 17217 17229 17323
* 9060 12103
* 9062 8416
= 17326 9081
= 8416 1
* 2155 5
* 9060 17
= 17330 1
+ 8732 69
+ 2146 378
= 17333 1
+ 5 69
+ 17 378
= 17336 25
refl 17335
law 17338
subst 17337 69 1069 3866 17339
= 17333 16798
refl 17332
law 17342
subst 17341 8732 5 9076 17343
subst 17334 17335 17220 17340 17344
= 16030 16033
spec 9088 17 9089
spec 17346 5 17347
subst 17331 17332 17220 17345 17348
= 8416 3778
refl 12103
law 17351
subst 17350 183 2155 2190 17352
subst 17328 17329 17220 17349 17353
refl 17325
law 17355
subst 17327 12103 17220 17354 17356
* 1 8416
= 17210 17358
subst 17359 313 9060 9111 17213
subst 17219 17325 17221 17357 17360
subst 17219 17221 17217 17324 17361
subst 17218 17209 17217 17362 17213
* 2155 9057
+ 17 945
* 9060 17365
= 17366 1
+ 1069 16773
+ 9057 17368
+ 929 16868
+ 17365 17370
= 17371 1
+ 2523 17368
+ 5 17373
+ 945 17370
+ 17 17375
= 17376 25
= 17375 1
+ 1069 17241
+ 945 16868
+ 929 17380
= 17381 930
refl 17379
law 17383
subst 17382 17241 17215 17242 17384
+ 945 930
+ 929 8919
= 17386 17387
+ 4048 8
+ 4048 1
+ 5 17390
= 17389 17391
all 17392
spec 34 2523 2018
spec 17393 1069 17394
spec 17388 16773 17395
subst 17378 17379 17216 17385 17396
refl 17374
law 17398
subst 17377 17373 17216 17397 17399
+ 17365 1
+ 17 8919
= 17401 17402
spec 9700 2523 9701
spec 17403 17368 17404
subst 17372 17374 17217 17400 17405
* 51 9057
* 17 9057
+ 17407 17408
* 51 17365
* 127 17365
+ 17410 17411
= 17412 1
+ 9057 17408
+ 17365 17411
= 17415 17401
= 17411 1
+ 69 16904
* 127 945
+ 378 17419
= 17420 1
+ 1069 16904
+ 929 17419
= 17423 930
= 17419 1
* 1069 127
spec 6102 127 6103
* 378 142
= 17428 2525
refl 16914
law 17430
subst 17429 69 1069 3866 17431
= 1 17428
spec 6112 127 6113
subst 17433 16914 16904 17434 17431
subst 17425 16914 17426 17432 17435
subst 17425 17426 16773 17427 17436
refl 17422
law 17438
subst 17424 16904 16773 17437 17439
+ 1 17419
= 17420 17441
refl 17418
law 17443
subst 17442 69 1069 3866 17444
subst 17421 17422 17368 17440 17445
* 127 25
+ 378 268
= 17447 17448
spec 15403 5 15404
spec 17449 2523 17450
subst 17417 17418 17368 17446 17451
refl 17414
law 17453
subst 17416 17408 17368 17452 17454
+ 1 17411
= 17412 17456
= 17410 1
+ 8732 16586
* 51 945
+ 2146 17460
= 17461 1
+ 5 16586
+ 17 17460
= 17464 25
spec 56 2523 2018
refl 17463
law 17467
subst 17465 16586 2523 17466 17468
+ 1 17460
= 17461 17470
refl 17459
law 17472
subst 17471 8732 5 9076 17473
subst 17462 17463 9057 17469 17474
spec 15956 2523 15957
subst 17458 17459 9057 17475 17476
refl 17409
law 17478
subst 17457 17407 9057 17477 17479
subst 17413 17414 17369 17455 17480
spec 17346 9057 17347
subst 17367 17409 17369 17481 17482
subst 17367 17369 17217 17406 17483
* 2155 7376
* 9060 8425
= 17486 16030
refl 17485
law 17488
subst 17487 7376 9057 9115 17489
* 1 8425
= 17206 17491
refl 17200
law 17493
subst 17492 183 2155 2190 17494
subst 17208 17485 17364 17490 17495
subst 17208 17364 17217 17484 17496
subst 17208 17217 17209 17363 17497
subst 17208 17209 877 17214 17498
subst 17207 17200 877 17499 17494
* 2596 1
= 17501 17081
= 1 17203
= 17203 1
* 542 313
* 17505 877
* 549 591
* 17507 2596
* 1 2596
= 17508 17509
spec 5975 313 5976
refl 17506
law 17512
subst 17510 17505 877 17511 17513
= 1 17508
* 17507 1
* 549 601
= 17516 17517
spec 6003 313 6004
spec 17518 877 17519
subst 17515 17506 17201 17520 17513
subst 17504 17506 17025 17514 17521
refl 17201
law 17523
subst 17503 17201 17025 17522 17524
refl 17026
law 17526
subst 17502 17025 17201 17525 17527
subst 17205 877 17200 17500 17528
* 8425 1
* 913 17530
* 17206 3041
= 17531 17532
* 2921 59
* 598 3184
= 17534 17535
all 17536
* 7908 59
* 12317 70
= 17538 17539
all 17540
all 17541
spec 384 183 2018
spec 17542 542 17543
spec 17537 7376 17544
spec 17533 17064 17545
subst 17199 17202 17026 17529 17546
refl 17085
law 17548
subst 17198 17085 17026 17547 17549
refl 17079
law 17551
subst 17197 17026 17085 17550 17552
subst 17084 17087 17070 17195 17553
+ 17076 1
= 17077 17555
refl 17075
law 17557
subst 17556 17024 17027 2018 17558
subst 17078 17079 17070 17554 17559
+ 17057 1
* 2597 17561
+ 17076 17173
= 17562 17563
* 10801 8
+ 17047 17179
= 17565 17566
all 17567
spec 74 878 2018
spec 17568 17065 17569
spec 17564 1 17570
subst 17073 17075 17070 17560 17571
mp 17071 17072 17572
intro 17573
mp 17063 17067 17574
intro 17575
mp 17055 2018 17576
intro 17577
gen 17578
mp 17030 17046 17579
intro 17580
dne 17581
mp 17023 2018 17582
intro 17583
gen 17584
mp 16972 17014 17585
intro 17586
dne 17587
mp 16969 2018 17588
intro 17589
gen 17590
mp 408 2018 17591
intro 17592
dne 17593
intro 17594
intro 17595
intro 17596
intro 17597
gen 17598
gen 17599
gen 17600
gen 17601
mp 431 16959 17602
intro 17603
* 751 69
= 17605 1
* 127 83
* 127 69
* 142 17608
= 17609 1
* 127 15496
* 161 163
= 1 17612
spec 4399 70 4405
refl 380
law 17615
subst 17613 380 17611 17614 17616
= 17609 1620
= 17608 1
* 17 163
= 1 17620
= 17620 1
= 17620 70
refl 15496
law 17624
subst 17623 70 3778 3985 17625
subst 17622 16902 16769 16923 17626
subst 17621 15496 16769 17627 17625
* 17 64
= 17243 1
* 1 69
= 17252 59
refl 17631
law 17633
subst 17632 69 1069 3866 17634
* 3778 5
spec 4515 5 4516
* 70 5
= 17260 3778
refl 17638
law 17640
subst 17639 70 3778 3985 17641
= 1 17260
spec 4387 5 4526
subst 17643 17638 17629 17644 17641
subst 17630 17638 17636 17642 17645
subst 17630 17636 17631 17637 17646
subst 17630 17631 16769 17635 17647
= 17608 268
refl 83
law 17650
subst 17649 59 64 3781 17651
subst 17619 17629 16769 17648 17652
subst 17619 16769 15496 17628 17653
refl 17607
law 17655
subst 17618 83 15496 17654 17656
subst 17610 17611 380 17617 17657
spec 15872 59 15873
subst 17606 17607 380 17658 17659
gen 17660
gen 17661
gen 17662
gen 17663
mp 385 17604 17664
intro 17665
* 17 1361
s 17667
= 7363 17668
imp 17669 89
all 17670
imp 17671 89
s 59
* 6 17673
= 17674 371
spec 17670 17673 2018
s 64
* 208 17677
* 1 7890
s 17679
= 17678 17680
* 6 5
s 17682
* 9250 17683
= 17684 1
+ 7890 17679
+ 7890 17686
+ 7890 17687
+ 1 17688
+ 1 17689
+ 1 17690
+ 51 17691
+ 51 17692
* 208 8372
s 17694
* 6 1243
s 17696
= 1 17697
= 17697 1
+ 17692 51
+ 369 370
+ 369 17701
+ 369 17702
+ 5 17703
+ 5 17704
+ 5 17705
+ 51 17706
+ 17707 51
= 17708 1
+ 17691 51
+ 51 17710
+ 17706 51
+ 51 17712
= 17713 246
= 17712 1
+ 51 17690
+ 1 17716
spec 15986 17690 15988
+ 17690 51
+ 1 17719
+ 17705 51
+ 5 17721
= 17722 8
= 17721 1
+ 51 17689
+ 1 17725
spec 15986 17689 15988
+ 17689 51
+ 1 17728
+ 17704 51
+ 5 17730
= 17731 8
= 17730 1
+ 51 17688
+ 1 17734
spec 15986 17688 15988
+ 17688 51
+ 1 17737
+ 17703 51
+ 5 17739
= 17740 8
= 17739 1
+ 51 17687
+ 7890 17743
+ 369 246
= 17745 9487
spec 9478 51 9479
spec 17746 17687 17747
+ 17687 51
+ 7890 17749
+ 17702 51
+ 369 17751
= 17752 1249
= 17751 1
+ 51 17686
+ 7890 17755
spec 17746 17686 17747
+ 17686 51
+ 7890 17758
+ 17701 51
+ 369 17760
= 17761 1249
= 17760 1
+ 51 17679
+ 7890 17764
spec 17746 17679 17747
+ 17679 51
+ 7890 17767
+ 370 51
+ 369 17769
= 17770 1249
+ 370 1
+ 1 370
= 17772 17773
spec 15 17679 2018
spec 17774 51 17775
refl 17768
law 17777
subst 17771 17767 17764 17776 17778
+ 17701 1
+ 369 17772
= 17780 17781
+ 1361 5
+ 17783 1
= 17784 9475
all 17785
spec 23 7890 2018
spec 17786 17679 17787
spec 17782 51 17788
subst 17763 17768 17765 17779 17789
subst 17763 17765 17755 17766 17790
refl 17759
law 17792
subst 17762 17758 17755 17791 17793
+ 17702 1
+ 369 17780
= 17795 17796
spec 17786 17686 17787
spec 17797 51 17798
subst 17754 17759 17756 17794 17799
subst 17754 17756 17743 17757 17800
refl 17750
law 17802
subst 17753 17749 17743 17801 17803
+ 17703 1
+ 369 17795
= 17805 17806
spec 17786 17687 17787
spec 17807 51 17808
subst 17742 17750 17744 17804 17809
subst 17742 17744 17734 17748 17810
refl 17738
law 17812
subst 17741 17737 17734 17811 17813
+ 17704 1
+ 5 17805
= 17815 17816
spec 22 17688 14555
spec 17817 51 17818
subst 17733 17738 17735 17814 17819
subst 17733 17735 17725 17736 17820
refl 17729
law 17822
subst 17732 17728 17725 17821 17823
+ 17705 1
+ 5 17815
= 17825 17826
spec 22 17689 14555
spec 17827 51 17828
subst 17724 17729 17726 17824 17829
subst 17724 17726 17716 17727 17830
refl 17720
law 17832
subst 17723 17719 17716 17831 17833
+ 17706 1
+ 5 17825
= 17835 17836
spec 22 17690 14555
spec 17837 51 17838
subst 17715 17720 17717 17834 17839
subst 17715 17717 17692 17718 17840
refl 17711
law 17842
subst 17714 17710 17692 17841 17843
+ 17707 1
+ 51 17835
= 17845 17846
spec 9366 17691 9367
spec 17847 51 17848
subst 17709 17711 17693 17844 17849
s 17692
= 1 17708
+ 17692 0
s 17853
+ 17707 0
s 17855
= 17856 208
add0 17692
law 17858
refl 17854
law 17860
subst 17857 17853 17692 17859 17861
addS 17692 0
law 17863
subst 17709 17854 17851 17862 17864
refl 17700
law 17866
subst 17852 17700 17851 17865 17867
= 17697 208
= 17696 1
* 246 9357
+ 5 369
+ 5 17872
+ 51 17873
* 9084 17874
= 17875 1
+ 1 17687
+ 9357 17877
+ 5 17702
+ 17874 17879
= 17880 1
+ 9356 17877
+ 51 17882
+ 17873 17879
+ 51 17884
= 17885 246
= 17884 1
+ 9355 17877
+ 1 17888
+ 17872 17879
+ 5 17890
= 17891 8
= 17890 1
+ 7890 17877
+ 1 17894
+ 369 17879
+ 5 17896
= 17897 8
spec 9474 17687 9480
refl 17895
law 17900
subst 17898 17894 17689 17899 17901
+ 17872 1
= 17903 9473
spec 22 7890 14555
spec 17904 17877 17905
subst 17893 17895 17690 17902 17906
refl 17889
law 17908
subst 17892 17888 17690 17907 17909
+ 17873 1
+ 5 17903
= 17911 17912
spec 22 9355 14555
spec 17913 17877 17914
subst 17887 17889 17691 17910 17915
refl 17883
law 17917
subst 17886 17882 17691 17916 17918
+ 17874 1
+ 51 17911
= 17920 17921
spec 9366 9356 9367
spec 17922 17877 17923
subst 17881 17883 17692 17919 17924
* 51 9357
* 1 9357
+ 17926 17927
* 51 17874
* 5 17874
+ 17929 17930
= 17931 1
+ 9357 17927
+ 17874 17930
= 17934 17920
= 17930 1
* 1 9356
+ 52 17937
* 5 17873
+ 9382 17939
= 17940 1
+ 1 17937
+ 5 17939
= 17943 8
= 17939 1
* 1 9355
+ 7890 17946
* 5 17872
+ 369 17948
= 17949 1249
* 5 8
+ 369 59
= 17951 17952
spec 73 1 9393
spec 17953 7890 17954
refl 17947
law 17956
subst 17950 17946 17686 17955 17957
spec 17953 9355 17954
subst 17945 17947 17687 17958 17959
refl 17942
law 17961
subst 17944 17937 17687 17960 17962
+ 1 17939
= 17940 17964
refl 17938
law 17966
subst 17965 52 1 9386 17967
subst 17941 17942 17877 17963 17968
spec 9392 9356 9394
subst 17936 17938 17877 17969 17970
refl 17933
law 17972
subst 17935 17927 17877 17971 17973
+ 1 17930
= 17931 17975
= 17929 1
* 51 9356
+ 1233 17978
* 51 17873
+ 1233 17980
= 17981 1
+ 51 17978
+ 51 17980
= 17984 246
= 17980 1
* 51 9355
+ 55 17987
* 51 17872
+ 8732 17989
= 17990 1
+ 1 17987
+ 5 17989
= 17993 8
= 17989 1
* 51 7890
+ 55 17996
* 51 369
+ 8732 17998
= 17999 1
+ 1 17996
+ 5 17998
= 18002 8
spec 56 7890 2018
refl 18001
law 18005
subst 18003 17996 7890 18004 18006
+ 1 17998
= 17999 18008
refl 17997
law 18010
subst 18009 55 1 8785 18011
subst 18000 18001 9355 18007 18012
spec 9423 1 9424
spec 9422 7890 18014
subst 17995 17997 9355 18013 18015
refl 17992
law 18017
subst 17994 17987 9355 18016 18018
+ 1 17989
= 17990 18020
refl 17988
law 18022
subst 18021 55 1 8785 18023
subst 17991 17992 9356 18019 18024
spec 9422 9355 18014
subst 17986 17988 9356 18025 18026
refl 17983
law 18028
subst 17985 17978 9356 18027 18029
+ 1 17980
= 17981 18031
refl 17979
law 18033
subst 18032 1233 51 9414 18034
subst 17982 17983 9357 18030 18035
spec 9419 9356 9425
subst 17977 17979 9357 18036 18037
refl 17928
law 18039
subst 17976 17926 9357 18038 18040
subst 17932 17933 17878 17974 18041
spec 9087 9357 9432
subst 17876 17928 17878 18042 18043
subst 17876 17878 17692 17925 18044
* 246 8372
* 9084 1243
= 18047 9085
refl 18046
law 18049
subst 18048 8372 9357 9448 18050
* 1 1243
= 17696 18052
refl 17694
law 18054
subst 18053 208 246 8792 18055
subst 17870 18046 17871 18051 18056
subst 17870 17871 17692 18045 18057
refl 17695
law 18059
subst 17869 17694 17692 18058 18060
subst 17699 17851 17700 17868 18061
subst 17699 17700 17693 17850 18062
subst 17698 17695 17693 18063 18060
+ 51 246
+ 51 9355
* 18065 18066
+ 51 9084
+ 51 17872
* 18068 18069
= 18070 1
+ 1 17877
+ 51 18072
+ 18066 18073
+ 5 17879
+ 51 18075
+ 18069 18076
= 18077 1
+ 9355 18073
+ 51 18079
+ 17872 18076
+ 51 18081
= 18082 246
= 18081 1
+ 7890 18073
+ 1 18085
+ 369 18076
+ 5 18087
= 18088 8
= 18087 1
+ 7890 18072
+ 51 18091
+ 369 18075
+ 51 18093
= 18094 246
= 18093 1
spec 9474 17877 9480
subst 18096 17895 17690 17902 18097
refl 18092
law 18099
subst 18095 18091 17690 18098 18100
spec 17746 18072 17747
subst 18090 18092 17716 18101 18102
refl 18086
law 18104
subst 18089 18085 17716 18103 18105
spec 17904 18073 17905
subst 18084 18086 17717 18106 18107
subst 18084 17717 17692 17718 18108
refl 18080
law 18110
subst 18083 18079 17692 18109 18111
+ 18069 1
+ 51 17903
= 18113 18114
spec 9366 9355 9367
spec 18115 18073 18116
subst 18078 18080 17693 18112 18117
* 51 18066
* 246 18066
+ 18119 18120
* 51 18069
* 9084 18069
+ 18122 18123
= 18124 1
+ 18066 18120
+ 18069 18123
= 18127 18113
= 18123 1
+ 1 17686
+ 18066 18130
+ 5 17701
+ 18069 18132
= 18133 1
+ 9355 18130
+ 51 18135
+ 17872 18132
+ 51 18137
= 18138 246
= 18137 1
+ 7890 18130
+ 1 18141
+ 369 18132
+ 5 18143
= 18144 8
spec 9474 17686 9480
refl 18142
law 18147
subst 18145 18141 17877 18146 18148
spec 17904 18130 17905
subst 18140 18142 18072 18149 18150
refl 18136
law 18152
subst 18139 18135 18072 18151 18153
spec 18115 18130 18116
subst 18134 18136 18073 18154 18155
* 1 18066
+ 18119 18157
* 5 18069
+ 18122 18159
= 18160 1
+ 18066 18157
+ 18069 18159
= 18163 18113
= 18159 1
+ 52 17946
+ 9382 17948
= 18167 1
+ 1 17946
+ 5 17948
= 18170 8
refl 18169
law 18172
subst 18171 17946 17686 17955 18173
+ 1 17948
= 18167 18175
refl 18166
law 18177
subst 18176 52 1 9386 18178
subst 18168 18169 18130 18174 18179
spec 9392 9355 9394
subst 18165 18166 18130 18180 18181
refl 18162
law 18183
subst 18164 18157 18130 18182 18184
+ 1 18159
= 18160 18186
= 18122 1
+ 1233 17987
+ 1233 17989
= 18190 1
+ 51 17987
+ 51 17989
= 18193 246
refl 18192
law 18195
subst 18194 17987 9355 18016 18196
= 18190 18020
refl 18189
law 18199
subst 18198 1233 51 9414 18200
subst 18191 18192 18066 18197 18201
spec 9419 9355 9425
subst 18188 18189 18066 18202 18203
refl 18158
law 18205
subst 18187 18119 18066 18204 18206
subst 18161 18162 18131 18185 18207
spec 9087 18066 9432
subst 18129 18158 18131 18208 18209
subst 18129 18131 18073 18156 18210
refl 18126
law 18212
subst 18128 18120 18073 18211 18213
+ 1 18123
= 18124 18215
refl 18121
law 18217
subst 18216 18119 18066 18204 18218
subst 18125 18126 18074 18214 18219
* 18068 1
+ 55 9085
= 18221 18222
spec 9088 246 9089
spec 18223 18066 18224
subst 18071 18121 18074 18220 18225
subst 18071 18074 17693 18118 18226
* 208 1
s 18228
* 18065 18229
* 18068 17683
= 18231 18221
= 17683 1
+ 9355 51
+ 17872 51
= 18235 1
+ 1 9450
spec 15986 7890 15988
+ 1 9495
+ 5 9497
= 18240 8
refl 18239
law 18242
subst 18241 9495 9450 9496 18243
spec 17904 51 17905
subst 18236 18239 18237 18244 18245
subst 18236 18237 18066 18238 18246
s 9355
= 1 18235
+ 9355 0
s 18250
+ 17872 0
s 18252
= 18253 208
add0 9355
law 18255
refl 18251
law 18257
subst 18254 18250 9355 18256 18258
addS 9355 0
law 18260
subst 18236 18251 18248 18259 18261
refl 18234
law 18263
subst 18249 18234 18248 18262 18264
= 17683 208
= 17682 1
* 246 1
* 9084 5
= 18269 1
+ 55 7890
+ 8732 369
= 18272 9384
refl 18271
law 18274
subst 18273 55 1 8785 18275
spec 9087 1 9432
subst 18270 18271 9355 18276 18277
= 17682 64
refl 18228
law 18280
subst 18279 208 246 8792 18281
subst 18267 18268 9355 18278 18282
refl 18229
law 18284
subst 18266 18228 9355 18283 18285
subst 18233 18248 18234 18265 18286
subst 18233 18234 18066 18247 18287
refl 18230
law 18289
subst 18232 18229 18066 18288 18290
* 1 17683
= 17684 18292
s 208
= 9250 1
+ 246 51
+ 9084 51
= 18297 1
+ 51 8763
+ 51 8766
= 18300 246
refl 18299
law 18302
subst 18301 8763 246 8765 18303
spec 9365 51 9368
subst 18298 18299 18065 18304 18305
s 246
= 1 18297
+ 246 0
s 18309
+ 9084 0
s 18311
= 18312 208
add0 246
law 18314
refl 18310
law 18316
subst 18313 18309 246 18315 18317
addS 246 0
law 18319
subst 18298 18310 18307 18318 18320
refl 18296
law 18322
subst 18308 18296 18307 18321 18323
= 9250 208
refl 18294
law 18326
subst 18325 208 246 8792 18327
subst 18295 18307 18296 18324 18328
subst 18295 18296 18065 18306 18329
* 18294 18229
refl 18331
law 18332
subst 18293 18294 18065 18330 18333
subst 17685 18230 18067 18291 18334
subst 17685 18067 17693 18227 18335
subst 17685 17693 17695 18064 18336
subst 17681 208 5 7358 18337
mp 17675 17676 18338
intro 18339
mp 17672 2018 18340
intro 18341
gen 18342
mp 211 7351 18343
intro 18344
dne 18345
intro 18346
gen 18347
mp 377 17666 18348
intro 18349
spec 213 1 2018
mp 207 18351 5490
intro 18352
gen 18353
mp 368 18350 18354
intro 18355
imp 346 89
all 18357
= 13289 17
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 646 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
* 208 5
spec 330 18369 2018
spec 18368 17 18370
imp 654 89
all 18372
imp 18373 89
spec 18372 1 2018
imp 13296 654
* 411 1
+ 18377 5
= 18378 542
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 1032 18383
imp 18384 89
imp 18385 1041
all 18386
= 339 549
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 337 18392
imp 18393 89
= 549 348
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
imp 337 18399
imp 18400 89
imp 18394 18401
all 18402
all 18403
spec 359 127 2018
spec 18404 17 18405
spec 18387 5 18406
spec 18376 1 18407
mp 346 18408 2018
mp 355 18375 18409
intro 18410
mp 18374 2018 18411
intro 18412
gen 18413
mp 18358 18371 18414
intro 18415
dne 18416
gen 18417
gen 18418
gen 18419
mp 366 18356 18420
intro 18421
mp 345 2018 13419
intro 18423
dne 18424
mp 337 2018 18425
mp 343 2018 2018
intro 18427
intro 18428
mp 345 2018 18429
intro 18430
dne 18431
spec 494 1 2018
= 1 13432
subst 18434 339 142 2018 13440
subst 3597 339 348 13441 18435
mp 349 18433 18436
intro 18437
mp 496 2018 18438
intro 18439
gen 18440
mp 342 18432 18441
intro 18442
dne 18443
mp 352 18426 18444
intro 18445
intro 18446
gen 18447
gen 18448
gen 18449
gen 18450
mp 360 18422 18451
intro 18452
= 319 183
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 317 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 329 18463
all 18464
= 7364 0
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
imp 7362 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
ind 329
+ 58 0
= 18477 0
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 250 18482
imp 18483 89
spec 18473 0 2018
mp 250 2018 16974
* 208 0
+ 18487 0
= 18488 0
spec 18479 0 2018
* 6 0
+ 18491 0
= 18492 1
mul0 208
law 18494
add0 18487
law 18496
subst 18493 18487 0 18495 18497
mp 18489 18490 18498
intro 18499
mp 18481 18486 18500
intro 18501
mp 18484 18485 18502
intro 18503
mp 18475 18476 18504
+ 601 5
= 18506 313
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
imp 2897 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
mp 323 2018 2018
intro 18517
intro 18518
mp 325 2018 18519
intro 18520
dne 18521
+ 13470 5
= 18523 591
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
imp 2973 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
= 6 313
imp 18534 89
= 9184 591
imp 18536 89
all 18537
imp 18538 89
+ 601 183
= 18540 313
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18539 18545
imp 18546 89
spec 18531 6 2018
imp 9842 89
imp 18549 9280
imp 3534 18550
spec 225 6 2018
spec 18551 313 18552
mp 10047 18553 2018
mp 18535 18554 2018
mp 18539 2018 18555
+ 318 6
= 18557 183
spec 18542 1 2018
+ 598 183
= 18560 1
s 319
s 13462
= 18563 208
refl 18562
law 18565
subst 18564 319 17 2018 18566
addS 318 5
law 18568
subst 18561 18562 183 18567 18569
mp 18558 18559 18570
intro 18571
mp 18544 18556 18572
intro 18573
mp 18547 18548 18574
intro 18575
mp 18533 2018 18576
intro 18577
+ 601 0
= 18579 313
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 12044 18584
imp 18585 89
spec 18531 0 2018
spec 250 127 2018
mp 12044 2018 18588
* 313 208
+ 18590 0
= 18591 183
spec 18581 208 2018
+ 13876 0
= 18594 1
+ 318 313
= 13722 1
+ 64 1
+ 64 183
= 18598 18599
= 1 591
= 1 183
refl 6
law 18603
subst 18602 6 313 2018 18604
refl 313
law 18606
subst 18601 313 6 18605 18607
+ 58 6
refl 18609
law 18610
subst 18600 6 313 18608 18611
subst 18597 18557 183 18570 18612
mulS 313 1
law 18614
add0 18590
law 18616
subst 18595 18590 18596 18615 18617
subst 18595 18596 183 18613 18618
mp 18592 18593 18619
intro 18620
mp 18583 18589 18621
intro 18622
mp 18586 18587 18623
intro 18624
mp 18533 2018 18625
intro 18626
mp 18535 18578 18627
intro 18628
dne 18629
mp 18533 2018 18630
intro 18631
gen 18632
mp 322 18522 18633
intro 18634
dne 18635
intro 18636
mp 325 2018 13613
intro 18638
dne 18639
mp 317 18637 18640
mp 18516 2018 18641
intro 18642
gen 18643
mp 328 2018 18644
intro 18645
dne 18646
intro 18647
gen 18648
mp 18465 18505 18649
gen 18650
mp 331 18453 18651
intro 18652
imp 9285 298
imp 259 18654
all 18655
imp 18656 302
imp 18657 89
imp 18658 89
imp 259 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 310 18664
all 18665
imp 1479 298
imp 259 18667
all 18668
imp 18669 215
imp 18670 89
imp 18671 89
imp 259 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
ind 310
= 59 183
imp 18679 89
all 18680
imp 18681 89
imp 1479 18682
imp 259 18683
all 18684
imp 117 89
imp 18685 18686
imp 18687 89
imp 18688 89
imp 250 18689
imp 18690 89
spec 18675 208 2018
= 246 0
imp 18693 89
all 18694
imp 18695 89
spec 196 0 2018
spec 2261 1 2262
spec 2260 0 18698
mp 259 18699 2018
mp 1479 18700 2018
mp 18696 18697 18701
intro 18702
dne 18703
intro 18704
intro 18705
gen 18706
mp 18685 2018 18707
mp 117 18708 13271
intro 18709
mp 18688 18486 18710
intro 18711
mp 18691 18692 18712
intro 18713
mp 18677 18678 18714
= 8 591
imp 18716 89
all 18717
imp 18718 89
imp 18719 298
imp 259 18720
all 18721
imp 18722 2082
imp 18723 89
imp 18724 89
imp 259 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
* 5 183
= 246 18731
imp 18732 89
all 18733
imp 18734 89
* 17 313
= 59 18736
imp 18737 89
all 18738
imp 18739 89
imp 9285 18740
imp 259 18741
all 18742
= 128 18731
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
imp 18743 18748
imp 18749 89
imp 18750 89
imp 18735 18751
imp 18752 89
spec 18728 9442 2018
spec 266 1 2018
spec 265 6 18755
mp 259 18756 2018
spec 250 5 2018
mp 7311 18757 18758
mp 18735 2018 18759
imp 18602 89
spec 3883 183 3885
imp 393 446
imp 259 18763
spec 18764 1 2018
mp 259 18765 2018
spec 281 17 4675
spec 224 183 8486
mp 9285 18768 2018
mp 18761 18769 2018
mp 317 18767 18770
mp 294 18766 18771
mp 298 18762 18772
mp 18740 2018 18773
intro 18774
= 64 18731
spec 18738 5 2018
= 3778 18736
subst 1205 1 183 2018 2078
* 1 313
= 318 18780
spec 66 183 2018
spec 18781 5 18782
subst 18778 183 1 18779 18783
mp 18776 18777 18784
intro 18785
mp 18740 2018 18786
intro 18787
mp 18761 18775 18788
intro 18789
dne 18790
intro 18791
intro 18792
gen 18793
mp 18743 2018 18794
= 8 18731
imp 18796 89
all 18797
imp 18798 89
spec 8557 1 8558
spec 14116 9442 18800
mp 136 18801 2018
spec 289 1 2018
spec 288 6 18803
mp 7311 18804 18758
mp 18799 18802 18805
mp 18747 18795 18806
intro 18807
mp 18750 18760 18808
intro 18809
mp 18753 18754 18810
intro 18811
intro 18812
mp 136 2018 2018
intro 18814
intro 18815
mp 303 2018 18816
intro 18817
dne 18818
mp 136 18813 18819
intro 18820
mp 301 2018 2018
intro 18822
intro 18823
mp 303 2018 18824
intro 18825
dne 18826
mp 301 18821 18827
intro 18828
mp 304 2018 2018
intro 18830
intro 18831
mp 306 2018 18832
intro 18833
dne 18834
mp 304 18829 18835
intro 18836
mp 306 2018 12763
intro 18838
dne 18839
mp 259 18837 18840
intro 18841
mp 307 18842 2018
mp 18730 2018 18843
intro 18844
gen 18845
mp 309 2018 18846
intro 18847
dne 18848
intro 18849
gen 18850
mp 18666 18715 18851
gen 18852
mp 312 18653 18853
intro 18854
+ 3898 1
= 18856 69
imp 18857 89
all 18858
imp 18859 89
= 25 3898
imp 18861 89
all 18862
imp 18863 89
= 128 15391
imp 18865 89
all 18866
imp 18867 89
+ 15391 1
= 18869 5
imp 18870 89
all 18871
imp 18872 89
imp 18873 136
imp 18868 18874
spec 14117 9382 14118
spec 18875 59 18876
= 5 9382
spec 13976 9382 13977
= 1 3898
refl 9382
law 18881
subst 18880 9382 5 8082 18882
mp 18878 18879 18883
mp 18864 18877 18884
= 18869 163
imp 18886 89
all 18887
imp 18888 89
imp 259 18889
imp 2637 18890
= 162 761
imp 18892 89
all 18893
imp 18894 89
imp 123 18895
imp 8264 18896
all 18897
spec 8193 5 8194
spec 18898 51 18899
spec 18891 1 18900
mp 4567 18901 4589
mp 259 18902 2018
mp 18860 18885 18903
intro 18904
gen 18905
gen 18906
mp 290 18855 18907
intro 18908
+ 2158 1
= 18910 8766
imp 18911 89
all 18912
imp 18913 89
= 6854 18
imp 18915 89
all 18916
imp 18917 89
imp 18918 14114
all 18919
spec 181 5 2018
spec 18920 1 18921
spec 179 51 18922
= 184 8766
imp 18924 89
all 18925
imp 18926 89
= 18910 183
imp 18928 89
all 18929
imp 18930 89
+ 2163 1
= 18932 313
imp 18933 89
all 18934
imp 18935 89
= 18932 5
imp 18937 89
all 18938
imp 18939 89
imp 3534 18940
imp 18936 18941
+ 9096 1
= 18943 17
imp 18944 89
all 18945
imp 18946 89
= 18943 5
imp 18948 89
all 18949
imp 18950 89
imp 123 18951
imp 18947 18952
all 18953
spec 140 8766 2018
spec 18954 6 18955
spec 18942 8763 18956
= 8766 6
imp 9844 18940
spec 125 8766 2018
spec 18959 6 18960
subst 18602 6 9084 9855 18604
subst 9844 9084 6 18962 9692
mp 18958 18961 18963
mp 18931 18957 18964
= 7 8766
imp 18966 89
all 18967
imp 18968 89
spec 8006 8763 8011
mp 188 18970 2018
= 208 8763
spec 8758 8763 8759
subst 8767 8763 246 8765 8782
subst 8757 246 8763 18974 8792
mp 18972 18973 18975
mp 18969 18971 18976
mp 18927 18965 18977
mp 18914 18923 18978
intro 18979
gen 18980
gen 18981
mp 283 18909 18982
intro 18983
= 1620 378
imp 18985 89
all 18986
imp 18987 89
* 127 64
= 18989 69
spec 18986 64 2018
* 142 1069
= 18992 1
* 268 5
* 761 17
= 18995 3778
refl 18994
law 18997
subst 18996 268 17 2018 18998
= 1 18995
spec 4498 5 4499
subst 19000 18994 18989 19001 18998
subst 18993 18994 69 18999 19002
mp 18990 18991 19003
intro 19004
mp 18988 2018 19005
intro 19006
gen 19007
mp 271 2018 19008
intro 19009
dne 19010
intro 19011
gen 19012
gen 19013
gen 19014
mp 280 18984 19015
intro 19016
+ 1233 1
= 19018 69
imp 19019 89
all 19020
imp 19021 89
= 19018 5
imp 19023 89
all 19024
imp 19025 89
imp 19026 259
imp 1237 19027
spec 2261 1233 2262
spec 19028 59 19029
= 51 1233
imp 3691 259
spec 125 51 2018
spec 19032 1233 19033
mp 19031 19034 9551
mp 1237 19030 19035
= 19018 163
imp 19037 89
all 19038
imp 19039 89
imp 259 19040
imp 523 19041
= 14163 761
imp 19043 89
all 19044
imp 19045 89
imp 123 19046
imp 389 19047
all 19048
spec 14178 5 14179
spec 19049 51 19050
spec 19042 1 19051
mp 255 19052 2018
mp 259 19053 2018
mp 19022 19036 19054
intro 19055
intro 19056
gen 19057
gen 19058
mp 267 19017 19059
intro 19060
gen 7319
mp 251 19061 19062
intro 19063
= 236 235
= 235 2508
imp 19066 4727
imp 8164 19067
= 2508 236
imp 19069 767
imp 14114 19070
all 19071
spec 241 5 2018
spec 19072 17 19073
spec 19068 1 19074
mp 405 19075 8202
* 127 6
= 1 19077
refl 235
law 19079
subst 19078 235 236 2018 19080
mp 19065 19076 19081
subst 1399 5 17 19082 3704
mp 37 2018 19083
intro 19084
imp 147 2511
imp 6873 2515
all 19087
spec 241 17 2018
spec 19088 5 19089
spec 19086 1 19090
mp 132 19091 2018
mp 237 19092 2018
mp 37 2018 19093
intro 19094
mp 8198 19085 19095
intro 19096
dne 19097
intro 19098
gen 19099
gen 19100
gen 19101
mp 245 19064 19102
intro 19103
= 9442 0
= 142 143
= 1 9099
refl 2168
law 19108
subst 19107 2168 127 5042 19109
subst 19106 0 1 5488 19110
subst 6963 128 17 2018 19111
intro 19112
= 18598 0
= 15224 0
imp 19115 206
spec 233 64 2018
spec 19116 1 19117
+ 1069 5
= 19119 1
= 1 18731
mulS 1 5
law 19122
refl 9442
law 19124
subst 19121 9442 18598 19123 19125
subst 19120 9442 0 2018 19126
mp 19114 19118 19127
mp 206 19113 19128
intro 19129
+ 19077 9442
+ 19077 0
= 19131 19132
+ 1 18731
= 19134 8769
= 18731 0
imp 19135 19136
+ 1 18736
= 19138 13
= 18736 5
imp 19139 19140
all 19141
spec 46 9442 2018
spec 19142 0 19143
spec 19137 19077 19144
* 142 183
+ 19146 18731
= 19147 1
* 128 6
* 6725 183
= 19150 1
* 17 6
* 127 183
= 19153 1
+ 19146 0
= 1 19155
add0 19077
law 19157
refl 19132
law 19159
subst 19156 19132 19077 19158 19160
= 1 19146
refl 19077
law 19163
subst 19162 19077 19152 2018 19164
subst 19154 19077 19132 19161 19165
= 19150 9859
refl 19149
law 19168
subst 19167 128 17 2018 19169
subst 19151 19152 19132 19166 19170
+ 2523 127
+ 64 19172
+ 1 19173
= 1 19150
* 2159 9084
+ 5 142
* 19177 2155
= 19178 1
+ 1 64
+ 19180 19172
+ 17220 1
+ 5 15224
= 19182 19183
spec 22 64 14555
spec 19184 19172 19185
* 1 9084
* 127 9084
+ 19187 19188
* 5 2155
* 142 2155
+ 19190 19191
= 19192 1
+ 19180 19188
+ 17220 19191
= 19195 19182
= 19191 1
+ 127 2523
spec 5963 2523 5964
+ 15391 163
+ 3930 161
= 19201 1
+ 127 163
+ 142 161
= 19204 143
refl 19203
law 19206
subst 19205 163 2523 2528 19207
= 19201 9074
spec 53 127 2018
refl 19200
law 19211
subst 19209 15391 127 19210 19212
subst 19202 19203 19198 19208 19213
* 142 246
+ 3930 1620
= 19215 19216
spec 17287 51 17288
spec 19217 5 19218
subst 19197 19200 19198 19214 19219
subst 19197 19198 19172 19199 19220
refl 19194
law 19222
subst 19196 19188 19172 19221 19223
+ 1 19191
= 19192 19225
= 19190 1
+ 52 64
+ 9382 1069
+ 1 1069
= 19229 19230
refl 19228
law 19232
subst 19231 52 1 9386 19233
spec 9392 5 9394
subst 19227 19228 19180 19234 19235
refl 19189
law 19237
subst 19226 19187 19180 19236 19238
subst 19193 19194 19181 19224 19239
* 19177 1
+ 59 1620
= 19241 19242
spec 79 127 14676
spec 19243 9084 19244
subst 19179 19189 19181 19240 19245
subst 19179 19181 19174 19186 19246
* 2159 6
* 19177 183
= 19249 19241
refl 19248
law 19251
subst 19250 6 9084 9855 19252
spec 5963 1 5964
subst 19167 128 2159 19254 19169
subst 19151 19248 19176 19253 19255
subst 19151 19176 19174 19247 19256
subst 19175 19149 19174 19257 19169
+ 19172 19180
+ 945 142
+ 19260 17220
= 19261 1
+ 64 127
+ 1 19263
+ 2523 19264
+ 1069 142
+ 5 19266
+ 945 19267
= 19268 1
+ 2523 19263
+ 1 19270
+ 945 19266
+ 5 19272
= 19273 8
+ 945 15224
+ 1069 8919
= 19275 19276
spec 17393 64 17394
spec 19277 127 19278
refl 19271
law 19280
subst 19274 19270 19173 19279 19281
spec 17393 1 17394
spec 16471 19263 19283
subst 19269 19271 19174 19282 19284
+ 127 19180
+ 2523 19286
+ 142 17220
+ 945 19288
= 19289 8919
= 19288 1
+ 127 64
+ 1 19292
+ 142 1069
+ 5 19294
= 19295 8
spec 5963 64 5964
refl 19293
law 19298
subst 19296 19292 19263 19297 19299
spec 14998 64 14999
subst 19291 19293 19264 19300 19301
refl 19287
law 19303
subst 19290 19286 19264 19302 19304
+ 19260 1
+ 945 143
= 19306 19307
+ 4048 5
+ 19309 1
= 19310 17389
all 19311
spec 23 2523 2018
spec 19312 127 19313
spec 19308 19180 19314
subst 19262 19287 19265 19305 19315
subst 19262 19265 19174 19285 19316
+ 19172 9442
+ 19260 18731
= 19319 19306
= 18731 1
= 18731 59
subst 19322 6 9084 9855 19125
subst 19321 19187 19180 19236 19323
refl 19318
law 19325
subst 19320 9442 19180 19324 19326
= 19147 19134
= 19146 1
= 19146 1620
subst 19330 6 9084 9855 19164
subst 19329 19188 19172 19221 19331
refl 19131
law 19333
subst 19328 19077 19172 19332 19334
subst 19148 19318 19259 19327 19335
subst 19148 19259 19174 19317 19336
subst 19148 19174 19149 19258 19337
subst 19148 19149 19132 19171 19338
mp 19133 19145 19339
mp 19105 19130 19340
mp 2510 2018 19341
intro 19342
gen 19343
mp 131 2018 19344
intro 19345
dne 19346
intro 19347
intro 19348
gen 19349
gen 19350
gen 19351
mp 242 19104 19352
intro 19353
+ 5 208
= 19355 0
= 208 0
imp 19356 19357
imp 232 19358
all 19359
= 8769 0
imp 19361 5468
ind 232
mp 19362 19363 5484
= 9 0
nz 8
law 19366
s 18
= 19368 1
+ 17 6
= 1 19370
addS 5 1
law 19372
refl 19355
law 19374
subst 19371 19355 9 19373 19375
subst 19369 19355 0 2018 19376
mp 19365 19367 19377
intro 19378
dne 19379
intro 19380
intro 19381
gen 19382
mp 19360 19364 19383
gen 19384
mp 234 19354 19385
intro 19386
spec 8009 1 8010
spec 3536 5 19388
spec 13131 1 13132
mp 123 19390 2018
mp 202 19391 2018
mp 201 19389 19392
mp 219 19393 2018
mp 8670 8671 19394
intro 19395
dne 19396
intro 19397
intro 19398
gen 19399
gen 19400
mp 230 19387 19401
intro 19402
mp 207 18351 2018
spec 1292 1 2018
+ 591 5
= 19406 1
= 1 148
refl 150
law 19409
subst 19408 150 17 2018 19410
subst 1501 17 150 19411 2503
= 19406 143
+ 51 2159
+ 127 208
+ 142 6
= 1 19416
= 19416 1
+ 127 246
+ 142 9084
= 19420 1
+ 51 128
+ 51 6725
= 19423 246
refl 19422
law 19425
subst 19424 128 2159 19254 19426
+ 142 246
+ 51 143
= 19428 19429
spec 14988 51 14989
spec 19430 1 19431
subst 19421 19422 19414 19427 19432
= 19416 143
refl 19415
law 19435
subst 19434 208 246 8792 19436
subst 19418 19419 19414 19433 19437
subst 19417 19415 19414 19438 19436
+ 9060 1
+ 9062 5
= 19441 1
+ 9062 1
= 19443 19429
spec 9366 127 9367
spec 19444 1 19445
subst 19442 19422 19414 19427 19446
= 19406 13
refl 695
law 19449
subst 19448 313 9060 9111 19450
subst 19407 19440 19414 19447 19451
subst 19407 19414 19415 19439 19452
subst 19413 208 5 7358 19453
subst 19407 150 17 19412 19454
mp 3527 19405 19455
intro 19456
mp 1294 2018 19457
intro 19458
gen 19459
mp 211 19404 19460
intro 19461
dne 19462
mp 3530 2018 19463
intro 19464
= 127 128
= 1 2168
refl 2166
law 19468
subst 19467 2166 17 2172 19469
subst 19466 0 1 5488 19470
subst 5211 25 5 2018 19471
mp 37 2018 19472
intro 19473
dne 19474
mp 3530 2018 19475
intro 19476
mp 207 19465 19477
intro 19478
dne 19479
mp 3530 2018 19480
intro 19481
gen 19482
mp 122 2018 19483
intro 19484
dne 19485
intro 19486
intro 19487
gen 19488
gen 19489
mp 226 19403 19490
intro 19491
= 8 183
imp 19493 89
all 19494
imp 19495 89
imp 1160 19496
all 19497
imp 221 19498
all 19499
imp 112 89
imp 19501 1479
all 19502
ind 221
mp 112 2018 5421
intro 19505
dne 19506
intro 19507
gen 19508
mp 19503 19504 19509
spec 189 17 7760
spec 8199 1 2018
imp 665 12066
spec 190 17 2018
spec 19513 1 19514
mp 136 19515 2018
subst 2106 208 5 7358 19516
mp 3530 2018 19517
intro 19518
mp 302 19512 19519
mp 294 19511 19520
subst 18719 208 5 7358 19521
mp 4598 2018 19522
intro 19523
gen 19524
mp 211 19404 19525
intro 19526
dne 19527
mp 19496 2018 19528
intro 19529
spec 112 6 2018
subst 9285 0 1 5488 19531
mp 19496 2018 19532
intro 19533
mp 207 19530 19534
intro 19535
dne 19536
intro 19537
gen 19538
intro 19539
gen 19540
mp 19500 19510 19541
mp 222 19492 19542
intro 19543
imp 19357 89
= 6 208
imp 19546 89
all 19547
imp 19548 89
imp 19545 19549
imp 213 19550
all 19551
imp 5468 89
= 0 208
imp 19554 89
all 19555
imp 19556 89
imp 19553 19557
ind 213
mp 5468 2018 4699
intro 19560
dne 19561
intro 19562
mp 19558 19559 19563
= 208 208
spec 19547 1 2018
refl 208
law 19567
mp 19565 19566 19568
intro 19569
intro 19570
intro 19571
gen 19572
mp 19552 19564 19573
mp 214 19544 19574
intro 19575
mp 201 19389 2018
spec 125 1 2018
spec 124 5 19578
subst 1399 5 1 2018 3704
mp 1205 19579 19580
mp 219 19577 19581
mp 8670 8671 19582
intro 19583
intro 19584
gen 19585
gen 19586
mp 205 19576 19587
intro 19588
nz 1
law 19590
= 19355 5878
+ 1 6
= 19593 8769
= 6 0
imp 19594 19595
+ 1 183
= 19597 13
= 183 5
imp 19598 19599
all 19600
spec 46 208 2018
spec 19601 0 19602
spec 19596 5 19603
= 19370 1
= 1 2166
refl 5878
law 19607
subst 19606 5878 5 5880 19608
subst 16985 5 5878 19609 2018
+ 17 9084
= 19611 1
spec 9681 1 9687
subst 19612 9364 16982 16992 19613
= 19370 25
subst 19615 208 246 8792 19375
subst 19605 15985 16982 19614 19616
subst 19605 16982 7 17000 19617
subst 19605 7 5878 19610 19618
mp 19592 19604 19619
mp 19357 19591 19620
mp 89 2018 19621
intro 19622
gen 19623
mp 194 2018 19624
intro 19625
dne 19626
intro 19627
gen 19628
mp 197 19589 19629
intro 19630
spec 8002 1 2018
+ 313 5
= 19633 208
= 1 150
refl 25
law 19636
subst 19635 25 5 2018 19637
subst 1399 5 25 19638 3704
= 19633 1
+ 51 42
s 25
s 150
= 1 19643
= 19643 1
+ 42 51
+ 6345 51
= 19647 1
+ 1 2155
spec 15986 17 15988
+ 1 2158
+ 5 2163
= 19652 8
refl 19651
law 19654
subst 19653 2158 2155 2162 19655
+ 6345 1
= 19657 9683
spec 22 17 14555
spec 19658 51 19659
subst 19648 19651 19649 19656 19660
subst 19648 19649 19641 19650 19661
s 42
= 1 19647
+ 42 0
s 19665
+ 6345 0
s 19667
= 19668 208
add0 42
law 19670
refl 19666
law 19672
subst 19669 19665 42 19671 19673
addS 42 0
law 19675
subst 19648 19666 19663 19674 19676
refl 19646
law 19678
subst 19664 19646 19663 19677 19679
= 19643 208
refl 19642
law 19682
subst 19681 25 42 6380 19683
subst 19645 19663 19646 19680 19684
subst 19645 19646 19641 19662 19685
subst 19644 19642 19641 19686 19683
+ 9060 5
= 19688 1
+ 51 150
= 19690 246
refl 9680
law 19692
subst 19691 25 42 6380 19693
= 19440 19422
spec 9366 17 9367
spec 19695 1 19696
subst 19689 9680 19641 19694 19697
= 19633 13
refl 184
law 19700
subst 19699 183 2155 2190 19701
subst 19640 9800 19641 19698 19702
subst 19640 19641 19642 19687 19703
subst 19634 25 5 19639 19704
mp 185 19632 19705
intro 19706
mp 8004 2018 19707
intro 19708
gen 19709
mp 122 2018 19710
intro 19711
dne 19712
intro 19713
gen 19714
gen 19715
mp 191 19631 19716
intro 19717
spec 145 1 2018
+ 128 5
= 19720 18
= 6854 128
= 6725 127
imp 19722 19723
= 12287 8
= 12286 5
imp 19725 19726
all 19727
spec 40 128 2018
spec 19728 17 19729
spec 19724 5 19730
+ 6725 17
= 19732 1
+ 1 6345
+ 148 5
= 1 19735
= 19735 1
+ 6644 5
= 19738 1
+ 5 2159
spec 32 127 14848
+ 17 6725
= 19742 25
refl 9683
law 19744
subst 19743 128 2159 19254 19745
+ 6644 1
+ 17 143
= 19747 19748
spec 9700 127 9701
spec 19749 1 19750
subst 19739 9683 19740 19746 19751
subst 19739 19740 19734 19741 19752
= 19735 13
refl 174
law 19755
subst 19754 150 6345 6669 19756
subst 19737 19657 19734 19753 19757
subst 19736 174 19734 19758 19756
+ 2159 5
+ 19177 17
= 19761 1
+ 1 150
+ 5 148
= 19764 8
refl 19763
law 19766
subst 19765 150 6345 6669 19767
+ 19177 1
= 19769 14997
spec 22 127 14555
spec 19770 5 19771
subst 19762 19763 19734 19768 19772
= 19732 42
refl 19720
law 19775
subst 19774 128 2159 19254 19776
subst 19733 19760 19734 19773 19777
subst 19733 19734 174 19759 19778
subst 19733 174 18 2018 19779
mp 19721 19731 19780
mp 129 19719 19781
intro 19782
mp 147 2018 19783
intro 19784
gen 19785
mp 177 2018 19786
intro 19787
dne 19788
intro 19789
gen 19790
gen 19791
gen 19792
mp 182 19718 19793
intro 19794
= 9001 161
imp 19796 89
all 19797
imp 19798 89
= 9013 4351
imp 19800 89
all 19801
imp 19802 89
+ 2523 1620
+ 4351 19804
= 19805 161
spec 19801 19804 2018
+ 945 64
+ 8867 19808
= 19809 3863
= 1 14406
refl 505
law 19812
subst 19811 505 142 2018 19813
subst 2401 142 505 19814 12207
* 14406 5
+ 945 19816
+ 8867 19817
* 14406 1
= 19818 19819
= 1 6725
refl 128
law 19822
subst 19821 128 17 2018 19823
subst 1501 17 128 19824 2503
= 19818 1
+ 2523 4048
+ 4368 19827
+ 64 19828
* 505 128
* 14406 6725
= 1 19831
= 19831 1
+ 5 394
* 19834 2159
+ 17 542
* 19836 19177
= 19837 1
+ 64 2523
+ 4368 4048
+ 19839 19840
+ 1069 945
+ 6096 4058
+ 19842 19843
= 19844 1
+ 2523 19840
+ 64 19846
+ 945 19843
+ 1069 19848
= 19849 15224
+ 945 14487
+ 6096 8919
= 19851 19852
spec 17393 4368 17394
spec 19853 4048 19854
refl 19847
law 19856
subst 19850 19846 19828 19855 19857
+ 19842 1
= 19859 19276
spec 15338 2523 15339
spec 19860 19840 19861
subst 19845 19847 19829 19858 19862
* 5 2159
* 394 2159
+ 19864 19865
* 17 19177
* 542 19177
+ 19867 19868
= 19869 1
+ 19839 19865
+ 19842 19868
= 19872 19859
= 19868 1
+ 1588 4351
+ 4211 8867
= 19876 1
+ 4368 4351
+ 6096 8867
= 19879 14487
spec 15060 127 15061
refl 19878
law 19882
subst 19880 4351 4048 19881 19883
+ 1 8867
= 19876 19885
refl 19875
law 19887
subst 19886 1588 4368 15062 19888
subst 19877 19878 19840 19884 19889
* 542 8
+ 4211 2997
= 19891 19892
spec 7145 1 7146
spec 19893 127 19894
subst 19874 19875 19840 19890 19895
refl 19871
law 19897
subst 19873 19865 19840 19896 19898
+ 1 19868
= 19869 19900
= 19867 1
+ 59 2523
+ 69 945
= 19904 8920
refl 19903
law 19906
subst 19905 59 64 3781 19907
spec 14620 1 14621
spec 72 127 19909
subst 19902 19903 19839 19908 19910
refl 19866
law 19912
subst 19901 19864 19839 19911 19913
subst 19870 19871 19841 19899 19914
* 19836 1
+ 70 2997
= 19916 19917
* 150 1
+ 268 59
= 19919 19920
all 19921
spec 80 5 2018
spec 19922 394 19923
spec 19918 2159 19924
subst 19838 19866 19841 19915 19925
subst 19838 19841 19829 19863 19926
* 19834 128
* 19836 6725
= 19929 19916
refl 19928
law 19931
subst 19930 128 2159 19254 19932
* 1 6725
= 19831 19934
spec 6449 5 6450
refl 19830
law 19937
subst 19935 505 19834 19936 19938
subst 19833 19928 19835 19933 19939
subst 19833 19835 19829 19927 19940
subst 19832 19830 19829 19941 19938
+ 4368 2523
+ 64 19943
+ 4048 19944
+ 6096 945
+ 1069 19946
+ 4058 19947
= 19948 1
+ 4048 19943
+ 64 19950
+ 4058 19946
+ 1069 19952
= 19953 15224
= 19952 1
+ 4048 2523
+ 4368 19956
+ 4058 945
+ 6096 19958
= 19959 14487
+ 4058 1
+ 1 4058
= 19961 19962
spec 15 4048 2018
spec 19963 2523 19964
refl 19957
law 19966
subst 19960 19956 19827 19965 19967
+ 4058 14487
+ 6096 19961
= 19969 19970
+ 4161 8
+ 4161 1
+ 5 19973
= 19972 19974
all 19975
spec 34 4048 2018
spec 19976 4368 19977
spec 19971 2523 19978
subst 19955 19957 19828 19968 19979
refl 19951
law 19981
subst 19954 19950 19828 19980 19982
+ 4058 15224
+ 1069 19961
= 19984 19985
spec 19976 64 19977
spec 19986 19943 19987
subst 19949 19951 19829 19983 19988
* 505 1
+ 2523 19990
+ 4048 19991
+ 4058 19817
= 19993 19961
= 19817 1
+ 64 4368
+ 2523 19996
+ 1069 6096
+ 945 19998
= 19999 1
+ 2523 4368
+ 64 20001
+ 945 6096
+ 1069 20003
= 20004 15224
spec 8921 4368 8922
refl 20002
law 20007
subst 20005 20001 19943 20006 20008
spec 19277 4368 19278
subst 20000 20002 19944 20009 20010
= 19817 8919
= 19816 1
* 19834 1
* 19836 5
= 20015 1
+ 59 1588
+ 69 4211
= 20018 1
+ 64 1588
+ 1069 4211
= 20021 15224
refl 20020
law 20023
subst 20022 1588 4368 15062 20024
= 20018 7114
refl 20017
law 20027
subst 20026 59 64 3781 20028
subst 20019 20020 19996 20025 20029
spec 19918 1 19924
subst 20016 20017 19996 20030 20031
= 19816 64
refl 19990
law 20034
subst 20033 505 19834 19936 20035
subst 20013 20014 19996 20032 20036
refl 19991
law 20038
subst 20012 19990 19996 20037 20039
subst 19995 19997 19944 20011 20040
refl 19992
law 20042
subst 19994 19991 19944 20041 20043
+ 1 19817
= 19818 20045
+ 4351 19991
refl 20047
law 20048
subst 20046 4351 4048 19881 20049
subst 19826 19992 19945 20044 20050
subst 19826 19945 19829 19989 20051
subst 19826 19829 19830 19942 20052
subst 19820 128 17 19825 20053
subst 19810 505 142 19815 20054
mp 19806 19807 20055
intro 20056
mp 19803 2018 20057
intro 20058
gen 20059
mp 131 2018 20060
intro 20061
dne 20062
mp 19799 2018 20063
intro 20064
gen 20065
mp 146 2018 20066
intro 20067
dne 20068
intro 20069
intro 20070
gen 20071
gen 20072
gen 20073
gen 20074
mp 173 19795 20075
intro 20076
+ 394 127
+ 20078 1
= 20079 148
imp 20080 89
all 20081
imp 20082 89
+ 542 142
+ 20084 1
= 20085 20078
imp 20086 89
all 20087
imp 20088 89
+ 20078 8
= 20090 148
spec 20087 8 2018
+ 20084 18
= 20093 2159
+ 14406 1
= 20093 20095
= 20093 1
+ 127 394
+ 5 20098
+ 1 20099
+ 505 128
+ 14406 6725
= 1 20102
= 20102 1
+ 19834 2159
+ 19836 19177
= 20106 1
+ 1 20098
+ 5 20108
spec 32 20098 14848
+ 394 2159
+ 5 20111
+ 542 19177
+ 17 20113
= 20114 25
= 20113 1
+ 1 20078
+ 5 20084
= 20118 8
spec 6449 127 6450
refl 20117
law 20121
subst 20119 20078 20098 20120 20122
+ 549 8
+ 5 6578
= 20124 20125
all 20126
spec 34 394 2018
spec 20127 1 20128
spec 6336 127 20129
subst 20116 20117 20108 20123 20130
refl 20112
law 20132
subst 20115 20111 20108 20131 20133
+ 19836 1
+ 17 3094
= 20135 20136
spec 9700 394 9701
spec 20137 2159 20138
subst 20107 20112 20109 20134 20139
subst 20107 20109 20100 20110 20140
+ 19834 128
+ 19836 6725
= 20143 20135
refl 20142
law 20145
subst 20144 128 2159 19254 20146
+ 1 6725
= 20102 20148
refl 20101
law 20150
subst 20149 505 19834 19936 20151
subst 20104 20142 20105 20147 20152
subst 20104 20105 20100 20141 20153
subst 20103 20101 20100 20154 20151
+ 20098 13
+ 142 542
+ 20157 6793
= 20158 1
+ 1 19834
+ 127 20160
+ 5 19836
+ 142 20162
= 20163 1
+ 127 19834
+ 1 20165
+ 142 19836
+ 5 20167
= 20168 8
+ 142 25
= 20170 19748
spec 14988 5 14989
spec 20171 394 20172
refl 20166
law 20174
subst 20169 20165 20099 20173 20175
spec 14998 19834 14999
subst 20164 20166 20100 20176 20177
+ 394 13
+ 127 20179
+ 542 6793
+ 142 20181
= 20182 143
= 20181 1
+ 1 505
+ 5 14406
= 20186 8
refl 20185
law 20188
subst 20187 505 19834 19936 20189
spec 6336 5 20129
subst 20184 20185 20160 20190 20191
refl 20180
law 20193
subst 20183 20179 20160 20192 20194
+ 20157 1
+ 142 3094
= 20196 20197
= 6865 14985
all 20199
spec 23 127 2018
spec 20200 394 20201
spec 20198 13 20202
subst 20159 20180 20161 20195 20203
subst 20159 20161 20100 20178 20204
+ 20098 8
+ 20157 18
= 20207 20196
refl 20206
law 20209
subst 20208 8 13 6815 20210
+ 1 18
= 20093 20212
refl 20090
law 20214
subst 20213 20078 20098 20120 20215
subst 20097 20206 20156 20211 20216
subst 20097 20156 20100 20205 20217
subst 20097 20100 20101 20155 20218
subst 20096 128 17 19825 20219
subst 20094 505 142 19815 20220
mp 20091 20092 20221
intro 20222
mp 20089 2018 20223
intro 20224
gen 20225
mp 131 2018 20226
intro 20227
dne 20228
mp 20083 2018 20229
intro 20230
gen 20231
mp 146 2018 20232
intro 20233
dne 20234
intro 20235
intro 20236
gen 20237
gen 20238
gen 20239
gen 20240
mp 160 20077 20241
intro 20242
= 14996 17
spec 8183 8 2018
+ 394 18
= 20246 1
= 20246 13
= 1 12286
subst 20249 6725 127 2018 12427
subst 2329 127 6725 20250 11507
+ 1 19177
+ 12286 5
= 1 20253
= 20253 1
+ 12611 5
= 20256 1
+ 5 5962
spec 32 142 14848
+ 17 505
= 20260 25
spec 6088 1 6089
refl 14997
law 20263
subst 20261 143 5962 20262 20264
+ 12611 1
+ 17 3083
= 20266 20267
spec 9700 142 9701
spec 20268 1 20269
subst 20257 14997 20258 20265 20270
subst 20257 20258 20252 20259 20271
= 20253 13
spec 6088 5 6089
refl 6854
law 20275
subst 20273 6725 19177 20274 20276
subst 20255 19769 20252 20272 20277
subst 20254 6854 20252 20278 20276
+ 142 13
+ 394 6793
= 20281 1
+ 5 12286
= 20283 8
refl 20148
law 20285
subst 20284 6725 19177 20274 20286
spec 6337 1 6338
spec 14987 5 20288
subst 20282 20148 20252 20287 20289
= 20246 3083
refl 14996
law 20292
subst 20291 8 13 6815 20293
subst 20247 20280 20252 20290 20294
subst 20247 20252 6854 20279 20295
subst 20248 6725 127 20251 20296
subst 20247 128 17 19825 20297
mp 20244 20245 20298
intro 20299
mp 8185 2018 20300
intro 20301
gen 20302
mp 131 2018 20303
intro 20304
dne 20305
mp 14114 2018 20306
intro 20307
gen 20308
mp 131 2018 20309
intro 20310
dne 20311
intro 20312
intro 20313
gen 20314
gen 20315
gen 20316
mp 141 20243 20317
intro 20318
= 5878 1
spec 121 0 2018
= 2166 1
subst 20322 5 1 2018 5880
mp 20320 20321 20323
intro 20324
intro 20325
gen 20326
gen 20327
mp 126 20319 20328
intro 20329
= 8763 208
spec 115 51 2018
= 1 6
subst 20333 208 246 8792 19568
subst 8768 246 208 20334 8765
mp 20331 20332 20335
intro 20336
gen 20337
mp 118 20330 20338
intro 20339
spec 110 1 2018
mp 3 20341 5160
intro 20342
gen 20343
mp 113 20340 20344
intro 20345
= 8769 1
spec 105 0 2018
mp 20347 20348 8774
intro 20349
gen 20350
mp 108 20346 20351
intro 20352
* 1 0
= 20354 0
spec 100 0 2018
mul0 1
law 20357
mp 20355 20356 20358
intro 20359
gen 20360
mp 103 20353 20361
intro 20362
spec 95 1 2018
mp 56 20364 8785
intro 20365
gen 20366
mp 98 20363 20367
intro 20368
spec 90 51 2018
mp 53 20370 9386
intro 20371
gen 20372
mp 93 20369 20373
intro 20374
* 69 208
* 17 236
= 20376 20377
imp 84 20378
all 20379
* 59 0
* 5 20354
= 20381 20382
ind 84
* 69 0
= 20385 1
= 5030 70
= 1 5470
refl 20354
law 20389
subst 20388 20354 0 20358 20390
refl 5470
law 20392
subst 20387 0 20354 20391 20393
= 1 5030
mul0 5
law 20396
subst 20395 5470 0 20397 20393
subst 2496 5470 20382 20394 20398
mul0 59
law 20400
subst 20386 0 20382 20399 20401
mp 20383 20384 20402
* 378 6
= 20404 1
+ 82 69
* 378 5
+ 20407 378
= 20408 1
+ 83 69
+ 17608 378
= 20411 1
+ 59 5
* 17 20413
+ 69 17
* 127 20415
= 20416 268
= 1 19152
mulS 5 1
law 20419
refl 236
law 20421
subst 20418 236 20413 20420 20422
refl 20414
law 20424
subst 20417 20413 236 20423 20425
= 1 20416
* 127 818
+ 17608 268
= 20428 20429
spec 15403 59 15404
spec 20430 5 20431
subst 20427 20414 20410 20432 20425
subst 20412 20414 20377 20426 20433
= 20408 16798
refl 20406
law 20436
subst 20435 82 83 2018 20437
subst 20409 20410 20377 20434 20438
mulS 69 1
law 20440
subst 20405 20406 20377 20439 20441
intro 20442
gen 20443
mp 20380 20403 20444
gen 20445
gen 20446
mp 87 20375 20447
intro 20448
* 6825 5
= 20450 1
* 1 18
* 5 6825
= 20453 1
+ 3778 64
+ 2523 1069
= 20456 1
+ 70 64
+ 163 1069
= 20459 800
spec 66 1 2018
spec 65 5 20461
refl 20458
law 20463
subst 20460 64 59 20462 20464
= 20456 19230
spec 65 17 20461
refl 20455
law 20468
subst 20466 3778 70 20467 20469
subst 20457 20458 77 20465 20470
* 5 128
+ 2523 59
= 20472 20473
spec 73 17 9393
spec 20474 5 20475
subst 20454 20455 77 20471 20476
* 6825 1
* 1 6825
= 20478 20479
spec 66 18 2018
spec 20480 1 20481
subst 20451 20452 77 20477 20482
gen 20483
gen 20484
gen 20485
mp 81 20449 20486
intro 20487
* 17 19355
+ 69 235
= 20489 20490
imp 72 20491
all 20492
* 5 8769
+ 59 5470
= 20494 20495
ind 72
* 17 5878
= 20498 1
+ 59 0
+ 69 0
= 20501 818
refl 20500
law 20503
subst 20502 0 5470 20398 20504
= 1 20501
add0 59
law 20507
subst 20506 20500 59 20508 20504
subst 2283 20500 20495 20505 20509
= 20498 70
refl 20494
law 20512
subst 20511 8769 1 8774 20513
subst 20499 59 20495 20510 20514
mp 20496 20497 20515
* 127 19370
= 20517 1
* 17 9
* 127 19368
= 20520 1
+ 68 17
* 127 18
+ 20523 127
= 20524 1
+ 71 17
+ 378 163
+ 20527 127
= 20528 1
+ 70 17
+ 69 20530
+ 163 127
+ 378 20532
= 20533 787
mulS 17 1
law 20535
subst 19078 235 20530 20536 19080
refl 20531
law 20538
subst 20534 20530 235 20537 20539
+ 20527 1
+ 378 800
= 20541 20542
+ 5214 1
+ 751 8
= 20544 20545
all 20546
spec 23 69 2018
spec 20547 70 20548
spec 20543 17 20549
subst 20529 20531 20490 20540 20550
= 20524 2159
refl 20522
law 20553
subst 20552 68 71 2018 20554
subst 20525 20526 20490 20551 20555
mulS 17 8
law 20557
subst 20521 20522 20490 20556 20558
= 20517 268
refl 20489
law 20561
subst 20560 19355 9 19373 20562
subst 20518 20519 20490 20559 20563
intro 20564
gen 20565
mp 20493 20516 20566
gen 20567
gen 20568
mp 75 20488 20569
intro 20570
= 236 18369
imp 65 20572
all 20573
= 20354 48
ind 65
= 5470 1
subst 20577 0 48 11904 20358
mp 20575 20576 20578
= 19152 1
= 20415 1
+ 64 5
* 6 17
= 1 20583
spec 62 1 2018
spec 61 5 20585
refl 18369
law 20587
subst 20584 18369 20582 20586 20588
= 20415 42
refl 20413
law 20591
subst 20590 59 64 2018 20592
subst 20581 20582 18369 20589 20593
subst 20580 20413 18369 20594 20420
intro 20595
gen 20596
mp 20574 20579 20597
gen 20598
mp 67 20571 20599
intro 20600
* 6 208
+ 236 208
= 20602 20603
imp 61 20604
all 20605
+ 20354 0
= 18487 20607
ind 61
= 18491 1
+ 5470 0
= 1 20611
add0 20354
law 20613
refl 20607
law 20615
subst 20612 20607 20354 20614 20616
subst 2496 20354 20607 20617 20391
subst 20610 0 20607 20618 18495
mp 20608 20609 20619
* 183 6
= 20621 1
+ 12103 183
= 20623 1
+ 60 6
+ 69 5
+ 20626 183
= 20627 1
+ 60 5
s 20629
+ 20626 17
s 20631
= 20632 1
+ 20413 1
s 20634
+ 20415 5
s 20636
= 20637 1
+ 20413 208
+ 20415 6
= 20640 19593
refl 20639
law 20642
subst 20641 20413 236 20423 20643
= 1 20640
addS 20413 1
law 20646
subst 20645 20639 20635 20647 20643
subst 20638 20639 20603 20644 20648
= 20632 208
+ 20626 1
+ 818 5
= 20651 20652
+ 475 1
+ 787 5
= 20654 20655
all 20656
spec 29 59 2018
spec 20657 1 20658
spec 20653 5 20659
refl 20630
law 20661
subst 20650 20629 20634 20660 20662
subst 20633 20635 20603 20649 20663
addS 60 5
law 20665
subst 20628 20630 20603 20664 20666
= 20623 19597
subst 20668 58 60 2018 18611
subst 20624 20625 20603 20667 20669
mulS 6 1
law 20671
subst 20622 18609 20603 20670 20672
intro 20673
gen 20674
mp 20606 20620 20675
gen 20676
mp 63 20601 20677
intro 20678
* 51 208
= 20680 208
imp 56 20681
all 20682
* 51 0
= 20684 0
ind 56
mul0 51
law 20687
mp 20685 20686 20688
* 51 6
= 20690 1
+ 55 51
+ 8732 51
= 20693 1
+ 55 0
s 20695
+ 8732 0
s 20697
= 20698 1
subst 8784 55 1 2018 8787
= 20698 208
add0 55
law 20702
refl 20696
law 20704
subst 20701 20695 55 20703 20705
subst 20699 8753 208 20700 20706
addS 55 0
law 20708
subst 20694 20696 208 20707 20709
mulS 51 1
law 20711
subst 20691 20692 208 20710 20712
intro 20713
gen 20714
mp 20683 20689 20715
mp 57 20679 20716
intro 20717
= 9382 1
+ 20354 1
+ 5470 5
= 20721 1
= 20721 13
refl 20720
law 20724
subst 20723 20354 0 20358 20725
subst 20722 2 1 5160 20726
mulS 1 0
law 20728
subst 20719 20720 1 20727 20729
gen 20730
mp 54 20718 20731
intro 20732
* 0 208
= 20734 0
imp 49 20735
all 20736
= 1227 0
ind 49
mp 20738 20739 9536
* 0 6
= 20741 1
+ 48 0
+ 5163 0
= 20744 1
add0 48
law 20746
subst 20745 48 0 2018 20747
mulS 0 1
law 20749
subst 20742 20743 0 20748 20750
intro 20751
gen 20752
mp 20737 20740 20753
mp 50 20733 20754
intro 20755
= 128 25
imp 20757 2510
= 143 8
imp 20759 2514
all 20760
spec 40 17 2018
spec 20761 5 20762
spec 20758 1 20763
= 150 1
= 6345 1
spec 14 5 8764
subst 20766 13 8 20767 2018
subst 20765 42 8 20768 6380
mp 36 20764 20769
intro 20770
gen 20771
gen 20772
gen 20773
mp 47 20756 20774
intro 20775
+ 17 208
= 20777 19355
imp 20778 37
imp 38 20779
all 20780
= 5878 8769
imp 20782 119
ind 38
subst 20322 8769 1 8774 2018
subst 768 5878 1 20785 19609
intro 20786
mp 20783 20784 20787
= 19642 9
inj 25 8
law 20790
+ 127 6
= 20792 1
subst 20793 19355 9 19373 2018
= 1 20792
addS 17 1
law 20796
refl 20777
law 20798
subst 20795 20777 19642 20797 20799
subst 19645 20777 9 20794 20800
mp 20789 20791 20801
mp 36 2018 20802
intro 20803
intro 20804
gen 20805
mp 20781 20788 20806
gen 20807
gen 20808
mp 41 20776 20809
intro 20810
+ 127 18
= 20812 1
+ 6825 5
= 20814 1
+ 6793 1
+ 6919 1
= 20817 15251
spec 9700 17 9701
spec 20818 1 20819
= 20814 13
spec 2160 5 2161
refl 19
law 20823
subst 20821 18 6793 20822 20824
subst 20815 20816 31 20820 20825
= 1 20814
+ 6825 1
= 20828 15250
spec 15274 5 15275
spec 20829 1 20830
subst 20827 19 20 20831 20824
subst 20813 19 31 20826 20832
gen 20833
gen 20834
gen 20835
mp 35 20811 20836
intro 20837
+ 17 13
+ 150 17
= 1 20840
spec 15274 1 15275
spec 9699 5 20842
refl 26
law 20844
subst 20841 26 20839 20843 20845
= 20812 128
refl 20
law 20848
subst 20847 8 13 6815 20849
subst 20813 20839 26 20846 20850
subst 20815 20 26 20851 20831
gen 20852
gen 20853
gen 20854
mp 30 20838 20855
intro 20856
+ 18 208
+ 17 19355
= 20858 20859
imp 21 20860
all 20861
+ 8 0
+ 5 8769
= 20863 20864
ind 21
+ 18 0
= 20867 1
= 18 25
= 1 5878
refl 8769
law 20871
subst 20870 8769 1 8774 20872
refl 8
law 20874
subst 20869 1 8769 20873 20875
add0 8
law 20877
subst 20868 8 20864 20876 20878
mp 20865 20866 20879
+ 6825 6
= 20881 1
s 19
s 20814
= 20884 1
s 20
s 20812
= 20887 1
+ 17 9
+ 127 19368
= 20890 128
refl 20889
law 20892
subst 20891 9 19355 19376 20893
= 1 20890
addS 17 8
law 20896
subst 20895 20889 20886 20897 20893
subst 20888 20889 20859 20894 20898
= 20884 208
refl 20883
law 20901
subst 20900 19 20 2018 20902
subst 20885 20886 20859 20899 20903
addS 18 1
law 20905
subst 20882 20883 20859 20904 20906
intro 20907
gen 20908
mp 20862 20880 20909
gen 20910
gen 20911
mp 24 20857 20912
intro 20913
= 19355 16977
imp 14 20915
all 20916
= 8769 2
ind 14
= 1 6855
refl 2
law 20921
subst 20920 2 1 5160 20922
subst 20320 1 2 20923 8774
mp 20918 20919 20924
s 13
= 1 16980
spec 11 1 2018
spec 10 5 20928
subst 20927 16977 20926 20929 17005
= 19368 208
refl 9
law 20932
subst 20931 8 13 2018 20933
subst 19369 20926 16977 20930 20934
subst 19605 9 16977 20935 19373
intro 20936
gen 20937
mp 20917 20925 20938
gen 20939
mp 16 20914 20940
intro 20941
+ 6 208
s 19355
= 20943 20944
imp 10 20945
all 20946
+ 208 0
= 20948 8770
ind 10
+ 6 0
= 20951 1
subst 19546 1 8769 20873 19568
add0 208
law 20954
subst 20952 208 8770 20953 20955
mp 20949 20950 20956
+ 183 6
= 20958 1
s 7
s 16983
= 20961 1
s 9
s 19368
= 20964 208
refl 20963
law 20966
subst 20965 9 19355 19376 20967
= 20961 208
refl 20960
law 20970
subst 20969 7 9 2018 20971
subst 20962 20963 20944 20968 20972
addS 6 1
law 20974
subst 20959 20960 20944 20973 20975
intro 20976
gen 20977
mp 20947 20957 20978
gen 20979
mp 12 20942 20980
intro 20981
+ 0 208
= 20983 208
imp 3 20984
all 20985
= 9531 0
ind 3
mp 20987 20988 9533
+ 0 6
= 20990 1
s 2
s 6855
= 20993 208
refl 20992
law 20995
subst 20994 2 1 2018 20996
addS 0 1
law 20998
subst 20991 20992 208 20997 20999
intro 21000
gen 21001
mp 20986 20989 21002
mp 4 20982 21003"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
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
    (link Peanis.Theory.pa target part14.rest 3 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (n0 = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (n0 = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))))))))))))))))) :=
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
