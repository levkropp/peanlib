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
= 188 4
imp 212 10
all 213
imp 214 10
v n5
= 101 216
imp 217 10
all 218
imp 219 10
imp 220 10
imp 196 221
imp 95 222
all 223
imp 224 10
imp 215 225
imp 226 10
imp 227 10
imp 175 228
imp 229 10
= 101 4
imp 231 10
all 232
imp 233 10
imp 234 10
imp 184 235
imp 95 236
all 237
imp 238 10
imp 140 239
imp 240 10
imp 241 10
imp 95 242
imp 243 10
= 6 82
= 14 82
imp 245 246
+ 83 2
= 248 14
imp 249 10
all 250
imp 251 10
* 14 0
+ 253 2
= 254 4
imp 255 10
imp 196 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 252 261
imp 262 10
imp 247 263
imp 264 10
+ 14 2
= 266 6
imp 267 10
all 268
imp 269 10
imp 265 270
imp 244 271
imp 230 272
all 273
all 274
all 275
all 276
+ 5 2
= 278 0
imp 279 10
all 280
imp 281 10
= 3 216
imp 283 10
all 284
imp 285 10
* 5 26
s 287
= 25 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 14
= 33 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
* 1 26
s 302
= 32 303
imp 304 10
all 305
imp 306 10
* 2 303
+ 308 6
= 33 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 307 314
imp 315 10
s 1
+ 317 2
= 318 40
imp 319 10
all 320
imp 321 10
v n9
* 1 323
s 324
= 25 325
imp 326 10
all 327
imp 328 10
v n10
* 2 325
+ 331 14
= 330 332
imp 333 10
all 334
imp 335 10
imp 336 10
imp 329 337
imp 338 10
* 317 323
s 340
= 32 341
imp 342 10
all 343
imp 344 10
* 2 341
+ 346 6
= 330 347
imp 348 10
all 349
imp 350 10
imp 351 10
imp 345 352
imp 353 10
imp 354 270
imp 339 355
imp 322 356
all 357
all 358
all 359
imp 360 270
imp 316 361
imp 301 362
imp 286 363
imp 282 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
imp 187 10
imp 105 373
imp 374 10
imp 375 10
imp 95 376
imp 377 10
= 2 83
imp 379 10
= 2 6
imp 380 381
imp 105 382
all 383
imp 384 10
imp 95 385
imp 386 10
imp 378 387
all 388
all 389
imp 390 10
imp 372 391
imp 392 10
imp 393 10
imp 277 394
imp 395 10
imp 396 10
imp 211 397
imp 398 10
imp 399 10
imp 171 400
imp 401 10
imp 402 10
imp 130 403
imp 404 10
imp 405 10
imp 111 406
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
= 70 117
imp 1062 89
all 1063
imp 1064 89
imp 502 89
imp 428 1066
imp 733 1067
all 1068
imp 1069 89
imp 1065 1070
imp 1071 89
imp 1072 89
imp 838 1073
imp 1074 89
imp 421 113
imp 733 1076
imp 1075 1077
all 1078
all 1079
all 1080
= 670 369
imp 1082 89
all 1083
imp 1084 89
* 132 117
+ 1086 17
= 1087 369
imp 1088 89
imp 1085 1089
imp 1090 89
= 7 369
imp 1092 89
all 1093
imp 1094 89
* 132 5
+ 1096 1
= 1097 369
imp 1098 89
imp 1095 1099
imp 1100 89
= 117 5
= 17 1
imp 1103 89
imp 1102 1104
imp 1105 89
imp 1101 1106
imp 1091 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
= 17 0
imp 1115 958
= 7 132
imp 1117 89
all 1118
imp 1119 89
+ 353 1
= 1121 132
imp 1122 89
imp 1120 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 498 1128
imp 1129 89
imp 1116 1130
imp 1131 89
imp 1115 196
+ 153 1
= 1134 132
imp 1135 89
imp 1120 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 498 1141
imp 1142 89
imp 1133 1143
imp 1144 89
imp 1145 109
imp 1132 1146
all 1147
all 1148
all 1149
all 1150
+ 69 1
= 1152 117
imp 1153 89
imp 428 1154
imp 1155 89
imp 1156 1132
all 1157
all 1158
all 1159
all 1160
= 1134 17
imp 1162 89
imp 1120 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 498 1168
imp 1169 89
imp 1133 1170
imp 1171 89
imp 1172 764
imp 247 1173
all 1174
all 1175
all 1176
= 70 132
imp 1178 89
all 1179
imp 1180 89
imp 373 89
imp 428 1182
imp 733 1183
all 1184
imp 1185 89
imp 1181 1186
imp 1187 89
imp 1188 89
imp 838 1189
imp 1190 89
imp 384 1066
imp 733 1192
all 1193
imp 1194 89
imp 421 1195
imp 1196 89
imp 1197 89
imp 733 1198
imp 1199 89
imp 958 1115
* 17 117
+ 1202 1
= 1203 132
imp 1204 89
imp 428 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 230 1210
imp 1211 89
imp 1201 1212
imp 1213 89
imp 1214 113
imp 1200 1215
imp 1191 1216
all 1217
all 1218
all 1219
all 1220
* 566 517
s 1222
= 174 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 17
= 524 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
* 288 517
s 1237
= 7 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 5
= 524 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
= 891 695
imp 1252 89
all 1253
imp 1254 89
v n9
* 288 1256
s 1257
= 174 1258
imp 1259 89
all 1260
imp 1261 89
v n10
* 1 1258
+ 1264 17
= 1263 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1262 1270
imp 1271 89
* 890 1256
s 1273
= 7 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 5
= 1263 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 113
imp 1272 1288
imp 1255 1289
all 1290
all 1291
all 1292
imp 1293 113
imp 1251 1294
imp 1236 1295
imp 1085 1296
imp 912 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
imp 384 739
imp 733 1306
all 1307
imp 1308 89
imp 733 1309
imp 1310 89
imp 828 1311
imp 1311 828
imp 1313 89
imp 1312 1314
imp 1315 89
all 1316
imp 1036 89
imp 273 1318
imp 1319 89
imp 1320 89
imp 733 1321
imp 1322 89
imp 1323 828
all 1324
all 1325
imp 1326 89
imp 1305 1327
imp 1328 89
imp 1329 89
imp 1221 1330
imp 1331 89
imp 1332 89
imp 1061 1333
imp 1334 89
imp 1335 89
imp 817 1336
imp 1337 89
imp 1338 89
imp 763 1339
imp 1340 89
imp 1341 89
imp 744 1342
imp 1343 89
hyp
mp 721 1345 1345
mp 744 1345 1345
mp 763 1345 1345
mp 817 1345 1345
mp 1061 1345 1345
mp 1221 1345 1345
mp 1305 1345 1345
mp 1326 1352 1345
intro 1353
mp 1329 1351 1354
intro 1355
mp 1332 1350 1356
intro 1357
mp 1335 1349 1358
intro 1359
mp 1338 1348 1360
intro 1361
mp 1341 1347 1362
intro 1363
mp 1344 1346 1364
intro 1365
intro 1366
spec 1316 1 1345
mp 1313 1345 1345
intro 1369
intro 1370
mp 1315 1368 1371
intro 1372
dne 1373
mp 733 1345 1345
spec 1068 1 1345
mp 733 1376 1345
mp 384 1377 1345
imp 771 767
imp 1065 1379
spec 775 1 1345
spec 774 5 1381
spec 1380 17 1382
mp 273 1383 1345
mp 1065 1384 1345
mp 421 1378 1385
intro 1386
intro 1387
intro 1388
gen 1389
mp 1308 1375 1390
intro 1391
mp 1311 1374 1392
intro 1393
mp 1036 1345 1345
intro 1395
intro 1396
mp 1319 1345 1397
intro 1398
dne 1399
mp 1036 1394 1400
intro 1401
mp 273 1345 1345
intro 1403
intro 1404
mp 1319 1345 1405
intro 1406
dne 1407
mp 273 1402 1408
intro 1409
mp 1320 1345 1345
intro 1411
intro 1412
mp 1322 1345 1413
intro 1414
dne 1415
mp 1320 1410 1416
intro 1417
intro 1375
intro 1419
mp 1322 1345 1420
intro 1421
dne 1422
mp 733 1418 1423
intro 1424
mp 1323 1425 1345
intro 1426
gen 1427
gen 1428
mp 1326 1367 1429
intro 1430
mp 827 1345 1420
intro 1432
dne 1433
mp 733 1345 1434
spec 842 1 1345
spec 841 5 1436
mp 273 1437 1345
mp 733 1438 1345
mp 384 1439 1345
mp 1024 1440 1345
intro 1441
intro 1442
intro 1443
gen 1444
mp 1308 1435 1445
intro 1446
intro 1447
mp 1312 1345 1448
spec 978 1 1345
mp 733 1450 1345
mp 829 1451 1345
spec 1048 1 1345
mp 733 1453 1345
mp 384 1454 1345
mp 273 1455 1345
intro 1456
mp 384 1345 1345
intro 1458
intro 1459
mp 969 1345 1460
intro 1461
dne 1462
mp 384 1457 1463
intro 1464
mp 969 1345 1420
intro 1466
dne 1467
mp 733 1465 1468
intro 1469
mp 970 1345 1345
intro 1471
intro 1472
mp 972 1345 1473
intro 1474
dne 1475
mp 970 1470 1476
intro 1477
mp 972 1345 1405
intro 1479
dne 1480
mp 273 1478 1481
intro 1482
mp 973 1483 1345
mp 89 1345 1484
intro 1485
gen 1486
mp 975 1452 1487
intro 1488
dne 1489
intro 1490
dne 1491
intro 1492
mp 1308 1345 1345
intro 1494
intro 1495
mp 1310 1345 1496
intro 1497
dne 1498
mp 1308 1493 1499
intro 1500
mp 1310 1345 1420
intro 1502
dne 1503
mp 733 1501 1504
intro 1505
mp 1311 1506 1345
intro 1507
mp 1313 1449 1508
intro 1509
gen 1510
mp 1317 1431 1511
intro 1512
= 7 517
imp 1514 89
all 1515
imp 1516 89
= 670 132
imp 1518 89
all 1519
imp 1520 89
* 288 1263
s 1522
= 174 1523
imp 1524 89
all 1525
imp 1526 89
v n11
* 1 1523
+ 1529 17
= 1528 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1527 1535
imp 1536 89
* 566 1263
s 1538
= 7 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 5
= 1528 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 113
imp 1537 1553
imp 1521 1554
all 1555
all 1556
all 1557
imp 1517 1558
all 1559
+ 568 1
= 1561 132
imp 1562 89
all 1563
imp 1564 89
* 568 524
s 1566
= 670 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 117
= 695 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
* 566 524
s 1581
= 7 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 5
= 695 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 126
imp 1580 1596
imp 1565 1597
s 517
+ 1599 1
= 1600 369
imp 1601 89
all 1602
imp 1603 89
* 1599 695
s 1605
= 174 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 17
= 1256 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
* 568 695
s 1620
= 7 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 5
= 1256 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 113
imp 1619 1635
imp 1604 1636
all 1637
= 670 517
imp 1639 89
all 1640
imp 1641 89
* 1599 1256
s 1643
= 7 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 5
= 1263 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 113
imp 1272 1658
imp 1642 1659
all 1660
all 1661
spec 1559 17 1345
mp 1085 1663 1345
spec 1662 117 1664
spec 1638 5 1665
spec 1598 1 1666
mp 912 1667 1345
mp 1236 1668 1345
mp 1251 1669 1345
intro 1670
s 6
+ 1672 1
= 1673 517
imp 1674 89
all 1675
imp 1676 89
= 670 566
imp 1678 89
all 1679
imp 1680 89
s 566
* 1682 1263
s 1683
= 7 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 5
= 1528 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 113
imp 1537 1698
imp 1681 1699
all 1700
all 1701
all 1702
imp 1677 1703
imp 1559 1704
all 1705
= 221 369
imp 1707 89
all 1708
imp 1709 89
= 670 0
imp 1711 89
all 1712
imp 1713 89
* 51 1256
s 1715
= 7 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 5
= 1263 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 113
imp 1272 1730
imp 1714 1731
all 1732
all 1733
all 1734
imp 1710 1735
ind 1559
= 670 117
imp 1738 89
all 1739
imp 1740 89
spec 186 17 1345
= 2 117
imp 1743 89
all 1744
imp 1745 89
= 567 0
imp 1747 89
all 1748
imp 1749 89
= 567 5
imp 1751 89
all 1752
imp 1753 89
imp 102 1754
imp 1750 1755
= 1561 17
imp 1757 89
all 1758
imp 1759 89
= 1561 5
imp 1761 89
all 1762
imp 1763 89
imp 113 1764
imp 1760 1765
all 1766
spec 130 173 1345
spec 1767 0 1768
spec 1756 17 1769
mp 1714 1770 1345
spec 102 17 1345
mp 1746 1771 1772
mp 1741 1742 1773
intro 1774
dne 1775
intro 1776
intro 1777
intro 1778
gen 1779
gen 1780
gen 1781
intro 1782
mp 1736 1737 1783
* 568 1528
s 1785
= 7 1786
imp 1787 89
all 1788
imp 1789 89
v n12
* 1 1786
+ 1792 5
= 1791 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1790 1798
imp 1799 89
imp 1800 89
all 1801
* 173 1791
s 1803
= 7 1804
imp 1805 89
all 1806
imp 1807 89
v n13
* 1 1804
+ 1810 5
= 1809 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1808 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
v n14
= 1822 323
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 312 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
all 1832
spec 340 1263 1345
spec 1833 1256 1834
spec 1821 117 1835
= 117 132
imp 1837 89
= 133 17
imp 1839 89
all 1840
imp 1841 89
imp 113 640
imp 1842 1843
+ 369 1
= 1845 17
imp 1846 89
all 1847
imp 1848 89
= 1845 5
imp 1850 89
all 1851
imp 1852 89
imp 113 1853
imp 1849 1854
all 1855
spec 130 17 1345
spec 1856 1 1857
spec 1844 5 1858
* 566 1528
s 1860
= 670 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 117
= 1791 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
= 567 369
imp 1875 89
all 1876
imp 1877 89
= 1561 517
imp 1879 89
all 1880
imp 1881 89
* 568 1791
s 1883
= 567 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 132
= 1809 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
* 1599 1791
s 1898
= 7 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 5
= 1809 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 640
imp 1897 1913
imp 1882 1914
= 1600 524
imp 1916 89
all 1917
imp 1918 89
* 1599 1809
s 1920
= 174 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 17
= 1822 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
s 524
* 1935 1809
s 1936
= 7 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 5
= 1822 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 113
imp 1934 1951
imp 1919 1952
all 1953
= 670 695
imp 1955 89
all 1956
imp 1957 89
* 288 1822
s 1959
= 174 1960
imp 1961 89
all 1962
imp 1963 89
v n15
* 1 1960
+ 1966 17
= 1965 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1964 1972
imp 1973 89
s 695
* 1975 1822
s 1976
= 7 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 5
= 1965 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 113
imp 1974 1991
imp 1958 1992
all 1993
all 1994
= 1561 1263
imp 1996 89
all 1997
imp 1998 89
= 1561 568
imp 2000 89
all 2001
imp 2002 89
= 1600 1599
imp 2004 89
all 2005
imp 2006 89
= 1600 5
imp 2008 89
all 2009
imp 2010 89
imp 2011 2011
imp 2007 2012
+ 1935 1
= 2014 17
imp 2015 89
all 2016
imp 2017 89
= 2014 5
imp 2019 89
all 2020
imp 2021 89
imp 113 2022
imp 2018 2023
all 2024
spec 130 566 1345
spec 2025 566 2026
spec 2013 1256 2027
spec 97 566 1345
mp 2003 2028 2029
s 568
+ 2031 1
= 2032 1263
imp 2033 89
all 2034
imp 2035 89
= 1561 2031
imp 2037 89
all 2038
imp 2039 89
s 1599
= 1600 2041
imp 2042 89
all 2043
imp 2044 89
+ 2041 1
= 2046 5
imp 2047 89
all 2048
imp 2049 89
imp 2050 2011
imp 2045 2051
spec 2025 1682 2026
spec 2052 1256 2053
spec 107 566 1345
mp 2040 2054 2055
mp 2036 2056 1345
mp 1999 2030 2057
mp 1999 1345 2058
spec 1995 117 2059
spec 1954 17 2060
spec 1915 1 2061
= 133 369
imp 2063 89
all 2064
imp 2065 89
= 132 1
imp 2067 89
imp 2068 1764
imp 1853 2069
spec 215 117 1345
spec 2070 132 2071
= 1561 6
imp 2073 89
all 2074
imp 2075 89
imp 2076 1853
spec 257 117 1345
spec 2077 132 2078
mp 572 2079 1345
mp 2066 2072 2080
mp 1838 2081 1345
mp 1878 2062 2082
mp 1874 2083 1345
mp 1800 2084 1345
mp 126 1859 2085
* 2031 1528
s 2087
= 174 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 17
= 1791 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
= 2046 1528
imp 2102 89
all 2103
imp 2104 89
= 174 1899
imp 2106 89
all 2107
imp 2108 89
+ 1904 17
= 1809 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
* 2041 1791
s 2118
= 7 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 5
= 1809 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 113
imp 2117 2133
imp 2105 2134
s 1935
+ 2136 1
= 2137 1791
imp 2138 89
all 2139
imp 2140 89
= 174 1937
imp 2142 89
all 2143
imp 2144 89
+ 1942 17
= 1822 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
* 2136 1809
s 2154
= 7 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 5
= 1822 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 113
imp 2153 2169
imp 2141 2170
all 2171
= 891 1809
imp 2173 89
all 2174
imp 2175 89
* 890 1822
s 2177
= 7 2178
imp 2179 89
all 2180
imp 2181 89
* 1 2178
+ 2183 5
= 1965 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2182 2189
imp 2190 89
imp 2191 113
imp 1974 2192
imp 2176 2193
all 2194
all 2195
spec 2196 132 1345
spec 2172 1 2197
spec 2135 5 2198
mp 2036 2199 1345
mp 1800 2200 1345
mp 2101 2201 1345
mp 209 2086 2202
mp 122 1345 2203
intro 2204
= 1 117
= 670 1786
imp 2207 89
all 2208
imp 2209 89
+ 1792 117
= 1791 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 567 1899
imp 2219 89
all 2220
imp 2221 89
+ 1904 132
= 1809 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
= 117 1
imp 1912 2231
imp 2230 2232
imp 1950 109
imp 2153 2234
all 2235
= 7 1960
imp 2237 89
all 2238
imp 2239 89
+ 1966 5
= 1965 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 109
imp 1974 2249
all 2250
all 2251
v n16
= 2253 467
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 465 2258
imp 2259 89
= 2253 622
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 621 2265
imp 2266 89
imp 2267 109
imp 2260 2268
all 2269
all 2270
all 2271
spec 635 1528 1345
spec 2272 1263 2273
spec 2252 132 2274
spec 2236 17 2275
spec 2233 1 2276
* 6 1791
s 2278
= 567 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 132
= 1809 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
subst 2292 117 132 1345 1345
mp 2218 2277 2293
mp 1800 2294 1345
refl 17
law 2296
subst 2206 17 1 2295 2297
subst 269 1 17 2298 2202
mp 122 1345 2299
intro 2300
mp 1838 2205 2301
intro 2302
dne 2303
mp 122 1345 2304
intro 2305
gen 2306
mp 1802 1836 2307
intro 2308
dne 2309
intro 2310
intro 2311
intro 2312
gen 2313
gen 2314
gen 2315
intro 2316
intro 2317
gen 2318
mp 1706 1784 2319
mp 1560 1671 2320
intro 2321
intro 2322
intro 2323
intro 2324
intro 2325
gen 2326
gen 2327
gen 2328
gen 2329
gen 2330
gen 2331
gen 2332
mp 1305 1513 2333
intro 2334
= 729 117
imp 2336 89
all 2337
imp 2338 89
= 243 369
imp 2340 89
all 2341
imp 2342 89
= 59 517
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 1120 2348
imp 733 2349
all 2350
imp 2351 89
imp 2343 2352
imp 2353 89
imp 2354 89
imp 2339 2355
imp 2356 89
imp 373 126
imp 733 2358
imp 2357 2359
= 70 517
imp 2361 89
all 2362
imp 2363 89
= 59 524
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 428 2369
imp 733 2370
all 2371
imp 2372 89
imp 2364 2373
imp 2374 89
imp 2375 89
imp 838 2376
imp 2377 89
imp 2347 113
imp 733 2379
imp 2378 2380
all 2381
spec 1080 117 1345
spec 2382 5 2383
spec 2360 1 2384
mp 1191 2385 1345
mp 733 2386 1345
= 243 132
imp 2388 89
all 2389
imp 2390 89
* 132 1
= 2392 5
imp 2393 89
all 2394
imp 2395 89
imp 2396 767
imp 1181 2397
spec 774 17 1381
spec 2398 117 2399
mp 421 2400 1345
= 69 117
spec 2389 5 1345
= 353 1
* 5 17
= 1134 369
imp 2406 89
imp 1120 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 498 2412
imp 2413 89
imp 1133 2414
imp 2415 89
imp 2416 1178
imp 2343 2417
= 2392 17
imp 2419 89
all 2420
imp 2421 89
= 117 0
imp 2423 196
= 1097 17
imp 2425 89
imp 1095 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 364 2431
imp 2432 89
imp 2424 2433
imp 2434 89
imp 2435 768
imp 2422 2436
all 2437
spec 1176 5 1345
spec 2438 117 2439
spec 2418 17 2440
mp 1181 2441 1345
mp 1214 2442 1345
* 1 117
= 243 2444
spec 66 17 1345
spec 2445 5 2446
subst 2404 2405 117 2443 2447
mp 2402 2403 2448
intro 2449
mp 2391 2401 2450
mp 502 2387 2451
intro 2452
mp 1194 1345 1345
intro 2454
intro 2455
mp 1196 1345 2456
intro 2457
dne 2458
mp 1194 2453 2459
intro 2460
mp 421 1345 1345
intro 2462
intro 2463
mp 1196 1345 2464
intro 2465
dne 2466
mp 421 2461 2467
intro 2468
mp 1197 1345 1345
intro 2470
intro 2471
mp 1199 1345 2472
intro 2473
dne 2474
mp 1197 2469 2475
intro 2476
mp 1199 1345 1420
intro 2478
dne 2479
mp 733 2477 2480
intro 2481
mp 1200 2482 1345
intro 2483
mp 1185 1345 1345
intro 2485
intro 2486
mp 1187 1345 2487
intro 2488
dne 2489
mp 1185 2484 2490
intro 2491
mp 1181 1345 1345
intro 2493
intro 2494
mp 1187 1345 2495
intro 2496
dne 2497
mp 1181 2492 2498
intro 2499
mp 1188 1345 1345
intro 2501
intro 2502
mp 1190 1345 2503
intro 2504
dne 2505
mp 1188 2500 2506
intro 2507
mp 838 1345 1345
intro 2509
intro 2510
mp 1190 1345 2511
intro 2512
dne 2513
mp 838 2508 2514
intro 2515
mp 1191 2516 1345
intro 2517
intro 2518
intro 2519
gen 2520
gen 2521
gen 2522
gen 2523
mp 1221 2335 2524
intro 2525
= 153 17
imp 2423 89
= 151 1
= 151 2392
= 1097 117
imp 2531 89
imp 1095 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 364 2537
imp 2538 89
imp 2424 2539
imp 2540 89
imp 2423 958
= 152 117
imp 2543 89
imp 1095 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 364 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 132 0
imp 2554 1115
* 369 117
+ 2556 1
= 2557 132
imp 2558 89
imp 1517 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 1710 2564
imp 2565 89
imp 2555 2566
imp 2567 89
imp 2554 196
* 369 5
+ 2570 1
= 2571 132
imp 2572 89
imp 1517 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 1710 2578
imp 2579 89
imp 2569 2580
imp 2581 89
imp 2582 1103
imp 2568 2583
= 369 0
imp 2585 958
= 221 517
imp 2587 89
all 2588
imp 2589 89
= 7 524
imp 2591 89
all 2592
imp 2593 89
* 517 17
+ 2595 1
= 2596 369
imp 2597 89
imp 2594 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2590 2603
imp 2604 89
imp 2586 2605
imp 2606 89
imp 2585 196
* 517 5
+ 2609 1
= 2610 369
imp 2611 89
imp 2594 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2590 2617
imp 2618 89
imp 2608 2619
imp 2620 89
imp 2621 109
imp 2607 2622
all 2623
= 1121 517
imp 2625 89
imp 1120 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 498 2631
imp 2632 89
imp 1116 2633
imp 2634 89
= 1134 517
imp 2636 89
imp 1120 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 498 2642
imp 2643 89
imp 1133 2644
imp 2645 89
imp 2646 109
imp 2635 2647
all 2648
all 2649
spec 1150 17 1345
spec 2650 117 2651
spec 2624 5 2652
spec 2584 1 2653
mp 2553 2654 1345
+ 243 0
= 2656 17
imp 2657 89
imp 364 2658
imp 2659 89
imp 2554 958
* 369 17
+ 2662 1
= 2663 132
imp 2664 89
imp 1517 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 1710 2670
imp 2671 89
imp 2661 2672
imp 2673 89
imp 2534 2674
imp 2575 2607
all 2676
= 1152 369
imp 2678 89
imp 428 2679
imp 2680 89
imp 2681 2635
all 2682
all 2683
spec 1160 17 1345
spec 2684 117 2685
spec 2677 1 2686
spec 2675 0 2687
= 0 117
imp 2689 89
= 2 132
imp 2691 89
all 2692
imp 2693 89
= 0 1
imp 2695 89
imp 2696 234
imp 102 2697
spec 215 0 1345
spec 2698 117 2699
spec 102 117 1345
mp 2694 2700 2701
refl 0
law 2703
subst 196 0 117 1345 2704
mp 2423 1345 2705
intro 2706
mp 2690 2702 2707
mp 364 1345 2708
+ 1096 0
= 2710 1
= 1 1096
* 1 132
= 2392 2713
spec 66 117 1345
spec 2714 1 2715
refl 243
law 2717
subst 2712 243 2444 2716 2718
+ 2444 0
add0 2444
law 2721
+ 1 0
= 2710 2723
refl 2656
law 2725
subst 2724 243 2444 2716 2726
subst 2711 2720 2444 2722 2727
subst 2711 2444 243 2719 2728
subst 2711 243 17 1345 2729
mp 2657 2709 2730
intro 2731
mp 2660 2688 2732
mp 2541 2655 2733
refl 153
law 2735
subst 2530 5 1 2734 2736
subst 2529 243 17 1345 2737
mp 2527 1345 2738
intro 2739
* 0 5
* 0 17
= 2742 1
= 2741 1
= 2741 64
= 1 132
refl 117
law 2747
subst 2746 117 0 1345 2748
refl 48
law 2750
subst 2745 0 117 2749 2751
subst 2744 243 17 1345 2752
= 1 2741
spec 49 1 1345
subst 2754 48 0 2755 2751
spec 49 5 1345
subst 2743 0 48 2756 2757
subst 2743 48 17 2753 2758
* 1 17
= 151 2760
subst 2761 117 0 1345 2736
subst 2529 2741 17 2759 2762
mp 2527 1345 2763
intro 2764
mp 2528 2740 2765
intro 2766
dne 2767
mp 2527 1345 2768
intro 2769
gen 2770
mp 246 1345 2771
intro 2772
dne 2773
intro 2774
intro 2775
gen 2776
gen 2777
gen 2778
mp 1177 2526 2779
intro 2780
= 0 17
imp 234 2696
spec 194 0 1345
spec 2783 17 2784
= 221 173
imp 2786 89
all 2787
imp 2788 89
imp 191 234
imp 2789 2790
imp 113 234
imp 230 2792
all 2793
spec 130 51 1345
spec 2794 198 2795
spec 2791 17 2796
imp 102 225
spec 180 0 1345
spec 2798 1 2799
spec 102 1 1345
mp 102 2800 2801
mp 225 2797 2802
mp 428 1345 1345
intro 2804
intro 2805
mp 1155 1345 2806
intro 2807
dne 2808
mp 428 2803 2809
mp 498 2785 2810
subst 2206 17 0 1345 2297
mp 2782 2811 2812
intro 2813
dne 2814
intro 2815
mp 1116 1345 2816
spec 1126 1 1345
mp 1156 2818 1345
intro 2819
intro 2820
mp 1129 2817 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
gen 2827
mp 1161 2781 2828
intro 2829
imp 1115 89
mp 1129 1345 1345
intro 2832
intro 2833
mp 1131 1345 2834
intro 2835
dne 2836
imp 2782 89
spec 2698 17 2699
mp 1746 2839 1772
subst 196 0 17 1345 2704
mp 1115 1345 2841
intro 2842
mp 2838 2840 2843
mp 498 2837 2844
= 152 369
imp 2846 89
imp 1095 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 364 2852
imp 2853 89
imp 2542 2854
mp 2853 1345 1345
intro 2856
intro 2857
mp 2855 1345 2858
intro 2859
dne 2860
mp 364 2861 2708
= 117 17
imp 2863 192
+ 1086 5
= 2865 369
imp 2866 89
imp 516 2867
imp 2868 89
* 369 132
+ 2870 17
= 2871 517
imp 2872 89
imp 1642 2873
imp 2874 89
= 2557 517
imp 2876 89
imp 1517 2877
imp 2878 89
= 132 117
imp 2880 1104
imp 2881 89
imp 2879 2882
imp 2875 2883
= 567 524
imp 2885 89
all 2886
imp 2887 89
* 517 369
+ 2889 117
= 2890 524
imp 2891 89
imp 2888 2892
imp 2893 89
= 2610 524
imp 2895 89
imp 2594 2896
imp 2897 89
= 369 5
imp 2231 89
imp 2899 2900
imp 2901 89
imp 2898 2902
imp 2894 2903
all 2904
* 524 517
+ 2906 17
= 2907 695
imp 2908 89
imp 1958 2909
imp 2910 89
= 7 695
imp 2912 89
all 2913
imp 2914 89
* 524 5
+ 2916 1
= 2917 695
imp 2918 89
imp 2915 2919
imp 2920 89
= 517 5
imp 2922 1104
imp 2923 89
imp 2921 2924
imp 2911 2925
all 2926
all 2927
= 670 1256
imp 2929 89
all 2930
imp 2931 89
* 695 117
+ 2933 17
= 2934 1256
imp 2935 89
imp 2932 2936
imp 2937 89
= 7 1256
imp 2939 89
all 2940
imp 2941 89
* 695 5
+ 2943 1
= 2944 1256
imp 2945 89
imp 2942 2946
imp 2947 89
imp 2948 1106
imp 2938 2949
all 2950
all 2951
all 2952
= 1087 1263
imp 2954 89
imp 1085 2955
imp 2956 89
= 1097 1263
imp 2958 89
imp 1095 2959
imp 2960 89
imp 2961 1106
imp 2957 2962
all 2963
all 2964
all 2965
all 2966
spec 1113 369 1345
spec 2967 132 2968
spec 2953 117 2969
spec 2928 5 2970
spec 2905 17 2971
spec 2884 1 2972
mp 2869 2973 1345
mp 2849 2974 1345
mp 2863 1345 1345
intro 2976
intro 2977
mp 2864 2975 2978
intro 2979
dne 2980
intro 2981
mp 2846 1345 1345
intro 2983
intro 2984
mp 2848 1345 2985
intro 2986
dne 2987
mp 2846 2982 2988
intro 2989
mp 1095 1345 1345
intro 2991
intro 2992
mp 2848 1345 2993
intro 2994
dne 2995
mp 1095 2990 2996
intro 2997
mp 2849 2998 1345
mp 2863 1345 2999
intro 3000
gen 3001
mp 2851 2862 3002
intro 3003
dne 3004
intro 3005
mp 1122 1345 1345
intro 3007
intro 3008
mp 1124 1345 3009
intro 3010
dne 3011
mp 1122 3006 3012
intro 3013
mp 1120 1345 1345
intro 3015
intro 3016
mp 1124 1345 3017
intro 3018
dne 3019
mp 1120 3014 3020
intro 3021
mp 1125 3022 1345
mp 37 1345 3023
intro 3024
gen 3025
mp 1127 2845 3026
intro 3027
dne 3028
mp 109 1345 3029
intro 3030
mp 1133 1345 1345
intro 3032
intro 3033
mp 1144 1345 3034
intro 3035
dne 3036
mp 1115 3037 1345
refl 1
law 3039
subst 822 1 0 3038 3040
mp 1116 1345 1345
intro 3042
intro 3043
mp 1131 1345 3044
intro 3045
dne 3046
mp 1115 3047 1345
subst 1103 0 1 3041 3048
mp 109 1345 3049
intro 3050
mp 2831 3031 3051
intro 3052
dne 3053
intro 3054
intro 3055
gen 3056
gen 3057
gen 3058
gen 3059
mp 1151 2830 3060
intro 3061
= 369 198
imp 3063 89
all 3064
spec 342 132 1345
= 221 288
imp 3067 89
all 3068
imp 3069 89
= 221 566
imp 3071 89
all 3072
imp 3073 89
imp 1754 234
imp 3074 3075
spec 2794 173 2795
spec 3076 132 3077
spec 2798 17 2799
mp 1746 3079 1772
mp 3070 3078 3080
mp 1085 1345 1345
intro 3082
intro 3083
mp 1090 1345 3084
intro 3085
dne 3086
mp 1085 3081 3087
mp 1710 3066 3088
= 132 17
imp 1102 89
imp 3090 3091
imp 3092 89
= 567 6
imp 3094 89
all 3095
imp 3096 89
* 198 132
+ 3098 117
= 3099 517
imp 3100 89
imp 3097 3101
imp 3102 89
* 198 17
+ 3104 5
= 3105 517
imp 3106 89
imp 178 3107
imp 3108 89
= 118 369
imp 3110 89
all 3111
imp 3112 89
= 1845 117
imp 3114 89
all 3115
imp 3116 89
+ 517 1
= 3118 5
imp 3119 89
all 3120
imp 3121 89
= 8 517
imp 3123 89
all 3124
imp 3125 89
= 369 1
imp 3126 3127
imp 3122 3128
spec 219 132 1345
spec 3129 17 3130
= 670 173
imp 3132 89
all 3133
imp 3134 89
* 6 117
+ 3136 17
= 3137 524
+ 58 132
= 3139 524
imp 3140 368
imp 3138 3141
imp 3135 3142
= 567 288
imp 3144 89
all 3145
imp 3146 89
* 173 5
+ 3148 117
= 3149 695
* 173 1
+ 3151 369
= 3152 695
imp 3153 209
imp 3150 3154
imp 3147 3155
all 3156
= 1561 566
imp 3158 89
all 3159
imp 3160 89
* 288 5
+ 3162 132
= 3163 1256
= 592 1256
imp 3165 209
imp 3164 3166
imp 3161 3167
all 3168
all 3169
= 574 1263
= 577 1263
imp 3172 209
imp 3171 3173
imp 572 3174
all 3175
all 3176
all 3177
= 574 1528
= 577 1528
imp 3180 209
imp 3179 3181
imp 572 3182
all 3183
all 3184
all 3185
all 3186
spec 586 517 1345
spec 3187 1 3188
spec 3178 5 3189
spec 3170 117 3190
spec 3157 17 3191
spec 3143 132 3192
mp 178 3193 1345
mp 3106 3194 1345
mp 3100 3195 1345
mp 3117 3131 3196
= 1561 173
imp 3198 89
all 3199
imp 3200 89
* 6 369
+ 3202 132
= 3203 524
+ 58 17
= 3205 524
imp 3206 3126
imp 3204 3207
imp 3201 3208
= 1600 288
imp 3210 89
all 3211
imp 3212 89
+ 3148 369
= 3214 695
+ 3151 117
= 3216 695
imp 3217 209
imp 3215 3218
imp 3213 3219
all 3220
= 2014 566
imp 3222 89
all 3223
imp 3224 89
+ 3162 517
= 3226 1256
imp 3227 3166
imp 3225 3228
all 3229
all 3230
spec 3178 117 3189
spec 3231 5 3232
spec 3221 132 3233
spec 3209 17 3234
mp 3097 3235 1345
mp 3100 3236 1345
mp 3106 3237 1345
mp 3113 3197 3238
mp 3090 1345 3239
+ 3098 5
= 3099 3241
+ 1 132
= 3243 42
imp 3244 3090
+ 1 369
= 3246 13
imp 3247 2899
all 3248
spec 46 117 1345
spec 3249 5 3250
spec 3245 3098 3251
= 3203 1
= 524 1
= 3137 3205
= 1 369
refl 132
law 3257
subst 3256 132 17 3239 3258
refl 3105
law 3260
subst 3255 17 132 3259 3261
= 1 3137
subst 3263 3105 517 1345 3261
subst 3254 3105 3241 3262 3264
subst 3253 517 3241 3265 1345
mp 3242 3252 3266
mp 1102 3240 3267
intro 3268
intro 3269
mp 3106 1345 1345
intro 3271
intro 3272
mp 3108 1345 3273
intro 3274
dne 3275
mp 3106 3270 3276
intro 3277
mp 178 1345 1345
intro 3279
intro 3280
mp 3108 1345 3281
intro 3282
dne 3283
mp 178 3278 3284
intro 3285
= 670 5
imp 3287 89
all 3288
imp 3289 89
+ 2444 17
= 3291 524
imp 3292 89
imp 3290 3293
imp 3294 89
subst 3295 369 198 1345 1345
mp 3109 3286 3296
intro 3297
mp 3100 1345 1345
intro 3299
intro 3300
mp 3102 1345 3301
intro 3302
dne 3303
mp 3100 3298 3304
intro 3305
mp 3097 1345 1345
intro 3307
intro 3308
mp 3102 1345 3309
intro 3310
dne 3311
mp 3097 3306 3312
intro 3313
* 1 369
+ 3315 132
= 3316 524
imp 3317 89
imp 1764 3318
imp 3319 89
subst 3320 369 198 1345 1345
mp 3103 3314 3321
mp 3093 1345 3322
intro 3323
gen 3324
mp 3065 3089 3325
intro 3326
dne 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
gen 3333
gen 3334
gen 3335
mp 1114 3062 3336
intro 3337
spec 779 1 1345
spec 778 5 3339
mp 421 1378 1345
intro 3341
mp 968 3340 3342
intro 3343
mp 1069 1345 1345
intro 3345
intro 3346
mp 1071 1345 3347
intro 3348
dne 3349
mp 1069 3344 3350
intro 3351
mp 1065 1345 1345
intro 3353
intro 3354
mp 1071 1345 3355
intro 3356
dne 3357
mp 1065 3352 3358
intro 3359
mp 1072 1345 1345
intro 3361
intro 3362
mp 1074 1345 3363
intro 3364
dne 3365
mp 1072 3360 3366
intro 3367
mp 1074 1345 2511
intro 3369
dne 3370
mp 838 3368 3371
intro 3372
mp 1075 3373 1345
intro 3374
intro 3375
intro 3376
gen 3377
gen 3378
gen 3379
mp 1081 3338 3380
intro 3381
spec 92 5 1345
mp 1046 1345 3383
imp 821 2206
imp 502 3385
all 3386
imp 3387 89
imp 2339 3388
imp 3389 89
spec 841 17 1436
mp 421 3391 1345
mp 733 3392 1345
mp 428 3393 1345
= 670 980
imp 3395 89
all 3396
imp 3397 89
= 729 132
imp 3399 89
all 3400
imp 3401 89
= 567 344
imp 3403 89
all 3404
imp 3405 89
imp 384 1182
imp 733 3407
all 3408
imp 821 2746
imp 373 3410
all 3411
imp 3412 89
imp 3402 3413
imp 3414 89
imp 3409 3415
imp 3406 3416
imp 733 3417
imp 3402 3418
spec 1041 17 1345
spec 3419 5 3420
mp 2339 3421 1345
mp 838 3422 1345
mp 3398 3423 1345
mp 1069 3424 1345
mp 3390 3394 3425
intro 3426
intro 3427
intro 3428
gen 3429
mp 1049 3384 3430
intro 3431
mp 1052 2509 3432
intro 3433
intro 3434
intro 3435
intro 3436
intro 3437
gen 3438
gen 3439
mp 1061 3382 3440
intro 3441
spec 342 1 1345
= 221 722
imp 3444 89
all 3445
imp 3446 89
imp 733 234
imp 3447 3448
spec 2794 722 2795
spec 3449 1 3450
spec 107 51 1345
mp 3447 3451 3452
mp 733 3453 1345
mp 234 3443 3454
imp 209 1066
imp 733 3456
all 3457
= 567 860
imp 3459 89
all 3460
imp 3461 89
imp 209 1182
imp 733 3463
all 3464
imp 3465 3415
imp 3462 3466
imp 3402 3467
spec 1028 17 1345
spec 3468 1 3469
mp 2339 3470 1345
subst 3406 5 198 1345 1345
mp 993 3471 3472
imp 1120 1182
imp 733 3474
spec 3475 1 1345
mp 733 3476 1345
subst 2206 17 6 1345 2297
spec 180 1 1345
spec 179 5 3479
mp 209 3480 1345
subst 191 6 17 3478 3481
mp 428 3477 3482
intro 3483
intro 3484
gen 3485
mp 3458 3473 3486
mp 3390 1345 3487
intro 3488
gen 3489
mp 201 3455 3490
intro 3491
dne 3492
intro 3493
intro 3494
intro 3495
intro 3496
gen 3497
gen 3498
mp 1042 3442 3499
intro 3500
= 866 132
imp 3502 89
all 3503
imp 3504 89
imp 3462 89
imp 3505 3506
imp 3507 89
imp 3508 113
all 3509
imp 3510 787
imp 733 3511
all 3512
imp 3513 89
imp 838 3514
imp 3515 89
imp 1024 3516
imp 3516 1024
imp 3518 89
imp 3517 3519
spec 1013 5 1345
mp 3518 1345 1345
intro 3522
intro 3523
mp 3520 3521 3524
intro 3525
dne 3526
imp 269 1066
imp 733 3528
spec 3529 1 1345
mp 733 3530 1345
imp 3290 89
imp 3532 269
spec 779 5 1345
spec 3533 1 3534
imp 3508 89
all 3536
spec 907 17 1345
= 567 132
imp 3539 89
all 3540
imp 3541 89
spec 186 117 1345
* 288 288
+ 3544 1
= 3545 132
imp 3546 89
all 3547
imp 3548 89
= 567 3544
imp 3550 89
all 3551
imp 3552 89
* 566 566
= 1561 3554
imp 3555 89
all 3556
imp 3557 89
+ 3554 1
= 3559 5
imp 3560 89
all 3561
imp 3562 89
imp 3563 1764
imp 3558 3564
= 1600 17
imp 3566 89
all 3567
imp 3568 89
imp 113 2011
imp 3569 3570
all 3571
* 173 173
spec 130 288 1345
spec 3572 3573 3574
spec 3565 117 3575
mp 3553 3576 1345
= 3545 344
imp 3578 89
all 3579
imp 3580 89
= 3559 980
imp 3582 89
all 3583
imp 3584 89
= 981 5
imp 3586 89
all 3587
imp 3588 89
imp 3589 3563
imp 3585 3590
* 568 568
+ 3592 1
= 3593 17
imp 3594 89
all 3595
imp 3596 89
= 3593 5
imp 3598 89
all 3599
imp 3600 89
imp 113 3601
imp 3597 3602
all 3603
* 1 1
spec 130 3573 1345
spec 3604 3605 3606
spec 3591 117 3607
= 567 17
imp 3609 89
all 3610
imp 3611 89
= 3559 69
imp 3613 89
all 3614
imp 3615 89
imp 1754 3616
imp 3612 3617
= 1561 117
imp 3619 89
all 3620
imp 3621 89
* 568 17
+ 3623 1
= 3624 153
imp 3625 89
all 3626
imp 3627 89
imp 113 3628
imp 3622 3629
all 3630
= 1600 117
imp 3632 89
all 3633
imp 3634 89
* 1599 17
+ 3636 1
= 3637 153
imp 3638 89
all 3639
imp 3640 89
imp 113 3641
imp 3635 3642
all 3643
all 3644
spec 162 173 1345
spec 3645 1 3646
spec 3631 173 3647
spec 3618 1 3648
= 670 17
imp 3650 89
all 3651
imp 3652 89
imp 126 1754
imp 912 3654
spec 1767 5 1768
spec 3655 1 3656
mp 3653 3657 1345
= 866 369
imp 3659 89
all 3660
imp 3661 89
= 1561 860
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3662 3667
imp 3668 89
imp 3669 126
spec 3670 1 1345
mp 3508 3671 1345
mp 113 3658 3672
mp 3290 3649 3673
mp 3290 3674 3673
mp 3581 3608 3675
mp 3505 1345 1345
intro 3677
intro 3678
mp 3507 1345 3679
intro 3680
dne 3681
mp 3505 3676 3682
mp 3549 3577 3683
mp 3542 3543 3684
mp 89 1345 3685
intro 3686
gen 3687
mp 3537 3538 3688
intro 3689
dne 3690
intro 3691
mp 777 3535 3692
mp 209 3531 3693
mp 421 3694 1345
intro 3695
intro 3696
intro 3697
gen 3698
mp 3513 2509 3699
intro 3700
mp 3516 3527 3701
intro 3702
intro 3703
intro 3704
gen 3705
gen 3706
mp 1029 3501 3707
intro 3708
imp 996 89
all 3710
spec 907 5 1345
= 174 117
imp 3713 89
all 3714
imp 3715 89
imp 3290 829
imp 2339 3717
imp 771 3718
spec 842 5 1345
spec 3719 17 3720
mp 1065 3721 1345
mp 838 3722 1345
imp 191 3290
imp 3135 3724
imp 113 1754
imp 3612 3726
all 3727
spec 130 6 1345
spec 3728 198 3729
spec 3725 17 3730
= 670 6
imp 3732 89
all 3733
imp 3734 89
imp 126 3735
spec 180 5 1345
spec 3736 1 3737
imp 3508 126
spec 3739 1 1345
mp 996 3740 1345
mp 113 3738 3741
mp 178 3731 3742
imp 3508 1120
spec 937 17 1345
mp 2339 1345 1345
intro 3746
intro 3747
mp 3389 1345 3748
intro 3749
dne 3750
mp 2339 3745 3751
spec 3744 1 3752
mp 996 3753 1345
mp 428 3743 3754
mp 3716 3723 3755
mp 3390 3756 1345
mp 89 1345 3757
intro 3758
gen 3759
mp 3711 3712 3760
intro 3761
dne 3762
intro 3763
intro 3764
intro 3765
gen 3766
mp 1005 1435 3767
intro 3768
intro 3769
mp 1009 1345 3770
imp 3669 113
all 3772
imp 3773 1066
imp 733 3774
spec 3775 1 1345
= 51 1
imp 3777 89
imp 3778 733
imp 234 3779
spec 215 51 1345
spec 3780 1 3781
spec 2698 1 2699
mp 102 3783 2801
spec 962 1 1345
spec 961 17 3785
= 64 17
spec 419 5 1345
= 2405 1
= 1 69
= 70 2760
spec 66 5 1345
spec 3791 1 3792
refl 59
law 3794
subst 3790 59 64 3793 3795
subst 3789 59 17 1345 3796
mp 3787 3788 3797
intro 3798
mp 421 3786 3799
spec 3449 17 3450
mp 3447 3801 3452
mp 2339 3802 1345
mp 498 2785 3803
mp 2782 3804 2812
intro 3805
mp 2831 3800 3806
subst 196 0 1 1345 2704
mp 196 3807 3808
intro 3809
mp 2696 3784 3810
mp 234 3782 3811
= 5 17
imp 3290 1104
spec 194 5 1345
spec 3814 17 3815
mp 3716 3816 1345
subst 822 1 51 1345 3040
spec 53 5 1345
subst 1043 51 1 3818 3819
subst 3790 59 5 3820 3795
subst 1103 59 17 1345 3821
mp 3813 3817 3822
intro 3823
refl 51
law 3825
subst 820 51 1 1345 3826
mp 820 3824 3827
intro 3828
mp 3778 3812 3829
mp 733 3776 3830
= 981 132
imp 3832 89
all 3833
imp 3834 89
* 117 117
+ 3836 1
= 3837 369
imp 3838 89
all 3839
imp 3840 89
imp 3841 3670
= 981 517
imp 3843 89
all 3844
imp 3845 89
= 866 517
imp 3847 89
all 3848
imp 3849 89
= 1600 860
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3850 3855
imp 3856 89
imp 3857 113
imp 3846 3858
all 3859
spec 1000 117 1345
spec 3860 5 3861
spec 3842 1 3862
all 1123
imp 3864 89
= 981 353
imp 3866 89
all 3867
imp 3868 89
= 3837 1086
imp 3870 89
all 3871
imp 3872 89
+ 1086 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
= 3837 5
imp 3879 89
all 3880
imp 3881 89
imp 3878 3882
imp 3873 3883
* 132 132
+ 3885 1
= 3886 17
imp 3887 89
all 3888
imp 3889 89
= 3886 5
imp 3891 89
all 3892
imp 3893 89
imp 113 3894
imp 3890 3895
all 3896
spec 130 344 1345
spec 3897 69 3898
spec 3884 117 3899
= 25 17
imp 3901 89
all 3902
imp 3903 89
= 118 132
imp 3905 89
all 3906
imp 3907 89
= 3837 1096
imp 3909 89
all 3910
imp 3911 89
imp 126 3912
imp 3908 3913
= 152 2570
imp 3915 89
all 3916
imp 3917 89
imp 113 3918
imp 2066 3919
all 3920
= 2663 153
imp 3922 89
all 3923
imp 3924 89
imp 113 3925
imp 3117 3926
all 3927
all 3928
spec 162 5 1345
spec 3929 17 3930
spec 3921 5 3931
spec 3914 5 3932
imp 122 89
imp 640 89
imp 3935 368
spec 211 17 1345
spec 3936 5 3937
mp 3934 3938 1345
mp 380 3933 3939
spec 97 5 1345
mp 3904 3940 3941
mp 3869 3900 3942
imp 2404 3878
spec 115 69 1345
spec 3944 117 3945
mp 2402 3946 1345
mp 3865 3943 3947
mp 3835 3863 3948
mp 3508 3949 1345
intro 3950
gen 3951
mp 3510 3831 3952
mp 421 3953 3799
mp 89 1345 3954
intro 3955
all 3739
spec 3775 5 1345
mp 838 3958 1345
= 3837 132
imp 3960 89
all 3961
imp 3962 89
= 3886 369
imp 3964 89
all 3965
imp 3966 89
imp 3669 640
imp 3967 3968
spec 3860 17 3861
spec 3969 1 3970
= 3837 353
imp 3972 89
all 3973
imp 3974 89
= 3886 1086
imp 3976 89
all 3977
imp 3978 89
imp 3878 3894
imp 3979 3980
* 369 369
+ 3982 1
= 3983 17
imp 3984 89
all 3985
imp 3986 89
= 3983 5
imp 3988 89
all 3989
imp 3990 89
imp 113 3991
imp 3987 3992
all 3993
spec 130 980 1345
spec 3994 69 3995
spec 3981 117 3996
= 118 117
imp 3998 89
all 3999
imp 4000 89
= 133 132
imp 4002 89
all 4003
imp 4004 89
= 3886 1096
imp 4006 89
all 4007
imp 4008 89
imp 640 4009
imp 4005 4010
= 1845 369
imp 4012 89
all 4013
imp 4014 89
= 2663 2570
imp 4016 89
all 4017
imp 4018 89
imp 113 4019
imp 4015 4020
all 4021
= 3118 117
imp 4023 89
all 4024
imp 4025 89
= 2596 153
imp 4027 89
all 4028
imp 4029 89
imp 113 4030
imp 4026 4031
all 4032
all 4033
spec 162 17 1345
spec 4034 17 4035
spec 4022 17 4036
spec 4011 5 4037
spec 97 17 1345
mp 4001 4038 4039
mp 122 4040 1345
mp 3975 3997 4041
mp 3865 4042 3947
mp 3963 3971 4043
mp 3508 4044 1345
intro 4045
gen 4046
mp 3957 3959 4047
mp 1065 4048 1345
mp 89 1345 4049
intro 4050
mp 205 3956 4051
intro 4052
dne 4053
mp 89 1345 4054
intro 4055
gen 4056
mp 272 1345 4057
intro 4058
dne 4059
intro 4060
mp 384 4061 1463
intro 4062
mp 733 4063 1468
intro 4064
mp 970 4065 1476
intro 4066
mp 273 4067 1481
intro 4068
mp 973 4069 1345
mp 89 1345 4070
intro 4071
gen 4072
mp 975 1452 4073
intro 4074
dne 4075
intro 4076
dne 4077
intro 4078
mp 1005 1345 1345
intro 4080
intro 4081
mp 1007 1345 4082
intro 4083
dne 4084
mp 1005 4079 4085
intro 4086
mp 1007 1345 1420
intro 4088
dne 4089
mp 733 4087 4090
intro 4091
mp 1008 4092 1345
intro 4093
mp 1010 3771 4094
intro 4095
gen 4096
mp 1014 3709 4097
intro 4098
+ 860 1
= 4100 117
imp 4101 89
all 4102
imp 4103 89
= 567 3573
imp 4105 89
all 4106
imp 4107 89
+ 3573 1
= 4109 5
imp 4110 89
all 4111
imp 4112 89
imp 4113 1754
imp 4108 4114
* 198 198
spec 1767 4116 1768
spec 4115 17 4117
mp 993 1345 1345
intro 4119
intro 4120
mp 995 1345 4121
intro 4122
dne 4123
mp 993 4118 4124
= 4100 980
imp 4126 89
all 4127
imp 4128 89
= 4109 3836
imp 4130 89
all 4131
imp 4132 89
imp 3882 4113
imp 4133 4134
= 3545 17
imp 4136 89
all 4137
imp 4138 89
= 3545 5
imp 4140 89
all 4141
imp 4142 89
imp 113 4143
imp 4139 4144
all 4145
spec 130 4116 1345
spec 4146 344 4147
spec 4135 17 4148
= 4109 153
imp 4150 89
all 4151
imp 4152 89
imp 191 4153
imp 3716 4154
* 288 17
+ 4156 1
= 4157 1096
imp 4158 89
all 4159
imp 4160 89
imp 113 4161
imp 1521 4162
all 4163
* 566 17
+ 4165 1
= 4166 153
imp 4167 89
all 4168
imp 4169 89
imp 113 4170
imp 912 4171
all 4172
all 4173
spec 162 198 1345
spec 4174 5 4175
spec 4164 198 4176
spec 4155 5 4177
mp 384 4178 1345
mp 384 4179 1345
mp 4129 4149 4180
mp 985 4181 1345
mp 4104 4125 4182
mp 1741 1742 4183
intro 4184
mp 968 3340 4185
intro 4186
intro 4187
gen 4188
gen 4189
gen 4190
mp 1001 4099 4191
intro 4192
spec 950 1 1345
mp 733 4194 1345
mp 829 4195 1345
imp 428 89
imp 733 4197
imp 4198 89
imp 4199 89
imp 421 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
spec 4203 1 1345
spec 961 5 3785
mp 273 4207 1345
= 0 5
spec 2783 5 2784
spec 3449 5 3450
mp 3447 4211 3452
mp 838 4212 1345
mp 230 4210 4213
refl 5
law 4215
subst 1018 5 0 1345 4216
mp 4209 4214 4217
intro 4218
mp 959 4208 4219
mp 196 4220 3808
intro 4221
mp 2696 3784 4222
mp 234 3782 4223
mp 820 1345 3827
intro 4225
mp 3778 4224 4226
mp 733 1345 4227
spec 215 1 1345
spec 214 5 4229
spec 966 1 1345
spec 965 5 4231
mp 273 4232 1345
mp 959 4233 4219
mp 209 4230 4234
mp 939 4235 1345
mp 384 4228 4236
intro 4237
mp 970 1403 4238
intro 4239
mp 973 4206 4240
intro 4241
intro 4242
mp 939 1345 1345
intro 4244
intro 4245
mp 941 1345 4246
intro 4247
dne 4248
mp 939 4243 4249
intro 4250
mp 821 1345 1345
intro 4252
intro 4253
mp 941 1345 4254
intro 4255
dne 4256
mp 821 4251 4257
intro 4258
mp 942 1345 1345
intro 4260
intro 4261
mp 944 1345 4262
intro 4263
dne 4264
mp 942 4259 4265
intro 4266
mp 944 1345 1405
intro 4268
dne 4269
mp 273 4267 4270
intro 4271
mp 945 4272 1345
mp 4205 1345 4273
intro 4274
gen 4275
mp 947 4196 4276
intro 4277
dne 4278
intro 4279
intro 4280
gen 4281
mp 979 4193 4282
intro 4283
all 1163
imp 4285 89
= 118 153
imp 4287 89
all 4288
imp 4289 89
= 133 151
imp 4291 89
all 4292
imp 4293 89
= 152 5
imp 4295 89
all 4296
imp 4297 89
imp 4298 640
imp 4294 4299
spec 1856 70 1857
spec 4300 5 4301
= 133 1096
imp 4303 89
all 4304
imp 4305 89
imp 234 4306
spec 264 17 1345
spec 4307 1 4308
mp 196 1345 3808
intro 4310
mp 2696 3784 4311
mp 234 4309 4312
mp 4290 4302 4313
= 153 1
imp 4315 4298
spec 115 70 1345
spec 4316 5 4317
mp 764 4318 1345
mp 4286 4314 4319
intro 4320
* 17 0
mul0 17
law 4323
= 153 243
refl 70
law 4326
subst 4325 1 0 1345 4327
subst 4315 4322 0 4324 4328
= 1 153
subst 4330 70 5 1345 4327
subst 1103 70 0 4329 4331
mp 958 1345 4332
intro 4333
mp 197 4321 4334
mp 122 1345 4335
intro 4336
gen 4337
mp 766 1345 4338
intro 4339
dne 4340
intro 4341
intro 4342
gen 4343
gen 4344
mp 967 4284 4345
intro 4346
spec 956 1 1345
subst 273 5 0 1345 1345
mp 955 4348 4349
mp 196 1345 4350
intro 4351
intro 4352
intro 4353
gen 4354
gen 4355
mp 963 4347 4356
intro 4357
subst 2754 48 5 1345 2751
subst 1103 48 0 2755 4359
mp 958 1345 4360
intro 4361
gen 4362
mp 954 1345 4363
intro 4364
dne 4365
intro 4366
gen 4367
mp 957 4358 4368
intro 4369
imp 1018 89
imp 4371 89
imp 821 4372
imp 4373 89
imp 4374 89
imp 421 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
spec 4378 1 1345
mp 939 4252 1345
intro 4382
mp 942 1403 4383
intro 4384
mp 945 4381 4385
intro 4386
mp 4380 1345 4387
intro 4388
dne 4389
intro 4390
intro 4391
gen 4392
mp 825 1375 4393
intro 4394
mp 828 1345 4395
intro 4396
dne 4397
intro 4398
intro 4399
gen 4400
mp 951 4370 4401
intro 4402
imp 996 428
imp 2339 4404
spec 934 5 1345
spec 4405 1 4406
mp 838 4407 1345
mp 885 4408 1345
intro 4409
gen 4410
intro 4411
gen 4412
mp 938 4403 4413
intro 4414
imp 277 428
spec 564 5 1345
spec 4416 1 4417
= 174 17
imp 4419 89
all 4420
imp 4421 89
spec 186 5 1345
= 981 17
imp 4424 89
all 4425
imp 4426 89
= 174 980
imp 4428 89
all 4429
imp 4430 89
= 670 3836
imp 4432 89
all 4433
imp 4434 89
imp 3882 3290
imp 4435 4436
spec 3728 344 3729
spec 4437 5 4438
spec 930 5 1345
mp 838 4440 1345
mp 4431 4439 4441
= 981 344
imp 4443 89
all 4444
imp 4445 89
= 3837 980
imp 4447 89
all 4448
imp 4449 89
imp 3589 3882
imp 4450 4451
spec 3897 3605 3898
spec 4452 5 4453
= 3837 69
imp 4455 89
all 4456
imp 4457 89
imp 126 4458
imp 122 4459
spec 3929 1 3930
spec 160 5 4461
spec 4460 1 4462
mp 113 4463 1345
mp 113 4464 1345
mp 4446 4454 4465
mp 878 1345 1345
intro 4467
intro 4468
mp 884 1345 4469
intro 4470
dne 4471
mp 878 4466 4472
mp 4427 4442 4473
mp 4422 4423 4474
intro 4475
mp 205 4418 4476
intro 4477
intro 4478
gen 4479
gen 4480
mp 935 4415 4481
intro 4482
* 51 5
s 4484
+ 4485 1
= 4486 344
imp 4487 89
all 4488
imp 4489 89
= 7 4485
imp 4491 89
all 4492
imp 4493 89
* 51 17
s 4495
= 174 4496
imp 4497 89
all 4498
imp 4499 89
+ 4496 1
= 4501 5
imp 4502 89
all 4503
imp 4504 89
imp 4505 191
imp 4500 4506
imp 113 3290
imp 3653 4508
all 4509
s 55
spec 130 198 1345
spec 4510 4511 4512
spec 4507 3605 4513
= 198 4511
= 6 1
imp 4516 191
spec 115 198 1345
spec 4517 4511 4518
= 1 4485
= 4485 1
+ 1 51
spec 15 1 1345
spec 14 51 4523
+ 5 51
= 1 4525
= 4525 1
s 2723
+ 5 0
s 4529
= 4530 198
add0 1
law 4532
refl 4528
law 4534
subst 4531 2723 1 4533 4535
addS 1 0
law 4537
subst 4527 4528 198 4536 4538
refl 4522
law 4540
subst 4526 4522 198 4539 4541
= 4485 198
spec 56 1 1345
refl 4511
law 4545
subst 4543 55 1 4544 4546
subst 4521 198 4522 4542 4547
subst 4521 4522 221 4524 4548
subst 4520 4511 221 4549 4546
subst 4516 4522 221 4524 4542
subst 4516 221 4511 4550 4551
mp 4515 4519 4552
mp 4494 4514 4553
= 4501 980
imp 4555 89
all 4556
imp 4557 89
imp 3589 4505
imp 4558 4559
* 51 117
s 4561
+ 4562 1
= 4563 17
imp 4564 89
all 4565
imp 4566 89
= 4563 5
imp 4568 89
all 4569
imp 4570 89
imp 113 4571
imp 4567 4572
all 4573
spec 130 4511 1345
spec 4574 3605 4575
spec 4560 3605 4576
= 4501 69
imp 4578 89
all 4579
imp 4580 89
imp 113 4581
imp 230 4582
imp 838 4583
= 4501 153
imp 4585 89
all 4586
imp 4587 89
imp 113 4588
imp 230 4589
imp 2339 4590
all 4591
all 4592
spec 924 51 1345
spec 4593 1 4594
spec 4592 1 4595
spec 4584 1 4596
mp 733 4597 1345
mp 234 4598 3454
spec 97 1 1345
mp 97 4599 4600
mp 4490 4577 4601
= 3605 3605
= 344 1
imp 4604 3589
spec 115 3605 1345
spec 4605 3605 4606
refl 3605
law 4608
mp 4603 4607 4609
mp 870 4602 4610
mp 4490 4554 4611
intro 4612
gen 4613
mp 931 4483 4614
intro 4615
= 914 4165
imp 4617 89
all 4618
imp 4619 89
s 2556
+ 4621 1
* 568 117
= 4622 4623
imp 4624 89
all 4625
imp 4626 89
+ 4623 1
= 4628 5
imp 4629 89
all 4630
imp 4631 89
= 4622 5
imp 4633 89
all 4634
imp 4635 89
imp 4632 4636
imp 4627 4637
* 517 132
s 4639
+ 4640 1
= 4641 17
imp 4642 89
all 4643
imp 4644 89
= 4641 5
imp 4646 89
all 4647
imp 4648 89
imp 113 4649
imp 4645 4650
all 4651
s 153
spec 130 4653 1345
spec 4652 3162 4654
spec 4638 70 4655
+ 151 51
+ 4657 1
= 4658 4165
imp 4659 89
all 4660
imp 4661 89
= 914 4657
imp 4663 89
all 4664
imp 4665 89
+ 2556 51
= 4622 4667
imp 4668 89
all 4669
imp 4670 89
+ 4667 1
= 4672 5
imp 4673 89
all 4674
imp 4675 89
imp 4676 4636
imp 4671 4677
+ 153 51
spec 4652 4679 4654
spec 4678 3162 4680
= 4653 4679
= 913 1
imp 4683 4636
spec 115 4653 1345
spec 4684 4679 4685
* 5 117
+ 51 4687
= 1 4657
= 4657 1
+ 4687 51
* 17 132
+ 4692 1
+ 1 4692
= 4693 4694
spec 15 4687 1345
spec 4695 51 4696
= 4657 4522
spec 2714 5 2715
refl 4679
law 4700
subst 4698 153 4687 4699 4701
subst 4690 4691 4688 4697 4702
subst 4689 4679 4688 4703 4701
s 4687
+ 4692 51
= 1 4706
= 4706 1
+ 4687 0
s 4709
+ 4692 0
s 4711
= 4712 198
add0 4687
law 4714
refl 4710
law 4716
subst 4713 4709 4687 4715 4717
addS 4687 0
law 4719
subst 4708 4710 4705 4718 4720
refl 4691
law 4722
subst 4707 4691 4705 4721 4723
= 913 198
refl 4653
law 4726
subst 4725 153 4687 4699 4727
subst 4683 4705 4691 4724 4728
subst 4683 4691 4688 4697 4729
subst 4683 4688 4679 4704 4730
mp 4682 4686 4731
mp 4666 4681 4732
+ 151 17
+ 4734 1
= 4735 4165
imp 4736 89
all 4737
imp 4738 89
= 4658 4734
imp 4740 89
all 4741
imp 4742 89
+ 2556 117
= 4672 4744
imp 4745 89
all 4746
imp 4747 89
+ 4744 1
= 4749 5
imp 4750 89
all 4751
imp 4752 89
imp 4753 4676
imp 4748 4754
+ 4639 51
+ 4756 1
= 4757 17
imp 4758 89
all 4759
imp 4760 89
= 4757 5
imp 4762 89
all 4763
imp 4764 89
imp 113 4765
imp 4761 4766
all 4767
+ 153 5
spec 130 4679 1345
spec 4768 4769 4770
spec 4755 3162 4771
= 152 151
imp 4773 89
all 4774
imp 4775 89
= 2557 2556
imp 4777 89
all 4778
imp 4779 89
+ 2556 5
= 4672 4781
imp 4782 89
all 4783
imp 4784 89
imp 234 4785
imp 4780 4786
+ 4639 1
= 4788 4639
imp 4789 89
all 4790
imp 4791 89
+ 4639 17
+ 4793 1
+ 4639 5
= 4794 4795
imp 4796 89
all 4797
imp 4798 89
imp 113 4799
imp 4792 4800
all 4801
* 524 369
+ 4803 1
= 4804 117
imp 4805 89
all 4806
imp 4807 89
+ 4803 17
+ 4809 1
= 4810 140
imp 4811 89
all 4812
imp 4813 89
imp 113 4814
imp 4808 4815
all 4816
all 4817
spec 149 153 1345
spec 4818 153 4819
spec 4802 51 4820
spec 4787 5 4821
spec 97 153 1345
mp 4776 4822 4823
mp 230 4824 1345
mp 4743 4772 4825
= 4769 3162
= 4734 1
imp 4828 4753
spec 115 4769 1345
spec 4829 3162 4830
+ 5 4687
= 1 4165
= 4165 1
+ 51 117
* 4835 5
+ 51 132
* 4837 17
= 4838 1
+ 4484 153
+ 4495 151
= 4841 1
+ 5 153
+ 17 151
= 4844 25
refl 4843
law 4846
subst 4845 153 4687 4699 4847
+ 1 151
= 4841 4849
spec 56 5 1345
refl 4840
law 4852
subst 4850 4484 5 4851 4853
subst 4842 4843 4832 4848 4854
* 4837 1
+ 55 2392
= 4856 4857
+ 51 5
* 4859 1
+ 55 59
= 4860 4861
all 4862
spec 80 51 1345
spec 4863 117 4864
spec 4858 5 4865
subst 4839 4840 4832 4855 4866
= 4165 2760
= 566 1
+ 117 51
= 133 3243
spec 15 117 1345
spec 4871 51 4872
+ 132 51
= 1 4874
= 4874 1
+ 117 0
s 4877
+ 132 0
s 4879
= 4880 198
add0 117
law 4882
refl 4878
law 4884
subst 4881 4877 117 4883 4885
addS 117 0
law 4887
subst 4876 4878 288 4886 4888
refl 4870
law 4890
subst 4875 4870 288 4889 4891
subst 4869 4870 4835 4873 4892
refl 3162
law 4894
subst 4868 288 4835 4893 4895
subst 4834 4836 4832 4867 4896
subst 4833 3162 4832 4897 4895
+ 4687 5
spec 4695 5 4696
= 4734 42
refl 4769
law 4902
subst 4901 153 4687 4699 4903
subst 4828 4899 4832 4900 4904
subst 4828 4832 3162 4898 4905
mp 4827 4831 4906
mp 4739 4826 4907
mp 4662 4733 4908
mp 4620 4656 4909
= 4628 1096
imp 4911 89
all 4912
imp 4913 89
imp 126 4914
imp 1565 4915
= 3637 2570
imp 4917 89
all 4918
imp 4919 89
imp 113 4920
imp 1604 4921
all 4922
= 2014 117
imp 4924 89
all 4925
imp 4926 89
* 1935 17
+ 4928 1
= 4929 153
imp 4930 89
all 4931
imp 4932 89
imp 113 4933
imp 4927 4934
all 4935
all 4936
spec 162 288 1345
spec 4937 17 4938
spec 4923 5 4939
spec 4916 1 4940
mp 912 4941 1345
mp 113 4942 1345
mp 4170 4910 4943
intro 4944
intro 4945
intro 4946
gen 4947
gen 4948
gen 4949
gen 4950
mp 925 4616 4951
intro 4952
= 866 173
imp 4954 89
all 4955
imp 4956 89
s 173
+ 4958 1
= 4959 860
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 907 4969
all 4970
= 866 0
imp 4972 89
all 4973
imp 4974 89
= 221 860
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4975 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
ind 907
spec 4983 0 1345
mp 857 4987 1345
intro 4988
mp 4985 4986 4989
= 866 566
imp 4991 89
all 4992
imp 4993 89
+ 1682 1
= 4995 860
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 996 5005
spec 903 5 1345
spec 5006 1 5007
mp 885 5008 1345
mp 901 1345 5009
intro 5010
gen 5011
mp 906 1345 5012
intro 5013
dne 5014
intro 5015
gen 5016
mp 4971 4990 5017
mp 908 4953 5018
intro 5019
= 4100 173
imp 5021 89
all 5022
imp 5023 89
* 1672 1672
= 4959 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
spec 899 198 1345
* 4958 4958
= 7 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 4113 5039
imp 5040 89
= 8 3573
imp 5042 89
all 5043
imp 5044 89
= 860 1
imp 5045 5046
imp 4113 5047
spec 219 4116 1345
spec 5048 6 5049
= 891 5
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
= 8 288
imp 5056 89
all 5057
imp 5058 89
imp 5055 5059
spec 779 6 1345
spec 5060 4116 5061
mp 4964 5062 1345
mp 5024 5050 5063
mp 882 1345 1345
intro 5065
intro 5066
mp 884 1345 5067
intro 5068
dne 5069
mp 882 5064 5070
spec 873 198 1345
subst 5041 4116 6 5071 5072
mp 5032 5033 5073
intro 5074
mp 901 1345 5075
intro 5076
spec 899 1 1345
= 25 173
imp 5079 89
all 5080
imp 5081 89
imp 126 3589
imp 985 5083
= 3837 17
imp 5085 89
all 5086
imp 5087 89
imp 113 3882
imp 5088 5089
all 5090
spec 130 3605 1345
spec 5091 5 5092
spec 5084 6 5093
mp 878 5094 4472
spec 107 5 1345
mp 5082 5095 5096
mp 4957 1345 5097
mp 4963 5098 1345
intro 5099
mp 4966 5078 5100
intro 5101
mp 901 1345 5102
intro 5103
mp 4964 5077 5104
intro 5105
dne 5106
intro 5107
gen 5108
gen 5109
mp 904 5020 5110
intro 5111
spec 97 3605 1345
mp 870 1345 5113
spec 864 1 1345
mp 864 5114 5115
intro 5116
gen 5117
mp 874 5112 5118
intro 5119
s 3605
+ 1 1
+ 5121 5122
= 5123 4116
spec 862 5122 1345
+ 5 5
+ 858 5126
= 5127 1
+ 1 3605
+ 1 5129
+ 51 5130
= 1 860
* 221 221
* 4859 4859
= 5134 1
+ 221 5129
+ 4859 1
+ 51 8
= 5137 5138
all 5139
spec 23 51 1345
spec 5140 1 5141
spec 5139 5129 5142
* 51 221
* 1 221
+ 5144 5145
* 51 4859
* 5 4859
+ 5147 5148
= 5149 1
+ 221 5145
+ 4859 5148
= 5152 5137
= 5148 1
+ 52 3605
* 5 51
+ 5156 344
+ 1 344
= 5157 5158
spec 53 1 1345
refl 5155
law 5161
subst 5159 52 1 5160 5162
* 5 221
+ 5156 59
= 5164 5165
spec 74 1 1345
spec 73 51 5167
spec 5166 1 5168
subst 5154 5155 5129 5163 5169
refl 5151
law 5171
subst 5153 5145 5129 5170 5172
+ 1 5148
= 5149 5174
= 5147 1
+ 850 55
+ 850 4484
= 5178 1
+ 51 55
+ 51 4484
= 5181 221
refl 5180
law 5183
subst 5182 55 1 4544 5184
+ 1 4484
= 5178 5186
spec 56 51 1345
refl 5177
law 5189
subst 5187 850 51 5188 5190
subst 5179 5180 221 5185 5191
= 5144 5177
* 51 8
+ 4484 55
= 5194 5195
all 5196
spec 74 51 1345
spec 5197 51 5198
spec 5193 1 5199
subst 5176 5177 221 5192 5200
refl 5146
law 5202
subst 5175 5144 221 5201 5203
subst 5150 5151 5136 5173 5204
spec 4863 1 4864
spec 4862 221 5206
subst 5135 5146 5136 5205 5207
subst 5135 5136 5131 5143 5208
* 221 198
* 4859 6
= 5211 4860
refl 5210
law 5213
subst 5212 198 221 4551 5214
* 1 6
= 860 5216
refl 4116
law 5218
subst 5217 198 221 4551 5219
subst 5046 5210 5133 5215 5220
subst 5046 5133 5131 5209 5221
subst 5132 4116 5131 5222 5219
+ 51 3605
+ 5224 5122
+ 51 344
+ 5226 5126
= 5227 1
+ 3605 5122
+ 51 5229
+ 344 5126
+ 51 5231
= 5232 221
= 5231 1
+ 3605 1
+ 1 5235
+ 344 5
+ 5 5237
= 5238 8
= 866 5158
spec 15 3605 1345
spec 5240 1 5241
refl 5236
law 5243
subst 5239 5235 5129 5242 5244
+ 344 8
+ 5 866
= 5246 5247
+ 980 8
+ 5 981
= 5249 5250
all 5251
spec 34 3605 1345
spec 5252 1 5253
spec 5248 1 5254
subst 5234 5236 5130 5245 5255
refl 5230
law 5257
subst 5233 5229 5130 5256 5258
+ 5226 1
+ 51 866
= 5260 5261
spec 5140 3605 5141
spec 5262 5122 5263
subst 5228 5230 5131 5259 5264
+ 1 5126
= 5127 5266
= 858 1
+ 3605 51
spec 5240 51 5241
+ 344 51
= 1 5271
= 5271 1
+ 3605 0
s 5274
+ 344 0
s 5276
= 5277 198
add0 3605
law 5279
refl 5275
law 5281
subst 5278 5274 3605 5280 5282
addS 3605 0
law 5284
subst 5273 5275 5121 5283 5285
refl 5269
law 5287
subst 5272 5269 5121 5286 5288
subst 5268 5269 5224 5270 5289
refl 5123
law 5291
subst 5267 5121 5224 5290 5292
subst 5128 5225 5131 5265 5293
subst 5128 5131 4116 5223 5294
mp 5124 5125 5295
intro 5296
gen 5297
mp 865 5120 5298
intro 5299
+ 844 0
= 5301 0
spec 847 0 1345
= 5301 1
+ 0 0
add0 0
law 5306
= 5301 2723
mul0 0
law 5309
refl 5301
law 5311
subst 5308 844 0 5310 5312
subst 5304 5305 0 5307 5313
mp 5302 5303 5314
intro 5315
mp 849 1345 5316
+ 51 0
= 5318 850
spec 852 0 1345
= 5318 1
= 1 850
refl 850
law 5323
subst 5322 850 51 5188 5324
add0 51
law 5326
subst 5321 51 850 5325 5327
mp 5319 5320 5328
intro 5329
mp 854 5317 5330
intro 5331
mp 857 5300 5332
intro 5333
= 17 51
imp 5335 89
imp 1104 829
imp 5336 5337
imp 771 5338
spec 833 5 1345
spec 5339 1 5340
mp 767 5341 1345
= 51 5
imp 733 3778
spec 194 51 1345
spec 5344 5 5345
mp 838 5346 1345
subst 1018 5 51 1345 4216
mp 5343 5347 5348
intro 5349
mp 819 5342 5350
spec 3814 1 3815
mp 191 5352 1345
mp 192 5351 5353
intro 5354
intro 5355
intro 5356
gen 5357
gen 5358
mp 843 5334 5359
intro 5360
mp 825 1345 1345
intro 5362
intro 5363
mp 827 1345 5364
intro 5365
dne 5366
spec 824 5 5367
mp 767 5368 1345
mp 819 5369 1345
mp 109 1345 5370
intro 5371
intro 5372
intro 5373
intro 5374
gen 5375
gen 5376
mp 834 5361 5377
intro 5378
imp 786 89
= 1 792
imp 5381 89
= 723 117
imp 5383 89
all 5384
imp 5385 89
imp 767 727
imp 802 5387
all 5388
spec 775 722 1345
spec 5389 1 5390
spec 5388 17 5391
* 722 6
= 5393 1
spec 725 6 1345
* 722 173
= 5396 1
s 792
+ 804 1
= 5399 5
imp 5400 89
all 5401
imp 5402 89
= 8 804
imp 5404 89
all 5405
imp 5406 89
spec 219 1 1345
spec 218 5398 5408
spec 257 1 1345
spec 256 5398 5410
mp 809 5411 1345
mp 5407 5409 5412
= 792 1
imp 5414 89
+ 782 1
= 5416 5
imp 5417 89
all 5418
imp 5419 89
* 722 117
+ 5421 51
+ 5422 1
= 5423 5
imp 5424 89
all 5425
imp 5426 89
= 782 1
imp 5428 89
s 5422
+ 5430 1
= 5431 5
imp 5432 89
all 5433
imp 5434 89
imp 5429 5435
imp 5427 5436
spec 215 792 1345
spec 5437 1 5438
spec 778 792 3339
mp 5380 5440 1345
mp 5420 5439 5441
= 1 782
refl 792
law 5444
subst 5443 792 1 1345 5445
mp 5381 1345 5446
intro 5447
mp 5415 5442 5448
mp 5403 5413 5449
subst 822 1 5398 5450 3040
+ 51 5126
+ 51 5452
= 1 804
= 804 1
+ 5452 51
+ 17 17
+ 51 5457
+ 5458 51
= 5459 1
+ 5126 51
+ 51 5461
+ 5457 51
+ 51 5463
= 5464 221
= 5463 1
+ 5 4859
+ 17 221
+ 51 25
= 5468 5469
+ 117 8
+ 5 118
= 5471 5472
all 5473
spec 34 5 1345
spec 5474 51 5475
spec 5470 5 5476
+ 5 4525
+ 17 51
+ 17 5479
= 5480 25
= 25 42
spec 15 5 1345
spec 5482 51 5483
refl 5478
law 5485
subst 5481 4525 4859 5484 5486
+ 5457 1
+ 17 25
= 5488 5489
= 164 5471
all 5491
spec 23 5 1345
spec 5492 5 5493
spec 5490 51 5494
subst 5466 5478 5467 5487 5495
subst 5466 5467 5452 5477 5496
refl 5462
law 5498
subst 5465 5461 5452 5497 5499
+ 5458 1
+ 51 5488
= 5501 5502
spec 5140 5126 5141
spec 5503 51 5504
subst 5460 5462 5453 5500 5505
s 5452
= 1 5459
+ 5452 0
s 5509
+ 5458 0
s 5511
= 5512 198
add0 5452
law 5514
refl 5510
law 5516
subst 5513 5509 5452 5515 5517
addS 5452 0
law 5519
subst 5460 5510 5507 5518 5520
refl 5456
law 5522
subst 5508 5456 5507 5521 5523
= 804 198
= 782 4522
= 781 1
+ 51 51
* 5528 5
* 5528 17
= 5530 1
+ 4484 4484
+ 4495 4495
= 5533 1
+ 5 4484
+ 17 4495
= 5536 25
refl 5535
law 5538
subst 5537 4484 5 4851 5539
+ 1 4495
= 5533 5541
refl 5532
law 5543
subst 5542 4484 5 4851 5544
subst 5534 5535 5126 5540 5545
* 5528 1
+ 55 55
= 5547 5548
spec 4863 51 4864
spec 5549 5 5550
subst 5531 5532 5126 5546 5551
= 781 2760
= 1 5528
= 5528 1
s 5318
= 5556 198
refl 5556
law 5558
subst 5557 5318 51 5327 5559
addS 51 0
law 5561
subst 5555 5556 722 5560 5562
refl 5528
law 5564
subst 5554 5528 722 5563 5565
refl 791
law 5567
subst 5553 722 5528 5566 5568
subst 5527 5529 5126 5552 5569
subst 5526 791 5126 5570 5445
subst 5428 5461 5452 5497 5571
refl 5398
law 5573
subst 5525 792 5452 5572 5574
subst 5455 5507 5456 5524 5575
subst 5455 5456 5453 5506 5576
subst 5454 5398 5453 5577 5574
* 5528 4859
+ 51 17
* 5528 5580
= 5581 1
+ 4859 4859
+ 5580 5580
= 5584 1
+ 51 5467
+ 17 5580
+ 51 5587
= 5588 221
refl 5586
law 5590
subst 5589 5467 5452 5477 5591
+ 5580 1
= 5593 5469
spec 5140 5 5141
spec 5594 4859 5595
subst 5585 5586 5453 5592 5596
+ 5147 5147
* 51 5580
+ 5599 5599
= 5600 1
+ 4859 5147
+ 5580 5599
= 5603 5593
= 5599 1
+ 850 4495
= 5606 1
+ 51 4495
= 5608 221
refl 5181
law 5610
subst 5609 4484 5 4851 5611
= 5606 5541
refl 5178
law 5614
subst 5613 850 51 5188 5615
subst 5607 5181 4859 5612 5616
spec 5193 5 5199
subst 5605 5178 4859 5617 5618
refl 5602
law 5620
subst 5604 5147 4859 5619 5621
+ 1 5599
= 5600 5623
refl 5598
law 5625
subst 5624 5147 4859 5619 5626
subst 5601 5602 5583 5622 5627
spec 5549 4859 5550
subst 5582 5598 5583 5628 5629
subst 5582 5583 5453 5597 5630
* 5528 6
* 5528 173
= 5633 5547
= 173 1
= 1 5479
= 5479 1
+ 17 0
s 5638
= 5639 198
add0 5
law 5641
refl 4530
law 5643
subst 5640 4529 5 5642 5644
addS 5 0
law 5646
subst 5637 4530 6 5645 5647
refl 4525
law 5649
subst 5636 4525 6 5648 5650
subst 5635 4525 4859 5484 5651
refl 5632
law 5653
subst 5634 6 4859 5652 5654
* 1 173
= 5396 5656
refl 5393
law 5658
subst 5657 722 5528 5566 5659
subst 5397 5632 5579 5655 5660
subst 5397 5579 5453 5631 5661
subst 5397 5453 5398 5578 5662
subst 5397 5398 1 5451 5663
mp 5394 5395 5664
intro 5665
mp 727 5392 5666
mp 421 5667 1345
mp 5386 1345 5668
intro 5669
mp 787 1345 5670
intro 5671
subst 822 1 792 1345 3040
subst 1066 792 1 5673 1345
mp 787 1345 5674
intro 5675
mp 5382 5672 5676
intro 5677
dne 5678
mp 787 1345 5679
intro 5680
= 7 5422
imp 5682 89
all 5683
imp 5684 89
imp 5685 1066
imp 733 5686
spec 5687 1 1345
mp 733 5688 1345
mp 786 5689 1345
mp 787 1345 5690
intro 5691
mp 5380 5681 5692
intro 5693
dne 5694
intro 5695
intro 5696
gen 5697
intro 5698
intro 5699
intro 5700
gen 5701
gen 5702
mp 817 5379 5703
intro 5704
imp 209 89
spec 564 1 1345
spec 563 5 5707
mp 5706 5708 1345
mp 191 1345 5709
intro 5710
dne 5711
intro 5712
gen 5713
gen 5714
mp 780 5705 5715
intro 5716
* 369 1
= 5718 117
imp 5719 89
all 5720
imp 5721 89
* 132 59
= 5723 17
spec 5720 59 1345
* 369 69
= 5726 1
* 1096 1
* 2662 5
= 5729 1
= 5729 64
refl 5728
law 5732
subst 5731 1096 117 1345 5733
subst 5730 243 17 1345 5734
= 1 5729
* 2662 1
* 369 70
= 5737 5738
* 2609 1
* 517 59
= 5740 5741
all 5742
spec 86 132 1345
spec 5743 5 5744
spec 5739 1 5745
subst 5736 5728 5723 5746 5733
subst 5727 5728 17 5735 5747
mp 5724 5725 5748
intro 5749
mp 5722 1345 5750
intro 5751
gen 5752
mp 246 1345 5753
intro 5754
dne 5755
mp 2422 1345 5756
intro 5757
gen 5758
mp 246 1345 5759
intro 5760
dne 5761
intro 5762
intro 5763
gen 5764
gen 5765
gen 5766
mp 776 5717 5767
intro 5768
spec 97 722 1345
mp 748 1345 5770
mp 727 1345 1345
spec 186 1 1345
= 174 722
imp 5774 89
all 5775
imp 5776 89
imp 733 191
imp 5777 5778
spec 4510 722 4512
spec 5779 1 5780
mp 752 5781 1345
mp 733 5782 1345
mp 185 5773 5783
intro 5784
dne 5785
intro 5786
intro 5787
gen 5788
mp 755 5772 5789
intro 5790
mp 758 5771 5791
intro 5792
intro 5793
gen 5794
mp 763 5769 5795
intro 5796
= 8 722
imp 5798 89
all 5799
imp 5800 89
spec 218 722 5408
spec 256 722 5410
mp 738 5803 1345
mp 5801 5802 5804
mp 733 5805 1345
subst 822 1 722 5806 3040
subst 787 722 1 5807 1345
intro 5808
intro 5809
gen 5810
intro 5811
gen 5812
mp 744 5797 5813
intro 5814
imp 368 273
imp 234 5816
all 5817
+ 369 17
+ 5819 1
= 5820 5
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 89
imp 234 5828
imp 5829 89
imp 5830 89
all 5831
+ 517 117
+ 5833 1
= 5834 5
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 276 5839
imp 5840 89
imp 5841 89
imp 234 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
spec 286 118 1345
spec 5847 5 5848
* 568 5
s 5850
= 567 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 132
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
= 174 524
imp 5865 89
all 5866
imp 5867 89
* 173 695
s 5869
= 7 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 5
= 1256 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 330
imp 5868 5884
all 5885
all 5886
imp 5887 89
imp 5864 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 704 655
imp 688 5897
all 5898
all 5899
imp 5900 89
all 5901
= 8 369
imp 5903 89
all 5904
imp 5905 89
imp 5906 273
imp 234 5907
all 5908
imp 5883 655
imp 5868 5910
all 5911
all 5912
imp 5913 89
all 5914
imp 5915 89
imp 3122 5916
imp 5909 5917
imp 234 5918
+ 524 1
= 5920 5
imp 5921 89
all 5922
imp 5923 89
* 173 1256
s 5925
= 7 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 5
= 1263 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
imp 5939 655
imp 516 5940
all 5941
all 5942
imp 5943 89
all 5944
imp 5945 89
imp 5924 5946
imp 276 5947
imp 234 5948
all 5949
+ 695 1
= 5951 5
imp 5952 89
all 5953
imp 5954 89
= 1528 526
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 523 5960
imp 5961 89
imp 5962 655
imp 516 5963
all 5964
all 5965
imp 5966 89
all 5967
imp 5968 89
imp 5955 5969
imp 276 5970
imp 234 5971
all 5972
all 5973
spec 668 132 1345
spec 5974 117 5975
spec 5950 17 5976
spec 5919 1 5977
mp 234 5978 1345
mp 5818 5979 1345
= 1845 5819
imp 5981 89
all 5982
imp 5983 89
= 3118 5833
imp 5985 89
all 5986
imp 5987 89
imp 5838 3122
imp 5988 5989
= 5920 17
imp 5991 89
all 5992
imp 5993 89
imp 113 5924
imp 5994 5995
all 5996
+ 132 5
spec 130 132 1345
spec 5997 5998 5999
spec 5990 1 6000
= 5998 5998
spec 5982 5 1345
refl 5998
law 6004
mp 6002 6003 6005
intro 6006
mp 5984 6001 6007
mp 5824 6008 1345
mp 1853 5980 6009
* 1599 5
s 6011
= 1561 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 369
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
= 174 695
imp 6026 89
all 6027
imp 6028 89
imp 5939 330
imp 6029 6030
all 6031
all 6032
imp 6033 89
imp 6025 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
s 4623
= 567 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 132
= 5 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
= 7 386
imp 6057 89
all 6058
imp 6059 89
* 1 386
+ 6061 5
= 132 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
= 117 6062
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6060 6074
imp 6075 89
imp 6069 6076
imp 5868 6077
all 6078
all 6079
imp 6080 89
imp 6056 6081
imp 6082 89
imp 6083 89
all 6084
imp 5906 421
imp 234 6086
all 6087
imp 3126 502
imp 234 6089
all 6090
* 1599 132
s 6092
= 174 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 17
= 5 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
= 369 526
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 523 6111
imp 6112 89
imp 6113 540
imp 6029 6114
all 6115
all 6116
imp 6117 89
imp 6106 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 269 6123
imp 6091 6124
imp 498 6125
imp 269 373
imp 234 6127
all 6128
= 174 389
imp 6130 89
all 6131
imp 6132 89
* 1 389
+ 6134 17
= 5 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
= 517 697
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 694 6147
imp 6148 89
= 117 697
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 694 6154
imp 6155 89
imp 6149 6156
imp 516 6157
all 6158
all 6159
imp 6160 89
imp 6142 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 368 6166
imp 6129 6167
imp 364 6168
all 6169
spec 556 1 1345
spec 555 5 6171
spec 6170 117 6172
spec 6126 17 6173
mp 230 6174 1345
mp 6088 6175 1345
= 5834 17
imp 6177 89
all 6178
imp 6179 89
= 118 5833
imp 6181 89
all 6182
imp 6183 89
+ 524 132
= 133 6185
imp 6186 89
all 6187
imp 6188 89
+ 6185 1
= 6190 5
imp 6191 89
all 6192
imp 6193 89
imp 6194 640
imp 6189 6195
spec 1856 5819 1857
spec 6196 5 6197
+ 17 369
= 6199 5819
spec 6182 369 1345
+ 1 117
= 118 6202
spec 15 17 1345
spec 6203 369 6204
mp 6200 6201 6205
intro 6206
mp 6184 6198 6207
mp 6180 6208 1345
mp 122 6176 6209
* 1935 5
s 6211
= 1600 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 517
= 17 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
= 174 1256
imp 6226 89
all 6227
imp 6228 89
* 173 1263
s 6230
= 7 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 5
= 1528 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 330
imp 6229 6245
all 6246
all 6247
imp 6248 89
imp 6225 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
spec 6255 1 1345
imp 5883 6076
imp 5868 6259
all 6260
all 6261
imp 6262 89
imp 6056 6263
imp 6264 89
spec 6037 17 1345
mp 6056 1345 1345
= 369 1244
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 1242 6272
imp 6273 89
= 132 1244
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 1242 6279
imp 6280 89
imp 6274 6281
imp 1958 6282
= 369 697
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 694 6288
imp 6289 89
imp 6149 6290
imp 6229 6291
all 6292
spec 6293 5 1345
spec 6283 1 6294
mp 5868 6295 1345
= 7 1258
imp 6297 89
all 6298
imp 6299 89
+ 1264 5
= 1263 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 6274
imp 1958 6309
imp 6244 6149
imp 6229 6311
all 6312
spec 6313 5 1345
spec 6310 1 6314
mp 5868 6315 1345
mp 5883 6316 1345
mp 6069 6296 6317
intro 6318
intro 6319
gen 6320
gen 6321
mp 6262 6267 6322
intro 6323
mp 6265 6266 6324
intro 6325
mp 6039 6258 6326
intro 6327
intro 6328
mp 6080 1345 1345
intro 6330
intro 6331
mp 6082 1345 6332
intro 6333
dne 6334
mp 6080 6329 6335
intro 6336
intro 6267
intro 6338
mp 6082 1345 6339
intro 6340
dne 6341
mp 6056 6337 6342
intro 6343
mp 6083 6344 1345
mp 6257 1345 6345
intro 6346
gen 6347
mp 6085 6210 6348
intro 6349
dne 6350
mp 6042 1345 6351
intro 6352
gen 6353
mp 5902 6010 6354
intro 6355
dne 6356
intro 6357
mp 5824 1345 1345
intro 6359
intro 6360
mp 5826 1345 6361
intro 6362
dne 6363
mp 5824 6358 6364
intro 6365
mp 5818 1345 1345
intro 6367
intro 6368
mp 5826 1345 6369
intro 6370
dne 6371
mp 5818 6366 6372
intro 6373
mp 5827 1345 1345
intro 6375
intro 6376
mp 5829 1345 6377
intro 6378
dne 6379
mp 5827 6374 6380
intro 6381
mp 234 1345 1345
intro 6383
intro 6384
mp 5829 1345 6385
intro 6386
dne 6387
mp 234 6382 6388
intro 6389
mp 5830 6390 1345
mp 5896 1345 6391
intro 6392
gen 6393
mp 5832 5849 6394
intro 6395
dne 6396
gen 6397
gen 6398
gen 6399
gen 6400
mp 721 5815 6401
intro 6402
= 174 132
imp 6404 89
all 6405
imp 6406 89
imp 704 6076
imp 6407 6408
all 6409
all 6410
imp 6411 89
all 6412
imp 6413 89
imp 269 6414
all 6415
spec 6415 5 1345
mp 3904 6417 3941
intro 6418
= 174 566
imp 6420 89
all 6421
imp 6422 89
imp 6423 6408
all 6424
all 6425
imp 6426 89
all 6427
imp 6428 89
imp 428 6429
imp 6415 6430
all 6431
= 2 17
imp 6433 89
all 6434
imp 6435 89
= 174 0
imp 6437 89
all 6438
imp 6439 89
imp 6440 656
all 6441
all 6442
imp 6443 89
all 6444
imp 6445 89
imp 6436 6446
ind 6415
= 517 6062
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6060 6453
imp 6454 89
= 0 323
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 312 6460
imp 6461 89
imp 6455 6462
imp 6440 6463
all 6464
all 6465
spec 6444 0 1345
imp 102 3290
imp 1714 6468
spec 3728 0 3729
spec 6469 5 6470
mp 6440 6471 1345
spec 102 5 1345
mp 6436 6472 6473
mp 4422 4423 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
mp 6466 6467 6481
intro 6482
intro 6483
mp 6447 6448 6484
mp 269 1345 1345
= 174 568
imp 6487 89
all 6488
imp 6489 89
imp 5883 540
imp 6490 6491
all 6492
all 6493
imp 6494 89
all 6495
imp 6496 89
imp 1251 89
all 6498
imp 704 89
all 6500
imp 6501 89
= 1256 323
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 312 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
all 6512
spec 340 369 1345
spec 6513 132 6514
spec 6502 5 6515
= 174 1599
imp 6517 89
all 6518
imp 6519 89
imp 5939 6156
imp 6520 6521
all 6522
all 6523
imp 6524 89
all 6525
imp 6526 89
* 566 369
s 6528
= 174 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 17
= 5 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
imp 6290 6156
imp 688 6543
all 6544
all 6545
imp 6546 89
imp 6542 6547
imp 6548 89
imp 6549 89
all 6550
imp 5906 2347
imp 234 6552
all 6553
* 568 517
s 6555
= 174 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 17
= 5 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
= 517 5876
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 5874 6574
imp 6575 89
= 117 5876
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 5874 6581
imp 6582 89
imp 6576 6583
imp 5868 6584
all 6585
all 6586
imp 6587 89
imp 6569 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 5906 6593
imp 6554 6594
imp 1710 6595
imp 269 2368
imp 234 6597
all 6598
* 288 524
s 6600
= 174 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 17
= 5 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
= 524 5932
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 5930 6619
imp 6620 89
= 117 5932
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 5930 6626
imp 6627 89
imp 6621 6628
imp 516 6629
all 6630
all 6631
imp 6632 89
imp 6614 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 3126 6638
imp 6599 6639
imp 2590 6640
all 6641
= 695 526
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 523 6647
imp 6648 89
imp 6649 540
imp 516 6650
all 6651
all 6652
imp 6653 89
imp 512 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 269 6659
imp 505 6660
imp 498 6661
all 6662
all 6663
spec 556 5 1345
spec 6664 117 6665
spec 6642 17 6666
spec 6596 1 6667
mp 364 6668 1345
= 8 524
imp 6670 89
all 6671
imp 6672 89
imp 6673 2347
imp 234 6674
spec 6675 1 1345
mp 234 6676 1345
= 133 517
imp 6678 89
all 6679
imp 6680 89
= 25 369
imp 6682 89
all 6683
imp 6684 89
imp 1853 113
imp 6685 6686
spec 130 1 1345
spec 129 117 6688
spec 6687 369 6689
mp 368 6690 1345
mp 6681 6691 1345
mp 3126 6677 6692
intro 6693
intro 6694
gen 6695
mp 376 6669 6696
= 5920 132
imp 6698 89
all 6699
imp 6700 89
= 25 695
imp 6702 89
all 6703
imp 6704 89
imp 5955 113
imp 6705 6706
spec 129 517 6688
spec 6707 117 6708
= 8 695
imp 6710 89
all 6711
imp 6712 89
imp 1595 6713
= 8 1256
imp 6715 89
all 6716
imp 6717 89
imp 5883 6718
all 6719
= 1263 323
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 312 6725
imp 6726 89
= 8 1263
imp 6728 89
all 6729
imp 6730 89
imp 6727 6731
all 6732
all 6733
spec 561 517 1345
spec 6734 369 6735
spec 6720 17 6736
spec 6714 1 6737
mp 1251 6738 1345
mp 6673 6709 6739
mp 6701 6740 1345
mp 368 6697 6741
= 174 1935
imp 6743 89
all 6744
imp 6745 89
imp 6244 6583
imp 6746 6747
all 6748
all 6749
imp 6750 89
all 6751
imp 6752 89
spec 6751 1 1345
= 5 369
imp 6755 89
= 670 524
imp 6757 89
all 6758
imp 6759 89
* 288 695
s 6761
= 7 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 5
= 517 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
= 132 6768
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6766 6780
imp 6781 89
imp 6775 6782
imp 6760 6783
= 369 5932
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 5930 6789
imp 6790 89
imp 6621 6791
imp 6029 6792
all 6793
spec 6794 5 1345
spec 6784 1 6795
mp 688 6796 1345
= 7 1523
imp 6798 89
all 6799
imp 6800 89
+ 1529 5
= 1528 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 6775
imp 6760 6810
* 173 1528
s 6812
= 7 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 5
= 1791 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
imp 6826 6621
imp 6029 6827
all 6828
spec 6829 5 1345
spec 6811 1 6830
mp 688 6831 1345
mp 5939 6832 1345
mp 6290 6797 6833
intro 6834
= 25 517
imp 6836 89
all 6837
imp 6838 89
imp 1104 3290
imp 126 6840
spec 215 5 1345
spec 6841 369 6842
imp 3735 126
spec 257 5 1345
spec 6844 369 6845
mp 6520 6846 1345
mp 6839 6843 6847
mp 6756 6848 1345
mp 688 6835 6849
mp 6156 1345 6850
intro 6851
* 6 695
s 6853
= 174 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 17
= 132 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
subst 1018 5 369 1345 4216
* 1935 695
s 6869
= 7 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 5
= 132 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
= 567 1644
imp 6884 89
all 6885
imp 6886 89
+ 1649 132
= 1263 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
* 1935 1263
s 6896
= 1561 6897
imp 6898 89
all 6899
imp 6900 89
* 1 6897
+ 6902 369
= 1528 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6901 6908
imp 6909 89
= 7 6897
imp 6911 89
all 6912
imp 6913 89
+ 6902 5
= 1528 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 2067
imp 6910 6923
* 1975 1528
s 6925
= 174 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 17
= 1791 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
= 7 6926
imp 6940 89
all 6941
imp 6942 89
+ 6931 5
= 1791 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 109
imp 6939 6952
all 6953
* 288 1791
s 6955
= 174 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 17
= 1809 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
= 7 6956
imp 6970 89
all 6971
imp 6972 89
+ 6961 5
= 1809 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 109
imp 6969 6982
all 6983
all 6984
= 1822 467
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 465 6990
imp 6991 89
= 1822 622
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 621 6997
imp 6998 89
imp 6999 109
imp 6992 7000
all 7001
all 7002
all 7003
spec 635 1256 1345
spec 7004 695 7005
spec 6985 369 7006
spec 6954 117 7007
spec 6924 1 7008
mp 6895 7009 1345
mp 1657 7010 1345
subst 6883 117 1 7011 1345
intro 7012
* 6 1263
s 7014
= 174 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 17
= 1528 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
= 1 517
refl 369
law 7030
subst 7029 369 5 6868 7031
subst 7028 5 369 7032 1345
mp 1657 7013 7033
subst 6867 369 5 6868 7034
mp 6156 1345 7035
intro 7036
mp 6756 6852 7037
intro 7038
dne 7039
intro 7040
intro 7041
gen 7042
gen 7043
mp 6524 6754 7044
intro 7045
intro 7046
mp 6546 1345 1345
intro 7048
intro 7049
mp 6548 1345 7050
intro 7051
dne 7052
mp 6546 7047 7053
intro 7054
mp 6542 1345 1345
intro 7056
intro 7057
mp 6548 1345 7058
intro 7059
dne 7060
mp 6542 7055 7061
intro 7062
mp 6549 7063 1345
mp 6753 1345 7064
intro 7065
gen 7066
mp 6551 6742 7067
intro 7068
dne 7069
mp 6527 1345 7070
intro 7071
gen 7072
mp 6499 6516 7073
intro 7074
dne 7075
mp 6497 1345 7076
intro 7077
gen 7078
mp 6413 6486 7079
intro 7080
dne 7081
intro 7082
imp 191 113
imp 5082 7084
spec 129 198 6688
spec 7085 17 7086
spec 107 1 1345
mp 107 7087 7088
mp 428 7089 1345
mp 269 7083 7090
intro 7091
intro 7092
gen 7093
mp 6432 6485 7094
mp 6416 6419 7095
intro 7096
intro 7097
intro 7098
gen 7099
gen 7100
gen 7101
gen 7102
mp 669 6403 7103
intro 7104
+ 475 5
= 7106 369
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 621 7111
imp 7112 89
+ 475 17
= 7114 369
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 465 7119
imp 7120 89
= 670 6529
imp 7122 89
all 7123
imp 7124 89
* 6529 1
+ 7126 117
= 7127 517
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7125 7132
imp 7133 89
= 7 6529
imp 7135 89
all 7136
imp 7137 89
+ 7126 5
= 7139 517
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 1103
imp 7134 7147
* 6556 1
+ 7149 17
= 7150 524
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 6560 7155
imp 7156 89
= 7 6556
imp 7158 89
all 7159
imp 7160 89
+ 7149 5
= 7162 524
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 109
imp 7157 7170
all 7171
= 592 695
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 591 7177
imp 7178 89
= 294 695
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 292 7184
imp 7185 89
imp 7186 109
imp 7179 7187
all 7188
all 7189
spec 611 132 1345
spec 7190 307 7191
spec 7172 5 7192
spec 7148 1 7193
+ 6534 5
= 517 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7138 7200
imp 7201 89
imp 7202 7146
* 519 1
+ 7204 5
= 7205 524
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 523 7210
imp 7211 89
imp 533 7212
all 7213
= 695 323
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 312 7219
imp 7220 89
= 314 695
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 312 7226
imp 7227 89
imp 7221 7228
all 7229
all 7230
spec 616 132 1345
spec 7231 117 7232
spec 7214 17 7233
spec 7203 5 7234
mp 474 7235 1345
mp 7121 7194 7236
spec 7203 1 7234
mp 629 7238 1345
mp 7113 7237 7239
intro 7240
intro 7241
gen 7242
gen 7243
gen 7244
gen 7245
gen 7246
mp 636 7105 7247
intro 7248
mp 312 1345 1345
intro 7250
intro 7251
mp 329 1345 7252
intro 7253
dne 7254
mp 312 1345 7255
mp 327 1345 1345
intro 7257
intro 7258
mp 329 1345 7259
intro 7260
dne 7261
spec 7116 1 1345
* 433 5
+ 7264 17
= 7265 1
subst 3256 132 323 1345 3258
= 7265 42
= 475 466
spec 66 308 1345
spec 7269 1 7270
refl 314
law 7272
subst 7268 313 322 7271 7273
subst 7266 323 132 7267 7274
mp 315 7263 7275
intro 7276
mp 7118 1345 7277
intro 7278
gen 7279
mp 326 7262 7280
intro 7281
dne 7282
mp 318 7256 7283
intro 7284
intro 7285
gen 7286
gen 7287
gen 7288
gen 7289
mp 617 7249 7290
intro 7291
imp 578 89
all 7293
+ 573 17
= 574 7295
= 3243 6202
imp 7297 2880
spec 3249 17 3250
spec 7298 573 7299
+ 3623 132
= 7301 1
= 517 1
* 568 1
+ 7304 117
+ 3623 117
= 7305 7306
imp 269 1103
imp 126 7308
spec 219 5 1345
spec 7309 1 7310
= 670 568
imp 7312 89
all 7313
imp 7314 89
= 567 1599
imp 7316 89
all 7317
imp 7318 89
+ 5850 117
= 7320 517
+ 7304 132
= 7322 517
imp 7323 209
imp 7321 7324
imp 7319 7325
= 1561 1935
imp 7327 89
all 7328
imp 7329 89
+ 6011 132
= 7331 524
* 1599 1
+ 7333 369
= 7334 524
imp 7335 209
imp 7332 7336
imp 7330 7337
all 7338
= 1600 1975
imp 7340 89
all 7341
imp 7342 89
+ 6211 369
= 7344 695
* 1935 1
+ 7346 17
= 7347 695
imp 7348 209
imp 7345 7349
imp 7343 7350
all 7351
all 7352
s 1256
= 567 7354
imp 7355 89
all 7356
imp 7357 89
* 1975 5
+ 7359 117
= 7360 1256
* 1975 1
+ 7362 17
= 7363 1256
imp 7364 209
imp 7361 7365
imp 7358 7366
all 7367
all 7368
all 7369
all 3178
spec 586 369 1345
spec 7371 132 7372
spec 7370 17 7373
spec 7353 117 7374
spec 7339 1 7375
spec 7326 5 7376
mp 7315 7377 1345
mp 578 7378 1345
mp 575 7379 1345
mp 113 7311 7380
= 1561 1599
imp 7382 89
all 7383
imp 7384 89
= 7301 517
= 7305 517
imp 7387 269
imp 7386 7388
imp 7385 7389
= 1600 1935
imp 7391 89
all 7392
imp 7393 89
+ 6011 369
= 7395 524
+ 7333 132
= 7397 524
imp 7398 209
imp 7396 7399
imp 7394 7400
all 7401
= 2014 1975
imp 7403 89
all 7404
imp 7405 89
+ 6211 517
= 7407 695
imp 7408 7349
imp 7406 7409
all 7410
all 7411
spec 7370 117 7373
spec 7412 17 7413
spec 7402 5 7414
spec 7390 1 7415
mp 572 7416 1345
mp 575 7417 1345
mp 578 7418 1345
mp 209 7381 7419
subst 1018 5 1 7420 4216
subst 822 1 5 7421 3040
refl 7295
law 7423
subst 7307 5 1 7422 7424
= 1 7320
refl 577
law 7427
subst 7426 577 369 1345 7428
subst 7303 577 7295 7425 7429
subst 7302 369 7295 7430 1345
mp 7296 7300 7431
mp 2863 1345 7432
intro 7433
gen 7434
mp 7294 1345 7435
intro 7436
dne 7437
mp 37 1345 7438
intro 7439
gen 7440
mp 595 1345 7441
intro 7442
dne 7443
intro 7444
mp 603 1345 1345
intro 7446
intro 7447
mp 605 1345 7448
intro 7449
dne 7450
mp 603 7445 7451
intro 7452
mp 292 1345 1345
intro 7454
intro 7455
mp 605 1345 7456
intro 7457
dne 7458
mp 292 7453 7459
intro 7460
mp 606 7461 1345
intro 7462
mp 596 1345 1345
intro 7464
intro 7465
mp 598 1345 7466
intro 7467
dne 7468
mp 596 7463 7469
intro 7470
mp 591 1345 1345
intro 7472
intro 7473
mp 598 1345 7474
intro 7475
dne 7476
mp 591 7471 7477
intro 7478
mp 599 7479 1345
intro 7480
intro 7481
gen 7482
gen 7483
gen 7484
gen 7485
mp 612 7292 7486
intro 7487
s 7301
+ 7489 1
= 7490 7301
imp 7491 89
all 7492
imp 7493 89
spec 186 574 1345
+ 7320 1
= 7496 7301
imp 7497 89
all 7498
imp 7499 89
= 7490 7320
imp 7501 89
all 7502
imp 7503 89
* 1599 117
+ 7505 369
s 7506
+ 7507 1
+ 3636 132
= 7508 7509
imp 7510 89
all 7511
imp 7512 89
+ 7509 1
= 7514 5
imp 7515 89
all 7516
imp 7517 89
= 7508 5
imp 7519 89
all 7520
imp 7521 89
imp 7518 7522
imp 7513 7523
* 1935 132
+ 7525 517
s 7526
+ 7527 1
= 7528 17
imp 7529 89
all 7530
imp 7531 89
= 7528 5
imp 7533 89
all 7534
imp 7535 89
imp 113 7536
imp 7532 7537
all 7538
s 574
spec 130 7540 1345
spec 7539 577 7541
spec 7524 574 7542
+ 3623 568
+ 7544 1
= 7545 7320
imp 7546 89
all 7547
imp 7548 89
= 7490 7544
imp 7550 89
all 7551
imp 7552 89
+ 7505 1599
= 7508 7554
imp 7555 89
all 7556
imp 7557 89
+ 7554 1
= 7559 5
imp 7560 89
all 7561
imp 7562 89
imp 7563 7522
imp 7558 7564
+ 573 566
spec 7539 7566 7541
spec 7565 577 7567
+ 3623 566
+ 7569 1
= 7570 7544
imp 7571 89
all 7572
imp 7573 89
= 7490 7569
imp 7575 89
all 7576
imp 7577 89
+ 7505 568
= 7508 7579
imp 7580 89
all 7581
imp 7582 89
+ 7579 1
= 7584 5
imp 7585 89
all 7586
imp 7587 89
imp 7588 7522
imp 7583 7589
+ 573 288
spec 7539 7591 7541
spec 7590 7566 7592
= 7540 7591
= 7489 1
imp 7595 7522
spec 115 7540 1345
spec 7596 7591 7597
= 1 7569
addS 573 117
law 7600
refl 7591
law 7602
subst 7599 7591 7540 7601 7603
mp 7594 7598 7604
mp 7578 7593 7605
= 3624 3623
imp 7607 89
all 7608
imp 7609 89
+ 7505 1
= 7611 7505
imp 7612 89
all 7613
imp 7614 89
+ 7505 5
= 7584 7616
imp 7617 89
all 7618
imp 7619 89
imp 1764 7620
imp 7615 7621
+ 7525 1
= 7623 7525
imp 7624 89
all 7625
imp 7626 89
+ 7525 17
+ 7628 1
+ 7525 5
= 7629 7630
imp 7631 89
all 7632
imp 7633 89
imp 113 7634
imp 7627 7635
all 7636
* 1975 369
+ 7638 1
= 7639 117
imp 7640 89
all 7641
imp 7642 89
+ 7638 17
+ 7644 1
= 7645 140
imp 7646 89
all 7647
imp 7648 89
imp 113 7649
imp 7643 7650
all 7651
all 7652
spec 149 573 1345
spec 7653 573 7654
spec 7637 288 7655
spec 7622 566 7656
spec 97 573 1345
mp 7610 7657 7658
mp 572 7659 1345
mp 7574 7606 7660
mp 7553 7568 7661
+ 5850 1
= 7663 7320
imp 7664 89
all 7665
imp 7666 89
= 7545 5850
imp 7668 89
all 7669
imp 7670 89
= 7559 3636
imp 7672 89
all 7673
imp 7674 89
= 3637 5
imp 7676 89
all 7677
imp 7678 89
imp 7679 7563
imp 7675 7680
+ 7525 1935
+ 7682 1
= 7683 17
imp 7684 89
all 7685
imp 7686 89
= 7683 5
imp 7688 89
all 7689
imp 7690 89
imp 113 7691
imp 7687 7692
all 7693
spec 130 7566 1345
spec 7694 576 7695
spec 7681 577 7696
* 568 173
+ 7698 1
= 7699 5850
imp 7700 89
all 7701
imp 7702 89
= 7545 7698
imp 7704 89
all 7705
imp 7706 89
* 1599 288
= 7559 7708
imp 7709 89
all 7710
imp 7711 89
+ 7708 1
= 7713 5
imp 7714 89
all 7715
imp 7716 89
imp 7717 7563
imp 7712 7718
* 566 6
spec 7694 7720 7695
spec 7719 576 7721
= 7566 7720
= 7544 1
imp 7724 7563
spec 115 7566 1345
spec 7725 7720 7726
= 1 7698
mulS 566 5
law 7729
refl 7720
law 7731
subst 7728 7720 7566 7730 7732
mp 7723 7727 7733
mp 7707 7722 7734
= 7713 6011
imp 7736 89
all 7737
imp 7738 89
imp 3290 7739
imp 2007 7740
= 2014 1935
imp 7742 89
all 7743
imp 7744 89
= 4929 6211
imp 7746 89
all 7747
imp 7748 89
imp 113 7749
imp 7745 7750
all 7751
+ 1975 1
= 7753 117
imp 7754 89
all 7755
imp 7756 89
* 1975 17
+ 7758 1
= 7759 153
imp 7760 89
all 7761
imp 7762 89
imp 113 7763
imp 7757 7764
all 7765
all 7766
spec 162 566 1345
spec 7767 566 7768
spec 7752 6 7769
spec 7741 1 7770
mp 2003 7771 2029
mp 191 7772 1345
mp 7703 7735 7773
mp 7671 7697 7774
= 577 577
spec 7665 17 1345
mp 7776 7777 7428
intro 7778
mp 7667 7775 7779
mp 7549 7662 7780
mp 7504 7543 7781
= 577 574
= 7320 1
imp 7784 7518
spec 115 577 1345
spec 7785 574 7786
= 1 7301
refl 574
law 7789
subst 7788 574 369 1345 7790
subst 7784 369 574 7791 1345
mp 7783 7787 7792
mp 7500 7782 7793
mp 7494 7495 7794
intro 7795
mp 191 7796 5709
intro 7797
dne 7798
intro 7799
intro 7800
intro 7801
gen 7802
gen 7803
gen 7804
gen 7805
gen 7806
gen 7807
mp 587 7488 7808
intro 7809
imp 277 269
spec 211 5 1345
spec 7811 1 7812
mp 205 7813 1345
mp 209 4230 7814
imp 1103 126
spec 115 5 1345
spec 7816 1 7817
subst 822 1 5 1345 3040
mp 109 7818 7819
mp 113 1345 7820
intro 7821
mp 939 7815 7822
intro 7823
gen 7824
gen 7825
mp 565 7810 7826
intro 7827
+ 5 322
= 7829 132
spec 6683 322 1345
* 5 433
+ 17 7832
= 7833 1
spec 5482 322 5483
subst 7834 323 132 7267 7835
mp 7830 7831 7836
intro 7837
mp 6685 1345 7838
intro 7839
gen 7840
mp 326 7262 7841
intro 7842
dne 7843
intro 7844
gen 7845
gen 7846
gen 7847
gen 7848
mp 562 7828 7849
intro 7850
s 3202
* 7852 1
* 6529 17
s 7854
= 7853 7855
imp 7856 89
all 7857
imp 7858 89
imp 1120 7859
all 7860
imp 7861 89
all 7862
imp 209 373
imp 234 7864
all 7865
* 6 517
s 7867
* 7868 1
* 1238 17
s 7870
= 7869 7871
imp 7872 89
all 7873
imp 7874 89
imp 428 7875
all 7876
imp 7877 89
all 7878
imp 7879 89
imp 7866 7880
imp 364 7881
spec 447 17 1345
spec 7882 5 7883
mp 498 7884 1345
mp 505 7885 1345
+ 6534 117
= 5 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7125 7892
imp 7893 89
imp 704 6156
imp 688 7895
all 7896
all 7897
imp 7898 89
imp 7894 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
s 7264
* 432 369
+ 7906 17
* 7905 7907
+ 369 7908
= 7909 467
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 465 7914
imp 7915 89
* 6556 117
s 7917
* 6555 524
+ 7919 132
* 7918 7920
+ 524 7921
= 7922 526
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 523 7927
imp 7928 89
imp 533 7929
imp 516 7930
all 7931
all 7932
imp 7933 89
imp 7916 7934
imp 7935 89
s 313
* 307 132
+ 7938 5
* 7937 7939
+ 132 7940
spec 7902 7941 1345
= 25 432
imp 7943 89
all 7944
imp 7945 89
spec 3736 307 3737
= 133 432
imp 7948 89
all 7949
imp 7950 89
= 25 132
imp 7952 89
all 7953
imp 7954 89
imp 1853 126
imp 3113 7956
all 1844
spec 130 5 1345
spec 7958 117 7959
spec 7957 307 7960
mp 7955 7961 1345
* 51 132
+ 7963 1
= 7964 432
imp 7965 89
all 7966
imp 7967 89
= 133 7963
imp 7969 89
all 7970
imp 7971 89
* 51 369
= 1845 7973
imp 7974 89
all 7975
imp 7976 89
+ 7973 1
= 7978 5
imp 7979 89
all 7980
imp 7981 89
imp 7982 1853
imp 7977 7983
= 3118 17
imp 7985 89
all 7986
imp 7987 89
imp 113 3122
imp 7988 7989
all 7990
spec 130 117 1345
spec 7991 4561 7992
spec 7984 307 7993
= 117 4561
imp 2067 1853
spec 115 117 1345
spec 7996 4561 7997
= 1 7963
spec 56 117 1345
refl 4561
law 8001
subst 7999 4561 117 8000 8002
mp 7995 7998 8003
mp 7972 7994 8004
= 7978 573
imp 8006 89
all 8007
imp 8008 89
imp 1853 8009
imp 3074 8010
= 221 568
imp 8012 89
all 8013
imp 8014 89
+ 4495 1
= 8016 5850
imp 8017 89
all 8018
imp 8019 89
imp 113 8020
imp 8015 8021
all 8022
= 8016 153
imp 8024 89
all 8025
imp 8026 89
imp 113 8027
imp 498 8028
all 8029
all 8030
spec 162 51 1345
spec 8031 173 8032
spec 8023 117 8033
spec 8011 117 8034
spec 225 17 1345
mp 3070 8035 8036
spec 97 117 1345
mp 4005 8037 8038
mp 7968 8005 8039
mp 7951 7962 8040
mp 7946 7947 8041
mp 465 1345 8042
* 1 7939
+ 8044 132
* 8045 308
+ 8046 5
= 7941 8047
spec 7911 8045 1345
s 475
* 8050 7907
+ 369 8051
* 1 7907
+ 8053 369
* 8054 433
+ 8055 17
= 8052 8056
s 7126
* 6528 517
+ 8059 5
* 8058 8060
+ 517 8061
* 1 8060
+ 8063 517
* 8064 6529
+ 8065 5
= 8062 8066
all 8067
s 7149
* 6555 17
+ 8070 5
* 8069 8071
+ 17 8072
* 1 8071
+ 8074 17
* 8075 6556
+ 8076 5
= 8073 8077
all 8078
all 8079
spec 460 307 1345
spec 8080 132 8081
spec 8068 5 8082
spec 8057 1 8083
mp 8048 8049 8084
intro 8085
mp 7913 8043 8086
intro 8087
mp 7916 1345 8088
= 7204 7921
imp 8090 89
all 8091
imp 8092 89
= 695 6607
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 6605 8098
imp 8099 89
* 6601 1
= 8101 5
imp 8102 89
all 8103
imp 8104 89
+ 695 5
= 8106 6607
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 6605 8111
imp 8112 89
imp 8105 8113
imp 8100 8114
+ 8059 117
* 7855 8116
* 566 695
s 8118
= 174 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 17
= 1256 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
* 8119 1
= 8133 5
imp 8134 89
all 8135
imp 8136 89
+ 1256 5
= 8138 8125
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8123 8143
imp 8144 89
imp 8137 8145
imp 8132 8146
all 8147
* 1258 1
= 8149 5
imp 8150 89
all 8151
imp 8152 89
+ 1263 5
= 8154 1265
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 1262 8159
imp 8160 89
imp 8153 8161
imp 1272 8162
all 8163
all 8164
= 1528 467
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 465 8170
imp 8171 89
+ 1528 5
= 8173 467
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 465 8178
imp 8179 89
imp 479 8180
imp 8172 8181
all 8182
all 8183
all 8184
spec 493 517 1345
spec 8185 369 8186
spec 8165 5 8187
spec 8148 1 8188
spec 8115 8117 8189
mp 533 8190 1345
= 7204 7918
imp 8192 89
all 8193
imp 8194 89
* 1599 524
s 8196
* 8197 132
s 8198
= 8101 8199
imp 8200 89
all 8201
imp 8202 89
* 8199 5
= 8101 8204
imp 8205 89
all 8206
imp 8207 89
imp 8203 8208
= 8133 17
imp 8210 89
all 8211
imp 8212 89
= 8133 69
imp 8214 89
all 8215
imp 8216 89
imp 8213 8217
all 8218
spec 254 7852 1345
spec 8219 7855 8220
spec 8209 8116 8221
* 6 524
s 8223
* 8224 1
= 8225 8199
imp 8226 89
all 8227
imp 8228 89
imp 1517 8229
spec 8230 5 1345
mp 516 8231 1345
mp 8195 8222 8232
mp 8093 8191 8233
intro 8234
intro 8235
gen 8236
gen 8237
mp 7933 8089 8238
intro 8239
mp 7936 7942 8240
intro 8241
mp 7904 1345 8242
intro 8243
gen 8244
mp 7863 7886 8245
intro 8246
dne 8247
intro 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
gen 8254
mp 557 7851 8255
intro 8256
mp 465 1345 1345
intro 8258
intro 8259
mp 473 1345 8260
intro 8261
dne 8262
mp 465 1345 8263
mp 471 1345 1345
intro 8265
intro 8266
mp 473 1345 8267
intro 8268
dne 8269
+ 517 17
= 8271 7887
imp 8272 89
all 8273
imp 8274 89
= 7126 17
imp 8276 89
all 8277
+ 524 117
+ 6561 132
= 8279 8280
imp 8281 89
all 8282
imp 8283 89
* 8 6529
+ 8285 117
= 8271 8286
spec 8282 8 1345
* 18 6556
+ 8289 132
= 6202 8290
* 5 6529
+ 8292 117
= 1 524
refl 517
law 8295
subst 8294 517 8293 1345 8296
* 17 6556
+ 8298 132
+ 8299 1
= 8300 8290
* 6556 5
= 1 8302
refl 7126
law 8304
subst 8303 7126 17 1345 8305
subst 2206 17 7126 8306 2297
+ 8299 8302
= 8308 1
* 132 369
* 1 8310
* 5 8310
* 5 369
+ 8313 117
+ 8312 8314
+ 5 8315
+ 3315 8316
+ 8311 8317
+ 1 8318
= 1 8290
= 8290 1
+ 8312 8313
+ 5 8322
+ 3315 8323
+ 8311 8324
+ 1 8325
+ 8326 117
* 369 517
* 5 8328
* 5 517
* 17 8328
* 17 517
+ 8331 8332
+ 17 8333
+ 8330 8334
+ 8329 8335
+ 5 8336
+ 8337 132
= 8338 1
+ 8325 117
+ 1 8340
+ 8336 132
+ 5 8342
= 8343 8
= 8342 1
+ 8324 117
+ 8311 8346
+ 8335 132
+ 8329 8348
+ 8329 1
= 8349 8350
= 8348 1
+ 8323 117
+ 3315 8353
+ 8334 132
+ 8330 8355
+ 8330 1
= 8356 8357
= 8355 1
+ 8322 117
+ 5 8360
+ 8333 132
+ 17 8362
= 8363 25
+ 8333 1
+ 8332 1
+ 8331 8366
= 8365 8367
* 517 524
* 117 8369
+ 8370 5
+ 8371 1
+ 8370 8
= 8372 8373
all 8374
spec 23 8312 1345
spec 8375 8313 8376
spec 8368 117 8377
refl 8361
law 8379
subst 8364 8360 8315 8378 8380
+ 8334 1
+ 17 8365
= 8382 8383
spec 5492 8322 5493
spec 8384 117 8385
subst 8359 8361 8316 8381 8386
refl 8354
law 8388
subst 8358 8353 8316 8387 8389
+ 8335 1
+ 8330 8382
= 8391 8392
* 17 524
+ 8394 5
+ 8395 1
+ 8394 8
= 8396 8397
all 8398
spec 23 3315 1345
spec 8399 8323 8400
spec 8393 117 8401
subst 8352 8354 8317 8390 8402
refl 8347
law 8404
subst 8351 8346 8317 8403 8405
+ 8336 1
+ 8329 8391
= 8407 8408
* 17 8369
+ 8410 5
+ 8411 1
+ 8410 8
= 8412 8413
all 8414
spec 23 8311 1345
spec 8415 8324 8416
spec 8409 117 8417
subst 8345 8347 8318 8406 8418
refl 8341
law 8420
subst 8344 8340 8318 8419 8421
+ 8337 1
+ 5 8407
= 8423 8424
spec 23 1 1345
spec 22 8325 8426
spec 8425 117 8427
subst 8339 8341 8319 8422 8428
= 8290 3243
= 8289 1
+ 8310 369
+ 51 8432
* 13 8433
+ 5 17
+ 8328 517
+ 51 8436
* 8435 8437
= 8438 1
+ 8311 3315
+ 1 8440
+ 8441 8323
+ 8329 8330
+ 5 8443
+ 8444 8334
= 8445 1
+ 8440 8323
+ 1 8447
+ 8443 8334
+ 5 8449
= 8450 8
+ 8443 1
+ 8329 8357
= 8452 8453
spec 8415 3315 8416
spec 8454 8323 8455
refl 8448
law 8457
subst 8451 8447 8325 8456 8458
+ 8444 1
+ 5 8452
= 8460 8461
spec 22 8440 8426
spec 8462 8323 8463
subst 8446 8448 8326 8459 8464
* 1 8433
* 5 8433
+ 8466 8467
* 5 8437
* 17 8437
+ 8469 8470
= 8471 1
+ 8441 8467
+ 8444 8470
= 8474 8460
= 8470 1
* 5 8432
+ 5156 8477
* 17 51
* 17 8436
+ 8479 8480
= 8481 1
+ 5 8477
+ 17 8480
= 8484 25
+ 8328 1
* 17 8486
+ 8331 70
= 8487 8488
* 117 8
+ 153 243
= 8490 8491
all 8492
spec 74 5 1345
spec 8493 8310 8494
spec 8489 369 8495
refl 8483
law 8497
subst 8485 8477 8322 8496 8498
+ 1 8480
= 8481 8500
refl 8478
law 8502
subst 8501 5156 5 3819 8503
subst 8482 8483 8323 8499 8504
* 17 221
+ 8479 70
= 8506 8507
spec 8493 51 8494
spec 8508 8432 8509
subst 8476 8478 8323 8505 8510
refl 8473
law 8512
subst 8475 8467 8323 8511 8513
+ 1 8470
= 8471 8515
= 8469 1
* 1 8432
+ 52 8518
* 5 8436
+ 5156 8520
= 8521 1
+ 1 8518
+ 5 8520
= 8524 8
* 5 8486
+ 8329 59
= 8526 8527
spec 73 8310 5167
spec 8528 369 8529
refl 8523
law 8531
subst 8525 8518 8440 8530 8532
+ 1 8520
= 8521 8534
refl 8519
law 8536
subst 8535 52 1 5160 8537
subst 8522 8523 8441 8533 8538
spec 5166 8432 5168
subst 8517 8519 8441 8539 8540
refl 8468
law 8542
subst 8516 8466 8441 8541 8543
subst 8472 8473 8442 8514 8544
* 8435 1
+ 59 70
= 8546 8547
spec 80 1 1345
spec 79 5 8549
spec 8548 8433 8550
subst 8439 8468 8442 8545 8551
subst 8439 8442 8326 8465 8552
* 13 6529
* 8435 6556
= 8555 8546
= 6556 1
+ 8432 51
+ 8436 51
= 8559 1
+ 51 369
+ 8310 8561
+ 8328 221
+ 51 8486
= 8563 8564
+ 8369 8
+ 8369 1
+ 5 8567
= 8566 8568
all 8569
spec 34 8310 1345
spec 8570 51 8571
spec 8565 369 8572
+ 369 51
+ 8310 8574
+ 517 51
+ 8328 8576
= 8577 8486
+ 1 517
= 3118 8579
spec 15 369 1345
spec 8580 51 8581
refl 8575
law 8583
subst 8578 8574 8561 8582 8584
+ 8436 1
+ 8328 3118
= 8586 8587
+ 8369 5
+ 8589 1
= 8590 8566
all 8591
spec 23 8310 1345
spec 8592 369 8593
spec 8588 51 8594
subst 8560 8575 8562 8585 8595
subst 8560 8562 8433 8573 8596
s 8432
= 1 8559
+ 8432 0
s 8600
+ 8436 0
s 8602
= 8603 198
add0 8432
law 8605
refl 8601
law 8607
subst 8604 8600 8432 8606 8608
addS 8432 0
law 8610
subst 8560 8601 8598 8609 8611
refl 8558
law 8613
subst 8599 8558 8598 8612 8614
= 6556 198
= 6555 1
* 4837 369
* 8561 517
= 8619 1
+ 369 8310
spec 8580 8310 8581
+ 7973 8310
* 51 517
+ 8624 8328
+ 1 8328
= 8625 8626
spec 56 369 1345
refl 8623
law 8629
subst 8627 7973 369 8628 8630
* 8561 1
+ 55 5718
= 8632 8633
spec 4863 132 4864
spec 8634 369 8635
subst 8620 8623 8621 8631 8636
subst 8620 8621 8432 8622 8637
* 1 517
= 6555 8639
= 568 1
= 1845 3246
spec 15 132 1345
spec 8642 51 8643
= 1 8574
= 8574 1
+ 369 0
s 8647
= 8648 198
add0 132
law 8650
refl 4880
law 8652
subst 8649 4879 132 8651 8653
addS 132 0
law 8655
subst 8646 4880 566 8654 8656
refl 4874
law 8658
subst 8645 4874 566 8657 8659
subst 8641 4874 4837 8644 8660
refl 6528
law 8662
subst 8640 566 4837 8661 8663
subst 8617 8618 8432 8638 8664
refl 6529
law 8666
subst 8616 6528 8432 8665 8667
subst 8557 8598 8558 8615 8668
subst 8557 8558 8433 8597 8669
refl 8554
law 8671
subst 8556 6529 8433 8670 8672
= 8289 6561
spec 5482 1 5483
refl 8285
law 8676
subst 8674 8 13 8675 8677
subst 8431 8554 8434 8673 8678
subst 8431 8434 8326 8553 8679
refl 8286
law 8681
subst 8430 8285 8326 8680 8682
subst 8321 8327 8319 8429 8683
subst 8320 8286 8319 8684 8682
+ 8316 8441
+ 8332 132
+ 8331 8687
+ 17 8688
+ 8689 8444
= 8690 1
+ 3315 8315
+ 8311 8692
+ 1 8693
+ 5 8694
+ 8330 8688
+ 8329 8696
+ 5 8697
+ 17 8698
= 8699 1
+ 5 8693
+ 1 8701
+ 17 8697
+ 5 8703
= 8704 8
= 8703 1
+ 5 8692
+ 8311 8707
+ 17 8696
+ 8329 8709
= 8710 8350
+ 17 8357
+ 8330 25
= 8712 8713
spec 5474 3315 5475
spec 8714 8315 8715
refl 8708
law 8717
subst 8711 8707 8317 8716 8718
+ 17 8350
+ 8329 25
= 8720 8721
spec 5474 8311 5475
spec 8722 8692 8723
subst 8706 8708 8318 8719 8724
refl 8702
law 8726
subst 8705 8701 8318 8725 8727
spec 5474 1 5475
spec 32 8693 8729
subst 8700 8702 8319 8728 8730
+ 8315 8441
+ 5 8732
+ 8688 8444
+ 17 8734
= 8735 25
= 8734 1
+ 3315 8314
+ 8311 8738
+ 1 8739
+ 8312 8740
+ 8330 8687
+ 8329 8742
+ 5 8743
+ 8331 8744
= 8745 1
+ 8312 8739
+ 1 8747
+ 8331 8743
+ 5 8749
= 8750 8
= 8749 1
+ 8312 8738
+ 8311 8753
+ 8331 8742
+ 8329 8755
= 8756 8350
+ 8331 8357
+ 8331 1
+ 8330 8759
= 8758 8760
+ 8370 1
+ 5 8762
= 8373 8763
all 8764
spec 34 8312 1345
spec 8765 3315 8766
spec 8761 8314 8767
refl 8754
law 8769
subst 8757 8753 8692 8768 8770
+ 8331 8350
+ 8329 8759
= 8772 8773
spec 8765 8311 8766
spec 8774 8738 8775
subst 8752 8754 8693 8771 8776
refl 8748
law 8778
subst 8751 8747 8693 8777 8779
+ 8331 8
+ 5 8759
= 8781 8782
spec 8765 1 8766
spec 8783 8739 8784
subst 8746 8748 8694 8780 8785
+ 8314 8441
+ 8312 8787
+ 8687 8444
+ 8331 8789
= 8790 8759
= 8789 1
+ 3315 117
+ 8311 8793
+ 1 8794
+ 8313 8795
+ 8330 132
+ 8329 8797
+ 5 8798
+ 8332 8799
= 8800 1
+ 8313 8794
+ 1 8802
+ 8332 8798
+ 5 8804
= 8805 8
= 8804 1
+ 8313 8793
+ 8311 8808
+ 8332 8797
+ 8329 8810
= 8811 8350
+ 8332 8357
+ 8330 8366
= 8813 8814
* 117 524
+ 8816 8
+ 8816 1
+ 5 8818
= 8817 8819
all 8820
spec 34 8313 1345
spec 8821 3315 8822
spec 8815 117 8823
refl 8809
law 8825
subst 8812 8808 8738 8824 8826
+ 8332 8350
+ 8329 8366
= 8828 8829
spec 8821 8311 8822
spec 8830 8793 8831
subst 8807 8809 8739 8827 8832
refl 8803
law 8834
subst 8806 8802 8739 8833 8835
+ 8332 8
+ 5 8366
= 8837 8838
spec 8821 1 8822
spec 8839 8794 8840
subst 8801 8803 8740 8836 8841
+ 117 8441
+ 8313 8843
+ 132 8444
+ 8332 8845
= 8846 8366
= 8845 1
+ 117 8440
+ 1 8849
+ 132 8443
+ 5 8851
= 8852 8
= 8851 1
+ 117 3315
+ 8311 8855
+ 132 8330
+ 8329 8857
= 8858 8350
spec 4871 3315 4872
refl 8856
law 8861
subst 8859 8855 8793 8860 8862
+ 132 8350
+ 8329 133
= 8864 8865
+ 369 8
+ 5 1845
= 8867 8868
all 8869
spec 34 117 1345
spec 8870 8311 8871
spec 8866 3315 8872
subst 8854 8856 8794 8863 8873
refl 8850
law 8875
subst 8853 8849 8794 8874 8876
+ 132 8
+ 5 133
= 8878 8879
spec 8870 1 8871
spec 8880 8440 8881
subst 8848 8850 8795 8877 8882
refl 8844
law 8884
subst 8847 8843 8795 8883 8885
+ 8687 1
+ 8332 133
= 8887 8888
+ 8816 5
+ 8890 1
= 8891 8817
all 8892
spec 23 8313 1345
spec 8893 117 8894
spec 8889 8441 8895
subst 8792 8844 8796 8886 8896
subst 8792 8796 8740 8842 8897
refl 8788
law 8899
subst 8791 8787 8740 8898 8900
+ 8688 1
+ 8331 8887
= 8902 8903
spec 8375 8314 8376
spec 8904 8441 8905
subst 8737 8788 8741 8901 8906
subst 8737 8741 8694 8786 8907
refl 8733
law 8909
subst 8736 8732 8694 8908 8910
+ 8689 1
+ 17 8902
= 8912 8913
spec 5492 8315 5493
spec 8914 8441 8915
subst 8691 8733 8695 8911 8916
subst 8691 8695 8319 8731 8917
+ 8316 7126
+ 8689 8302
= 8920 8912
= 8302 1
* 8433 1
* 8437 5
= 8924 1
* 8432 1
+ 55 8926
* 8436 5
+ 4484 8928
= 8929 1
+ 1 8926
+ 5 8928
= 8932 8
= 8928 1
* 8310 1
+ 8935 5718
* 8328 5
+ 8937 2609
= 8938 1
+ 8311 5718
+ 8329 2609
= 8941 8350
* 517 1
= 8943 8639
spec 66 369 1345
spec 8944 1 8945
refl 8940
law 8947
subst 8942 5718 3315 8946 8948
+ 1 2609
= 8938 8950
= 8937 1
* 132 3315
* 369 8330
= 8954 1
* 2713 369
* 8313 1
* 5 5718
= 8957 8958
spec 86 1 1345
spec 85 132 8960
spec 8959 369 8961
* 2392 369
* 2570 517
= 8964 8639
= 5718 3315
spec 66 132 1345
spec 8966 1 8967
refl 8963
law 8969
subst 8965 2392 2713 8968 8970
= 1 8964
* 2570 1
* 369 59
= 8973 8974
spec 5743 1 5744
spec 8975 369 8976
subst 8972 8963 8953 8977 8970
subst 8955 8963 8956 8971 8978
subst 8955 8956 8311 8962 8979
* 132 5718
* 369 2609
= 8982 5718
refl 8981
law 8984
subst 8983 5718 3315 8946 8985
* 8328 1
* 369 8943
= 8987 8988
spec 5743 369 5744
spec 8989 1 8990
subst 8952 8981 8953 8986 8991
subst 8952 8953 8311 8980 8992
refl 8936
law 8994
subst 8951 8935 8311 8993 8995
subst 8939 8940 8440 8949 8996
* 8436 1
+ 8987 8943
= 8998 8999
* 8589 1
* 8369 1
+ 9002 59
= 9001 9003
all 9004
spec 80 8310 1345
spec 9005 369 9006
spec 9000 1 9007
subst 8934 8936 8440 8997 9008
refl 8931
law 9010
subst 8933 8926 8440 9009 9011
+ 1 8928
= 8929 9013
refl 8927
law 9015
subst 9014 55 1 4544 9016
subst 8930 8931 8441 9012 9017
* 8437 1
+ 55 8998
= 9019 9020
spec 4863 8432 4864
spec 9021 1 9022
subst 8925 8927 8441 9018 9023
= 8302 64
subst 9025 6529 8433 8670 8305
subst 8922 8923 8441 9024 9026
refl 8919
law 9028
subst 8921 7126 8441 9027 9029
+ 1 8302
= 8308 9031
= 8299 1
= 8299 3243
= 8298 1
= 8298 70
refl 8292
law 9037
subst 9036 6529 8433 8670 9038
subst 9035 8467 8323 8511 9039
refl 8293
law 9041
subst 9034 8292 8323 9040 9042
subst 9033 8353 8316 8387 9043
+ 8293 7126
refl 9045
law 9046
subst 9032 8293 8316 9044 9047
subst 8309 8919 8686 9030 9048
subst 8309 8686 8319 8918 9049
subst 8309 8319 8286 8685 9050
subst 8301 7126 17 8307 9051
subst 8291 8293 517 8297 9052
mp 8287 8288 9053
intro 9054
mp 8284 1345 9055
intro 9056
gen 9057
mp 8278 1345 9058
intro 9059
dne 9060
mp 8275 1345 9061
intro 9062
gen 9063
mp 470 8270 9064
intro 9065
dne 9066
mp 484 8264 9067
intro 9068
intro 9069
intro 9070
gen 9071
gen 9072
gen 9073
gen 9074
gen 9075
mp 494 8257 9076
intro 9077
* 671 1087
+ 117 9079
= 9080 1
* 1 4687
* 1 1202
* 17 3836
* 1 9084
+ 17 1202
+ 5 9086
+ 9085 9087
+ 9083 9088
+ 9082 9089
+ 64 9090
* 5 1087
+ 9092 117
* 9093 566
+ 9094 17
= 1 9095
= 9095 1
+ 9085 9086
+ 9083 9098
+ 9082 9099
+ 64 9100
+ 9101 5
* 5 4692
* 117 132
* 5 9104
* 117 3885
* 5 9106
+ 117 9104
+ 9107 9108
+ 9105 9109
+ 9103 9110
+ 2405 9111
+ 9112 17
= 9113 1
+ 9100 5
+ 64 9115
+ 9111 17
+ 2405 9117
+ 2405 1
= 9118 9119
= 9117 1
+ 9099 5
+ 9082 9122
+ 9110 17
+ 9103 9124
+ 9103 1
= 9125 9126
= 9124 1
+ 9098 5
+ 9083 9129
+ 9109 17
+ 9105 9131
+ 9105 1
= 9132 9133
= 9131 1
+ 9086 5
+ 9085 9136
+ 9108 17
+ 9107 9138
+ 9107 1
= 9139 9140
= 9138 1
+ 5 1202
+ 17 9143
+ 117 25
+ 17 118
= 9145 9146
all 8880
spec 34 17 1345
spec 9148 5 9149
spec 9147 1202 9150
+ 1202 5
+ 17 9152
+ 9104 17
+ 117 9154
= 9155 118
+ 9104 1
+ 1 9104
= 9157 9158
spec 15 1202 1345
spec 9159 5 9160
refl 9153
law 9162
subst 9156 9152 9143 9161 9163
+ 9108 1
+ 117 9157
= 9165 9166
+ 5998 1
= 9168 8878
all 9169
spec 23 17 1345
spec 9170 1202 9171
spec 9167 5 9172
subst 9142 9153 9144 9164 9173
subst 9142 9144 9087 9151 9174
refl 9137
law 9176
subst 9141 9136 9087 9175 9177
+ 9109 1
+ 9107 9165
= 9179 9180
* 132 3982
* 17 9182
+ 9183 5
+ 9184 1
+ 9183 8
= 9185 9186
all 9187
spec 23 9085 1345
spec 9188 9086 9189
spec 9181 5 9190
subst 9135 9137 9088 9178 9191
refl 9130
law 9193
subst 9134 9129 9088 9192 9194
+ 9110 1
+ 9105 9179
= 9196 9197
* 17 8310
+ 9199 5
+ 9200 1
+ 9199 8
= 9201 9202
all 9203
spec 23 9083 1345
spec 9204 9098 9205
spec 9198 5 9206
subst 9128 9130 9089 9195 9207
refl 9123
law 9209
subst 9127 9122 9089 9208 9210
+ 9111 1
+ 9103 9196
= 9212 9213
* 117 369
* 17 9215
+ 9216 5
+ 9217 1
+ 9216 8
= 9218 9219
all 9220
spec 23 9082 1345
spec 9221 9099 9222
spec 9214 5 9223
subst 9121 9123 9090 9211 9224
refl 9116
law 9226
subst 9120 9115 9090 9225 9227
+ 9112 1
+ 2405 9212
= 9229 9230
+ 9152 1
+ 1202 8
= 9232 9233
all 9234
spec 23 64 1345
spec 9235 9100 9236
spec 9231 5 9237
subst 9114 9116 9091 9228 9238
= 9095 42
= 9094 1
+ 9083 17
+ 64 9242
* 9243 4835
+ 9105 117
+ 2405 9245
* 9246 4837
= 9247 1
+ 64 9082
+ 9249 9099
+ 2405 9103
+ 9251 1
+ 2405 9126
= 9252 9253
spec 9235 9082 9236
spec 9254 9099 9255
* 64 4835
* 9242 4835
+ 9257 9258
* 2405 4837
* 9245 4837
+ 9260 9261
= 9262 1
+ 9249 9258
+ 9251 9261
= 9265 9252
= 9261 1
+ 9083 9085
+ 9268 9086
+ 9105 9107
+ 9270 1
+ 9105 9140
= 9271 9272
spec 9204 9085 9205
spec 9273 9086 9274
* 9083 4835
* 17 4835
+ 9276 9277
* 9105 4837
* 117 4837
+ 9279 9280
= 9281 1
+ 9268 9277
+ 9270 9280
= 9284 9271
= 9280 1
+ 8479 1202
* 117 51
+ 9288 9104
= 9289 9158
spec 53 17 1345
refl 9287
law 9292
subst 9290 8479 17 9291 9293
* 117 221
+ 9288 243
= 9295 9296
* 132 8
+ 1096 2392
= 9298 9299
all 9300
spec 74 17 1345
spec 9301 51 9302
spec 9297 117 9303
subst 9286 9287 9086 9294 9304
refl 9283
law 9306
subst 9285 9277 9086 9305 9307
+ 1 9280
= 9281 9309
= 9279 1
* 9083 51
* 9083 117
+ 9312 9313
* 9105 51
* 9105 132
+ 9315 9316
= 9317 1
+ 9083 9313
+ 9105 9316
= 9320 9133
= 9316 1
* 1202 117
* 1 9323
* 9104 132
* 5 9325
= 9326 59
* 9104 1
* 117 2392
= 9328 9329
= 5728 5723
all 9331
spec 86 17 1345
spec 9332 117 9333
spec 9330 117 9334
refl 9324
law 9336
subst 9327 9323 9084 9335 9337
* 9105 1
* 5 9328
= 9339 9340
spec 85 1202 8960
spec 9341 117 9342
subst 9322 9324 9085 9338 9343
refl 9319
law 9345
subst 9321 9313 9085 9344 9346
+ 1 9316
= 9317 9348
spec 53 9083 1345
refl 9314
law 9351
subst 9349 9312 9083 9350 9352
subst 9318 9319 9268 9347 9353
* 9105 221
+ 9315 9339
= 9355 9356
* 9199 8
* 9199 5
* 9199 1
+ 9359 9360
= 9358 9361
all 9362
spec 74 9083 1345
spec 9363 51 9364
spec 9357 117 9365
subst 9311 9314 9268 9354 9366
refl 9278
law 9368
subst 9310 9276 9268 9367 9369
subst 9282 9283 9269 9308 9370
* 9245 1
+ 9339 243
= 9372 9373
* 9200 1
+ 9360 59
= 9375 9376
all 9377
spec 80 9083 1345
spec 9378 17 9379
spec 9374 4835 9380
subst 9267 9278 9269 9371 9381
subst 9267 9269 9099 9275 9382
refl 9264
law 9384
subst 9266 9258 9099 9383 9385
+ 1 9261
= 9262 9387
= 9260 1
* 64 51
* 64 117
+ 9390 9391
* 2405 51
* 2405 132
+ 9393 9394
= 9395 1
+ 64 9391
+ 2405 9394
= 9398 9119
* 2405 1
* 5 70
= 9400 9401
spec 85 5 8960
spec 9402 117 9403
refl 9397
law 9405
subst 9399 9391 9082 9404 9406
+ 1 9394
= 9395 9408
spec 53 64 1345
refl 9392
law 9411
subst 9409 9390 64 9410 9412
subst 9396 9397 9249 9407 9413
* 2405 221
+ 9393 9400
= 9415 9416
* 1202 8
* 1202 5
* 1202 1
+ 9419 9420
= 9418 9421
all 9422
spec 74 64 1345
spec 9423 51 9424
spec 9417 117 9425
subst 9389 9392 9249 9414 9426
refl 9259
law 9428
subst 9388 9257 9249 9427 9429
subst 9263 9264 9250 9386 9430
* 9246 1
+ 9400 9372
= 9432 9433
* 9152 1
+ 9420 59
= 9435 9436
all 9437
spec 80 64 1345
spec 9438 9242 9439
spec 9434 4835 9440
subst 9248 9259 9250 9431 9441
subst 9248 9250 9101 9256 9442
* 9243 288
* 9246 566
= 9445 9432
refl 9444
law 9447
subst 9446 288 4835 4893 9448
* 1 566
= 9094 9450
= 9093 1
+ 64 9083
+ 9453 17
+ 2405 9105
+ 9455 1
+ 2405 9133
= 9456 9457
spec 9235 9083 9236
spec 9458 17 9459
= 9093 6202
= 9092 1
* 1 9143
* 5 25
+ 2405 59
= 9464 9465
spec 73 5 5167
spec 9466 1202 9467
= 9092 59
= 1087 1
= 1087 42
spec 2714 17 2715
refl 450
law 9473
subst 9471 353 1202 9472 9474
subst 9470 9152 9143 9161 9475
refl 453
law 9477
subst 9469 450 9143 9476 9478
subst 9462 9463 9453 9468 9479
refl 454
law 9481
subst 9461 453 9453 9480 9482
subst 9452 9454 9243 9460 9483
refl 455
law 9485
subst 9451 454 9243 9484 9486
subst 9241 9444 9244 9449 9487
subst 9241 9244 9101 9443 9488
refl 456
law 9490
subst 9240 455 9101 9489 9491
subst 9097 9102 9091 9239 9492
subst 9096 456 9091 9493 9491
+ 9085 9143
+ 9083 9495
+ 9082 9496
+ 64 9497
+ 17 9498
+ 17 9104
+ 9107 9500
+ 9105 9501
+ 9103 9502
+ 2405 9503
+ 117 9504
= 9505 1
+ 17 9497
+ 64 9507
+ 117 9503
+ 2405 9509
= 9510 9119
= 9509 1
+ 17 9496
+ 9082 9513
+ 117 9502
+ 9103 9515
= 9516 9126
= 9515 1
+ 17 9495
+ 9083 9519
+ 117 9501
+ 9105 9521
= 9522 9133
= 9521 1
+ 9085 9144
+ 117 9500
+ 9107 9526
= 9527 9140
refl 9525
law 9529
subst 9528 9144 9087 9151 9530
+ 117 9140
+ 9107 118
= 9532 9533
spec 9148 9085 9149
spec 9534 9143 9535
subst 9524 9525 9088 9531 9536
refl 9520
law 9538
subst 9523 9519 9088 9537 9539
+ 117 9133
+ 9105 118
= 9541 9542
spec 9148 9083 9149
spec 9543 9495 9544
subst 9518 9520 9089 9540 9545
refl 9514
law 9547
subst 9517 9513 9089 9546 9548
+ 117 9126
+ 9103 118
= 9550 9551
spec 9148 9082 9149
spec 9552 9496 9553
subst 9512 9514 9090 9549 9554
refl 9508
law 9556
subst 9511 9507 9090 9555 9557
+ 117 9119
+ 2405 118
= 9559 9560
spec 9148 64 9149
spec 9561 9497 9562
subst 9506 9508 9091 9558 9563
= 9080 118
= 9079 1
+ 1 2444
+ 51 9567
* 9568 9143
* 5 132
+ 5 9570
+ 51 9571
* 9572 9500
= 9573 1
+ 9082 9268
+ 64 9575
+ 9143 9576
+ 9103 9270
+ 2405 9578
+ 9500 9579
= 9580 1
+ 9085 1202
+ 9083 9582
+ 9082 9583
+ 64 9584
+ 5 9585
+ 9107 9104
+ 9105 9587
+ 9103 9588
+ 2405 9589
+ 17 9590
= 9591 1
+ 5 9584
+ 64 9593
+ 17 9589
+ 2405 9595
= 9596 9119
= 9595 1
+ 5 9583
+ 9082 9599
+ 17 9588
+ 9103 9601
= 9602 9126
= 9601 1
+ 5 9582
+ 9083 9605
+ 17 9587
+ 9105 9607
= 9608 9133
+ 17 9140
+ 9107 25
= 9610 9611
spec 5474 9085 5475
spec 9612 1202 9613
refl 9606
law 9615
subst 9609 9605 9495 9614 9616
+ 17 9133
+ 9105 25
= 9618 9619
spec 5474 9083 5475
spec 9620 9582 9621
subst 9604 9606 9496 9617 9622
refl 9600
law 9624
subst 9603 9599 9496 9623 9625
+ 17 9126
+ 9103 25
= 9627 9628
spec 5474 9082 5475
spec 9629 9583 9630
subst 9598 9600 9497 9626 9631
refl 9594
law 9633
subst 9597 9593 9497 9632 9634
+ 17 9119
+ 2405 25
= 9636 9637
spec 5474 64 5475
spec 9638 9584 9639
subst 9592 9594 9498 9635 9640
+ 1202 9576
+ 5 9642
+ 9104 9579
+ 17 9644
= 9645 25
= 9644 1
+ 1202 9575
+ 64 9648
+ 9104 9578
+ 2405 9650
= 9651 9119
= 9650 1
+ 1202 9268
+ 9082 9654
+ 9104 9270
+ 9103 9656
= 9657 9126
= 9656 1
+ 1202 9085
+ 9083 9660
+ 9104 9107
+ 9105 9662
= 9663 9133
spec 9159 9085 9160
refl 9661
law 9666
subst 9664 9660 9582 9665 9667
+ 9104 9133
+ 9105 9157
= 9669 9670
+ 8310 8
+ 8310 1
+ 5 9673
= 9672 9674
all 9675
spec 34 1202 1345
spec 9676 9083 9677
spec 9671 9085 9678
subst 9659 9661 9583 9668 9679
refl 9655
law 9681
subst 9658 9654 9583 9680 9682
+ 9104 9126
+ 9103 9157
= 9684 9685
spec 9676 9082 9677
spec 9686 9268 9687
subst 9653 9655 9584 9683 9688
refl 9649
law 9690
subst 9652 9648 9584 9689 9691
+ 9104 9119
+ 2405 9157
= 9693 9694
spec 9676 64 9677
spec 9695 9575 9696
subst 9647 9649 9585 9692 9697
refl 9643
law 9699
subst 9646 9642 9585 9698 9700
+ 9500 1
+ 17 9157
= 9702 9703
spec 5492 1202 5493
spec 9704 9576 9705
subst 9581 9643 9586 9701 9706
subst 9581 9586 9498 9641 9707
* 51 9143
* 9567 9143
+ 9709 9710
* 51 9500
* 9571 9500
+ 9712 9713
= 9714 1
+ 9143 9710
+ 9500 9713
= 9717 9702
= 9713 1
+ 9082 9085
+ 9453 9720
+ 9103 9107
+ 9455 9722
= 9723 1
+ 9083 9720
+ 64 9725
+ 9105 9722
+ 2405 9727
= 9728 9119
+ 9105 9126
+ 9103 9133
= 9730 9731
+ 9199 1
+ 5 9733
= 9202 9734
all 9735
spec 34 9083 1345
spec 9736 9082 9737
spec 9732 9085 9738
refl 9726
law 9740
subst 9729 9725 9575 9739 9741
spec 9458 9720 9459
subst 9724 9726 9576 9742 9743
* 2444 9143
+ 9463 9745
* 5 9500
* 9570 9500
+ 9747 9748
= 9749 1
+ 9453 9745
+ 9455 9748
= 9752 9456
= 9748 1
* 2444 5
* 2444 1202
+ 9755 9756
* 9570 17
* 9570 9104
+ 9758 9759
= 9760 1
+ 9082 9756
+ 9103 9759
= 9763 9126
= 9759 1
* 117 1202
* 1 9766
* 132 9104
* 5 9768
= 9769 59
= 9768 1
* 353 117
* 1086 132
= 9773 2713
refl 9772
law 9775
subst 9774 353 1202 9472 9776
= 1 9773
* 1086 1
* 132 243
= 9779 9780
all 8975
spec 86 117 1345
spec 9782 17 9783
spec 9781 117 9784
subst 9778 9772 9766 9785 9776
subst 9771 9772 9323 9777 9786
subst 9771 9323 9084 9335 9787
refl 9767
law 9789
subst 9770 9766 9084 9788 9790
* 9570 1
* 5 2392
= 9792 9793
spec 85 117 8960
spec 9794 1202 9795
subst 9765 9767 9085 9791 9796
refl 9762
law 9798
subst 9764 9756 9085 9797 9799
+ 1 9759
= 9760 9801
= 9758 1
* 1 153
* 5 151
= 9805 59
refl 9804
law 9807
subst 9806 153 4687 4699 9808
spec 9794 5 9795
subst 9803 9804 9082 9809 9810
refl 9757
law 9812
subst 9802 9755 9082 9811 9813
subst 9761 9762 9720 9800 9814
* 9570 25
+ 9758 9792
= 9816 9817
* 17 369
* 9819 8
* 9819 5
* 9819 1
+ 9821 9822
= 9820 9823
all 9824
spec 74 2444 1345
spec 9825 5 9826
spec 9818 1202 9827
subst 9754 9757 9720 9815 9828
refl 9751
law 9830
subst 9753 9745 9720 9829 9831
+ 1 9748
= 9749 9833
refl 9746
law 9835
subst 9834 9463 9453 9468 9836
subst 9750 9751 9721 9832 9837
* 9571 1
+ 59 9792
= 9839 9840
spec 79 2444 8549
spec 9841 9143 9842
subst 9719 9746 9721 9838 9843
subst 9719 9721 9576 9744 9844
refl 9716
law 9846
subst 9718 9710 9576 9845 9847
+ 1 9713
= 9714 9849
= 9712 1
* 51 1202
+ 4484 9852
* 51 9104
+ 4495 9854
= 9855 1
+ 5 9852
+ 17 9854
= 9858 25
spec 56 1202 1345
refl 9857
law 9861
subst 9859 9852 1202 9860 9862
+ 1 9854
= 9855 9864
refl 9853
law 9866
subst 9865 4484 5 4851 9867
subst 9856 9857 9143 9863 9868
* 51 25
+ 4495 55
= 9870 9871
spec 5197 5 5198
spec 9872 1202 9873
subst 9851 9853 9143 9869 9874
refl 9711
law 9876
subst 9850 9709 9143 9875 9877
subst 9715 9716 9577 9848 9878
* 9572 1
+ 55 9839
= 9880 9881
spec 4863 9567 4864
spec 9882 9143 9883
subst 9574 9711 9577 9879 9884
subst 9574 9577 9498 9708 9885
* 9568 450
* 9572 1087
= 9888 9880
refl 9887
law 9890
subst 9889 450 9143 9476 9891
* 1 1087
= 9079 9893
= 671 1
+ 9567 51
+ 9571 51
= 9897 1
+ 51 2444
+ 1 9899
+ 5 221
= 9901 5138
spec 34 1 1345
spec 33 51 9903
spec 9902 2444 9904
+ 2444 51
+ 1 9906
+ 9570 51
+ 5 9908
= 9909 8
+ 9570 1
+ 1 9570
= 9911 9912
spec 15 2444 1345
spec 9913 51 9914
refl 9907
law 9916
subst 9910 9906 9899 9915 9917
+ 9571 1
+ 5 9911
= 9919 9920
spec 22 2444 8426
spec 9921 51 9922
subst 9898 9907 9900 9918 9923
subst 9898 9900 9568 9905 9924
s 9567
= 1 9897
+ 9567 0
s 9928
+ 9571 0
s 9930
= 9931 198
add0 9567
law 9933
refl 9929
law 9935
subst 9932 9928 9567 9934 9936
addS 9567 0
law 9938
subst 9898 9929 9926 9937 9939
refl 9896
law 9941
subst 9927 9896 9926 9940 9942
= 671 198
= 573 1
* 4835 1
* 4837 5
= 9947 1
+ 55 243
+ 4484 1096
= 9950 1
+ 1 243
+ 5 1096
= 9953 8
refl 9952
law 9955
subst 9954 243 2444 2716 9956
+ 1 1096
= 9950 9958
refl 9949
law 9960
subst 9959 55 1 4544 9961
subst 9951 9952 9567 9957 9962
spec 4858 1 4865
subst 9948 9949 9567 9963 9964
= 573 64
refl 293
law 9967
subst 9966 288 4835 4893 9968
subst 9945 9946 9567 9965 9969
refl 449
law 9971
subst 9944 293 9567 9970 9972
subst 9895 9926 9896 9943 9973
subst 9895 9896 9568 9925 9974
refl 451
law 9976
subst 9894 449 9568 9975 9977
subst 9566 9887 9569 9892 9978
subst 9566 9569 9498 9886 9979
refl 452
law 9981
subst 9565 451 9498 9980 9982
subst 9081 9499 9091 9564 9983
subst 9081 9091 456 9494 9984
gen 9985
gen 9986
gen 9987
gen 9988
mp 461 9078 9989
intro 9990
imp 428 7859
all 9992
imp 9993 89
all 9994
imp 9995 89
imp 209 9996
all 9997
spec 9997 1 1345
mp 97 9999 4600
intro 10000
imp 292 7859
all 10002
imp 10003 89
all 10004
imp 10005 89
imp 384 10006
imp 9997 10007
all 10008
= 7 0
imp 10010 89
all 10011
imp 10012 89
imp 10013 439
all 10014
imp 10015 89
all 10016
imp 10017 89
imp 102 10018
ind 9997
s 3136
* 10021 1
* 308 0
s 10023
= 10022 10024
imp 10025 89
all 10026
imp 10027 89
imp 10013 10028
all 10029
spec 10016 0 1345
imp 102 191
imp 6440 10032
spec 4510 0 4512
spec 10033 1 10034
mp 10013 10035 1345
mp 102 10036 2801
mp 185 5773 10037
intro 10038
dne 10039
intro 10040
gen 10041
mp 10030 10031 10042
intro 10043
intro 10044
mp 10019 10020 10045
spec 7085 5 7086
mp 107 10047 7088
mp 384 10048 1345
mp 209 1345 10049
= 7 566
imp 10051 89
all 10052
imp 10053 89
* 6556 17
s 10055
= 7869 10056
imp 10057 89
all 10058
imp 10059 89
imp 10054 10060
all 10061
imp 10062 89
all 10063
imp 10064 89
* 389 5
= 10066 8058
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
* 519 5
= 10073 8069
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 1120 10080
imp 4005 10081
imp 6554 10082
imp 1710 10083
imp 3126 2368
imp 234 10085
all 10086
* 690 5
s 8101
= 10088 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 384 10096
imp 6685 10097
imp 10087 10098
imp 2590 10099
all 10100
= 221 524
imp 10102 89
all 10103
imp 10104 89
= 59 695
imp 10106 89
all 10107
imp 10108 89
imp 368 10109
imp 234 10110
all 10111
* 5870 5
* 6762 1
s 10114
= 10113 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 384 10122
imp 380 10123
imp 10112 10124
imp 10105 10125
all 10126
all 10127
spec 405 117 1345
spec 10128 17 10129
spec 10101 17 10130
spec 10084 5 10131
mp 364 10132 1345
mp 376 10133 1345
mp 4001 10134 4039
mp 3716 10135 1345
= 7 568
imp 10137 89
all 10138
imp 10139 89
* 8197 17
s 10141
= 8225 10142
imp 10143 89
all 10144
imp 10145 89
imp 10140 10146
all 10147
imp 10148 89
all 10149
imp 10150 89
= 7 1599
imp 10152 89
all 10153
imp 10154 89
* 6854 1
* 6870 17
s 10157
= 10156 10158
imp 10159 89
all 10160
imp 10161 89
imp 10155 10162
all 10163
imp 10164 89
all 10165
imp 10166 89
* 132 10142
+ 10168 17
* 8197 10169
s 10170
= 8225 10171
imp 10172 89
all 10173
imp 10174 89
imp 10140 10175
all 10176
* 17 8058
+ 10178 1
spec 10165 10179 1345
* 5870 1
= 10181 5
imp 10182 89
all 10183
imp 10184 89
s 8302
* 7918 10186
* 117 10186
+ 10188 5
* 6556 10189
s 10190
= 1 10171
* 8197 1
s 10193
* 132 10194
+ 10195 1
* 8197 10196
s 10197
* 8199 10194
= 10198 10199
* 6870 1
s 10201
* 5 10202
+ 10203 1
* 6870 10204
s 10205
* 6870 5
s 10207
* 10208 10202
= 10206 10209
all 10210
spec 416 6556 1345
spec 10211 117 10212
spec 10200 5 10213
refl 10191
law 10215
subst 10192 10191 10187 10214 10216
imp 2746 89
* 8199 10142
= 8225 10219
imp 10220 89
all 10221
imp 10222 89
* 6870 369
s 10224
= 10181 10225
imp 10226 89
all 10227
imp 10228 89
* 10225 5
= 10181 10230
imp 10231 89
all 10232
imp 10233 89
imp 10229 10234
= 8149 17
imp 10236 89
all 10237
imp 10238 89
= 8149 69
imp 10240 89
all 10241
imp 10242 89
imp 10239 10243
all 10244
* 198 517
s 10246
spec 254 10247 1345
spec 10245 7918 10248
spec 10235 10186 10249
= 10156 10225
imp 10251 89
all 10252
imp 10253 89
imp 1517 10254
spec 10255 1 1345
spec 214 132 4229
spec 256 132 5410
mp 10140 10258 1345
mp 5906 10257 10259
mp 10218 10260 1345
mp 1095 10256 10261
mp 8229 10250 10262
mp 10223 1345 10263
intro 10264
* 6870 117
s 10266
* 10225 10267
= 10156 10268
imp 10269 89
all 10270
imp 10271 89
subst 822 1 132 1345 3040
* 1606 1
= 10274 5
imp 10275 89
all 10276
imp 10277 89
* 10186 7918
= 1 10219
* 8199 1
* 1 8199
= 10281 10282
spec 66 7918 1345
spec 10283 10186 10284
refl 10187
law 10286
subst 10280 10187 10279 10285 10287
* 1567 1
= 10289 10142
imp 10290 89
all 10291
imp 10292 89
= 10274 10267
imp 10294 89
all 10295
imp 10296 89
* 10267 5
= 10274 10298
imp 10299 89
all 10300
imp 10301 89
imp 10297 10302
* 1935 1256
s 10304
* 10305 1
= 10306 17
imp 10307 89
all 10308
imp 10309 89
= 10306 69
imp 10311 89
all 10312
imp 10313 89
imp 10310 10314
all 10315
spec 254 1223 1345
spec 10316 10186 10317
spec 10303 7918 10318
* 1223 17
= 10320 10186
spec 10291 17 1345
mp 10321 10322 1345
intro 10323
mp 10293 10319 10324
subst 10278 10279 10187 10288 10325
subst 10272 132 1 10273 10326
mp 10223 1345 10327
intro 10328
mp 10218 10265 10329
intro 10330
dne 10331
subst 10185 10187 10191 10217 10332
intro 10333
gen 10334
mp 10177 10180 10335
intro 10336
mp 10167 1345 10337
intro 10338
gen 10339
mp 10069 1345 10340
intro 10341
dne 10342
mp 10151 1345 10343
intro 10344
gen 10345
mp 10072 10136 10346
intro 10347
dne 10348
mp 10065 1345 10349
intro 10350
gen 10351
mp 9995 10050 10352
intro 10353
dne 10354
intro 10355
intro 10356
gen 10357
mp 10009 10046 10358
mp 9998 10001 10359
intro 10360
intro 10361
gen 10362
gen 10363
mp 448 9991 10364
intro 10365
* 17 4653
+ 10367 5
* 117 10368
s 10369
= 10370 1
* 5 980
* 1 10372
+ 2760 2405
+ 10373 10374
+ 51 10375
s 353
* 10377 4653
= 1 10378
= 10378 1
+ 51 2405
+ 51 2760
* 10381 10382
+ 51 1202
* 10384 4688
= 10385 1
+ 10373 2405
+ 10382 10387
* 5 9084
+ 10389 1202
+ 4688 10390
= 10391 1
+ 2760 10387
+ 51 10393
+ 4687 10390
+ 51 10395
= 10396 221
+ 10389 1
+ 4687 10398
+ 4687 1
+ 10389 10400
= 10399 10401
+ 4692 8
+ 5 4693
= 10403 10404
all 10405
spec 34 2760 1345
spec 10406 10373 10407
spec 10402 2405 10408
refl 10394
law 10410
subst 10397 10393 10375 10409 10411
+ 4688 1
+ 51 10400
= 10413 10414
spec 5140 2760 5141
spec 10415 10387 10416
subst 10392 10394 10376 10412 10417
* 51 10382
* 2405 10382
+ 10419 10420
* 51 4688
* 1202 4688
+ 10422 10423
= 10424 1
+ 10382 10420
+ 4688 10423
= 10427 10413
= 10423 1
+ 2405 10373
+ 1 1202
= 1203 10431
spec 15 2405 1345
spec 10432 10373 10433
* 2405 2760
+ 9393 10435
* 1202 51
* 1202 4687
+ 10437 10438
= 10439 1
+ 2405 10435
+ 1202 10438
= 10442 1203
= 10438 1
* 1 980
* 5 10445
* 5 3836
* 17 10447
= 10448 1
* 64 980
spec 9402 980 9403
* 59 980
* 69 3836
* 1 3836
= 10453 10454
refl 10452
law 10456
subst 10455 59 64 3793 10457
= 1 10453
* 153 1
* 117 59
= 10460 10461
all 10462
spec 86 5 1345
spec 10463 1 10464
spec 84 980 10465
subst 10459 10452 10446 10466 10457
subst 10449 10452 10450 10458 10467
subst 10449 10450 10373 10451 10468
* 17 2760
* 5 10470
* 117 4687
* 17 10472
= 10473 70
= 10472 1
* 2760 17
* 4687 1
* 5 243
= 10477 10478
spec 85 17 8960
spec 10479 17 10480
* 70 17
* 153 117
= 10483 2444
spec 2445 1 2446
refl 10482
law 10486
subst 10484 70 2760 10485 10487
= 1 10483
spec 9332 1 9333
spec 10462 17 10490
subst 10489 10482 10470 10491 10487
subst 10475 10482 10476 10488 10492
subst 10475 10476 10445 10481 10493
refl 10471
law 10495
subst 10474 10470 10445 10494 10496
* 17 243
= 9420 10498
spec 10463 17 10464
spec 10499 2760 10500
subst 10444 10471 10446 10497 10501
subst 10444 10446 10373 10469 10502
refl 10441
law 10504
subst 10443 10435 10373 10503 10505
+ 1 10438
= 10439 10507
spec 53 2405 1345
refl 10436
law 10510
subst 10508 9393 2405 10509 10511
subst 10440 10441 10430 10506 10512
* 1202 221
+ 10437 9420
= 10514 10515
* 9104 8
* 9104 5
+ 10518 9328
= 10517 10519
all 10520
spec 74 2405 1345
spec 10521 51 10522
spec 10516 2760 10523
subst 10429 10436 10430 10513 10524
subst 10429 10430 10387 10434 10525
refl 10426
law 10527
subst 10428 10420 10387 10526 10528
+ 1 10423
= 10424 10530
= 10422 1
* 51 2760
+ 850 10533
* 51 4687
+ 850 10535
= 10536 1
+ 51 10533
+ 51 10535
= 10539 221
spec 56 2760 1345
refl 10538
law 10542
subst 10540 10533 2760 10541 10543
+ 1 10535
= 10536 10545
refl 10534
law 10547
subst 10546 850 51 5188 10548
subst 10537 10538 10382 10544 10549
spec 5193 2760 5199
subst 10532 10534 10382 10550 10551
refl 10421
law 10553
subst 10531 10419 10382 10552 10554
subst 10425 10426 10388 10529 10555
* 10384 1
+ 55 9420
= 10557 10558
spec 4863 2405 4864
spec 10559 10382 10560
subst 10386 10421 10388 10556 10561
subst 10386 10388 10376 10418 10562
* 10381 407
* 10384 4653
= 10565 10557
= 4653 1
+ 2760 51
+ 1 4687
= 10400 10569
spec 15 2760 1345
spec 10570 51 10571
s 2760
= 1 4691
= 4691 1
+ 2760 0
s 10576
= 4710 198
add0 2760
law 10579
refl 10577
law 10581
subst 10578 10576 2760 10580 10582
addS 2760 0
law 10584
subst 10575 10577 10573 10583 10585
refl 10568
law 10587
subst 10574 10568 10573 10586 10588
= 4653 198
refl 407
law 10591
subst 10590 70 2760 10485 10592
subst 10567 10573 10568 10589 10593
subst 10567 10568 10382 10572 10594
refl 10564
law 10596
subst 10566 407 10382 10595 10597
* 1 4653
= 10378 10599
= 10377 1
+ 2405 51
spec 10432 51 10433
s 2405
+ 1202 51
= 1 10605
= 10605 1
+ 2405 0
s 10608
+ 1202 0
s 10610
= 10611 198
add0 2405
law 10613
refl 10609
law 10615
subst 10612 10608 2405 10614 10616
addS 2405 0
law 10618
subst 10607 10609 10604 10617 10619
refl 10602
law 10621
subst 10606 10602 10604 10620 10622
= 10377 198
refl 412
law 10625
subst 10624 69 2405 2447 10626
subst 10601 10604 10602 10623 10627
subst 10601 10602 10381 10603 10628
refl 413
law 10630
subst 10600 412 10381 10629 10631
subst 10380 10564 10383 10598 10632
subst 10380 10383 10376 10563 10633
subst 10379 413 10376 10634 10631
+ 10375 51
+ 4687 1202
+ 10389 10637
+ 10638 51
= 10639 1
+ 51 10374
+ 10373 10641
+ 10389 221
+ 51 10398
= 10643 10644
* 17 9106
+ 10646 8
+ 10646 1
+ 5 10648
= 10647 10649
all 10650
spec 34 10373 1345
spec 10651 51 10652
spec 10645 10374 10653
+ 10374 51
+ 10373 10655
+ 10637 51
+ 10389 10657
= 10658 10398
= 10657 1
+ 2760 10381
+ 4687 221
= 10662 10414
spec 10406 51 10407
spec 10663 2405 10664
+ 2760 10602
+ 4687 10605
= 10667 10400
refl 10666
law 10669
subst 10668 10602 10381 10603 10670
+ 10637 1
+ 4687 1203
= 10672 10673
+ 4692 5
+ 10675 1
= 10676 10403
all 10677
spec 23 2760 1345
spec 10678 2405 10679
spec 10674 51 10680
subst 10660 10666 10661 10671 10681
subst 10660 10661 10641 10665 10682
refl 10656
law 10684
subst 10659 10655 10641 10683 10685
+ 10638 1
+ 10389 10672
= 10687 10688
+ 10646 5
+ 10690 1
= 10691 10647
all 10692
spec 23 10373 1345
spec 10693 10374 10694
spec 10689 51 10695
subst 10640 10656 10642 10686 10696
subst 10640 10642 10376 10654 10697
s 10375
= 1 10639
+ 10375 0
s 10701
+ 10638 0
s 10703
= 10704 198
add0 10375
law 10706
refl 10702
law 10708
subst 10705 10701 10375 10707 10709
addS 10375 0
law 10711
subst 10640 10702 10699 10710 10712
refl 10636
law 10714
subst 10700 10636 10699 10713 10715
= 10370 198
= 10369 1
* 1 2405
+ 10719 5
+ 1 10720
* 17 10721
* 5 1202
+ 10723 17
+ 5 10724
* 117 10725
= 10726 1
* 17 10720
+ 70 10728
* 117 10724
+ 153 10730
= 10731 1
+ 2760 10728
+ 4687 10730
= 10734 10400
= 10730 1
* 17 10719
+ 10737 69
* 117 10723
+ 10739 353
= 10740 1
+ 10373 69
+ 10389 353
= 10743 10398
refl 10742
law 10745
subst 10744 69 2405 2447 10746
+ 1 353
= 10740 10748
= 10739 1
* 17 2405
* 1 10751
* 5 9766
= 10753 59
= 9766 1
* 2405 17
spec 10499 17 10500
* 69 17
= 9772 2444
refl 10758
law 10760
subst 10759 69 2405 2447 10761
= 1 9772
* 353 1
* 117 70
= 10764 10765
spec 9332 5 9333
spec 10766 17 10767
subst 10763 10758 10751 10768 10761
subst 10755 10758 10756 10762 10769
subst 10755 10756 10372 10757 10770
refl 10752
law 10772
subst 10754 10751 10372 10771 10773
* 2760 2405
spec 10479 2405 10480
* 70 2405
* 153 1202
= 10778 9083
refl 10777
law 10780
subst 10779 70 2760 10485 10781
= 1 10778
spec 10462 2405 10490
subst 10783 10777 10737 10784 10781
subst 10750 10777 10775 10782 10785
subst 10750 10775 10752 10776 10786
subst 10750 10752 10373 10774 10787
refl 10738
law 10789
subst 10749 10737 10373 10788 10790
subst 10741 10742 10387 10747 10791
+ 10723 1
* 117 10793
+ 10739 243
= 10794 10795
spec 9301 10719 9302
spec 10796 5 10797
subst 10736 10738 10387 10792 10798
refl 10733
law 10800
subst 10735 10728 10387 10799 10801
+ 1 10730
= 10731 10803
refl 10729
law 10805
subst 10804 70 2760 10485 10806
subst 10732 10733 10393 10802 10807
spec 9301 1 9302
spec 8492 10720 10809
subst 10727 10729 10393 10808 10810
subst 10727 10393 10375 10409 10811
= 10369 243
= 10368 1
+ 10720 1
+ 10724 5
= 10816 1
+ 10719 13
+ 10723 8
+ 5 10793
= 10819 10820
* 17 9104
+ 10822 8
+ 10822 1
+ 5 10824
= 10823 10825
all 10826
spec 34 10719 1345
spec 10827 1 10828
spec 10821 5 10829
+ 10719 8
+ 10723 18
= 10832 10793
refl 10831
law 10834
subst 10833 8 13 8675 10835
+ 10724 1
+ 10723 25
= 10837 10838
+ 10822 5
+ 10840 1
= 10841 10823
all 10842
spec 23 10719 1345
spec 10843 5 10844
spec 10839 1 10845
subst 10817 10831 10818 10836 10846
subst 10817 10818 10721 10830 10847
= 10368 13
= 10367 1
* 5 10382
* 17 4688
= 10852 1
+ 5 10719
spec 5482 10719 5483
* 5 2760
+ 5156 10856
* 17 4687
+ 8479 10858
= 10859 1
+ 5 10856
+ 17 10858
= 10862 25
= 10858 1
* 64 17
spec 9402 17 9403
* 59 17
* 69 117
= 10868 2444
refl 10867
law 10870
subst 10869 59 64 3793 10871
= 1 10868
spec 84 17 10465
subst 10873 10867 10856 10874 10871
subst 10864 10867 10865 10872 10875
subst 10864 10865 10719 10866 10876
refl 10861
law 10878
subst 10863 10856 10719 10877 10879
+ 1 10858
= 10859 10881
refl 10857
law 10883
subst 10882 5156 5 3819 10884
subst 10860 10861 10854 10880 10885
spec 8508 2760 8509
subst 10853 10857 10854 10886 10887
subst 10853 10854 10720 10855 10888
= 10367 70
refl 408
law 10891
subst 10890 407 10382 10595 10892
subst 10850 10851 10720 10889 10893
refl 409
law 10895
subst 10849 408 10720 10894 10896
subst 10814 10815 10721 10848 10897
refl 410
law 10899
subst 10813 409 10721 10898 10900
subst 10718 10722 10375 10812 10901
refl 411
law 10903
subst 10717 410 10375 10902 10904
subst 10371 10699 10636 10716 10905
subst 10371 10636 10376 10698 10906
subst 10371 10376 413 10635 10907
gen 10908
gen 10909
gen 10910
mp 417 10366 10911
intro 10912
* 1238 5
* 1223 1
s 10915
= 10914 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 58 369
imp 10924 89
all 10925
spec 6553 198 1345
spec 225 1 1345
mp 225 10927 10928
imp 640 191
imp 6407 10930
spec 4510 17 4512
spec 10931 117 10932
+ 198 5
= 10934 17
spec 426 5 1345
+ 6 17
= 10937 1
+ 51 13
+ 173 5
= 1 10940
= 10940 1
+ 5580 5
= 10943 1
+ 51 18
= 10945 221
refl 5138
law 10947
subst 10946 8 13 8675 10948
spec 5594 1 5595
subst 10944 5138 10939 10949 10950
= 10940 13
refl 7
law 10953
subst 10952 6 4859 5652 10954
subst 10942 5137 10939 10951 10955
subst 10941 7 10939 10956 10954
+ 221 5
spec 5139 5 5142
= 10937 42
refl 10934
law 10961
subst 10960 198 221 4551 10962
subst 10938 10958 10939 10959 10963
subst 10938 10939 7 10957 10964
subst 10938 7 17 1345 10965
mp 10935 10936 10966
intro 10967
mp 428 10933 10968
mp 3908 10969 1345
mp 1120 10929 10970
* 1582 5
s 10289
= 10972 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
* 1238 1
* 1237 1237
* 1237 10982
s 10983
= 10981 10984
imp 10985 89
all 10986
= 221 1237
imp 10988 89
all 10989
imp 10990 89
spec 351 385 1345
= 221 573
imp 10993 89
all 10994
imp 10995 89
imp 234 10996
imp 3074 10997
spec 241 173 1345
spec 10998 369 10999
mp 3070 11000 8036
mp 2590 11001 1345
mp 10991 10992 11002
* 1621 5
s 10274
= 11004 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
* 566 1581
* 4165 11013
+ 11014 5
* 1582 11015
= 11016 10973
imp 11017 89
all 11018
imp 11019 89
* 288 1237
* 3162 11021
+ 11022 1
spec 11010 11023 1345
* 1238 11023
* 1223 11022
s 11026
= 11025 11027
spec 11018 11022 1345
= 11016 1
* 1238 11022
+ 11031 10981
* 1582 11014
+ 11033 10972
= 11034 1
+ 11031 10984
* 1581 1581
* 1581 11037
s 11038
+ 11033 11039
= 11040 1
* 518 11022
s 11042
+ 11031 11043
* 6600 11014
s 11045
+ 11033 11046
= 11047 1
+ 1238 518
* 11049 11022
s 11050
+ 1582 6600
* 11052 11014
s 11053
* 1 11014
s 11055
= 11054 11056
= 1 1567
= 1567 1
+ 288 173
* 11060 517
s 11061
+ 566 288
* 11063 524
s 11064
= 11065 1
+ 1237 518
s 11067
= 1 11052
+ 1582 1
+ 1581 1
s 11071
= 11070 11072
spec 11 1237 1345
spec 11073 518 11074
refl 11049
law 11076
subst 11069 11049 11068 11075 11077
= 11065 198
* 11063 1
+ 576 293
= 11080 11081
+ 568 5
* 11083 1
+ 7304 59
= 11084 11085
all 11086
spec 80 288 1345
spec 11087 173 11088
spec 11082 517 11089
refl 11062
law 11091
subst 11079 11061 11067 11090 11092
subst 11066 11068 11049 11078 11093
* 1 524
s 11095
= 1567 11096
+ 288 17
s 11098
= 1 11063
addS 288 17
law 11101
refl 11060
law 11103
subst 11100 11060 11099 11102 11104
= 568 198
+ 566 117
= 1 11107
refl 11098
law 11109
subst 11108 11098 132 1345 11110
refl 566
law 11112
subst 11106 132 11098 11111 11113
subst 8641 11099 11060 11105 11114
refl 1223
law 11116
subst 11097 566 11060 11115 11117
subst 11059 11062 11049 11094 11118
subst 11058 1223 11049 11119 11117
refl 11051
law 11121
subst 11057 11049 1223 11120 11122
+ 11031 11042
s 11124
+ 11033 11045
s 11126
= 11127 198
= 1 11053
* 11052 1
* 1582 1
* 6600 1
+ 11131 11132
= 11130 11133
+ 1621 5
* 11135 1
* 1621 1
+ 11137 59
= 11136 11138
all 11139
spec 80 1238 1345
spec 11140 518 11141
spec 11134 11022 11142
refl 11050
law 11144
subst 11129 11050 11124 11143 11145
refl 11125
law 11147
subst 11128 11124 11050 11146 11148
addS 11031 11042
law 11150
subst 11048 11125 11051 11149 11151
subst 11048 11051 11027 11123 11152
+ 11033 198
= 11040 11154
= 1 11045
= 11045 1
* 173 3162
* 517 11021
* 11158 11159
* 524 11013
* 1 11161
= 11162 11038
* 288 4165
= 1 11164
= 11164 1
* 288 3148
* 566 4156
= 11168 576
refl 11167
law 11170
subst 11169 3148 517 1345 11171
+ 10723 4687
+ 2405 11173
+ 5 11174
= 1 11168
= 11168 1
+ 5 2405
* 4835 11178
* 4837 9086
= 11180 1
+ 11178 11173
+ 9086 1
+ 17 1203
= 11183 11184
spec 5492 2405 5493
spec 11185 11173 11186
* 51 11178
* 117 11178
+ 11188 11189
* 51 9086
* 132 9086
+ 11191 11192
= 11193 1
+ 11178 11189
+ 9086 11192
= 11196 11183
= 11192 1
+ 4687 10723
spec 4695 10723 4696
* 117 2405
+ 153 11201
* 132 1202
+ 151 11203
= 11204 1
+ 4687 11201
+ 4692 11203
= 11207 4693
= 11203 1
* 5 353
* 17 1086
= 11211 70
refl 11210
law 11213
subst 11212 353 1202 9472 11214
* 4687 17
* 4692 1
* 17 2392
= 11217 11218
spec 10463 117 10464
spec 11219 17 11220
* 153 17
* 151 117
= 11223 2444
refl 11222
law 11225
subst 11224 153 4687 4699 11226
= 1 11223
* 151 1
* 132 70
= 11229 11230
spec 9782 5 9783
spec 11231 17 11232
subst 11228 11222 11201 11233 11226
subst 11209 11222 11216 11227 11234
subst 11209 11216 11210 11221 11235
subst 11209 11210 10723 11215 11236
refl 11206
law 11238
subst 11208 11201 10723 11237 11239
+ 1 11203
= 11204 11241
refl 11202
law 11243
subst 11242 153 4687 4699 11244
subst 11205 11206 11199 11240 11245
* 132 25
+ 151 2392
= 11247 11248
* 369 8
+ 2570 5718
= 11250 11251
all 11252
spec 74 117 1345
spec 11253 5 11254
spec 11249 2405 11255
subst 11198 11202 11199 11246 11256
subst 11198 11199 11173 11200 11257
refl 11195
law 11259
subst 11197 11189 11173 11258 11260
+ 1 11192
= 11193 11262
= 11191 1
* 51 2405
+ 4484 11265
+ 4495 9852
= 11267 1
+ 5 11265
+ 17 9852
= 11270 25
spec 56 2405 1345
refl 11269
law 11273
subst 11271 11265 2405 11272 11274
+ 1 9852
= 11267 11276
refl 11266
law 11278
subst 11277 4484 5 4851 11279
subst 11268 11269 11178 11275 11280
spec 9872 2405 9873
subst 11264 11266 11178 11281 11282
refl 11190
law 11284
subst 11263 11188 11178 11283 11285
subst 11194 11195 11182 11261 11286
spec 4858 11178 4865
subst 11181 11190 11182 11287 11288
subst 11181 11182 11175 11187 11289
* 4835 3148
* 4837 4156
= 11292 4856
= 4156 1
* 5580 5
* 4835 17
= 11296 1
+ 4484 69
+ 4495 353
= 11299 1
+ 5 69
+ 17 353
= 11302 25
refl 11301
law 11304
subst 11303 69 2405 2447 11305
= 11299 10748
refl 11298
law 11308
subst 11307 4484 5 4851 11309
subst 11300 11301 11178 11306 11310
= 9946 9949
spec 4863 17 4864
spec 11312 5 11313
subst 11297 11298 11178 11311 11314
= 4156 2760
= 288 1
spec 6203 51 6204
= 1 4870
= 4870 1
= 4878 198
add0 17
law 11322
refl 5639
law 11324
subst 11321 5638 17 11323 11325
addS 17 0
law 11327
subst 11320 5639 173 11326 11328
refl 5479
law 11330
subst 11319 5479 173 11329 11331
subst 11317 5479 5580 11318 11332
refl 3148
law 11334
subst 11316 173 5580 11333 11335
subst 11294 11295 11178 11315 11336
refl 11291
law 11338
subst 11293 3148 11178 11337 11339
* 1 4156
= 11168 11341
subst 11342 288 4835 4893 11171
subst 11177 11291 11179 11340 11343
subst 11177 11179 11175 11290 11344
subst 11176 11167 11175 11345 11171
* 5580 4832
+ 17 4692
* 4835 11348
= 11349 1
+ 2405 10723
+ 4832 11351
+ 1202 10822
+ 11348 11353
= 11354 1
+ 4687 11351
+ 5 11356
+ 4692 11353
+ 17 11358
= 11359 25
= 11358 1
+ 2405 11199
+ 4692 10822
+ 1202 11363
= 11364 1203
refl 11362
law 11366
subst 11365 11199 11173 11200 11367
+ 4692 1203
+ 1202 4693
= 11369 11370
+ 9215 8
+ 9215 1
+ 5 11373
= 11372 11374
all 11375
spec 34 4687 1345
spec 11376 2405 11377
spec 11371 10723 11378
subst 11361 11362 11174 11368 11379
refl 11357
law 11381
subst 11360 11356 11174 11380 11382
+ 11348 1
+ 17 4693
= 11384 11385
spec 5492 4687 5493
spec 11386 11351 11387
subst 11355 11357 11175 11383 11388
* 51 4832
* 17 4832
+ 11390 11391
* 51 11348
* 117 11348
+ 11393 11394
= 11395 1
+ 4832 11391
+ 11348 11394
= 11398 11384
= 11394 1
+ 69 10858
* 117 4692
+ 353 11402
= 11403 1
+ 2405 10858
+ 1202 11402
= 11406 1203
= 11402 1
* 2405 117
spec 10499 117 10500
* 353 132
= 11411 2713
refl 10868
law 11413
subst 11412 69 2405 2447 11414
= 1 11411
spec 10766 117 10767
subst 11416 10868 10858 11417 11414
subst 11408 10868 11409 11415 11418
subst 11408 11409 10723 11410 11419
refl 11405
law 11421
subst 11407 10858 10723 11420 11422
+ 1 11402
= 11403 11424
refl 11401
law 11426
subst 11425 69 2405 2447 11427
subst 11404 11405 11351 11423 11428
* 117 25
+ 353 243
= 11430 11431
spec 9301 5 9302
spec 11432 4687 11433
subst 11400 11401 11351 11429 11434
refl 11397
law 11436
subst 11399 11391 11351 11435 11437
+ 1 11394
= 11395 11439
= 11393 1
+ 4484 10535
* 51 4692
+ 4495 11443
= 11444 1
+ 5 10535
+ 17 11443
= 11447 25
spec 56 4687 1345
refl 11446
law 11450
subst 11448 10535 4687 11449 11451
+ 1 11443
= 11444 11453
refl 11442
law 11455
subst 11454 4484 5 4851 11456
subst 11445 11446 4832 11452 11457
spec 9872 4687 9873
subst 11441 11442 4832 11458 11459
refl 11392
law 11461
subst 11440 11390 4832 11460 11462
subst 11396 11397 11352 11438 11463
spec 11312 4832 11313
subst 11350 11392 11352 11464 11465
subst 11350 11352 11175 11389 11466
* 5580 3162
* 4835 4165
= 11469 9946
refl 11468
law 11471
subst 11470 3162 4832 4897 11472
* 1 4165
= 11164 11474
refl 11158
law 11476
subst 11475 173 5580 11333 11477
subst 11166 11468 11347 11473 11478
subst 11166 11347 11175 11467 11479
subst 11166 11175 11167 11346 11480
subst 11166 11167 1237 11172 11481
subst 11165 11158 1237 11482 11477
* 1581 1
= 11484 11038
= 1 11161
= 11161 1
* 517 288
* 11488 1237
* 524 566
* 11490 1581
* 1 1581
= 11491 11492
* 524 1
= 11494 11095
spec 66 517 1345
spec 11495 288 11496
refl 11489
law 11498
subst 11493 11488 1237 11497 11499
= 1 11491
* 11490 1
* 524 576
= 11502 11503
* 2943 1
* 695 59
= 11505 11506
all 11507
spec 86 517 1345
spec 11508 288 11509
spec 11504 1237 11510
subst 11501 11489 11159 11511 11499
subst 11487 11489 10982 11500 11512
refl 11159
law 11514
subst 11486 11159 10982 11513 11515
refl 10983
law 11517
subst 11485 10982 11159 11516 11518
subst 11163 1237 11158 11483 11519
* 4165 1
* 6600 11521
* 11164 11494
= 11522 11523
* 8118 59
* 695 1
* 573 11526
= 11525 11527
all 11528
* 3623 59
* 5850 70
= 11530 11531
all 11532
all 11533
spec 359 173 1345
spec 11534 517 11535
spec 11529 3162 11536
spec 11524 11021 11537
subst 11157 11160 10983 11520 11538
refl 11042
law 11540
subst 11156 11042 10983 11539 11541
refl 11036
law 11543
subst 11155 10983 11042 11542 11544
subst 11041 11044 11027 11153 11545
+ 11033 1
= 11034 11547
refl 11032
law 11549
subst 11548 10981 10984 1345 11550
subst 11035 11036 11027 11546 11551
+ 11014 1
* 1582 11553
+ 11033 11131
= 11554 11555
* 1621 8
+ 11004 11137
= 11557 11558
all 11559
spec 74 1238 1345
spec 11560 11022 11561
spec 11556 1 11562
subst 11030 11032 11027 11552 11563
mp 11028 11029 11564
intro 11565
mp 11020 11024 11566
intro 11567
mp 11012 1345 11568
intro 11569
gen 11570
mp 10987 11003 11571
intro 11572
dne 11573
mp 10980 1345 11574
intro 11575
gen 11576
mp 10926 10971 11577
intro 11578
dne 11579
mp 10923 1345 11580
intro 11581
gen 11582
mp 383 1345 11583
intro 11584
dne 11585
intro 11586
intro 11587
intro 11588
intro 11589
gen 11590
gen 11591
gen 11592
gen 11593
mp 406 10913 11594
intro 11595
* 1086 69
= 11597 1
* 117 83
* 117 69
* 132 11600
= 11601 1
* 117 9401
* 151 153
= 1 11604
spec 11231 70 11232
refl 355
law 11607
subst 11605 355 11603 11606 11608
= 11601 2392
= 11600 1
* 17 153
= 1 11612
= 11612 1
= 11612 70
refl 9401
law 11616
subst 11615 70 2760 10485 11617
subst 11614 10856 10719 10877 11618
subst 11613 9401 10719 11619 11617
* 17 64
= 11201 1
* 1 69
= 11210 59
refl 11623
law 11625
subst 11624 69 2405 2447 11626
* 2760 5
spec 10479 5 10480
* 70 5
= 11222 2760
refl 11630
law 11632
subst 11631 70 2760 10485 11633
= 1 11222
spec 10462 5 10490
subst 11635 11630 11621 11636 11633
subst 11622 11630 11628 11634 11637
subst 11622 11628 11623 11629 11638
subst 11622 11623 10719 11627 11639
= 11600 243
refl 83
law 11642
subst 11641 59 64 3793 11643
subst 11611 11621 10719 11640 11644
subst 11611 10719 9401 11620 11645
refl 11599
law 11647
subst 11610 83 9401 11646 11648
subst 11602 11603 355 11609 11649
spec 9781 59 9784
subst 11598 11599 355 11650 11651
gen 11652
gen 11653
gen 11654
gen 11655
mp 360 11596 11656
intro 11657
mp 234 3443 1345
* 17 980
s 11660
= 3151 11661
imp 11662 89
all 11663
imp 11664 89
s 59
* 6 11666
= 11667 346
spec 11663 11666 1345
s 64
* 198 11670
* 1 3605
s 11672
= 11671 11673
subst 1018 5 198 1345 4216
* 6 5
s 11676
* 1672 11677
= 11678 1
+ 3605 11672
+ 3605 11680
+ 3605 11681
+ 1 11682
+ 1 11683
+ 1 11684
+ 51 11685
+ 51 11686
* 198 4116
s 11688
* 6 860
s 11690
= 1 11691
= 11691 1
+ 11686 51
+ 344 345
+ 344 11695
+ 344 11696
+ 5 11697
+ 5 11698
+ 5 11699
+ 51 11700
+ 11701 51
= 11702 1
+ 11685 51
+ 51 11704
+ 11700 51
+ 51 11706
= 11707 221
= 11706 1
+ 51 11684
+ 1 11710
spec 9902 11684 9904
+ 11684 51
+ 1 11713
+ 11699 51
+ 5 11715
= 11716 8
= 11715 1
+ 51 11683
+ 1 11719
spec 9902 11683 9904
+ 11683 51
+ 1 11722
+ 11698 51
+ 5 11724
= 11725 8
= 11724 1
+ 51 11682
+ 1 11728
spec 9902 11682 9904
+ 11682 51
+ 1 11731
+ 11697 51
+ 5 11733
= 11734 8
= 11733 1
+ 51 11681
+ 3605 11737
+ 344 221
= 11739 5261
spec 5252 51 5253
spec 11740 11681 11741
+ 11681 51
+ 3605 11743
+ 11696 51
+ 344 11745
= 11746 866
= 11745 1
+ 51 11680
+ 3605 11749
spec 11740 11680 11741
+ 11680 51
+ 3605 11752
+ 11695 51
+ 344 11754
= 11755 866
= 11754 1
+ 51 11672
+ 3605 11758
spec 11740 11672 11741
+ 11672 51
+ 3605 11761
+ 345 51
+ 344 11763
= 11764 866
+ 345 1
+ 1 345
= 11766 11767
spec 15 11672 1345
spec 11768 51 11769
refl 11762
law 11771
subst 11765 11761 11758 11770 11772
+ 11695 1
+ 344 11766
= 11774 11775
+ 980 5
+ 11777 1
= 11778 5249
all 11779
spec 23 3605 1345
spec 11780 11672 11781
spec 11776 51 11782
subst 11757 11762 11759 11773 11783
subst 11757 11759 11749 11760 11784
refl 11753
law 11786
subst 11756 11752 11749 11785 11787
+ 11696 1
+ 344 11774
= 11789 11790
spec 11780 11680 11781
spec 11791 51 11792
subst 11748 11753 11750 11788 11793
subst 11748 11750 11737 11751 11794
refl 11744
law 11796
subst 11747 11743 11737 11795 11797
+ 11697 1
+ 344 11789
= 11799 11800
spec 11780 11681 11781
spec 11801 51 11802
subst 11736 11744 11738 11798 11803
subst 11736 11738 11728 11742 11804
refl 11732
law 11806
subst 11735 11731 11728 11805 11807
+ 11698 1
+ 5 11799
= 11809 11810
spec 22 11682 8426
spec 11811 51 11812
subst 11727 11732 11729 11808 11813
subst 11727 11729 11719 11730 11814
refl 11723
law 11816
subst 11726 11722 11719 11815 11817
+ 11699 1
+ 5 11809
= 11819 11820
spec 22 11683 8426
spec 11821 51 11822
subst 11718 11723 11720 11818 11823
subst 11718 11720 11710 11721 11824
refl 11714
law 11826
subst 11717 11713 11710 11825 11827
+ 11700 1
+ 5 11819
= 11829 11830
spec 22 11684 8426
spec 11831 51 11832
subst 11709 11714 11711 11828 11833
subst 11709 11711 11686 11712 11834
refl 11705
law 11836
subst 11708 11704 11686 11835 11837
+ 11701 1
+ 51 11829
= 11839 11840
spec 5140 11685 5141
spec 11841 51 11842
subst 11703 11705 11687 11838 11843
s 11686
= 1 11702
+ 11686 0
s 11847
+ 11701 0
s 11849
= 11850 198
add0 11686
law 11852
refl 11848
law 11854
subst 11851 11847 11686 11853 11855
addS 11686 0
law 11857
subst 11703 11848 11845 11856 11858
refl 11694
law 11860
subst 11846 11694 11845 11859 11861
= 11691 198
= 11690 1
* 221 5131
+ 5 344
+ 5 11866
+ 51 11867
* 4859 11868
= 11869 1
+ 1 11681
+ 5131 11871
+ 5 11696
+ 11868 11873
= 11874 1
+ 5130 11871
+ 51 11876
+ 11867 11873
+ 51 11878
= 11879 221
= 11878 1
+ 5129 11871
+ 1 11882
+ 11866 11873
+ 5 11884
= 11885 8
= 11884 1
+ 3605 11871
+ 1 11888
+ 344 11873
+ 5 11890
= 11891 8
spec 5248 11681 5254
refl 11889
law 11894
subst 11892 11888 11683 11893 11895
+ 11866 1
= 11897 5247
spec 22 3605 8426
spec 11898 11871 11899
subst 11887 11889 11684 11896 11900
refl 11883
law 11902
subst 11886 11882 11684 11901 11903
+ 11867 1
+ 5 11897
= 11905 11906
spec 22 5129 8426
spec 11907 11871 11908
subst 11881 11883 11685 11904 11909
refl 11877
law 11911
subst 11880 11876 11685 11910 11912
+ 11868 1
+ 51 11905
= 11914 11915
spec 5140 5130 5141
spec 11916 11871 11917
subst 11875 11877 11686 11913 11918
* 51 5131
* 1 5131
+ 11920 11921
* 51 11868
* 5 11868
+ 11923 11924
= 11925 1
+ 5131 11921
+ 11868 11924
= 11928 11914
= 11924 1
* 1 5130
+ 52 11931
* 5 11867
+ 5156 11933
= 11934 1
+ 1 11931
+ 5 11933
= 11937 8
= 11933 1
* 1 5129
+ 3605 11940
* 5 11866
+ 344 11942
= 11943 866
* 5 8
+ 344 59
= 11945 11946
spec 73 1 5167
spec 11947 3605 11948
refl 11941
law 11950
subst 11944 11940 11680 11949 11951
spec 11947 5129 11948
subst 11939 11941 11681 11952 11953
refl 11936
law 11955
subst 11938 11931 11681 11954 11956
+ 1 11933
= 11934 11958
refl 11932
law 11960
subst 11959 52 1 5160 11961
subst 11935 11936 11871 11957 11962
spec 5166 5130 5168
subst 11930 11932 11871 11963 11964
refl 11927
law 11966
subst 11929 11921 11871 11965 11967
+ 1 11924
= 11925 11969
= 11923 1
* 51 5130
+ 850 11972
* 51 11867
+ 850 11974
= 11975 1
+ 51 11972
+ 51 11974
= 11978 221
= 11974 1
* 51 5129
+ 55 11981
* 51 11866
+ 4484 11983
= 11984 1
+ 1 11981
+ 5 11983
= 11987 8
= 11983 1
* 51 3605
+ 55 11990
* 51 344
+ 4484 11992
= 11993 1
+ 1 11990
+ 5 11992
= 11996 8
spec 56 3605 1345
refl 11995
law 11999
subst 11997 11990 3605 11998 12000
+ 1 11992
= 11993 12002
refl 11991
law 12004
subst 12003 55 1 4544 12005
subst 11994 11995 5129 12001 12006
spec 5197 1 5198
spec 5196 3605 12008
subst 11989 11991 5129 12007 12009
refl 11986
law 12011
subst 11988 11981 5129 12010 12012
+ 1 11983
= 11984 12014
refl 11982
law 12016
subst 12015 55 1 4544 12017
subst 11985 11986 5130 12013 12018
spec 5196 5129 12008
subst 11980 11982 5130 12019 12020
refl 11977
law 12022
subst 11979 11972 5130 12021 12023
+ 1 11974
= 11975 12025
refl 11973
law 12027
subst 12026 850 51 5188 12028
subst 11976 11977 5131 12024 12029
spec 5193 5130 5199
subst 11971 11973 5131 12030 12031
refl 11922
law 12033
subst 11970 11920 5131 12032 12034
subst 11926 11927 11872 11968 12035
spec 4862 5131 5206
subst 11870 11922 11872 12036 12037
subst 11870 11872 11686 11919 12038
* 221 4116
* 4859 860
= 12041 4860
refl 12040
law 12043
subst 12042 4116 5131 5222 12044
* 1 860
= 11690 12046
refl 11688
law 12048
subst 12047 198 221 4551 12049
subst 11864 12040 11865 12045 12050
subst 11864 11865 11686 12039 12051
refl 11689
law 12053
subst 11863 11688 11686 12052 12054
subst 11693 11845 11694 11862 12055
subst 11693 11694 11687 11844 12056
subst 11692 11689 11687 12057 12054
+ 51 221
+ 51 5129
* 12059 12060
+ 51 4859
+ 51 11866
* 12062 12063
= 12064 1
+ 1 11871
+ 51 12066
+ 12060 12067
+ 5 11873
+ 51 12069
+ 12063 12070
= 12071 1
+ 5129 12067
+ 51 12073
+ 11866 12070
+ 51 12075
= 12076 221
= 12075 1
+ 3605 12067
+ 1 12079
+ 344 12070
+ 5 12081
= 12082 8
= 12081 1
+ 3605 12066
+ 51 12085
+ 344 12069
+ 51 12087
= 12088 221
= 12087 1
spec 5248 11871 5254
subst 12090 11889 11684 11896 12091
refl 12086
law 12093
subst 12089 12085 11684 12092 12094
spec 11740 12066 11741
subst 12084 12086 11710 12095 12096
refl 12080
law 12098
subst 12083 12079 11710 12097 12099
spec 11898 12067 11899
subst 12078 12080 11711 12100 12101
subst 12078 11711 11686 11712 12102
refl 12074
law 12104
subst 12077 12073 11686 12103 12105
+ 12063 1
+ 51 11897
= 12107 12108
spec 5140 5129 5141
spec 12109 12067 12110
subst 12072 12074 11687 12106 12111
* 51 12060
* 221 12060
+ 12113 12114
* 51 12063
* 4859 12063
+ 12116 12117
= 12118 1
+ 12060 12114
+ 12063 12117
= 12121 12107
= 12117 1
+ 1 11680
+ 12060 12124
+ 5 11695
+ 12063 12126
= 12127 1
+ 5129 12124
+ 51 12129
+ 11866 12126
+ 51 12131
= 12132 221
= 12131 1
+ 3605 12124
+ 1 12135
+ 344 12126
+ 5 12137
= 12138 8
spec 5248 11680 5254
refl 12136
law 12141
subst 12139 12135 11871 12140 12142
spec 11898 12124 11899
subst 12134 12136 12066 12143 12144
refl 12130
law 12146
subst 12133 12129 12066 12145 12147
spec 12109 12124 12110
subst 12128 12130 12067 12148 12149
* 1 12060
+ 12113 12151
* 5 12063
+ 12116 12153
= 12154 1
+ 12060 12151
+ 12063 12153
= 12157 12107
= 12153 1
+ 52 11940
+ 5156 11942
= 12161 1
+ 1 11940
+ 5 11942
= 12164 8
refl 12163
law 12166
subst 12165 11940 11680 11949 12167
+ 1 11942
= 12161 12169
refl 12160
law 12171
subst 12170 52 1 5160 12172
subst 12162 12163 12124 12168 12173
spec 5166 5129 5168
subst 12159 12160 12124 12174 12175
refl 12156
law 12177
subst 12158 12151 12124 12176 12178
+ 1 12153
= 12154 12180
= 12116 1
+ 850 11981
+ 850 11983
= 12184 1
+ 51 11981
+ 51 11983
= 12187 221
refl 12186
law 12189
subst 12188 11981 5129 12010 12190
= 12184 12014
refl 12183
law 12193
subst 12192 850 51 5188 12194
subst 12185 12186 12060 12191 12195
spec 5193 5129 5199
subst 12182 12183 12060 12196 12197
refl 12152
law 12199
subst 12181 12113 12060 12198 12200
subst 12155 12156 12125 12179 12201
spec 4862 12060 5206
subst 12123 12152 12125 12202 12203
subst 12123 12125 12067 12150 12204
refl 12120
law 12206
subst 12122 12114 12067 12205 12207
+ 1 12117
= 12118 12209
refl 12115
law 12211
subst 12210 12113 12060 12198 12212
subst 12119 12120 12068 12208 12213
* 12062 1
+ 55 4860
= 12215 12216
spec 4863 221 4864
spec 12217 12060 12218
subst 12065 12115 12068 12214 12219
subst 12065 12068 11687 12112 12220
* 198 1
s 12222
* 12059 12223
* 12062 11677
= 12225 12215
= 11677 1
+ 5129 51
+ 11866 51
= 12229 1
+ 1 5224
spec 9902 3605 9904
+ 1 5269
+ 5 5271
= 12234 8
refl 12233
law 12236
subst 12235 5269 5224 5270 12237
spec 11898 51 11899
subst 12230 12233 12231 12238 12239
subst 12230 12231 12060 12232 12240
s 5129
= 1 12229
+ 5129 0
s 12244
+ 11866 0
s 12246
= 12247 198
add0 5129
law 12249
refl 12245
law 12251
subst 12248 12244 5129 12250 12252
addS 5129 0
law 12254
subst 12230 12245 12242 12253 12255
refl 12228
law 12257
subst 12243 12228 12242 12256 12258
= 11677 198
= 11676 1
* 221 1
* 4859 5
= 12263 1
+ 55 3605
+ 4484 344
= 12266 5158
refl 12265
law 12268
subst 12267 55 1 4544 12269
spec 4862 1 5206
subst 12264 12265 5129 12270 12271
= 11676 64
refl 12222
law 12274
subst 12273 198 221 4551 12275
subst 12261 12262 5129 12272 12276
refl 12223
law 12278
subst 12260 12222 5129 12277 12279
subst 12227 12242 12228 12259 12280
subst 12227 12228 12060 12241 12281
refl 12224
law 12283
subst 12226 12223 12060 12282 12284
* 1 11677
= 11678 12286
s 198
= 1672 1
+ 221 51
+ 4859 51
= 12291 1
+ 51 4522
+ 51 4525
= 12294 221
refl 12293
law 12296
subst 12295 4522 221 4524 12297
spec 5139 51 5142
subst 12292 12293 12059 12298 12299
s 221
= 1 12291
+ 221 0
s 12303
+ 4859 0
s 12305
= 12306 198
add0 221
law 12308
refl 12304
law 12310
subst 12307 12303 221 12309 12311
addS 221 0
law 12313
subst 12292 12304 12301 12312 12314
refl 12290
law 12316
subst 12302 12290 12301 12315 12317
= 1672 198
refl 12288
law 12320
subst 12319 198 221 4551 12321
subst 12289 12301 12290 12318 12322
subst 12289 12290 12059 12300 12323
* 12288 12223
refl 12325
law 12326
subst 12287 12288 12059 12324 12327
subst 11679 12224 12061 12285 12328
subst 11679 12061 11687 12221 12329
subst 11679 11687 11689 12058 12330
subst 11674 198 5 11675 12331
mp 11668 11669 12332
intro 12333
mp 11665 1345 12334
intro 12335
gen 12336
mp 201 11659 12337
intro 12338
dne 12339
intro 12340
gen 12341
mp 352 11658 12342
intro 12343
spec 203 1 1345
spec 2783 1 2784
mp 234 12346 1345
subst 822 1 0 1345 3040
mp 2695 12347 12348
intro 12349
mp 197 12345 12350
intro 12351
gen 12352
mp 343 12344 12353
intro 12354
imp 321 89
all 12356
= 7106 17
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 621 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
* 198 5
spec 305 12368 1345
spec 12367 17 12369
imp 629 89
all 12371
imp 12372 89
spec 12371 1 1345
imp 7113 629
* 386 1
+ 12376 5
= 12377 517
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 6060 12382
imp 12383 89
imp 12384 6455
all 12385
= 314 524
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 312 12391
imp 12392 89
= 524 323
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 312 12398
imp 12399 89
imp 12393 12400
all 12401
all 12402
spec 334 117 1345
spec 12403 17 12404
spec 12386 5 12405
spec 12375 1 12406
mp 321 12407 1345
mp 330 12374 12408
intro 12409
mp 12373 1345 12410
intro 12411
gen 12412
mp 12357 12370 12413
intro 12414
dne 12415
gen 12416
gen 12417
gen 12418
mp 341 12355 12419
intro 12420
mp 320 1345 7252
intro 12422
dne 12423
mp 312 1345 12424
mp 318 1345 1345
intro 12426
intro 12427
mp 320 1345 12428
intro 12429
dne 12430
spec 469 1 1345
= 1 7265
subst 12433 314 132 1345 7273
subst 3127 314 323 7274 12434
mp 324 12432 12435
intro 12436
mp 471 1345 12437
intro 12438
gen 12439
mp 317 12431 12440
intro 12441
dne 12442
mp 327 12425 12443
intro 12444
intro 12445
gen 12446
gen 12447
gen 12448
gen 12449
mp 335 12421 12450
intro 12451
= 294 173
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 292 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 304 12462
all 12463
= 7 173
imp 12465 89
all 12466
imp 12467 89
+ 3151 5
= 12469 0
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
ind 304
+ 58 0
= 12481 0
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 225 12486
imp 12487 89
spec 12477 0 1345
mp 225 1345 10928
* 198 0
+ 12491 0
= 12492 0
spec 12483 0 1345
* 6 0
+ 12495 0
= 12496 1
mul0 198
law 12498
add0 12491
law 12500
subst 12497 12491 0 12499 12501
mp 12493 12494 12502
intro 12503
mp 12485 12490 12504
intro 12505
mp 12488 12489 12506
intro 12507
mp 12479 12480 12508
+ 576 5
= 12510 288
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 10054 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
mp 298 1345 1345
intro 12521
intro 12522
mp 300 1345 12523
intro 12524
dne 12525
+ 7304 5
= 12527 566
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 10140 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
= 6 288
imp 12538 89
= 4959 566
imp 12540 89
all 12541
imp 12542 89
+ 576 173
= 12544 288
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 12543 12549
imp 12550 89
spec 12535 6 1345
imp 5635 89
imp 12553 5054
imp 3290 12554
spec 215 6 1345
spec 12555 288 12556
mp 6423 12557 1345
mp 12539 12558 1345
mp 12543 1345 12559
+ 293 6
= 12561 173
spec 12546 1 1345
+ 573 173
= 12564 1
s 294
s 7295
= 12567 198
refl 12566
law 12569
subst 12568 294 17 1345 12570
addS 293 5
law 12572
subst 12565 12566 173 12571 12573
mp 12562 12563 12574
intro 12575
mp 12548 12560 12576
intro 12577
mp 12551 12552 12578
intro 12579
mp 12537 1345 12580
intro 12581
+ 576 0
= 12583 288
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 3074 12588
imp 12589 89
spec 12535 0 1345
spec 225 117 1345
mp 3074 1345 12592
* 288 198
+ 12594 0
= 12595 173
spec 12585 198 1345
+ 7720 0
= 12598 1
+ 293 288
= 7566 1
+ 64 1
+ 64 173
= 12602 12603
= 1 566
= 1 173
refl 6
law 12607
subst 12606 6 288 1345 12608
refl 288
law 12610
subst 12605 288 6 12609 12611
+ 58 6
refl 12613
law 12614
subst 12604 6 288 12612 12615
subst 12601 12561 173 12574 12616
mulS 288 1
law 12618
add0 12594
law 12620
subst 12599 12594 12600 12619 12621
subst 12599 12600 173 12617 12622
mp 12596 12597 12623
intro 12624
mp 12587 12593 12625
intro 12626
mp 12590 12591 12627
intro 12628
mp 12537 1345 12629
intro 12630
mp 12539 12582 12631
intro 12632
dne 12633
mp 12537 1345 12634
intro 12635
gen 12636
mp 297 12526 12637
intro 12638
dne 12639
intro 12640
mp 300 1345 7456
intro 12642
dne 12643
mp 292 12641 12644
mp 12520 1345 12645
intro 12646
gen 12647
mp 303 1345 12648
intro 12649
dne 12650
intro 12651
gen 12652
mp 12464 12509 12653
gen 12654
mp 306 12452 12655
intro 12656
imp 5059 273
imp 234 12658
all 12659
imp 12660 277
imp 12661 89
imp 12662 89
imp 234 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 285 12668
all 12669
= 8 0
imp 12671 89
all 12672
imp 12673 89
imp 12674 273
imp 234 12675
all 12676
imp 12677 205
imp 12678 89
imp 12679 89
imp 234 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
ind 285
= 59 173
imp 12687 89
all 12688
imp 12689 89
imp 12674 12690
imp 234 12691
all 12692
imp 107 89
imp 12693 12694
imp 12695 89
imp 12696 89
imp 225 12697
imp 12698 89
spec 12683 198 1345
= 221 0
imp 12701 89
all 12702
imp 12703 89
spec 186 0 1345
spec 2794 1 2795
spec 2793 0 12706
mp 234 12707 1345
mp 12674 12708 1345
mp 12704 12705 12709
intro 12710
dne 12711
intro 12712
intro 12713
gen 12714
mp 12693 1345 12715
mp 107 12716 7088
intro 12717
mp 12696 12490 12718
intro 12719
mp 12699 12700 12720
intro 12721
mp 12685 12686 12722
= 8 566
imp 12724 89
all 12725
imp 12726 89
imp 12727 273
imp 234 12728
all 12729
imp 12730 3935
imp 12731 89
imp 12732 89
imp 234 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
* 5 173
= 221 12739
imp 12740 89
all 12741
imp 12742 89
* 17 288
= 59 12744
imp 12745 89
all 12746
imp 12747 89
imp 5059 12748
imp 234 12749
all 12750
= 118 12739
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12751 12756
imp 12757 89
imp 12758 89
imp 12743 12759
imp 12760 89
spec 12736 5216 1345
spec 241 1 1345
spec 240 6 12763
mp 234 12764 1345
spec 225 5 1345
mp 2789 12765 12766
mp 12743 1345 12767
imp 12606 89
= 70 153
imp 12770 89
all 12771
imp 12772 89
imp 1065 12773
spec 254 1 1345
spec 253 5 12775
spec 12774 173 12776
imp 368 421
imp 234 12778
spec 12779 1 1345
mp 234 12780 1345
spec 256 17 5410
spec 214 173 4229
mp 5059 12783 1345
mp 12769 12784 1345
mp 292 12782 12785
mp 269 12781 12786
mp 273 12777 12787
mp 12748 1345 12788
intro 12789
= 64 12739
spec 12746 5 1345
= 2760 12744
subst 822 1 173 1345 3040
* 1 288
= 293 12795
spec 66 173 1345
spec 12796 5 12797
subst 12793 173 1 12794 12798
mp 12791 12792 12799
intro 12800
mp 12748 1345 12801
intro 12802
mp 12769 12790 12803
intro 12804
dne 12805
intro 12806
intro 12807
gen 12808
mp 12751 1345 12809
= 8 12739
imp 12811 89
all 12812
imp 12813 89
spec 1844 5216 1858
mp 126 12815 1345
spec 264 1 1345
spec 263 6 12817
mp 2789 12818 12766
mp 12814 12816 12819
mp 12755 12810 12820
intro 12821
mp 12758 12768 12822
intro 12823
mp 12761 12762 12824
intro 12825
intro 12826
mp 126 1345 1345
intro 12828
intro 12829
mp 278 1345 12830
intro 12831
dne 12832
mp 126 12827 12833
intro 12834
mp 276 1345 1345
intro 12836
intro 12837
mp 278 1345 12838
intro 12839
dne 12840
mp 276 12835 12841
intro 12842
mp 279 1345 1345
intro 12844
intro 12845
mp 281 1345 12846
intro 12847
dne 12848
mp 279 12843 12849
intro 12850
mp 281 1345 6385
intro 12852
dne 12853
mp 234 12851 12854
intro 12855
mp 282 12856 1345
mp 12738 1345 12857
intro 12858
gen 12859
mp 284 1345 12860
intro 12861
dne 12862
intro 12863
gen 12864
mp 12670 12723 12865
gen 12866
mp 287 12657 12867
intro 12868
+ 8479 1
= 12870 69
imp 12871 89
all 12872
imp 12873 89
= 25 8479
imp 12875 89
all 12876
imp 12877 89
= 118 9288
imp 12879 89
all 12880
imp 12881 89
+ 9288 1
= 12883 5
imp 12884 89
all 12885
imp 12886 89
imp 12887 126
imp 12882 12888
spec 7958 5156 7959
spec 12889 59 12890
= 5 5156
spec 7816 5156 7817
= 1 8479
refl 5156
law 12895
subst 12894 5156 5 3819 12896
mp 12892 12893 12897
mp 12878 12891 12898
= 12883 153
imp 12900 89
all 12901
imp 12902 89
imp 234 12903
imp 4001 12904
= 152 1096
imp 12906 89
all 12907
imp 12908 89
imp 113 12909
imp 4005 12910
all 12911
spec 3929 5 3930
spec 12912 51 12913
spec 12905 1 12914
mp 3904 12915 3941
mp 234 12916 1345
mp 12874 12899 12917
intro 12918
gen 12919
gen 12920
mp 265 12869 12921
intro 12922
+ 5479 1
= 12924 4525
imp 12925 89
all 12926
imp 12927 89
= 9168 18
imp 12929 89
all 12930
imp 12931 89
imp 12932 1842
all 12933
spec 171 5 1345
spec 12934 1 12935
spec 169 51 12936
= 174 4525
imp 12938 89
all 12939
imp 12940 89
= 12924 173
imp 12942 89
all 12943
imp 12944 89
+ 4870 1
= 12946 288
imp 12947 89
all 12948
imp 12949 89
= 12946 5
imp 12951 89
all 12952
imp 12953 89
imp 3290 12954
imp 12950 12955
+ 4874 1
= 12957 17
imp 12958 89
all 12959
imp 12960 89
= 12957 5
imp 12962 89
all 12963
imp 12964 89
imp 113 12965
imp 12961 12966
all 12967
spec 130 4525 1345
spec 12968 6 12969
spec 12956 4522 12970
= 4525 6
imp 5637 12954
spec 115 4525 1345
spec 12973 6 12974
subst 12606 6 4859 5652 12608
subst 5637 4859 6 12976 5484
mp 12972 12975 12977
mp 12945 12971 12978
= 7 4525
imp 12980 89
all 12981
imp 12982 89
spec 3725 4522 3730
mp 178 12984 1345
= 198 4522
spec 4517 4522 4518
subst 4526 4522 221 4524 4541
subst 4516 221 4522 12988 4551
mp 12986 12987 12989
mp 12983 12985 12990
mp 12941 12979 12991
mp 12928 12937 12992
intro 12993
gen 12994
gen 12995
mp 258 12923 12996
intro 12997
= 2392 353
imp 12999 89
all 13000
imp 13001 89
* 117 64
= 13003 69
spec 13000 64 1345
* 132 2405
= 13006 1
* 243 5
* 1096 17
= 13009 2760
refl 13008
law 13011
subst 13010 243 17 1345 13012
= 1 13009
spec 9782 1 9783
spec 9331 5 13015
subst 13014 13008 13003 13016 13012
subst 13007 13008 69 13013 13017
mp 13004 13005 13018
intro 13019
mp 13002 1345 13020
intro 13021
gen 13022
mp 246 1345 13023
intro 13024
dne 13025
intro 13026
gen 13027
gen 13028
gen 13029
mp 255 12998 13030
intro 13031
+ 850 1
= 13033 69
imp 13034 89
all 13035
imp 13036 89
= 13033 5
imp 13038 89
all 13039
imp 13040 89
imp 13041 234
imp 854 13042
spec 2794 850 2795
spec 13043 59 13044
= 51 850
imp 3777 234
spec 115 51 1345
spec 13047 850 13048
mp 13046 13049 5325
mp 854 13045 13050
= 13033 153
imp 13052 89
all 13053
imp 13054 89
imp 234 13055
imp 498 13056
= 8016 1096
imp 13058 89
all 13059
imp 13060 89
imp 113 13061
imp 364 13062
all 13063
spec 8031 5 8032
spec 13064 51 13065
spec 13057 1 13066
mp 230 13067 1345
mp 234 13068 1345
mp 13037 13051 13069
intro 13070
intro 13071
gen 13072
gen 13073
mp 242 13032 13074
intro 13075
gen 2802
mp 226 13076 13077
intro 13078
spec 3728 1 3729
spec 4509 5 13080
spec 6841 1 6842
mp 113 13082 1345
mp 192 13083 1345
mp 191 13081 13084
mp 209 13085 1345
mp 4422 4423 13086
intro 13087
dne 13088
intro 13089
intro 13090
gen 13091
gen 13092
mp 220 13079 13093
intro 13094
mp 197 12345 1345
spec 910 1 1345
+ 566 5
= 13098 1
= 1 138
refl 140
law 13101
subst 13100 140 17 1345 13102
subst 2206 17 140 13103 2297
= 13098 133
+ 51 6202
+ 117 198
+ 132 6
= 1 13108
= 13108 1
+ 117 221
+ 132 4859
= 13112 1
+ 51 118
+ 51 5998
= 13115 221
spec 4871 1 4872
refl 13114
law 13118
subst 13116 118 6202 13117 13119
+ 132 221
+ 51 133
= 13121 13122
spec 8870 51 8871
spec 13123 1 13124
subst 13113 13114 13106 13120 13125
= 13108 133
refl 13107
law 13128
subst 13127 198 221 4551 13129
subst 13110 13111 13106 13126 13130
subst 13109 13107 13106 13131 13129
+ 4835 1
+ 4837 5
= 13134 1
+ 4837 1
= 13136 13122
spec 5140 117 5141
spec 13137 1 13138
subst 13135 13114 13106 13120 13139
= 13098 13
refl 670
law 13142
subst 13141 288 4835 4893 13143
subst 13099 13133 13106 13140 13144
subst 13099 13106 13107 13132 13145
subst 13105 198 5 11675 13146
subst 13099 140 17 13104 13147
mp 3650 13097 13148
intro 13149
mp 912 1345 13150
intro 13151
gen 13152
mp 201 13096 13153
intro 13154
dne 13155
mp 3653 1345 13156
intro 13157
= 117 118
= 1 4877
refl 5638
law 13161
subst 13160 5638 17 11323 13162
subst 13159 0 1 12348 13163
subst 2231 25 5 1345 13164
mp 37 1345 13165
intro 13166
dne 13167
mp 3653 1345 13168
intro 13169
mp 197 13158 13170
intro 13171
dne 13172
mp 3653 1345 13173
intro 13174
gen 13175
mp 112 1345 13176
intro 13177
dne 13178
intro 13179
intro 13180
gen 13181
gen 13182
mp 216 13095 13183
intro 13184
= 8 173
imp 13186 89
all 13187
imp 13188 89
imp 777 13189
all 13190
imp 211 13191
all 13192
imp 102 89
imp 13194 12674
all 13195
ind 211
mp 102 1345 2801
intro 13198
dne 13199
intro 13200
gen 13201
mp 13196 13197 13202
= 25 288
imp 13204 89
all 13205
imp 13206 89
spec 179 17 3479
spec 3936 1 1345
imp 640 3097
spec 180 17 1345
spec 13210 1 13211
mp 126 13212 1345
subst 1754 198 5 11675 13213
mp 3653 1345 13214
intro 13215
mp 277 13209 13216
mp 269 13208 13217
subst 12727 198 5 11675 13218
mp 13207 1345 13219
intro 13220
gen 13221
mp 201 13096 13222
intro 13223
dne 13224
mp 13189 1345 13225
intro 13226
spec 102 6 1345
subst 5059 0 1 12348 13228
mp 13189 1345 13229
intro 13230
mp 197 13227 13231
intro 13232
dne 13233
intro 13234
gen 13235
intro 13236
gen 13237
mp 13193 13203 13238
mp 212 13185 13239
intro 13240
= 198 0
imp 13242 89
= 6 198
imp 13244 89
all 13245
imp 13246 89
imp 13243 13247
imp 203 13248
all 13249
= 0 0
imp 13251 89
= 0 198
imp 13253 89
all 13254
imp 13255 89
imp 13252 13256
ind 203
mp 13251 1345 2704
intro 13259
dne 13260
intro 13261
mp 13257 13258 13262
= 198 198
spec 13245 1 1345
refl 198
law 13266
mp 13264 13265 13267
intro 13268
intro 13269
intro 13270
gen 13271
mp 13250 13263 13272
mp 204 13241 13273
intro 13274
mp 191 13081 1345
spec 115 1 1345
spec 114 5 13277
subst 1018 5 1 1345 4216
mp 822 13278 13279
mp 209 13276 13280
mp 4422 4423 13281
intro 13282
intro 13283
gen 13284
gen 13285
mp 195 13275 13286
intro 13287
nz 1
law 13289
+ 5 198
= 13291 4529
+ 1 6
= 13293 2723
= 6 0
imp 13294 13295
+ 1 173
= 13297 13
= 173 5
imp 13298 13299
all 13300
spec 46 198 1345
spec 13301 0 13302
spec 13296 5 13303
+ 17 6
= 13305 1
= 1 5638
refl 4529
law 13308
subst 13307 4529 5 5642 13309
subst 10942 5 4529 13310 1345
+ 17 4859
= 13312 1
spec 5470 1 5476
subst 13313 5138 10939 10949 13314
= 13305 25
refl 13291
law 13317
subst 13316 198 221 4551 13318
subst 13306 9901 10939 13315 13319
subst 13306 10939 7 10957 13320
subst 13306 7 4529 13311 13321
mp 13292 13304 13322
mp 13242 13290 13323
mp 89 1345 13324
intro 13325
gen 13326
mp 184 1345 13327
intro 13328
dne 13329
intro 13330
gen 13331
mp 187 13288 13332
intro 13333
spec 3133 1 1345
+ 288 5
= 13336 198
= 1 140
refl 25
law 13339
subst 13338 25 5 1345 13340
subst 1018 5 25 13341 4216
= 13336 1
+ 51 42
s 25
s 140
= 1 13346
= 13346 1
+ 42 51
+ 5 117
+ 13350 51
= 13351 1
+ 1 5580
spec 9902 17 9904
+ 1 5479
+ 5 4870
= 13356 8
refl 13355
law 13358
subst 13357 5479 5580 11318 13359
+ 13350 1
= 13361 5472
spec 22 17 8426
spec 13362 51 13363
subst 13352 13355 13353 13360 13364
subst 13352 13353 13344 13354 13365
s 42
= 1 13351
+ 42 0
s 13369
+ 13350 0
s 13371
= 13372 198
add0 42
law 13374
refl 13370
law 13376
subst 13373 13369 42 13375 13377
addS 42 0
law 13379
subst 13352 13370 13367 13378 13380
refl 13349
law 13382
subst 13368 13349 13367 13381 13383
= 13346 198
spec 6203 1 6204
refl 13345
law 13387
subst 13385 25 42 13386 13388
subst 13348 13367 13349 13384 13389
subst 13348 13349 13344 13366 13390
subst 13347 13345 13344 13391 13388
+ 4835 5
= 13393 1
+ 51 140
= 13395 221
refl 5469
law 13397
subst 13396 25 42 13386 13398
= 13133 13114
spec 5140 17 5141
spec 13400 1 13401
subst 13394 5469 13344 13399 13402
= 13336 13
refl 174
law 13405
subst 13404 173 5580 11333 13406
subst 13343 5593 13344 13403 13407
subst 13343 13344 13345 13392 13408
subst 13337 25 5 13342 13409
mp 175 13335 13410
intro 13411
mp 3135 1345 13412
intro 13413
gen 13414
mp 112 1345 13415
intro 13416
dne 13417
intro 13418
gen 13419
gen 13420
mp 181 13334 13421
intro 13422
spec 135 1 1345
+ 118 5
= 13425 18
= 9168 118
= 5998 117
imp 13427 13428
= 5820 8
= 5819 5
imp 13430 13431
all 13432
spec 40 118 1345
spec 13433 17 13434
spec 13429 5 13435
+ 5998 17
= 13437 1
+ 1 13350
+ 138 5
= 1 13440
= 13440 1
+ 17 132
+ 13443 5
= 13444 1
+ 5 6202
spec 32 117 8729
+ 17 5998
= 13448 25
refl 5472
law 13450
subst 13449 118 6202 13117 13451
+ 13443 1
+ 17 133
= 13453 13454
spec 5492 117 5493
spec 13455 1 13456
subst 13445 5472 13446 13452 13457
subst 13445 13446 13439 13447 13458
= 13440 13
spec 4871 5 4872
refl 164
law 13462
subst 13460 140 13350 13461 13463
subst 13442 13361 13439 13459 13464
subst 13441 164 13439 13465 13463
+ 6202 5
+ 5 132
+ 13468 17
= 13469 1
+ 1 140
+ 5 138
= 13472 8
refl 13471
law 13474
subst 13473 140 13350 13461 13475
+ 13468 1
= 13477 8879
spec 22 117 8426
spec 13478 5 13479
subst 13470 13471 13439 13476 13480
= 13437 42
refl 13425
law 13483
subst 13482 118 6202 13117 13484
subst 13438 13467 13439 13481 13485
subst 13438 13439 164 13466 13486
subst 13438 164 18 1345 13487
mp 13426 13436 13488
mp 119 13424 13489
intro 13490
mp 137 1345 13491
intro 13492
gen 13493
mp 167 1345 13494
intro 13495
dne 13496
intro 13497
gen 13498
gen 13499
gen 13500
mp 172 13423 13501
intro 13502
= 2557 151
imp 13504 89
all 13505
imp 13506 89
= 4788 2556
imp 13508 89
all 13509
imp 13510 89
+ 4687 2392
+ 2556 13512
= 13513 151
spec 13509 13512 1345
+ 4692 64
+ 4639 13516
= 13517 2444
= 1 8271
refl 480
law 13520
subst 13519 480 132 1345 13521
subst 3256 132 480 13522 3258
* 8271 5
+ 4692 13524
+ 4639 13525
* 8271 1
= 13526 13527
= 1 5998
refl 118
law 13530
subst 13529 118 17 1345 13531
subst 2206 17 118 13532 2297
= 13526 1
+ 4687 9215
+ 3315 13535
+ 64 13536
* 480 118
* 8271 5998
= 1 13539
= 13539 1
+ 5 369
* 13542 6202
+ 17 517
* 13544 13468
= 13545 1
+ 64 4687
+ 3315 9215
+ 13547 13548
+ 2405 4692
* 132 517
+ 8330 13551
+ 13550 13552
= 13553 1
+ 4687 13548
+ 64 13555
+ 4692 13552
+ 2405 13557
= 13558 9119
+ 4692 8357
+ 8330 4693
= 13560 13561
spec 11376 3315 11377
spec 13562 9215 13563
refl 13556
law 13565
subst 13559 13555 13536 13564 13566
+ 13550 1
+ 2405 4693
= 13568 13569
spec 9235 4687 9236
spec 13570 13548 13571
subst 13554 13556 13537 13567 13572
* 5 6202
* 369 6202
+ 13574 13575
* 17 13468
* 517 13468
+ 13577 13578
= 13579 1
+ 13547 13575
+ 13550 13578
= 13582 13568
= 13578 1
+ 5718 2556
+ 2609 4639
= 13586 1
+ 3315 2556
+ 8330 4639
= 13589 8357
spec 8944 117 8945
refl 13588
law 13592
subst 13590 2556 9215 13591 13593
+ 1 4639
= 13586 13595
refl 13585
law 13597
subst 13596 5718 3315 8946 13598
subst 13587 13588 13548 13594 13599
* 517 8
+ 2609 8943
= 13601 13602
* 524 8
+ 2916 11494
= 13604 13605
all 13606
spec 74 369 1345
spec 13607 1 13608
spec 13603 117 13609
subst 13584 13585 13548 13600 13610
refl 13581
law 13612
subst 13583 13575 13548 13611 13613
+ 1 13578
= 13579 13615
= 13577 1
+ 59 4687
+ 69 4692
= 13619 4694
refl 13618
law 13621
subst 13620 59 64 3793 13622
spec 8493 1 8494
spec 72 117 13624
subst 13617 13618 13547 13623 13625
refl 13576
law 13627
subst 13616 13574 13547 13626 13628
subst 13580 13581 13549 13614 13629
* 13544 1
+ 70 8943
= 13631 13632
* 140 1
+ 243 59
= 13634 13635
all 13636
spec 80 5 1345
spec 13637 369 13638
spec 13633 6202 13639
subst 13546 13576 13549 13630 13640
subst 13546 13549 13537 13573 13641
* 13542 118
* 13544 5998
= 13644 13631
refl 13643
law 13646
subst 13645 118 6202 13117 13647
* 1 5998
= 13539 13649
spec 8580 5 8581
refl 13538
law 13652
subst 13650 480 13542 13651 13653
subst 13541 13643 13543 13648 13654
subst 13541 13543 13537 13642 13655
subst 13540 13538 13537 13656 13653
+ 3315 4687
+ 64 13658
+ 9215 13659
+ 8330 4692
+ 2405 13661
+ 13551 13662
= 13663 1
+ 9215 13658
+ 64 13665
+ 13551 13661
+ 2405 13667
= 13668 9119
= 13667 1
+ 9215 4687
+ 3315 13671
+ 13551 4692
+ 8330 13673
= 13674 8357
+ 13551 1
+ 1 13551
= 13676 13677
spec 15 9215 1345
spec 13678 4687 13679
refl 13672
law 13681
subst 13675 13671 13535 13680 13682
+ 13551 8357
+ 8330 13676
= 13684 13685
* 369 524
+ 13687 8
+ 13687 1
+ 5 13689
= 13688 13690
all 13691
spec 34 9215 1345
spec 13692 3315 13693
spec 13686 4687 13694
subst 13670 13672 13536 13683 13695
refl 13666
law 13697
subst 13669 13665 13536 13696 13698
+ 13551 9119
+ 2405 13676
= 13700 13701
spec 13692 64 13693
spec 13702 13658 13703
subst 13664 13666 13537 13699 13704
* 480 1
+ 4687 13706
+ 9215 13707
+ 13551 13525
= 13709 13676
= 13525 1
+ 64 3315
+ 4687 13712
+ 2405 8330
+ 4692 13714
= 13715 1
+ 4687 3315
+ 64 13717
+ 4692 8330
+ 2405 13719
= 13720 9119
spec 4695 3315 4696
refl 13718
law 13723
subst 13721 13717 13658 13722 13724
+ 4692 9119
= 13726 13569
spec 11376 64 11377
spec 13727 3315 13728
subst 13716 13718 13659 13725 13729
= 13525 4693
= 13524 1
* 13542 1
* 13544 5
= 13734 1
+ 59 5718
+ 69 2609
= 13737 1
+ 64 5718
+ 2405 2609
= 13740 9119
refl 13739
law 13742
subst 13741 5718 3315 8946 13743
= 13737 8950
refl 13736
law 13746
subst 13745 59 64 3793 13747
subst 13738 13739 13712 13744 13748
spec 13633 1 13639
subst 13735 13736 13712 13749 13750
= 13524 64
refl 13706
law 13753
subst 13752 480 13542 13651 13754
subst 13732 13733 13712 13751 13755
refl 13707
law 13757
subst 13731 13706 13712 13756 13758
subst 13711 13713 13659 13730 13759
refl 13708
law 13761
subst 13710 13707 13659 13760 13762
+ 1 13525
= 13526 13764
+ 2556 13707
refl 13766
law 13767
subst 13765 2556 9215 13591 13768
subst 13534 13708 13660 13763 13769
subst 13534 13660 13537 13705 13770
subst 13534 13537 13538 13657 13771
subst 13528 118 17 13533 13772
subst 13518 480 132 13523 13773
mp 13514 13515 13774
intro 13775
mp 13511 1345 13776
intro 13777
gen 13778
mp 121 1345 13779
intro 13780
dne 13781
mp 13507 1345 13782
intro 13783
gen 13784
mp 136 1345 13785
intro 13786
dne 13787
intro 13788
intro 13789
gen 13790
gen 13791
gen 13792
gen 13793
mp 163 13503 13794
intro 13795
+ 369 117
+ 13797 1
= 13798 138
imp 13799 89
all 13800
imp 13801 89
+ 517 132
+ 13803 1
= 13804 13797
imp 13805 89
all 13806
imp 13807 89
+ 13797 8
= 13809 138
spec 13806 8 1345
+ 13803 18
= 13812 6202
+ 8271 1
= 13812 13814
= 13812 1
+ 117 369
+ 5 13817
+ 1 13818
+ 480 118
+ 8271 5998
= 1 13821
= 13821 1
+ 13542 6202
+ 13544 13468
= 13825 1
+ 1 13817
+ 5 13827
spec 32 13817 8729
+ 369 6202
+ 5 13830
+ 517 13468
+ 17 13832
= 13833 25
= 13832 1
+ 1 13797
+ 5 13803
= 13837 8
spec 8580 117 8581
refl 13836
law 13840
subst 13838 13797 13817 13839 13841
+ 517 8
+ 5 3118
= 13843 13844
+ 524 8
+ 5 5920
= 13846 13847
all 13848
spec 34 369 1345
spec 13849 1 13850
spec 13845 117 13851
subst 13835 13836 13827 13842 13852
refl 13831
law 13854
subst 13834 13830 13827 13853 13855
+ 13544 1
+ 17 3118
= 13857 13858
spec 5492 369 5493
spec 13859 6202 13860
subst 13826 13831 13828 13856 13861
subst 13826 13828 13819 13829 13862
+ 13542 118
+ 13544 5998
= 13865 13857
refl 13864
law 13867
subst 13866 118 6202 13117 13868
+ 1 5998
= 13821 13870
refl 13820
law 13872
subst 13871 480 13542 13651 13873
subst 13823 13864 13824 13869 13874
subst 13823 13824 13819 13863 13875
subst 13822 13820 13819 13876 13873
+ 13817 13
+ 132 517
+ 13879 8435
= 13880 1
+ 1 13542
+ 117 13882
+ 5 13544
+ 132 13884
= 13885 1
+ 117 13542
+ 1 13887
+ 132 13544
+ 5 13889
= 13890 8
+ 132 25
= 13892 13454
spec 8870 5 8871
spec 13893 369 13894
refl 13888
law 13896
subst 13891 13887 13818 13895 13897
spec 8880 13542 8881
subst 13886 13888 13819 13898 13899
+ 369 13
+ 117 13901
+ 517 8435
+ 132 13903
= 13904 133
= 13903 1
+ 1 480
+ 5 8271
= 13908 8
refl 13907
law 13910
subst 13909 480 13542 13651 13911
spec 13845 5 13851
subst 13906 13907 13882 13912 13913
refl 13902
law 13915
subst 13905 13901 13882 13914 13916
+ 13879 1
+ 132 3118
= 13918 13919
+ 480 1
= 13921 8867
all 13922
spec 23 117 1345
spec 13923 369 13924
spec 13920 13 13925
subst 13881 13902 13883 13917 13926
subst 13881 13883 13819 13900 13927
+ 13817 8
+ 13879 18
= 13930 13918
refl 13929
law 13932
subst 13931 8 13 8675 13933
+ 1 18
= 13812 13935
refl 13809
law 13937
subst 13936 13797 13817 13839 13938
subst 13816 13929 13878 13934 13939
subst 13816 13878 13819 13928 13940
subst 13816 13819 13820 13877 13941
subst 13815 118 17 13533 13942
subst 13813 480 132 13523 13943
mp 13810 13811 13944
intro 13945
mp 13808 1345 13946
intro 13947
gen 13948
mp 121 1345 13949
intro 13950
dne 13951
mp 13802 1345 13952
intro 13953
gen 13954
mp 136 1345 13955
intro 13956
dne 13957
intro 13958
intro 13959
gen 13960
gen 13961
gen 13962
gen 13963
mp 150 13796 13964
intro 13965
= 8878 17
spec 3115 8 1345
+ 369 18
= 13969 1
= 13969 13
= 1 5819
subst 13972 5998 117 1345 6005
subst 2746 117 5998 13973 2748
+ 1 13468
+ 5819 5
= 1 13976
= 13976 1
+ 6199 5
= 13979 1
+ 5 3243
spec 32 132 8729
+ 17 480
= 13983 25
spec 8642 1 8643
refl 8879
law 13986
subst 13984 133 3243 13985 13987
+ 6199 1
+ 17 1845
= 13989 13990
spec 5492 132 5493
spec 13991 1 13992
subst 13980 8879 13981 13988 13993
subst 13980 13981 13975 13982 13994
= 13976 13
spec 8642 5 8643
refl 9168
law 13998
subst 13996 5998 13468 13997 13999
subst 13978 13477 13975 13995 14000
subst 13977 9168 13975 14001 13999
+ 132 13
+ 369 8435
= 14004 1
+ 5 5819
= 14006 8
refl 13870
law 14008
subst 14007 5998 13468 13997 14009
all 13845
spec 34 132 1345
spec 14011 1 14012
spec 8869 5 14013
subst 14005 13870 13975 14010 14014
= 13969 1845
refl 8878
law 14017
subst 14016 8 13 8675 14018
subst 13970 14003 13975 14015 14019
subst 13970 13975 9168 14002 14020
subst 13971 5998 117 13974 14021
subst 13970 118 17 13533 14022
mp 13967 13968 14023
intro 14024
mp 3117 1345 14025
intro 14026
gen 14027
mp 121 1345 14028
intro 14029
dne 14030
mp 1842 1345 14031
intro 14032
gen 14033
mp 121 1345 14034
intro 14035
dne 14036
intro 14037
intro 14038
gen 14039
gen 14040
gen 14041
mp 131 13966 14042
intro 14043
= 4529 1
spec 111 0 1345
= 5638 1
subst 14047 5 1 1345 5642
mp 14045 14046 14048
intro 14049
intro 14050
gen 14051
gen 14052
mp 116 14044 14053
intro 14054
= 4522 198
spec 105 51 1345
= 1 6
subst 14058 198 221 4551 13267
subst 4527 221 198 14059 4524
mp 14056 14057 14060
intro 14061
gen 14062
mp 108 14055 14063
intro 14064
spec 100 1 1345
spec 3 1 1345
mp 3 14066 14067
intro 14068
gen 14069
mp 103 14065 14070
intro 14071
= 2723 1
spec 95 0 1345
mp 14073 14074 4533
intro 14075
gen 14076
mp 98 14072 14077
intro 14078
spec 90 51 1345
mp 53 14080 5160
intro 14081
gen 14082
mp 93 14079 14083
intro 14084
* 69 198
* 5 198
* 17 14087
= 14086 14088
imp 84 14089
all 14090
* 59 0
* 1 0
* 5 14093
= 14092 14094
ind 84
* 69 0
= 14097 1
* 5 0
= 4322 70
= 1 14099
mul0 1
law 14102
refl 14093
law 14104
subst 14101 14093 0 14103 14105
refl 14099
law 14107
subst 14100 0 14093 14106 14108
= 1 4322
mul0 5
law 14111
subst 14110 14099 0 14112 14108
subst 2695 14099 14094 14109 14113
mul0 59
law 14115
subst 14098 0 14094 14114 14116
mp 14095 14096 14117
* 353 6
= 14119 1
+ 82 69
* 353 5
+ 14122 353
= 14123 1
+ 83 69
+ 11600 353
= 14126 1
+ 59 5
* 17 14128
+ 69 17
* 117 14130
= 14131 243
* 17 6
= 1 14133
mulS 5 1
law 14135
refl 14087
law 14137
subst 14134 14087 14128 14136 14138
refl 14129
law 14140
subst 14132 14128 14087 14139 14141
= 1 14131
* 117 1152
+ 11600 243
= 14144 14145
spec 9301 59 9302
spec 14146 5 14147
subst 14143 14129 14125 14148 14141
subst 14127 14129 14088 14142 14149
= 14123 10748
refl 14121
law 14152
subst 14151 82 83 1345 14153
subst 14124 14125 14088 14150 14154
mulS 69 1
law 14156
subst 14120 14121 14088 14155 14157
intro 14158
gen 14159
mp 14091 14118 14160
gen 14161
gen 14162
mp 87 14085 14163
intro 14164
+ 117 17
* 14166 5
= 14167 1
* 1 18
* 5 14166
= 14170 1
+ 2760 64
+ 4687 2405
= 14173 1
+ 70 64
+ 153 2405
= 14176 1134
spec 66 1 1345
spec 65 5 14178
refl 14175
law 14180
subst 14177 64 59 14179 14181
+ 1 2405
= 14173 14183
spec 65 17 14178
refl 14172
law 14186
subst 14184 2760 70 14185 14187
subst 14174 14175 77 14182 14188
* 5 118
+ 4687 59
= 14190 14191
spec 73 17 5167
spec 14192 5 14193
subst 14171 14172 77 14189 14194
* 14166 1
* 1 14166
= 14196 14197
spec 66 18 1345
spec 14198 1 14199
subst 14168 14169 77 14195 14200
gen 14201
gen 14202
gen 14203
mp 81 14165 14204
intro 14205
* 17 13291
* 17 198
+ 69 14208
= 14207 14209
imp 72 14210
all 14211
* 5 2723
+ 59 14099
= 14213 14214
ind 72
* 17 4529
= 14217 1
= 69 1
+ 59 0
+ 69 0
= 14221 1152
refl 14220
law 14223
subst 14222 0 14099 14113 14224
= 1 14221
add0 59
law 14227
subst 14226 14220 59 14228 14224
subst 14219 14220 14214 14225 14229
= 14217 70
refl 14213
law 14232
subst 14231 2723 1 4533 14233
subst 14218 59 14214 14230 14234
mp 14215 14216 14235
* 117 13305
= 14237 1
* 17 9
s 18
* 117 14240
= 14241 1
+ 68 17
* 117 18
+ 14244 117
= 14245 1
+ 71 17
+ 353 153
+ 14248 117
= 14249 1
+ 70 17
+ 69 14251
+ 153 117
+ 353 14253
= 14254 1121
* 117 6
= 1 14256
mulS 17 1
law 14258
refl 14208
law 14260
subst 14257 14208 14251 14259 14261
refl 14252
law 14263
subst 14255 14251 14208 14262 14264
+ 14248 1
+ 353 1134
= 14266 14267
+ 2865 1
+ 1086 8
= 14269 14270
all 14271
spec 23 69 1345
spec 14272 70 14273
spec 14268 17 14274
subst 14250 14252 14209 14265 14275
= 14245 6202
refl 14243
law 14278
subst 14277 68 71 1345 14279
subst 14246 14247 14209 14276 14280
mulS 17 8
law 14282
subst 14242 14243 14209 14281 14283
= 14237 243
addS 5 1
law 14286
refl 14207
law 14288
subst 14285 13291 9 14287 14289
subst 14238 14239 14209 14284 14290
intro 14291
gen 14292
mp 14212 14236 14293
gen 14294
gen 14295
mp 75 14206 14296
intro 14297
= 14087 12368
imp 65 14299
all 14300
= 14093 48
ind 65
= 14099 1
subst 14304 0 48 2756 14103
mp 14302 14303 14305
= 14133 1
= 14130 1
+ 64 5
* 6 17
= 1 14310
spec 62 1 1345
spec 61 5 14312
refl 12368
law 14314
subst 14311 12368 14309 14313 14315
= 14130 42
refl 14128
law 14318
subst 14317 59 64 1345 14319
subst 14308 14309 12368 14316 14320
subst 14307 14128 12368 14321 14136
intro 14322
gen 14323
mp 14301 14306 14324
gen 14325
mp 67 14298 14326
intro 14327
* 6 198
+ 14087 198
= 14329 14330
imp 61 14331
all 14332
+ 14093 0
= 12491 14334
ind 61
= 12495 1
+ 14099 0
= 1 14338
add0 14093
law 14340
refl 14334
law 14342
subst 14339 14334 14093 14341 14343
subst 2695 14093 14334 14344 14106
subst 14337 0 14334 14345 12499
mp 14335 14336 14346
* 173 6
= 14348 1
+ 3148 173
= 14350 1
+ 60 6
+ 69 5
+ 14353 173
= 14354 1
+ 60 5
s 14356
+ 14353 17
s 14358
= 14359 1
+ 14128 1
s 14361
+ 14130 5
s 14363
= 14364 1
+ 14128 198
+ 14130 6
= 14367 13293
refl 14366
law 14369
subst 14368 14128 14087 14139 14370
= 1 14367
addS 14128 1
law 14373
subst 14372 14366 14362 14374 14370
subst 14365 14366 14330 14371 14375
= 14359 198
+ 14353 1
+ 1152 5
= 14378 14379
+ 450 1
+ 1121 5
= 14381 14382
all 14383
spec 29 59 1345
spec 14384 1 14385
spec 14380 5 14386
refl 14357
law 14388
subst 14377 14356 14361 14387 14389
subst 14360 14362 14330 14376 14390
addS 60 5
law 14392
subst 14355 14357 14330 14391 14393
= 14350 13297
subst 14395 58 60 1345 12615
subst 14351 14352 14330 14394 14396
mulS 6 1
law 14398
subst 14349 12613 14330 14397 14399
intro 14400
gen 14401
mp 14333 14347 14402
gen 14403
mp 63 14328 14404
intro 14405
* 51 198
= 14407 198
imp 56 14408
all 14409
* 51 0
= 14411 0
ind 56
mul0 51
law 14414
mp 14412 14413 14415
* 51 6
= 14417 1
+ 55 51
+ 4484 51
= 14420 1
+ 55 0
s 14422
+ 4484 0
s 14424
= 14425 1
subst 4543 55 1 1345 4546
= 14425 198
add0 55
law 14429
refl 14423
law 14431
subst 14428 14422 55 14430 14432
subst 14426 4511 198 14427 14433
addS 55 0
law 14435
subst 14421 14423 198 14434 14436
mulS 51 1
law 14438
subst 14418 14419 198 14437 14439
intro 14440
gen 14441
mp 14410 14416 14442
mp 57 14406 14443
intro 14444
= 5156 1
+ 14093 1
+ 14099 5
= 14448 1
= 14448 13
refl 14447
law 14451
subst 14450 14093 0 14103 14452
subst 14449 2 1 14067 14453
mulS 1 0
law 14455
subst 14446 14447 1 14454 14456
gen 14457
mp 54 14445 14458
intro 14459
* 0 198
= 14461 0
imp 49 14462
all 14463
= 844 0
ind 49
mp 14465 14466 5310
* 0 6
= 14468 1
+ 48 0
+ 2741 0
= 14471 1
add0 48
law 14473
subst 14472 48 0 1345 14474
mulS 0 1
law 14476
subst 14469 14470 0 14475 14477
intro 14478
gen 14479
mp 14464 14467 14480
mp 50 14460 14481
intro 14482
= 118 25
imp 14484 2863
= 133 8
= 132 5
imp 14486 14487
all 14488
spec 40 17 1345
spec 14489 5 14490
spec 14485 1 14491
= 140 1
= 13350 1
spec 14 5 4523
subst 14494 13 8 14495 1345
subst 14493 42 8 14496 13386
mp 36 14492 14497
intro 14498
gen 14499
gen 14500
gen 14501
mp 47 14483 14502
intro 14503
+ 17 198
= 14505 13291
imp 14506 37
imp 38 14507
all 14508
= 4529 2723
imp 14510 109
ind 38
subst 14047 2723 1 4533 1345
subst 1103 4529 1 14513 13310
intro 14514
mp 14511 14512 14515
= 13345 9
inj 25 8
law 14518
+ 117 6
= 14520 1
subst 14521 13291 9 14287 1345
= 1 14520
addS 17 1
law 14524
refl 14505
law 14526
subst 14523 14505 13345 14525 14527
subst 13348 14505 9 14522 14528
mp 14517 14519 14529
mp 36 1345 14530
intro 14531
intro 14532
gen 14533
mp 14509 14516 14534
gen 14535
gen 14536
mp 41 14504 14537
intro 14538
+ 117 18
= 14540 1
+ 14166 5
= 14542 1
+ 8435 1
+ 17 117
+ 14545 1
= 14546 9146
spec 5492 17 5493
spec 14547 1 14548
= 14542 13
spec 6203 5 6204
refl 19
law 14552
subst 14550 18 8435 14551 14553
subst 14543 14544 31 14549 14554
= 1 14542
+ 14166 1
= 14557 9145
spec 9170 5 9171
spec 14558 1 14559
subst 14556 19 20 14560 14553
subst 14541 19 31 14555 14561
gen 14562
gen 14563
gen 14564
mp 35 14539 14565
intro 14566
+ 17 13
+ 140 17
= 1 14569
spec 9170 1 9171
spec 5491 5 14571
refl 26
law 14573
subst 14570 26 14568 14572 14574
= 14540 118
refl 20
law 14577
subst 14576 8 13 8675 14578
subst 14541 14568 26 14575 14579
subst 14543 20 26 14580 14560
gen 14581
gen 14582
gen 14583
mp 30 14567 14584
intro 14585
+ 18 198
+ 17 13291
= 14587 14588
imp 21 14589
all 14590
+ 8 0
+ 5 2723
= 14592 14593
ind 21
+ 18 0
= 14596 1
= 18 25
= 1 4529
refl 2723
law 14600
subst 14599 2723 1 4533 14601
refl 8
law 14603
subst 14598 1 2723 14602 14604
add0 8
law 14606
subst 14597 8 14593 14605 14607
mp 14594 14595 14608
+ 14166 6
= 14610 1
s 19
s 14542
= 14613 1
s 20
s 14540
= 14616 1
+ 17 9
+ 117 14240
= 14619 118
= 1 13305
subst 14621 13291 9 14287 13318
refl 14618
law 14623
subst 14620 9 13291 14622 14624
= 1 14619
addS 17 8
law 14627
subst 14626 14618 14615 14628 14624
subst 14617 14618 14588 14625 14629
= 14613 198
refl 14612
law 14632
subst 14631 19 20 1345 14633
subst 14614 14615 14588 14630 14634
addS 18 1
law 14636
subst 14611 14612 14588 14635 14637
intro 14638
gen 14639
mp 14591 14609 14640
gen 14641
gen 14642
mp 24 14586 14643
intro 14644
= 13291 10934
imp 14 14646
all 14647
= 2723 2
ind 14
+ 0 5
= 1 14651
refl 2
law 14653
subst 14652 2 1 14067 14654
subst 14045 1 2 14655 4533
mp 14649 14650 14656
= 14240 1
s 13
= 1 10937
spec 11 1 1345
spec 10 5 14661
subst 14660 10934 14659 14662 10962
= 14240 198
refl 9
law 14665
subst 14664 8 13 1345 14666
subst 14658 14659 10934 14663 14667
subst 13306 9 10934 14668 14287
intro 14669
gen 14670
mp 14648 14657 14671
gen 14672
mp 16 14645 14673
intro 14674
+ 6 198
s 13291
= 14676 14677
imp 10 14678
all 14679
+ 198 0
= 14681 4528
ind 10
+ 6 0
= 14684 1
subst 13244 1 2723 14602 13267
add0 198
law 14687
subst 14685 198 4528 14686 14688
mp 14682 14683 14689
+ 173 6
= 14691 1
s 7
s 10940
= 14694 1
s 9
s 14240
= 14697 198
refl 14696
law 14699
subst 14698 9 13291 14622 14700
= 14694 198
refl 14693
law 14703
subst 14702 7 9 1345 14704
subst 14695 14696 14677 14701 14705
addS 6 1
law 14707
subst 14692 14693 14677 14706 14708
intro 14709
gen 14710
mp 14680 14690 14711
gen 14712
mp 12 14675 14713
intro 14714
+ 0 198
= 14716 198
imp 3 14717
all 14718
= 5305 0
ind 3
mp 14720 14721 5307
+ 0 6
= 14723 1
s 2
s 14651
= 14726 198
refl 14725
law 14728
subst 14727 2 1 1345 14729
addS 0 1
law 14731
subst 14724 14725 198 14730 14732
intro 14733
gen 14734
mp 14719 14722 14735
mp 4 14715 14736"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))))))))))))) :=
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
