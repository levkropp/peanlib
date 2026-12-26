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
v n0
s 1
+ 0 2
+ 0 1
s 4
= 3 5
all 6
all 7
z
= 2 9
bot
imp 10 11
all 12
= 4 9
= 0 9
= 1 9
imp 16 11
imp 15 17
imp 18 11
imp 14 19
all 20
all 21
v n2
+ 23 0
+ 23 1
= 24 25
= 0 1
imp 26 27
all 28
all 29
all 30
imp 14 11
all 32
imp 33 11
imp 34 16
all 35
s 0
= 25 37
imp 38 11
all 39
imp 40 11
= 25 0
imp 42 11
all 43
imp 44 11
imp 45 11
= 0 2
imp 46 47
imp 41 48
all 49
all 50
imp 47 11
all 52
imp 53 11
imp 17 54
all 55
s 23
+ 57 1
s 24
= 58 59
imp 60 11
all 61
imp 62 11
all 63
all 64
= 58 37
imp 66 11
all 67
imp 68 11
imp 69 45
all 70
all 71
imp 72 11
imp 65 73
imp 74 11
imp 75 11
imp 56 76
imp 77 11
imp 78 11
imp 51 79
imp 80 11
imp 81 11
imp 36 82
imp 83 11
imp 84 11
imp 31 85
imp 86 11
imp 87 11
imp 22 88
imp 89 11
imp 90 11
imp 13 91
imp 92 11
imp 93 11
imp 8 94
imp 95 11
+ 37 1
v n3
+ 98 23
= 97 99
imp 100 11
all 101
imp 102 11
= 97 98
imp 104 11
all 105
imp 106 11
imp 107 11
+ 98 1
= 0 109
imp 110 11
imp 107 111
imp 112 11
imp 113 11
all 114
imp 115 11
imp 108 116
imp 103 117
all 118
all 119
all 120
imp 121 11
imp 96 122
imp 123 11"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
+ 85 1
= 96 18
imp 97 44
all 98
imp 99 44
imp 100 67
all 101
all 102
all 103
s 17
+ 105 1
= 106 6
imp 107 44
all 108
imp 109 44
imp 58 110
all 111
all 112
= 7 5
imp 114 44
all 115
imp 116 44
imp 117 44
all 118
= 106 5
imp 120 44
all 121
imp 122 44
imp 54 44
imp 123 124
all 125
all 126
= 1 0
imp 128 44
s 1
= 5 130
imp 131 44
all 132
imp 133 44
imp 129 134
all 135
imp 58 44
= 8 17
imp 138 44
all 139
imp 140 44
imp 137 141
all 142
all 143
imp 124 123
imp 58 145
all 146
all 147
imp 141 54
imp 58 149
all 150
all 151
s 0
+ 153 1
= 154 6
imp 155 44
all 156
imp 157 44
all 158
= 7 17
imp 160 44
all 161
imp 162 44
imp 137 163
all 164
all 165
imp 110 58
all 167
all 168
imp 123 44
imp 170 141
all 171
all 172
s 85
+ 174 1
= 175 18
imp 176 44
all 177
imp 178 44
s 62
+ 180 1
= 181 17
imp 182 44
all 183
imp 184 44
imp 179 185
all 186
all 187
all 188
+ 5 130
= 190 9
all 191
all 192
= 130 0
imp 194 44
all 195
= 8 0
= 5 0
imp 198 129
imp 199 44
imp 197 200
all 201
all 202
= 18 25
imp 204 54
all 205
all 206
all 207
imp 197 44
all 209
imp 210 44
imp 211 128
all 212
= 25 6
imp 214 44
all 215
imp 216 44
imp 137 131
imp 217 218
all 219
all 220
s 18
= 106 222
imp 223 44
all 224
imp 225 44
all 226
all 227
+ 62 17
= 7 229
imp 230 44
all 231
imp 232 44
= 7 62
imp 234 44
all 235
imp 236 44
imp 237 44
= 5 63
imp 239 44
imp 237 240
imp 241 44
imp 242 44
all 243
imp 244 44
imp 238 245
imp 233 246
all 247
all 248
all 249
imp 169 44
imp 228 251
imp 252 44
imp 253 44
imp 136 254
imp 255 44
imp 256 44
imp 221 257
imp 258 44
imp 259 44
imp 213 260
imp 261 44
imp 262 44
imp 208 263
imp 264 44
imp 265 44
imp 203 266
imp 267 44
imp 268 44
imp 196 269
imp 270 44
imp 271 44
imp 193 272
imp 273 44
hyp
mp 193 275 275
mp 196 275 275
mp 203 275 275
mp 208 275 275
mp 213 275 275
mp 221 275 275
mp 136 275 275
mp 228 275 275
mp 169 283 275
intro 284
mp 253 282 285
intro 286
mp 256 281 287
intro 288
mp 259 280 289
intro 290
mp 262 279 291
intro 292
mp 265 278 293
intro 294
mp 268 277 295
intro 296
mp 271 276 297
intro 298
mp 274 275 299
spec 172 1 275
spec 171 17 301
mp 238 302 275
= 7 77
imp 304 44
all 305
imp 306 44
= 17 78
imp 308 44
imp 307 309
imp 310 44
imp 311 44
all 312
imp 313 44
spec 312 1 275
+ 5 77
s 316
+ 317 1
+ 62 77
= 318 319
imp 320 44
all 321
imp 322 44
+ 222 1
+ 77 5
= 324 325
imp 326 44
all 327
imp 328 44
= 106 77
imp 330 44
all 331
imp 332 44
imp 329 333
spec 188 1 275
spec 187 17 335
spec 334 62 336
v n5
+ 17 338
s 339
+ 340 1
= 341 5
imp 342 44
all 343
imp 344 44
+ 17 62
+ 1 77
= 78 347
spec 15 62 275
spec 348 17 349
+ 338 77
= 7 351
imp 352 44
all 353
imp 354 44
+ 1 62
spec 348 1 349
= 1 325
refl 63
law 359
subst 358 63 5 275 360
subst 355 5 63 361 275
subst 355 63 356 357 362
subst 345 229 346 350 363
mp 323 337 364
mp 237 275 365
mp 239 366 361
intro 367
mp 242 315 368
intro 369
mp 314 275 370
intro 371
gen 372
mp 70 303 373
intro 374
dne 375
intro 376
intro 377
gen 378
gen 379
gen 380
mp 250 300 381
intro 382
intro 383
= 181 6
imp 385 44
all 386
imp 387 44
imp 388 71
spec 168 5 275
spec 389 1 390
mp 110 391 275
intro 392
gen 393
gen 394
mp 169 384 395
intro 396
= 25 18
imp 398 44
all 399
imp 400 44
imp 71 388
spec 112 5 275
spec 402 8 403
+ 17 0
+ 405 1
= 406 18
imp 407 44
all 408
imp 409 44
= 25 405
imp 411 44
all 412
imp 413 44
+ 62 0
= 63 415
imp 416 44
all 417
imp 418 44
+ 415 1
= 420 5
imp 421 44
all 422
imp 423 44
imp 424 71
imp 419 425
= 78 17
imp 427 44
all 428
imp 429 44
= 78 5
imp 431 44
all 432
imp 433 44
imp 58 434
imp 430 435
all 436
+ 5 0
spec 75 5 275
spec 437 438 439
spec 426 8 440
= 5 438
= 17 1
imp 443 71
spec 60 5 275
spec 444 438 445
= 1 405
add0 5
law 448
refl 438
law 450
subst 447 438 5 449 451
mp 442 446 452
mp 414 441 453
= 19 18
imp 455 44
all 456
imp 457 44
= 420 229
imp 459 44
all 460
imp 461 44
+ 229 1
= 463 5
imp 464 44
all 465
imp 466 44
imp 467 424
imp 462 468
+ 77 0
+ 470 1
= 471 17
imp 472 44
all 473
imp 474 44
= 471 5
imp 476 44
all 477
imp 478 44
imp 58 479
imp 475 480
all 481
spec 75 438 275
spec 482 8 483
spec 469 8 484
= 25 17
imp 486 44
all 487
imp 488 44
= 63 62
imp 490 44
all 491
imp 492 44
= 420 85
imp 494 44
all 495
imp 496 44
imp 52 497
imp 493 498
= 78 77
imp 500 44
all 501
imp 502 44
= 84 325
imp 504 44
all 505
imp 506 44
imp 58 507
imp 503 508
all 509
+ 338 1
= 511 62
imp 512 44
all 513
imp 514 44
+ 338 17
+ 516 1
= 517 85
imp 518 44
all 519
imp 520 44
imp 58 521
imp 515 522
all 523
all 524
spec 94 5 275
spec 525 5 526
spec 510 0 527
spec 499 1 528
spec 47 5 275
mp 489 529 530
spec 52 1 275
mp 52 531 532
mp 410 485 533
= 8 8
= 18 1
imp 536 467
spec 60 8 275
spec 537 8 538
refl 8
law 540
mp 535 539 541
mp 458 534 542
mp 410 454 543
mp 401 404 544
gen 545
gen 546
mp 228 397 547
intro 548
spec 135 1 275
mp 129 550 275
intro 551
gen 552
mp 136 549 553
intro 554
= 8 62
imp 556 44
all 557
imp 558 44
imp 559 443
imp 71 560
spec 151 5 275
spec 561 130 562
mp 217 563 275
imp 71 44
imp 565 237
spec 165 5 275
spec 566 1 567
mp 137 568 275
mp 163 564 569
intro 570
intro 571
gen 572
gen 573
mp 221 555 574
intro 575
spec 151 1 275
spec 150 0 577
mp 211 578 275
mp 52 579 532
intro 580
gen 581
mp 213 576 582
intro 583
spec 561 1 562
+ 346 1
+ 5 62
= 586 587
imp 588 44
all 589
imp 590 44
+ 325 1
= 592 18
imp 593 44
all 594
imp 595 44
imp 596 430
all 597
spec 103 5 275
spec 598 1 599
spec 101 17 600
+ 5 17
= 602 37
= 346 1
+ 319 1
= 605 5
imp 606 44
all 607
imp 608 44
imp 604 609
spec 60 602 275
spec 610 37 611
= 63 356
spec 15 17 275
spec 613 1 614
= 1 85
spec 613 5 614
subst 616 18 602 617 275
subst 604 25 37 615 618
mp 603 612 619
mp 591 601 620
mp 58 585 621
+ 587 1
= 623 346
imp 624 44
all 625
imp 626 44
= 19 85
imp 628 44
all 629
imp 630 44
= 25 62
imp 632 44
all 633
imp 634 44
imp 631 635
spec 103 1 275
spec 102 5 637
spec 636 17 638
= 37 602
= 587 1
+ 17 77
+ 642 1
= 643 5
imp 644 44
all 645
imp 646 44
imp 641 647
spec 60 37 275
spec 648 602 649
= 1 346
refl 602
law 652
subst 651 602 37 619 653
mp 640 650 654
mp 627 639 655
mp 141 622 656
intro 657
gen 658
gen 659
gen 660
mp 208 584 661
intro 662
= 2 17
imp 664 44
all 665
imp 666 44
= 25 0
imp 668 44
all 669
imp 670 44
spec 561 0 562
subst 71 8 0 275 544
mp 671 672 673
spec 52 5 275
mp 667 674 675
mp 198 275 676
+ 0 5
+ 678 1
= 679 18
imp 680 44
all 681
imp 682 44
= 8 678
imp 684 44
all 685
imp 686 44
+ 0 17
= 25 688
imp 689 44
all 690
imp 691 44
+ 688 1
= 693 5
imp 694 44
all 695
imp 696 44
imp 697 58
imp 692 698
spec 75 1 275
spec 74 2 700
spec 699 8 701
= 1 2
spec 60 1 275
spec 59 2 704
= 1 678
spec 3 1 275
refl 2
law 708
subst 706 2 1 707 709
mp 703 705 710
mp 687 702 711
= 693 229
imp 713 44
all 714
imp 715 44
imp 467 697
imp 716 717
+ 0 62
+ 719 1
= 720 17
imp 721 44
all 722
imp 723 44
= 720 5
imp 725 44
all 726
imp 727 44
imp 58 728
imp 724 729
all 730
spec 75 2 275
spec 731 8 732
spec 718 8 733
= 2 62
imp 735 44
all 736
imp 737 44
= 693 85
imp 739 44
all 740
imp 741 44
imp 58 742
imp 738 743
= 2 77
imp 745 44
all 746
imp 747 44
= 693 325
imp 749 44
all 750
imp 751 44
imp 58 752
imp 748 753
all 754
all 744
all 756
spec 94 0 275
spec 757 5 758
spec 755 1 759
spec 744 1 760
mp 667 761 675
spec 47 1 275
mp 47 762 763
mp 683 734 764
mp 458 765 542
mp 683 712 766
subst 58 8 0 275 767
mp 211 578 768
mp 52 769 532
mp 128 677 770
intro 771
intro 772
gen 773
gen 774
mp 203 663 775
intro 776
= 0 130
= 154 5
imp 779 44
all 780
imp 781 44
= 0 1
imp 783 44
imp 782 784
spec 126 0 275
spec 785 130 786
spec 158 1 275
mp 158 787 788
= 1 6
refl 130
law 791
subst 790 130 0 275 792
mp 778 789 793
intro 794
gen 795
mp 196 777 796
intro 797
+ 17 6
= 799 1
+ 153 13
= 1 222
= 222 1
+ 13 153
+ 602 153
= 805 1
+ 153 5
+ 1 807
+ 5 154
+ 153 8
= 809 810
spec 29 1 275
spec 28 153 812
spec 811 5 813
+ 5 153
+ 1 815
+ 17 153
+ 5 817
= 818 8
= 25 37
spec 15 5 275
spec 820 153 821
refl 816
law 823
subst 819 815 807 822 824
+ 602 1
= 826 26
spec 23 1 275
spec 22 5 828
spec 827 153 829
subst 806 816 808 825 830
subst 806 808 801 814 831
s 13
= 1 805
+ 13 0
s 835
+ 602 0
s 837
= 838 130
add0 13
law 840
refl 836
law 842
subst 839 835 13 841 843
addS 13 0
law 845
subst 806 836 833 844 846
refl 804
law 848
subst 834 804 833 847 849
= 222 130
spec 820 1 821
refl 9
law 853
subst 851 8 13 852 854
subst 803 833 804 850 855
subst 803 804 801 832 856
subst 802 9 801 857 854
+ 17 807
= 859 1
+ 153 18
= 861 154
refl 810
law 863
subst 862 8 13 852 864
+ 17 154
+ 153 25
= 866 867
+ 62 8
+ 5 63
= 869 870
all 871
spec 29 5 275
spec 872 153 873
spec 868 1 874
subst 860 810 801 865 875
= 799 25
= 6 1
+ 1 153
spec 15 1 275
spec 14 153 880
= 1 815
= 815 1
+ 1 0
s 884
s 438
= 886 130
add0 1
law 888
refl 885
law 890
subst 887 884 1 889 891
addS 1 0
law 893
subst 883 885 130 892 894
refl 879
law 896
subst 882 879 130 895 897
subst 878 879 154 881 898
refl 190
law 900
subst 877 130 154 899 901
subst 800 809 801 876 902
subst 800 801 9 858 903
gen 904
gen 905
mp 193 798 906
intro 907
+ 180 5
+ 909 1
= 910 18
imp 911 44
all 912
imp 913 44
s 77
+ 915 5
+ 916 1
= 917 85
imp 918 44
all 919
imp 920 44
+ 915 1
= 922 62
imp 923 44
all 924
imp 925 44
imp 921 926
s 338
+ 928 5
+ 929 1
= 930 18
imp 931 44
all 932
imp 933 44
+ 928 1
= 935 17
imp 936 44
all 937
imp 938 44
imp 934 939
all 940
spec 103 105 275
spec 941 5 942
spec 927 1 943
= 910 174
imp 945 44
all 946
imp 947 44
+ 915 17
+ 949 1
s 83
= 950 951
imp 952 44
all 953
imp 954 44
+ 951 1
= 956 5
imp 957 44
all 958
imp 959 44
= 950 5
imp 961 44
all 962
imp 963 44
imp 960 964
imp 955 965
+ 928 62
+ 967 1
= 968 17
imp 969 44
all 970
imp 971 44
= 968 5
imp 973 44
all 974
imp 975 44
imp 58 976
imp 972 977
all 978
s 25
spec 75 106 275
spec 979 980 981
spec 966 8 982
= 106 980
= 909 1
imp 985 964
spec 60 106 275
spec 986 980 987
s 63
= 181 989
spec 11 17 275
spec 990 1 991
mp 984 988 992
mp 948 983 993
mp 179 994 275
mp 914 944 995
intro 996
gen 997
gen 998
gen 999
mp 189 908 1000
intro 1001
imp 141 44
spec 165 1 275
spec 164 5 1004
mp 1003 1005 275
mp 123 275 1006
intro 1007
dne 1008
intro 1009
gen 1010
gen 1011
mp 173 1002 1012
intro 1013
+ 817 1
= 1015 815
imp 1016 44
all 1017
imp 1018 44
spec 101 153 600
= 106 815
imp 1021 44
all 1022
imp 1023 44
= 1015 105
imp 1025 44
all 1026
imp 1027 44
+ 62 153
+ 1029 1
= 1030 180
imp 1031 44
all 1032
imp 1033 44
= 181 5
imp 1035 44
all 1036
imp 1037 44
= 1030 5
imp 1039 44
all 1040
imp 1041 44
imp 1038 1042
imp 1034 1043
+ 77 153
+ 1045 1
= 1046 17
imp 1047 44
all 1048
imp 1049 44
= 1046 5
imp 1051 44
all 1052
imp 1053 44
imp 58 1054
imp 1050 1055
all 1056
spec 75 815 275
spec 1057 6 1058
spec 1044 879 1059
= 815 6
= 817 1
imp 1062 1042
spec 60 815 275
spec 1063 6 1064
= 1 105
= 105 1
= 1 817
s 405
= 1069 130
refl 886
law 1071
subst 1070 438 5 449 1072
addS 5 0
law 1074
subst 1062 886 6 1073 1075
refl 815
law 1077
subst 1068 815 6 1076 1078
subst 1067 815 807 822 1079
refl 6
law 1081
subst 1066 6 807 1080 1082
subst 1062 807 6 1083 822
mp 1061 1065 1084
mp 1028 1060 1085
= 7 815
imp 1087 44
all 1088
imp 1089 44
= 181 105
imp 1091 44
all 1092
imp 1093 44
imp 123 1038
imp 1094 1095
= 922 17
imp 1097 44
all 1098
imp 1099 44
= 922 5
imp 1101 44
all 1102
imp 1103 44
imp 58 1104
imp 1100 1105
all 1106
spec 75 6 275
spec 1107 130 1108
spec 1096 879 1109
mp 110 1110 275
= 130 879
imp 878 123
spec 60 130 275
spec 1113 879 1114
subst 882 879 154 881 897
subst 878 154 879 1116 899
mp 1112 1115 1117
mp 1090 1111 1118
mp 1024 1086 1119
mp 1019 1020 1120
intro 1121
gen 1122
gen 1123
mp 169 1014 1124
intro 1125
= 1 5
imp 1127 44
spec 147 1 275
spec 146 5 1129
imp 565 559
spec 143 5 275
spec 1131 1 1132
mp 137 1133 275
mp 141 1130 1134
spec 444 1 445
refl 1
law 1137
subst 1127 1 5 275 1138
mp 54 1136 1139
mp 58 275 1140
intro 1141
mp 1128 1135 1142
intro 1143
gen 1144
gen 1145
mp 166 1126 1146
intro 1147
imp 52 158
spec 112 0 275
spec 1149 1 1150
mp 52 1151 532
gen 1152
mp 159 1148 1153
intro 1154
= 106 17
imp 1156 44
all 1157
imp 1158 44
spec 118 5 275
imp 58 1038
imp 185 1161
spec 1107 1 1108
spec 1162 5 1163
imp 443 44
imp 1165 1038
imp 71 1166
spec 147 5 275
spec 1167 1 1168
mp 58 1169 275
mp 124 1170 275
mp 123 1164 1171
mp 141 1172 275
mp 1159 1160 1173
intro 1174
dne 1175
intro 1176
intro 1177
gen 1178
gen 1179
mp 152 1155 1180
intro 1181
spec 924 1 275
= 916 1
= 1 62
= 1 83
refl 85
law 1187
subst 1186 85 17 275 1188
refl 17
law 1190
subst 1185 17 85 1189 1191
= 916 78
= 1 17
refl 5
law 1195
subst 1194 5 130 275 1196
+ 153 356
+ 62 130
+ 77 6
= 1 1200
= 1200 1
+ 62 154
+ 77 807
= 1204 1
+ 153 63
+ 153 325
= 1207 154
refl 1206
law 1209
subst 1208 63 356 357 1210
+ 77 154
+ 153 78
= 1212 1213
+ 338 8
+ 5 511
= 1215 1216
all 1217
spec 29 62 275
spec 1218 153 1219
spec 1214 1 1220
subst 1205 1206 1198 1211 1221
= 1200 78
refl 1199
law 1224
subst 1223 130 154 899 1225
subst 1202 1203 1198 1222 1226
subst 1201 1199 1198 1227 1225
+ 153 62
+ 1229 1
+ 153 77
+ 1231 5
= 1232 1
+ 1231 1
= 1234 1213
+ 807 1
= 1236 810
all 1237
spec 23 153 275
spec 1238 62 1239
spec 1235 1 1240
subst 1233 1206 1198 1211 1241
= 916 13
= 915 1
spec 348 153 349
= 1 1045
= 1045 1
s 415
s 470
= 1249 130
add0 62
law 1251
refl 1248
law 1253
subst 1250 415 62 1252 1254
addS 62 0
law 1256
subst 1247 1248 180 1255 1257
refl 1029
law 1259
subst 1246 1029 180 1258 1260
subst 1244 1029 1229 1245 1261
refl 181
law 1263
subst 1243 180 1229 1262 1264
subst 1184 1230 1198 1242 1265
subst 1184 1198 1199 1228 1266
subst 1193 130 5 1197 1267
subst 1184 85 17 1192 1268
mp 182 1183 1269
intro 1270
mp 926 275 1271
intro 1272
gen 1273
mp 133 551 1274
intro 1275
dne 1276
mp 185 275 1277
intro 1278
= 62 1
= 62 63
subst 1127 1 0 275 1138
= 1 415
add0 17
law 1284
refl 405
law 1286
subst 1283 405 17 1285 1287
subst 1281 0 1 1282 1288
subst 1280 25 5 275 1289
mp 32 275 1290
intro 1291
dne 1292
mp 185 275 1293
intro 1294
mp 129 1279 1295
intro 1296
dne 1297
mp 185 275 1298
intro 1299
gen 1300
mp 57 275 1301
intro 1302
dne 1303
intro 1304
intro 1305
gen 1306
gen 1307
mp 148 1182 1308
intro 1309
= 8 105
imp 1311 44
all 1312
imp 1313 44
imp 170 1314
all 1315
imp 143 1316
all 1317
imp 52 44
imp 1319 211
all 1320
ind 143
mp 52 275 532
intro 1323
dne 1324
intro 1325
gen 1326
mp 1321 1322 1327
= 25 180
imp 1329 44
all 1330
imp 1331 44
= 8 915
imp 1333 44
all 1334
imp 1335 44
spec 112 1 275
spec 111 17 1337
imp 434 44
= 8 77
imp 1340 44
all 1341
imp 1342 44
imp 1339 1343
spec 1344 1 275
= 922 6
imp 1346 44
all 1347
imp 1348 44
imp 434 1349
spec 112 17 275
spec 1350 1 1351
mp 71 1352 275
subst 1104 130 5 1197 1353
mp 185 275 1354
intro 1355
mp 565 1345 1356
mp 559 1338 1357
subst 1336 130 5 1197 1358
mp 1332 275 1359
intro 1360
gen 1361
mp 133 551 1362
intro 1363
dne 1364
mp 1314 275 1365
intro 1366
= 8 180
imp 1368 44
all 1369
imp 1370 44
spec 52 6 275
subst 1371 0 1 1282 1372
mp 1314 275 1373
intro 1374
mp 129 1367 1375
intro 1376
dne 1377
intro 1378
gen 1379
intro 1380
gen 1381
mp 1318 1328 1382
mp 144 1310 1383
intro 1384
= 6 130
imp 1386 44
all 1387
imp 1388 44
imp 195 1389
imp 135 1390
all 1391
= 0 0
imp 1393 44
imp 778 44
all 1395
imp 1396 44
imp 1394 1397
ind 135
refl 0
law 1400
mp 1393 275 1401
intro 1402
dne 1403
intro 1404
mp 1398 1399 1405
= 130 130
spec 1387 1 275
mp 1407 1408 792
intro 1409
intro 1410
intro 1411
gen 1412
mp 1392 1406 1413
mp 136 1385 1414
intro 1415
mp 123 1164 275
spec 59 5 704
subst 1194 5 1 275 1196
mp 1127 1418 1419
mp 141 1417 1420
mp 1159 1160 1421
intro 1422
intro 1423
gen 1424
gen 1425
mp 127 1416 1426
intro 1427
nz 1
law 1429
= 190 438
+ 1 6
= 1432 884
= 6 0
imp 1433 1434
+ 1 105
= 1436 13
= 105 5
imp 1437 1438
all 1439
spec 41 130 275
spec 1440 0 1441
spec 1435 5 1442
+ 105 5
= 1444 1
subst 1445 5 438 452 275
= 1 1444
+ 153 17
+ 1448 5
= 1449 1
+ 1448 1
= 1451 867
spec 1238 5 1239
spec 1452 1 1453
subst 1450 810 801 865 1454
= 1444 13
refl 7
law 1457
subst 1456 6 807 1080 1458
subst 1445 1236 801 1455 1459
subst 1447 7 801 1460 1458
subst 800 801 7 1461 903
subst 800 7 438 1446 1462
mp 1431 1443 1463
mp 194 1430 1464
mp 44 275 1465
intro 1466
gen 1467
mp 116 275 1468
intro 1469
dne 1470
intro 1471
gen 1472
mp 119 1428 1473
intro 1474
spec 1092 1 275
= 909 130
refl 25
law 1478
subst 616 25 5 275 1479
subst 1194 5 25 1480 1196
+ 153 37
= 1 174
= 174 1
+ 37 153
+ 587 153
= 1486 1
+ 1 1448
spec 811 17 813
+ 1 817
+ 5 1029
= 1491 8
spec 613 153 614
refl 1490
law 1494
subst 1492 817 1448 1493 1495
= 623 870
spec 22 17 828
spec 1497 153 1498
subst 1487 1490 1488 1496 1499
subst 1487 1488 1482 1489 1500
s 37
= 1 1486
+ 37 0
s 1504
+ 587 0
s 1506
= 1507 130
add0 37
law 1509
refl 1505
law 1511
subst 1508 1504 37 1510 1512
addS 37 0
law 1514
subst 1487 1505 1502 1513 1515
refl 1485
law 1517
subst 1503 1485 1502 1516 1518
= 174 130
refl 980
law 1521
subst 1520 25 37 615 1522
subst 1484 1502 1485 1519 1523
subst 1484 1485 1482 1501 1524
subst 1483 980 1482 1525 1522
+ 1229 5
= 1527 1
+ 153 85
= 1529 154
refl 867
law 1531
subst 1530 25 37 615 1532
= 1230 1206
spec 1238 17 1239
spec 1534 1 1535
subst 1528 867 1482 1533 1536
= 909 13
= 180 1
= 1 1029
= 1029 1
= 1248 130
refl 1069
law 1543
subst 1542 405 17 1285 1544
addS 17 0
law 1546
subst 1541 1069 105 1545 1547
refl 817
law 1549
subst 1540 817 105 1548 1550
subst 1539 817 1448 1493 1551
refl 106
law 1553
subst 1538 105 1448 1552 1554
subst 985 1451 1482 1537 1555
subst 985 1482 980 1526 1556
subst 1477 25 5 1481 1557
mp 107 1476 1558
intro 1559
mp 1094 275 1560
intro 1561
gen 1562
mp 57 275 1563
intro 1564
dne 1565
intro 1566
gen 1567
gen 1568
mp 113 1475 1569
intro 1570
spec 80 1 275
+ 63 5
= 1573 18
= 592 63
= 325 62
imp 1575 1576
= 517 8
= 516 5
imp 1578 1579
all 1580
spec 35 63 275
spec 1581 17 1582
spec 1577 5 1583
+ 325 17
= 1585 1
+ 1 587
+ 83 5
= 1 1588
= 1588 1
+ 642 5
= 1591 1
+ 5 356
spec 872 1 873
spec 27 62 1594
+ 17 325
= 1596 25
refl 870
law 1598
subst 1597 63 356 357 1599
+ 17 78
= 643 1601
= 96 869
all 1603
spec 23 5 275
spec 1604 62 1605
spec 1602 1 1606
subst 1592 870 1593 1600 1607
subst 1592 1593 1587 1595 1608
= 1588 13
spec 348 5 349
refl 96
law 1612
subst 1610 85 587 1611 1613
subst 1590 623 1587 1609 1614
subst 1589 96 1587 1615 1613
+ 356 5
+ 316 17
= 1618 1
+ 1 85
+ 5 83
= 1621 8
refl 1620
law 1623
subst 1622 85 587 1611 1624
+ 316 1
+ 5 78
= 1626 1627
spec 22 62 828
spec 1628 5 1629
subst 1619 1620 1587 1625 1630
= 1585 37
refl 1573
law 1633
subst 1632 63 356 357 1634
subst 1586 1617 1587 1631 1635
subst 1586 1587 96 1616 1636
subst 1586 96 18 275 1637
mp 1574 1584 1638
mp 64 1572 1639
intro 1640
mp 82 275 1641
intro 1642
gen 1643
mp 99 275 1644
intro 1645
dne 1646
intro 1647
gen 1648
gen 1649
gen 1650
mp 104 1571 1651
intro 1652
+ 338 62
+ 1654 1
= 1655 83
imp 1656 44
all 1657
imp 1658 44
v n6
+ 1660 77
+ 1661 1
= 1662 1654
imp 1663 44
all 1664
imp 1665 44
+ 1654 8
= 1667 83
spec 1664 8 275
+ 1661 18
= 1670 356
+ 338 5
= 1 338
+ 1660 17
= 1 1674
refl 1672
law 1676
subst 1675 1672 77 275 1677
refl 77
law 1679
subst 1673 77 1672 1678 1680
+ 1674 1
= 1670 1682
subst 358 63 17 275 360
subst 1185 17 63 1684 1191
= 1670 1
+ 62 338
+ 5 1687
+ 1 1688
+ 1672 63
+ 1674 325
= 1 1691
= 1691 1
+ 5 338
+ 1694 356
+ 17 1660
+ 1696 316
= 1697 1
+ 1 1687
+ 5 1699
spec 27 1687 1594
+ 338 356
+ 5 1702
+ 1660 316
+ 17 1704
= 1705 25
= 1704 1
+ 1 1654
+ 5 1661
= 1709 8
+ 1660 1
+ 1 1660
= 1711 1712
spec 15 338 275
spec 1713 62 1714
refl 1708
law 1716
subst 1710 1654 1687 1715 1717
+ 1660 8
+ 5 1711
= 1719 1720
v n7
+ 1722 8
+ 1722 1
+ 5 1724
= 1723 1725
all 1726
spec 29 338 275
spec 1727 1 1728
spec 1721 62 1729
subst 1707 1708 1699 1718 1730
refl 1703
law 1732
subst 1706 1702 1699 1731 1733
+ 1696 1
+ 17 1711
= 1735 1736
spec 1604 338 1605
spec 1737 356 1738
subst 1698 1703 1700 1734 1739
subst 1698 1700 1689 1701 1740
+ 1694 63
+ 1696 325
= 1743 1735
refl 1742
law 1745
subst 1744 63 356 357 1746
+ 1 325
= 1691 1748
spec 1713 5 1714
refl 1690
law 1751
subst 1749 1672 1694 1750 1752
subst 1693 1742 1695 1747 1753
subst 1693 1695 1689 1741 1754
subst 1692 1690 1689 1755 1752
+ 1687 13
+ 77 1660
+ 1758 602
= 1759 1
+ 1 1694
+ 62 1761
+ 5 1696
+ 77 1763
= 1764 1
+ 62 1694
+ 1 1766
+ 77 1696
+ 5 1768
= 1769 8
+ 77 25
= 1771 1601
spec 1218 5 1219
spec 1772 338 1773
refl 1767
law 1775
subst 1770 1766 1688 1774 1776
+ 77 8
= 1778 1627
spec 1218 1 1219
spec 1779 1694 1780
subst 1765 1767 1689 1777 1781
+ 338 13
+ 62 1783
+ 1660 602
+ 77 1785
= 1786 78
= 1785 1
+ 1 1672
+ 5 1674
= 1790 8
refl 1789
law 1792
subst 1791 1672 1694 1750 1793
spec 1721 5 1729
subst 1788 1789 1761 1794 1795
refl 1784
law 1797
subst 1787 1783 1761 1796 1798
+ 1758 1
+ 77 1711
= 1800 1801
+ 1672 1
= 1803 1215
all 1804
spec 23 62 275
spec 1805 338 1806
spec 1802 13 1807
subst 1760 1784 1762 1799 1808
subst 1760 1762 1689 1782 1809
+ 1687 8
+ 1758 18
= 1812 1800
refl 1811
law 1814
subst 1813 8 13 852 1815
+ 1 18
= 1670 1817
refl 1667
law 1819
subst 1818 1654 1687 1715 1820
subst 1686 1811 1757 1816 1821
subst 1686 1757 1689 1810 1822
subst 1686 1689 1690 1756 1823
subst 1683 63 17 1685 1824
subst 1671 1672 77 1681 1825
mp 1668 1669 1826
intro 1827
mp 1666 275 1828
intro 1829
gen 1830
mp 66 275 1831
intro 1832
dne 1833
mp 1659 275 1834
intro 1835
gen 1836
mp 81 275 1837
intro 1838
dne 1839
intro 1840
intro 1841
gen 1842
gen 1843
gen 1844
gen 1845
mp 95 1653 1846
intro 1847
= 1778 17
spec 513 8 275
+ 338 18
= 1851 1
= 1851 13
= 1 77
= 1 516
refl 325
law 1856
subst 1855 325 62 275 1857
refl 62
law 1859
subst 1854 62 325 1858 1860
+ 1 316
+ 516 5
= 1 1863
= 1863 1
+ 339 5
= 1866 1
+ 5 347
spec 27 77 1594
+ 17 1672
= 1870 25
+ 1 338
= 511 1872
spec 15 77 275
spec 1873 1 1874
refl 1627
law 1876
subst 1871 78 347 1875 1877
+ 339 1
+ 17 511
= 1879 1880
spec 1604 77 1605
spec 1881 1 1882
subst 1867 1627 1868 1878 1883
subst 1867 1868 1862 1869 1884
= 1863 13
spec 1873 5 1874
refl 592
law 1888
subst 1886 325 316 1887 1889
subst 1865 1626 1862 1885 1890
subst 1864 592 1862 1891 1889
+ 77 13
+ 338 602
= 1894 1
+ 5 516
= 1896 8
refl 1748
law 1898
subst 1897 325 316 1887 1899
all 1721
spec 29 77 275
spec 1901 1 1902
spec 1217 5 1903
subst 1895 1748 1862 1900 1904
= 1851 511
refl 1778
law 1907
subst 1906 8 13 852 1908
subst 1852 1893 1862 1905 1909
subst 1852 1862 592 1892 1910
subst 1853 325 62 1861 1911
subst 1852 63 17 1685 1912
mp 1849 1850 1913
intro 1914
mp 515 275 1915
intro 1916
gen 1917
mp 66 275 1918
intro 1919
dne 1920
mp 430 275 1921
intro 1922
gen 1923
mp 66 275 1924
intro 1925
dne 1926
intro 1927
intro 1928
gen 1929
gen 1930
gen 1931
mp 76 1848 1932
intro 1933
= 438 1
spec 56 0 275
= 405 1
subst 1937 5 1 275 449
mp 1935 1936 1938
intro 1939
intro 1940
gen 1941
gen 1942
mp 61 1934 1943
intro 1944
spec 50 1 275
mp 3 1946 707
intro 1947
gen 1948
mp 53 1945 1949
intro 1950
= 884 1
spec 45 0 275
mp 1952 1953 889
intro 1954
gen 1955
mp 48 1951 1956
intro 1957
= 63 25
= 62 17
imp 1959 1960
= 78 8
= 77 5
imp 1962 1963
all 1964
spec 35 17 275
spec 1965 5 1966
spec 1961 1 1967
= 85 1
spec 14 5 880
subst 641 13 8 1970 275
subst 1969 37 8 1971 615
mp 31 1968 1972
intro 1973
gen 1974
gen 1975
gen 1976
mp 42 1958 1977
intro 1978
+ 17 130
= 1980 190
imp 1981 32
imp 33 1982
all 1983
= 438 884
imp 1985 54
ind 33
subst 1937 884 1 889 275
subst 443 438 1 1988 452
intro 1989
mp 1986 1987 1990
= 980 9
inj 25 8
law 1993
+ 62 6
= 1995 1
addS 5 1
law 1997
subst 1996 190 9 1998 275
= 1 1995
addS 17 1
law 2001
refl 1980
law 2003
subst 2000 1980 980 2002 2004
subst 1484 1980 9 1999 2005
mp 1992 1994 2006
mp 31 275 2007
intro 2008
intro 2009
gen 2010
mp 1984 1991 2011
gen 2012
gen 2013
mp 36 1979 2014
intro 2015
+ 62 18
= 2017 1
+ 229 5
= 2019 1
+ 17 63
= 586 2021
spec 1604 17 1605
spec 2022 1 2023
= 2019 13
refl 19
law 2026
subst 2025 18 602 617 2027
subst 2020 826 26 2024 2028
= 1 2019
+ 62 25
= 463 2031
= 592 1778
all 2033
spec 23 17 275
spec 2034 5 2035
spec 2032 1 2036
subst 2030 19 20 2037 2027
subst 2018 19 26 2029 2038
gen 2039
gen 2040
gen 2041
mp 30 2016 2042
intro 2043
+ 18 130
+ 17 190
= 2045 2046
imp 21 2047
all 2048
+ 8 0
+ 5 884
= 2050 2051
ind 21
+ 18 0
= 2054 1
= 1 438
refl 884
law 2057
subst 2056 884 1 889 2058
subst 204 1 884 2059 541
add0 8
law 2061
subst 2055 8 2051 2060 2062
mp 2052 2053 2063
+ 229 6
= 2065 1
s 19
s 2019
= 2068 1
s 20
s 2017
= 2071 1
+ 17 9
+ 62 222
= 2074 63
= 1 799
subst 2076 190 9 1998 901
refl 2073
law 2078
subst 2075 9 190 2077 2079
= 1 2074
addS 17 8
law 2082
subst 2081 2073 2070 2083 2079
subst 2072 2073 2046 2080 2084
= 2068 130
refl 2067
law 2087
subst 2086 19 20 275 2088
subst 2069 2070 2046 2085 2089
addS 18 1
law 2091
subst 2066 2067 2046 2090 2092
intro 2093
gen 2094
mp 2049 2064 2095
gen 2096
gen 2097
mp 24 2044 2098
intro 2099
+ 130 5
= 190 2101
imp 14 2102
all 2103
= 884 2
ind 14
subst 1935 1 2 710 889
mp 2105 2106 2107
+ 6 17
= 1 2109
spec 11 1 275
spec 10 5 2111
refl 2101
law 2113
subst 2110 2101 833 2112 2114
subst 851 8 13 275 854
subst 803 833 2101 2115 2116
subst 800 9 2101 2117 1998
intro 2118
gen 2119
mp 2104 2108 2120
gen 2121
mp 16 2100 2122
intro 2123
+ 6 130
s 190
= 2125 2126
imp 10 2127
all 2128
+ 130 0
= 2130 885
ind 10
+ 6 0
= 2133 1
subst 1386 1 884 2059 792
add0 130
law 2136
subst 2134 130 885 2135 2137
mp 2131 2132 2138
+ 105 6
= 2140 1
s 7
s 1444
= 2143 1
s 9
s 222
= 2146 130
refl 2145
law 2148
subst 2147 9 190 2077 2149
= 2143 130
refl 2142
law 2152
subst 2151 7 9 275 2153
subst 2144 2145 2126 2150 2154
addS 6 1
law 2156
subst 2141 2142 2126 2155 2157
intro 2158
gen 2159
mp 2129 2139 2160
gen 2161
mp 12 2124 2162
intro 2163
+ 0 130
= 2165 130
imp 3 2166
all 2167
+ 0 0
= 2169 0
ind 3
add0 0
law 2172
mp 2170 2171 2173
+ 0 6
= 2175 1
s 2
s 678
= 2178 130
refl 2177
law 2180
subst 2179 2 1 275 2181
addS 0 1
law 2183
subst 2176 2177 130 2182 2184
intro 2185
gen 2186
mp 2168 2174 2187
mp 4 2164 2188"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False) → (n0 = (Nat.succ n1)))))) → ((((∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((n0 = (Nat.succ n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (n0 + n1))) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((n2 = (n0 + n3)) → False)) → False) → False)) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((∃ n2 : Nat, ((n0 + n2) = n1)) → False) → (n0 = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (n0 = (Nat.succ n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (n0 + n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (n2 = (n0 + n3)))))))))) :=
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
