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
+ 26 2
= 82 40
imp 83 10
all 84
imp 85 10
s 33
+ 87 2
= 88 26
imp 89 10
all 90
imp 91 10
v n5
s 93
+ 94 2
v n11
* 87 96
s 97
= 95 98
imp 99 10
all 100
imp 101 10
v n12
* 2 98
+ 104 93
= 103 105
imp 106 10
all 107
imp 108 10
imp 109 10
imp 102 110
imp 111 10
+ 5 2
v n9
* 87 114
s 115
= 113 116
imp 117 10
all 118
imp 119 10
v n10
* 2 116
+ 122 4
= 121 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 120 128
imp 129 10
s 26
* 131 96
s 132
= 3 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 0
= 103 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 96
imp 147 10
all 148
imp 149 10
v n14
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n15
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 103
s 168
= 32 169
imp 170 10
all 171
imp 172 10
v n13
* 2 169
+ 175 6
= 174 176
imp 177 10
all 178
imp 179 10
imp 180 10
imp 173 181
imp 182 10
+ 14 6
s 184
+ 185 2
s 1
* 187 151
s 188
= 186 189
imp 190 10
all 191
imp 192 10
* 2 189
+ 194 184
= 158 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 193 200
imp 201 10
imp 183 202
imp 167 203
imp 150 204
all 205
all 206
all 207
= 25 4
imp 209 10
all 210
imp 211 10
+ 4 6
+ 14 2
= 213 214
imp 215 10
imp 212 216
imp 208 217
imp 146 218
imp 130 219
imp 112 220
imp 92 221
imp 86 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
all 230
all 231
all 232
all 233
all 234
imp 235 10
imp 81 236
imp 237 10"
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
= 562 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
= 128 512
imp 733 89
all 734
imp 735 89
+ 563 1
= 737 127
imp 738 89
all 739
imp 740 89
v n9
* 563 742
s 743
= 665 744
imp 745 89
all 746
imp 747 89
v n10
* 1 744
+ 750 112
= 749 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 748 756
imp 757 89
* 563 519
s 759
= 169 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 17
= 690 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
* 561 742
s 774
= 7 775
imp 776 89
all 777
imp 778 89
* 1 775
+ 780 5
= 749 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 779 786
imp 787 89
= 665 742
imp 789 89
all 790
imp 791 89
v n12
* 283 793
s 794
= 169 795
imp 796 89
all 797
imp 798 89
v n13
* 1 795
+ 801 17
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
* 283 749
s 810
= 7 811
imp 812 89
all 813
imp 814 89
v n11
* 1 811
+ 817 5
= 816 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 815 823
imp 824 89
s 18
+ 826 1
s 283
* 828 793
s 829
= 827 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 18
= 800 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 825 843
imp 809 844
imp 792 845
all 846
all 847
all 848
+ 112 17
+ 850 1
= 851 5
imp 852 89
all 853
imp 854 89
imp 849 855
imp 788 856
imp 773 857
imp 758 858
imp 741 859
imp 736 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
+ 512 1
= 872 690
imp 873 89
all 874
imp 875 89
s 519
+ 877 1
= 878 512
imp 879 89
all 880
imp 881 89
* 877 816
s 883
= 737 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 364
= 793 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
* 877 742
s 898
= 562 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 127
= 749 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
s 512
* 913 816
s 914
= 665 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 793 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 665 816
imp 929 89
all 930
imp 931 89
v n14
* 283 933
s 934
= 169 935
imp 936 89
all 937
imp 938 89
v n15
* 1 935
+ 941 17
= 940 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 939 947
imp 948 89
= 7 795
imp 950 89
all 951
imp 952 89
+ 801 5
= 800 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
* 828 933
s 962
= 827 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 18
= 940 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 961 976
imp 949 977
imp 932 978
all 979
all 980
all 981
= 169 127
imp 983 89
all 984
imp 985 89
+ 127 5
= 987 25
imp 988 89
imp 986 989
imp 982 990
imp 928 991
imp 912 992
imp 897 993
imp 882 994
imp 876 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
hyp
mp 716 1009 1009
mp 1008 1010 1009
intro 1011
intro 1012
+ 364 17
s 1014
+ 1015 1
= 1016 135
imp 1017 89
all 1018
imp 1019 89
+ 512 112
s 1021
+ 1022 1
= 1023 5
imp 1024 89
all 1025
imp 1026 89
= 1014 1
imp 1028 89
imp 1027 1029
spec 189 987 1009
spec 1030 25 1031
= 113 135
imp 1033 89
all 1034
imp 1035 89
= 1016 112
imp 1037 89
all 1038
imp 1039 89
= 1023 127
imp 1041 89
all 1042
imp 1043 89
imp 635 1027
imp 1044 1045
+ 519 127
s 1047
+ 1048 1
= 1049 17
imp 1050 89
all 1051
imp 1052 89
= 1049 5
imp 1054 89
all 1055
imp 1056 89
imp 108 1057
imp 1053 1058
all 1059
s 987
spec 125 1061 1009
spec 1060 17 1062
spec 1046 25 1063
+ 364 127
+ 1065 1
= 1066 112
imp 1067 89
all 1068
imp 1069 89
= 1016 1065
imp 1071 89
all 1072
imp 1073 89
+ 512 364
= 1023 1075
imp 1076 89
all 1077
imp 1078 89
+ 1075 1
= 1080 5
imp 1081 89
all 1082
imp 1083 89
imp 1084 1027
imp 1079 1085
+ 127 112
spec 1060 1087 1062
spec 1086 17 1088
+ 17 364
s 1090
+ 1091 1
= 1092 1065
imp 1093 89
all 1094
imp 1095 89
= 1016 1091
imp 1097 89
all 1098
imp 1099 89
+ 112 512
s 1101
= 1023 1102
imp 1103 89
all 1104
imp 1105 89
+ 1102 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
imp 1111 1027
imp 1106 1112
+ 5 127
s 1114
spec 1060 1115 1062
spec 1113 1087 1116
= 1061 1115
= 1015 1
imp 1119 1027
spec 110 1061 1009
spec 1120 1115 1121
+ 51 1114
= 1 1091
= 1091 1
+ 1114 51
+ 1090 51
= 1127 1
+ 51 127
+ 5 1129
+ 17 216
+ 51 25
= 1131 1132
+ 112 8
+ 5 113
= 1134 1135
all 1136
spec 34 5 1009
spec 1137 51 1138
spec 1133 127 1139
+ 127 51
+ 5 1141
+ 364 51
+ 17 1143
= 1144 25
+ 364 1
+ 1 364
= 1146 1147
spec 15 127 1009
spec 1148 51 1149
refl 1142
law 1151
subst 1145 1141 1129 1150 1152
+ 1090 1
+ 17 1146
= 1154 1155
= 159 1134
all 1157
spec 23 5 1009
spec 1158 127 1159
spec 1156 51 1160
subst 1128 1142 1130 1153 1161
subst 1128 1130 1123 1140 1162
= 1 1127
+ 1114 0
s 1165
+ 1090 0
s 1167
= 1168 193
add0 1114
law 1170
refl 1166
law 1172
subst 1169 1165 1114 1171 1173
addS 1114 0
law 1175
subst 1128 1166 1115 1174 1176
refl 1126
law 1178
subst 1164 1126 1115 1177 1179
subst 1125 1126 1123 1163 1180
refl 1115
law 1182
subst 1124 1115 1123 1181 1183
= 1015 193
spec 1148 5 1149
refl 1061
law 1187
subst 1185 987 1114 1186 1188
subst 1119 1115 1126 1180 1189
subst 1119 1126 1123 1163 1190
subst 1119 1123 1115 1184 1191
mp 1118 1122 1192
mp 1100 1117 1193
+ 127 364
+ 1195 1
= 1196 1065
imp 1197 89
all 1198
imp 1199 89
= 1092 1195
imp 1201 89
all 1202
imp 1203 89
+ 364 512
= 1107 1205
imp 1206 89
all 1207
imp 1208 89
+ 1205 1
= 1210 5
imp 1211 89
all 1212
imp 1213 89
imp 1214 1111
imp 1209 1215
+ 127 519
s 1217
+ 1218 1
= 1219 17
imp 1220 89
all 1221
imp 1222 89
= 1219 5
imp 1224 89
all 1225
imp 1226 89
imp 108 1227
imp 1223 1228
all 1229
+ 112 127
spec 125 1115 1009
spec 1230 1231 1232
spec 1216 1087 1233
= 1146 364
imp 1235 89
all 1236
imp 1237 89
= 665 364
imp 1239 89
all 1240
imp 1241 89
= 872 5
imp 1243 89
all 1244
imp 1245 89
= 1107 475
imp 1247 89
all 1248
imp 1249 89
imp 1246 1250
imp 1242 1251
= 562 512
imp 1253 89
all 1254
imp 1255 89
+ 512 5
= 722 1257
imp 1258 89
all 1259
imp 1260 89
imp 108 1261
imp 1256 1262
all 1263
= 737 112
imp 1265 89
all 1266
imp 1267 89
imp 108 1020
imp 1268 1269
all 1270
all 1271
spec 731 5 1009
spec 1272 112 1273
spec 1264 127 1274
spec 1252 127 1275
mp 986 1276 1009
spec 92 127 1009
mp 1238 1277 1278
mp 1204 1234 1279
= 1231 1087
= 1195 1
imp 1282 1214
spec 110 1231 1009
spec 1283 1087 1284
= 1 1065
spec 1148 112 1149
refl 1087
law 1288
subst 1286 1087 1231 1287 1289
mp 1281 1285 1290
mp 1200 1280 1291
mp 1096 1194 1292
mp 1074 1089 1293
+ 519 1
= 1295 742
imp 1296 89
all 1297
imp 1298 89
s 690
+ 1300 1
= 1301 519
imp 1302 89
all 1303
imp 1304 89
+ 913 1
* 1300 793
s 1307
= 1306 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 512
= 800 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
* 1300 749
s 1322
= 737 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 364
= 816 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
* 877 793
s 1337
= 7 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 5
= 800 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
= 665 793
imp 1352 89
all 1353
imp 1354 89
* 283 940
s 1356
= 169 1357
imp 1358 89
all 1359
imp 1360 89
v n16
* 1 1357
+ 1363 17
= 1362 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1361 1369
imp 1370 89
* 283 800
s 1372
= 7 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 5
= 933 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
* 828 940
s 1387
= 827 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 18
= 1362 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1386 1401
imp 1371 1402
imp 1355 1403
all 1404
all 1405
all 1406
imp 1407 1084
imp 1351 1408
imp 1336 1409
imp 1321 1410
imp 1305 1411
imp 1299 1412
+ 690 1
= 1414 749
imp 1415 89
all 1416
imp 1417 89
s 742
+ 1419 1
= 1420 690
imp 1421 89
all 1422
imp 1423 89
* 1419 800
s 1425
= 878 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 519
= 933 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
* 1419 816
s 1440
= 169 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 17
= 793 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
* 1300 800
s 1455
= 7 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 5
= 933 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
= 665 800
imp 1470 89
all 1471
imp 1472 89
* 283 1362
s 1474
= 169 1475
imp 1476 89
all 1477
imp 1478 89
v n17
* 1 1475
+ 1481 17
= 1480 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1479 1487
imp 1488 89
= 7 935
imp 1490 89
all 1491
imp 1492 89
+ 941 5
= 940 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
* 828 1362
s 1502
= 827 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 18
= 1480 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
imp 1501 1516
imp 1489 1517
imp 1473 1518
all 1519
all 1520
all 1521
+ 519 17
+ 1523 1
= 1524 5
imp 1525 89
all 1526
imp 1527 89
imp 1522 1528
imp 1469 1529
imp 1454 1530
imp 1439 1531
imp 1424 1532
imp 1418 1533
all 1534
+ 742 1
= 1536 816
imp 1537 89
all 1538
imp 1539 89
s 749
+ 1541 1
= 1542 742
imp 1543 89
all 1544
imp 1545 89
* 1541 933
s 1547
= 665 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 112
= 940 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
* 1541 793
s 1562
= 169 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 17
= 800 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
* 1419 933
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 940 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
= 665 933
imp 1592 89
all 1593
imp 1594 89
* 283 1480
s 1596
= 169 1597
imp 1598 89
all 1599
imp 1600 89
v n18
* 1 1597
+ 1603 17
= 1602 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1601 1609
imp 1610 89
= 7 1357
imp 1612 89
all 1613
imp 1614 89
+ 1363 5
= 1362 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
* 828 1480
s 1624
= 827 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 18
= 1602 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1623 1638
imp 1611 1639
imp 1595 1640
all 1641
all 1642
all 1643
imp 1644 855
imp 1591 1645
imp 1576 1646
imp 1561 1647
imp 1546 1648
imp 1540 1649
all 1650
all 1651
= 128 793
imp 1653 89
all 1654
imp 1655 89
s 816
+ 1657 1
= 1658 127
imp 1659 89
all 1660
imp 1661 89
* 1657 940
s 1663
= 665 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 112
= 1362 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
* 1657 800
s 1678
= 169 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 17
= 933 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
* 561 940
s 1693
= 7 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 5
= 1362 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
= 665 940
imp 1708 89
all 1709
imp 1710 89
* 283 1602
s 1712
= 169 1713
imp 1714 89
all 1715
imp 1716 89
v n19
* 1 1713
+ 1719 17
= 1718 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1717 1725
imp 1726 89
= 7 1475
imp 1728 89
all 1729
imp 1730 89
+ 1481 5
= 1480 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
* 828 1602
s 1740
= 827 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 18
= 1718 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1739 1754
imp 1727 1755
imp 1711 1756
all 1757
all 1758
all 1759
imp 1760 855
imp 1707 1761
imp 1692 1762
imp 1677 1763
imp 1662 1764
imp 1656 1765
all 1766
all 1767
all 1768
= 128 800
imp 1770 89
all 1771
imp 1772 89
* 563 1362
s 1774
= 665 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 112
= 1480 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
* 563 933
s 1789
= 169 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 17
= 940 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
* 561 1362
s 1804
= 7 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 5
= 1480 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
= 665 1362
imp 1819 89
all 1820
imp 1821 89
* 283 1718
s 1823
= 169 1824
imp 1825 89
all 1826
imp 1827 89
v n20
* 1 1824
+ 1830 17
= 1829 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1828 1836
imp 1837 89
= 7 1597
imp 1839 89
all 1840
imp 1841 89
+ 1603 5
= 1602 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
* 828 1718
s 1851
= 827 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 18
= 1829 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1850 1865
imp 1838 1866
imp 1822 1867
all 1868
all 1869
all 1870
imp 1871 855
imp 1818 1872
imp 1803 1873
imp 1788 1874
imp 741 1875
imp 1773 1876
all 1877
all 1878
all 1879
all 1880
* 563 1480
s 1882
= 665 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 112
= 1602 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
* 563 940
s 1897
= 169 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 17
= 1362 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
* 561 1480
s 1912
= 7 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 5
= 1602 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
* 283 1829
s 1927
= 169 1928
imp 1929 89
all 1930
imp 1931 89
v n21
* 1 1928
+ 1934 17
= 1933 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1932 1940
imp 1941 89
= 7 1713
imp 1943 89
all 1944
imp 1945 89
+ 1719 5
= 1718 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
* 828 1829
s 1955
= 827 1956
imp 1957 89
all 1958
imp 1959 89
* 1 1956
+ 1961 18
= 1933 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1960 1967
imp 1968 89
imp 1954 1969
imp 1942 1970
imp 792 1971
all 1972
all 1973
all 1974
imp 1975 855
imp 1926 1976
imp 1911 1977
imp 1896 1978
imp 741 1979
imp 736 1980
all 1981
all 1982
all 1983
all 1984
all 1985
* 563 1602
s 1987
= 665 1988
imp 1989 89
all 1990
imp 1991 89
* 1 1988
+ 1993 112
= 1718 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1992 1999
imp 2000 89
= 1480 766
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 764 2006
imp 2007 89
* 561 1602
s 2009
= 7 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 5
= 1718 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
* 283 1933
s 2024
= 169 2025
imp 2026 89
all 2027
imp 2028 89
v n22
* 1 2025
+ 2031 17
= 2030 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2029 2037
imp 2038 89
= 1829 818
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 815 2044
imp 2045 89
* 828 1933
s 2047
= 827 2048
imp 2049 89
all 2050
imp 2051 89
* 1 2048
+ 2053 18
= 2030 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
imp 2046 2061
imp 2039 2062
imp 792 2063
all 2064
all 2065
all 2066
imp 2067 855
imp 2023 2068
imp 2008 2069
imp 2001 2070
imp 741 2071
imp 736 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
* 563 1718
s 2080
= 665 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 112
= 1829 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
* 561 1718
s 2095
= 7 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 5
= 1829 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 283 2030
s 2110
= 169 2111
imp 2112 89
all 2113
imp 2114 89
v n23
* 1 2111
+ 2117 17
= 2116 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2115 2123
imp 2124 89
* 828 2030
s 2126
= 827 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 18
= 2116 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
imp 825 2140
imp 2125 2141
imp 792 2142
all 2143
all 2144
all 2145
imp 2146 855
imp 2109 2147
imp 773 2148
imp 2094 2149
imp 741 2150
imp 736 2151
all 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
= 1933 751
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 748 2164
imp 2165 89
= 1933 781
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 779 2171
imp 2172 89
v n24
= 2174 802
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 799 2179
imp 2180 89
= 2174 836
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 834 2186
imp 2187 89
imp 825 2188
imp 2181 2189
imp 792 2190
all 2191
all 2192
all 2193
imp 2194 855
imp 2173 2195
imp 773 2196
imp 2166 2197
imp 741 2198
imp 736 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
all 2207
spec 870 816 1009
spec 2208 749 2209
spec 2159 742 2210
spec 2079 690 2211
spec 1986 519 2212
spec 1881 512 2213
spec 1769 364 2214
spec 1652 127 2215
spec 1535 112 2216
spec 1413 17 2217
mp 876 2218 1009
mp 882 2219 1009
mp 897 2220 1009
mp 912 2221 1009
mp 928 2222 1009
mp 982 2223 1009
mp 1070 1294 2224
mp 1040 1064 2225
= 25 25
spec 1034 1 1009
refl 25
law 2229
mp 2227 2228 2230
intro 2231
mp 1036 2226 2232
mp 1020 1032 2233
intro 2234
intro 2235
intro 2236
intro 2237
intro 2238
intro 2239
intro 2240
gen 2241
gen 2242
gen 2243
gen 2244
gen 2245
gen 2246
gen 2247
gen 2248
gen 2249
gen 2250
gen 2251
gen 2252
mp 1008 1013 2253
intro 2254
= 8 519
imp 2256 89
all 2257
imp 2258 89
= 562 364
imp 2260 89
all 2261
imp 2262 89
* 561 933
s 2264
= 665 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 112
= 940 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
* 561 793
s 2279
= 169 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 17
= 800 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
= 7 1790
imp 2294 89
all 2295
imp 2296 89
+ 1795 5
= 940 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 855
imp 2293 2306
imp 2278 2307
imp 2263 2308
all 2309
all 2310
all 2311
all 2312
imp 2259 2313
all 2314
= 1306 364
imp 2316 89
all 2317
imp 2318 89
* 913 749
s 2320
= 562 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 127
= 816 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
* 913 690
s 2335
= 665 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 112
= 742 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
* 563 749
s 2350
= 7 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 5
= 816 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
+ 1087 1
= 2365 5
imp 2366 89
all 2367
imp 2368 89
imp 2364 2369
imp 2349 2370
imp 2334 2371
imp 2319 2372
= 169 899
imp 2374 89
all 2375
imp 2376 89
+ 904 17
= 749 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
= 7 915
imp 2386 89
all 2387
imp 2388 89
+ 920 5
= 793 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
+ 1014 1
= 2398 5
imp 2399 89
all 2400
imp 2401 89
imp 2397 2402
imp 2385 2403
imp 897 2404
imp 882 2405
all 2406
= 665 1308
imp 2408 89
all 2409
imp 2410 89
+ 1313 112
= 800 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
= 169 1323
imp 2420 89
all 2421
imp 2422 89
+ 1328 17
= 816 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 1351 855
imp 2431 2432
imp 2419 2433
imp 1305 2434
all 2435
all 2436
= 562 690
imp 2438 89
all 2439
imp 2440 89
* 561 800
s 2442
= 665 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 112
= 933 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
* 561 816
s 2457
= 169 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 17
= 793 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 1469 855
imp 2471 2472
imp 2456 2473
imp 2441 2474
all 2475
all 2476
all 2477
spec 2314 112 1009
mp 736 2479 1009
spec 2478 127 2480
spec 2437 17 2481
spec 2407 5 2482
spec 2373 1 2483
mp 741 2484 1009
mp 758 2485 1009
mp 773 2486 1009
mp 788 2487 1009
intro 2488
= 7 519
imp 2490 89
all 2491
imp 2492 89
s 563
* 2494 933
s 2495
= 7 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 5
= 940 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 855
imp 2293 2510
imp 2278 2511
imp 567 2512
all 2513
all 2514
all 2515
all 2516
imp 2493 2517
imp 2314 2518
all 2519
= 2 512
imp 2521 89
all 2522
imp 2523 89
= 562 0
imp 2525 89
all 2526
imp 2527 89
* 51 800
s 2529
= 7 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 5
= 933 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 855
imp 2471 2544
imp 2456 2545
imp 2528 2546
all 2547
all 2548
all 2549
all 2550
imp 2524 2551
ind 2314
= 562 127
imp 2554 89
all 2555
imp 2556 89
spec 181 112 1009
= 2 127
imp 2559 89
all 2560
imp 2561 89
= 737 0
imp 2563 89
all 2564
imp 2565 89
= 737 5
imp 2567 89
all 2568
imp 2569 89
imp 97 2570
imp 2566 2571
= 1306 17
imp 2573 89
all 2574
imp 2575 89
= 1306 5
imp 2577 89
all 2578
imp 2579 89
imp 108 2580
imp 2576 2581
all 2582
spec 125 283 1009
spec 2583 0 2584
spec 2572 112 2585
mp 2528 2586 1009
spec 97 112 1009
mp 2562 2587 2588
mp 2557 2558 2589
intro 2590
dne 2591
intro 2592
intro 2593
intro 2594
intro 2595
gen 2596
gen 2597
gen 2598
gen 2599
intro 2600
mp 2552 2553 2601
* 913 940
s 2603
= 7 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 5
= 1362 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
imp 2617 89
all 2618
* 168 1362
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 1480 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 1602 318
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 307 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
all 2647
spec 335 933 1009
spec 2648 800 2649
spec 2637 127 2650
= 2365 17
imp 2652 89
all 2653
imp 2654 89
* 877 933
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 940 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 89
all 2671
* 168 940
s 2673
= 7 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 5
= 1362 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 1480 318
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 307 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
all 2700
spec 335 800 1009
spec 2701 793 2702
spec 2690 364 2703
= 364 512
imp 2705 89
= 1066 17
imp 2707 89
all 2708
imp 2709 89
= 1080 112
imp 2711 89
all 2712
imp 2713 89
imp 121 1084
imp 2714 2715
+ 519 512
+ 2717 1
= 2718 17
imp 2719 89
all 2720
imp 2721 89
= 2718 5
imp 2723 89
all 2724
imp 2725 89
imp 108 2726
imp 2722 2727
all 2728
spec 125 1087 1009
spec 2729 5 2730
spec 2716 17 2731
* 877 1362
s 2733
= 169 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 17
= 1480 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
* 913 933
s 2748
= 562 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 127
= 940 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
* 913 1362
s 2763
= 737 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 364
= 1480 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
= 1306 519
imp 2778 89
all 2779
imp 2780 89
= 878 690
imp 2782 89
all 2783
imp 2784 89
* 877 1480
s 2786
= 1306 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 512
= 1602 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
* 877 940
s 2801
= 737 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 364
= 1362 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
* 1300 1480
s 2816
= 7 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 5
= 1602 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 1084
imp 2815 2831
imp 2800 2832
imp 2785 2833
= 1301 742
imp 2835 89
all 2836
imp 2837 89
* 1300 1602
s 2839
= 878 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 519
= 1718 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
* 1300 1362
s 2854
= 169 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 17
= 1480 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
* 1419 1602
s 2869
= 7 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 5
= 1718 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 2883 1528
imp 2868 2884
imp 2853 2885
imp 2838 2886
all 2887
= 1420 749
imp 2889 89
all 2890
imp 2891 89
* 1419 1718
s 2893
= 665 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 112
= 1829 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
* 1419 1480
s 2908
= 169 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 17
= 1602 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
* 1541 1718
s 2923
= 7 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 5
= 1829 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 855
imp 2922 2938
imp 2907 2939
imp 2892 2940
all 2941
all 2942
= 562 816
imp 2944 89
all 2945
imp 2946 89
* 561 1829
s 2948
= 665 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 112
= 1933 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 169 2010
imp 2963 89
all 2964
imp 2965 89
+ 2015 17
= 1718 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
* 1657 1829
s 2975
= 7 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 5
= 1933 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 855
imp 2974 2990
imp 2962 2991
imp 2947 2992
all 2993
all 2994
all 2995
= 1295 800
imp 2997 89
all 2998
imp 2999 89
= 878 800
imp 3001 89
all 3002
imp 3003 89
= 1295 877
imp 3005 89
all 3006
imp 3007 89
= 1414 1300
imp 3009 89
all 3010
imp 3011 89
= 1301 5
imp 3013 89
all 3014
imp 3015 89
= 1414 5
imp 3017 89
all 3018
imp 3019 89
imp 3016 3020
imp 3012 3021
= 1536 17
imp 3023 89
all 3024
imp 3025 89
= 1536 5
imp 3027 89
all 3028
imp 3029 89
imp 108 3030
imp 3026 3031
all 3032
spec 125 512 1009
spec 3033 913 3034
spec 3022 793 3035
spec 102 512 1009
mp 3008 3036 3037
mp 3004 3038 1009
mp 3000 1009 3039
spec 2996 364 3040
spec 2943 127 3041
spec 2888 112 3042
spec 2834 5 3043
= 872 519
imp 3045 89
all 3046
imp 3047 89
= 1295 5
imp 3049 89
all 3050
imp 3051 89
= 512 1
imp 3053 89
= 878 5
imp 3055 89
all 3056
imp 3057 89
imp 3054 3058
imp 3052 3059
spec 210 364 1009
spec 3060 512 3061
= 1306 877
imp 3063 89
all 3064
imp 3065 89
= 878 6
imp 3067 89
all 3068
imp 3069 89
imp 3070 3052
spec 252 364 1009
spec 3071 512 3072
mp 3066 3073 1009
mp 3048 3062 3074
mp 2706 3075 1009
mp 2781 3044 3076
mp 2777 3077 1009
mp 2762 3078 1009
mp 2747 3079 1009
mp 2710 2732 3080
spec 373 1 1009
s 877
* 3083 1362
s 3084
= 665 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 112
= 1480 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
= 827 3085
imp 3099 89
all 3100
imp 3101 89
+ 3090 18
= 1480 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
s 850
+ 3111 1
s 1300
* 3113 1480
s 3114
= 3112 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 850
= 1602 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
= 7 3115
imp 3129 89
all 3130
imp 3131 89
+ 3120 5
= 1602 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
= 18 1
imp 3140 3141
imp 3128 3142
s 1419
* 3144 1602
s 3145
= 169 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 17
= 1718 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
= 7 3146
imp 3160 89
all 3161
imp 3162 89
+ 3151 5
= 1718 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 104
imp 3159 3172
all 3173
= 7 1824
imp 3175 89
all 3176
imp 3177 89
+ 1830 5
= 1829 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 104
imp 1838 3187
all 3188
all 3189
= 1933 462
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 460 3195
imp 3196 89
= 1933 617
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 616 3202
imp 3203 89
imp 3204 104
imp 3197 3205
all 3206
all 3207
all 3208
spec 630 1362 1009
spec 3209 940 3210
spec 3190 913 3211
spec 3174 8 3212
spec 3143 17 3213
= 1301 933
imp 3215 89
all 3216
imp 3217 89
= 665 2817
imp 3219 89
all 3220
imp 3221 89
+ 2822 112
= 1602 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
* 1300 940
s 3231
= 7 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 5
= 1362 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
s 135
+ 3246 1
= 3247 3115
imp 3248 89
all 3249
imp 3250 89
+ 3120 135
= 1602 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3245 3259
imp 3230 3260
imp 3218 3261
= 1420 940
imp 3263 89
all 3264
imp 3265 89
= 169 2870
imp 3267 89
all 3268
imp 3269 89
+ 2875 17
= 1718 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
* 1419 1362
s 3279
= 7 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 5
= 1480 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
= 827 3146
imp 3294 89
all 3295
imp 3296 89
+ 3151 18
= 1718 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3293 3305
imp 3278 3306
imp 3266 3307
all 3308
spec 1870 512 1009
spec 3309 5 3310
spec 3262 1 3311
mp 3004 3312 1009
mp 2747 3313 1009
mp 2670 3314 1009
mp 3110 3214 3315
mp 3098 3316 1009
mp 201 3082 3317
intro 3318
mp 375 3081 3319
mp 1070 1009 3320
intro 3321
+ 5 364
+ 3323 1
= 3324 127
imp 3325 89
all 3326
imp 3327 89
= 1 364
= 737 2734
imp 3330 89
all 3331
imp 3332 89
+ 2739 364
= 1480 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
= 1306 2817
imp 3342 89
all 3343
imp 3344 89
+ 2822 512
= 1602 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
= 364 1
imp 2830 3354
imp 3353 3355
imp 2883 104
imp 3278 3357
all 3358
spec 3190 512 3211
spec 3359 127 3360
spec 3356 5 3361
* 6 1480
s 3363
= 1306 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 512
= 1602 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
subst 3377 364 512 1009 1009
mp 3341 3362 3378
mp 2747 3379 1009
refl 127
law 3381
subst 3329 127 5 3380 3382
= 159 127
imp 3384 89
all 3385
imp 3386 89
= 1 127
= 562 2657
imp 3389 89
all 3390
imp 3391 89
+ 2662 127
= 940 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
= 737 3232
imp 3401 89
all 3402
imp 3403 89
+ 3237 364
= 1362 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3404 3410
imp 3411 89
= 127 1
imp 3245 3413
imp 3412 3414
= 169 3280
imp 3416 89
all 3417
imp 3418 89
+ 3285 17
= 1480 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3293 104
imp 3427 3428
all 3429
imp 1850 104
imp 1611 3431
all 3432
all 3433
= 1718 462
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 460 3439
imp 3440 89
= 1718 617
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 616 3446
imp 3447 89
imp 3448 104
imp 3441 3449
all 3450
all 3451
all 3452
spec 630 933 1009
spec 3453 800 3454
spec 3434 512 3455
spec 3430 112 3456
spec 3415 1 3457
* 6 940
s 3459
= 737 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 364
= 1362 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
subst 3473 364 512 1009 1009
mp 3400 3458 3474
mp 2670 3475 1009
refl 112
law 3477
subst 3388 112 1 3476 3478
spec 92 8 1009
subst 855 8 17 3317 3480
subst 3387 1 112 3479 3481
subst 3328 5 127 3383 3482
mp 1070 1009 3483
intro 3484
mp 2706 3322 3485
intro 3486
dne 3487
mp 1070 1009 3488
intro 3489
gen 3490
mp 2672 2704 3491
intro 3492
dne 3493
mp 2655 1009 3494
intro 3495
gen 3496
mp 2619 2651 3497
intro 3498
dne 3499
intro 3500
intro 3501
intro 3502
intro 3503
gen 3504
gen 3505
gen 3506
gen 3507
intro 3508
intro 3509
gen 3510
mp 2520 2602 3511
mp 2315 2489 3512
intro 3513
intro 3514
intro 3515
intro 3516
intro 3517
intro 3518
gen 3519
gen 3520
gen 3521
gen 3522
gen 3523
gen 3524
gen 3525
gen 3526
gen 3527
gen 3528
mp 871 2255 3529
intro 3530
+ 561 17
+ 3532 1
= 3533 135
imp 3534 89
all 3535
imp 3536 89
= 722 3532
imp 3538 89
all 3539
imp 3540 89
+ 364 112
s 3542
+ 3543 1
+ 563 112
= 3544 3545
imp 3546 89
all 3547
imp 3548 89
+ 3545 1
= 3550 5
imp 3551 89
all 3552
imp 3553 89
= 3544 5
imp 3555 89
all 3556
imp 3557 89
imp 3554 3558
imp 3549 3559
+ 512 127
s 3561
+ 3562 1
= 3563 17
imp 3564 89
all 3565
imp 3566 89
= 3563 5
imp 3568 89
all 3569
imp 3570 89
imp 108 3571
imp 3567 3572
all 3573
+ 283 5
spec 125 3246 1009
spec 3574 3575 3576
spec 3560 25 3577
= 3246 3575
= 721 1
imp 3580 3558
spec 110 3246 1009
spec 3581 3575 3582
= 1 3532
s 128
= 562 3585
spec 11 112 1009
spec 3586 5 3587
refl 3575
law 3589
subst 3584 3575 3246 3588 3590
mp 3579 3583 3591
mp 3541 3578 3592
= 3550 987
imp 3594 89
all 3595
imp 3596 89
imp 121 3597
imp 741 3598
+ 913 17
+ 3600 1
= 3601 475
imp 3602 89
all 3603
imp 3604 89
imp 108 3605
imp 2319 3606
all 3607
= 878 112
imp 3609 89
all 3610
imp 3611 89
+ 877 17
+ 3613 1
= 3614 135
imp 3615 89
all 3616
imp 3617 89
imp 108 3618
imp 3612 3619
all 3620
all 3621
spec 144 283 1009
spec 3622 17 3623
spec 3608 5 3624
spec 3599 1 3625
mp 720 3626 1009
mp 108 3627 1009
mp 3537 3593 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 732 3531 3635
intro 3636
imp 363 268
imp 229 3638
all 3639
imp 2402 89
imp 3640 3641
imp 3642 89
imp 3643 89
imp 229 3644
imp 3645 89
imp 3646 89
all 3647
+ 1021 1
= 3649 5
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 271 3654
imp 3655 89
imp 3656 89
imp 229 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
spec 281 113 1009
spec 3662 5 3663
* 563 5
s 3665
= 562 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 127
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
= 169 519
imp 3680 89
all 3681
imp 3682 89
* 168 690
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 742 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 325
imp 3683 3699
all 3700
all 3701
imp 3702 89
imp 3679 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 699 650
imp 683 3712
all 3713
all 3714
imp 3715 89
all 3716
= 1146 5
imp 3718 89
all 3719
imp 3720 89
= 8 364
imp 3722 89
all 3723
imp 3724 89
imp 3725 268
imp 229 3726
all 3727
imp 3698 650
imp 3683 3729
all 3730
all 3731
imp 3732 89
all 3733
imp 3734 89
imp 1246 3735
imp 3728 3736
imp 229 3737
* 168 742
s 3739
= 7 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 5
= 749 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
imp 3753 650
imp 511 3754
all 3755
all 3756
imp 3757 89
all 3758
imp 3759 89
imp 3052 3760
imp 271 3761
imp 229 3762
all 3763
= 816 521
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 518 3769
imp 3770 89
imp 3771 650
imp 511 3772
all 3773
all 3774
imp 3775 89
all 3776
imp 3777 89
imp 3020 3778
imp 271 3779
imp 229 3780
all 3781
all 3782
spec 663 127 1009
spec 3783 112 3784
spec 3764 17 3785
spec 3738 1 3786
mp 229 3787 1009
mp 3640 3788 1009
= 1146 1014
imp 3790 89
all 3791
imp 3792 89
= 872 1021
imp 3794 89
all 3795
imp 3796 89
imp 3653 1246
imp 3797 3798
= 1295 17
imp 3800 89
all 3801
imp 3802 89
imp 108 3052
imp 3803 3804
all 3805
spec 125 127 1009
spec 3806 987 3807
spec 3799 1 3808
= 987 987
spec 3791 5 1009
refl 987
law 3812
mp 3810 3811 3813
intro 3814
mp 3793 3809 3815
mp 2402 3816 1009
mp 3721 3789 3817
* 913 5
s 3819
= 737 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 364
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
= 169 690
imp 3834 89
all 3835
imp 3836 89
imp 3753 325
imp 3837 3838
all 3839
all 3840
imp 3841 89
imp 3833 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
* 563 112
s 3851
= 562 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 127
= 5 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
= 7 381
imp 3866 89
all 3867
imp 3868 89
* 1 381
+ 3870 5
= 127 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
= 112 3871
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3869 3883
imp 3884 89
imp 3878 3885
imp 3683 3886
all 3887
all 3888
imp 3889 89
imp 3865 3890
imp 3891 89
imp 3892 89
all 3893
imp 3725 416
imp 229 3895
all 3896
= 8 512
imp 3898 89
all 3899
imp 3900 89
imp 3901 497
imp 229 3902
all 3903
* 913 127
s 3905
= 169 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 17
= 5 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
= 364 521
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 518 3924
imp 3925 89
imp 3926 535
imp 3837 3927
all 3928
all 3929
imp 3930 89
imp 3919 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 264 3936
imp 3904 3937
imp 493 3938
imp 264 368
imp 229 3940
all 3941
= 169 384
imp 3943 89
all 3944
imp 3945 89
* 1 384
+ 3947 17
= 5 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
= 512 692
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 689 3960
imp 3961 89
= 112 692
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 689 3967
imp 3968 89
imp 3962 3969
imp 511 3970
all 3971
all 3972
imp 3973 89
imp 3955 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 363 3979
imp 3942 3980
imp 359 3981
all 3982
spec 551 1 1009
spec 550 5 3984
spec 3983 112 3985
spec 3939 17 3986
mp 225 3987 1009
mp 3897 3988 1009
= 3649 17
imp 3990 89
all 3991
imp 3992 89
= 113 1021
imp 3994 89
all 3995
imp 3996 89
= 128 1047
imp 3998 89
all 3999
imp 4000 89
+ 1047 1
= 4002 5
imp 4003 89
all 4004
imp 4005 89
imp 4006 635
imp 4001 4007
= 1146 17
imp 4009 89
all 4010
imp 4011 89
imp 108 3721
imp 4012 4013
all 4014
spec 125 17 1009
spec 4015 1014 4016
spec 4008 5 4017
= 1090 1014
spec 3995 364 1009
+ 1 112
= 113 4021
spec 15 17 1009
spec 4022 364 4023
mp 4019 4020 4024
intro 4025
mp 3997 4018 4026
mp 3993 4027 1009
mp 117 3989 4028
* 877 5
s 4030
= 1306 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 512
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
= 169 742
imp 4045 89
all 4046
imp 4047 89
* 168 749
s 4049
= 7 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 5
= 816 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 325
imp 4048 4064
all 4065
all 4066
imp 4067 89
imp 4044 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
spec 4074 1 1009
imp 3698 3885
imp 3683 4078
all 4079
all 4080
imp 4081 89
imp 3865 4082
imp 4083 89
spec 3845 17 1009
mp 3865 1009 1009
= 665 690
imp 4087 89
all 4088
imp 4089 89
* 283 512
s 4091
= 7 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 5
= 364 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
= 127 4098
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4096 4110
imp 4111 89
imp 4105 4112
imp 4090 4113
= 364 692
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 689 4119
imp 4120 89
imp 3962 4121
imp 4048 4122
all 4123
spec 4124 5 1009
spec 4114 1 4125
mp 3683 4126 1009
* 283 742
s 4128
= 7 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 5
= 749 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
imp 4142 4105
imp 4090 4143
imp 4063 3962
imp 4048 4145
all 4146
spec 4147 5 1009
spec 4144 1 4148
mp 3683 4149 1009
mp 3698 4150 1009
mp 3878 4127 4151
intro 4152
intro 4153
gen 4154
gen 4155
mp 4081 4086 4156
intro 4157
mp 4084 4085 4158
intro 4159
mp 3847 4077 4160
intro 4161
intro 4162
mp 3889 1009 1009
intro 4164
intro 4165
mp 3891 1009 4166
intro 4167
dne 4168
mp 3889 4163 4169
intro 4170
intro 4086
intro 4172
mp 3891 1009 4173
intro 4174
dne 4175
mp 3865 4171 4176
intro 4177
mp 3892 4178 1009
mp 4076 1009 4179
intro 4180
gen 4181
mp 3894 4029 4182
intro 4183
dne 4184
mp 3850 1009 4185
intro 4186
gen 4187
mp 3717 3818 4188
intro 4189
dne 4190
intro 4191
mp 2402 1009 1009
intro 4193
intro 4194
mp 3642 1009 4195
intro 4196
dne 4197
mp 2402 4192 4198
intro 4199
mp 3640 1009 1009
intro 4201
intro 4202
mp 3642 1009 4203
intro 4204
dne 4205
mp 3640 4200 4206
intro 4207
mp 3643 1009 1009
intro 4209
intro 4210
mp 3645 1009 4211
intro 4212
dne 4213
mp 3643 4208 4214
intro 4215
mp 229 1009 1009
intro 4217
intro 4218
mp 3645 1009 4219
intro 4220
dne 4221
mp 229 4216 4222
intro 4223
mp 3646 4224 1009
mp 3711 1009 4225
intro 4226
gen 4227
mp 3648 3664 4228
intro 4229
dne 4230
gen 4231
gen 4232
gen 4233
gen 4234
mp 716 3637 4235
intro 4236
imp 699 3885
imp 986 4238
all 4239
all 4240
imp 4241 89
all 4242
imp 4243 89
imp 264 4244
all 4245
= 25 17
imp 4247 89
all 4248
imp 4249 89
spec 4245 5 1009
spec 92 5 1009
mp 4250 4251 4252
intro 4253
= 169 561
imp 4255 89
all 4256
imp 4257 89
imp 4258 4238
all 4259
all 4260
imp 4261 89
all 4262
imp 4263 89
imp 423 4264
imp 4245 4265
all 4266
= 2 17
imp 4268 89
all 4269
imp 4270 89
= 169 0
imp 4272 89
all 4273
imp 4274 89
imp 4275 651
all 4276
all 4277
imp 4278 89
all 4279
imp 4280 89
imp 4271 4281
ind 4245
= 512 3871
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 3869 4288
imp 4289 89
= 0 318
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 307 4295
imp 4296 89
imp 4290 4297
imp 4275 4298
all 4299
all 4300
spec 4279 0 1009
= 169 17
imp 4303 89
all 4304
imp 4305 89
spec 181 5 1009
= 665 0
imp 4308 89
all 4309
imp 4310 89
= 665 5
imp 4312 89
all 4313
imp 4314 89
imp 97 4315
imp 4311 4316
= 562 17
imp 4318 89
all 4319
imp 4320 89
= 562 5
imp 4322 89
all 4323
imp 4324 89
imp 108 4325
imp 4321 4326
all 4327
spec 125 6 1009
spec 4328 0 4329
spec 4317 5 4330
mp 4275 4331 1009
spec 97 5 1009
mp 4271 4332 4333
mp 4306 4307 4334
intro 4335
dne 4336
intro 4337
intro 4338
gen 4339
gen 4340
mp 4301 4302 4341
intro 4342
intro 4343
mp 4282 4283 4344
mp 264 1009 1009
= 169 563
imp 4347 89
all 4348
imp 4349 89
imp 3698 535
imp 4350 4351
all 4352
all 4353
imp 4354 89
all 4355
imp 4356 89
= 519 4098
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4096 4362
imp 4363 89
imp 4364 89
all 4365
imp 699 89
all 4367
imp 4368 89
= 742 318
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 307 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
all 4379
spec 335 364 1009
spec 4380 127 4381
spec 4369 5 4382
= 169 913
imp 4384 89
all 4385
imp 4386 89
imp 3753 3969
imp 4387 4388
all 4389
all 4390
imp 4391 89
all 4392
imp 4393 89
* 561 364
s 4395
= 169 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 17
= 5 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4121 3969
imp 683 4410
all 4411
all 4412
imp 4413 89
imp 4409 4414
imp 4415 89
imp 4416 89
all 4417
= 216 364
imp 4419 89
all 4420
imp 4421 89
= 59 512
imp 4423 89
all 4424
imp 4425 89
imp 3725 4426
imp 229 4427
all 4428
* 563 512
s 4430
= 169 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 17
= 5 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
= 512 3691
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 3689 4449
imp 4450 89
= 112 3691
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 3689 4456
imp 4457 89
imp 4451 4458
imp 3683 4459
all 4460
all 4461
imp 4462 89
imp 4444 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 3725 4468
imp 4429 4469
imp 4422 4470
= 216 512
imp 4472 89
all 4473
imp 4474 89
= 59 519
imp 4476 89
all 4477
imp 4478 89
imp 264 4479
imp 229 4480
all 4481
* 283 519
s 4483
= 169 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 17
= 5 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
= 519 3746
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 3744 4502
imp 4503 89
= 112 3746
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 3744 4509
imp 4510 89
imp 4504 4511
imp 511 4512
all 4513
all 4514
imp 4515 89
imp 4497 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 3901 4521
imp 4482 4522
imp 4475 4523
all 4524
= 690 521
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 518 4530
imp 4531 89
imp 4532 535
imp 511 4533
all 4534
all 4535
imp 4536 89
imp 507 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 264 4542
imp 500 4543
imp 493 4544
all 4545
all 4546
spec 551 5 1009
spec 4547 112 4548
spec 4525 17 4549
spec 4471 1 4550
mp 359 4551 1009
imp 2259 4426
imp 229 4553
spec 4554 1 1009
mp 229 4555 1009
= 25 364
imp 4557 89
all 4558
imp 4559 89
imp 3721 108
imp 4560 4561
spec 125 1 1009
spec 124 112 4563
spec 4562 364 4564
mp 363 4565 1009
mp 736 4566 1009
mp 3901 4556 4567
intro 4568
intro 4569
gen 4570
mp 371 4552 4571
= 1295 127
imp 4573 89
all 4574
imp 4575 89
= 25 690
imp 4577 89
all 4578
imp 4579 89
imp 3020 108
imp 4580 4581
spec 124 512 4563
spec 4582 112 4583
* 561 519
s 4585
= 7 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 5
= 690 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
= 8 690
imp 4600 89
all 4601
imp 4602 89
imp 4599 4603
= 8 742
imp 4605 89
all 4606
imp 4607 89
imp 3698 4608
all 4609
= 749 318
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 307 4615
imp 4616 89
= 8 749
imp 4618 89
all 4619
imp 4620 89
imp 4617 4621
all 4622
all 4623
spec 556 512 1009
spec 4624 364 4625
spec 4610 17 4626
spec 4604 1 4627
mp 4364 4628 1009
mp 2259 4584 4629
mp 4576 4630 1009
mp 363 4572 4631
= 169 877
imp 4633 89
all 4634
imp 4635 89
imp 4063 4458
imp 4636 4637
all 4638
all 4639
imp 4640 89
all 4641
imp 4642 89
spec 4641 1 1009
= 5 364
imp 4645 89
= 665 519
imp 4647 89
all 4648
imp 4649 89
* 283 690
s 4651
= 7 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 5
= 512 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
= 127 4658
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4656 4670
imp 4671 89
imp 4665 4672
imp 4650 4673
= 364 3746
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 3744 4679
imp 4680 89
imp 4504 4681
imp 3837 4682
all 4683
spec 4684 5 1009
spec 4674 1 4685
mp 683 4686 1009
imp 825 4665
imp 4650 4688
* 168 816
s 4690
= 7 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 5
= 793 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 4504
imp 3837 4705
all 4706
spec 4707 5 1009
spec 4689 1 4708
mp 683 4709 1009
mp 3753 4710 1009
mp 4121 4687 4711
intro 4712
= 25 512
imp 4714 89
all 4715
imp 4716 89
= 17 1
imp 4718 89
imp 4719 4315
imp 121 4720
spec 210 5 1009
spec 4721 364 4722
= 665 6
imp 4724 89
all 4725
imp 4726 89
imp 4727 121
spec 252 5 1009
spec 4728 364 4729
mp 4387 4730 1009
mp 4717 4723 4731
mp 4646 4732 1009
mp 683 4713 4733
mp 3969 1009 4734
intro 4735
* 6 690
s 4737
= 169 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 17
= 127 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
= 1 17
refl 5
law 4753
subst 4752 5 364 1009 4754
* 913 742
s 4756
= 7 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 5
= 749 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
* 877 690
s 4771
= 7 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 5
= 127 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
= 562 4757
imp 4786 89
all 4787
imp 4788 89
+ 4762 127
= 749 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
* 877 749
s 4798
= 737 4799
imp 4800 89
all 4801
imp 4802 89
* 1 4799
+ 4804 364
= 816 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4803 4810
imp 4811 89
= 7 4799
imp 4813 89
all 4814
imp 4815 89
+ 4804 5
= 816 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 3413
imp 4812 4825
* 1300 816
s 4827
= 169 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 17
= 793 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
= 7 4828
imp 4842 89
all 4843
imp 4844 89
+ 4833 5
= 793 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
imp 4853 104
imp 4841 4854
all 4855
imp 961 104
imp 809 4857
all 4858
all 4859
= 933 462
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 460 4865
imp 4866 89
= 933 617
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 616 4872
imp 4873 89
imp 4874 104
imp 4867 4875
all 4876
all 4877
all 4878
spec 630 742 1009
spec 4879 690 4880
spec 4860 364 4881
spec 4856 112 4882
spec 4826 1 4883
mp 4797 4884 1009
mp 4770 4885 1009
subst 4785 112 1 4886 1009
intro 4887
* 6 749
s 4889
= 169 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 17
= 816 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
= 1 512
refl 364
law 4905
subst 4904 364 5 4755 4906
subst 4903 5 364 4907 1009
mp 4770 4888 4908
subst 4751 364 5 4755 4909
mp 3969 1009 4910
intro 4911
mp 4646 4736 4912
intro 4913
dne 4914
intro 4915
intro 4916
gen 4917
gen 4918
mp 4391 4644 4919
intro 4920
intro 4921
mp 4413 1009 1009
intro 4923
intro 4924
mp 4415 1009 4925
intro 4926
dne 4927
mp 4413 4922 4928
intro 4929
mp 4409 1009 1009
intro 4931
intro 4932
mp 4415 1009 4933
intro 4934
dne 4935
mp 4409 4930 4936
intro 4937
mp 4416 4938 1009
mp 4643 1009 4939
intro 4940
gen 4941
mp 4418 4632 4942
intro 4943
dne 4944
mp 4394 1009 4945
intro 4946
gen 4947
mp 4366 4383 4948
intro 4949
dne 4950
mp 4357 1009 4951
intro 4952
gen 4953
mp 4243 4346 4954
intro 4955
dne 4956
intro 4957
= 25 168
imp 4959 89
all 4960
imp 4961 89
imp 186 108
imp 4962 4963
spec 124 193 4563
spec 4964 17 4965
spec 102 1 1009
mp 102 4966 4967
mp 423 4968 1009
mp 264 4958 4969
intro 4970
intro 4971
gen 4972
mp 4267 4345 4973
mp 4246 4254 4974
intro 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 664 4237 4982
intro 4983
+ 470 5
= 4985 364
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 616 4990
imp 4991 89
+ 470 17
= 4993 364
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 460 4998
imp 4999 89
= 665 4396
imp 5001 89
all 5002
imp 5003 89
* 4396 1
+ 5005 112
= 5006 512
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
= 7 4396
imp 5014 89
all 5015
imp 5016 89
+ 5005 5
= 5018 512
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 4718
imp 5013 5026
* 4431 1
+ 5028 17
= 5029 519
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 4435 5034
imp 5035 89
= 7 4431
imp 5037 89
all 5038
imp 5039 89
+ 5028 5
= 5041 519
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 5048 104
imp 5036 5049
all 5050
= 587 690
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 586 5056
imp 5057 89
= 289 690
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 287 5063
imp 5064 89
imp 5065 104
imp 5058 5066
all 5067
all 5068
spec 606 127 1009
spec 5069 302 5070
spec 5051 5 5071
spec 5027 1 5072
+ 4401 5
= 512 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5017 5079
imp 5080 89
imp 5081 5025
* 514 1
+ 5083 5
= 5084 519
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 518 5089
imp 5090 89
imp 528 5091
all 5092
= 690 318
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 307 5098
imp 5099 89
= 309 690
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 307 5105
imp 5106 89
imp 5100 5107
all 5108
all 5109
spec 611 127 1009
spec 5110 112 5111
spec 5093 17 5112
spec 5082 5 5113
mp 469 5114 1009
mp 5000 5073 5115
spec 5082 1 5113
mp 624 5117 1009
mp 4992 5116 5118
intro 5119
intro 5120
gen 5121
gen 5122
gen 5123
gen 5124
gen 5125
mp 631 4984 5126
intro 5127
mp 307 1009 1009
intro 5129
intro 5130
mp 324 1009 5131
intro 5132
dne 5133
mp 307 1009 5134
mp 322 1009 1009
intro 5136
intro 5137
mp 324 1009 5138
intro 5139
dne 5140
spec 4995 1 1009
* 428 5
+ 5143 17
= 5144 1
subst 3329 127 318 1009 3382
= 5144 42
= 470 461
spec 66 303 1009
spec 5148 1 5149
refl 309
law 5151
subst 5147 308 317 5150 5152
subst 5145 318 127 5146 5153
mp 310 5142 5154
intro 5155
mp 4997 1009 5156
intro 5157
gen 5158
mp 321 5141 5159
intro 5160
dne 5161
mp 313 5135 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 612 5128 5169
intro 5170
imp 573 89
all 5172
= 112 17
+ 568 17
= 569 5175
+ 1 127
= 5177 4021
= 127 112
imp 5178 5179
= 1147 13
= 364 5
imp 5181 5182
all 5183
spec 46 112 1009
spec 5184 17 5185
spec 5180 568 5186
* 563 17
+ 5188 127
= 5189 1
* 563 1
+ 5191 112
+ 5188 112
= 5192 5193
= 1 5
imp 264 4718
imp 121 5196
spec 214 5 1009
spec 5197 1 5198
= 665 563
imp 5200 89
all 5201
imp 5202 89
= 562 913
imp 5204 89
all 5205
imp 5206 89
+ 3665 112
= 5208 512
+ 5191 127
= 5210 512
imp 5211 204
imp 5209 5212
imp 5207 5213
= 737 877
imp 5215 89
all 5216
imp 5217 89
+ 3819 127
= 5219 519
* 913 1
+ 5221 364
= 5222 519
imp 5223 204
imp 5220 5224
imp 5218 5225
all 5226
= 1306 1300
imp 5228 89
all 5229
imp 5230 89
+ 4030 364
= 5232 690
* 877 1
+ 5234 17
= 5235 690
imp 5236 204
imp 5233 5237
imp 5231 5238
all 5239
all 5240
= 562 1419
imp 5242 89
all 5243
imp 5244 89
* 1300 5
+ 5246 112
= 5247 742
* 1300 1
+ 5249 17
= 5250 742
imp 5251 204
imp 5248 5252
imp 5245 5253
all 5254
all 5255
all 5256
= 569 749
= 572 749
imp 5259 204
imp 5258 5260
imp 567 5261
all 5262
all 5263
all 5264
all 5265
spec 581 364 1009
spec 5266 127 5267
spec 5257 17 5268
spec 5241 112 5269
spec 5227 1 5270
spec 5214 5 5271
mp 5203 5272 1009
mp 573 5273 1009
mp 570 5274 1009
mp 108 5199 5275
= 737 913
imp 5277 89
all 5278
imp 5279 89
= 5189 512
= 5192 512
imp 5282 264
imp 5281 5283
imp 5280 5284
+ 3819 364
= 5286 519
+ 5221 127
= 5288 519
imp 5289 204
imp 5287 5290
imp 3066 5291
all 5292
= 878 1300
imp 5294 89
all 5295
imp 5296 89
+ 4030 512
= 5298 690
imp 5299 5237
imp 5297 5300
all 5301
all 5302
spec 5257 112 5268
spec 5303 17 5304
spec 5293 5 5305
spec 5285 1 5306
mp 567 5307 1009
mp 570 5308 1009
mp 573 5309 1009
mp 204 5276 5310
subst 4752 5 1 5311 4754
refl 1
law 5313
subst 5195 1 5 5312 5314
refl 5175
law 5316
subst 5194 5 1 5315 5317
= 1 5208
refl 572
law 5320
subst 5319 572 364 1009 5321
subst 3053 572 5175 5318 5322
subst 5190 364 5175 5323 1009
mp 5176 5187 5324
mp 5174 1009 5325
intro 5326
gen 5327
mp 5173 1009 5328
intro 5329
dne 5330
mp 37 1009 5331
intro 5332
gen 5333
mp 590 1009 5334
intro 5335
dne 5336
intro 5337
mp 598 1009 1009
intro 5339
intro 5340
mp 600 1009 5341
intro 5342
dne 5343
mp 598 5338 5344
intro 5345
mp 287 1009 1009
intro 5347
intro 5348
mp 600 1009 5349
intro 5350
dne 5351
mp 287 5346 5352
intro 5353
mp 601 5354 1009
intro 5355
mp 591 1009 1009
intro 5357
intro 5358
mp 593 1009 5359
intro 5360
dne 5361
mp 591 5356 5362
intro 5363
mp 586 1009 1009
intro 5365
intro 5366
mp 593 1009 5367
intro 5368
dne 5369
mp 586 5364 5370
intro 5371
mp 594 5372 1009
intro 5373
intro 5374
gen 5375
gen 5376
gen 5377
gen 5378
mp 607 5171 5379
intro 5380
s 5189
+ 5382 1
= 5383 5189
imp 5384 89
all 5385
imp 5386 89
spec 181 569 1009
+ 5208 1
= 5389 5189
imp 5390 89
all 5391
imp 5392 89
= 5383 5208
imp 5394 89
all 5395
imp 5396 89
* 913 112
+ 5398 364
s 5399
+ 5400 1
* 913 17
+ 5402 127
= 5401 5403
imp 5404 89
all 5405
imp 5406 89
+ 5403 1
= 5408 5
imp 5409 89
all 5410
imp 5411 89
= 5401 5
imp 5413 89
all 5414
imp 5415 89
imp 5412 5416
imp 5407 5417
* 877 127
+ 5419 512
s 5420
+ 5421 1
= 5422 17
imp 5423 89
all 5424
imp 5425 89
= 5422 5
imp 5427 89
all 5428
imp 5429 89
imp 108 5430
imp 5426 5431
all 5432
s 569
spec 125 5434 1009
spec 5433 572 5435
spec 5418 569 5436
+ 5188 563
+ 5438 1
= 5439 5208
imp 5440 89
all 5441
imp 5442 89
= 5383 5438
imp 5444 89
all 5445
imp 5446 89
+ 5398 913
= 5401 5448
imp 5449 89
all 5450
imp 5451 89
+ 5448 1
= 5453 5
imp 5454 89
all 5455
imp 5456 89
imp 5457 5416
imp 5452 5458
+ 568 561
spec 5433 5460 5435
spec 5459 572 5461
+ 5188 561
+ 5463 1
= 5464 5438
imp 5465 89
all 5466
imp 5467 89
= 5383 5463
imp 5469 89
all 5470
imp 5471 89
+ 5398 563
= 5401 5473
imp 5474 89
all 5475
imp 5476 89
+ 5473 1
= 5478 5
imp 5479 89
all 5480
imp 5481 89
imp 5482 5416
imp 5477 5483
+ 568 283
spec 5433 5485 5435
spec 5484 5460 5486
= 5434 5485
= 5382 1
imp 5489 5416
spec 110 5434 1009
spec 5490 5485 5491
= 1 5463
addS 568 112
law 5494
refl 5485
law 5496
subst 5493 5485 5434 5495 5497
mp 5488 5492 5498
mp 5472 5487 5499
+ 5188 1
= 5501 5188
imp 5502 89
all 5503
imp 5504 89
+ 5398 1
= 5506 5398
imp 5507 89
all 5508
imp 5509 89
+ 5398 5
= 5478 5511
imp 5512 89
all 5513
imp 5514 89
imp 2570 5515
imp 5510 5516
+ 5419 1
= 5518 5419
imp 5519 89
all 5520
imp 5521 89
+ 5419 17
+ 5523 1
+ 5419 5
= 5524 5525
imp 5526 89
all 5527
imp 5528 89
imp 108 5529
imp 5522 5530
all 5531
* 1300 364
+ 5533 1
= 5534 112
imp 5535 89
all 5536
imp 5537 89
+ 5533 17
+ 5539 1
= 5540 135
imp 5541 89
all 5542
imp 5543 89
imp 108 5544
imp 5538 5545
all 5546
all 5547
spec 144 568 1009
spec 5548 568 5549
spec 5532 283 5550
spec 5517 561 5551
spec 92 568 1009
mp 5505 5552 5553
mp 567 5554 1009
mp 5468 5500 5555
mp 5447 5462 5556
+ 3665 1
= 5558 5208
imp 5559 89
all 5560
imp 5561 89
= 5439 3665
imp 5563 89
all 5564
imp 5565 89
= 5453 5402
imp 5567 89
all 5568
imp 5569 89
+ 5402 1
= 5571 5
imp 5572 89
all 5573
imp 5574 89
imp 5575 5457
imp 5570 5576
+ 5419 877
+ 5578 1
= 5579 17
imp 5580 89
all 5581
imp 5582 89
= 5579 5
imp 5584 89
all 5585
imp 5586 89
imp 108 5587
imp 5583 5588
all 5589
spec 125 5460 1009
spec 5590 571 5591
spec 5577 572 5592
* 563 168
+ 5594 1
= 5595 3665
imp 5596 89
all 5597
imp 5598 89
= 5439 5594
imp 5600 89
all 5601
imp 5602 89
* 913 283
= 5453 5604
imp 5605 89
all 5606
imp 5607 89
+ 5604 1
= 5609 5
imp 5610 89
all 5611
imp 5612 89
imp 5613 5457
imp 5608 5614
* 561 6
spec 5590 5616 5591
spec 5615 571 5617
= 5460 5616
= 5438 1
imp 5620 5457
spec 110 5460 1009
spec 5621 5616 5622
= 1 5594
mulS 561 5
law 5625
refl 5616
law 5627
subst 5624 5616 5460 5626 5628
mp 5619 5623 5629
mp 5603 5618 5630
= 737 563
imp 5632 89
all 5633
imp 5634 89
= 1306 913
imp 5636 89
all 5637
imp 5638 89
= 5609 3819
imp 5640 89
all 5641
imp 5642 89
imp 4315 5643
imp 5639 5644
= 878 877
imp 5646 89
all 5647
imp 5648 89
* 877 17
+ 5650 1
= 5651 4030
imp 5652 89
all 5653
imp 5654 89
imp 108 5655
imp 5649 5656
all 5657
= 1301 112
imp 5659 89
all 5660
imp 5661 89
* 1300 17
+ 5663 1
= 5664 148
imp 5665 89
all 5666
imp 5667 89
imp 108 5668
imp 5662 5669
all 5670
all 5671
spec 157 561 1009
spec 5672 561 5673
spec 5658 6 5674
spec 5645 1 5675
spec 92 561 1009
mp 5635 5676 5677
mp 186 5678 1009
mp 5599 5631 5679
mp 5566 5593 5680
= 572 572
spec 5560 17 1009
mp 5682 5683 5321
intro 5684
mp 5562 5681 5685
mp 5443 5557 5686
mp 5397 5437 5687
= 572 569
= 5208 1
imp 5690 5412
spec 110 572 1009
spec 5691 569 5692
= 1 5189
refl 569
law 5695
subst 5694 569 364 1009 5696
subst 5690 364 569 5697 1009
mp 5689 5693 5698
mp 5393 5688 5699
mp 5387 5388 5700
intro 5701
imp 204 89
spec 559 1 1009
spec 558 5 5704
mp 5703 5705 1009
mp 186 5702 5706
intro 5707
dne 5708
intro 5709
intro 5710
intro 5711
gen 5712
gen 5713
gen 5714
gen 5715
gen 5716
gen 5717
mp 582 5381 5718
intro 5719
imp 5195 89
spec 210 1 1009
spec 209 5 5722
imp 272 264
spec 206 5 1009
spec 5724 1 5725
mp 200 5726 1009
mp 204 5723 5727
imp 4718 121
spec 110 5 1009
spec 5729 1 5730
subst 5195 1 5 1009 5314
mp 104 5731 5732
mp 108 1009 5733
intro 5734
mp 5721 5728 5735
intro 5736
gen 5737
gen 5738
mp 560 5720 5739
intro 5740
+ 5 317
= 5742 127
spec 4558 317 1009
* 5 428
+ 17 5745
= 5746 1
= 25 42
spec 15 5 1009
spec 5748 317 5749
subst 5747 318 127 5146 5750
mp 5743 5744 5751
intro 5752
mp 4560 1009 5753
intro 5754
gen 5755
mp 321 5141 5756
intro 5757
dne 5758
intro 5759
gen 5760
gen 5761
gen 5762
gen 5763
mp 557 5741 5764
intro 5765
= 7 127
imp 5767 89
all 5768
imp 5769 89
* 6 364
s 5771
* 5772 1
* 4396 17
s 5774
= 5773 5775
imp 5776 89
all 5777
imp 5778 89
imp 5770 5779
all 5780
imp 5781 89
all 5782
imp 204 368
imp 229 5784
all 5785
* 6 512
s 5787
* 5788 1
* 4092 17
s 5790
= 5789 5791
imp 5792 89
all 5793
imp 5794 89
imp 423 5795
all 5796
imp 5797 89
all 5798
imp 5799 89
imp 5786 5800
imp 359 5801
spec 442 17 1009
spec 5802 5 5803
mp 493 5804 1009
mp 500 5805 1009
+ 4401 112
= 5 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5004 5812
imp 5813 89
imp 699 3969
imp 683 5815
all 5816
all 5817
imp 5818 89
imp 5814 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
s 5143
* 427 364
+ 5826 17
* 5825 5827
+ 364 5828
= 5829 462
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 460 5834
imp 5835 89
* 4431 112
s 5837
* 4430 519
+ 5839 127
* 5838 5840
+ 519 5841
= 5842 521
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 518 5847
imp 5848 89
imp 528 5849
imp 511 5850
all 5851
all 5852
imp 5853 89
imp 5836 5854
imp 5855 89
s 308
* 302 127
+ 5858 5
* 5857 5859
+ 127 5860
spec 5822 5861 1009
= 25 427
imp 5863 89
all 5864
imp 5865 89
imp 121 4727
spec 175 5 1009
spec 5867 302 5868
= 128 427
imp 5870 89
all 5871
imp 5872 89
= 25 127
imp 5874 89
all 5875
imp 5876 89
= 113 364
imp 5878 89
all 5879
imp 5880 89
imp 3721 121
imp 5881 5882
= 128 17
imp 5884 89
all 5885
imp 5886 89
imp 108 635
imp 5887 5888
all 5889
spec 125 5 1009
spec 5890 112 5891
spec 5883 302 5892
mp 5877 5893 1009
* 51 127
+ 5895 1
= 5896 427
imp 5897 89
all 5898
imp 5899 89
= 128 5895
imp 5901 89
all 5902
imp 5903 89
* 51 364
= 1146 5905
imp 5906 89
all 5907
imp 5908 89
+ 5905 1
= 5910 5
imp 5911 89
all 5912
imp 5913 89
imp 5914 3721
imp 5909 5915
= 872 17
imp 5917 89
all 5918
imp 5919 89
imp 108 1246
imp 5920 5921
all 5922
* 51 112
spec 125 112 1009
spec 5923 5924 5925
spec 5916 302 5926
= 112 5924
imp 3413 3721
spec 110 112 1009
spec 5929 5924 5930
= 1 5895
spec 56 112 1009
refl 5924
law 5934
subst 5932 5924 112 5933 5935
mp 5928 5931 5936
mp 5904 5927 5937
= 128 127
imp 5939 89
all 5940
imp 5941 89
= 216 283
imp 5943 89
all 5944
imp 5945 89
= 216 561
imp 5947 89
all 5948
imp 5949 89
= 5910 568
imp 5951 89
all 5952
imp 5953 89
imp 3721 5954
imp 5950 5955
= 216 563
imp 5957 89
all 5958
imp 5959 89
* 51 17
+ 5961 1
= 5962 3665
imp 5963 89
all 5964
imp 5965 89
imp 108 5966
imp 5960 5967
all 5968
= 5962 148
imp 5970 89
all 5971
imp 5972 89
imp 108 5973
imp 493 5974
all 5975
all 5976
spec 157 51 1009
spec 5977 168 5978
spec 5969 112 5979
spec 5956 112 5980
spec 220 17 1009
mp 5946 5981 5982
spec 92 112 1009
mp 5942 5983 5984
mp 5900 5938 5985
mp 5873 5894 5986
mp 5866 5869 5987
mp 460 1009 5988
* 1 5859
+ 5990 127
* 5991 303
+ 5992 5
= 5861 5993
spec 5831 5991 1009
s 470
* 5996 5827
+ 364 5997
* 1 5827
+ 5999 364
* 6000 428
+ 6001 17
= 5998 6002
s 5005
* 4395 512
+ 6005 5
* 6004 6006
+ 512 6007
* 1 6006
+ 6009 512
* 6010 4396
+ 6011 5
= 6008 6012
all 6013
s 5028
* 4430 17
+ 6016 5
* 6015 6017
+ 17 6018
* 1 6017
+ 6020 17
* 6021 4431
+ 6022 5
= 6019 6023
all 6024
all 6025
spec 455 302 1009
spec 6026 127 6027
spec 6014 5 6028
spec 6003 1 6029
mp 5994 5995 6030
intro 6031
mp 5833 5989 6032
intro 6033
mp 5836 1009 6034
= 5083 5841
imp 6036 89
all 6037
imp 6038 89
= 690 4490
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 4488 6044
imp 6045 89
* 4484 1
= 6047 5
imp 6048 89
all 6049
imp 6050 89
+ 690 5
= 6052 4490
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 4488 6057
imp 6058 89
imp 6051 6059
imp 6046 6060
+ 6005 112
* 5775 6062
* 561 690
s 6064
= 169 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 17
= 742 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
* 6065 1
= 6079 5
imp 6080 89
all 6081
imp 6082 89
+ 742 5
= 6084 6071
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6069 6089
imp 6090 89
imp 6083 6091
imp 6078 6092
all 6093
= 169 4129
imp 6095 89
all 6096
imp 6097 89
+ 4134 17
= 749 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
* 4129 1
= 6107 5
imp 6108 89
all 6109
imp 6110 89
+ 749 5
= 6112 6099
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6098 6117
imp 6118 89
imp 6111 6119
imp 6106 6120
all 6121
all 6122
= 816 462
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 460 6128
imp 6129 89
+ 816 5
= 6131 462
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 460 6136
imp 6137 89
imp 474 6138
imp 6130 6139
all 6140
all 6141
all 6142
spec 488 512 1009
spec 6143 364 6144
spec 6123 5 6145
spec 6094 1 6146
spec 6061 6063 6147
mp 528 6148 1009
= 5083 5838
imp 6150 89
all 6151
imp 6152 89
* 913 519
s 6154
* 6155 127
s 6156
= 6047 6157
imp 6158 89
all 6159
imp 6160 89
* 6157 5
= 6047 6162
imp 6163 89
all 6164
imp 6165 89
imp 6161 6166
= 6079 17
imp 6168 89
all 6169
imp 6170 89
= 6079 69
imp 6172 89
all 6173
imp 6174 89
imp 6171 6175
all 6176
spec 249 5772 1009
spec 6177 5775 6178
spec 6167 6062 6179
= 7 512
imp 6181 89
all 6182
imp 6183 89
* 6 519
s 6185
* 6186 1
= 6187 6157
imp 6188 89
all 6189
imp 6190 89
imp 6184 6191
spec 6192 5 1009
mp 511 6193 1009
mp 6153 6180 6194
mp 6039 6149 6195
intro 6196
intro 6197
gen 6198
gen 6199
mp 5853 6035 6200
intro 6201
mp 5856 5862 6202
intro 6203
mp 5824 1009 6204
intro 6205
gen 6206
mp 5783 5806 6207
intro 6208
dne 6209
intro 6210
intro 6211
intro 6212
gen 6213
gen 6214
gen 6215
gen 6216
mp 552 5766 6217
intro 6218
mp 460 1009 1009
intro 6220
intro 6221
mp 468 1009 6222
intro 6223
dne 6224
mp 460 1009 6225
mp 466 1009 1009
intro 6227
intro 6228
mp 468 1009 6229
intro 6230
dne 6231
+ 512 17
= 6233 5807
imp 6234 89
all 6235
imp 6236 89
= 5005 17
imp 6238 89
all 6239
+ 519 112
+ 4436 127
= 6241 6242
imp 6243 89
all 6244
imp 6245 89
* 8 4396
+ 6247 112
= 6233 6248
spec 6244 8 1009
* 18 4431
+ 6251 127
= 4021 6252
* 5 4396
+ 6254 112
= 1 519
refl 512
law 6257
subst 6256 512 6255 1009 6258
* 17 4431
+ 6260 127
+ 6261 1
= 6262 6252
= 1 112
* 4431 5
= 1 6265
refl 5005
law 6267
subst 6266 5005 17 1009 6268
refl 17
law 6270
subst 6264 17 5005 6269 6271
+ 6261 6265
= 6273 1
* 127 364
* 1 6275
* 1 364
* 5 6275
* 5 364
+ 6279 112
+ 6278 6280
+ 5 6281
+ 6277 6282
+ 6276 6283
+ 1 6284
= 1 6252
= 6252 1
+ 6278 6279
+ 5 6288
+ 6277 6289
+ 6276 6290
+ 1 6291
+ 6292 112
* 364 512
* 5 6294
* 5 512
* 17 6294
* 17 512
+ 6297 6298
+ 17 6299
+ 6296 6300
+ 6295 6301
+ 5 6302
+ 6303 127
= 6304 1
+ 6291 112
+ 1 6306
+ 6302 127
+ 5 6308
= 6309 8
= 6308 1
+ 6290 112
+ 6276 6312
+ 6301 127
+ 6295 6314
+ 6295 1
= 6315 6316
= 6314 1
+ 6289 112
+ 6277 6319
+ 6300 127
+ 6296 6321
+ 6296 1
= 6322 6323
= 6321 1
+ 6288 112
+ 5 6326
+ 6299 127
+ 17 6328
= 6329 25
+ 6299 1
+ 6298 1
+ 6297 6332
= 6331 6333
* 512 519
* 112 6335
+ 6336 5
+ 6337 1
+ 6336 8
= 6338 6339
all 6340
spec 23 6278 1009
spec 6341 6279 6342
spec 6334 112 6343
refl 6327
law 6345
subst 6330 6326 6281 6344 6346
+ 6300 1
+ 17 6331
= 6348 6349
spec 1158 6288 1159
spec 6350 112 6351
subst 6325 6327 6282 6347 6352
refl 6320
law 6354
subst 6324 6319 6282 6353 6355
+ 6301 1
+ 6296 6348
= 6357 6358
* 17 519
+ 6360 5
+ 6361 1
+ 6360 8
= 6362 6363
all 6364
spec 23 6277 1009
spec 6365 6289 6366
spec 6359 112 6367
subst 6318 6320 6283 6356 6368
refl 6313
law 6370
subst 6317 6312 6283 6369 6371
+ 6302 1
+ 6295 6357
= 6373 6374
* 17 6335
+ 6376 5
+ 6377 1
+ 6376 8
= 6378 6379
all 6380
spec 23 6276 1009
spec 6381 6290 6382
spec 6375 112 6383
subst 6311 6313 6284 6372 6384
refl 6307
law 6386
subst 6310 6306 6284 6385 6387
+ 6303 1
+ 5 6373
= 6389 6390
spec 23 1 1009
spec 22 6291 6392
spec 6391 112 6393
subst 6305 6307 6285 6388 6394
= 6252 5177
= 6251 1
+ 6275 364
+ 51 6398
* 13 6399
+ 5 17
+ 6294 512
+ 51 6402
* 6401 6403
= 6404 1
+ 6276 6277
+ 1 6406
+ 6407 6289
+ 6295 6296
+ 5 6409
+ 6410 6300
= 6411 1
+ 6406 6289
+ 1 6413
+ 6409 6300
+ 5 6415
= 6416 8
+ 6409 1
+ 6295 6323
= 6418 6419
spec 6381 6277 6382
spec 6420 6289 6421
refl 6414
law 6423
subst 6417 6413 6291 6422 6424
+ 6410 1
+ 5 6418
= 6426 6427
spec 22 6406 6392
spec 6428 6289 6429
subst 6412 6414 6292 6425 6430
* 1 6399
* 5 6399
+ 6432 6433
* 5 6403
* 17 6403
+ 6435 6436
= 6437 1
+ 6407 6433
+ 6410 6436
= 6440 6426
= 6436 1
* 5 51
* 5 6398
+ 6443 6444
* 17 51
* 17 6402
+ 6446 6447
= 6448 1
+ 5 6444
+ 17 6447
= 6451 25
+ 6294 1
* 17 6453
+ 6297 70
= 6454 6455
* 112 8
+ 148 238
= 6457 6458
all 6459
spec 74 5 1009
spec 6460 6275 6461
spec 6456 364 6462
refl 6450
law 6464
subst 6452 6444 6288 6463 6465
+ 1 6447
= 6448 6467
spec 53 5 1009
refl 6445
law 6470
subst 6468 6443 5 6469 6471
subst 6449 6450 6289 6466 6472
* 17 216
+ 6446 70
= 6474 6475
spec 6460 51 6461
spec 6476 6398 6477
subst 6442 6445 6289 6473 6478
refl 6439
law 6480
subst 6441 6433 6289 6479 6481
+ 1 6436
= 6437 6483
= 6435 1
* 1 6398
+ 52 6486
* 5 6402
+ 6443 6488
= 6489 1
+ 1 6486
+ 5 6488
= 6492 8
* 5 6453
+ 6295 59
= 6494 6495
spec 74 1 1009
spec 73 6275 6497
spec 6496 364 6498
refl 6491
law 6500
subst 6493 6486 6406 6499 6501
+ 1 6488
= 6489 6503
spec 53 1 1009
refl 6487
law 6506
subst 6504 52 1 6505 6507
subst 6490 6491 6407 6502 6508
* 5 216
+ 6443 59
= 6510 6511
spec 73 51 6497
spec 6512 6398 6513
subst 6485 6487 6407 6509 6514
refl 6434
law 6516
subst 6484 6432 6407 6515 6517
subst 6438 6439 6408 6482 6518
* 6401 1
+ 59 70
= 6520 6521
spec 80 1 1009
spec 79 5 6523
spec 6522 6399 6524
subst 6405 6434 6408 6519 6525
subst 6405 6408 6292 6431 6526
* 13 4396
* 6401 4431
= 6529 6520
= 4431 1
+ 6398 51
+ 6402 51
= 6533 1
+ 51 364
+ 6275 6535
+ 6294 216
+ 51 6453
= 6537 6538
+ 6335 8
+ 6335 1
+ 5 6541
= 6540 6542
all 6543
spec 34 6275 1009
spec 6544 51 6545
spec 6539 364 6546
+ 6275 1143
+ 512 51
+ 6294 6549
= 6550 6453
+ 1 512
= 872 6552
spec 15 364 1009
spec 6553 51 6554
refl 6548
law 6556
subst 6551 1143 6535 6555 6557
+ 6402 1
+ 6294 872
= 6559 6560
+ 6335 5
+ 6562 1
= 6563 6540
all 6564
spec 23 6275 1009
spec 6565 364 6566
spec 6561 51 6567
subst 6534 6548 6536 6558 6568
subst 6534 6536 6399 6547 6569
s 6398
= 1 6533
+ 6398 0
s 6573
+ 6402 0
s 6575
= 6576 193
add0 6398
law 6578
refl 6574
law 6580
subst 6577 6573 6398 6579 6581
addS 6398 0
law 6583
subst 6534 6574 6571 6582 6584
refl 6532
law 6586
subst 6572 6532 6571 6585 6587
= 4431 193
= 4430 1
* 1129 364
* 6535 512
= 6592 1
+ 364 6275
spec 6553 6275 6554
+ 5905 6275
* 51 512
+ 6597 6294
+ 1 6294
= 6598 6599
spec 56 364 1009
refl 6596
law 6602
subst 6600 5905 364 6601 6603
* 6535 1
* 364 1
+ 55 6606
= 6605 6607
+ 51 5
* 6609 1
+ 55 59
= 6610 6611
all 6612
spec 80 51 1009
spec 6613 127 6614
spec 6608 364 6615
subst 6593 6596 6594 6604 6616
subst 6593 6594 6398 6595 6617
* 1 512
= 4430 6619
= 563 1
= 1 1143
= 1143 1
+ 127 0
s 6624
+ 364 0
s 6626
= 6627 193
add0 127
law 6629
refl 6625
law 6631
subst 6628 6624 127 6630 6632
addS 127 0
law 6634
subst 6623 6625 561 6633 6635
refl 1141
law 6637
subst 6622 1141 561 6636 6638
subst 6621 1141 1129 1150 6639
refl 4395
law 6641
subst 6620 561 1129 6640 6642
subst 6590 6591 6398 6618 6643
refl 4396
law 6645
subst 6589 4395 6398 6644 6646
subst 6531 6571 6532 6588 6647
subst 6531 6532 6399 6570 6648
refl 6528
law 6650
subst 6530 4396 6399 6649 6651
= 6251 4436
spec 5748 1 5749
refl 6247
law 6655
subst 6653 8 13 6654 6656
subst 6397 6528 6400 6652 6657
subst 6397 6400 6292 6527 6658
refl 6248
law 6660
subst 6396 6247 6292 6659 6661
subst 6287 6293 6285 6395 6662
subst 6286 6248 6285 6663 6661
+ 6282 6407
+ 6298 127
+ 6297 6666
+ 17 6667
+ 6668 6410
= 6669 1
+ 6277 6281
+ 6276 6671
+ 1 6672
+ 5 6673
+ 6296 6667
+ 6295 6675
+ 5 6676
+ 17 6677
= 6678 1
+ 5 6672
+ 1 6680
+ 17 6676
+ 5 6682
= 6683 8
= 6682 1
+ 5 6671
+ 6276 6686
+ 17 6675
+ 6295 6688
= 6689 6316
+ 17 6323
+ 6296 25
= 6691 6692
spec 1137 6277 1138
spec 6693 6281 6694
refl 6687
law 6696
subst 6690 6686 6283 6695 6697
+ 17 6316
+ 6295 25
= 6699 6700
spec 1137 6276 1138
spec 6701 6671 6702
subst 6685 6687 6284 6698 6703
refl 6681
law 6705
subst 6684 6680 6284 6704 6706
spec 1137 1 1138
spec 32 6672 6708
subst 6679 6681 6285 6707 6709
+ 6281 6407
+ 5 6711
+ 6667 6410
+ 17 6713
= 6714 25
= 6713 1
+ 6277 6280
+ 6276 6717
+ 1 6718
+ 6278 6719
+ 6296 6666
+ 6295 6721
+ 5 6722
+ 6297 6723
= 6724 1
+ 6278 6718
+ 1 6726
+ 6297 6722
+ 5 6728
= 6729 8
= 6728 1
+ 6278 6717
+ 6276 6732
+ 6297 6721
+ 6295 6734
= 6735 6316
+ 6297 6323
+ 6297 1
+ 6296 6738
= 6737 6739
+ 6336 1
+ 5 6741
= 6339 6742
all 6743
spec 34 6278 1009
spec 6744 6277 6745
spec 6740 6280 6746
refl 6733
law 6748
subst 6736 6732 6671 6747 6749
+ 6297 6316
+ 6295 6738
= 6751 6752
spec 6744 6276 6745
spec 6753 6717 6754
subst 6731 6733 6672 6750 6755
refl 6727
law 6757
subst 6730 6726 6672 6756 6758
+ 6297 8
+ 5 6738
= 6760 6761
spec 6744 1 6745
spec 6762 6718 6763
subst 6725 6727 6673 6759 6764
+ 6280 6407
+ 6278 6766
+ 6666 6410
+ 6297 6768
= 6769 6738
= 6768 1
+ 6277 112
+ 6276 6772
+ 1 6773
+ 6279 6774
+ 6296 127
+ 6295 6776
+ 5 6777
+ 6298 6778
= 6779 1
+ 6279 6773
+ 1 6781
+ 6298 6777
+ 5 6783
= 6784 8
= 6783 1
+ 6279 6772
+ 6276 6787
+ 6298 6776
+ 6295 6789
= 6790 6316
+ 6298 6323
+ 6296 6332
= 6792 6793
* 112 519
+ 6795 8
+ 6795 1
+ 5 6797
= 6796 6798
all 6799
spec 34 6279 1009
spec 6800 6277 6801
spec 6794 112 6802
refl 6788
law 6804
subst 6791 6787 6717 6803 6805
+ 6298 6316
+ 6295 6332
= 6807 6808
spec 6800 6276 6801
spec 6809 6772 6810
subst 6786 6788 6718 6806 6811
refl 6782
law 6813
subst 6785 6781 6718 6812 6814
+ 6298 8
+ 5 6332
= 6816 6817
spec 6800 1 6801
spec 6818 6773 6819
subst 6780 6782 6719 6815 6820
+ 112 6407
+ 6279 6822
+ 127 6410
+ 6298 6824
= 6825 6332
= 6824 1
+ 112 6406
+ 1 6828
+ 127 6409
+ 5 6830
= 6831 8
= 6830 1
+ 112 6277
+ 6276 6834
+ 127 6296
+ 6295 6836
= 6837 6316
= 128 5177
spec 15 112 1009
spec 6839 6277 6840
refl 6835
law 6842
subst 6838 6834 6772 6841 6843
+ 127 6316
+ 6295 128
= 6845 6846
+ 364 8
+ 5 1146
= 6848 6849
all 6850
spec 34 112 1009
spec 6851 6276 6852
spec 6847 6277 6853
subst 6833 6835 6773 6844 6854
refl 6829
law 6856
subst 6832 6828 6773 6855 6857
+ 127 8
+ 5 128
= 6859 6860
spec 6851 1 6852
spec 6861 6406 6862
subst 6827 6829 6774 6858 6863
refl 6823
law 6865
subst 6826 6822 6774 6864 6866
+ 6666 1
+ 6298 128
= 6868 6869
+ 6795 5
+ 6871 1
= 6872 6796
all 6873
spec 23 6279 1009
spec 6874 112 6875
spec 6870 6407 6876
subst 6771 6823 6775 6867 6877
subst 6771 6775 6719 6821 6878
refl 6767
law 6880
subst 6770 6766 6719 6879 6881
+ 6667 1
+ 6297 6868
= 6883 6884
spec 6341 6280 6342
spec 6885 6407 6886
subst 6716 6767 6720 6882 6887
subst 6716 6720 6673 6765 6888
refl 6712
law 6890
subst 6715 6711 6673 6889 6891
+ 6668 1
+ 17 6883
= 6893 6894
spec 1158 6281 1159
spec 6895 6407 6896
subst 6670 6712 6674 6892 6897
subst 6670 6674 6285 6710 6898
+ 6282 5005
+ 6668 6265
= 6901 6893
= 6265 1
* 6399 1
* 6403 5
= 6905 1
* 6398 1
+ 55 6907
* 51 5
* 6402 5
+ 6909 6910
= 6911 1
+ 1 6907
+ 5 6910
= 6914 8
= 6910 1
* 6275 1
+ 6917 6606
* 6294 5
* 512 5
+ 6919 6920
= 6921 1
+ 6276 6606
+ 6295 6920
= 6924 6316
* 512 1
= 6926 6619
spec 66 364 1009
spec 6927 1 6928
refl 6923
law 6930
subst 6925 6606 6277 6929 6931
+ 1 6920
= 6921 6933
= 6919 1
* 127 6277
* 364 6296
= 6937 1
* 1 127
* 6939 364
* 6279 1
* 5 6606
= 6941 6942
spec 86 1 1009
spec 85 127 6944
spec 6943 364 6945
* 127 1
* 6947 364
* 364 5
* 6949 512
= 6950 6619
= 6606 6277
spec 66 127 1009
spec 6952 1 6953
refl 6948
law 6955
subst 6951 6947 6939 6954 6956
= 1 6950
* 6949 1
* 364 59
= 6959 6960
* 6920 1
* 512 59
= 6962 6963
all 6964
spec 86 127 1009
spec 6965 1 6966
spec 6961 364 6967
subst 6958 6948 6936 6968 6956
subst 6938 6948 6940 6957 6969
subst 6938 6940 6276 6946 6970
* 127 6606
* 364 6920
= 6973 6606
refl 6972
law 6975
subst 6974 6606 6277 6929 6976
* 6294 1
* 364 6926
= 6978 6979
spec 6965 364 6966
spec 6980 1 6981
subst 6935 6972 6936 6977 6982
subst 6935 6936 6276 6971 6983
refl 6918
law 6985
subst 6934 6917 6276 6984 6986
subst 6922 6923 6406 6932 6987
* 6402 1
+ 6978 6926
= 6989 6990
* 6562 1
* 6335 1
+ 6993 59
= 6992 6994
all 6995
spec 80 6275 1009
spec 6996 364 6997
spec 6991 1 6998
subst 6916 6918 6406 6988 6999
refl 6913
law 7001
subst 6915 6907 6406 7000 7002
+ 1 6910
= 6911 7004
spec 56 1 1009
refl 6908
law 7007
subst 7005 55 1 7006 7008
subst 6912 6913 6407 7003 7009
* 6403 1
+ 55 6989
= 7011 7012
spec 6613 6398 6614
spec 7013 1 7014
subst 6906 6908 6407 7010 7015
= 6265 64
subst 7017 4396 6399 6649 6268
subst 6903 6904 6407 7016 7018
refl 6900
law 7020
subst 6902 5005 6407 7019 7021
+ 1 6265
= 6273 7023
= 6261 1
= 6261 5177
= 6260 1
= 6260 70
refl 6254
law 7029
subst 7028 4396 6399 6649 7030
subst 7027 6433 6289 6479 7031
refl 6255
law 7033
subst 7026 6254 6289 7032 7034
subst 7025 6319 6282 6353 7035
+ 6255 5005
refl 7037
law 7038
subst 7024 6255 6282 7036 7039
subst 6274 6900 6665 7022 7040
subst 6274 6665 6285 6899 7041
subst 6274 6285 6248 6664 7042
subst 6263 5005 17 6272 7043
subst 6253 6255 512 6259 7044
mp 6249 6250 7045
intro 7046
mp 6246 1009 7047
intro 7048
gen 7049
mp 6240 1009 7050
intro 7051
dne 7052
mp 6237 1009 7053
intro 7054
gen 7055
mp 465 6232 7056
intro 7057
dne 7058
mp 479 6226 7059
intro 7060
intro 7061
intro 7062
gen 7063
gen 7064
gen 7065
gen 7066
gen 7067
mp 489 6219 7068
intro 7069
* 127 112
+ 7071 17
* 666 7072
+ 112 7073
= 7074 1
* 5 112
* 1 7076
* 17 112
* 1 7078
* 112 112
* 17 7080
* 1 7081
+ 17 7078
+ 5 7083
+ 7082 7084
+ 7079 7085
+ 7077 7086
+ 64 7087
* 5 7072
+ 7089 112
* 7090 561
+ 7091 17
= 1 7092
= 7092 1
+ 7082 7083
+ 7079 7095
+ 7077 7096
+ 64 7097
+ 7098 5
* 5 17
* 17 127
* 5 7101
* 112 127
* 5 7103
* 127 127
* 112 7105
* 5 7106
+ 112 7103
+ 7107 7108
+ 7104 7109
+ 7102 7110
+ 7100 7111
+ 7112 17
= 7113 1
+ 7097 5
+ 64 7115
+ 7111 17
+ 7100 7117
+ 7100 1
= 7118 7119
= 7117 1
+ 7096 5
+ 7077 7122
+ 7110 17
+ 7102 7124
+ 7102 1
= 7125 7126
= 7124 1
+ 7095 5
+ 7079 7129
+ 7109 17
+ 7104 7131
+ 7104 1
= 7132 7133
= 7131 1
+ 7083 5
+ 7082 7136
+ 7108 17
+ 7107 7138
+ 7107 1
= 7139 7140
= 7138 1
+ 5 7078
+ 17 7143
+ 112 25
+ 17 113
= 7145 7146
all 6861
spec 34 17 1009
spec 7148 5 7149
spec 7147 7078 7150
+ 7078 5
+ 17 7152
+ 7103 17
+ 112 7154
= 7155 113
+ 7103 1
+ 1 7103
= 7157 7158
spec 15 7078 1009
spec 7159 5 7160
refl 7153
law 7162
subst 7156 7152 7143 7161 7163
+ 7108 1
+ 112 7157
= 7165 7166
+ 987 1
= 7168 6859
all 7169
spec 23 17 1009
spec 7170 7078 7171
spec 7167 5 7172
subst 7142 7153 7144 7164 7173
subst 7142 7144 7084 7151 7174
refl 7137
law 7176
subst 7141 7136 7084 7175 7177
+ 7109 1
+ 7107 7165
= 7179 7180
* 364 364
* 127 7182
* 17 7183
+ 7184 5
+ 7185 1
+ 7184 8
= 7186 7187
all 7188
spec 23 7082 1009
spec 7189 7083 7190
spec 7181 5 7191
subst 7135 7137 7085 7178 7192
refl 7130
law 7194
subst 7134 7129 7085 7193 7195
+ 7110 1
+ 7104 7179
= 7197 7198
* 17 6275
+ 7200 5
+ 7201 1
+ 7200 8
= 7202 7203
all 7204
spec 23 7079 1009
spec 7205 7095 7206
spec 7199 5 7207
subst 7128 7130 7086 7196 7208
refl 7123
law 7210
subst 7127 7122 7086 7209 7211
+ 7111 1
+ 7102 7197
= 7213 7214
* 112 364
* 17 7216
+ 7217 5
+ 7218 1
+ 7217 8
= 7219 7220
all 7221
spec 23 7077 1009
spec 7222 7096 7223
spec 7215 5 7224
subst 7121 7123 7087 7212 7225
refl 7116
law 7227
subst 7120 7115 7087 7226 7228
+ 7112 1
+ 7100 7213
= 7230 7231
+ 7152 1
+ 7078 8
= 7233 7234
all 7235
spec 23 64 1009
spec 7236 7097 7237
spec 7232 5 7238
subst 7114 7116 7088 7229 7239
= 7092 42
= 7091 1
+ 7079 17
+ 64 7243
+ 51 112
* 7244 7245
+ 7104 112
+ 7100 7247
* 7248 1129
= 7249 1
+ 64 7077
+ 7251 7096
+ 7100 7102
+ 7253 1
+ 7100 7126
= 7254 7255
spec 7236 7077 7237
spec 7256 7096 7257
* 64 7245
* 7243 7245
+ 7259 7260
* 7100 1129
* 7247 1129
+ 7262 7263
= 7264 1
+ 7251 7260
+ 7253 7263
= 7267 7254
= 7263 1
+ 7079 7082
+ 7270 7083
+ 7104 7107
+ 7272 1
+ 7104 7140
= 7273 7274
spec 7205 7082 7206
spec 7275 7083 7276
* 7079 7245
* 17 7245
+ 7278 7279
* 7104 1129
* 112 1129
+ 7281 7282
= 7283 1
+ 7270 7279
+ 7272 7282
= 7286 7273
= 7282 1
+ 6446 7078
* 112 51
+ 7290 7103
= 7291 7158
spec 53 17 1009
refl 7289
law 7294
subst 7292 6446 17 7293 7295
* 112 216
+ 7290 238
= 7297 7298
* 127 8
* 127 5
+ 7301 6947
= 7300 7302
all 7303
spec 74 17 1009
spec 7304 51 7305
spec 7299 112 7306
subst 7288 7289 7083 7296 7307
refl 7285
law 7309
subst 7287 7279 7083 7308 7310
+ 1 7282
= 7283 7312
= 7281 1
* 7079 51
* 7079 112
+ 7315 7316
* 7104 51
* 7104 127
+ 7318 7319
= 7320 1
+ 7079 7316
+ 7104 7319
= 7323 7133
= 7319 1
* 7078 112
* 1 7326
* 7103 127
* 5 7328
= 7329 59
* 7103 1
* 112 6947
= 7331 7332
* 7301 1
* 127 59
= 7334 7335
all 7336
spec 86 17 1009
spec 7337 112 7338
spec 7333 112 7339
refl 7327
law 7341
subst 7330 7326 7081 7340 7342
* 7104 1
* 5 7331
= 7344 7345
spec 85 7078 6944
spec 7346 112 7347
subst 7325 7327 7082 7343 7348
refl 7322
law 7350
subst 7324 7316 7082 7349 7351
+ 1 7319
= 7320 7353
spec 53 7079 1009
refl 7317
law 7356
subst 7354 7315 7079 7355 7357
subst 7321 7322 7270 7352 7358
* 7104 216
+ 7318 7344
= 7360 7361
* 7200 8
* 7200 5
* 7200 1
+ 7364 7365
= 7363 7366
all 7367
spec 74 7079 1009
spec 7368 51 7369
spec 7362 112 7370
subst 7314 7317 7270 7359 7371
refl 7280
law 7373
subst 7313 7278 7270 7372 7374
subst 7284 7285 7271 7311 7375
* 7247 1
+ 7344 238
= 7377 7378
* 7201 1
+ 7365 59
= 7380 7381
all 7382
spec 80 7079 1009
spec 7383 17 7384
spec 7379 7245 7385
subst 7269 7280 7271 7376 7386
subst 7269 7271 7096 7277 7387
refl 7266
law 7389
subst 7268 7260 7096 7388 7390
+ 1 7263
= 7264 7392
= 7262 1
* 64 51
* 64 112
+ 7395 7396
* 7100 51
* 7100 127
+ 7398 7399
= 7400 1
+ 64 7396
+ 7100 7399
= 7403 7119
* 7100 1
* 5 70
= 7405 7406
spec 85 5 6944
spec 7407 112 7408
refl 7402
law 7410
subst 7404 7396 7077 7409 7411
+ 1 7399
= 7400 7413
spec 53 64 1009
refl 7397
law 7416
subst 7414 7395 64 7415 7417
subst 7401 7402 7251 7412 7418
* 7100 216
+ 7398 7405
= 7420 7421
* 7078 8
* 7078 5
* 7078 1
+ 7424 7425
= 7423 7426
all 7427
spec 74 64 1009
spec 7428 51 7429
spec 7422 112 7430
subst 7394 7397 7251 7419 7431
refl 7261
law 7433
subst 7393 7259 7251 7432 7434
subst 7265 7266 7252 7391 7435
* 7248 1
+ 7405 7377
= 7437 7438
* 7152 1
+ 7425 59
= 7440 7441
all 7442
spec 80 64 1009
spec 7443 7243 7444
spec 7439 7245 7445
subst 7250 7261 7252 7436 7446
subst 7250 7252 7098 7258 7447
* 7244 283
* 7248 561
= 7450 7437
= 561 1
+ 112 51
spec 6839 51 6840
= 1 1141
= 1141 1
+ 112 0
s 7457
= 6625 193
add0 112
law 7460
refl 7458
law 7462
subst 7459 7457 112 7461 7463
addS 112 0
law 7465
subst 7456 7458 283 7464 7466
refl 7453
law 7468
subst 7455 7453 283 7467 7469
subst 7452 7453 7245 7454 7470
refl 7449
law 7472
subst 7451 283 7245 7471 7473
* 1 561
= 7091 7475
= 7090 1
+ 64 7079
+ 7478 17
+ 7100 7104
+ 7480 1
+ 7100 7133
= 7481 7482
spec 7236 7079 7237
spec 7483 17 7484
= 7090 4021
= 7089 1
* 1 7143
* 5 25
+ 7100 59
= 7489 7490
spec 73 5 6497
spec 7491 7078 7492
= 7089 59
= 7072 1
= 7072 42
= 6947 6939
spec 66 112 1009
spec 7497 17 7498
refl 445
law 7500
subst 7496 348 7078 7499 7501
subst 7495 7152 7143 7161 7502
refl 448
law 7504
subst 7494 445 7143 7503 7505
subst 7487 7488 7478 7493 7506
refl 449
law 7508
subst 7486 448 7478 7507 7509
subst 7477 7479 7244 7485 7510
refl 450
law 7512
subst 7476 449 7244 7511 7513
subst 7242 7449 7246 7474 7514
subst 7242 7246 7098 7448 7515
refl 451
law 7517
subst 7241 450 7098 7516 7518
subst 7094 7099 7088 7240 7519
subst 7093 451 7088 7520 7518
+ 7082 7143
+ 7079 7522
+ 7077 7523
+ 64 7524
+ 17 7525
+ 17 7103
+ 7107 7527
+ 7104 7528
+ 7102 7529
+ 7100 7530
+ 112 7531
= 7532 1
+ 17 7524
+ 64 7534
+ 112 7530
+ 7100 7536
= 7537 7119
= 7536 1
+ 17 7523
+ 7077 7540
+ 112 7529
+ 7102 7542
= 7543 7126
= 7542 1
+ 17 7522
+ 7079 7546
+ 112 7528
+ 7104 7548
= 7549 7133
= 7548 1
+ 7082 7144
+ 112 7527
+ 7107 7553
= 7554 7140
refl 7552
law 7556
subst 7555 7144 7084 7151 7557
+ 112 7140
+ 7107 113
= 7559 7560
spec 7148 7082 7149
spec 7561 7143 7562
subst 7551 7552 7085 7558 7563
refl 7547
law 7565
subst 7550 7546 7085 7564 7566
+ 112 7133
+ 7104 113
= 7568 7569
spec 7148 7079 7149
spec 7570 7522 7571
subst 7545 7547 7086 7567 7572
refl 7541
law 7574
subst 7544 7540 7086 7573 7575
+ 112 7126
+ 7102 113
= 7577 7578
spec 7148 7077 7149
spec 7579 7523 7580
subst 7539 7541 7087 7576 7581
refl 7535
law 7583
subst 7538 7534 7087 7582 7584
+ 112 7119
+ 7100 113
= 7586 7587
spec 7148 64 7149
spec 7588 7524 7589
subst 7533 7535 7088 7585 7590
= 7074 113
= 7073 1
* 1 112
+ 1 7594
+ 51 7595
* 7596 7143
* 5 127
+ 5 7598
+ 51 7599
* 7600 7527
= 7601 1
+ 7077 7270
+ 64 7603
+ 7143 7604
+ 7102 7272
+ 7100 7606
+ 7527 7607
= 7608 1
+ 7082 7078
+ 7079 7610
+ 7077 7611
+ 64 7612
+ 5 7613
+ 7107 7103
+ 7104 7615
+ 7102 7616
+ 7100 7617
+ 17 7618
= 7619 1
+ 5 7612
+ 64 7621
+ 17 7617
+ 7100 7623
= 7624 7119
= 7623 1
+ 5 7611
+ 7077 7627
+ 17 7616
+ 7102 7629
= 7630 7126
= 7629 1
+ 5 7610
+ 7079 7633
+ 17 7615
+ 7104 7635
= 7636 7133
+ 17 7140
+ 7107 25
= 7638 7639
spec 1137 7082 1138
spec 7640 7078 7641
refl 7634
law 7643
subst 7637 7633 7522 7642 7644
+ 17 7133
+ 7104 25
= 7646 7647
spec 1137 7079 1138
spec 7648 7610 7649
subst 7632 7634 7523 7645 7650
refl 7628
law 7652
subst 7631 7627 7523 7651 7653
+ 17 7126
+ 7102 25
= 7655 7656
spec 1137 7077 1138
spec 7657 7611 7658
subst 7626 7628 7524 7654 7659
refl 7622
law 7661
subst 7625 7621 7524 7660 7662
+ 17 7119
+ 7100 25
= 7664 7665
spec 1137 64 1138
spec 7666 7612 7667
subst 7620 7622 7525 7663 7668
+ 7078 7604
+ 5 7670
+ 7103 7607
+ 17 7672
= 7673 25
= 7672 1
+ 7078 7603
+ 64 7676
+ 7103 7606
+ 7100 7678
= 7679 7119
= 7678 1
+ 7078 7270
+ 7077 7682
+ 7103 7272
+ 7102 7684
= 7685 7126
= 7684 1
+ 7078 7082
+ 7079 7688
+ 7103 7107
+ 7104 7690
= 7691 7133
spec 7159 7082 7160
refl 7689
law 7694
subst 7692 7688 7610 7693 7695
+ 7103 7133
+ 7104 7157
= 7697 7698
+ 6275 8
+ 6275 1
+ 5 7701
= 7700 7702
all 7703
spec 34 7078 1009
spec 7704 7079 7705
spec 7699 7082 7706
subst 7687 7689 7611 7696 7707
refl 7683
law 7709
subst 7686 7682 7611 7708 7710
+ 7103 7126
+ 7102 7157
= 7712 7713
spec 7704 7077 7705
spec 7714 7270 7715
subst 7681 7683 7612 7711 7716
refl 7677
law 7718
subst 7680 7676 7612 7717 7719
+ 7103 7119
+ 7100 7157
= 7721 7722
spec 7704 64 7705
spec 7723 7603 7724
subst 7675 7677 7613 7720 7725
refl 7671
law 7727
subst 7674 7670 7613 7726 7728
+ 7527 1
+ 17 7157
= 7730 7731
spec 1158 7078 1159
spec 7732 7604 7733
subst 7609 7671 7614 7729 7734
subst 7609 7614 7525 7669 7735
* 51 7143
* 7595 7143
+ 7737 7738
* 51 7527
* 7599 7527
+ 7740 7741
= 7742 1
+ 7143 7738
+ 7527 7741
= 7745 7730
= 7741 1
+ 7077 7082
+ 7478 7748
+ 7102 7107
+ 7480 7750
= 7751 1
+ 7079 7748
+ 64 7753
+ 7104 7750
+ 7100 7755
= 7756 7119
+ 7104 7126
+ 7102 7133
= 7758 7759
+ 7200 1
+ 5 7761
= 7203 7762
all 7763
spec 34 7079 1009
spec 7764 7077 7765
spec 7760 7082 7766
refl 7754
law 7768
subst 7757 7753 7603 7767 7769
spec 7483 7748 7484
subst 7752 7754 7604 7770 7771
* 7594 7143
+ 7488 7773
* 5 7527
* 7598 7527
+ 7775 7776
= 7777 1
+ 7478 7773
+ 7480 7776
= 7780 7481
= 7776 1
* 7594 5
* 7594 7078
+ 7783 7784
* 7598 17
* 7598 7103
+ 7786 7787
= 7788 1
+ 7077 7784
+ 7102 7787
= 7791 7126
= 7787 1
* 112 7078
* 1 7794
* 127 7103
* 5 7796
= 7797 59
= 7796 1
* 348 112
* 7071 127
= 7801 6939
refl 7800
law 7803
subst 7802 348 7078 7499 7804
= 1 7801
* 7071 1
* 127 238
= 7807 7808
all 6961
spec 86 112 1009
spec 7810 17 7811
spec 7809 112 7812
subst 7806 7800 7794 7813 7804
subst 7799 7800 7326 7805 7814
subst 7799 7326 7081 7340 7815
refl 7795
law 7817
subst 7798 7794 7081 7816 7818
* 7598 1
* 5 6947
= 7820 7821
spec 85 112 6944
spec 7822 7078 7823
subst 7793 7795 7082 7819 7824
refl 7790
law 7826
subst 7792 7784 7082 7825 7827
+ 1 7787
= 7788 7829
= 7786 1
* 1 148
* 5 146
= 7833 59
spec 7497 5 7498
refl 7832
law 7836
subst 7834 148 7076 7835 7837
spec 7822 5 7823
subst 7831 7832 7077 7838 7839
refl 7785
law 7841
subst 7830 7783 7077 7840 7842
subst 7789 7790 7748 7828 7843
* 7598 25
+ 7786 7820
= 7845 7846
* 17 364
* 7848 8
* 7848 5
* 7848 1
+ 7850 7851
= 7849 7852
all 7853
spec 74 7594 1009
spec 7854 5 7855
spec 7847 7078 7856
subst 7782 7785 7748 7844 7857
refl 7779
law 7859
subst 7781 7773 7748 7858 7860
+ 1 7776
= 7777 7862
refl 7774
law 7864
subst 7863 7488 7478 7493 7865
subst 7778 7779 7749 7861 7866
* 7599 1
+ 59 7820
= 7868 7869
spec 79 7594 6523
spec 7870 7143 7871
subst 7747 7774 7749 7867 7872
subst 7747 7749 7604 7772 7873
refl 7744
law 7875
subst 7746 7738 7604 7874 7876
+ 1 7741
= 7742 7878
= 7740 1
* 51 7078
+ 6909 7881
* 51 7103
+ 5961 7883
= 7884 1
+ 5 7881
+ 17 7883
= 7887 25
spec 56 7078 1009
refl 7886
law 7890
subst 7888 7881 7078 7889 7891
+ 1 7883
= 7884 7893
spec 56 5 1009
refl 7882
law 7896
subst 7894 6909 5 7895 7897
subst 7885 7886 7143 7892 7898
* 51 25
+ 5961 55
= 7900 7901
* 51 8
+ 6909 55
= 7903 7904
all 7905
spec 74 51 1009
spec 7906 5 7907
spec 7902 7078 7908
subst 7880 7882 7143 7899 7909
refl 7739
law 7911
subst 7879 7737 7143 7910 7912
subst 7743 7744 7605 7877 7913
* 7600 1
+ 55 7868
= 7915 7916
spec 6613 7595 6614
spec 7917 7143 7918
subst 7602 7739 7605 7914 7919
subst 7602 7605 7525 7736 7920
* 7596 445
* 7600 7072
= 7923 7915
refl 7922
law 7925
subst 7924 445 7143 7503 7926
* 1 7072
= 7073 7928
= 666 1
+ 7595 51
+ 7599 51
= 7932 1
+ 51 7594
+ 1 7934
+ 5 216
+ 51 8
= 7936 7937
spec 34 1 1009
spec 33 51 7939
spec 7938 7594 7940
+ 7594 51
+ 1 7942
+ 7598 51
+ 5 7944
= 7945 8
+ 7598 1
+ 1 7598
= 7947 7948
spec 15 7594 1009
spec 7949 51 7950
refl 7943
law 7952
subst 7946 7942 7934 7951 7953
+ 7599 1
+ 5 7947
= 7955 7956
spec 22 7594 6392
spec 7957 51 7958
subst 7933 7943 7935 7954 7959
subst 7933 7935 7596 7941 7960
s 7595
= 1 7932
+ 7595 0
s 7964
+ 7599 0
s 7966
= 7967 193
add0 7595
law 7969
refl 7965
law 7971
subst 7968 7964 7595 7970 7972
addS 7595 0
law 7974
subst 7933 7965 7962 7973 7975
refl 7931
law 7977
subst 7963 7931 7962 7976 7978
= 666 193
= 568 1
* 7245 1
* 1129 5
= 7983 1
+ 55 238
+ 6909 7301
= 7986 1
+ 1 238
+ 5 7301
= 7989 8
spec 7497 1 7498
refl 7988
law 7992
subst 7990 238 7594 7991 7993
+ 1 7301
= 7986 7995
refl 7985
law 7997
subst 7996 55 1 7006 7998
subst 7987 7988 7595 7994 7999
* 1129 1
+ 55 6947
= 8001 8002
spec 6613 112 6614
spec 8003 1 8004
subst 7984 7985 7595 8000 8005
= 568 64
refl 288
law 8008
subst 8007 283 7245 7471 8009
subst 7981 7982 7595 8006 8010
refl 444
law 8012
subst 7980 288 7595 8011 8013
subst 7930 7962 7931 7979 8014
subst 7930 7931 7596 7961 8015
refl 446
law 8017
subst 7929 444 7596 8016 8018
subst 7593 7922 7597 7927 8019
subst 7593 7597 7525 7921 8020
refl 447
law 8022
subst 7592 446 7525 8021 8023
subst 7075 7526 7088 7591 8024
subst 7075 7088 451 7521 8025
gen 8026
gen 8027
gen 8028
gen 8029
mp 456 7070 8030
intro 8031
imp 423 5779
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 204 8037
all 8038
spec 8038 1 1009
spec 92 1 1009
mp 92 8040 8041
intro 8042
imp 287 5779
all 8044
imp 8045 89
all 8046
imp 8047 89
imp 379 8048
imp 8038 8049
all 8050
= 7 0
imp 8052 89
all 8053
imp 8054 89
imp 8055 434
all 8056
imp 8057 89
all 8058
imp 8059 89
imp 97 8060
ind 8038
* 6 112
s 8063
* 8064 1
* 303 0
s 8066
= 8065 8067
imp 8068 89
all 8069
imp 8070 89
imp 8055 8071
all 8072
spec 8058 0 1009
spec 181 1 1009
imp 97 186
imp 4275 8076
= 665 17
imp 8078 89
all 8079
imp 8080 89
imp 108 4315
imp 8081 8082
all 8083
spec 125 193 1009
spec 8084 0 8085
spec 8077 1 8086
mp 8055 8087 1009
spec 97 1 1009
mp 97 8088 8089
mp 180 8075 8090
intro 8091
dne 8092
intro 8093
gen 8094
mp 8073 8074 8095
intro 8096
intro 8097
mp 8061 8062 8098
spec 4964 5 4965
mp 102 8100 4967
mp 379 8101 1009
mp 204 1009 8102
= 7 561
imp 8104 89
all 8105
imp 8106 89
* 4431 17
s 8108
= 5789 8109
imp 8110 89
all 8111
imp 8112 89
imp 8107 8113
all 8114
imp 8115 89
all 8116
imp 8117 89
* 384 5
= 8119 6004
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
= 169 112
imp 8126 89
all 8127
imp 8128 89
= 113 112
imp 8130 89
all 8131
imp 8132 89
* 514 5
= 8134 6015
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 5770 8141
imp 5942 8142
imp 4429 8143
imp 4422 8144
imp 3901 4479
imp 229 8146
all 8147
* 685 5
s 6047
= 8149 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 379 8157
imp 4560 8158
imp 8148 8159
imp 4475 8160
all 8161
= 216 519
imp 8163 89
all 8164
imp 8165 89
= 59 690
imp 8167 89
all 8168
imp 8169 89
imp 363 8170
imp 229 8171
all 8172
* 3685 5
* 4652 1
s 8175
= 8174 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 379 8183
imp 375 8184
imp 8173 8185
imp 8166 8186
all 8187
all 8188
spec 400 112 1009
spec 8189 17 8190
spec 8162 17 8191
spec 8145 5 8192
mp 359 8193 1009
mp 371 8194 1009
spec 92 17 1009
mp 8133 8195 8196
mp 8129 8197 1009
= 7 563
imp 8199 89
all 8200
imp 8201 89
* 6155 17
s 8203
= 6187 8204
imp 8205 89
all 8206
imp 8207 89
imp 8202 8208
all 8209
imp 8210 89
all 8211
imp 8212 89
= 7 913
imp 8214 89
all 8215
imp 8216 89
* 4738 1
* 4772 17
s 8219
= 8218 8220
imp 8221 89
all 8222
imp 8223 89
imp 8217 8224
all 8225
imp 8226 89
all 8227
imp 8228 89
* 127 8204
+ 8230 17
* 6155 8231
s 8232
= 6187 8233
imp 8234 89
all 8235
imp 8236 89
imp 8202 8237
all 8238
* 17 6004
+ 8240 1
spec 8227 8241 1009
* 3685 1
= 8243 5
imp 8244 89
all 8245
imp 8246 89
s 6265
* 5838 8248
* 112 8248
+ 8250 5
* 4431 8251
s 8252
= 1 8233
* 6155 1
s 8255
* 127 8256
+ 8257 1
* 6155 8258
s 8259
* 6157 8256
= 8260 8261
* 4772 1
s 8263
* 5 8264
+ 8265 1
* 4772 8266
s 8267
* 4772 5
s 8269
* 8270 8264
= 8268 8271
all 8272
spec 411 4431 1009
spec 8273 112 8274
spec 8262 5 8275
refl 8253
law 8277
subst 8254 8253 8249 8276 8278
imp 3388 89
* 6157 8204
= 6187 8281
imp 8282 89
all 8283
imp 8284 89
* 4772 364
s 8286
= 8243 8287
imp 8288 89
all 8289
imp 8290 89
* 8287 5
= 8243 8292
imp 8293 89
all 8294
imp 8295 89
imp 8291 8296
= 6107 17
imp 8298 89
all 8299
imp 8300 89
= 6107 69
imp 8302 89
all 8303
imp 8304 89
imp 8301 8305
all 8306
* 193 512
s 8308
spec 249 8309 1009
spec 8307 5838 8310
spec 8297 8248 8311
= 7 364
imp 8313 89
all 8314
imp 8315 89
= 8218 8287
imp 8317 89
all 8318
imp 8319 89
imp 6184 8320
spec 8321 1 1009
spec 209 127 5722
spec 252 1 1009
spec 251 127 8324
mp 8202 8325 1009
mp 3725 8323 8326
mp 8280 8327 1009
mp 8316 8322 8328
mp 6191 8312 8329
mp 8285 1009 8330
intro 8331
* 4772 112
s 8333
* 8287 8334
= 8218 8335
imp 8336 89
all 8337
imp 8338 89
subst 5195 1 127 1009 5314
* 2336 1
= 8341 5
imp 8342 89
all 8343
imp 8344 89
* 8248 5838
= 1 8281
* 6157 1
* 1 6157
= 8348 8349
spec 66 5838 1009
spec 8350 8248 8351
refl 8249
law 8353
subst 8347 8249 8346 8352 8354
* 760 1
= 8356 8204
imp 8357 89
all 8358
imp 8359 89
= 8341 8334
imp 8361 89
all 8362
imp 8363 89
* 8334 5
= 8341 8365
imp 8366 89
all 8367
imp 8368 89
imp 8364 8369
* 899 1
= 8371 17
imp 8372 89
all 8373
imp 8374 89
= 8371 69
imp 8376 89
all 8377
imp 8378 89
imp 8375 8379
all 8380
* 561 512
s 8382
spec 249 8383 1009
spec 8381 8248 8384
spec 8370 5838 8385
* 8383 17
= 8387 8248
spec 8358 17 1009
mp 8388 8389 1009
intro 8390
mp 8360 8386 8391
subst 8345 8346 8249 8355 8392
subst 8339 127 1 8340 8393
mp 8285 1009 8394
intro 8395
mp 8280 8332 8396
intro 8397
dne 8398
subst 8247 8249 8253 8279 8399
intro 8400
gen 8401
mp 8239 8242 8402
intro 8403
mp 8229 1009 8404
intro 8405
gen 8406
mp 8122 1009 8407
intro 8408
dne 8409
mp 8213 1009 8410
intro 8411
gen 8412
mp 8125 8198 8413
intro 8414
dne 8415
mp 8118 1009 8416
intro 8417
gen 8418
mp 8036 8103 8419
intro 8420
dne 8421
intro 8422
intro 8423
gen 8424
mp 8051 8099 8425
mp 8039 8043 8426
intro 8427
intro 8428
gen 8429
gen 8430
mp 443 8032 8431
intro 8432
s 148
* 17 8434
+ 8435 5
* 112 8436
s 8437
= 8438 1
* 17 17
* 5 8440
* 1 8441
* 1 17
+ 8443 7100
+ 8442 8444
+ 51 8445
s 348
* 8447 8434
= 1 8448
= 8448 1
+ 51 7100
+ 51 8443
* 8451 8452
+ 51 7078
+ 51 7076
* 8454 8455
= 8456 1
+ 8442 7100
+ 8452 8458
* 5 7081
+ 8460 7078
+ 8455 8461
= 8462 1
+ 8443 8458
+ 51 8464
+ 7076 8461
+ 51 8466
= 8467 216
+ 8460 1
+ 7076 8469
+ 7076 1
+ 8460 8471
= 8470 8472
+ 7101 8
+ 7101 1
+ 5 8475
= 8474 8476
all 8477
spec 34 8443 1009
spec 8478 8442 8479
spec 8473 7100 8480
refl 8465
law 8482
subst 8468 8464 8445 8481 8483
+ 8455 1
+ 51 8471
= 8485 8486
+ 6609 1
= 8488 7937
all 8489
spec 23 51 1009
spec 8490 8443 8491
spec 8487 8458 8492
subst 8463 8465 8446 8484 8493
* 51 8452
* 7100 8452
+ 8495 8496
* 51 8455
* 7078 8455
+ 8498 8499
= 8500 1
+ 8452 8496
+ 8455 8499
= 8503 8485
= 8499 1
+ 7100 8442
+ 7078 1
+ 1 7078
= 8507 8508
spec 15 7100 1009
spec 8509 8442 8510
* 7100 8443
+ 7398 8512
* 7078 51
* 7078 7076
+ 8514 8515
= 8516 1
+ 7100 8512
+ 7078 8515
= 8519 8507
= 8515 1
* 1 8440
* 5 8522
* 5 7080
* 17 8524
= 8525 1
* 64 8440
spec 7407 8440 7408
* 59 8440
* 69 7080
* 1 7080
= 8530 8531
= 70 8443
spec 66 5 1009
spec 8533 1 8534
refl 8529
law 8536
subst 8532 59 64 8535 8537
= 1 8530
* 148 1
* 112 59
= 8540 8541
all 8542
spec 86 5 1009
spec 8543 1 8544
spec 84 8440 8545
subst 8539 8529 8523 8546 8537
subst 8526 8529 8527 8538 8547
subst 8526 8527 8442 8528 8548
* 17 8443
* 5 8550
* 112 7076
* 17 8552
= 8553 70
= 8552 1
* 8443 17
* 7076 1
* 5 238
= 8557 8558
spec 85 17 6944
spec 8559 17 8560
* 70 17
* 148 112
= 8563 7594
= 238 7594
spec 66 17 1009
spec 8565 1 8566
refl 8562
law 8568
subst 8564 70 8443 8567 8569
= 1 8563
spec 7337 1 7338
spec 8542 17 8572
subst 8571 8562 8550 8573 8569
subst 8555 8562 8556 8570 8574
subst 8555 8556 8522 8561 8575
refl 8551
law 8577
subst 8554 8550 8522 8576 8578
* 17 238
= 7425 8580
spec 8543 17 8544
spec 8581 8443 8582
subst 8521 8551 8523 8579 8583
subst 8521 8523 8442 8549 8584
refl 8518
law 8586
subst 8520 8512 8442 8585 8587
+ 1 8515
= 8516 8589
spec 53 7100 1009
refl 8513
law 8592
subst 8590 7398 7100 8591 8593
subst 8517 8518 8506 8588 8594
* 7078 216
+ 8514 7425
= 8596 8597
* 7103 8
* 7103 5
+ 8600 7331
= 8599 8601
all 8602
spec 74 7100 1009
spec 8603 51 8604
spec 8598 8443 8605
subst 8505 8513 8506 8595 8606
subst 8505 8506 8458 8511 8607
refl 8502
law 8609
subst 8504 8496 8458 8608 8610
+ 1 8499
= 8500 8612
= 8498 1
* 51 51
* 51 8443
+ 8615 8616
* 51 7076
+ 8615 8618
= 8619 1
+ 51 8616
+ 51 8618
= 8622 216
spec 56 8443 1009
refl 8621
law 8625
subst 8623 8616 8443 8624 8626
+ 1 8618
= 8619 8628
spec 56 51 1009
refl 8617
law 8631
subst 8629 8615 51 8630 8632
subst 8620 8621 8452 8627 8633
* 51 216
+ 8615 55
= 8635 8636
spec 7906 51 7907
spec 8637 8443 8638
subst 8614 8617 8452 8634 8639
refl 8497
law 8641
subst 8613 8495 8452 8640 8642
subst 8501 8502 8459 8611 8643
* 8454 1
+ 55 7425
= 8645 8646
spec 6613 7100 6614
spec 8647 8452 8648
subst 8457 8497 8459 8644 8649
subst 8457 8459 8446 8494 8650
* 8451 402
* 8454 8434
= 8653 8645
= 8434 1
+ 8443 51
+ 1 7076
= 8471 8657
spec 15 8443 1009
spec 8658 51 8659
s 8443
+ 7076 51
= 1 8662
= 8662 1
+ 8443 0
s 8665
+ 7076 0
s 8667
= 8668 193
add0 8443
law 8670
refl 8666
law 8672
subst 8669 8665 8443 8671 8673
addS 8443 0
law 8675
subst 8664 8666 8661 8674 8676
refl 8656
law 8678
subst 8663 8656 8661 8677 8679
= 8434 193
refl 402
law 8682
subst 8681 70 8443 8567 8683
subst 8655 8661 8656 8680 8684
subst 8655 8656 8452 8660 8685
refl 8652
law 8687
subst 8654 402 8452 8686 8688
* 1 8434
= 8448 8690
= 8447 1
+ 7100 51
spec 8509 51 8510
s 7100
+ 7078 51
= 1 8696
= 8696 1
+ 7100 0
s 8699
+ 7078 0
s 8701
= 8702 193
add0 7100
law 8704
refl 8700
law 8706
subst 8703 8699 7100 8705 8707
addS 7100 0
law 8709
subst 8698 8700 8695 8708 8710
refl 8693
law 8712
subst 8697 8693 8695 8711 8713
= 8447 193
spec 8565 5 8566
refl 407
law 8717
subst 8715 69 7100 8716 8718
subst 8692 8695 8693 8714 8719
subst 8692 8693 8451 8694 8720
refl 408
law 8722
subst 8691 407 8451 8721 8723
subst 8450 8652 8453 8689 8724
subst 8450 8453 8446 8651 8725
subst 8449 408 8446 8726 8723
+ 8445 51
+ 7076 7078
+ 8460 8729
+ 8730 51
= 8731 1
+ 51 8444
+ 8442 8733
+ 8460 216
+ 51 8469
= 8735 8736
* 17 7106
+ 8738 8
+ 8738 1
+ 5 8740
= 8739 8741
all 8742
spec 34 8442 1009
spec 8743 51 8744
spec 8737 8444 8745
+ 8444 51
+ 8442 8747
+ 8729 51
+ 8460 8749
= 8750 8469
= 8749 1
+ 8443 8451
+ 7076 216
= 8754 8486
spec 8478 51 8479
spec 8755 7100 8756
+ 8443 8693
+ 7076 8696
= 8759 8471
refl 8758
law 8761
subst 8760 8693 8451 8694 8762
+ 8729 1
+ 7076 8507
= 8764 8765
+ 7101 5
+ 8767 1
= 8768 8474
all 8769
spec 23 8443 1009
spec 8770 7100 8771
spec 8766 51 8772
subst 8752 8758 8753 8763 8773
subst 8752 8753 8733 8757 8774
refl 8748
law 8776
subst 8751 8747 8733 8775 8777
+ 8730 1
+ 8460 8764
= 8779 8780
+ 8738 5
+ 8782 1
= 8783 8739
all 8784
spec 23 8442 1009
spec 8785 8444 8786
spec 8781 51 8787
subst 8732 8748 8734 8778 8788
subst 8732 8734 8446 8746 8789
s 8445
= 1 8731
+ 8445 0
s 8793
+ 8730 0
s 8795
= 8796 193
add0 8445
law 8798
refl 8794
law 8800
subst 8797 8793 8445 8799 8801
addS 8445 0
law 8803
subst 8732 8794 8791 8802 8804
refl 8728
law 8806
subst 8792 8728 8791 8805 8807
= 8438 193
= 8437 1
* 1 7100
+ 8811 5
+ 1 8812
* 17 8813
* 5 7078
+ 8815 17
+ 5 8816
* 112 8817
= 8818 1
* 17 8812
+ 70 8820
* 112 8816
+ 148 8822
= 8823 1
+ 8443 8820
+ 7076 8822
= 8826 8471
= 8822 1
* 17 8811
+ 8829 69
* 112 8815
+ 8831 348
= 8832 1
+ 8442 69
+ 8460 348
= 8835 8469
refl 8834
law 8837
subst 8836 69 7100 8716 8838
+ 1 348
= 8832 8840
= 8831 1
* 17 7100
* 1 8843
* 5 7794
= 8845 59
= 7794 1
* 7100 17
spec 8581 17 8582
* 69 17
= 7800 7594
refl 8850
law 8852
subst 8851 69 7100 8716 8853
= 1 7800
* 348 1
* 112 70
= 8856 8857
spec 7337 5 7338
spec 8858 17 8859
subst 8855 8850 8843 8860 8853
subst 8847 8850 8848 8854 8861
subst 8847 8848 8441 8849 8862
refl 8844
law 8864
subst 8846 8843 8441 8863 8865
* 8443 7100
spec 8559 7100 8560
* 70 7100
* 148 7078
= 8870 7079
refl 8869
law 8872
subst 8871 70 8443 8567 8873
= 1 8870
spec 8542 7100 8572
subst 8875 8869 8829 8876 8873
subst 8842 8869 8867 8874 8877
subst 8842 8867 8844 8868 8878
subst 8842 8844 8442 8866 8879
refl 8830
law 8881
subst 8841 8829 8442 8880 8882
subst 8833 8834 8458 8839 8883
+ 8815 1
* 112 8885
+ 8831 238
= 8886 8887
spec 7304 8811 7305
spec 8888 5 8889
subst 8828 8830 8458 8884 8890
refl 8825
law 8892
subst 8827 8820 8458 8891 8893
+ 1 8822
= 8823 8895
refl 8821
law 8897
subst 8896 70 8443 8567 8898
subst 8824 8825 8464 8894 8899
spec 7304 1 7305
spec 6459 8812 8901
subst 8819 8821 8464 8900 8902
subst 8819 8464 8445 8481 8903
= 8437 238
= 8436 1
+ 8812 1
+ 8816 5
= 8908 1
+ 8811 13
+ 8815 8
+ 5 8885
= 8911 8912
* 17 7103
+ 8914 8
+ 8914 1
+ 5 8916
= 8915 8917
all 8918
spec 34 8811 1009
spec 8919 1 8920
spec 8913 5 8921
+ 8811 8
+ 8815 18
= 8924 8885
refl 8923
law 8926
subst 8925 8 13 6654 8927
+ 8816 1
+ 8815 25
= 8929 8930
+ 8914 5
+ 8932 1
= 8933 8915
all 8934
spec 23 8811 1009
spec 8935 5 8936
spec 8931 1 8937
subst 8909 8923 8910 8928 8938
subst 8909 8910 8813 8922 8939
= 8436 13
= 8435 1
* 5 8452
* 17 8455
= 8944 1
+ 5 8811
spec 5748 8811 5749
* 5 8443
+ 6443 8948
* 17 7076
+ 6446 8950
= 8951 1
+ 5 8948
+ 17 8950
= 8954 25
= 8950 1
* 64 17
spec 7407 17 7408
* 59 17
* 69 112
= 8960 7594
refl 8959
law 8962
subst 8961 59 64 8535 8963
= 1 8960
spec 84 17 8545
subst 8965 8959 8948 8966 8963
subst 8956 8959 8957 8964 8967
subst 8956 8957 8811 8958 8968
refl 8953
law 8970
subst 8955 8948 8811 8969 8971
+ 1 8950
= 8951 8973
refl 8949
law 8975
subst 8974 6443 5 6469 8976
subst 8952 8953 8946 8972 8977
spec 6476 8443 6477
subst 8945 8949 8946 8978 8979
subst 8945 8946 8812 8947 8980
= 8435 70
refl 403
law 8983
subst 8982 402 8452 8686 8984
subst 8942 8943 8812 8981 8985
refl 404
law 8987
subst 8941 403 8812 8986 8988
subst 8906 8907 8813 8940 8989
refl 405
law 8991
subst 8905 404 8813 8990 8992
subst 8810 8814 8445 8904 8993
refl 406
law 8995
subst 8809 405 8445 8994 8996
subst 8439 8791 8728 8808 8997
subst 8439 8728 8446 8790 8998
subst 8439 8446 408 8727 8999
gen 9000
gen 9001
gen 9002
mp 412 8433 9003
intro 9004
* 4092 5
* 8383 1
s 9007
= 9006 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
= 58 364
imp 9016 89
all 9017
spec 4428 193 1009
spec 220 1 1009
mp 220 9019 9020
= 113 127
imp 9022 89
all 9023
imp 9024 89
imp 635 186
imp 986 9026
spec 8084 17 8085
spec 9027 112 9028
+ 193 5
= 9030 17
spec 421 5 1009
+ 6 17
= 9033 1
+ 51 13
+ 168 5
= 1 9036
= 9036 1
+ 51 17
+ 9039 5
= 9040 1
+ 51 18
= 9042 216
refl 7937
law 9044
subst 9043 8 13 6654 9045
+ 9039 1
= 9047 1132
spec 8490 5 8491
spec 9048 1 9049
subst 9041 7937 9035 9046 9050
= 9036 13
= 168 1
+ 5 51
spec 5748 51 5749
+ 17 51
= 1 9056
= 9056 1
+ 5 0
s 9059
+ 17 0
s 9061
= 9062 193
add0 5
law 9064
refl 9060
law 9066
subst 9063 9059 5 9065 9067
addS 5 0
law 9069
subst 9058 9060 6 9068 9070
refl 9054
law 9072
subst 9057 9054 6 9071 9073
subst 9053 9054 6609 9055 9074
refl 7
law 9076
subst 9052 6 6609 9075 9077
subst 9038 8488 9035 9051 9078
subst 9037 7 9035 9079 9077
+ 216 5
spec 8490 1 8491
spec 8489 5 9082
= 9033 42
= 6 1
+ 1 51
spec 15 1 1009
spec 14 51 9087
= 1 9054
= 9054 1
+ 1 0
s 9091
= 9060 193
add0 1
law 9094
refl 9092
law 9096
subst 9093 9091 1 9095 9097
addS 1 0
law 9099
subst 9090 9092 193 9098 9100
refl 9086
law 9102
subst 9089 9086 193 9101 9103
subst 9085 9086 216 9088 9104
refl 9030
law 9106
subst 9084 193 216 9105 9107
subst 9034 9081 9035 9083 9108
subst 9034 9035 7 9080 9109
subst 9034 7 17 1009 9110
mp 9031 9032 9111
intro 9112
mp 423 9029 9113
mp 9025 9114 1009
mp 5770 9021 9115
* 4586 5
s 8356
= 9117 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
* 4092 1
* 4091 4091
* 4091 9127
s 9128
= 9126 9129
imp 9130 89
all 9131
= 216 4091
imp 9133 89
all 9134
imp 9135 89
spec 346 380 1009
= 216 568
imp 9138 89
all 9139
imp 9140 89
imp 229 9141
imp 5950 9142
spec 236 168 1009
spec 9143 364 9144
mp 5946 9145 5982
mp 4475 9146 1009
mp 9136 9137 9147
* 563 690
s 9149
* 9150 5
s 8341
= 9151 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
* 561 17
* 561 4585
* 9160 9161
+ 9162 5
* 4586 9163
= 9164 9118
imp 9165 89
all 9166
imp 9167 89
* 283 5
* 283 4091
* 9169 9170
+ 9171 1
spec 9157 9172 1009
* 4092 9172
* 8383 9171
s 9175
= 9174 9176
spec 9166 9171 1009
= 9164 1
* 4092 9171
+ 9180 9126
* 4586 9162
+ 9182 9117
= 9183 1
+ 9180 9129
* 4585 4585
* 4585 9186
s 9187
+ 9182 9188
= 9189 1
* 513 9171
s 9191
+ 9180 9192
* 4483 9162
s 9194
+ 9182 9195
= 9196 1
+ 4092 513
* 9198 9171
s 9199
+ 4586 4483
* 9201 9162
s 9202
* 1 9162
s 9204
= 9203 9205
= 1 760
= 760 1
+ 283 168
* 9209 512
s 9210
+ 561 283
* 9212 519
s 9213
= 9214 1
+ 4091 513
s 9216
= 1 9201
+ 4586 1
+ 4585 1
s 9220
= 9219 9221
spec 11 4091 1009
spec 9222 513 9223
refl 9198
law 9225
subst 9218 9198 9217 9224 9226
= 9214 193
* 9212 1
+ 571 288
= 9229 9230
+ 563 5
* 9232 1
+ 5191 59
= 9233 9234
all 9235
spec 80 283 1009
spec 9236 168 9237
spec 9231 512 9238
refl 9211
law 9240
subst 9228 9210 9216 9239 9241
subst 9215 9217 9198 9227 9242
* 1 519
s 9244
= 760 9245
+ 283 17
s 9247
= 1 9212
addS 283 17
law 9250
refl 9209
law 9252
subst 9249 9209 9248 9251 9253
= 563 193
+ 561 112
= 1 9256
refl 9247
law 9258
subst 9257 9247 127 1009 9259
refl 561
law 9261
subst 9255 127 9247 9260 9262
subst 6621 9248 9209 9254 9263
refl 8383
law 9265
subst 9246 561 9209 9264 9266
subst 9208 9211 9198 9243 9267
subst 9207 8383 9198 9268 9266
refl 9200
law 9270
subst 9206 9198 8383 9269 9271
+ 9180 9191
s 9273
+ 9182 9194
s 9275
= 9276 193
= 1 9202
* 9201 1
* 4586 1
* 4483 1
+ 9280 9281
= 9279 9282
+ 9150 5
* 9284 1
* 9150 1
+ 9286 59
= 9285 9287
all 9288
spec 80 4092 1009
spec 9289 513 9290
spec 9283 9171 9291
refl 9199
law 9293
subst 9278 9199 9273 9292 9294
refl 9274
law 9296
subst 9277 9273 9199 9295 9297
addS 9180 9191
law 9299
subst 9197 9274 9200 9298 9300
subst 9197 9200 9176 9272 9301
+ 9182 193
= 9189 9303
= 1 9194
= 9194 1
* 168 9169
* 512 9170
* 9307 9308
* 519 9161
* 1 9310
= 9311 9187
* 283 9160
= 1 9313
= 9313 1
* 168 5
* 283 9316
* 283 17
* 561 9318
= 9319 571
refl 9317
law 9321
subst 9320 9316 512 1009 9322
+ 8815 7076
+ 7100 9324
+ 5 9325
= 1 9319
= 9319 1
+ 5 7100
* 7245 9329
* 1129 7083
= 9331 1
+ 9329 9324
+ 7083 1
+ 17 8507
= 9334 9335
spec 1158 7100 1159
spec 9336 9324 9337
* 51 9329
* 112 9329
+ 9339 9340
* 51 7083
* 127 7083
+ 9342 9343
= 9344 1
+ 9329 9340
+ 7083 9343
= 9347 9334
= 9343 1
+ 7076 8815
+ 1 7101
= 8475 9351
spec 15 7076 1009
spec 9352 8815 9353
* 112 7100
+ 148 9355
* 127 7078
+ 146 9357
= 9358 1
+ 7076 9355
+ 7101 9357
= 9361 8475
= 9357 1
* 5 348
* 17 7071
= 9365 70
refl 9364
law 9367
subst 9366 348 7078 7499 9368
* 7076 17
* 7101 1
* 17 6947
= 9371 9372
spec 8543 112 8544
spec 9373 17 9374
* 148 17
* 146 112
= 9377 7594
refl 9376
law 9379
subst 9378 148 7076 7835 9380
= 1 9377
* 146 1
* 127 70
= 9383 9384
spec 7810 5 7811
spec 9385 17 9386
subst 9382 9376 9355 9387 9380
subst 9363 9376 9370 9381 9388
subst 9363 9370 9364 9375 9389
subst 9363 9364 8815 9369 9390
refl 9360
law 9392
subst 9362 9355 8815 9391 9393
+ 1 9357
= 9358 9395
refl 9356
law 9397
subst 9396 148 7076 7835 9398
subst 9359 9360 9350 9394 9399
* 127 25
+ 146 6947
= 9401 9402
* 364 8
+ 6949 6606
= 9404 9405
all 9406
spec 74 112 1009
spec 9407 5 9408
spec 9403 7100 9409
subst 9349 9356 9350 9400 9410
subst 9349 9350 9324 9354 9411
refl 9346
law 9413
subst 9348 9340 9324 9412 9414
+ 1 9343
= 9344 9416
= 9342 1
* 51 7100
+ 6909 9419
+ 5961 7881
= 9421 1
+ 5 9419
+ 17 7881
= 9424 25
spec 56 7100 1009
refl 9423
law 9427
subst 9425 9419 7100 9426 9428
+ 1 7881
= 9421 9430
refl 9420
law 9432
subst 9431 6909 5 7895 9433
subst 9422 9423 9329 9429 9434
spec 7902 7100 7908
subst 9418 9420 9329 9435 9436
refl 9341
law 9438
subst 9417 9339 9329 9437 9439
subst 9345 9346 9333 9415 9440
spec 8003 9329 8004
subst 9332 9341 9333 9441 9442
subst 9332 9333 9326 9338 9443
* 7245 9316
* 1129 9318
= 9446 8001
= 9318 1
* 9039 5
* 7245 17
= 9450 1
+ 6909 69
+ 5961 348
= 9453 1
+ 5 69
+ 17 348
= 9456 25
refl 9455
law 9458
subst 9457 69 7100 8716 9459
= 9453 8840
refl 9452
law 9462
subst 9461 6909 5 7895 9463
subst 9454 9455 9329 9460 9464
= 7982 7985
spec 6613 17 6614
spec 9466 5 9467
subst 9451 9452 9329 9465 9468
= 9318 8443
= 283 1
spec 4022 51 4023
= 1 7453
= 7453 1
= 7458 193
add0 17
law 9476
refl 9062
law 9478
subst 9475 9061 17 9477 9479
addS 17 0
law 9481
subst 9474 9062 168 9480 9482
refl 9056
law 9484
subst 9473 9056 168 9483 9485
subst 9471 9056 9039 9472 9486
refl 9316
law 9488
subst 9470 168 9039 9487 9489
subst 9448 9449 9329 9469 9490
refl 9445
law 9492
subst 9447 9316 9329 9491 9493
* 1 9318
= 9319 9495
subst 9496 283 7245 7471 9322
subst 9328 9445 9330 9494 9497
subst 9328 9330 9326 9444 9498
subst 9327 9317 9326 9499 9322
+ 5 7076
* 9039 9501
+ 17 7101
* 7245 9503
= 9504 1
+ 7100 8815
+ 9501 9506
+ 7078 8914
+ 9503 9508
= 9509 1
+ 7076 9506
+ 5 9511
+ 7101 9508
+ 17 9513
= 9514 25
= 9513 1
+ 7100 9350
+ 7101 8914
+ 7078 9518
= 9519 8507
refl 9517
law 9521
subst 9520 9350 9324 9354 9522
+ 7101 8507
+ 7078 8475
= 9524 9525
+ 7216 8
+ 7216 1
+ 5 9528
= 9527 9529
all 9530
spec 34 7076 1009
spec 9531 7100 9532
spec 9526 8815 9533
subst 9516 9517 9325 9523 9534
refl 9512
law 9536
subst 9515 9511 9325 9535 9537
+ 9503 1
+ 17 8475
= 9539 9540
spec 1158 7076 1159
spec 9541 9506 9542
subst 9510 9512 9326 9538 9543
* 51 9501
* 17 9501
+ 9545 9546
* 51 9503
* 112 9503
+ 9548 9549
= 9550 1
+ 9501 9546
+ 9503 9549
= 9553 9539
= 9549 1
+ 69 8950
* 112 7101
+ 348 9557
= 9558 1
+ 7100 8950
+ 7078 9557
= 9561 8507
= 9557 1
* 7100 112
spec 8581 112 8582
* 348 127
= 9566 6939
refl 8960
law 9568
subst 9567 69 7100 8716 9569
= 1 9566
spec 8858 112 8859
subst 9571 8960 8950 9572 9569
subst 9563 8960 9564 9570 9573
subst 9563 9564 8815 9565 9574
refl 9560
law 9576
subst 9562 8950 8815 9575 9577
+ 1 9557
= 9558 9579
refl 9556
law 9581
subst 9580 69 7100 8716 9582
subst 9559 9560 9506 9578 9583
* 112 25
+ 348 238
= 9585 9586
spec 7304 5 7305
spec 9587 7076 9588
subst 9555 9556 9506 9584 9589
refl 9552
law 9591
subst 9554 9546 9506 9590 9592
+ 1 9549
= 9550 9594
= 9548 1
+ 6909 8618
* 51 7101
+ 5961 9598
= 9599 1
+ 5 8618
+ 17 9598
= 9602 25
spec 56 7076 1009
refl 9601
law 9605
subst 9603 8618 7076 9604 9606
+ 1 9598
= 9599 9608
refl 9597
law 9610
subst 9609 6909 5 7895 9611
subst 9600 9601 9501 9607 9612
spec 7902 7076 7908
subst 9596 9597 9501 9613 9614
refl 9547
law 9616
subst 9595 9545 9501 9615 9617
subst 9551 9552 9507 9593 9618
spec 9466 9501 9467
subst 9505 9547 9507 9619 9620
subst 9505 9507 9326 9544 9621
* 9039 9169
* 7245 9160
= 9624 7982
= 9160 1
* 7245 5
* 1129 17
= 9628 1
+ 6909 148
+ 5961 146
= 9631 1
+ 5 148
+ 17 146
= 9634 25
refl 9633
law 9636
subst 9635 148 7076 7835 9637
+ 1 146
= 9631 9639
refl 9630
law 9641
subst 9640 6909 5 7895 9642
subst 9632 9633 9501 9638 9643
spec 8003 5 8004
subst 9629 9630 9501 9644 9645
= 9160 8443
refl 9169
law 9648
subst 9647 283 7245 7471 9649
subst 9626 9627 9501 9646 9650
refl 9623
law 9652
subst 9625 9169 9501 9651 9653
* 1 9160
= 9313 9655
refl 9307
law 9657
subst 9656 168 9039 9487 9658
subst 9315 9623 9502 9654 9659
subst 9315 9502 9326 9622 9660
subst 9315 9326 9317 9500 9661
subst 9315 9317 4091 9323 9662
subst 9314 9307 4091 9663 9658
* 4585 1
= 9665 9187
= 1 9310
= 9310 1
* 512 283
* 9669 4091
* 519 561
* 9671 4585
* 1 4585
= 9672 9673
* 519 1
= 9675 9244
spec 66 512 1009
spec 9676 283 9677
refl 9670
law 9679
subst 9674 9669 4091 9678 9680
= 1 9672
* 9671 1
* 519 571
= 9683 9684
* 690 5
* 9686 1
* 690 59
= 9687 9688
all 9689
spec 86 512 1009
spec 9690 283 9691
spec 9685 4091 9692
subst 9682 9670 9308 9693 9680
subst 9668 9670 9127 9681 9694
refl 9308
law 9696
subst 9667 9308 9127 9695 9697
refl 9128
law 9699
subst 9666 9127 9308 9698 9700
subst 9312 4091 9307 9664 9701
* 9160 1
* 4483 9703
* 9313 9675
= 9704 9705
* 6064 59
* 690 1
* 568 9708
= 9707 9709
all 9710
* 5188 59
* 3665 70
= 9712 9713
all 9714
all 9715
spec 354 168 1009
spec 9716 512 9717
spec 9711 9169 9718
spec 9706 9170 9719
subst 9306 9309 9128 9702 9720
refl 9191
law 9722
subst 9305 9191 9128 9721 9723
refl 9185
law 9725
subst 9304 9128 9191 9724 9726
subst 9190 9193 9176 9302 9727
+ 9182 1
= 9183 9729
refl 9181
law 9731
subst 9730 9126 9129 1009 9732
subst 9184 9185 9176 9728 9733
+ 9162 1
* 4586 9735
+ 9182 9280
= 9736 9737
* 9150 8
+ 9151 9286
= 9739 9740
all 9741
spec 74 4092 1009
spec 9742 9171 9743
spec 9738 1 9744
subst 9179 9181 9176 9734 9745
mp 9177 9178 9746
intro 9747
mp 9168 9173 9748
intro 9749
mp 9159 1009 9750
intro 9751
gen 9752
mp 9132 9148 9753
intro 9754
dne 9755
mp 9125 1009 9756
intro 9757
gen 9758
mp 9018 9116 9759
intro 9760
dne 9761
mp 9015 1009 9762
intro 9763
gen 9764
mp 378 1009 9765
intro 9766
dne 9767
intro 9768
intro 9769
intro 9770
intro 9771
gen 9772
gen 9773
gen 9774
gen 9775
mp 401 9005 9776
intro 9777
* 7071 69
= 9779 1
* 112 83
* 112 69
* 127 9782
= 9783 1
* 112 7406
* 146 148
= 1 9786
spec 9385 70 9386
refl 350
law 9789
subst 9787 350 9785 9788 9790
= 9783 6947
= 9782 1
* 17 148
= 1 9794
= 9794 1
= 9794 70
refl 7406
law 9798
subst 9797 70 8443 8567 9799
subst 9796 8948 8811 8969 9800
subst 9795 7406 8811 9801 9799
* 17 64
= 9355 1
* 1 69
= 9364 59
refl 9805
law 9807
subst 9806 69 7100 8716 9808
* 8443 5
spec 8559 5 8560
* 70 5
= 9376 8443
refl 9812
law 9814
subst 9813 70 8443 8567 9815
= 1 9376
spec 8542 5 8572
subst 9817 9812 9803 9818 9815
subst 9804 9812 9810 9816 9819
subst 9804 9810 9805 9811 9820
subst 9804 9805 8811 9809 9821
= 9782 238
refl 83
law 9824
subst 9823 59 64 8535 9825
subst 9793 9803 8811 9822 9826
subst 9793 8811 7406 9802 9827
refl 9781
law 9829
subst 9792 83 7406 9828 9830
subst 9784 9785 350 9791 9831
spec 7809 59 7812
subst 9780 9781 350 9832 9833
gen 9834
gen 9835
gen 9836
gen 9837
mp 355 9778 9838
intro 9839
spec 337 1 1009
mp 229 9841 1009
* 168 1
* 17 8440
s 9844
= 9843 9845
imp 9846 89
all 9847
imp 9848 89
s 59
* 6 9850
= 9851 341
spec 9847 9850 1009
s 64
* 193 9854
* 1 1
* 1 9856
s 9857
= 9855 9858
subst 4752 5 193 1009 4754
s 6
* 6 5
s 9862
* 9861 9863
= 9864 1
+ 9856 9857
+ 9856 9866
+ 9856 9867
+ 1 9868
+ 1 9869
+ 1 9870
+ 51 9871
+ 51 9872
* 193 193
* 193 9874
s 9875
* 6 6
* 6 9877
s 9878
= 1 9879
= 9879 1
+ 9872 51
+ 339 340
+ 339 9883
+ 339 9884
+ 5 9885
+ 5 9886
+ 5 9887
+ 51 9888
+ 9889 51
= 9890 1
+ 9871 51
+ 51 9892
+ 9888 51
+ 51 9894
= 9895 216
= 9894 1
+ 51 9870
+ 1 9898
spec 7938 9870 7940
+ 9870 51
+ 1 9901
+ 9887 51
+ 5 9903
= 9904 8
= 9903 1
+ 51 9869
+ 1 9907
spec 7938 9869 7940
+ 9869 51
+ 1 9910
+ 9886 51
+ 5 9912
= 9913 8
= 9912 1
+ 51 9868
+ 1 9916
spec 7938 9868 7940
+ 9868 51
+ 1 9919
+ 9885 51
+ 5 9921
= 9922 8
= 9921 1
+ 51 9867
+ 9856 9925
+ 339 216
+ 339 1
+ 51 9928
= 9927 9929
+ 8440 8
+ 8440 1
+ 5 9932
= 9931 9933
all 9934
spec 34 9856 1009
spec 9935 51 9936
spec 9930 9867 9937
+ 9867 51
+ 9856 9939
+ 9884 51
+ 339 9941
= 9942 9928
= 9941 1
+ 51 9866
+ 9856 9945
spec 9930 9866 9937
+ 9866 51
+ 9856 9948
+ 9883 51
+ 339 9950
= 9951 9928
= 9950 1
+ 51 9857
+ 9856 9954
spec 9930 9857 9937
+ 9857 51
+ 9856 9957
+ 340 51
+ 339 9959
= 9960 9928
+ 340 1
+ 1 340
= 9962 9963
spec 15 9857 1009
spec 9964 51 9965
refl 9958
law 9967
subst 9961 9957 9954 9966 9968
+ 9883 1
+ 339 9962
= 9970 9971
+ 8440 5
+ 9973 1
= 9974 9931
all 9975
spec 23 9856 1009
spec 9976 9857 9977
spec 9972 51 9978
subst 9953 9958 9955 9969 9979
subst 9953 9955 9945 9956 9980
refl 9949
law 9982
subst 9952 9948 9945 9981 9983
+ 9884 1
+ 339 9970
= 9985 9986
spec 9976 9866 9977
spec 9987 51 9988
subst 9944 9949 9946 9984 9989
subst 9944 9946 9925 9947 9990
refl 9940
law 9992
subst 9943 9939 9925 9991 9993
+ 9885 1
+ 339 9985
= 9995 9996
spec 9976 9867 9977
spec 9997 51 9998
subst 9924 9940 9926 9994 9999
subst 9924 9926 9916 9938 10000
refl 9920
law 10002
subst 9923 9919 9916 10001 10003
+ 9886 1
+ 5 9995
= 10005 10006
spec 22 9868 6392
spec 10007 51 10008
subst 9915 9920 9917 10004 10009
subst 9915 9917 9907 9918 10010
refl 9911
law 10012
subst 9914 9910 9907 10011 10013
+ 9887 1
+ 5 10005
= 10015 10016
spec 22 9869 6392
spec 10017 51 10018
subst 9906 9911 9908 10014 10019
subst 9906 9908 9898 9909 10020
refl 9902
law 10022
subst 9905 9901 9898 10021 10023
+ 9888 1
+ 5 10015
= 10025 10026
spec 22 9870 6392
spec 10027 51 10028
subst 9897 9902 9899 10024 10029
subst 9897 9899 9872 9900 10030
refl 9893
law 10032
subst 9896 9892 9872 10031 10033
+ 9889 1
+ 51 10025
= 10035 10036
spec 8490 9871 8491
spec 10037 51 10038
subst 9891 9893 9873 10034 10039
s 9872
= 1 9890
+ 9872 0
s 10043
+ 9889 0
s 10045
= 10046 193
add0 9872
law 10048
refl 10044
law 10050
subst 10047 10043 9872 10049 10051
addS 9872 0
law 10053
subst 9891 10044 10041 10052 10054
refl 9882
law 10056
subst 10042 9882 10041 10055 10057
= 9879 193
= 9878 1
+ 1 9856
+ 1 10061
+ 51 10062
* 216 10063
+ 5 339
+ 5 10065
+ 51 10066
* 6609 10067
= 10068 1
+ 1 9867
+ 10063 10070
+ 5 9884
+ 10067 10072
= 10073 1
+ 10062 10070
+ 51 10075
+ 10066 10072
+ 51 10077
= 10078 216
= 10077 1
+ 10061 10070
+ 1 10081
+ 10065 10072
+ 5 10083
= 10084 8
= 10083 1
+ 9856 10070
+ 1 10087
+ 339 10072
+ 5 10089
= 10090 8
+ 339 8
+ 5 9928
= 10092 10093
spec 9935 1 9936
spec 10094 9867 10095
refl 10088
law 10097
subst 10091 10087 9869 10096 10098
+ 10065 1
= 10100 10093
spec 22 9856 6392
spec 10101 10070 10102
subst 10086 10088 9870 10099 10103
refl 10082
law 10105
subst 10085 10081 9870 10104 10106
+ 10066 1
+ 5 10100
= 10108 10109
spec 22 10061 6392
spec 10110 10070 10111
subst 10080 10082 9871 10107 10112
refl 10076
law 10114
subst 10079 10075 9871 10113 10115
+ 10067 1
+ 51 10108
= 10117 10118
spec 8490 10062 8491
spec 10119 10070 10120
subst 10074 10076 9872 10116 10121
* 51 10063
* 1 10063
+ 10123 10124
* 51 10067
* 5 10067
+ 10126 10127
= 10128 1
+ 10063 10124
+ 10067 10127
= 10131 10117
= 10127 1
* 1 10062
+ 52 10134
* 5 10066
+ 6443 10136
= 10137 1
+ 1 10134
+ 5 10136
= 10140 8
= 10136 1
* 1 10061
+ 9856 10143
* 5 10065
+ 339 10145
= 10146 9928
* 5 8
+ 339 59
= 10148 10149
spec 73 1 6497
spec 10150 9856 10151
refl 10144
law 10153
subst 10147 10143 9866 10152 10154
spec 10150 10061 10151
subst 10142 10144 9867 10155 10156
refl 10139
law 10158
subst 10141 10134 9867 10157 10159
+ 1 10136
= 10137 10161
refl 10135
law 10163
subst 10162 52 1 6505 10164
subst 10138 10139 10070 10160 10165
spec 6512 10062 6513
subst 10133 10135 10070 10166 10167
refl 10130
law 10169
subst 10132 10124 10070 10168 10170
+ 1 10127
= 10128 10172
= 10126 1
* 51 10062
+ 8615 10175
* 51 10066
+ 8615 10177
= 10178 1
+ 51 10175
+ 51 10177
= 10181 216
= 10177 1
* 51 10061
+ 55 10184
* 51 10065
+ 6909 10186
= 10187 1
+ 1 10184
+ 5 10186
= 10190 8
= 10186 1
* 51 9856
+ 55 10193
* 51 339
+ 6909 10195
= 10196 1
+ 1 10193
+ 5 10195
= 10199 8
spec 56 9856 1009
refl 10198
law 10202
subst 10200 10193 9856 10201 10203
+ 1 10195
= 10196 10205
refl 10194
law 10207
subst 10206 55 1 7006 10208
subst 10197 10198 10061 10204 10209
spec 7906 1 7907
spec 7905 9856 10211
subst 10192 10194 10061 10210 10212
refl 10189
law 10214
subst 10191 10184 10061 10213 10215
+ 1 10186
= 10187 10217
refl 10185
law 10219
subst 10218 55 1 7006 10220
subst 10188 10189 10062 10216 10221
spec 7905 10061 10211
subst 10183 10185 10062 10222 10223
refl 10180
law 10225
subst 10182 10175 10062 10224 10226
+ 1 10177
= 10178 10228
refl 10176
law 10230
subst 10229 8615 51 8630 10231
subst 10179 10180 10063 10227 10232
spec 8637 10062 8638
subst 10174 10176 10063 10233 10234
refl 10125
law 10236
subst 10173 10123 10063 10235 10237
subst 10129 10130 10071 10171 10238
spec 6613 1 6614
spec 6612 10063 10240
subst 10069 10125 10071 10239 10241
subst 10069 10071 9872 10122 10242
* 216 9874
* 6609 9877
= 10245 6610
= 9877 1
* 216 216
* 6609 6609
= 10249 1
+ 216 10061
spec 8489 10061 9082
* 1 216
+ 8635 10253
* 51 6609
* 5 6609
+ 10255 10256
= 10257 1
+ 216 10253
+ 6609 10256
= 10260 8488
= 10256 1
+ 52 9856
+ 6443 339
+ 1 339
= 10264 10265
refl 10263
law 10267
subst 10266 52 1 6505 10268
spec 6512 1 6513
subst 10262 10263 10061 10269 10270
refl 10259
law 10272
subst 10261 10253 10061 10271 10273
+ 1 10256
= 10257 10275
= 10255 1
+ 8615 6909
= 10278 1
+ 51 55
+ 51 6909
= 10281 216
refl 10280
law 10283
subst 10282 55 1 7006 10284
+ 1 6909
= 10278 10286
refl 8636
law 10288
subst 10287 8615 51 8630 10289
subst 10279 10280 216 10285 10290
spec 8637 1 8638
subst 10277 8636 216 10291 10292
refl 10254
law 10294
subst 10276 8635 216 10293 10295
subst 10258 10259 10251 10274 10296
spec 6612 216 10240
subst 10250 10254 10251 10297 10298
subst 10250 10251 10063 10252 10299
* 216 193
* 6609 6
= 10302 6610
refl 10301
law 10304
subst 10303 193 216 9105 10305
* 1 6
= 9877 10307
refl 9874
law 10309
subst 10308 193 216 9105 10310
subst 10247 10301 10248 10306 10311
subst 10247 10248 10063 10300 10312
refl 10244
law 10314
subst 10246 9874 10063 10313 10315
* 1 9877
= 9878 10317
refl 9875
law 10319
subst 10318 193 216 9105 10320
subst 10060 10244 10064 10316 10321
subst 10060 10064 9872 10243 10322
refl 9876
law 10324
subst 10059 9875 9872 10323 10325
subst 9881 10041 9882 10058 10326
subst 9881 9882 9873 10040 10327
subst 9880 9876 9873 10328 10325
+ 51 216
+ 51 10061
* 10330 10331
+ 51 6609
+ 51 10065
* 10333 10334
= 10335 1
+ 1 10070
+ 51 10337
+ 10331 10338
+ 5 10072
+ 51 10340
+ 10334 10341
= 10342 1
+ 10061 10338
+ 51 10344
+ 10065 10341
+ 51 10346
= 10347 216
= 10346 1
+ 9856 10338
+ 1 10350
+ 339 10341
+ 5 10352
= 10353 8
= 10352 1
+ 9856 10337
+ 51 10356
+ 339 10340
+ 51 10358
= 10359 216
= 10358 1
spec 10094 10070 10095
subst 10361 10088 9870 10099 10362
refl 10357
law 10364
subst 10360 10356 9870 10363 10365
spec 9930 10337 9937
subst 10355 10357 9898 10366 10367
refl 10351
law 10369
subst 10354 10350 9898 10368 10370
spec 10101 10338 10102
subst 10349 10351 9899 10371 10372
subst 10349 9899 9872 9900 10373
refl 10345
law 10375
subst 10348 10344 9872 10374 10376
+ 10334 1
+ 51 10100
= 10378 10379
spec 8490 10061 8491
spec 10380 10338 10381
subst 10343 10345 9873 10377 10382
* 51 10331
* 216 10331
+ 10384 10385
* 51 10334
* 6609 10334
+ 10387 10388
= 10389 1
+ 10331 10385
+ 10334 10388
= 10392 10378
= 10388 1
+ 1 9866
+ 10331 10395
+ 5 9883
+ 10334 10397
= 10398 1
+ 10061 10395
+ 51 10400
+ 10065 10397
+ 51 10402
= 10403 216
= 10402 1
+ 9856 10395
+ 1 10406
+ 339 10397
+ 5 10408
= 10409 8
spec 10094 9866 10095
refl 10407
law 10412
subst 10410 10406 10070 10411 10413
spec 10101 10395 10102
subst 10405 10407 10337 10414 10415
refl 10401
law 10417
subst 10404 10400 10337 10416 10418
spec 10380 10395 10381
subst 10399 10401 10338 10419 10420
* 1 10331
+ 10384 10422
* 5 10334
+ 10387 10424
= 10425 1
+ 10331 10422
+ 10334 10424
= 10428 10378
= 10424 1
+ 52 10143
+ 6443 10145
= 10432 1
+ 1 10143
+ 5 10145
= 10435 8
refl 10434
law 10437
subst 10436 10143 9866 10152 10438
+ 1 10145
= 10432 10440
refl 10431
law 10442
subst 10441 52 1 6505 10443
subst 10433 10434 10395 10439 10444
spec 6512 10061 6513
subst 10430 10431 10395 10445 10446
refl 10427
law 10448
subst 10429 10422 10395 10447 10449
+ 1 10424
= 10425 10451
= 10387 1
+ 8615 10184
+ 8615 10186
= 10455 1
+ 51 10184
+ 51 10186
= 10458 216
refl 10457
law 10460
subst 10459 10184 10061 10213 10461
= 10455 10217
refl 10454
law 10464
subst 10463 8615 51 8630 10465
subst 10456 10457 10331 10462 10466
spec 8637 10061 8638
subst 10453 10454 10331 10467 10468
refl 10423
law 10470
subst 10452 10384 10331 10469 10471
subst 10426 10427 10396 10450 10472
spec 6612 10331 10240
subst 10394 10423 10396 10473 10474
subst 10394 10396 10338 10421 10475
refl 10391
law 10477
subst 10393 10385 10338 10476 10478
+ 1 10388
= 10389 10480
refl 10386
law 10482
subst 10481 10384 10331 10469 10483
subst 10390 10391 10339 10479 10484
* 10333 1
+ 55 6610
= 10486 10487
spec 6613 216 6614
spec 10488 10331 10489
subst 10336 10386 10339 10485 10490
subst 10336 10339 9873 10383 10491
* 193 1
s 10493
* 10330 10494
* 10333 9863
= 10496 10486
= 9863 1
+ 10061 51
+ 10065 51
= 10500 1
+ 51 9856
+ 1 10502
spec 7938 9856 7940
+ 9856 51
+ 1 10505
+ 339 51
+ 5 10507
= 10508 8
= 9928 10265
spec 15 9856 1009
spec 10510 51 10511
refl 10506
law 10513
subst 10509 10505 10502 10512 10514
spec 10101 51 10102
subst 10501 10506 10503 10515 10516
subst 10501 10503 10331 10504 10517
s 10061
= 1 10500
+ 10061 0
s 10521
+ 10065 0
s 10523
= 10524 193
add0 10061
law 10526
refl 10522
law 10528
subst 10525 10521 10061 10527 10529
addS 10061 0
law 10531
subst 10501 10522 10519 10530 10532
refl 10499
law 10534
subst 10520 10499 10519 10533 10535
= 9863 193
= 9862 1
* 216 1
* 6609 5
= 10540 1
+ 55 9856
+ 6909 339
= 10543 10265
refl 10542
law 10545
subst 10544 55 1 7006 10546
spec 6612 1 10240
subst 10541 10542 10061 10547 10548
= 9862 64
refl 10493
law 10551
subst 10550 193 216 9105 10552
subst 10538 10539 10061 10549 10553
refl 10494
law 10555
subst 10537 10493 10061 10554 10556
subst 10498 10519 10499 10536 10557
subst 10498 10499 10331 10518 10558
refl 10495
law 10560
subst 10497 10494 10331 10559 10561
* 1 9863
= 9864 10563
s 193
= 9861 1
+ 216 51
+ 6609 51
= 10568 1
+ 51 9086
+ 51 9054
= 10571 216
refl 10570
law 10573
subst 10572 9086 216 9088 10574
spec 8489 51 9082
subst 10569 10570 10330 10575 10576
s 216
= 1 10568
+ 216 0
s 10580
+ 6609 0
s 10582
= 10583 193
add0 216
law 10585
refl 10581
law 10587
subst 10584 10580 216 10586 10588
addS 216 0
law 10590
subst 10569 10581 10578 10589 10591
refl 10567
law 10593
subst 10579 10567 10578 10592 10594
= 9861 193
refl 10565
law 10597
subst 10596 193 216 9105 10598
subst 10566 10578 10567 10595 10599
subst 10566 10567 10330 10577 10600
* 10565 10494
refl 10602
law 10603
subst 10564 10565 10330 10601 10604
subst 9865 10495 10332 10562 10605
subst 9865 10332 9873 10492 10606
subst 9865 9873 9876 10329 10607
subst 9859 193 5 9860 10608
mp 9852 9853 10609
intro 10610
mp 9849 1009 10611
intro 10612
gen 10613
mp 196 9842 10614
intro 10615
dne 10616
intro 10617
gen 10618
mp 347 9840 10619
intro 10620
spec 198 1 1009
= 0 1
imp 10623 89
imp 229 10624
spec 189 0 1009
spec 10625 1 10626
mp 229 10627 1009
subst 5195 1 0 1009 5314
mp 10623 10628 10629
intro 10630
mp 192 10622 10631
intro 10632
gen 10633
mp 338 10621 10634
intro 10635
imp 316 89
all 10637
= 4985 17
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 616 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
* 193 5
spec 300 10649 1009
spec 10648 17 10650
imp 624 89
all 10652
imp 10653 89
spec 10652 1 1009
imp 4992 624
* 381 1
+ 10657 5
= 10658 512
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 3869 10663
imp 10664 89
imp 10665 4290
all 10666
= 309 519
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 307 10672
imp 10673 89
= 519 318
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 307 10679
imp 10680 89
imp 10674 10681
all 10682
all 10683
spec 329 112 1009
spec 10684 17 10685
spec 10667 5 10686
spec 10656 1 10687
mp 316 10688 1009
mp 325 10655 10689
intro 10690
mp 10654 1009 10691
intro 10692
gen 10693
mp 10638 10651 10694
intro 10695
dne 10696
gen 10697
gen 10698
gen 10699
mp 336 10636 10700
intro 10701
mp 315 1009 5131
intro 10703
dne 10704
mp 307 1009 10705
mp 313 1009 1009
intro 10707
intro 10708
mp 315 1009 10709
intro 10710
dne 10711
spec 464 1 1009
= 1 5144
subst 10714 309 127 1009 5152
subst 3354 309 318 5153 10715
mp 319 10713 10716
intro 10717
mp 466 1009 10718
intro 10719
gen 10720
mp 312 10712 10721
intro 10722
dne 10723
mp 322 10706 10724
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
mp 330 10702 10731
intro 10732
= 289 168
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 287 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 299 10743
all 10744
= 7 168
imp 10746 89
all 10747
imp 10748 89
+ 9843 5
= 10750 0
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 10749 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
ind 299
+ 58 0
= 10762 0
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 220 10767
imp 10768 89
spec 10758 0 1009
mp 220 1009 9020
* 193 0
+ 10772 0
= 10773 0
spec 10764 0 1009
* 6 0
+ 10776 0
= 10777 1
mul0 193
law 10779
add0 10772
law 10781
subst 10778 10772 0 10780 10782
mp 10774 10775 10783
intro 10784
mp 10766 10771 10785
intro 10786
mp 10769 10770 10787
intro 10788
mp 10760 10761 10789
+ 571 5
= 10791 283
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 8107 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
mp 293 1009 1009
intro 10802
intro 10803
mp 295 1009 10804
intro 10805
dne 10806
+ 5191 5
= 10808 561
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 8202 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
= 6 283
imp 10819 89
s 168
+ 10821 1
= 10822 561
imp 10823 89
all 10824
imp 10825 89
+ 571 168
= 10827 283
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
spec 10816 6 1009
imp 9053 89
+ 828 1
= 10837 5
imp 10838 89
all 10839
imp 10840 89
imp 10836 10841
imp 4315 10842
spec 210 6 1009
spec 10843 283 10844
mp 4258 10845 1009
mp 10820 10846 1009
mp 10826 1009 10847
+ 288 6
= 10849 168
spec 10829 1 1009
+ 568 168
= 10852 1
s 289
s 5175
= 10855 193
refl 10854
law 10857
subst 10856 289 17 1009 10858
addS 288 5
law 10860
subst 10853 10854 168 10859 10861
mp 10850 10851 10862
intro 10863
mp 10831 10848 10864
intro 10865
mp 10834 10835 10866
intro 10867
mp 10818 1009 10868
intro 10869
+ 571 0
= 10871 283
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 5950 10876
imp 10877 89
spec 10816 0 1009
spec 220 112 1009
mp 5950 1009 10880
* 283 193
+ 10882 0
= 10883 168
spec 10873 193 1009
+ 5616 0
= 10886 1
+ 288 283
= 5460 1
+ 64 1
+ 64 168
= 10890 10891
= 1 561
= 1 168
refl 6
law 10895
subst 10894 6 283 1009 10896
refl 283
law 10898
subst 10893 283 6 10897 10899
+ 58 6
refl 10901
law 10902
subst 10892 6 283 10900 10903
subst 10889 10849 168 10862 10904
mulS 283 1
law 10906
add0 10882
law 10908
subst 10887 10882 10888 10907 10909
subst 10887 10888 168 10905 10910
mp 10884 10885 10911
intro 10912
mp 10875 10881 10913
intro 10914
mp 10878 10879 10915
intro 10916
mp 10818 1009 10917
intro 10918
mp 10820 10870 10919
intro 10920
dne 10921
mp 10818 1009 10922
intro 10923
gen 10924
mp 292 10807 10925
intro 10926
dne 10927
intro 10928
mp 295 1009 5349
intro 10930
dne 10931
mp 287 10929 10932
mp 10801 1009 10933
intro 10934
gen 10935
mp 298 1009 10936
intro 10937
dne 10938
intro 10939
gen 10940
mp 10745 10790 10941
gen 10942
mp 301 10733 10943
intro 10944
= 8 283
imp 10946 89
all 10947
imp 10948 89
imp 10949 268
imp 229 10950
all 10951
imp 10952 272
imp 10953 89
imp 10954 89
imp 229 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 280 10960
all 10961
= 8 0
imp 10963 89
all 10964
imp 10965 89
imp 10966 268
imp 229 10967
all 10968
imp 10969 200
imp 10970 89
imp 10971 89
imp 229 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
ind 280
= 59 168
imp 10979 89
all 10980
imp 10981 89
imp 10966 10982
imp 229 10983
all 10984
imp 102 89
imp 10985 10986
imp 10987 89
imp 10988 89
imp 220 10989
imp 10990 89
spec 10975 193 1009
= 216 0
imp 10993 89
all 10994
imp 10995 89
spec 181 0 1009
imp 108 229
imp 225 10998
all 10999
spec 125 51 1009
spec 11000 1 11001
spec 10999 0 11002
mp 229 11003 1009
mp 10966 11004 1009
mp 10996 10997 11005
intro 11006
dne 11007
intro 11008
intro 11009
gen 11010
mp 10985 1009 11011
mp 102 11012 4967
intro 11013
mp 10988 10771 11014
intro 11015
mp 10991 10992 11016
intro 11017
mp 10977 10978 11018
= 8 561
imp 11020 89
all 11021
imp 11022 89
imp 11023 268
imp 229 11024
all 11025
imp 635 89
imp 11026 11027
imp 11028 89
imp 11029 89
imp 229 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
* 5 168
= 216 11036
imp 11037 89
all 11038
imp 11039 89
* 17 283
= 59 11041
imp 11042 89
all 11043
imp 11044 89
imp 10949 11045
imp 229 11046
all 11047
= 113 11036
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11048 11053
imp 11054 89
imp 11055 89
imp 11040 11056
imp 11057 89
spec 11033 10307 1009
= 216 168
imp 11060 89
all 11061
imp 11062 89
spec 236 1 1009
spec 235 6 11064
mp 229 11065 1009
spec 220 5 1009
mp 11063 11066 11067
mp 11040 1009 11068
imp 10894 89
= 70 112
imp 11071 89
all 11072
imp 11073 89
= 70 148
imp 11075 89
all 11076
imp 11077 89
imp 11074 11078
spec 249 1 1009
spec 248 5 11080
spec 11079 168 11081
imp 363 416
imp 229 11083
spec 11084 1 1009
mp 229 11085 1009
spec 251 17 8324
spec 209 168 5722
mp 10949 11088 1009
mp 11070 11089 1009
mp 287 11087 11090
mp 264 11086 11091
mp 268 11082 11092
mp 11045 1009 11093
intro 11094
= 64 11036
spec 11043 5 1009
= 8443 11041
subst 5195 1 168 1009 5314
* 1 283
= 288 11100
spec 66 168 1009
spec 11101 5 11102
subst 11098 168 1 11099 11103
mp 11096 11097 11104
intro 11105
mp 11045 1009 11106
intro 11107
mp 11070 11095 11108
intro 11109
dne 11110
intro 11111
intro 11112
gen 11113
mp 11048 1009 11114
= 8 11036
imp 11116 89
all 11117
imp 11118 89
spec 4015 1 4016
spec 5889 10307 11120
mp 121 11121 1009
spec 259 1 1009
spec 258 6 11123
mp 11063 11124 11067
mp 11119 11122 11125
mp 11052 11115 11126
intro 11127
mp 11055 11069 11128
intro 11129
mp 11058 11059 11130
intro 11131
intro 11132
mp 121 1009 1009
intro 11134
intro 11135
mp 273 1009 11136
intro 11137
dne 11138
mp 121 11133 11139
intro 11140
mp 271 1009 1009
intro 11142
intro 11143
mp 273 1009 11144
intro 11145
dne 11146
mp 271 11141 11147
intro 11148
mp 274 1009 1009
intro 11150
intro 11151
mp 276 1009 11152
intro 11153
dne 11154
mp 274 11149 11155
intro 11156
mp 276 1009 4219
intro 11158
dne 11159
mp 229 11157 11160
intro 11161
mp 277 11162 1009
mp 11035 1009 11163
intro 11164
gen 11165
mp 279 1009 11166
intro 11167
dne 11168
intro 11169
gen 11170
mp 10962 11019 11171
gen 11172
mp 282 10945 11173
intro 11174
+ 6446 1
= 11176 69
imp 11177 89
all 11178
imp 11179 89
= 25 6446
imp 11181 89
all 11182
imp 11183 89
= 113 7290
imp 11185 89
all 11186
imp 11187 89
+ 7290 1
= 11189 5
imp 11190 89
all 11191
imp 11192 89
imp 11193 121
imp 11188 11194
spec 5890 6443 5891
spec 11195 59 11196
= 5 6443
spec 5729 6443 5730
= 1 6446
refl 6443
law 11201
subst 11200 6443 5 6469 11202
mp 11198 11199 11203
mp 11184 11197 11204
= 11189 148
imp 11206 89
all 11207
imp 11208 89
imp 229 11209
imp 8133 11210
= 147 7301
imp 11212 89
all 11213
imp 11214 89
imp 108 11215
imp 5942 11216
all 11217
= 1146 112
imp 11219 89
all 11220
imp 11221 89
* 364 17
+ 11223 1
= 11224 148
imp 11225 89
all 11226
imp 11227 89
imp 108 11228
imp 11222 11229
all 11230
all 11231
spec 157 5 1009
spec 11232 5 11233
spec 11218 51 11234
spec 11211 1 11235
mp 4250 11236 4252
mp 229 11237 1009
mp 11180 11205 11238
intro 11239
gen 11240
gen 11241
mp 260 11175 11242
intro 11243
+ 9056 1
= 11245 9054
imp 11246 89
all 11247
imp 11248 89
= 7168 18
imp 11250 89
all 11251
imp 11252 89
imp 11253 5887
all 11254
spec 166 5 1009
spec 11255 1 11256
spec 164 51 11257
= 169 9054
imp 11259 89
all 11260
imp 11261 89
= 11245 168
imp 11263 89
all 11264
imp 11265 89
+ 7453 1
= 11267 283
imp 11268 89
all 11269
imp 11270 89
= 11267 5
imp 11272 89
all 11273
imp 11274 89
imp 4315 11275
imp 11271 11276
+ 1141 1
= 11278 17
imp 11279 89
all 11280
imp 11281 89
= 11278 5
imp 11283 89
all 11284
imp 11285 89
imp 108 11286
imp 11282 11287
all 11288
spec 125 9054 1009
spec 11289 6 11290
spec 11277 9086 11291
= 9054 6
imp 9058 11275
spec 110 9054 1009
spec 11294 6 11295
subst 10894 6 6609 9075 10896
subst 9058 6609 6 11297 9055
mp 11293 11296 11298
mp 11266 11292 11299
= 7 9054
imp 11301 89
all 11302
imp 11303 89
= 665 168
imp 11305 89
all 11306
imp 11307 89
imp 186 4315
imp 11308 11309
spec 4328 193 4329
spec 11310 9086 11311
mp 173 11312 1009
= 193 9086
imp 9085 186
spec 110 193 1009
spec 11315 9086 11316
subst 9089 9086 216 9088 9103
subst 9085 216 9086 11318 9105
mp 11314 11317 11319
mp 11304 11313 11320
mp 11262 11300 11321
mp 11249 11258 11322
intro 11323
gen 11324
gen 11325
mp 253 11244 11326
intro 11327
= 6947 348
imp 11329 89
all 11330
imp 11331 89
* 112 64
= 11333 69
spec 11330 64 1009
* 127 7100
= 11336 1
* 238 5
* 7301 17
= 11339 8443
refl 11338
law 11341
subst 11340 238 17 1009 11342
= 1 11339
spec 7810 1 7811
spec 7336 5 11345
subst 11344 11338 11333 11346 11342
subst 11337 11338 69 11343 11347
mp 11334 11335 11348
intro 11349
mp 11332 1009 11350
intro 11351
gen 11352
mp 241 1009 11353
intro 11354
dne 11355
intro 11356
gen 11357
gen 11358
gen 11359
mp 250 11328 11360
intro 11361
+ 8615 1
= 11363 69
imp 11364 89
all 11365
imp 11366 89
= 216 8615
imp 11368 89
all 11369
imp 11370 89
= 11363 5
imp 11372 89
all 11373
imp 11374 89
imp 11375 229
imp 11371 11376
spec 11000 8615 11001
spec 11377 59 11378
= 51 8615
= 51 1
imp 11381 229
spec 110 51 1009
spec 11382 8615 11383
= 1 8615
refl 8615
law 11386
subst 11385 8615 51 8630 11387
mp 11380 11384 11388
mp 11371 11379 11389
= 11363 148
imp 11391 89
all 11392
imp 11393 89
imp 229 11394
imp 493 11395
= 5962 7301
imp 11397 89
all 11398
imp 11399 89
imp 108 11400
imp 359 11401
all 11402
spec 5977 5 5978
spec 11403 51 11404
spec 11396 1 11405
mp 225 11406 1009
mp 229 11407 1009
mp 11367 11390 11408
intro 11409
intro 11410
gen 11411
gen 11412
mp 237 11362 11413
intro 11414
imp 97 220
spec 175 0 1009
spec 11416 1 11417
mp 97 11418 8089
gen 11419
mp 221 11415 11420
intro 11421
spec 4328 1 4329
spec 8083 5 11423
spec 4721 1 4722
mp 108 11425 1009
mp 187 11426 1009
mp 186 11424 11427
mp 204 11428 1009
mp 4306 4307 11429
intro 11430
dne 11431
intro 11432
intro 11433
gen 11434
gen 11435
mp 215 11422 11436
intro 11437
mp 192 10622 1009
spec 718 1 1009
+ 561 5
= 11441 1
= 1 133
refl 135
law 11444
subst 11443 135 17 1009 11445
subst 6264 17 135 11446 6271
= 11441 128
+ 51 4021
+ 112 193
+ 127 6
= 1 11451
= 11451 1
+ 112 216
+ 127 6609
= 11455 1
+ 51 113
+ 51 987
= 11458 216
spec 6839 1 6840
refl 11457
law 11461
subst 11459 113 4021 11460 11462
+ 127 216
+ 51 128
= 11464 11465
spec 6851 51 6852
spec 11466 1 11467
subst 11456 11457 11449 11463 11468
= 11451 128
refl 11450
law 11471
subst 11470 193 216 9105 11472
subst 11453 11454 11449 11469 11473
subst 11452 11450 11449 11474 11472
+ 7245 1
+ 1129 5
= 11477 1
+ 1129 1
= 11479 11465
spec 8490 112 8491
spec 11480 1 11481
subst 11478 11457 11449 11463 11482
= 11441 13
refl 665
law 11485
subst 11484 283 7245 7471 11486
subst 11442 11476 11449 11483 11487
subst 11442 11449 11450 11475 11488
subst 11448 193 5 9860 11489
subst 11442 135 17 11447 11490
mp 8078 11440 11491
intro 11492
mp 720 1009 11493
intro 11494
gen 11495
mp 196 11439 11496
intro 11497
dne 11498
mp 8081 1009 11499
intro 11500
= 112 1
= 112 113
= 1 7457
refl 9061
law 11505
subst 11504 9061 17 9477 11506
subst 11503 0 1 10629 11507
subst 11502 25 5 1009 11508
mp 37 1009 11509
intro 11510
dne 11511
mp 8081 1009 11512
intro 11513
mp 192 11501 11514
intro 11515
dne 11516
mp 8081 1009 11517
intro 11518
gen 11519
mp 107 1009 11520
intro 11521
dne 11522
intro 11523
intro 11524
gen 11525
gen 11526
mp 211 11438 11527
intro 11528
imp 186 89
= 8 168
imp 11531 89
all 11532
imp 11533 89
imp 11530 11534
all 11535
imp 206 11536
all 11537
imp 97 89
imp 11539 10966
all 11540
ind 206
mp 97 1009 8089
intro 11543
dne 11544
intro 11545
gen 11546
mp 11541 11542 11547
= 25 283
imp 11549 89
all 11550
imp 11551 89
spec 175 1 1009
spec 174 17 11553
imp 11027 363
spec 11555 1 1009
= 562 6
imp 11557 89
all 11558
imp 11559 89
imp 635 11560
spec 175 17 1009
spec 11561 1 11562
mp 121 11563 1009
subst 4325 193 5 9860 11564
mp 8081 1009 11565
intro 11566
mp 272 11556 11567
mp 264 11554 11568
subst 11023 193 5 9860 11569
mp 11552 1009 11570
intro 11571
gen 11572
mp 196 11439 11573
intro 11574
dne 11575
mp 11534 1009 11576
intro 11577
spec 97 6 1009
subst 10949 0 1 10629 11579
mp 11534 1009 11580
intro 11581
mp 192 11578 11582
intro 11583
dne 11584
intro 11585
gen 11586
intro 11587
gen 11588
mp 11538 11548 11589
mp 207 11529 11590
intro 11591
= 193 0
imp 11593 89
= 6 193
imp 11595 89
all 11596
imp 11597 89
imp 11594 11598
imp 198 11599
all 11600
= 0 0
imp 11602 89
= 0 193
imp 11604 89
all 11605
imp 11606 89
imp 11603 11607
ind 198
refl 0
law 11610
mp 11602 1009 11611
intro 11612
dne 11613
intro 11614
mp 11608 11609 11615
= 193 193
spec 11596 1 1009
refl 193
law 11619
mp 11617 11618 11620
intro 11621
intro 11622
intro 11623
gen 11624
mp 11601 11616 11625
mp 199 11592 11626
intro 11627
mp 186 11424 1009
spec 110 1 1009
spec 109 5 11630
subst 4752 5 1 1009 4754
mp 5195 11631 11632
mp 204 11629 11633
mp 4306 4307 11634
intro 11635
intro 11636
gen 11637
gen 11638
mp 190 11628 11639
intro 11640
nz 1
law 11642
+ 5 193
= 11644 9059
+ 1 6
= 11646 9091
= 6 0
imp 11647 11648
+ 1 168
= 11650 13
= 168 5
imp 11651 11652
all 11653
spec 46 193 1009
spec 11654 0 11655
spec 11649 5 11656
+ 17 6
= 11658 1
= 1 9061
refl 9059
law 11661
subst 11660 9059 5 9065 11662
subst 9038 5 9059 11663 1009
+ 17 6609
= 11665 1
spec 1133 1 1139
subst 11666 7937 9035 9046 11667
= 11658 25
refl 11644
law 11670
subst 11669 193 216 9105 11671
subst 11659 7936 9035 11668 11672
subst 11659 9035 7 9080 11673
subst 11659 7 9059 11664 11674
mp 11645 11657 11675
mp 11593 11643 11676
mp 89 1009 11677
intro 11678
gen 11679
mp 179 1009 11680
intro 11681
dne 11682
intro 11683
gen 11684
mp 182 11641 11685
intro 11686
spec 11306 1 1009
= 3575 193
= 1 135
subst 11690 25 5 1009 2230
subst 4752 5 25 11691 4754
= 3575 1
+ 51 42
s 25
= 1 3246
= 3246 1
+ 42 51
+ 5 112
+ 11699 51
= 11700 1
+ 1 9039
spec 7938 17 7940
+ 1 9056
+ 5 7453
= 11705 8
refl 11704
law 11707
subst 11706 9056 9039 9472 11708
+ 11699 1
= 11710 1135
spec 22 17 6392
spec 11711 51 11712
subst 11701 11704 11702 11709 11713
subst 11701 11702 11694 11703 11714
s 42
= 1 11700
+ 42 0
s 11718
+ 11699 0
s 11720
= 11721 193
add0 42
law 11723
refl 11719
law 11725
subst 11722 11718 42 11724 11726
addS 42 0
law 11728
subst 11701 11719 11716 11727 11729
refl 11698
law 11731
subst 11717 11698 11716 11730 11732
= 3246 193
spec 4022 1 4023
refl 11695
law 11736
subst 11734 25 42 11735 11737
subst 11697 11716 11698 11733 11738
subst 11697 11698 11694 11715 11739
subst 11696 11695 11694 11740 11737
+ 7245 5
= 11742 1
+ 51 135
= 11744 216
refl 1132
law 11746
subst 11745 25 42 11735 11747
= 11476 11457
spec 8490 17 8491
spec 11749 1 11750
subst 11743 1132 11694 11748 11751
= 3575 13
refl 169
law 11754
subst 11753 168 9039 9487 11755
subst 11693 9047 11694 11752 11756
subst 11693 11694 11695 11741 11757
subst 11689 25 5 11692 11758
mp 170 11688 11759
intro 11760
mp 11308 1009 11761
intro 11762
gen 11763
mp 107 1009 11764
intro 11765
dne 11766
intro 11767
gen 11768
gen 11769
mp 176 11687 11770
intro 11771
spec 130 1 1009
+ 113 5
= 11774 18
= 7168 113
= 987 112
imp 11776 11777
= 2398 8
= 1014 5
imp 11779 11780
all 11781
spec 40 113 1009
spec 11782 17 11783
spec 11778 5 11784
+ 987 17
= 11786 1
+ 1 11699
+ 133 5
= 1 11789
= 11789 1
+ 17 127
+ 11792 5
= 11793 1
+ 5 4021
spec 32 112 6708
+ 17 987
= 11797 25
refl 1135
law 11799
subst 11798 113 4021 11460 11800
+ 11792 1
+ 17 128
= 11802 11803
spec 1158 112 1159
spec 11804 1 11805
subst 11794 1135 11795 11801 11806
subst 11794 11795 11788 11796 11807
= 11789 13
spec 6839 5 6840
refl 159
law 11811
subst 11809 135 11699 11810 11812
subst 11791 11710 11788 11808 11813
subst 11790 159 11788 11814 11812
+ 4021 5
+ 1114 17
= 11817 1
+ 1 135
+ 5 133
= 11820 8
refl 11819
law 11822
subst 11821 135 11699 11810 11823
+ 1114 1
= 11825 6860
spec 22 112 6392
spec 11826 5 11827
subst 11818 11819 11788 11824 11828
= 11786 42
refl 11774
law 11831
subst 11830 113 4021 11460 11832
subst 11787 11816 11788 11829 11833
subst 11787 11788 159 11815 11834
subst 11787 159 18 1009 11835
mp 11775 11785 11836
mp 114 11773 11837
intro 11838
mp 132 1009 11839
intro 11840
gen 11841
mp 162 1009 11842
intro 11843
dne 11844
intro 11845
gen 11846
gen 11847
gen 11848
mp 167 11772 11849
intro 11850
* 364 112
+ 11852 1
= 11853 146
imp 11854 89
all 11855
imp 11856 89
* 512 127
+ 11858 1
= 11859 11852
imp 11860 89
all 11861
imp 11862 89
+ 7076 6947
+ 11852 11864
= 11865 146
spec 11861 11864 1009
+ 7101 64
+ 11858 11868
= 11869 7594
= 1 6233
refl 475
law 11872
subst 11871 475 127 1009 11873
subst 3329 127 475 11874 3382
* 6233 5
+ 7101 11876
+ 11858 11877
* 6233 1
= 11878 11879
= 1 987
refl 113
law 11882
subst 11881 113 17 1009 11883
subst 6264 17 113 11884 6271
= 11878 1
+ 7076 7216
+ 6277 11887
+ 64 11888
* 475 113
* 6233 987
= 1 11891
= 11891 1
* 3323 4021
+ 17 512
* 11895 1114
= 11896 1
+ 64 7076
+ 6277 7216
+ 11898 11899
+ 7100 7101
* 127 512
+ 6296 11902
+ 11901 11903
= 11904 1
+ 7076 11899
+ 64 11906
+ 7101 11903
+ 7100 11908
= 11909 7119
+ 7101 6323
+ 6296 8475
= 11911 11912
spec 9531 6277 9532
spec 11913 7216 11914
refl 11907
law 11916
subst 11910 11906 11888 11915 11917
+ 11901 1
+ 7100 8475
= 11919 11920
spec 7236 7076 7237
spec 11921 11899 11922
subst 11905 11907 11889 11918 11923
* 5 4021
* 364 4021
+ 11925 11926
* 17 1114
* 512 1114
+ 11928 11929
= 11930 1
+ 11898 11926
+ 11901 11929
= 11933 11919
= 11929 1
+ 6606 11852
+ 6920 11858
= 11937 1
+ 6277 11852
+ 6296 11858
= 11940 6323
spec 6927 112 6928
refl 11939
law 11943
subst 11941 11852 7216 11942 11944
+ 1 11858
= 11937 11946
refl 11936
law 11948
subst 11947 6606 6277 6929 11949
subst 11938 11939 11899 11945 11950
* 512 8
+ 6920 6926
= 11952 11953
* 519 8
* 519 5
+ 11956 9675
= 11955 11957
all 11958
spec 74 364 1009
spec 11959 1 11960
spec 11954 112 11961
subst 11935 11936 11899 11951 11962
refl 11932
law 11964
subst 11934 11926 11899 11963 11965
+ 1 11929
= 11930 11967
= 11928 1
+ 59 7076
+ 69 7101
= 11971 9351
refl 11970
law 11973
subst 11972 59 64 8535 11974
spec 6460 1 6461
spec 72 112 11976
subst 11969 11970 11898 11975 11977
refl 11927
law 11979
subst 11968 11925 11898 11978 11980
subst 11931 11932 11900 11966 11981
* 11895 1
+ 70 6926
= 11983 11984
* 135 1
+ 238 59
= 11986 11987
all 11988
spec 80 5 1009
spec 11989 364 11990
spec 11985 4021 11991
subst 11897 11927 11900 11982 11992
subst 11897 11900 11889 11924 11993
* 3323 113
* 11895 987
= 11996 11983
refl 11995
law 11998
subst 11997 113 4021 11460 11999
* 1 987
= 11891 12001
spec 6553 5 6554
refl 11890
law 12004
subst 12002 475 3323 12003 12005
subst 11893 11995 11894 12000 12006
subst 11893 11894 11889 11994 12007
subst 11892 11890 11889 12008 12005
+ 6277 7076
+ 64 12010
+ 7216 12011
+ 6296 7101
+ 7100 12013
+ 11902 12014
= 12015 1
+ 7216 12010
+ 64 12017
+ 11902 12013
+ 7100 12019
= 12020 7119
= 12019 1
+ 7216 7076
+ 6277 12023
+ 11902 7101
+ 6296 12025
= 12026 6323
+ 11902 1
+ 1 11902
= 12028 12029
spec 15 7216 1009
spec 12030 7076 12031
refl 12024
law 12033
subst 12027 12023 11887 12032 12034
+ 11902 6323
+ 6296 12028
= 12036 12037
* 364 519
+ 12039 8
+ 12039 1
+ 5 12041
= 12040 12042
all 12043
spec 34 7216 1009
spec 12044 6277 12045
spec 12038 7076 12046
subst 12022 12024 11888 12035 12047
refl 12018
law 12049
subst 12021 12017 11888 12048 12050
+ 11902 7119
+ 7100 12028
= 12052 12053
spec 12044 64 12045
spec 12054 12010 12055
subst 12016 12018 11889 12051 12056
* 475 1
+ 7076 12058
+ 7216 12059
+ 11902 11877
= 12061 12028
= 11877 1
+ 64 6277
+ 7076 12064
+ 7100 6296
+ 7101 12066
= 12067 1
+ 7076 6277
+ 64 12069
+ 7101 6296
+ 7100 12071
= 12072 7119
spec 9352 6277 9353
refl 12070
law 12075
subst 12073 12069 12010 12074 12076
+ 7101 7119
= 12078 11920
spec 9531 64 9532
spec 12079 6277 12080
subst 12068 12070 12011 12077 12081
= 11877 8475
= 11876 1
* 3323 1
* 11895 5
= 12086 1
+ 59 6606
+ 69 6920
= 12089 1
+ 64 6606
+ 7100 6920
= 12092 7119
refl 12091
law 12094
subst 12093 6606 6277 6929 12095
= 12089 6933
refl 12088
law 12098
subst 12097 59 64 8535 12099
subst 12090 12091 12064 12096 12100
spec 11985 1 11991
subst 12087 12088 12064 12101 12102
= 11876 64
refl 12058
law 12105
subst 12104 475 3323 12003 12106
subst 12084 12085 12064 12103 12107
refl 12059
law 12109
subst 12083 12058 12064 12108 12110
subst 12063 12065 12011 12082 12111
refl 12060
law 12113
subst 12062 12059 12011 12112 12114
+ 1 11877
= 11878 12116
+ 11852 12059
refl 12118
law 12119
subst 12117 11852 7216 11942 12120
subst 11886 12060 12012 12115 12121
subst 11886 12012 11889 12057 12122
subst 11886 11889 11890 12009 12123
subst 11880 113 17 11885 12124
subst 11870 475 127 11875 12125
mp 11866 11867 12126
intro 12127
mp 11863 1009 12128
intro 12129
gen 12130
mp 116 1009 12131
intro 12132
dne 12133
mp 11857 1009 12134
intro 12135
gen 12136
mp 131 1009 12137
intro 12138
dne 12139
intro 12140
intro 12141
gen 12142
gen 12143
gen 12144
gen 12145
mp 158 11851 12146
intro 12147
+ 3542 1
= 12149 133
imp 12150 89
all 12151
imp 12152 89
+ 3561 1
= 12154 3542
imp 12155 89
all 12156
imp 12157 89
+ 3542 8
= 12159 133
spec 12156 8 1009
+ 3561 18
= 12162 4021
+ 6233 1
= 12162 12164
= 12162 1
+ 112 364
+ 5 12167
+ 1 12168
+ 475 113
+ 6233 987
= 1 12171
= 12171 1
+ 3323 4021
+ 11895 1114
= 12175 1
+ 1 12167
+ 5 12177
spec 32 12167 6708
+ 364 4021
+ 5 12180
+ 512 1114
+ 17 12182
= 12183 25
= 12182 1
+ 1 3542
+ 5 3561
= 12187 8
spec 6553 112 6554
refl 12186
law 12190
subst 12188 3542 12167 12189 12191
+ 512 8
+ 5 872
= 12193 12194
+ 519 8
+ 5 1295
= 12196 12197
all 12198
spec 34 364 1009
spec 12199 1 12200
spec 12195 112 12201
subst 12185 12186 12177 12192 12202
refl 12181
law 12204
subst 12184 12180 12177 12203 12205
+ 11895 1
+ 17 872
= 12207 12208
spec 1158 364 1159
spec 12209 4021 12210
subst 12176 12181 12178 12206 12211
subst 12176 12178 12169 12179 12212
+ 3323 113
+ 11895 987
= 12215 12207
refl 12214
law 12217
subst 12216 113 4021 11460 12218
+ 1 987
= 12171 12220
refl 12170
law 12222
subst 12221 475 3323 12003 12223
subst 12173 12214 12174 12219 12224
subst 12173 12174 12169 12213 12225
subst 12172 12170 12169 12226 12223
+ 12167 13
+ 127 512
+ 12229 6401
= 12230 1
+ 1 3323
+ 112 12232
+ 5 11895
+ 127 12234
= 12235 1
+ 112 3323
+ 1 12237
+ 127 11895
+ 5 12239
= 12240 8
+ 127 25
= 12242 11803
spec 6851 5 6852
spec 12243 364 12244
refl 12238
law 12246
subst 12241 12237 12168 12245 12247
spec 6861 3323 6862
subst 12236 12238 12169 12248 12249
+ 364 13
+ 112 12251
+ 512 6401
+ 127 12253
= 12254 128
= 12253 1
+ 1 475
+ 5 6233
= 12258 8
refl 12257
law 12260
subst 12259 475 3323 12003 12261
spec 12195 5 12201
subst 12256 12257 12232 12262 12263
refl 12252
law 12265
subst 12255 12251 12232 12264 12266
+ 12229 1
+ 127 872
= 12268 12269
+ 475 1
= 12271 6848
all 12272
spec 23 112 1009
spec 12273 364 12274
spec 12270 13 12275
subst 12231 12252 12233 12267 12276
subst 12231 12233 12169 12250 12277
+ 12167 8
+ 12229 18
= 12280 12268
refl 12279
law 12282
subst 12281 8 13 6654 12283
+ 1 18
= 12162 12285
refl 12159
law 12287
subst 12286 3542 12167 12189 12288
subst 12166 12279 12228 12284 12289
subst 12166 12228 12169 12278 12290
subst 12166 12169 12170 12227 12291
subst 12165 113 17 11885 12292
subst 12163 475 127 11875 12293
mp 12160 12161 12294
intro 12295
mp 12158 1009 12296
intro 12297
gen 12298
mp 116 1009 12299
intro 12300
dne 12301
mp 12153 1009 12302
intro 12303
gen 12304
mp 131 1009 12305
intro 12306
dne 12307
intro 12308
intro 12309
gen 12310
gen 12311
gen 12312
gen 12313
mp 145 12148 12314
intro 12315
= 6859 17
spec 11220 8 1009
+ 364 18
= 12319 1
= 12319 13
= 1 1014
subst 12322 987 112 1009 3813
subst 3388 112 987 12323 3478
+ 1 1114
+ 1014 5
= 1 12326
= 12326 1
+ 1090 5
= 12329 1
+ 5 5177
spec 32 127 6708
+ 17 475
= 12333 25
spec 1148 1 1149
refl 6860
law 12336
subst 12334 128 5177 12335 12337
spec 1156 1 1160
subst 12330 6860 12331 12338 12339
subst 12330 12331 12325 12332 12340
= 12326 13
refl 7168
law 12343
subst 12342 987 1114 1186 12344
subst 12328 11825 12325 12341 12345
subst 12327 7168 12325 12346 12344
+ 127 13
+ 364 6401
= 12349 1
+ 5 1014
= 12351 8
refl 12220
law 12353
subst 12352 987 1114 1186 12354
all 12195
spec 34 127 1009
spec 12356 1 12357
spec 6850 5 12358
subst 12350 12220 12325 12355 12359
= 12319 1146
refl 6859
law 12362
subst 12361 8 13 6654 12363
subst 12320 12348 12325 12360 12364
subst 12320 12325 7168 12347 12365
subst 12321 987 112 12324 12366
subst 12320 113 17 11885 12367
mp 12317 12318 12368
intro 12369
mp 11222 1009 12370
intro 12371
gen 12372
mp 116 1009 12373
intro 12374
dne 12375
mp 5887 1009 12376
intro 12377
gen 12378
mp 116 1009 12379
intro 12380
dne 12381
intro 12382
intro 12383
gen 12384
gen 12385
gen 12386
mp 126 12316 12387
intro 12388
= 9059 1
spec 106 0 1009
= 9061 1
subst 12392 5 1 1009 9065
mp 12390 12391 12393
intro 12394
intro 12395
gen 12396
gen 12397
mp 111 12389 12398
intro 12399
= 9086 193
spec 100 51 1009
= 1 6
subst 12403 193 216 9105 11620
subst 9090 216 193 12404 9088
mp 12401 12402 12405
intro 12406
gen 12407
mp 103 12400 12408
intro 12409
spec 95 1 1009
spec 3 1 1009
mp 3 12411 12412
intro 12413
gen 12414
mp 98 12410 12415
intro 12416
= 9091 1
spec 90 0 1009
mp 12418 12419 9095
intro 12420
gen 12421
mp 93 12417 12422
intro 12423
* 69 193
* 5 193
* 17 12426
= 12425 12427
imp 84 12428
all 12429
* 59 0
* 1 0
* 5 12432
= 12431 12433
ind 84
* 69 0
= 12436 1
* 5 0
* 17 0
= 12439 70
= 1 12438
mul0 1
law 12442
refl 12432
law 12444
subst 12441 12432 0 12443 12445
refl 12438
law 12447
subst 12440 0 12432 12446 12448
= 1 12439
mul0 5
law 12451
subst 12450 12438 0 12452 12448
subst 10623 12438 12433 12449 12453
mul0 59
law 12455
subst 12437 0 12433 12454 12456
mp 12434 12435 12457
* 348 6
= 12459 1
+ 82 69
* 348 5
+ 12462 348
= 12463 1
+ 83 69
+ 9782 348
= 12466 1
+ 59 5
* 17 12468
+ 69 17
* 112 12470
= 12471 238
* 17 6
= 1 12473
mulS 5 1
law 12475
refl 12426
law 12477
subst 12474 12426 12468 12476 12478
refl 12469
law 12480
subst 12472 12468 12426 12479 12481
= 1 12471
+ 69 1
* 112 12484
+ 9782 238
= 12485 12486
spec 7304 59 7305
spec 12487 5 12488
subst 12483 12469 12465 12489 12481
subst 12467 12469 12427 12482 12490
= 12463 8840
refl 12461
law 12493
subst 12492 82 83 1009 12494
subst 12464 12465 12427 12491 12495
mulS 69 1
law 12497
subst 12460 12461 12427 12496 12498
intro 12499
gen 12500
mp 12430 12458 12501
gen 12502
gen 12503
mp 87 12424 12504
intro 12505
* 850 5
= 12507 1
* 1 18
* 5 850
= 12510 1
+ 8443 64
+ 7076 7100
= 12513 1
+ 70 64
+ 148 7100
+ 148 1
= 12516 12517
spec 66 1 1009
spec 65 5 12519
refl 12515
law 12521
subst 12518 64 59 12520 12522
+ 1 7100
= 12513 12524
spec 65 17 12519
refl 12512
law 12527
subst 12525 8443 70 12526 12528
subst 12514 12515 77 12523 12529
* 5 113
+ 7076 59
= 12531 12532
spec 73 17 6497
spec 12533 5 12534
subst 12511 12512 77 12530 12535
* 850 1
* 1 850
= 12537 12538
spec 66 18 1009
spec 12539 1 12540
subst 12508 12509 77 12536 12541
gen 12542
gen 12543
gen 12544
mp 81 12506 12545
intro 12546
* 17 11644
* 17 193
+ 69 12549
= 12548 12550
imp 72 12551
all 12552
* 5 9091
+ 59 12438
= 12554 12555
ind 72
* 17 9059
= 12558 1
= 69 1
+ 59 0
+ 69 0
= 12562 12484
refl 12561
law 12564
subst 12563 0 12438 12453 12565
= 1 12562
add0 59
law 12568
subst 12567 12561 59 12569 12565
subst 12560 12561 12555 12566 12570
= 12558 70
refl 12554
law 12573
subst 12572 9091 1 9095 12574
subst 12559 59 12555 12571 12575
mp 12556 12557 12576
* 112 11658
= 12578 1
* 17 9
* 112 826
= 12581 1
+ 68 17
* 112 18
+ 12584 112
= 12585 1
+ 71 17
+ 348 148
+ 12588 112
= 12589 1
+ 70 17
+ 69 12591
+ 148 112
+ 348 12593
+ 348 1
= 12594 12595
* 112 6
= 1 12597
mulS 17 1
law 12599
refl 12549
law 12601
subst 12598 12549 12591 12600 12602
refl 12592
law 12604
subst 12596 12591 12549 12603 12605
+ 12588 1
+ 348 12517
= 12607 12608
+ 7071 5
+ 12610 1
+ 7071 8
= 12611 12612
all 12613
spec 23 69 1009
spec 12614 70 12615
spec 12609 17 12616
subst 12590 12592 12550 12606 12617
= 12585 4021
refl 12583
law 12620
subst 12619 68 71 1009 12621
subst 12586 12587 12550 12618 12622
mulS 17 8
law 12624
subst 12582 12583 12550 12623 12625
= 12578 238
addS 5 1
law 12628
refl 12548
law 12630
subst 12627 11644 9 12629 12631
subst 12579 12580 12550 12626 12632
intro 12633
gen 12634
mp 12553 12577 12635
gen 12636
gen 12637
mp 75 12547 12638
intro 12639
= 12426 10649
imp 65 12641
all 12642
= 12432 48
ind 65
= 12438 1
* 0 5
= 1 12647
spec 49 1 1009
refl 48
law 12650
subst 12648 48 0 12649 12651
subst 12646 0 48 12652 12443
mp 12644 12645 12653
= 12473 1
= 12470 1
+ 64 5
* 6 17
= 1 12658
spec 62 1 1009
spec 61 5 12660
refl 10649
law 12662
subst 12659 10649 12657 12661 12663
= 12470 42
refl 12468
law 12666
subst 12665 59 64 1009 12667
subst 12656 12657 10649 12664 12668
subst 12655 12468 10649 12669 12476
intro 12670
gen 12671
mp 12643 12654 12672
gen 12673
mp 67 12640 12674
intro 12675
* 6 193
+ 12426 193
= 12677 12678
imp 61 12679
all 12680
+ 12432 0
= 10772 12682
ind 61
= 10776 1
+ 12438 0
= 1 12686
add0 12432
law 12688
refl 12682
law 12690
subst 12687 12682 12432 12689 12691
subst 10623 12432 12682 12692 12446
subst 12685 0 12682 12693 10780
mp 12683 12684 12694
* 168 6
= 12696 1
+ 9316 168
= 12698 1
+ 60 6
+ 69 5
+ 12701 168
= 12702 1
+ 60 5
s 12704
+ 12701 17
s 12706
= 12707 1
+ 12468 1
s 12709
+ 12470 5
s 12711
= 12712 1
+ 12468 193
+ 12470 6
= 12715 11646
refl 12714
law 12717
subst 12716 12468 12426 12479 12718
= 1 12715
addS 12468 1
law 12721
subst 12720 12714 12710 12722 12718
subst 12713 12714 12678 12719 12723
= 12707 193
+ 12701 1
+ 12484 5
= 12726 12727
+ 445 1
+ 12595 5
= 12729 12730
all 12731
spec 29 59 1009
spec 12732 1 12733
spec 12728 5 12734
refl 12705
law 12736
subst 12725 12704 12709 12735 12737
subst 12708 12710 12678 12724 12738
addS 60 5
law 12740
subst 12703 12705 12678 12739 12741
= 12698 11650
subst 12743 58 60 1009 10903
subst 12699 12700 12678 12742 12744
mulS 6 1
law 12746
subst 12697 10901 12678 12745 12747
intro 12748
gen 12749
mp 12681 12695 12750
gen 12751
mp 63 12676 12752
intro 12753
* 51 193
= 12755 193
imp 56 12756
all 12757
* 51 0
= 12759 0
ind 56
mul0 51
law 12762
mp 12760 12761 12763
* 51 6
= 12765 1
+ 55 51
+ 6909 51
= 12768 1
+ 55 0
s 12770
+ 6909 0
s 12772
= 12773 1
s 55
s 6909
= 12776 193
refl 12775
law 12778
subst 12777 55 1 1009 12779
= 12773 193
add0 55
law 12782
refl 12771
law 12784
subst 12781 12770 55 12783 12785
subst 12774 12775 193 12780 12786
addS 55 0
law 12788
subst 12769 12771 193 12787 12789
mulS 51 1
law 12791
subst 12766 12767 193 12790 12792
intro 12793
gen 12794
mp 12758 12764 12795
mp 57 12754 12796
intro 12797
= 6443 1
+ 12432 1
+ 12438 5
= 12801 1
= 12801 13
refl 12800
law 12804
subst 12803 12432 0 12443 12805
subst 12802 2 1 12412 12806
mulS 1 0
law 12808
subst 12799 12800 1 12807 12809
gen 12810
mp 54 12798 12811
intro 12812
* 0 193
= 12814 0
imp 49 12815
all 12816
* 0 0
= 12818 0
ind 49
mul0 0
law 12821
mp 12819 12820 12822
* 0 6
= 12824 1
+ 48 0
+ 12647 0
= 12827 1
add0 48
law 12829
subst 12828 48 0 1009 12830
mulS 0 1
law 12832
subst 12825 12826 0 12831 12833
intro 12834
gen 12835
mp 12817 12823 12836
mp 50 12813 12837
intro 12838
= 113 25
imp 12840 5174
= 128 8
= 127 5
imp 12842 12843
all 12844
spec 40 17 1009
spec 12845 5 12846
spec 12841 1 12847
= 135 1
= 11699 1
spec 14 5 9087
subst 12850 13 8 12851 1009
subst 12849 42 8 12852 11735
mp 36 12848 12853
intro 12854
gen 12855
gen 12856
gen 12857
mp 47 12839 12858
intro 12859
+ 17 193
= 12861 11644
imp 12862 37
imp 38 12863
all 12864
= 9059 9091
imp 12866 104
ind 38
subst 12392 9091 1 9095 1009
subst 4718 9059 1 12869 11663
intro 12870
mp 12867 12868 12871
= 11695 9
inj 25 8
law 12874
+ 112 6
= 12876 1
subst 12877 11644 9 12629 1009
= 1 12876
addS 17 1
law 12880
refl 12861
law 12882
subst 12879 12861 11695 12881 12883
subst 11697 12861 9 12878 12884
mp 12873 12875 12885
mp 36 1009 12886
intro 12887
intro 12888
gen 12889
mp 12865 12872 12890
gen 12891
gen 12892
mp 41 12860 12893
intro 12894
+ 112 18
= 12896 1
+ 850 5
= 12898 1
+ 6401 1
+ 17 112
+ 12901 1
= 12902 7146
spec 1158 17 1159
spec 12903 1 12904
= 12898 13
spec 4022 5 4023
refl 19
law 12908
subst 12906 18 6401 12907 12909
subst 12899 12900 31 12905 12910
= 1 12898
= 851 7145
spec 7170 5 7171
spec 12913 1 12914
subst 12912 19 20 12915 12909
subst 12897 19 31 12911 12916
gen 12917
gen 12918
gen 12919
mp 35 12895 12920
intro 12921
+ 17 13
+ 135 17
= 1 12924
spec 7170 1 7171
spec 1157 5 12926
refl 26
law 12928
subst 12925 26 12923 12927 12929
= 12896 113
refl 20
law 12932
subst 12931 8 13 6654 12933
subst 12897 12923 26 12930 12934
subst 12899 20 26 12935 12915
gen 12936
gen 12937
gen 12938
mp 30 12922 12939
intro 12940
+ 18 193
+ 17 11644
= 12942 12943
imp 21 12944
all 12945
+ 8 0
+ 5 9091
= 12947 12948
ind 21
+ 18 0
= 12951 1
= 18 25
= 1 9059
refl 9091
law 12955
subst 12954 9091 1 9095 12956
refl 8
law 12958
subst 12953 1 9091 12957 12959
add0 8
law 12961
subst 12952 8 12948 12960 12962
mp 12949 12950 12963
+ 850 6
= 12965 1
s 19
s 12898
= 12968 1
s 20
s 12896
= 12971 1
+ 17 9
+ 112 826
= 12974 113
= 1 11658
subst 12976 11644 9 12629 11671
refl 12973
law 12978
subst 12975 9 11644 12977 12979
= 1 12974
addS 17 8
law 12982
subst 12981 12973 12970 12983 12979
subst 12972 12973 12943 12980 12984
= 12968 193
refl 12967
law 12987
subst 12986 19 20 1009 12988
subst 12969 12970 12943 12985 12989
addS 18 1
law 12991
subst 12966 12967 12943 12990 12992
intro 12993
gen 12994
mp 12946 12964 12995
gen 12996
gen 12997
mp 24 12941 12998
intro 12999
= 11644 9030
imp 14 13001
all 13002
= 9091 2
ind 14
+ 0 5
= 1 13006
refl 2
law 13008
subst 13007 2 1 12412 13009
subst 12390 1 2 13010 9095
mp 13004 13005 13011
= 826 1
s 13
= 1 9033
spec 11 1 1009
spec 10 5 13016
subst 13015 9030 13014 13017 9107
= 826 193
refl 9
law 13020
subst 13019 8 13 1009 13021
subst 13013 13014 9030 13018 13022
subst 11659 9 9030 13023 12629
intro 13024
gen 13025
mp 13003 13012 13026
gen 13027
mp 16 13000 13028
intro 13029
+ 6 193
s 11644
= 13031 13032
imp 10 13033
all 13034
+ 193 0
= 13036 9092
ind 10
+ 6 0
= 13039 1
subst 11595 1 9091 12957 11620
add0 193
law 13042
subst 13040 193 9092 13041 13043
mp 13037 13038 13044
+ 168 6
= 13046 1
s 7
s 9036
= 13049 1
s 9
s 826
= 13052 193
refl 13051
law 13054
subst 13053 9 11644 12977 13055
= 13049 193
refl 13048
law 13058
subst 13057 7 9 1009 13059
subst 13050 13051 13032 13056 13060
addS 6 1
law 13062
subst 13047 13048 13032 13061 13063
intro 13064
gen 13065
mp 13035 13045 13066
gen 13067
mp 12 13030 13068
intro 13069
+ 0 193
= 13071 193
imp 3 13072
all 13073
+ 0 0
= 13075 0
ind 3
add0 0
law 13078
mp 13076 13077 13079
+ 0 6
= 13081 1
s 2
s 13006
= 13084 193
refl 13083
law 13086
subst 13085 2 1 1009 13087
addS 0 1
law 13089
subst 13082 13083 193 13088 13090
intro 13091
gen 13092
mp 13074 13080 13093
mp 4 13070 13094"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n6 + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n5) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n13 + n14))) → False)) → False) → False)) → False))))))) → (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((n7 + n10) = (n9 + n11)) → False)))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n6 + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n5) * n3))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n13 + n14))))))))))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((n7 + n10) = (n9 + n11)) → False))))))))))))))))))))) :=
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
