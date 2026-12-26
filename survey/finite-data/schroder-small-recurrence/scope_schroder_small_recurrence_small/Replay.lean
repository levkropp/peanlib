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
* 83 14
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 0 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
s 101
+ 102 2
= 103 26
imp 104 10
all 105
imp 106 10
* 102 33
s 108
= 32 109
imp 110 10
all 111
imp 112 10
* 2 109
+ 114 6
= 40 115
imp 116 10
all 117
imp 118 10
imp 119 10
imp 113 120
imp 121 10
+ 83 2
* 83 0
s 124
= 123 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 82
= 4 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
+ 101 2
v n10
= 139 140
imp 141 10
all 142
imp 143 10
+ 4 0
v n9
= 145 146
v n12
* 102 148
s 149
= 3 150
imp 151 10
all 152
imp 153 10
v n13
* 2 150
+ 156 0
= 155 157
imp 158 10
all 159
imp 160 10
imp 161 10
imp 154 162
imp 163 10
* 5 148
s 165
= 25 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 14
= 155 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
* 102 40
s 180
= 32 181
imp 182 10
all 183
imp 184 10
* 2 181
+ 186 6
= 146 187
imp 188 10
all 189
imp 190 10
imp 191 10
imp 185 192
imp 193 10
* 0 14
+ 6 195
s 196
+ 197 2
s 102
* 199 40
s 200
= 198 201
imp 202 10
all 203
imp 204 10
* 2 201
+ 206 196
= 146 207
imp 208 10
all 209
imp 210 10
imp 211 10
imp 205 212
imp 213 10
imp 194 214
imp 179 215
imp 164 216
imp 147 217
imp 144 218
all 219
all 220
all 221
all 222
all 223
* 199 0
s 225
= 25 226
imp 227 10
all 228
imp 229 10
* 2 226
+ 231 14
= 4 232
imp 233 10
all 234
imp 235 10
imp 236 10
imp 230 237
imp 238 10
+ 6 14
s 240
+ 241 2
* 199 33
s 243
= 242 244
imp 245 10
all 246
imp 247 10
* 2 244
+ 249 240
= 40 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 248 255
imp 256 10
imp 239 257
imp 224 258
imp 138 259
imp 122 260
imp 107 261
all 262
all 263
all 264
all 265
all 266
= 32 14
imp 268 10
all 269
imp 270 10
= 123 87
imp 272 10
all 273
imp 274 10
+ 92 82
= 0 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 275 281
imp 282 10
= 139 146
imp 284 10
all 285
imp 286 10
= 145 40
v n11
* 102 289
s 290
= 3 291
imp 292 10
all 293
imp 294 10
* 2 291
+ 296 0
= 148 297
imp 298 10
all 299
imp 300 10
imp 301 10
imp 295 302
imp 303 10
* 5 289
s 305
= 25 306
imp 307 10
all 308
imp 309 10
* 2 306
+ 311 14
= 148 312
imp 313 10
all 314
imp 315 10
imp 316 10
imp 310 317
imp 318 10
= 198 244
imp 320 10
all 321
imp 322 10
+ 249 196
= 40 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 323 329
imp 330 10
imp 122 331
imp 319 332
imp 304 333
imp 288 334
imp 287 335
all 336
all 337
all 338
all 339
all 340
s 5
* 342 14
s 343
= 32 344
imp 345 10
all 346
imp 347 10
* 2 344
+ 349 6
= 0 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 348 355
imp 356 10
imp 357 10
imp 341 358
imp 359 10
imp 360 10
imp 283 361
imp 362 10
imp 363 10
all 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 369 10
all 370
imp 371 10
imp 271 372
all 373
+ 14 2
= 375 0
imp 376 10
all 377
imp 378 10
= 375 4
imp 380 10
all 381
imp 382 10
= 123 14
imp 384 10
all 385
imp 386 10
* 24 101
s 388
= 32 389
imp 390 10
all 391
imp 392 10
* 2 389
+ 394 6
= 26 395
imp 396 10
all 397
imp 398 10
imp 399 10
imp 393 400
imp 401 10
* 84 2
= 403 6
imp 404 10
all 405
imp 406 10
imp 402 407
imp 387 408
imp 383 409
imp 379 410
all 411
all 412
all 413
imp 374 414
imp 267 415
imp 100 416
all 417
all 418
all 419
* 0 2
= 421 14
imp 422 10
all 423
imp 424 10
= 14 82
= 2 82
imp 426 427
= 123 0
imp 429 10
all 430
imp 431 10
= 32 4
imp 433 10
all 434
imp 435 10
* 0 6
+ 437 2
= 438 14
imp 439 10
imp 436 440
imp 441 10
imp 442 10
all 443
imp 444 10
imp 432 445
imp 446 10
imp 428 447
imp 448 10
* 14 2
= 450 6
imp 449 451
imp 425 452
all 453
all 454
all 455
v n15
= 103 457
imp 458 10
all 459
imp 460 10
v n16
* 102 462
s 463
= 32 464
imp 465 10
all 466
imp 467 10
v n17
* 2 464
+ 470 6
= 469 471
imp 472 10
all 473
imp 474 10
imp 475 10
imp 468 476
imp 477 10
v n21
* 102 479
s 480
= 3 481
imp 482 10
all 483
imp 484 10
v n22
* 2 481
+ 487 0
= 486 488
imp 489 10
all 490
imp 491 10
imp 492 10
imp 485 493
imp 494 10
* 5 479
s 496
= 25 497
imp 498 10
all 499
imp 500 10
* 2 497
+ 502 14
= 486 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 501 508
imp 509 10
imp 510 215
imp 495 511
imp 147 512
imp 144 513
all 514
all 515
all 516
all 517
all 518
* 199 462
s 520
= 242 521
imp 522 10
all 523
imp 524 10
* 2 521
+ 526 240
= 469 527
imp 528 10
all 529
imp 530 10
imp 531 10
imp 525 532
imp 533 10
imp 239 534
imp 519 535
imp 138 536
imp 478 537
imp 461 538
all 539
all 540
all 541
all 542
all 543
s 146
s 545
+ 546 2
= 547 140
imp 548 10
all 549
imp 550 10
* 83 289
s 552
= 85 553
imp 554 10
all 555
imp 556 10
* 2 553
+ 558 83
= 148 559
imp 560 10
all 561
imp 562 10
imp 563 10
imp 557 564
imp 565 10
* 84 4
s 567
+ 568 2
* 546 289
s 570
= 569 571
imp 572 10
all 573
imp 574 10
* 2 571
+ 576 567
= 148 577
imp 578 10
all 579
imp 580 10
imp 581 10
imp 575 582
imp 583 10
+ 6 2
s 140
= 585 586
imp 587 10
all 588
imp 589 10
= 123 6
imp 591 10
all 592
imp 593 10
* 84 6
s 595
+ 596 2
* 24 155
s 598
= 597 599
imp 600 10
all 601
imp 602 10
v n14
* 2 599
+ 605 595
= 604 606
imp 607 10
all 608
imp 609 10
imp 610 10
imp 603 611
imp 612 10
imp 613 10
all 614
imp 615 10
imp 594 616
imp 590 617
all 618
* 83 33
s 620
= 123 621
imp 622 10
all 623
imp 624 10
* 2 621
+ 626 82
= 40 627
imp 628 10
all 629
imp 630 10
imp 631 10
imp 625 632
imp 633 10
s 604
= 139 635
imp 636 10
all 637
imp 638 10
s 155
= 145 640
= 3 464
imp 642 10
all 643
imp 644 10
+ 470 0
= 469 646
imp 647 10
all 648
imp 649 10
imp 650 10
imp 645 651
imp 652 10
* 5 462
s 654
= 25 655
imp 656 10
all 657
imp 658 10
* 2 655
+ 660 14
= 469 661
imp 662 10
all 663
imp 664 10
imp 665 10
imp 659 666
imp 667 10
= 32 150
imp 669 10
all 670
imp 671 10
+ 156 6
= 155 673
imp 674 10
all 675
imp 676 10
imp 677 10
imp 672 678
imp 679 10
* 199 148
s 681
= 198 682
imp 683 10
all 684
imp 685 10
* 2 682
+ 687 196
= 155 688
imp 689 10
all 690
imp 691 10
imp 692 10
imp 686 693
imp 694 10
imp 680 695
imp 668 696
imp 653 697
imp 641 698
imp 639 699
all 700
all 701
all 702
all 703
all 704
* 83 101
s 706
= 123 707
imp 708 10
all 709
imp 710 10
* 2 707
+ 712 82
= 26 713
imp 714 10
all 715
imp 716 10
imp 717 10
imp 711 718
imp 719 10
= 103 604
imp 721 10
all 722
imp 723 10
= 145 155
* 84 0
s 726
+ 727 2
= 728 521
imp 729 10
all 730
imp 731 10
+ 526 726
= 469 733
imp 734 10
all 735
imp 736 10
imp 737 10
imp 732 738
imp 739 10
* 84 14
s 741
+ 742 2
= 743 655
imp 744 10
all 745
imp 746 10
+ 660 741
= 469 748
imp 749 10
all 750
imp 751 10
imp 752 10
imp 747 753
imp 754 10
* 102 140
s 756
= 32 757
imp 758 10
all 759
imp 760 10
* 2 757
+ 762 6
= 289 763
imp 764 10
all 765
imp 766 10
imp 767 10
imp 761 768
imp 769 10
* 199 140
s 771
= 198 772
imp 773 10
all 774
imp 775 10
* 2 772
+ 777 196
= 289 778
imp 779 10
all 780
imp 781 10
imp 782 10
imp 776 783
imp 784 10
imp 770 785
imp 755 786
imp 740 787
imp 725 788
imp 724 789
all 790
all 791
all 792
all 793
all 794
* 545 101
s 796
= 25 797
imp 798 10
all 799
imp 800 10
* 2 797
+ 802 14
= 26 803
imp 804 10
all 805
imp 806 10
imp 807 10
imp 801 808
imp 809 10
s 546
* 811 33
s 812
= 32 813
imp 814 10
all 815
imp 816 10
* 2 813
+ 818 6
= 40 819
imp 820 10
all 821
imp 822 10
imp 823 10
imp 817 824
imp 825 10
* 811 289
s 827
= 728 828
imp 829 10
all 830
imp 831 10
* 2 828
+ 833 726
= 148 834
imp 835 10
all 836
imp 837 10
imp 838 10
imp 832 839
imp 840 10
s 84
* 842 0
+ 843 595
= 14 844
imp 841 845
imp 826 846
imp 810 847
imp 795 848
imp 720 849
imp 705 850
imp 634 851
imp 619 852
imp 584 853
imp 566 854
imp 551 855
imp 544 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
imp 869 10
imp 456 870
imp 871 10
imp 872 10
imp 420 873
imp 874 10
imp 875 10
imp 81 876
imp 877 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
= 253 5
imp 732 89
all 733
imp 734 89
= 253 18
imp 736 89
all 737
imp 738 89
imp 735 739
imp 257 740
all 741
all 742
all 743
= 25 379
imp 745 89
all 746
imp 747 89
s 51
* 749 1
= 750 5
imp 751 89
all 752
imp 753 89
imp 543 754
imp 240 755
imp 748 756
all 757
all 758
* 51 5
s 760
= 231 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 0
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
+ 379 1
= 775 705
imp 776 89
all 777
imp 778 89
+ 127 112
= 780 534
v n9
* 578 782
s 783
= 680 784
imp 785 89
all 786
imp 787 89
v n10
* 1 784
+ 790 112
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 788 796
imp 797 89
* 576 782
s 799
= 169 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 789 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
* 578 527
s 814
= 7 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 5
= 534 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
+ 5 363
s 829
+ 830 1
s 578
* 832 527
s 833
= 831 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 829
= 534 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 828 847
imp 813 848
imp 798 849
imp 781 850
imp 779 851
all 852
all 853
all 854
all 855
all 856
= 8 576
imp 858 89
all 859
imp 860 89
imp 340 754
all 862
imp 861 863
all 864
imp 857 865
imp 774 866
imp 759 867
imp 508 868
all 869
all 870
all 871
all 872
all 873
+ 749 1
* 51 127
s 876
= 875 877
imp 878 89
all 879
imp 880 89
* 1 877
+ 882 51
= 379 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 881 888
imp 889 89
* 51 17
s 891
= 231 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 0
= 112 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
= 775 0
imp 906 89
all 907
imp 908 89
= 780 0
* 578 534
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 705 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
* 832 534
s 926
= 831 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 829
= 705 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
imp 925 940
imp 813 941
imp 798 942
imp 910 943
imp 909 944
all 945
all 946
all 947
all 948
all 949
* 749 17
s 951
= 7 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 5
= 112 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
= 1 51
imp 965 966
imp 950 967
imp 905 968
imp 890 969
all 970
all 971
all 972
all 973
all 974
= 875 892
imp 976 89
all 977
imp 978 89
+ 897 51
= 112 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
+ 578 1
= 988 527
imp 989 89
all 990
imp 991 89
* 51 112
s 993
= 231 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 0
= 127 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
= 775 789
imp 1008 89
all 1009
imp 1010 89
= 780 782
v n12
* 578 1013
s 1014
= 680 1015
imp 1016 89
all 1017
imp 1018 89
v n13
* 1 1015
+ 1021 112
= 1020 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1019 1027
imp 1028 89
* 576 1013
s 1030
= 169 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 17
= 1020 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
* 578 705
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 782 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
* 832 705
s 1060
= 831 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 829
= 782 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1059 1074
imp 1044 1075
imp 1029 1076
imp 1012 1077
imp 1011 1078
all 1079
all 1080
all 1081
all 1082
all 1083
* 832 112
s 1085
= 169 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 17
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
+ 5 17
s 1100
+ 1101 1
= 1102 927
imp 1103 89
all 1104
imp 1105 89
+ 932 1100
= 705 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 1099 1114
imp 1084 1115
imp 1007 1116
imp 925 1117
imp 992 1118
all 1119
all 1120
all 1121
all 1122
all 1123
= 775 782
imp 1125 89
all 1126
imp 1127 89
= 780 705
v n11
* 578 1130
s 1131
= 680 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 112
= 1013 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
* 576 1130
s 1146
= 169 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 17
= 1013 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 941
imp 1145 1161
imp 1129 1162
imp 1128 1163
all 1164
all 1165
all 1166
all 1167
all 1168
s 576
* 1170 17
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 112 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1169 1186
imp 1187 89
imp 1188 89
imp 905 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 394 1200
all 1201
= 25 127
imp 1203 89
all 1204
imp 1205 89
= 7 396
imp 1207 89
all 1208
imp 1209 89
* 1 396
+ 1211 5
= 527 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 754
imp 240 1220
imp 1206 1221
imp 390 1222
all 1223
all 1224
all 1225
imp 1202 1226
imp 1124 1227
imp 987 1228
all 1229
all 1230
all 1231
= 680 379
imp 1233 89
all 1234
imp 1235 89
* 127 112
+ 1237 17
= 1238 379
imp 1239 89
imp 1236 1240
imp 1241 89
= 7 379
imp 1243 89
all 1244
imp 1245 89
* 127 5
+ 1247 1
= 1248 379
imp 1249 89
imp 1246 1250
imp 1251 89
= 112 5
= 17 1
imp 1254 89
imp 1253 1255
imp 1256 89
imp 1252 1257
imp 1242 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
= 17 0
= 5 0
imp 1266 1267
= 7 127
imp 1269 89
all 1270
imp 1271 89
+ 363 1
= 1273 127
imp 1274 89
imp 1272 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 508 1280
imp 1281 89
imp 1268 1282
imp 1283 89
imp 1266 191
+ 148 1
= 1286 127
imp 1287 89
imp 1272 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 508 1293
imp 1294 89
imp 1285 1295
imp 1296 89
imp 1297 104
imp 1284 1298
all 1299
all 1300
all 1301
all 1302
+ 69 1
= 1304 112
imp 1305 89
imp 438 1306
imp 1307 89
imp 1308 1284
all 1309
all 1310
all 1311
all 1312
= 1286 17
imp 1314 89
imp 1272 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 508 1320
imp 1321 89
imp 1285 1322
imp 1323 89
= 70 5
imp 1324 1325
imp 257 1326
all 1327
all 1328
all 1329
* 51 534
s 1331
= 875 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 51
= 705 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
* 749 5
s 1346
+ 1347 1
s 527
s 1349
* 1350 534
s 1351
= 1348 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 1346
= 705 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
s 534
= 8 1366
imp 1367 89
all 1368
imp 1369 89
* 168 782
s 1371
= 1348 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 1346
= 789 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 244 1388
imp 1370 1389
all 1390
= 231 877
imp 1392 89
all 1393
imp 1394 89
+ 882 0
= 379 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
s 1130
= 775 1404
imp 1405 89
all 1406
imp 1407 89
s 789
= 780 1409
= 7 784
imp 1411 89
all 1412
imp 1413 89
+ 790 5
= 789 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
* 832 782
s 1423
= 831 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 829
= 789 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1422 1437
imp 1044 1438
imp 1029 1439
imp 1410 1440
imp 1408 1441
all 1442
all 1443
all 1444
all 1445
all 1446
= 988 1130
imp 1448 89
all 1449
imp 1450 89
= 780 789
* 749 112
s 1453
+ 1454 1
* 832 1013
s 1456
= 1455 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 1453
= 1020 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
+ 952 1
= 1471 1031
imp 1472 89
all 1473
imp 1474 89
+ 1036 951
= 1020 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 941
imp 1470 1484
imp 1452 1485
imp 1451 1486
all 1487
all 1488
all 1489
all 1490
all 1491
= 8 534
imp 1493 89
all 1494
imp 1495 89
s 298
* 1497 534
s 1498
= 169 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 17
= 705 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
= 7 399
imp 1513 89
all 1514
imp 1515 89
* 1 399
+ 1517 5
= 527 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
s 749
s 1526
* 1527 1
+ 1453 1528
= 5 1529
imp 1525 1530
imp 1512 1531
all 1532
all 1533
imp 1496 1534
all 1535
imp 1492 1536
imp 905 1537
imp 1447 1538
imp 1403 1539
imp 1391 1540
imp 1365 1541
imp 1345 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
all 1549
all 1550
* 51 782
s 1552
= 875 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 51
= 789 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
s 705
s 1567
* 1568 782
s 1569
= 1455 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 1453
= 789 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
s 782
= 8 1584
imp 1585 89
all 1586
imp 1587 89
* 168 1130
s 1589
= 1348 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 1346
= 1013 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 244 1606
imp 1588 1607
all 1608
* 51 527
s 1610
= 231 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 0
= 534 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
s 1020
= 775 1625
imp 1626 89
all 1627
imp 1628 89
s 1013
= 780 1630
v n14
* 578 1632
s 1633
= 680 1634
imp 1635 89
all 1636
imp 1637 89
v n15
* 1 1634
+ 1640 112
= 1639 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1638 1646
imp 1647 89
* 576 1632
s 1649
= 169 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 17
= 1639 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
= 7 1132
imp 1664 89
all 1665
imp 1666 89
+ 1137 5
= 1013 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
* 832 1130
s 1676
= 831 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 829
= 1013 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1675 1690
imp 1663 1691
imp 1648 1692
imp 1631 1693
imp 1629 1694
all 1695
all 1696
all 1697
all 1698
all 1699
= 988 1020
imp 1701 89
all 1702
imp 1703 89
= 780 1013
* 832 1632
s 1706
= 1455 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 1453
= 1639 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
= 1471 1650
imp 1721 89
all 1722
imp 1723 89
+ 1655 951
= 1639 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 1438
imp 1720 1733
imp 1705 1734
imp 1704 1735
all 1736
all 1737
all 1738
all 1739
all 1740
* 1567 127
s 1742
= 169 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 17
= 379 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
s 1568
* 1757 527
s 1758
= 7 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 5
= 534 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
* 749 951
* 1527 5
+ 1773 1774
= 1 1775
imp 1772 1776
imp 1756 1777
imp 1741 1778
imp 1403 1779
imp 1700 1780
imp 1624 1781
imp 1609 1782
imp 1583 1783
imp 1566 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
= 988 1639
imp 1796 89
all 1797
imp 1798 89
v n16
* 578 1800
s 1801
= 7 1802
imp 1803 89
all 1804
imp 1805 89
v n17
* 1 1802
+ 1808 5
= 1807 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1806 1814
imp 1815 89
v n21
* 578 1817
s 1818
= 680 1819
imp 1820 89
all 1821
imp 1822 89
v n22
* 1 1819
+ 1825 112
= 1824 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1823 1831
imp 1832 89
* 576 1817
s 1834
= 169 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 17
= 1824 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 1075
imp 1833 1849
imp 1012 1850
imp 1011 1851
all 1852
all 1853
all 1854
all 1855
all 1856
* 832 1800
s 1858
= 1102 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 1100
= 1807 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1099 1872
imp 1857 1873
imp 1007 1874
imp 1816 1875
imp 1799 1876
all 1877
all 1878
all 1879
all 1880
all 1881
s 1584
+ 1883 1
= 1884 789
imp 1885 89
all 1886
imp 1887 89
* 51 1130
s 1889
= 875 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 51
= 1013 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
* 749 127
s 1904
+ 1905 1
* 1883 1130
s 1907
= 1906 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 1904
= 1013 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
= 8 1409
imp 1922 89
all 1923
imp 1924 89
* 168 1020
s 1926
= 1348 1927
imp 1928 89
all 1929
imp 1930 89
* 1 1927
+ 1932 1346
= 1632 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1931 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 244 1943
imp 1925 1944
all 1945
= 231 1332
imp 1947 89
all 1948
imp 1949 89
+ 1337 0
= 705 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
s 1632
= 775 1959
imp 1960 89
all 1961
imp 1962 89
= 780 1625
= 680 1802
imp 1965 89
all 1966
imp 1967 89
+ 1808 112
= 1807 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
* 576 1800
s 1977
= 169 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 17
= 1807 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
= 7 1015
imp 1992 89
all 1993
imp 1994 89
+ 1021 5
= 1020 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
= 831 1457
imp 2004 89
all 2005
imp 2006 89
+ 1462 829
= 1020 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2003 2015
imp 1991 2016
imp 1976 2017
imp 1964 2018
imp 1963 2019
all 2020
all 2021
all 2022
all 2023
all 2024
* 51 379
s 2026
= 231 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 0
= 527 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
= 988 1632
imp 2041 89
all 2042
imp 2043 89
= 780 1020
= 1455 1859
imp 2046 89
all 2047
imp 2048 89
+ 1864 1453
= 1807 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
= 1471 1978
imp 2058 89
all 2059
imp 2060 89
+ 1983 951
= 1807 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
* 578 789
s 2070
= 7 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 5
= 1130 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
* 832 789
s 2085
= 831 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 829
= 1130 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
imp 2084 2099
imp 2069 2100
imp 2057 2101
imp 2045 2102
imp 2044 2103
all 2104
all 2105
all 2106
all 2107
all 2108
* 1584 379
s 2110
= 169 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 17
= 527 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
s 1883
* 2125 534
s 2126
= 7 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 5
= 705 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
* 2125 1130
s 2141
= 1455 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 1453
= 1013 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
* 1526 112
+ 2156 1346
= 17 2157
imp 2155 2158
imp 2140 2159
imp 2124 2160
imp 2109 2161
imp 2040 2162
imp 2025 2163
imp 1958 2164
imp 1946 2165
imp 1921 2166
imp 1903 2167
imp 1888 2168
imp 1882 2169
all 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
imp 2182 89
imp 1330 2183
imp 2184 89
imp 2185 89
imp 1232 2186
imp 2187 89
hyp
mp 731 2189 2189
mp 1232 2189 2189
mp 1330 2189 2189
mp 2182 2192 2189
intro 2193
mp 2185 2191 2194
intro 2195
mp 2188 2190 2196
intro 2197
intro 2198
= 749 193
imp 2200 89
all 2201
= 749 0
imp 2203 89
spec 198 749 2189
= 0 749
= 231 749
imp 2207 89
all 2208
imp 2209 89
= 0 1
imp 2211 89
imp 244 2212
spec 189 0 2189
spec 2213 749 2214
spec 235 51 2189
mp 2210 2215 2216
= 1 749
refl 749
law 2219
subst 2218 749 0 2189 2220
mp 2206 2217 2221
intro 2222
mp 2204 2205 2223
* 1526 127
+ 2225 951
= 112 2226
* 112 193
* 2226 193
= 2228 2229
* 127 193
* 1526 379
+ 2232 1453
* 2233 193
= 2231 2234
= 127 2233
imp 2235 2236
* 379 193
= 2238 221
= 379 5
imp 2239 2240
all 2241
spec 229 112 2189
spec 2242 2226 2243
spec 2237 1 2244
* 127 1
* 2233 1
= 2246 2247
* 127 749
= 2249 1
* 2226 749
= 1904 1
+ 1904 5
* 749 379
+ 2254 1
* 2233 749
= 2255 2256
* 749 1904
* 1527 17
+ 2258 2259
= 1 17
s 1409
s 2262
* 2263 705
s 2264
= 169 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 17
= 782 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
* 1409 527
s 2279
= 680 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 112
= 534 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
= 780 1632
* 832 1807
s 2295
= 1455 2296
imp 2297 89
all 2298
imp 2299 89
v n18
* 1 2296
+ 2302 1453
= 2301 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2300 2308
imp 2309 89
* 576 1807
s 2311
= 1471 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 951
= 2301 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 1691
imp 2310 2326
imp 2294 2327
imp 1799 2328
all 2329
all 2330
all 2331
all 2332
all 2333
s 1639
= 775 2335
imp 2336 89
all 2337
imp 2338 89
= 780 1959
* 578 1807
s 2341
= 680 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 112
= 2301 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
= 169 2312
imp 2356 89
all 2357
imp 2358 89
+ 2317 17
= 2301 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
* 578 1020
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 1632 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
* 832 1020
s 2383
= 831 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 829
= 1632 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2382 2397
imp 2367 2398
imp 2355 2399
imp 2340 2400
imp 2339 2401
all 2402
all 2403
all 2404
all 2405
all 2406
* 51 705
s 2408
= 231 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 0
= 782 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
= 8 1404
imp 2423 89
all 2424
imp 2425 89
* 168 1632
s 2427
= 1348 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 1346
= 1639 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 244 2444
imp 2426 2445
all 2446
s 2254
+ 2448 1
* 2262 1013
s 2450
= 2449 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 2254
= 1020 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
* 51 1013
s 2465
= 875 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 51
= 1020 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
* 51 1020
s 2480
= 875 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 51
= 1632 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
* 749 527
s 2495
+ 2496 1
s 1404
* 2498 1020
s 2499
= 2497 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 2495
= 1632 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
= 8 1630
imp 2514 89
all 2515
imp 2516 89
* 168 1639
s 2518
= 1348 2519
imp 2520 89
all 2521
imp 2522 89
* 1 2519
+ 2524 1346
= 1800 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2523 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 244 2535
imp 2517 2536
all 2537
= 231 1553
imp 2539 89
all 2540
imp 2541 89
+ 1558 0
= 789 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
s 1800
= 775 2551
imp 2552 89
all 2553
imp 2554 89
= 780 2335
* 578 2301
s 2557
= 680 2558
imp 2559 89
all 2560
imp 2561 89
v n19
* 1 2558
+ 2564 112
= 2563 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2562 2570
imp 2571 89
* 576 2301
s 2573
= 169 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 17
= 2563 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
= 7 1634
imp 2588 89
all 2589
imp 2590 89
+ 1640 5
= 1639 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
= 831 1707
imp 2600 89
all 2601
imp 2602 89
+ 1712 829
= 1639 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2599 2611
imp 2587 2612
imp 2572 2613
imp 2556 2614
imp 2555 2615
all 2616
all 2617
all 2618
all 2619
all 2620
= 988 1800
imp 2622 89
all 2623
imp 2624 89
= 780 1639
* 832 2301
s 2627
= 1455 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 1453
= 2563 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
= 1471 2574
imp 2642 89
all 2643
imp 2644 89
+ 2579 951
= 2563 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 2016
imp 2641 2654
imp 2626 2655
imp 2625 2656
all 2657
all 2658
all 2659
all 2660
all 2661
* 1404 534
s 2663
= 577 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 127
= 705 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
s 2498
* 2678 782
s 2679
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 5
= 789 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
* 749 2254
* 1527 112
+ 2694 2695
= 1 2696
imp 2693 2697
imp 2677 2698
imp 2662 2699
imp 1958 2700
imp 2621 2701
imp 2550 2702
imp 2538 2703
imp 2513 2704
imp 2494 2705
* 51 1632
s 2707
= 875 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 51
= 1639 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
* 749 534
s 2722
+ 2723 1
s 1630
* 2725 1632
s 2726
= 2724 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 2722
= 1639 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
= 8 1625
imp 2741 89
all 2742
imp 2743 89
* 168 1800
s 2745
= 1348 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 1346
= 1807 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 244 2762
imp 2744 2763
all 2764
* 51 789
s 2766
= 231 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 0
= 1130 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
s 1807
= 775 2781
imp 2782 89
all 2783
imp 2784 89
= 780 2551
* 578 2563
s 2787
= 680 2788
imp 2789 89
all 2790
imp 2791 89
v n20
* 1 2788
+ 2794 112
= 2793 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2792 2800
imp 2801 89
* 576 2563
s 2803
= 169 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 2793 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
* 578 1639
s 2818
= 7 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 5
= 1800 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
* 832 1639
s 2833
= 831 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 829
= 1800 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2832 2847
imp 2817 2848
imp 2802 2849
imp 2786 2850
imp 2785 2851
all 2852
all 2853
all 2854
all 2855
all 2856
= 988 1807
imp 2858 89
all 2859
imp 2860 89
= 780 1800
* 832 2563
s 2863
= 1455 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 1453
= 2793 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
= 1471 2804
imp 2878 89
all 2879
imp 2880 89
+ 2809 951
= 2793 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 2398
imp 2877 2890
imp 2862 2891
imp 2861 2892
all 2893
all 2894
all 2895
all 2896
all 2897
* 1630 705
s 2899
= 169 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 17
= 782 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
s 2725
* 2914 789
s 2915
= 7 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 5
= 1130 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
* 749 2495
+ 2930 1774
= 1 2931
imp 2929 2932
imp 2913 2933
imp 2898 2934
imp 2422 2935
imp 2857 2936
imp 2780 2937
imp 2765 2938
imp 2740 2939
imp 2721 2940
all 2941
* 51 1639
s 2943
= 875 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 51
= 1800 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
s 1625
* 2958 1639
s 2959
= 1455 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 1453
= 1800 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
= 8 1959
imp 2974 89
all 2975
imp 2976 89
* 168 1807
s 2978
= 1348 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 1346
= 2301 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 244 2995
imp 2977 2996
all 2997
= 231 1890
imp 2999 89
all 3000
imp 3001 89
+ 1895 0
= 1013 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
s 2301
= 775 3011
imp 3012 89
all 3013
imp 3014 89
= 780 2781
* 578 2793
s 3017
= 680 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 112
= 1817 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
* 576 2793
s 3032
= 169 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 17
= 1817 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 831 1859
imp 3047 89
all 3048
imp 3049 89
+ 1864 829
= 1807 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 1816 3058
imp 3046 3059
imp 3031 3060
imp 3016 3061
imp 3015 3062
all 3063
all 3064
all 3065
all 3066
all 3067
= 988 2301
imp 3069 89
all 3070
imp 3071 89
= 780 1807
* 832 2793
s 3074
= 1455 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 1453
= 1817 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
= 1471 3033
imp 3089 89
all 3090
imp 3091 89
+ 3038 951
= 1817 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 2612
imp 3088 3101
imp 3073 3102
imp 3072 3103
all 3104
all 3105
all 3106
all 3107
all 3108
* 1625 782
s 3110
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 17
= 789 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
s 2958
* 3125 1130
s 3126
= 7 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 5
= 1013 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 1776
imp 3124 3141
imp 3109 3142
imp 2550 3143
imp 3068 3144
imp 3010 3145
imp 2998 3146
imp 2973 3147
imp 2957 3148
all 3149
all 3150
* 51 1800
s 3152
= 875 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 51
= 1807 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
s 1959
* 3167 1800
s 3168
= 1455 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 1453
= 1807 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
= 8 2335
imp 3183 89
all 3184
imp 3185 89
* 168 2301
s 3187
= 1348 3188
imp 3189 89
all 3190
imp 3191 89
* 1 3188
+ 3193 1346
= 2563 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 244 3204
imp 3186 3205
all 3206
= 231 2466
imp 3208 89
all 3209
imp 3210 89
+ 2471 0
= 1020 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
s 2563
= 775 3220
imp 3221 89
all 3222
imp 3223 89
= 780 3011
= 7 2342
imp 3226 89
all 3227
imp 3228 89
+ 2347 5
= 2301 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
= 831 2296
imp 3238 89
all 3239
imp 3240 89
+ 2302 829
= 2301 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3237 3249
imp 1848 3250
imp 1833 3251
imp 3225 3252
imp 3224 3253
all 3254
all 3255
all 3256
all 3257
all 3258
= 1130 1396
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 1395 3264
imp 3265 89
= 988 2563
imp 3267 89
all 3268
imp 3269 89
= 780 2301
* 832 1817
s 3272
= 1455 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 1453
= 1824 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
= 1471 1835
imp 3287 89
all 3288
imp 3289 89
+ 1840 951
= 1824 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
= 1800 1415
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 1414 3303
imp 3304 89
= 1800 1430
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 1428 3310
imp 3311 89
imp 3305 3312
imp 3298 3313
imp 3286 3314
imp 3271 3315
imp 3270 3316
all 3317
all 3318
all 3319
all 3320
all 3321
* 1959 127
s 3323
= 169 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 17
= 1130 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
s 3167
* 3338 1013
s 3339
= 7 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 5
= 1020 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 1776
imp 3337 3354
imp 3322 3355
imp 3266 3356
imp 3259 3357
imp 3219 3358
imp 3207 3359
imp 3182 3360
imp 3166 3361
all 3362
all 3363
all 3364
* 51 1807
s 3366
= 875 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 51
= 2301 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
s 2335
* 3381 1807
s 3382
= 1455 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 1453
= 2301 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
= 8 2551
imp 3397 89
all 3398
imp 3399 89
* 168 2563
s 3401
= 1348 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 1346
= 2793 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 244 3418
imp 3400 3419
all 3420
= 231 2481
imp 3422 89
all 3423
imp 3424 89
+ 2486 0
= 1632 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
s 2793
= 775 3434
imp 3435 89
all 3436
imp 3437 89
= 780 3220
* 578 1824
s 3440
= 680 3441
imp 3442 89
all 3443
imp 3444 89
v n23
* 1 3441
+ 3447 112
= 3446 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3445 3453
imp 3454 89
* 576 1824
s 3456
= 169 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 17
= 3446 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
= 7 2558
imp 3471 89
all 3472
imp 3473 89
+ 2564 5
= 2563 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3474 3480
imp 3481 89
= 831 2628
imp 3483 89
all 3484
imp 3485 89
+ 2633 829
= 2563 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3486 3492
imp 3493 89
imp 3482 3494
imp 3470 3495
imp 3455 3496
imp 3439 3497
imp 3438 3498
all 3499
all 3500
all 3501
all 3502
all 3503
= 988 2793
imp 3505 89
all 3506
imp 3507 89
= 780 2563
* 832 1824
s 3510
= 1455 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 1453
= 3446 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
= 1471 3457
imp 3525 89
all 3526
imp 3527 89
+ 3462 951
= 3446 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 1438
imp 3524 3537
imp 3509 3538
imp 3508 3539
all 3540
all 3541
all 3542
all 3543
all 3544
* 2335 127
s 3546
= 169 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 17
= 379 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
s 3381
* 3561 1020
s 3562
= 7 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 5
= 1632 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 1776
imp 3560 3577
imp 3545 3578
imp 1403 3579
imp 3504 3580
imp 3433 3581
imp 3421 3582
imp 3396 3583
imp 3380 3584
all 3585
all 3586
all 3587
all 3588
* 51 2301
s 3590
= 875 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 51
= 2563 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
s 2551
* 3605 2301
s 3606
= 1455 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 1453
= 2563 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
= 8 2781
imp 3621 89
all 3622
imp 3623 89
* 168 2793
s 3625
= 1348 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 1346
= 1817 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 244 3642
imp 3624 3643
all 3644
= 1639 1617
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 1615 3650
imp 3651 89
s 1817
= 775 3653
imp 3654 89
all 3655
imp 3656 89
= 780 3434
* 578 3446
s 3659
= 680 3660
imp 3661 89
all 3662
imp 3663 89
v n24
* 1 3660
+ 3666 112
= 3665 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3664 3672
imp 3673 89
* 576 3446
s 3675
= 169 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 17
= 3665 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
= 2793 1668
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 1667 3694
imp 3695 89
= 2793 1683
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 1681 3701
imp 3702 89
imp 3696 3703
imp 3689 3704
imp 3674 3705
imp 3658 3706
imp 3657 3707
all 3708
all 3709
all 3710
all 3711
all 3712
= 988 1817
imp 3714 89
all 3715
imp 3716 89
= 780 2793
* 832 3446
s 3719
= 1455 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 1453
= 3665 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
= 1471 3676
imp 3734 89
all 3735
imp 3736 89
+ 3681 951
= 3665 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3737 3743
imp 3744 89
imp 3745 1438
imp 3733 3746
imp 3718 3747
imp 3717 3748
all 3749
all 3750
all 3751
all 3752
all 3753
* 2551 127
s 3755
= 169 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 17
= 379 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
s 3605
* 3770 527
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 1639 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
imp 3785 1776
imp 3769 3786
imp 3754 3787
imp 1403 3788
imp 3713 3789
imp 3652 3790
imp 3645 3791
imp 3620 3792
imp 3604 3793
all 3794
all 3795
all 3796
all 3797
all 3798
* 51 2563
s 3800
= 875 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 51
= 2793 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
s 2781
* 3815 2563
s 3816
= 1455 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 1453
= 2793 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
= 8 3011
imp 3831 89
all 3832
imp 3833 89
* 168 1817
s 3835
= 1348 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 1346
= 1824 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 244 3852
imp 3834 3853
all 3854
s 1824
= 775 3856
imp 3857 89
all 3858
imp 3859 89
= 780 3653
* 578 3665
s 3862
= 680 3863
imp 3864 89
all 3865
imp 3866 89
v n25
* 1 3863
+ 3869 112
= 3868 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3867 3875
imp 3876 89
* 576 3665
s 3878
= 169 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 17
= 3868 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
imp 3892 1691
imp 3877 3893
imp 3861 3894
imp 3860 3895
all 3896
all 3897
all 3898
all 3899
all 3900
= 988 1824
imp 3902 89
all 3903
imp 3904 89
= 780 1817
* 832 3665
s 3907
= 1455 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 1453
= 3868 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
= 1471 3879
imp 3922 89
all 3923
imp 3924 89
+ 3884 951
= 3868 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 3933 1438
imp 3921 3934
imp 3906 3935
imp 3905 3936
all 3937
all 3938
all 3939
all 3940
all 3941
* 2781 127
s 3943
= 169 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 17
= 379 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
s 3815
* 3958 527
s 3959
= 7 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 5
= 534 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
imp 3973 1776
imp 3957 3974
imp 3942 3975
imp 1403 3976
imp 3901 3977
imp 1624 3978
imp 3855 3979
imp 3830 3980
imp 3814 3981
all 3982
all 3983
all 3984
all 3985
all 3986
all 3987
* 51 2793
s 3989
= 875 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 51
= 1817 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
* 1568 2793
s 4004
= 1455 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 1453
= 1817 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
* 168 1824
s 4019
= 1348 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 1346
= 3446 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 244 4036
imp 1588 4037
all 4038
* 578 3868
s 4040
= 680 4041
imp 4042 89
all 4043
imp 4044 89
v n26
* 1 4041
+ 4047 112
= 4046 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4045 4053
imp 4054 89
* 576 3868
s 4056
= 169 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 17
= 4046 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
imp 4070 1691
imp 4055 4071
imp 1631 4072
imp 1629 4073
all 4074
all 4075
all 4076
all 4077
all 4078
* 832 3868
s 4080
= 1455 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 1453
= 4046 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
= 1471 4057
imp 4095 89
all 4096
imp 4097 89
+ 4062 951
= 4046 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 1438
imp 4094 4107
imp 1705 4108
imp 1704 4109
all 4110
all 4111
all 4112
all 4113
all 4114
imp 4115 1778
imp 1403 4116
imp 4079 4117
imp 1624 4118
imp 4039 4119
imp 4018 4120
imp 4003 4121
all 4122
all 4123
all 4124
all 4125
all 4126
all 4127
all 4128
= 1824 1559
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 1557 4134
imp 4135 89
= 1824 1576
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 1574 4141
imp 4142 89
= 3665 1596
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 1594 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 244 4153
imp 1588 4154
all 4155
v n27
= 4157 1641
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 1638 4162
imp 4163 89
= 4157 1656
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 1654 4169
imp 4170 89
imp 4171 1691
imp 4164 4172
imp 1631 4173
imp 1629 4174
all 4175
all 4176
all 4177
all 4178
all 4179
= 4157 1713
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 1711 4185
imp 4186 89
= 4157 1725
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 1724 4192
imp 4193 89
imp 4194 1438
imp 4187 4195
imp 1705 4196
imp 1704 4197
all 4198
all 4199
all 4200
all 4201
all 4202
imp 4203 1778
imp 1403 4204
imp 4180 4205
imp 1624 4206
imp 4156 4207
imp 4143 4208
imp 4136 4209
all 4210
all 4211
all 4212
all 4213
all 4214
all 4215
all 4216
all 4217
spec 1794 1013 2189
spec 4218 1130 4219
spec 4129 782 4220
spec 3988 705 4221
spec 3799 534 4222
spec 3589 527 4223
spec 3365 379 4224
spec 3151 127 4225
spec 2942 17 4226
spec 2706 5 4227
mp 2479 4228 2189
mp 2464 4229 2189
mp 2447 4230 2189
mp 2422 4231 2189
mp 2407 4232 2189
mp 1624 4233 2189
mp 2334 4234 2189
mp 2293 4235 2189
mp 2278 4236 2189
refl 5
law 4238
subst 2261 5 2260 4237 4239
+ 2254 2696
= 4241 1
+ 127 127
+ 127 4243
+ 127 4244
+ 127 4245
+ 127 4246
+ 17 4247
+ 17 4248
+ 17 4249
+ 17 4250
= 1 2256
= 2256 1
+ 17 4244
+ 17 4254
+ 51 51
* 4255 4256
+ 379 379
+ 379 4258
+ 112 4259
+ 112 4260
* 4261 4256
= 4262 1
+ 17 17
+ 4264 4249
+ 112 112
+ 4266 1
+ 112 113
= 4267 4268
+ 127 5
+ 4270 1
+ 127 8
= 4271 4272
all 4273
spec 23 17 2189
spec 4274 17 4275
spec 4269 4249 4276
* 17 4256
* 4254 4256
+ 4278 4279
* 112 4256
* 4260 4256
+ 4281 4282
= 4283 1
+ 4264 4279
+ 4266 4282
= 4286 4267
= 4282 1
+ 4264 4247
spec 4269 4247 4276
* 4244 4256
+ 4278 4291
* 4259 4256
+ 4281 4293
= 4294 1
+ 4264 4291
+ 4266 4293
= 4297 4267
= 4293 1
+ 4243 4245
+ 4258 1
+ 379 775
= 4301 4302
+ 527 5
+ 4304 1
+ 527 8
= 4305 4306
all 4307
spec 23 127 2189
spec 4308 127 4309
spec 4303 4245 4310
* 127 4256
* 4243 4256
+ 4312 4313
* 379 4256
* 4258 4256
+ 4315 4316
= 4317 1
+ 4243 4313
+ 4258 4316
= 4320 4301
= 4316 1
+ 4243 4243
spec 4303 4243 4310
+ 4312 4312
+ 4315 4315
= 4326 1
+ 4243 4312
+ 4258 4315
= 4329 4301
= 4315 1
* 127 51
+ 4332 4332
* 379 51
+ 4334 4334
= 4335 1
+ 127 4332
+ 379 4334
= 4338 775
spec 53 127 2189
refl 4337
law 4341
subst 4339 4332 127 4340 4342
+ 1 4334
= 4335 4344
refl 4333
law 4346
subst 4345 4332 127 4340 4347
subst 4336 4337 4243 4343 4348
* 379 231
* 379 1
+ 4334 4351
= 4350 4352
* 527 8
* 527 5
* 527 1
+ 4355 4356
= 4354 4357
all 4358
spec 74 127 2189
spec 4359 51 4360
spec 4353 51 4361
subst 4331 4333 4243 4349 4362
refl 4328
law 4364
subst 4330 4312 4243 4363 4365
+ 1 4315
= 4326 4367
refl 4325
law 4369
subst 4368 4312 4243 4363 4370
subst 4327 4328 4323 4366 4371
* 4258 1
+ 4351 4351
= 4373 4374
* 4304 1
+ 4356 59
= 4376 4377
all 4378
spec 80 127 2189
spec 4379 127 4380
spec 4375 4256 4381
subst 4322 4325 4323 4372 4382
subst 4322 4323 4245 4324 4383
refl 4319
law 4385
subst 4321 4313 4245 4384 4386
+ 1 4316
= 4317 4388
refl 4314
law 4390
subst 4389 4312 4243 4363 4391
subst 4318 4319 4300 4387 4392
* 4259 1
+ 4351 4373
= 4394 4395
spec 4379 4243 4380
spec 4396 4256 4397
subst 4299 4314 4300 4393 4398
subst 4299 4300 4247 4311 4399
refl 4296
law 4401
subst 4298 4291 4247 4400 4402
+ 1 4293
= 4294 4404
= 4281 1
* 17 51
+ 4407 4407
* 112 51
+ 4409 4409
= 4410 1
+ 17 4407
+ 112 4409
= 4413 113
spec 53 17 2189
refl 4412
law 4416
subst 4414 4407 17 4415 4417
+ 1 4409
= 4410 4419
refl 4408
law 4421
subst 4420 4407 17 4415 4422
subst 4411 4412 4264 4418 4423
* 112 231
+ 4409 253
= 4425 4426
* 127 8
+ 1247 2246
= 4428 4429
all 4430
spec 74 17 2189
spec 4431 51 4432
spec 4427 51 4433
subst 4406 4408 4264 4424 4434
refl 4292
law 4436
subst 4405 4278 4264 4435 4437
subst 4295 4296 4289 4403 4438
* 4260 1
+ 253 4394
= 4440 4441
* 4270 1
+ 2246 59
= 4443 4444
all 4445
spec 80 17 2189
spec 4446 4244 4447
spec 4442 4256 4448
subst 4288 4292 4289 4439 4449
subst 4288 4289 4249 4290 4450
refl 4285
law 4452
subst 4287 4279 4249 4451 4453
+ 1 4282
= 4283 4455
refl 4280
law 4457
subst 4456 4278 4264 4435 4458
subst 4284 4285 4265 4454 4459
* 4261 1
+ 253 4440
= 4461 4462
spec 4446 4254 4447
spec 4463 4256 4464
subst 4263 4280 4265 4460 4465
subst 4263 4265 4251 4277 4466
* 4255 749
* 4261 749
= 4469 4461
= 1 4256
= 4256 1
+ 51 0
s 4473
= 4474 193
add0 51
law 4476
refl 4474
law 4478
subst 4475 4473 51 4477 4479
addS 51 0
law 4481
subst 4472 4474 749 4480 4482
refl 4256
law 4484
subst 4471 4256 749 4483 4485
refl 4468
law 4487
subst 4470 749 4256 4486 4488
* 1 749
= 2256 4490
= 2233 1
+ 4244 4264
+ 4259 4266
= 4494 1
+ 17 4243
+ 17 4496
+ 127 4497
+ 112 4258
+ 112 4499
+ 379 4500
= 4501 1
+ 127 4496
+ 17 4503
+ 379 4499
+ 112 4505
= 4506 113
+ 379 113
+ 112 775
= 4508 4509
+ 527 1
+ 5 4511
= 4306 4512
all 4513
spec 34 127 2189
spec 4514 17 4515
spec 4510 4243 4516
refl 4504
law 4518
subst 4507 4503 4254 4517 4519
spec 4510 4496 4516
subst 4502 4504 4255 4520 4521
+ 4243 4264
+ 127 4523
+ 4258 4266
+ 379 4525
= 4526 775
= 4525 1
+ 17 127
+ 17 4529
+ 127 4530
+ 112 379
+ 112 4532
+ 379 4533
= 4534 1
+ 127 4529
+ 17 4536
+ 379 4532
+ 112 4538
= 4539 113
spec 4510 127 4516
refl 4537
law 4542
subst 4540 4536 4496 4541 4543
spec 4510 4529 4516
subst 4535 4537 4497 4544 4545
+ 127 4264
+ 127 4547
+ 379 4266
+ 379 4549
= 4550 775
= 4549 1
+ 17 133
+ 379 112
+ 112 4554
= 4555 113
+ 1 379
= 775 4557
spec 15 127 2189
spec 4558 17 4559
refl 4553
law 4561
subst 4556 133 4529 4560 4562
spec 4510 17 4516
subst 4552 4553 4530 4563 4564
refl 4548
law 4566
subst 4551 4547 4530 4565 4567
spec 4303 4264 4310
subst 4528 4548 4531 4568 4569
subst 4528 4531 4497 4546 4570
refl 4524
law 4572
subst 4527 4523 4497 4571 4573
+ 4259 1
+ 379 4301
= 4575 4576
spec 4308 4243 4309
spec 4577 4264 4578
subst 4495 4524 4498 4574 4579
subst 4495 4498 4255 4522 4580
+ 4244 951
+ 4259 1453
= 4583 4575
= 1453 1
* 4256 17
* 4256 112
= 4587 1
+ 891 891
+ 993 993
= 4590 1
+ 17 891
+ 112 993
= 4593 113
spec 56 17 2189
refl 4592
law 4596
subst 4594 891 17 4595 4597
+ 1 993
= 4590 4599
refl 4589
law 4601
subst 4600 891 17 4595 4602
subst 4591 4592 4264 4598 4603
* 4256 1
+ 55 55
= 4605 4606
+ 51 5
* 4608 1
+ 55 59
= 4609 4610
all 4611
spec 80 51 2189
spec 4612 51 4613
spec 4607 17 4614
subst 4588 4589 4264 4604 4615
* 1 112
= 1453 4617
refl 951
law 4619
subst 4618 749 4256 4486 4620
subst 4585 4586 4264 4616 4621
refl 4582
law 4623
subst 4584 951 4264 4622 4624
+ 1 1453
= 2233 4626
= 2232 1
+ 51 4256
* 4629 127
* 4629 379
= 4631 1
* 4256 127
+ 876 4633
* 4256 379
+ 2026 4635
= 4636 1
+ 127 4633
+ 379 4635
= 4639 775
= 4635 1
+ 876 876
+ 2026 2026
= 4643 1
+ 127 876
+ 379 2026
= 4646 775
spec 56 127 2189
refl 4645
law 4649
subst 4647 876 127 4648 4650
+ 1 2026
= 4643 4652
refl 4642
law 4654
subst 4653 876 127 4648 4655
subst 4644 4645 4243 4651 4656
spec 4607 127 4614
subst 4641 4642 4243 4657 4658
refl 4638
law 4660
subst 4640 4633 4243 4659 4661
+ 1 4635
= 4636 4663
refl 4634
law 4665
subst 4664 876 127 4648 4666
subst 4637 4638 4244 4662 4667
* 4629 1
+ 55 4605
= 4669 4670
spec 4612 4256 4613
spec 4671 127 4672
subst 4632 4634 4244 4668 4673
* 1 379
= 2232 4675
= 1526 1
+ 4256 51
+ 4256 1
+ 51 231
= 4679 4680
+ 4608 1
+ 51 8
= 4682 4683
all 4684
spec 23 51 2189
spec 4685 51 4686
spec 4681 51 4687
s 4256
= 1 4678
= 4678 1
+ 4256 0
s 4692
= 4693 193
add0 4256
law 4695
refl 4693
law 4697
subst 4694 4692 4256 4696 4698
addS 4256 0
law 4700
subst 4691 4693 4689 4699 4701
refl 4678
law 4703
subst 4690 4678 4689 4702 4704
= 1526 193
refl 1526
law 4707
subst 4706 749 4256 4486 4708
subst 4677 4689 4678 4705 4709
subst 4677 4678 4629 4688 4710
refl 2225
law 4712
subst 4676 1526 4629 4711 4713
subst 4628 4630 4244 4674 4714
refl 2226
law 4716
subst 4627 2225 4244 4715 4717
subst 4492 4582 4493 4625 4718
subst 4492 4493 4255 4581 4719
refl 2251
law 4721
subst 4491 2226 4255 4720 4722
subst 4253 4468 4257 4489 4723
subst 4253 4257 4251 4467 4724
subst 4252 2251 4251 4725 4722
+ 17 4245
+ 17 4727
+ 17 4728
+ 17 4729
+ 4243 4730
+ 379 4259
+ 112 4732
+ 112 4733
+ 112 4734
+ 112 4735
+ 4258 4736
= 4737 1
+ 17 4246
+ 17 4739
+ 17 4740
+ 17 4741
+ 127 4742
+ 379 4732
+ 112 4744
+ 112 4745
+ 112 4746
+ 112 4747
+ 379 4748
= 4749 1
+ 127 4741
+ 17 4751
+ 379 4747
+ 112 4753
= 4754 113
= 4753 1
+ 127 4740
+ 17 4757
+ 379 4746
+ 112 4759
= 4760 113
= 4759 1
+ 127 4739
+ 17 4763
+ 379 4745
+ 112 4765
= 4766 113
spec 4510 4246 4516
refl 4764
law 4769
subst 4767 4763 4248 4768 4770
spec 4510 4739 4516
subst 4762 4764 4249 4771 4772
refl 4758
law 4774
subst 4761 4757 4249 4773 4775
spec 4510 4740 4516
subst 4756 4758 4250 4776 4777
refl 4752
law 4779
subst 4755 4751 4250 4778 4780
spec 4510 4741 4516
subst 4750 4752 4251 4781 4782
+ 127 4730
+ 127 4784
+ 379 4736
+ 379 4786
= 4787 775
= 4786 1
+ 127 4729
+ 17 4790
+ 379 4735
+ 112 4792
= 4793 113
= 4792 1
+ 127 4728
+ 17 4796
+ 379 4734
+ 112 4798
= 4799 113
= 4798 1
+ 127 4727
+ 17 4802
+ 379 4733
+ 112 4804
= 4805 113
spec 4510 4245 4516
refl 4803
law 4808
subst 4806 4802 4739 4807 4809
spec 4510 4727 4516
subst 4801 4803 4740 4810 4811
refl 4797
law 4813
subst 4800 4796 4740 4812 4814
spec 4510 4728 4516
subst 4795 4797 4741 4815 4816
refl 4791
law 4818
subst 4794 4790 4741 4817 4819
spec 4510 4729 4516
subst 4789 4791 4742 4820 4821
refl 4785
law 4823
subst 4788 4784 4742 4822 4824
spec 4303 4730 4310
subst 4738 4785 4743 4825 4826
subst 4738 4743 4251 4783 4827
+ 4243 2260
+ 4258 2696
= 4830 4301
= 2696 1
+ 17 4264
+ 17 4833
+ 4245 4834
+ 112 4266
+ 112 4836
+ 4732 4837
= 4838 1
+ 17 4255
+ 17 4840
+ 127 4841
+ 112 4261
+ 112 4843
+ 379 4844
= 4845 1
+ 127 4840
+ 17 4847
+ 379 4843
+ 112 4849
= 4850 113
= 4849 1
+ 127 4255
+ 17 4853
+ 379 4261
+ 112 4855
= 4856 113
= 4855 1
+ 127 4254
+ 17 4859
+ 379 4260
+ 112 4861
= 4862 113
spec 4510 4244 4516
refl 4860
law 4865
subst 4863 4859 4727 4864 4866
spec 4510 4254 4516
subst 4858 4860 4728 4867 4868
refl 4854
law 4870
subst 4857 4853 4728 4869 4871
spec 4510 4255 4516
subst 4852 4854 4729 4872 4873
refl 4848
law 4875
subst 4851 4847 4729 4874 4876
spec 4510 4840 4516
subst 4846 4848 4730 4877 4878
+ 4244 4834
+ 127 4880
+ 4259 4837
+ 379 4882
= 4883 775
= 4882 1
+ 17 4497
+ 17 4886
+ 127 4887
+ 112 4500
+ 112 4889
+ 379 4890
= 4891 1
+ 127 4886
+ 17 4893
+ 379 4889
+ 112 4895
= 4896 113
= 4895 1
+ 17 4498
+ 112 4501
= 4900 113
refl 4899
law 4902
subst 4901 4498 4255 4522 4903
spec 4510 4497 4516
subst 4898 4899 4840 4904 4905
refl 4894
law 4907
subst 4897 4893 4840 4906 4908
spec 4510 4886 4516
subst 4892 4894 4841 4909 4910
+ 4243 4834
+ 127 4912
+ 4258 4837
+ 379 4914
= 4915 775
= 4914 1
+ 17 4530
+ 17 4918
+ 127 4919
+ 112 4533
+ 112 4921
+ 379 4922
= 4923 1
+ 127 4918
+ 17 4925
+ 379 4921
+ 112 4927
= 4928 113
= 4927 1
+ 17 4531
+ 112 4534
= 4932 113
refl 4931
law 4934
subst 4933 4531 4497 4546 4935
spec 4510 4530 4516
subst 4930 4931 4886 4936 4937
refl 4926
law 4939
subst 4929 4925 4886 4938 4940
spec 4510 4918 4516
subst 4924 4926 4887 4941 4942
+ 127 4834
+ 127 4944
+ 379 4837
+ 379 4946
= 4947 775
= 4946 1
+ 127 4833
+ 17 4950
+ 379 4836
+ 112 4952
= 4953 113
= 4952 1
+ 17 4547
+ 112 4549
= 4957 113
refl 4956
law 4959
subst 4958 4547 4530 4565 4960
spec 4510 4264 4516
subst 4955 4956 4918 4961 4962
refl 4951
law 4964
subst 4954 4950 4918 4963 4965
spec 4510 4833 4516
subst 4949 4951 4919 4966 4967
refl 4945
law 4969
subst 4948 4944 4919 4968 4970
spec 4303 4834 4310
subst 4917 4945 4920 4971 4972
subst 4917 4920 4887 4943 4973
refl 4913
law 4975
subst 4916 4912 4887 4974 4976
spec 4577 4834 4578
subst 4885 4913 4888 4977 4978
subst 4885 4888 4841 4911 4979
refl 4881
law 4981
subst 4884 4880 4841 4980 4982
+ 4732 1
+ 379 4575
= 4984 4985
spec 4308 4244 4309
spec 4986 4834 4987
subst 4839 4881 4842 4983 4988
subst 4839 4842 4730 4879 4989
+ 4245 2259
+ 4732 2695
= 4992 4984
= 2695 1
+ 51 4629
* 4995 17
* 4995 112
= 4997 1
* 4629 17
+ 891 4999
* 4629 112
+ 993 5001
= 5002 1
+ 17 4999
+ 112 5001
= 5005 113
= 5001 1
+ 891 4586
+ 993 4587
= 5009 1
+ 17 4586
+ 112 4587
= 5012 113
refl 5011
law 5014
subst 5013 4586 4264 4616 5015
+ 1 4587
= 5009 5017
refl 5008
law 5019
subst 5018 891 17 4595 5020
subst 5010 5011 4833 5016 5021
spec 4671 17 4672
subst 5007 5008 4833 5022 5023
refl 5004
law 5025
subst 5006 4999 4833 5024 5026
+ 1 5001
= 5002 5028
refl 5000
law 5030
subst 5029 891 17 4595 5031
subst 5003 5004 4834 5027 5032
* 4995 1
+ 55 4669
= 5034 5035
spec 4612 4629 4613
spec 5036 17 5037
subst 4998 5000 4834 5033 5038
= 2695 4617
= 1527 1
+ 4629 51
= 5042 1
+ 51 4678
= 5044 231
refl 5044
law 5046
subst 5045 4678 4629 4688 5047
+ 4629 1
+ 51 4679
= 5049 5050
spec 4685 4256 4686
spec 5051 51 5052
subst 5043 5044 4995 5048 5053
s 4629
= 1 5042
+ 4629 0
s 5057
= 5058 193
add0 4629
law 5060
refl 5058
law 5062
subst 5059 5057 4629 5061 5063
addS 4629 0
law 5065
subst 5043 5058 5055 5064 5066
refl 5042
law 5068
subst 5056 5042 5055 5067 5069
= 1527 193
refl 1527
law 5072
subst 5071 1526 4629 4711 5073
subst 5041 5055 5042 5070 5074
subst 5041 5042 4995 5054 5075
refl 2259
law 5077
subst 5040 1527 4995 5076 5078
subst 4994 4996 4834 5039 5079
refl 4991
law 5081
subst 4993 2259 4834 5080 5082
+ 1 2695
= 2696 5084
= 2694 1
* 4256 4243
* 4256 4258
= 5088 1
* 51 4243
+ 5090 5090
* 51 4258
+ 5092 5092
= 5093 1
+ 4243 5090
+ 4258 5092
= 5096 4301
= 5092 1
* 51 775
+ 2026 55
= 5099 5100
* 51 8
+ 760 55
= 5102 5103
all 5104
spec 74 51 2189
spec 5105 127 5106
spec 5101 127 5107
subst 5098 4642 4243 4657 5108
refl 5095
law 5110
subst 5097 5090 4243 5109 5111
+ 1 5092
= 5093 5113
refl 5091
law 5115
subst 5114 5090 4243 5109 5116
subst 5094 5095 4323 5112 5117
spec 4607 4243 4614
subst 5089 5091 4323 5118 5119
subst 5089 4323 4245 4324 5120
* 4256 1904
* 4256 2254
= 5123 4605
= 2254 1
= 2254 4675
refl 1904
law 5127
subst 5126 749 4256 4486 5128
subst 5125 4633 4243 4659 5129
refl 5122
law 5131
subst 5124 1904 4243 5130 5132
* 1 2254
= 2694 5134
refl 2258
law 5136
subst 5135 749 4256 4486 5137
subst 5086 5122 5087 5133 5138
subst 5086 5087 4245 5121 5139
refl 2260
law 5141
subst 5085 2258 4245 5140 5142
subst 4832 4991 4835 5083 5143
subst 4832 4835 4730 4990 5144
refl 4829
law 5146
subst 4831 2260 4730 5145 5147
+ 1 2696
= 4241 5149
+ 1904 2260
refl 5151
law 5152
subst 5150 1904 4243 5130 5153
subst 4242 4829 4731 5148 5154
subst 4242 4731 4251 4828 5155
subst 4242 4251 2251 4726 5156
subst 2257 2260 5 4240 5157
+ 2254 17
s 5159
+ 5160 1
* 2263 1013
s 5162
= 5161 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 5159
= 1020 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
= 1906 5163
imp 5177 89
all 5178
imp 5179 89
+ 5168 1904
= 1020 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
* 2678 1020
s 5189
= 2449 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 2254
= 1632 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
= 7 5190
imp 5204 89
all 5205
imp 5206 89
+ 5195 5
= 1632 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 2252
imp 5203 5216
* 2914 1632
s 5218
= 169 5219
imp 5220 89
all 5221
imp 5222 89
* 1 5219
+ 5224 17
= 1639 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5223 5230
imp 5231 89
= 7 5219
imp 5233 89
all 5234
imp 5235 89
+ 5224 5
= 1639 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 104
imp 5232 5245
all 5246
* 298 1639
s 5248
= 169 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 17
= 1800 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
= 7 5249
imp 5263 89
all 5264
imp 5265 89
+ 5254 5
= 1800 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5266 5272
imp 5273 89
imp 5274 104
imp 5262 5275
all 5276
all 5277
= 1807 477
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 475 5283
imp 5284 89
= 1807 632
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 631 5290
imp 5291 89
imp 5292 104
imp 5285 5293
all 5294
all 5295
all 5296
spec 645 1013 2189
spec 5297 1130 5298
spec 5278 1883 5299
spec 5247 1453 5300
spec 5217 2253 5301
mp 5188 5302 2189
+ 2262 1
= 5304 1130
imp 5305 89
all 5306
imp 5307 89
+ 2498 1
= 5309 1013
imp 5310 89
all 5311
imp 5312 89
= 7 2500
imp 5314 89
all 5315
imp 5316 89
+ 2505 5
= 1632 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
= 680 2680
imp 5326 89
all 5327
imp 5328 89
+ 2685 112
= 789 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
+ 5 112
s 5338
+ 5339 1
= 5340 5190
imp 5341 89
all 5342
imp 5343 89
+ 5195 5338
= 1632 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5337 5352
imp 2621 5353
imp 2550 5354
imp 5325 5355
imp 5313 5356
+ 2725 1
= 5358 1020
imp 5359 89
all 5360
imp 5361 89
= 7 2727
imp 5363 89
all 5364
imp 5365 89
+ 2732 5
= 1639 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
= 169 2916
imp 5375 89
all 5376
imp 5377 89
+ 2921 17
= 1130 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
= 1102 5219
imp 5387 89
all 5388
imp 5389 89
+ 5224 1100
= 1639 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5386 5398
imp 2857 5399
imp 2780 5400
imp 5374 5401
imp 5362 5402
all 5403
+ 2958 1
= 5405 1632
imp 5406 89
all 5407
imp 5408 89
= 7 2960
imp 5410 89
all 5411
imp 5412 89
+ 2965 5
= 1800 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
= 1013 1000
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 998 5426
imp 5427 89
= 1807 1052
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 1050 5433
imp 5434 89
= 1807 1067
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 1065 5440
imp 5441 89
imp 5435 5442
imp 3046 5443
imp 3031 5444
imp 3016 5445
imp 3015 5446
all 5447
all 5448
all 5449
all 5450
all 5451
* 3125 112
s 5453
= 169 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 17
= 1013 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
* 3125 1639
s 5468
= 1102 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 1100
= 1800 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5467 5482
imp 5452 5483
imp 5428 5484
imp 5421 5485
imp 5409 5486
all 5487
all 5488
+ 3167 1
= 5490 1639
imp 5491 89
all 5492
imp 5493 89
= 7 3169
imp 5495 89
all 5496
imp 5497 89
+ 3174 5
= 1807 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 3225 1850
imp 3224 5507
all 5508
all 5509
all 5510
all 5511
all 5512
* 3338 112
s 5514
= 169 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 17
= 127 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
* 3338 1800
s 5529
= 1102 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 1100
= 1807 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
imp 5528 5543
imp 5513 5544
imp 1007 5545
imp 5506 5546
imp 5494 5547
all 5548
all 5549
all 5550
imp 3470 1075
imp 3455 5552
imp 1012 5553
imp 1011 5554
all 5555
all 5556
all 5557
all 5558
all 5559
= 1102 2296
imp 5561 89
all 5562
imp 5563 89
+ 2302 1100
= 2301 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 1099 5572
imp 5560 5573
imp 1007 5574
imp 3237 5575
imp 2625 5576
all 5577
all 5578
all 5579
all 5580
spec 5581 1584 2189
spec 5551 705 5582
spec 5489 534 5583
spec 5404 5 5584
spec 5357 1904 5585
mp 5308 5586 2189
mp 2464 5587 2189
mp 2422 5588 2189
mp 2407 5589 2189
mp 2278 5590 2189
mp 5176 5303 5591
subst 2252 2253 2251 5158 5592
= 1 1904
= 4633 1
= 4642 1
= 4645 128
spec 56 112 2189
refl 4593
law 5599
subst 5597 993 112 5598 5600
+ 1 876
= 4642 5602
refl 4590
law 5604
subst 5603 993 112 5598 5605
subst 5596 4593 4266 5601 5606
spec 4607 112 4614
subst 5595 4590 4266 5607 5608
* 1 127
= 1904 5610
refl 1453
law 5612
subst 5611 749 4256 4486 5613
subst 2252 4587 4266 5609 5614
subst 5594 1453 4266 5615 5613
= 4312 1
= 4333 1
= 4337 128
spec 53 112 2189
refl 4413
law 5621
subst 5619 4409 112 5620 5622
+ 1 4332
= 4333 5624
refl 4410
law 5626
subst 5625 4409 112 5620 5627
subst 5618 4413 4266 5623 5628
* 127 231
+ 4332 2246
= 5630 5631
* 379 8
* 379 5
+ 5634 4351
= 5633 5635
all 5636
spec 74 112 2189
spec 5637 51 5638
spec 5632 51 5639
subst 5617 4410 4266 5629 5640
= 2249 2246
* 112 749
refl 5643
law 5644
subst 5642 749 4256 4486 5645
subst 2250 4281 4266 5641 5646
subst 2250 4266 1453 5616 5647
subst 2250 1453 2251 5593 5648
subst 2248 749 193 2189 5649
mp 2230 2245 5650
mp 2227 2189 5651
intro 5652
gen 5653
mp 2202 2224 5654
intro 5655
dne 5656
intro 5657
intro 5658
intro 5659
intro 5660
intro 5661
intro 5662
intro 5663
intro 5664
intro 5665
intro 5666
intro 5667
intro 5668
gen 5669
gen 5670
gen 5671
gen 5672
gen 5673
gen 5674
gen 5675
gen 5676
gen 5677
gen 5678
gen 5679
gen 5680
mp 2182 2199 5681
intro 5682
* 1883 534
s 5684
= 7 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 5
= 705 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 89
all 5699
* 168 705
s 5701
= 7 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 5
= 782 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
= 789 333
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 322 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
all 5728
spec 350 527 2189
spec 5729 379 5730
spec 5718 1366 5731
* 749 1453
+ 5733 2259
= 5 5734
* 1453 51
+ 1 5736
* 1904 51
+ 1 5738
+ 2258 2695
= 5739 5740
+ 1453 2259
= 1 5
= 680 2111
imp 5744 89
all 5745
imp 5746 89
+ 2116 112
= 527 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
* 2262 705
s 5756
= 169 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 17
= 782 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
= 7 2280
imp 5771 89
all 5772
imp 5773 89
+ 2285 5
= 534 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
+ 1904 1528
= 5 5783
imp 5782 5784
imp 5770 5785
* 2498 782
s 5787
= 169 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 17
= 789 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
= 7 2664
imp 5802 89
all 5803
imp 5804 89
+ 2669 5
= 705 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
+ 2254 1528
= 5 5814
imp 5813 5815
imp 5801 5816
all 5817
+ 782 1
= 5819 782
imp 5820 89
all 5821
imp 5822 89
= 8 789
imp 5824 89
all 5825
imp 5826 89
* 1497 789
s 5828
= 169 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 17
= 1130 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
* 298 705
s 5843
= 7 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 5
= 782 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
+ 2495 1528
= 5 5858
imp 5857 5859
imp 5842 5860
all 5861
all 5862
imp 5827 5863
= 1455 2834
imp 5865 89
all 5866
imp 5867 89
+ 2839 1453
= 1800 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
* 576 1639
s 5877
= 1471 5878
imp 5879 89
all 5880
imp 5881 89
* 1 5878
+ 5883 951
= 1800 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
imp 5891 2100
imp 5876 5892
imp 2045 5893
imp 2044 5894
all 5895
all 5896
all 5897
all 5898
all 5899
= 680 2819
imp 5901 89
all 5902
imp 5903 89
+ 2824 112
= 1800 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
= 169 5878
imp 5913 89
all 5914
imp 5915 89
+ 5883 17
= 1800 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 2016
imp 5912 5925
imp 1964 5926
imp 1963 5927
all 5928
all 5929
all 5930
all 5931
all 5932
* 168 1013
s 5934
= 1348 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 1346
= 1020 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 244 5951
imp 1925 5952
all 5953
* 1883 789
s 5955
= 1906 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 1904
= 1130 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
= 875 2767
imp 5970 89
all 5971
imp 5972 89
+ 2772 51
= 1130 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
* 2262 1130
s 5982
= 1348 5983
imp 5984 89
all 5985
imp 5986 89
* 1 5983
+ 5988 1346
= 1013 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5987 5994
imp 5995 89
imp 2426 1944
all 5997
imp 1991 2398
imp 1976 5999
imp 2340 6000
imp 2339 6001
all 6002
all 6003
all 6004
all 6005
all 6006
imp 2069 1691
imp 2057 6008
imp 2294 6009
imp 1799 6010
all 6011
all 6012
all 6013
all 6014
all 6015
= 8 1130
imp 6017 89
all 6018
imp 6019 89
* 1497 1130
s 6021
= 169 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 17
= 1013 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
* 298 782
s 6036
= 7 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 5
= 789 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 1530
imp 6035 6051
all 6052
all 6053
imp 6020 6054
all 6055
imp 6016 6056
imp 1624 6057
imp 6007 6058
imp 2422 6059
imp 5998 6060
imp 5996 6061
imp 1903 6062
* 2498 1013
s 6064
= 1348 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 1346
= 1020 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 2517 2445
all 6079
imp 2367 2612
imp 2355 6081
imp 2556 6082
imp 2555 6083
all 6084
all 6085
all 6086
all 6087
all 6088
= 705 898
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 896 6094
imp 6095 89
= 1020 918
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 916 6101
imp 6102 89
= 1020 933
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 931 6108
imp 6109 89
imp 6103 6110
imp 2325 6111
imp 2310 6112
imp 2626 6113
imp 2625 6114
all 6115
all 6116
all 6117
all 6118
all 6119
= 8 1013
imp 6121 89
all 6122
imp 6123 89
* 1497 1013
s 6125
= 169 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 17
= 1020 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
= 1130 1518
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 1516 6144
imp 6145 89
imp 6146 1530
imp 6139 6147
all 6148
all 6149
imp 6124 6150
all 6151
imp 6120 6152
imp 6096 6153
imp 6089 6154
imp 2550 6155
imp 6080 6156
imp 6078 6157
imp 2479 6158
all 6159
* 2725 1020
s 6161
= 1348 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 1346
= 1632 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 2744 2536
all 6176
imp 2587 2848
imp 2572 6178
imp 2786 6179
imp 2785 6180
all 6181
all 6182
all 6183
all 6184
all 6185
imp 2653 941
imp 2641 6187
imp 2862 6188
imp 2861 6189
all 6190
all 6191
all 6192
all 6193
all 6194
= 8 1020
imp 6196 89
all 6197
imp 6198 89
* 1497 1020
s 6200
= 169 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 17
= 1632 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
imp 6214 1531
all 6215
all 6216
imp 6199 6217
all 6218
imp 6195 6219
imp 905 6220
imp 6186 6221
imp 2780 6222
imp 6177 6223
imp 6175 6224
imp 2494 6225
all 6226
all 6227
* 2958 1632
s 6229
= 1348 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 1346
= 1639 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 2977 2763
all 6244
= 1013 1396
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 1395 6250
imp 6251 89
= 1807 1415
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 1414 6257
imp 6258 89
= 1807 1430
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 1428 6264
imp 6265 89
imp 6259 6266
imp 2817 6267
imp 2802 6268
imp 3016 6269
imp 3015 6270
all 6271
all 6272
all 6273
all 6274
all 6275
imp 2889 941
imp 2877 6277
imp 3073 6278
imp 3072 6279
all 6280
all 6281
all 6282
all 6283
all 6284
= 8 1632
imp 6286 89
all 6287
imp 6288 89
= 1639 1505
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 1503 6294
imp 6295 89
imp 6296 1531
all 6297
all 6298
imp 6289 6299
all 6300
imp 6285 6301
imp 905 6302
imp 6276 6303
imp 6252 6304
imp 6245 6305
imp 6243 6306
imp 2721 6307
all 6308
all 6309
all 6310
* 3167 1639
s 6312
= 1348 6313
imp 6314 89
all 6315
imp 6316 89
* 1 6313
+ 6318 1346
= 1800 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6317 6324
imp 6325 89
imp 3186 2996
all 6327
imp 3046 1438
imp 3031 6329
imp 3225 6330
imp 3224 6331
all 6332
all 6333
all 6334
all 6335
all 6336
imp 3100 941
imp 3088 6338
imp 3271 6339
imp 3270 6340
all 6341
all 6342
all 6343
all 6344
all 6345
= 8 1639
imp 6347 89
all 6348
imp 6349 89
imp 6350 1534
all 6351
imp 6346 6352
imp 905 6353
imp 6337 6354
imp 1403 6355
imp 6328 6356
imp 6326 6357
imp 2957 6358
all 6359
all 6360
all 6361
all 6362
* 1350 1800
s 6364
= 1348 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 1346
= 1807 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
imp 1370 3205
all 6379
imp 1848 1438
imp 1833 6381
imp 1410 6382
imp 1408 6383
all 6384
all 6385
all 6386
all 6387
all 6388
imp 3298 941
imp 3286 6390
imp 1452 6391
imp 1451 6392
all 6393
all 6394
all 6395
all 6396
all 6397
imp 6398 1536
imp 905 6399
imp 6389 6400
imp 1403 6401
imp 6380 6402
imp 6378 6403
imp 3166 6404
all 6405
all 6406
all 6407
all 6408
all 6409
= 2301 1338
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 1336 6415
imp 6416 89
= 2301 1358
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 1356 6422
imp 6423 89
= 2793 1378
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 1376 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 244 6434
imp 1370 6435
all 6436
= 3446 1022
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 1019 6442
imp 6443 89
= 3446 1037
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 1035 6449
imp 6450 89
imp 6451 1438
imp 6444 6452
imp 1410 6453
imp 1408 6454
all 6455
all 6456
all 6457
all 6458
all 6459
= 3446 1463
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 1461 6465
imp 6466 89
= 3446 1476
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 1475 6472
imp 6473 89
imp 6474 941
imp 6467 6475
imp 1452 6476
imp 1451 6477
all 6478
all 6479
all 6480
all 6481
all 6482
imp 6483 1536
imp 905 6484
imp 6460 6485
imp 1403 6486
imp 6437 6487
imp 6424 6488
imp 6417 6489
all 6490
all 6491
all 6492
all 6493
all 6494
all 6495
spec 1550 789 2189
spec 6496 782 6497
spec 6410 705 6498
spec 6363 534 6499
spec 6311 527 6500
spec 6228 379 6501
spec 6160 127 6502
spec 6063 112 6503
mp 5981 6504 2189
mp 5969 6505 2189
mp 5954 6506 2189
mp 1958 6507 2189
mp 5933 6508 2189
mp 2040 6509 2189
mp 5900 6510 2189
spec 5864 705 6511
spec 92 705 2189
mp 5823 6512 6513
spec 5818 1 6514
spec 5786 17 6515
mp 5698 6516 2189
mp 5755 6517 2189
refl 1
law 6519
subst 5743 1 5742 6518 6520
+ 1904 2695
+ 6522 5738
= 6523 1
+ 17 4837
+ 17 6525
+ 17 6526
+ 17 6527
= 1 5740
= 5740 1
+ 4837 4834
+ 4245 4837
= 6532 1
+ 17 4836
+ 17 6534
+ 17 6535
+ 17 6536
+ 112 6537
+ 112 4244
+ 112 6539
+ 112 6540
+ 112 6541
+ 127 6542
= 6543 1
+ 112 6536
+ 17 6545
+ 127 6541
+ 112 6547
= 6548 113
= 6547 1
+ 112 6535
+ 17 6551
+ 127 6540
+ 112 6553
= 6554 113
= 6553 1
+ 112 6534
+ 17 6557
+ 127 6539
+ 112 6559
= 6560 113
+ 127 113
+ 112 128
= 6562 6563
+ 379 8
+ 5 775
= 6565 6566
all 6567
spec 34 112 2189
spec 6568 17 6569
spec 6564 4836 6570
refl 6558
law 6572
subst 6561 6557 6525 6571 6573
spec 6564 6534 6570
subst 6556 6558 6526 6574 6575
refl 6552
law 6577
subst 6555 6551 6526 6576 6578
spec 6564 6535 6570
subst 6550 6552 6527 6579 6580
refl 6546
law 6582
subst 6549 6545 6527 6581 6583
spec 6564 6536 6570
subst 6544 6546 6528 6584 6585
+ 4836 4834
+ 112 6587
+ 4244 4837
+ 127 6589
= 6590 128
= 6589 1
+ 17 4266
+ 17 6593
+ 17 6594
+ 17 6595
+ 112 6596
+ 112 4243
+ 112 6598
+ 112 6599
+ 112 6600
+ 127 6601
= 6602 1
+ 112 6595
+ 17 6604
+ 127 6600
+ 112 6606
= 6607 113
= 6606 1
+ 112 6594
+ 17 6610
+ 127 6599
+ 112 6612
= 6613 113
= 6612 1
+ 112 6593
+ 17 6616
+ 127 6598
+ 112 6618
= 6619 113
spec 6564 4266 6570
refl 6617
law 6622
subst 6620 6616 6534 6621 6623
spec 6564 6593 6570
subst 6615 6617 6535 6624 6625
refl 6611
law 6627
subst 6614 6610 6535 6626 6628
spec 6564 6594 6570
subst 6609 6611 6536 6629 6630
refl 6605
law 6632
subst 6608 6604 6536 6631 6633
spec 6564 6595 6570
subst 6603 6605 6537 6634 6635
+ 4266 4834
+ 112 6637
+ 4243 4837
+ 127 6639
= 6640 128
= 6639 1
+ 17 112
+ 17 6643
+ 17 6644
+ 17 6645
+ 112 6646
+ 112 127
+ 112 6648
+ 112 6649
+ 112 6650
+ 127 6651
= 6652 1
+ 112 6645
+ 17 6654
+ 127 6650
+ 112 6656
= 6657 113
= 6656 1
+ 112 6644
+ 17 6660
+ 127 6649
+ 112 6662
= 6663 113
= 6662 1
+ 112 6643
+ 17 6666
+ 127 6648
+ 112 6668
= 6669 113
spec 6564 112 6570
refl 6667
law 6672
subst 6670 6666 6593 6671 6673
spec 6564 6643 6570
subst 6665 6667 6594 6674 6675
refl 6661
law 6677
subst 6664 6660 6594 6676 6678
spec 6564 6644 6570
subst 6659 6661 6595 6679 6680
refl 6655
law 6682
subst 6658 6654 6595 6681 6683
spec 6564 6645 6570
subst 6653 6655 6596 6684 6685
+ 112 4834
+ 112 6687
+ 127 4837
+ 127 6689
= 6690 128
= 6689 1
+ 112 4833
+ 17 6693
+ 127 4836
+ 112 6695
= 6696 113
= 6695 1
+ 112 4264
+ 17 6699
+ 127 4266
+ 112 6701
= 6702 113
= 6701 1
+ 112 17
+ 17 6705
+ 112 780
= 6707 113
+ 1 127
= 128 6709
spec 15 112 2189
spec 6710 17 6711
refl 6706
law 6713
subst 6708 6705 6643 6712 6714
spec 6564 17 6570
subst 6704 6706 6644 6715 6716
refl 6700
law 6718
subst 6703 6699 6644 6717 6719
spec 6564 4264 6570
subst 6698 6700 6645 6720 6721
refl 6694
law 6723
subst 6697 6693 6645 6722 6724
spec 6564 4833 6570
subst 6692 6694 6646 6725 6726
refl 6688
law 6728
subst 6691 6687 6646 6727 6729
+ 4243 1
+ 127 128
= 6731 6732
+ 490 1
= 6734 6565
all 6735
spec 23 112 2189
spec 6736 112 6737
spec 6733 4834 6738
subst 6642 6688 6647 6730 6739
subst 6642 6647 6596 6686 6740
refl 6638
law 6742
subst 6641 6637 6596 6741 6743
+ 4244 1
+ 127 6731
= 6745 6746
spec 6736 4266 6737
spec 6747 4834 6748
subst 6592 6638 6597 6744 6749
subst 6592 6597 6537 6636 6750
refl 6588
law 6752
subst 6591 6587 6537 6751 6753
+ 4245 1
+ 127 6745
= 6755 6756
spec 6736 4836 6737
spec 6757 4834 6758
subst 6533 6588 6538 6754 6759
subst 6533 6538 6528 6586 6760
+ 4837 2259
+ 4245 2695
= 6763 6755
refl 6762
law 6765
subst 6764 2259 4834 5080 6766
= 5740 5084
= 2258 1
* 4256 4266
= 5087 1
+ 4266 4266
spec 6733 4266 6738
* 51 4266
+ 6774 6774
= 5091 1
+ 4266 6774
= 5095 6731
= 5090 1
* 51 128
+ 876 55
= 6780 6781
spec 5105 112 5106
spec 6782 112 6783
subst 6779 4590 4266 5607 6784
refl 6777
law 6786
subst 6778 6774 4266 6785 6787
+ 1 5090
= 5091 6789
refl 6775
law 6791
subst 6790 6774 4266 6785 6792
subst 6776 6777 6772 6788 6793
spec 4607 4266 4614
subst 6771 6775 6772 6794 6795
subst 6771 6772 4837 6773 6796
* 4256 1453
= 5122 4605
refl 6798
law 6800
subst 6799 1453 4266 5615 6801
* 1 1904
= 2258 6803
refl 5733
law 6805
subst 6804 749 4256 4486 6806
subst 6769 6798 6770 6802 6807
subst 6769 6770 4837 6797 6808
refl 5734
law 6810
subst 6768 5733 4837 6809 6811
subst 6530 6762 6531 6767 6812
subst 6530 6531 6528 6761 6813
subst 6529 5734 6528 6814 6811
+ 6596 4266
+ 6601 4243
= 6817 1
+ 6595 4266
+ 17 6819
+ 6600 4243
+ 112 6821
= 6822 113
= 6821 1
+ 6594 4266
+ 17 6825
+ 6599 4243
+ 112 6827
= 6828 113
= 6827 1
+ 6593 4266
+ 17 6831
+ 6598 4243
+ 112 6833
= 6834 113
= 6833 1
+ 17 6772
+ 112 4323
= 6838 113
refl 6837
law 6840
subst 6839 6772 4837 6773 6841
+ 6598 1
+ 112 6731
= 6843 6844
spec 4274 4266 4275
spec 6845 4266 6846
subst 6836 6837 6525 6842 6847
refl 6832
law 6849
subst 6835 6831 6525 6848 6850
+ 6599 1
+ 112 6843
= 6852 6853
spec 4274 6593 4275
spec 6854 4266 6855
subst 6830 6832 6526 6851 6856
refl 6826
law 6858
subst 6829 6825 6526 6857 6859
+ 6600 1
+ 112 6852
= 6861 6862
spec 4274 6594 4275
spec 6863 4266 6864
subst 6824 6826 6527 6860 6865
refl 6820
law 6867
subst 6823 6819 6527 6866 6868
+ 6601 1
+ 112 6861
= 6870 6871
spec 4274 6595 4275
spec 6872 4266 6873
subst 6818 6820 6528 6869 6874
+ 6596 5736
+ 6601 5738
= 6877 6870
= 5738 1
* 4266 51
* 4243 51
= 6881 1
* 4243 1
+ 2246 2246
= 6883 6884
* 490 1
+ 4351 59
= 6886 6887
all 6888
spec 80 112 2189
spec 6889 112 6890
spec 6885 51 6891
subst 6882 4410 4266 5629 6892
= 5738 52
refl 5736
law 6895
subst 6894 1453 4266 5615 6896
subst 6879 6880 4266 6893 6897
refl 6876
law 6899
subst 6878 5736 4266 6898 6900
= 6523 5739
= 6522 1
+ 4266 2259
+ 4243 2695
= 6905 6731
refl 6904
law 6907
subst 6906 2259 4834 5080 6908
= 6522 5084
refl 5742
law 6911
subst 6910 1453 4266 5615 6912
subst 6903 6904 6637 6909 6913
subst 6903 6637 6596 6741 6914
+ 5742 5736
refl 6916
law 6917
subst 6902 5742 6596 6915 6918
subst 6524 6876 6816 6901 6919
subst 6524 6816 6528 6875 6920
subst 6524 6528 5734 6815 6921
subst 5741 5742 1 6521 6922
+ 5 5738
s 6924
+ 6925 1
= 6926 2127
imp 6927 89
all 6928
imp 6929 89
+ 2132 6924
= 705 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
= 169 2127
imp 6939 89
all 6940
imp 6941 89
+ 2132 17
= 705 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
= 680 2265
imp 6951 89
all 6952
imp 6953 89
+ 2270 112
= 782 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
= 7 2265
imp 6963 89
all 6964
imp 6965 89
+ 2270 5
= 782 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6966 6972
imp 6973 89
imp 6974 1254
imp 6962 6975
= 169 2680
imp 6977 89
all 6978
imp 6979 89
+ 2685 17
= 789 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 2693 104
imp 6988 6989
all 6990
* 298 789
s 6992
= 169 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 17
= 1130 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 7 6993
imp 7007 89
all 7008
imp 7009 89
+ 6998 5
= 1130 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7018 104
imp 7006 7019
all 7020
all 7021
= 1013 477
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 475 7027
imp 7028 89
= 1013 632
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 631 7034
imp 7035 89
imp 7036 104
imp 7029 7037
all 7038
all 7039
all 7040
spec 645 534 2189
spec 7041 527 7042
spec 7022 1568 7043
spec 6991 5 7044
spec 6976 5737 7045
mp 6950 7046 2189
+ 1567 0
= 7048 1567
+ 1584 1
= 7050 1584
imp 7051 89
all 7052
imp 7053 89
+ 1409 1
= 7055 1409
imp 7056 89
all 7057
imp 7058 89
+ 1584 0
= 7060 1584
= 2449 5983
imp 7062 89
all 7063
imp 7064 89
+ 5988 2254
= 1013 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
= 7 5757
imp 7074 89
all 7075
imp 7076 89
+ 5762 5
= 782 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
* 2254 51
+ 5 7086
s 7087
+ 7088 1
= 7089 2265
imp 7090 89
all 7091
imp 7092 89
+ 2270 7087
= 782 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7085 7101
imp 1903 7102
imp 7073 7103
imp 7061 7104
imp 7059 7105
+ 1404 1
= 7107 1404
imp 7108 89
all 7109
imp 7110 89
+ 1409 0
= 7112 1409
= 2497 6065
imp 7114 89
all 7115
imp 7116 89
+ 6070 2495
= 1020 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
= 169 2466
imp 7126 89
all 7127
imp 7128 89
+ 2471 17
= 1020 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
= 7 5788
imp 7138 89
all 7139
imp 7140 89
+ 5793 5
= 789 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
* 2495 17
+ 5 7150
s 7151
+ 7152 1
= 7153 2680
imp 7154 89
all 7155
imp 7156 89
+ 2685 7151
= 789 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7157 7163
imp 7164 89
imp 7149 7165
imp 7137 7166
imp 7125 7167
imp 7113 7168
imp 7111 7169
all 7170
+ 1630 1
= 7172 1630
imp 7173 89
all 7174
imp 7175 89
+ 1404 0
= 7177 1404
= 680 6162
imp 7179 89
all 7180
imp 7181 89
+ 6167 112
= 1632 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7182 7188
imp 7189 89
= 169 2481
imp 7191 89
all 7192
imp 7193 89
+ 2486 17
= 1632 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7194 7200
imp 7201 89
* 2725 789
s 7203
= 7 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 5
= 1130 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
= 831 2916
imp 7218 89
all 7219
imp 7220 89
+ 2921 829
= 1130 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7221 7227
imp 7228 89
imp 7217 7229
imp 7202 7230
imp 7190 7231
imp 7178 7232
imp 7176 7233
all 7234
all 7235
+ 1625 1
= 7237 1625
imp 7238 89
all 7239
imp 7240 89
+ 1630 112
= 7242 1630
= 680 6230
imp 7244 89
all 7245
imp 7246 89
+ 6235 112
= 1639 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
* 2958 1130
s 7256
= 7 7257
imp 7258 89
all 7259
imp 7260 89
* 1 7257
+ 7262 5
= 1013 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7261 7268
imp 7269 89
= 831 3127
imp 7271 89
all 7272
imp 7273 89
+ 3132 829
= 1013 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7270 7282
imp 1663 7283
imp 7255 7284
imp 7243 7285
imp 7241 7286
all 7287
all 7288
all 7289
spec 5932 1567 2189
spec 7290 0 7291
spec 7236 1453 7292
spec 7171 51 7293
spec 7106 1 7294
spec 92 1567 2189
mp 7054 7295 7296
= 7060 1
+ 51 705
= 1 1584
= 1584 1
+ 705 51
+ 1 782
= 5819 7303
spec 15 705 2189
spec 7304 51 7305
+ 782 51
= 1 7307
= 7307 1
+ 705 0
s 7310
+ 782 0
s 7312
= 7313 193
add0 705
law 7315
refl 7311
law 7317
subst 7314 7310 705 7316 7318
addS 705 0
law 7320
subst 7309 7311 1567 7319 7321
refl 7302
law 7323
subst 7308 7302 1567 7322 7324
subst 7301 7302 7299 7306 7325
refl 1567
law 7327
subst 7300 1567 7299 7326 7328
+ 7299 0
add0 7299
law 7331
+ 1 0
= 7060 7333
refl 7048
law 7335
subst 7334 1567 7299 7326 7336
subst 7298 7330 7299 7332 7337
subst 7298 7299 1567 7329 7338
mp 7049 7297 7339
mp 5969 7340 2189
mp 5981 7341 2189
mp 5698 7342 2189
mp 6938 7047 7343
subst 1254 5737 5734 6923 7344
mp 5735 2189 7345
intro 7346
gen 7347
mp 5700 5732 7348
intro 7349
dne 7350
intro 7351
intro 7352
intro 7353
intro 7354
intro 7355
intro 7356
intro 7357
intro 7358
intro 7359
gen 7360
gen 7361
gen 7362
gen 7363
gen 7364
gen 7365
gen 7366
gen 7367
gen 7368
gen 7369
mp 1795 5683 7370
intro 7371
= 7 534
imp 7373 89
all 7374
imp 7375 89
s 1497
* 7377 534
s 7378
= 169 7379
imp 7380 89
all 7381
imp 7382 89
* 1 7379
+ 7384 17
= 705 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7383 7390
imp 7391 89
* 1497 379
s 7393
= 7 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 5
= 527 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
imp 7407 1530
imp 7392 7408
all 7409
all 7410
imp 7376 7411
imp 1535 7412
all 7413
= 2 527
imp 7415 89
all 7416
imp 7417 89
= 169 2496
imp 7419 89
all 7420
imp 7421 89
* 1 2496
+ 7423 17
= 534 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
= 7 877
imp 7432 89
all 7433
imp 7434 89
+ 882 5
= 379 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
+ 951 1528
= 5 7444
imp 7443 7445
imp 7431 7446
all 7447
all 7448
imp 7418 7449
ind 1535
+ 1453 1774
= 1 7452
* 51 951
+ 0 7454
* 51 1453
+ 0 7456
s 7457
+ 7458 1
= 7459 2496
imp 7460 89
all 7461
imp 7462 89
+ 7423 7457
= 534 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
= 680 2723
imp 7472 89
all 7473
imp 7474 89
* 1 2723
+ 7476 112
= 705 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
= 7 2723
imp 7485 89
all 7486
imp 7487 89
+ 7476 5
= 705 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
imp 7496 1254
imp 7484 7497
* 749 705
s 7499
= 169 7500
imp 7501 89
all 7502
imp 7503 89
* 1 7500
+ 7505 17
= 782 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7504 7511
imp 7512 89
= 7 7500
imp 7514 89
all 7515
imp 7516 89
+ 7505 5
= 782 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 104
imp 7513 7526
all 7527
= 169 6037
imp 7529 89
all 7530
imp 7531 89
+ 6042 17
= 789 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 6050 104
imp 7540 7541
all 7542
all 7543
= 1130 477
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 475 7549
imp 7550 89
= 1130 632
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 631 7556
imp 7557 89
imp 7558 104
imp 7551 7559
all 7560
all 7561
all 7562
spec 645 527 2189
spec 7563 379 7564
spec 7544 51 7565
spec 7528 5 7566
spec 7498 7455 7567
mp 7431 7568 2189
+ 0 1366
= 7570 1366
= 2 1567
imp 7572 89
all 7573
imp 7574 89
= 2 1584
imp 7576 89
all 7577
imp 7578 89
+ 0 1567
= 7580 1567
= 7 1332
imp 7582 89
all 7583
imp 7584 89
+ 1337 5
= 705 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
* 51 1904
+ 5 7594
s 7595
+ 7596 1
= 7597 2723
imp 7598 89
all 7599
imp 7600 89
+ 7476 7595
= 705 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7601 7607
imp 7608 89
imp 7593 7609
imp 5969 7610
imp 5981 7611
imp 7581 7612
imp 7579 7613
= 2 1409
imp 7615 89
all 7616
imp 7617 89
+ 0 1584
= 7619 1584
= 169 5983
imp 7621 89
all 7622
imp 7623 89
+ 5988 17
= 1013 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
= 7 2409
imp 7633 89
all 7634
imp 7635 89
+ 2414 5
= 782 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
+ 5 891
s 7645
+ 7646 1
= 7647 7500
imp 7648 89
all 7649
imp 7650 89
+ 7505 7645
= 782 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7651 7657
imp 7658 89
imp 7644 7659
imp 7632 7660
imp 1903 7661
imp 7620 7662
imp 7618 7663
all 7664
= 2 1404
imp 7666 89
all 7667
imp 7668 89
+ 0 1409
= 7670 1409
= 680 2466
imp 7672 89
all 7673
imp 7674 89
+ 2471 112
= 1020 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7675 7681
imp 7682 89
= 169 6065
imp 7684 89
all 7685
imp 7686 89
+ 6070 17
= 1020 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7687 7693
imp 7694 89
= 7 1553
imp 7696 89
all 7697
imp 7698 89
+ 1558 5
= 789 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
* 749 782
s 7708
= 831 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 829
= 789 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
imp 7707 7722
imp 7695 7723
imp 7683 7724
imp 7671 7725
imp 7669 7726
all 7727
all 7728
= 2 1630
imp 7730 89
all 7731
imp 7732 89
+ 0 112
= 7734 1404
= 680 2481
imp 7736 89
all 7737
imp 7738 89
+ 2486 112
= 1632 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
* 576 1020
s 7748
= 169 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 17
= 1632 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
= 7 2767
imp 7763 89
all 7764
imp 7765 89
+ 2772 5
= 1130 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
* 749 789
s 7775
= 831 7776
imp 7777 89
all 7778
imp 7779 89
* 1 7776
+ 7781 829
= 1130 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7780 7787
imp 7788 89
imp 7774 7789
imp 7762 7790
imp 7747 7791
imp 7735 7792
imp 7733 7793
all 7794
all 7795
all 7796
spec 1699 0 2189
spec 7797 1366 7798
spec 7729 51 7799
spec 7665 951 7800
spec 7614 0 7801
spec 97 1366 2189
mp 7575 7802 7803
= 7580 1
+ 51 534
= 1 1567
= 1567 1
+ 534 51
+ 705 1
+ 1 705
= 7810 7811
spec 15 534 2189
spec 7812 51 7813
= 1 7302
= 7302 1
+ 534 0
s 7817
= 7311 193
add0 534
law 7820
refl 7818
law 7822
subst 7819 7817 534 7821 7823
addS 534 0
law 7825
subst 7816 7818 1366 7824 7826
refl 7809
law 7828
subst 7815 7809 1366 7827 7829
subst 7808 7809 7806 7814 7830
refl 1366
law 7832
subst 7807 1366 7806 7831 7833
+ 0 7806
spec 3 7806 2189
= 7580 2
refl 7570
law 7838
subst 7837 1366 7806 7831 7839
subst 7805 7835 7806 7836 7840
subst 7805 7806 1366 7834 7841
mp 7571 7804 7842
mp 1566 7843 2189
mp 1583 7844 2189
mp 1624 7845 2189
mp 7471 7569 7846
subst 2261 5 7455 7847 4239
= 7457 1529
= 169 2027
imp 7850 89
all 7851
imp 7852 89
+ 2032 17
= 527 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
= 7 2027
imp 7862 89
all 7863
imp 7864 89
+ 2032 5
= 527 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 104
imp 7861 7874
= 169 1611
imp 7876 89
all 7877
imp 7878 89
+ 1616 17
= 534 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
= 7 1611
imp 7888 89
all 7889
imp 7890 89
+ 1616 5
= 534 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 104
imp 7887 7900
all 7901
* 298 534
s 7903
= 169 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 17
= 705 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
= 7 7904
imp 7918 89
all 7919
imp 7920 89
+ 7909 5
= 705 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 7929 104
imp 7917 7930
all 7931
all 7932
= 782 477
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 475 7938
imp 7939 89
= 782 632
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 631 7945
imp 7946 89
imp 7947 104
imp 7940 7948
all 7949
all 7950
all 7951
spec 645 127 2189
spec 7952 112 7953
spec 7933 0 7954
spec 7902 1 7955
spec 7875 0 7956
mp 7443 7957 2189
mp 1403 7958 2189
subst 5743 1 0 7959 6520
= 7457 1
* 1527 0
+ 951 7962
+ 1453 7962
= 1 7964
= 7964 1
+ 4264 0
add0 4264
law 7968
+ 4264 7962
+ 4266 7962
= 7971 4267
= 7962 1
* 4995 0
mul0 4995
law 7975
* 1 0
= 7962 7977
refl 7962
law 7979
subst 7978 1527 4995 5076 7980
subst 7973 7974 0 7976 7981
refl 7970
law 7983
subst 7972 7962 0 7982 7984
+ 1 7962
= 7964 7986
refl 7963
law 7988
subst 7987 951 4264 4622 7989
subst 7966 7970 7967 7985 7990
subst 7966 7967 4264 7969 7991
subst 7965 7963 4264 7992 7989
+ 0 4264
spec 3 4264 2189
= 7457 2
= 7456 1
* 51 4264
= 6774 1
* 51 113
+ 993 55
= 8000 8001
spec 5105 17 5106
spec 8002 17 8003
subst 7999 4589 4264 4604 8004
= 7456 55
refl 7454
law 8007
subst 8006 951 4264 4622 8008
subst 7997 7998 4264 8005 8009
refl 7455
law 8011
subst 7996 7454 4264 8010 8012
subst 7961 7994 4264 7995 8013
subst 7961 4264 7963 7993 8014
subst 7849 0 1 7960 8015
subst 7453 7455 5 7848 8016
intro 8017
intro 8018
gen 8019
gen 8020
intro 8021
mp 7450 7451 8022
= 113 782
imp 8024 89
all 8025
= 680 782
imp 8027 89
all 8028
imp 8029 89
= 113 298
imp 8031 89
all 8032
imp 8033 89
= 128 576
imp 8035 89
all 8036
imp 8037 89
= 577 5
imp 8039 89
all 8040
imp 8041 89
imp 8042 650
imp 8038 8043
= 775 17
imp 8045 89
all 8046
imp 8047 89
= 775 5
imp 8049 89
all 8050
imp 8051 89
imp 108 8052
imp 8048 8053
all 8054
spec 125 17 2189
spec 8055 168 8056
spec 8044 705 8057
spec 102 17 2189
mp 8034 8058 8059
mp 8030 8060 2189
+ 1904 1774
= 17 8062
= 1348 1457
imp 8064 89
all 8065
imp 8066 89
+ 1462 1346
= 1020 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
all 8076
= 231 576
imp 8078 89
all 8079
imp 8080 89
= 577 1409
imp 8082 89
all 8083
imp 8084 89
spec 5997 298 2189
+ 789 1
= 8087 1409
imp 8088 89
all 8089
imp 8090 89
= 577 789
imp 8092 89
all 8093
imp 8094 89
+ 1130 1
= 8096 5
imp 8097 89
all 8098
imp 8099 89
= 988 5
imp 8101 89
all 8102
imp 8103 89
imp 8100 8104
imp 1451 8105
+ 1349 1
= 8107 17
imp 8108 89
all 8109
imp 8110 89
= 8107 5
imp 8112 89
all 8113
imp 8114 89
imp 108 8115
imp 8111 8116
all 8117
spec 125 298 2189
spec 8118 782 8119
spec 8106 1584 8120
mp 8095 8121 2189
spec 102 782 2189
mp 8091 8122 8123
mp 8085 8086 8124
spec 235 112 2189
mp 8081 8125 8126
+ 2254 2259
= 112 8128
* 298 1020
s 8130
= 1348 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 1346
= 1632 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
imp 8144 89
all 8145
= 25 1404
imp 8147 89
all 8148
imp 8149 89
spec 6079 5 2189
= 8096 1404
imp 8152 89
all 8153
imp 8154 89
= 25 1130
imp 8156 89
all 8157
imp 8158 89
= 113 1013
imp 8160 89
all 8161
imp 8162 89
+ 1013 1
= 8164 5
imp 8165 89
all 8166
imp 8167 89
imp 8168 121
imp 8163 8169
= 128 17
imp 8171 89
all 8172
imp 8173 89
imp 108 650
imp 8174 8175
all 8176
spec 125 5 2189
spec 8177 789 8178
spec 8170 1409 8179
+ 5 127
+ 379 17
= 1 8182
spec 4558 5 4559
refl 4270
law 8185
subst 8183 4270 8181 8184 8186
= 8181 8181
+ 17 379
= 25 8189
imp 8190 89
spec 8191 127 2189
refl 8181
law 8193
mp 8188 8192 8194
intro 8195
subst 121 8181 4270 8187 8196
subst 121 4270 789 2189 8197
mp 8159 8180 8198
spec 102 789 2189
mp 8155 8199 8200
mp 8150 8151 8201
= 0 5
imp 8203 89
= 2 17
imp 8205 89
all 8206
imp 8207 89
imp 2212 244
imp 97 8209
spec 210 0 2189
spec 8210 5 8211
spec 97 5 2189
mp 8208 8212 8213
= 988 379
imp 8215 89
all 8216
imp 8217 89
spec 181 127 2189
= 8096 379
imp 8220 89
all 8221
imp 8222 89
= 8107 1013
imp 8224 89
all 8225
imp 8226 89
imp 8168 8115
imp 8227 8228
+ 1366 1
= 8230 17
imp 8231 89
all 8232
imp 8233 89
= 8230 5
imp 8235 89
all 8236
imp 8237 89
imp 108 8238
imp 8234 8239
all 8240
spec 125 576 2189
spec 8241 789 8242
spec 8229 127 8243
mp 1451 8244 2189
= 8 527
imp 8246 89
all 8247
imp 8248 89
= 4305 527
imp 8250 89
all 8251
imp 8252 89
subst 2261 5 0 2189 4239
+ 127 0
+ 8255 0
= 8256 127
+ 379 0
+ 8258 1
= 8259 379
imp 8260 89
spec 8261 0 2189
+ 8258 0
= 8263 1
add0 127
law 8265
= 8263 7333
refl 8256
law 8268
subst 8267 8255 127 8266 8269
subst 8264 8255 127 8266 8270
mp 8257 8262 8271
intro 8272
subst 8253 0 5 8254 8273
subst 8249 4270 789 2189 8274
mp 8223 8245 8275
mp 8218 8219 8276
intro 8277
refl 0
law 8279
subst 191 0 5 2189 8280
mp 1267 8278 8281
intro 8282
mp 8204 8214 8283
mp 240 8202 8284
+ 2495 2695
= 127 8286
s 1366
* 8288 1130
s 8289
= 7 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 5
= 1013 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
imp 8303 89
all 8304
= 7 5935
imp 8306 89
all 8307
imp 8308 89
+ 5940 5
= 1020 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8309 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
= 1632 333
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 322 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
all 8330
spec 350 789 2189
spec 8331 782 8332
spec 8320 578 8333
* 1527 127
+ 2722 8335
= 379 8336
* 1567 789
s 8338
= 7 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 5
= 1130 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
imp 8352 89
all 8353
= 7 1590
imp 8355 89
all 8356
imp 8357 89
+ 1595 5
= 1013 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
= 1020 333
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 322 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
all 8379
spec 350 782 2189
spec 8380 705 8381
spec 8369 527 8382
* 1527 379
+ 7499 8384
= 527 8385
* 1527 527
+ 7708 8387
= 1 8388
* 1453 951
+ 5 8390
= 1 534
* 1904 1453
+ 17 8393
s 8394
+ 8395 1
* 1757 1013
s 8397
= 8396 8398
imp 8399 89
all 8400
imp 8401 89
* 1 8398
+ 8403 8394
= 1020 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8402 8409
imp 8410 89
= 8230 8398
imp 8412 89
all 8413
imp 8414 89
+ 8403 534
= 1020 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8415 8421
imp 8422 89
+ 1567 1
* 2125 1020
s 8425
= 8424 8426
imp 8427 89
all 8428
imp 8429 89
* 1 8426
+ 8431 705
= 1632 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8430 8437
imp 8438 89
= 7 8426
imp 8440 89
all 8441
imp 8442 89
+ 8431 5
= 1632 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8443 8449
imp 8450 89
= 534 1
imp 8451 8452
imp 8439 8453
* 2263 1632
s 8455
= 169 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 17
= 1639 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
= 7 8456
imp 8470 89
all 8471
imp 8472 89
+ 8461 5
= 1639 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8480 89
imp 8481 104
imp 8469 8482
all 8483
spec 5278 8288 5299
spec 8484 527 8485
spec 8454 8391 8486
mp 8423 8487 2189
* 1568 1013
s 8489
= 169 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 17
= 1020 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 1455 2819
imp 8504 89
all 8505
imp 8506 89
+ 2824 1453
= 1800 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
* 1568 1639
s 8516
= 1906 8517
imp 8518 89
all 8519
imp 8520 89
* 1 8517
+ 8522 1904
= 1800 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8521 8528
imp 8529 89
+ 1366 127
= 8531 1625
= 8424 1959
imp 8533 89
all 8534
imp 8535 89
= 7050 2335
imp 8537 89
all 8538
imp 8539 89
+ 1567 379
= 8541 1959
* 1883 1800
s 8543
= 2449 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 2254
= 1807 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
* 1349 1800
s 8558
= 1906 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 1904
= 1807 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
* 1883 1020
s 8573
= 7 8574
imp 8575 89
all 8576
imp 8577 89
* 1 8574
+ 8579 5
= 1632 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8578 8585
imp 8586 89
* 2254 1904
+ 5 8588
s 8589
+ 8590 1
= 8591 8426
imp 8592 89
all 8593
imp 8594 89
+ 8431 8589
= 1632 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
imp 8587 8603
imp 8572 8604
imp 8557 8605
imp 8542 8606
imp 8540 8607
= 7055 2551
imp 8609 89
all 8610
imp 8611 89
+ 1584 527
= 8613 2335
* 2262 1807
s 8615
= 2497 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 2495
= 2301 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
* 1366 1807
s 8630
= 169 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 17
= 2301 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
* 2262 1632
s 8645
= 7 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 5
= 1639 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
= 7153 8456
imp 8660 89
all 8661
imp 8662 89
+ 8461 7151
= 1639 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
imp 8659 8671
imp 8644 8672
imp 8629 8673
imp 8614 8674
imp 8612 8675
all 8676
= 7107 2781
imp 8678 89
all 8679
imp 8680 89
+ 1409 534
= 8682 2551
* 2498 2301
s 8684
= 680 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 112
= 2563 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
* 1567 2301
s 8699
= 169 8700
imp 8701 89
all 8702
imp 8703 89
* 1 8700
+ 8705 17
= 2563 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8704 8711
imp 8712 89
* 2498 1639
s 8714
= 7 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 5
= 1800 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
* 2678 1639
s 8729
= 831 8730
imp 8731 89
all 8732
imp 8733 89
* 1 8730
+ 8735 829
= 1800 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8734 8741
imp 8742 89
imp 8728 8743
imp 8713 8744
imp 8698 8745
imp 8683 8746
imp 8681 8747
all 8748
all 8749
= 7172 3011
imp 8751 89
all 8752
imp 8753 89
+ 1404 112
= 8755 2781
* 2725 2563
s 8757
= 680 8758
imp 8759 89
all 8760
imp 8761 89
* 1 8758
+ 8763 112
= 2793 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8762 8769
imp 8770 89
* 2725 1800
s 8772
= 7 8773
imp 8774 89
all 8775
imp 8776 89
* 1 8773
+ 8778 5
= 1807 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8777 8784
imp 8785 89
* 2914 1800
s 8787
= 831 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 829
= 1807 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
imp 8786 8801
imp 2817 8802
imp 8771 8803
imp 8756 8804
imp 8754 8805
all 8806
all 8807
all 8808
imp 3046 3250
imp 3031 8810
imp 3225 8811
imp 3224 8812
all 8813
all 8814
all 8815
all 8816
spec 8817 1366 2189
spec 8809 127 8818
spec 8750 1453 8819
spec 8677 951 8820
spec 8608 5 8821
+ 1632 1
= 8823 1959
imp 8824 89
all 8825
imp 8826 89
= 8424 1632
imp 8828 89
all 8829
imp 8830 89
= 7050 1639
imp 8832 89
all 8833
imp 8834 89
+ 1639 1
= 8836 5
imp 8837 89
all 8838
imp 8839 89
= 7050 5
imp 8841 89
all 8842
imp 8843 89
imp 8840 8844
imp 8835 8845
= 7055 17
imp 8847 89
all 8848
imp 8849 89
= 7055 5
imp 8851 89
all 8852
imp 8853 89
imp 108 8854
imp 8850 8855
all 8856
spec 125 1366 2189
spec 8857 1020 8858
spec 8846 1625 8859
mp 8831 8860 2189
spec 102 1020 2189
mp 8827 8861 8862
mp 8536 8822 8863
= 8541 193
+ 534 127
= 1 1632
+ 705 379
= 1 8868
refl 8866
law 8870
subst 8869 8866 1020 2189 8871
refl 1020
law 8873
subst 8867 1020 8866 8872 8874
= 8541 1
+ 127 534
+ 51 8877
s 8866
s 8868
= 1 8880
= 8880 1
+ 8877 51
+ 379 705
+ 8884 51
= 8885 1
+ 127 7806
+ 379 231
+ 51 775
= 8888 8889
spec 4514 51 4515
spec 8890 534 8891
+ 127 7809
+ 379 7302
= 8894 775
refl 8893
law 8896
subst 8895 7809 7806 7814 8897
+ 8884 1
+ 379 7810
= 8899 8900
spec 4308 534 4309
spec 8901 51 8902
subst 8886 8893 8887 8898 8903
subst 8886 8887 8878 8892 8904
s 8877
= 1 8885
+ 8877 0
s 8908
+ 8884 0
s 8910
= 8911 193
add0 8877
law 8913
refl 8909
law 8915
subst 8912 8908 8877 8914 8916
addS 8877 0
law 8918
subst 8886 8909 8906 8917 8919
refl 8883
law 8921
subst 8907 8883 8906 8920 8922
= 8880 193
spec 7812 127 7813
refl 8879
law 8926
subst 8924 8866 8877 8925 8927
subst 8882 8906 8883 8923 8928
subst 8882 8883 8878 8905 8929
subst 8881 8879 8878 8930 8927
+ 7806 127
+ 7299 379
= 8933 1
+ 51 8866
+ 51 8868
= 8936 231
refl 8935
law 8938
subst 8937 8866 8877 8925 8939
+ 7299 1
+ 51 7810
= 8941 8942
spec 4685 534 4686
spec 8943 127 8944
subst 8934 8935 8878 8940 8945
= 8541 4557
refl 8531
law 8948
subst 8947 1366 7806 7831 8949
subst 8876 8932 8878 8946 8950
subst 8876 8878 8879 8931 8951
subst 8865 8866 1020 8875 8952
mp 8532 8864 8953
mp 8530 8954 2189
mp 8515 8955 2189
mp 8503 8956 2189
mp 8411 8488 8957
refl 527
law 8959
subst 8392 527 8391 8958 8960
+ 7708 1528
= 8394 8962
+ 1 363
= 1 527
+ 5 1237
s 8966
+ 8967 1
* 1568 789
s 8969
= 8968 8970
imp 8971 89
all 8972
imp 8973 89
* 1 8970
+ 8975 8966
= 1130 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8974 8981
imp 8982 89
= 8107 8970
imp 8984 89
all 8985
imp 8986 89
+ 8975 527
= 1130 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
= 8230 1908
imp 8996 89
all 8997
imp 8998 89
+ 1913 534
= 1013 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
= 7 1908
imp 9008 89
all 9009
imp 9010 89
+ 1913 5
= 1013 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
= 527 1
imp 9019 9020
imp 9007 9021
= 169 2451
imp 9023 89
all 9024
imp 9025 89
+ 2456 17
= 1020 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
= 7 2451
imp 9035 89
all 9036
imp 9037 89
+ 2456 5
= 1020 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
imp 9046 104
imp 9034 9047
all 9048
= 169 8131
imp 9050 89
all 9051
imp 9052 89
+ 8136 17
= 1632 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
= 7 8131
imp 9062 89
all 9063
imp 9064 89
+ 8136 5
= 1632 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9065 9071
imp 9072 89
imp 9073 104
imp 9061 9074
all 9075
all 9076
= 1639 477
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 475 9082
imp 9083 89
= 1639 632
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 631 9089
imp 9090 89
imp 9091 104
imp 9084 9092
all 9093
all 9094
all 9095
spec 645 789 2189
spec 9096 782 9097
spec 9077 1366 9098
spec 9049 379 9099
spec 9022 8964 9100
mp 8995 9101 2189
= 8866 1020
= 8868 1632
* 1584 1130
s 9105
= 7 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 5
= 1013 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
* 379 127
+ 5 9120
s 9121
+ 9122 1
= 9123 1908
imp 9124 89
all 9125
imp 9126 89
+ 1913 9121
= 1013 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9119 9135
imp 8572 9136
imp 8557 9137
imp 9104 9138
imp 8835 9139
= 7055 1800
imp 9141 89
all 9142
imp 9143 89
+ 782 527
= 9145 1639
= 1471 8631
imp 9147 89
all 9148
imp 9149 89
+ 8636 951
= 2301 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
* 1409 1013
s 9159
= 7 9160
imp 9161 89
all 9162
imp 9163 89
* 1 9160
+ 9165 5
= 1020 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9164 9171
imp 9172 89
* 527 17
+ 5 9174
s 9175
+ 9176 1
= 9177 2451
imp 9178 89
all 9179
imp 9180 89
+ 2456 9175
= 1020 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9173 9189
imp 9158 9190
imp 8629 9191
imp 9146 9192
imp 9144 9193
all 9194
= 7107 1807
imp 9196 89
all 9197
imp 9198 89
+ 789 534
= 9200 1800
= 1455 8685
imp 9202 89
all 9203
imp 9204 89
+ 8690 1453
= 2563 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9205 9211
imp 9212 89
= 1471 8700
imp 9214 89
all 9215
imp 9216 89
+ 8705 951
= 2563 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
* 1404 1020
s 9226
= 7 9227
imp 9228 89
all 9229
imp 9230 89
* 1 9227
+ 9232 5
= 1632 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9231 9238
imp 9239 89
= 831 2500
imp 9241 89
all 9242
imp 9243 89
+ 2505 829
= 1632 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9240 9252
imp 9225 9253
imp 9213 9254
imp 9201 9255
imp 9199 9256
all 9257
all 9258
= 7172 2301
imp 9260 89
all 9261
imp 9262 89
+ 1130 112
= 9264 1807
= 1455 8758
imp 9266 89
all 9267
imp 9268 89
+ 8763 1453
= 2793 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 9269 9275
imp 9276 89
* 1630 1632
s 9278
= 7 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 5
= 1639 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
= 831 2727
imp 9293 89
all 9294
imp 9295 89
+ 2732 829
= 1639 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9296 9302
imp 9303 89
imp 9292 9304
imp 2889 9305
imp 9277 9306
imp 9265 9307
imp 9263 9308
all 9309
all 9310
all 9311
imp 3100 2848
imp 3088 9313
imp 3271 9314
imp 3270 9315
all 9316
all 9317
all 9318
all 9319
spec 9320 534 2189
spec 9312 127 9321
spec 9259 112 9322
spec 9195 17 9323
spec 9140 1 9324
mp 8831 9325 2189
mp 9103 9326 2189
mp 8530 9327 2189
mp 8515 9328 2189
mp 8352 9329 2189
mp 8983 9102 9330
refl 379
law 9332
subst 8965 379 8964 9331 9333
+ 1 8393
* 1527 8966
+ 7708 9336
= 9335 9337
+ 7499 1528
= 680 8574
imp 9340 89
all 9341
imp 9342 89
+ 8579 112
= 1632 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9343 9349
imp 9350 89
= 17 8962
imp 9119 9352
imp 9351 9353
= 169 8646
imp 9355 89
all 9356
imp 9357 89
+ 8651 17
= 1639 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9358 9364
imp 9365 89
+ 7775 1528
= 5 9367
imp 9173 9368
imp 9366 9369
all 9370
= 7810 1632
imp 9372 89
all 9373
imp 9374 89
= 7810 1567
imp 9376 89
all 9377
imp 9378 89
= 5819 1584
imp 9380 89
all 9381
imp 9382 89
= 5819 5
imp 9384 89
all 9385
imp 9386 89
imp 8844 9387
imp 9383 9388
= 8087 17
imp 9390 89
all 9391
imp 9392 89
= 8087 5
imp 9394 89
all 9395
imp 9396 89
imp 108 9397
imp 9393 9398
all 9399
spec 125 534 2189
spec 9400 1366 9401
spec 9389 1020 9402
spec 102 534 2189
mp 9379 9403 9404
mp 8831 9405 2189
mp 9375 2189 9406
spec 9371 5 9407
spec 9354 1 9408
mp 8503 9409 2189
mp 8352 9410 2189
subst 2261 5 9339 9411 4239
+ 7708 1774
+ 9413 8393
= 9414 1
* 17 112
+ 705 705
+ 9416 9417
+ 9416 9418
+ 9416 9419
+ 9416 9420
+ 1 9421
+ 1 9422
+ 1 9423
+ 1 9424
* 1527 8964
+ 7499 9426
= 1 9337
= 9337 1
+ 9416 9416
+ 9416 9430
+ 9416 9431
+ 1 9432
+ 1 9433
+ 1 9434
+ 1 9435
+ 9417 9436
+ 782 782
* 112 127
+ 9439 9439
+ 9439 9440
+ 9439 9441
+ 5 9442
+ 5 9443
+ 5 9444
+ 5 9445
+ 9438 9446
= 9447 1
+ 9416 705
+ 9416 9449
+ 9416 9450
+ 9416 9451
+ 1 9452
+ 1 9453
+ 1 9454
+ 1 9455
+ 705 9456
+ 9439 782
+ 9439 9458
+ 9439 9459
+ 9439 9460
+ 5 9461
+ 5 9462
+ 5 9463
+ 5 9464
+ 782 9465
= 9466 1
+ 705 9455
+ 1 9468
+ 782 9464
+ 5 9470
= 9471 8
= 9470 1
+ 705 9454
+ 1 9474
+ 782 9463
+ 5 9476
= 9477 8
= 9476 1
+ 705 9453
+ 1 9480
+ 782 9462
+ 5 9482
= 9483 8
= 9482 1
+ 705 9452
+ 1 9486
+ 782 9461
+ 5 9488
= 9489 8
= 9488 1
+ 705 9451
+ 9416 9492
+ 782 9460
+ 9439 9494
+ 9439 1
= 9495 9496
= 9494 1
+ 705 9450
+ 9416 9499
+ 782 9459
+ 9439 9501
= 9502 9496
= 9501 1
+ 705 9449
+ 9416 9505
+ 782 9458
+ 9439 9507
= 9508 9496
+ 782 9496
+ 9439 5819
= 9510 9511
+ 789 8
+ 5 8087
= 9513 9514
all 9515
spec 34 705 2189
spec 9516 9416 9517
spec 9512 705 9518
refl 9506
law 9520
subst 9509 9505 9418 9519 9521
spec 9512 9449 9518
subst 9504 9506 9419 9522 9523
refl 9500
law 9525
subst 9503 9499 9419 9524 9526
spec 9512 9450 9518
subst 9498 9500 9420 9527 9528
refl 9493
law 9530
subst 9497 9492 9420 9529 9531
spec 9512 9451 9518
subst 9491 9493 9421 9532 9533
refl 9487
law 9535
subst 9490 9486 9421 9534 9536
+ 782 8
+ 5 5819
= 9538 9539
spec 9516 1 9517
spec 9540 9452 9541
subst 9485 9487 9422 9537 9542
refl 9481
law 9544
subst 9484 9480 9422 9543 9545
spec 9540 9453 9541
subst 9479 9481 9423 9546 9547
refl 9475
law 9549
subst 9478 9474 9423 9548 9550
spec 9540 9454 9541
subst 9473 9475 9424 9551 9552
refl 9469
law 9554
subst 9472 9468 9424 9553 9555
spec 9540 9455 9541
subst 9467 9469 9425 9556 9557
+ 705 9436
+ 705 9559
+ 782 9446
+ 782 9561
= 9562 5819
= 9561 1
+ 705 9435
+ 1 9565
+ 782 9445
+ 5 9567
= 9568 8
= 9567 1
+ 705 9434
+ 1 9571
+ 782 9444
+ 5 9573
= 9574 8
= 9573 1
+ 705 9433
+ 1 9577
+ 782 9443
+ 5 9579
= 9580 8
= 9579 1
+ 705 9432
+ 1 9583
+ 782 9442
+ 5 9585
= 9586 8
= 9585 1
+ 705 9431
+ 9416 9589
+ 782 9441
+ 9439 9591
= 9592 9496
= 9591 1
+ 705 9430
+ 9416 9595
+ 782 9440
+ 9439 9597
= 9598 9496
= 9597 1
+ 705 9416
+ 9416 9601
+ 782 9439
+ 9439 9603
= 9604 9496
spec 7304 9416 7305
refl 9602
law 9607
subst 9605 9601 9449 9606 9608
spec 9512 9416 9518
subst 9600 9602 9450 9609 9610
refl 9596
law 9612
subst 9599 9595 9450 9611 9613
spec 9512 9430 9518
subst 9594 9596 9451 9614 9615
refl 9590
law 9617
subst 9593 9589 9451 9616 9618
spec 9512 9431 9518
subst 9588 9590 9452 9619 9620
refl 9584
law 9622
subst 9587 9583 9452 9621 9623
spec 9540 9432 9541
subst 9582 9584 9453 9624 9625
refl 9578
law 9627
subst 9581 9577 9453 9626 9628
spec 9540 9433 9541
subst 9576 9578 9454 9629 9630
refl 9572
law 9632
subst 9575 9571 9454 9631 9633
spec 9540 9434 9541
subst 9570 9572 9455 9634 9635
refl 9566
law 9637
subst 9569 9565 9455 9636 9638
spec 9540 9435 9541
subst 9564 9566 9456 9639 9640
refl 9560
law 9642
subst 9563 9559 9456 9641 9643
+ 9438 1
+ 782 5819
= 9645 9646
+ 789 5
+ 9648 1
= 9649 9513
all 9650
spec 23 705 2189
spec 9651 705 9652
spec 9647 9436 9653
subst 9448 9560 9457 9644 9654
subst 9448 9457 9425 9558 9655
+ 9417 9426
+ 9438 9336
= 9658 9645
= 9336 1
+ 1 9416
* 4995 9661
+ 5 9439
* 4995 9663
= 9664 1
+ 1 9431
+ 1 9666
+ 1 9667
+ 9661 9668
+ 5 9441
+ 5 9670
+ 5 9671
+ 9663 9672
= 9673 1
+ 9416 9668
+ 1 9675
+ 9439 9672
+ 5 9677
= 9678 8
= 9677 1
+ 9416 9667
+ 1 9681
+ 9439 9671
+ 5 9683
= 9684 8
= 9683 1
+ 9416 9666
+ 1 9687
+ 9439 9670
+ 5 9689
= 9690 8
+ 9439 8
+ 5 9496
= 9692 9693
* 127 379
+ 9695 8
+ 9695 1
+ 5 9697
= 9696 9698
all 9699
spec 34 9416 2189
spec 9700 1 9701
spec 9694 9431 9702
refl 9688
law 9704
subst 9691 9687 9433 9703 9705
spec 9694 9666 9702
subst 9686 9688 9434 9706 9707
refl 9682
law 9709
subst 9685 9681 9434 9708 9710
spec 9694 9667 9702
subst 9680 9682 9435 9711 9712
refl 9676
law 9714
subst 9679 9675 9435 9713 9715
+ 9663 1
= 9717 9693
spec 23 1 2189
spec 22 9416 9719
spec 9718 9668 9720
subst 9674 9676 9436 9716 9721
* 51 9661
* 4629 9661
+ 9723 9724
* 51 9663
* 4629 9663
+ 9726 9727
= 9728 1
+ 9661 9724
+ 9663 9727
= 9731 9717
= 9727 1
+ 1 9430
+ 1 9734
+ 9661 9735
+ 5 9440
+ 5 9737
+ 9663 9738
= 9739 1
+ 9416 9735
+ 1 9741
+ 9439 9738
+ 5 9743
= 9744 8
= 9743 1
+ 9416 9734
+ 1 9747
+ 9439 9737
+ 5 9749
= 9750 8
spec 9694 9430 9702
refl 9748
law 9753
subst 9751 9747 9666 9752 9754
spec 9694 9734 9702
subst 9746 9748 9667 9755 9756
refl 9742
law 9758
subst 9745 9741 9667 9757 9759
spec 9718 9735 9720
subst 9740 9742 9668 9760 9761
* 4256 9661
+ 9723 9763
* 4256 9663
+ 9726 9765
= 9766 1
+ 9661 9763
+ 9663 9765
= 9769 9717
= 9765 1
+ 9661 9661
+ 9663 9663
= 9773 1
+ 9416 9661
+ 1 9775
+ 9439 9663
+ 5 9777
= 9778 8
spec 9694 9416 9702
refl 9776
law 9781
subst 9779 9775 9734 9780 9782
spec 9718 9661 9720
subst 9774 9776 9735 9783 9784
+ 9723 9723
+ 9726 9726
= 9787 1
+ 9661 9723
+ 9663 9726
= 9790 9717
= 9726 1
* 51 9416
+ 55 9793
* 51 9439
+ 760 9795
= 9796 1
+ 1 9793
+ 5 9795
= 9799 8
spec 56 9416 2189
refl 9798
law 9802
subst 9800 9793 9416 9801 9803
+ 1 9795
= 9796 9805
spec 56 1 2189
refl 9794
law 9808
subst 9806 55 1 9807 9809
subst 9797 9798 9661 9804 9810
spec 5105 1 5106
spec 5104 9416 9812
subst 9792 9794 9661 9811 9813
refl 9789
law 9815
subst 9791 9723 9661 9814 9816
+ 1 9726
= 9787 9818
refl 9786
law 9820
subst 9819 9723 9661 9814 9821
subst 9788 9789 9772 9817 9822
spec 4607 9661 4614
subst 9771 9786 9772 9823 9824
subst 9771 9772 9735 9785 9825
refl 9768
law 9827
subst 9770 9763 9735 9826 9828
+ 1 9765
= 9766 9830
refl 9764
law 9832
subst 9831 9723 9661 9814 9833
subst 9767 9768 9736 9829 9834
spec 4671 9661 4672
subst 9733 9764 9736 9835 9836
subst 9733 9736 9668 9762 9837
refl 9730
law 9839
subst 9732 9724 9668 9838 9840
+ 1 9727
= 9728 9842
refl 9725
law 9844
subst 9843 9723 9661 9814 9845
subst 9729 9730 9669 9841 9846
spec 5036 9661 5037
subst 9665 9725 9669 9847 9848
subst 9665 9669 9436 9722 9849
* 4995 8964
* 4995 8966
= 9852 5034
= 8966 8
= 2246 5610
spec 66 112 2189
spec 9855 17 9856
refl 8964
law 9858
subst 9854 363 9416 9857 9859
refl 9851
law 9861
subst 9853 8964 9661 9860 9862
* 1 8966
= 9336 9864
refl 9426
law 9866
subst 9865 1527 4995 5076 9867
subst 9660 9851 9662 9863 9868
subst 9660 9662 9436 9850 9869
refl 9657
law 9871
subst 9659 9426 9436 9870 9872
+ 1 9336
= 9337 9874
= 7708 1
* 4256 705
* 4256 782
= 9878 1
+ 2408 2408
+ 1552 1552
= 9881 1
+ 705 2408
+ 782 1552
= 9884 5819
spec 56 705 2189
refl 9883
law 9887
subst 9885 2408 705 9886 9888
+ 1 1552
= 9881 9890
refl 9880
law 9892
subst 9891 2408 705 9886 9893
subst 9882 9883 9417 9889 9894
spec 4607 705 4614
subst 9879 9880 9417 9895 9896
* 1 782
= 7708 9898
refl 7499
law 9900
subst 9899 749 4256 4486 9901
subst 9876 9877 9417 9897 9902
refl 9427
law 9904
subst 9875 7499 9417 9903 9905
subst 9429 9657 9437 9873 9906
subst 9429 9437 9425 9656 9907
subst 9428 9427 9425 9908 9905
+ 1 9417
+ 1 9910
+ 1 9911
+ 1 9912
+ 9913 9432
+ 5 9438
+ 5 9915
+ 5 9916
+ 5 9917
+ 9918 9442
= 9919 1
+ 9912 9432
+ 1 9921
+ 9917 9442
+ 5 9923
= 9924 8
= 9923 1
+ 9911 9432
+ 1 9927
+ 9916 9442
+ 5 9929
= 9930 8
= 9929 1
+ 9910 9432
+ 1 9933
+ 9915 9442
+ 5 9935
= 9936 8
= 9935 1
+ 9417 9432
+ 1 9939
+ 9438 9442
+ 5 9941
= 9942 8
= 9941 1
+ 705 9583
+ 782 9585
= 9946 5819
refl 9945
law 9948
subst 9947 9583 9452 9621 9949
spec 9647 9432 9653
subst 9944 9945 9486 9950 9951
subst 9944 9486 9421 9534 9952
refl 9940
law 9954
subst 9943 9939 9421 9953 9955
+ 9915 1
+ 5 9645
= 9957 9958
spec 22 9417 9719
spec 9959 9432 9960
subst 9938 9940 9422 9956 9961
refl 9934
law 9963
subst 9937 9933 9422 9962 9964
+ 9916 1
+ 5 9957
= 9966 9967
spec 22 9910 9719
spec 9968 9432 9969
subst 9932 9934 9423 9965 9970
refl 9928
law 9972
subst 9931 9927 9423 9971 9973
+ 9917 1
+ 5 9966
= 9975 9976
spec 22 9911 9719
spec 9977 9432 9978
subst 9926 9928 9424 9974 9979
refl 9922
law 9981
subst 9925 9921 9424 9980 9982
+ 9918 1
+ 5 9975
= 9984 9985
spec 22 9912 9719
spec 9986 9432 9987
subst 9920 9922 9425 9983 9988
+ 9913 8390
+ 9918 8393
= 9991 9984
= 8393 1
* 4266 4264
* 4243 4266
= 9995 1
+ 9430 9430
+ 9440 1
+ 9439 9496
= 9998 9999
+ 9695 5
+ 10001 1
= 10002 9696
all 10003
spec 23 9416 2189
spec 10004 9416 10005
spec 10000 9430 10006
* 112 4264
+ 10008 10008
* 127 4266
+ 10010 10010
= 10011 1
+ 9430 10008
+ 9440 10010
= 10014 9998
= 10010 1
+ 363 363
+ 1237 1237
= 10018 1
+ 9416 363
+ 9439 1237
= 10021 9496
refl 10020
law 10023
subst 10022 363 9416 9857 10024
+ 1 1237
= 10018 10026
refl 10017
law 10028
subst 10027 363 9416 9857 10029
subst 10019 10020 9430 10025 10030
* 127 113
+ 1237 2246
= 10032 10033
spec 5637 17 5638
spec 10034 17 10035
subst 10016 10017 9430 10031 10036
refl 10013
law 10038
subst 10015 10008 9430 10037 10039
+ 1 10010
= 10011 10041
refl 10009
law 10043
subst 10042 10008 9430 10037 10044
subst 10012 10013 9997 10040 10045
spec 6885 4264 6891
subst 9996 10009 9997 10046 10047
subst 9996 9997 9432 10007 10048
* 4266 951
* 4243 1453
= 10051 6883
refl 10050
law 10053
subst 10052 951 4264 4622 10054
* 1 1453
= 8393 10056
refl 8390
law 10058
subst 10057 1453 4266 5615 10059
subst 9993 10050 9994 10055 10060
subst 9993 9994 9432 10049 10061
refl 9990
law 10063
subst 9992 8390 9432 10062 10064
= 9414 9335
= 9413 1
+ 1 1
+ 1 10068
+ 1 10069
+ 9417 10070
+ 5 5
+ 5 10072
+ 5 10073
+ 9438 10074
= 10075 1
+ 1 7811
+ 1 10077
+ 1 10078
+ 705 10079
+ 5 782
+ 5 10081
+ 5 10082
+ 5 10083
+ 782 10084
= 10085 1
+ 705 10078
+ 1 10087
+ 782 10083
+ 5 10089
= 10090 8
= 10089 1
+ 705 10077
+ 1 10093
+ 782 10082
+ 5 10095
= 10096 8
= 10095 1
+ 705 7811
+ 1 10099
+ 782 10081
+ 5 10101
= 10102 8
spec 9540 705 9541
refl 10100
law 10105
subst 10103 10099 9910 10104 10106
spec 9540 7811 9541
subst 10098 10100 9911 10107 10108
refl 10094
law 10110
subst 10097 10093 9911 10109 10111
spec 9540 10077 9541
subst 10092 10094 9912 10112 10113
refl 10088
law 10115
subst 10091 10087 9912 10114 10116
spec 9540 10078 9541
subst 10086 10088 9913 10117 10118
+ 705 10070
+ 705 10120
+ 782 10074
+ 782 10122
= 10123 5819
= 10122 1
+ 705 10069
+ 1 10126
+ 782 10073
+ 5 10128
= 10129 8
= 10128 1
+ 705 10068
+ 1 10132
+ 782 10072
+ 5 10134
= 10135 8
= 10134 1
+ 1 7810
+ 782 5
+ 5 10139
= 10140 8
spec 7304 1 7305
refl 10138
law 10143
subst 10141 7810 7811 10142 10144
spec 9540 1 9541
subst 10137 10138 10077 10145 10146
refl 10133
law 10148
subst 10136 10132 10077 10147 10149
spec 9540 10068 9541
subst 10131 10133 10078 10150 10151
refl 10127
law 10153
subst 10130 10126 10078 10152 10154
spec 9540 10069 9541
subst 10125 10127 10079 10155 10156
refl 10121
law 10158
subst 10124 10120 10079 10157 10159
spec 9647 10070 9653
subst 10076 10121 10080 10160 10161
subst 10076 10080 9913 10119 10162
+ 9417 1528
+ 9438 1774
= 10165 9645
= 1774 1
* 4995 5
= 10168 1
* 4629 5
+ 760 10170
= 10171 1
+ 1 4669
+ 5 10170
= 10174 8
= 10170 1
* 4256 5
+ 760 10177
= 10178 1
+ 1 4605
+ 5 10177
= 10181 8
= 10177 1
+ 760 760
= 10184 1
+ 1 55
+ 5 760
= 10187 8
refl 10186
law 10189
subst 10188 55 1 9807 10190
+ 1 760
= 10184 10192
refl 4606
law 10194
subst 10193 55 1 9807 10195
subst 10185 10186 10068 10191 10196
spec 4607 1 4614
subst 10183 4606 10068 10197 10198
refl 10180
law 10200
subst 10182 4605 10068 10199 10201
+ 1 10177
= 10178 10203
refl 4670
law 10205
subst 10204 55 1 9807 10206
subst 10179 10180 10069 10202 10207
spec 4671 1 4672
subst 10176 4670 10069 10208 10209
refl 10173
law 10211
subst 10175 4669 10069 10210 10212
+ 1 10170
= 10171 10214
refl 5035
law 10216
subst 10215 55 1 9807 10217
subst 10172 10173 10070 10213 10218
spec 5036 1 5037
subst 10169 5035 10070 10219 10220
= 1774 64
refl 1528
law 10223
subst 10222 1527 4995 5076 10224
subst 10167 5034 10070 10221 10225
refl 10164
law 10227
subst 10166 1528 10070 10226 10228
+ 1 1774
= 9413 10230
refl 9339
law 10232
subst 10231 7499 9417 9903 10233
subst 10067 10164 10071 10229 10234
subst 10067 10071 9913 10163 10235
+ 9339 8390
refl 10237
law 10238
subst 10066 9339 9913 10236 10239
subst 9415 9990 9914 10065 10240
subst 9415 9914 9425 9989 10241
subst 9415 9425 9427 9909 10242
subst 9338 9339 5 9412 10243
subst 8963 8964 379 9334 10244
subst 8389 8391 527 8961 10245
mp 8386 2189 10246
intro 10247
gen 10248
mp 8354 8383 10249
intro 10250
dne 10251
mp 8337 2189 10252
intro 10253
gen 10254
mp 8305 8334 10255
intro 10256
dne 10257
mp 8287 2189 10258
intro 10259
gen 10260
mp 8146 8285 10261
intro 10262
dne 10263
mp 8129 2189 10264
intro 10265
gen 10266
mp 8077 8127 10267
intro 10268
dne 10269
mp 8063 2189 10270
intro 10271
gen 10272
mp 8026 8061 10273
intro 10274
dne 10275
intro 10276
intro 10277
gen 10278
gen 10279
intro 10280
intro 10281
gen 10282
mp 7414 8023 10283
intro 10284
intro 10285
intro 10286
intro 10287
intro 10288
intro 10289
intro 10290
gen 10291
gen 10292
gen 10293
gen 10294
gen 10295
gen 10296
gen 10297
gen 10298
mp 1551 7372 10299
intro 10300
= 148 17
= 112 0
imp 10303 89
= 146 1
= 146 2246
imp 10303 191
= 1248 112
imp 10308 89
imp 1246 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 374 10314
imp 10315 89
imp 10307 10316
imp 10317 89
imp 10303 1267
= 147 112
imp 10320 89
imp 1246 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 374 10326
imp 10327 89
imp 10319 10328
imp 10329 89
= 127 0
imp 10331 1266
= 231 379
imp 10333 89
all 10334
imp 10335 89
= 7 527
imp 10337 89
all 10338
imp 10339 89
* 379 112
+ 10341 1
= 10342 127
imp 10343 89
imp 10340 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10336 10349
imp 10350 89
imp 10332 10351
imp 10352 89
imp 10331 191
+ 5634 1
= 10355 127
imp 10356 89
imp 10340 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10336 10362
imp 10363 89
imp 10354 10364
imp 10365 89
imp 10366 1254
imp 10353 10367
= 379 0
imp 10369 1267
= 231 527
imp 10371 89
all 10372
imp 10373 89
+ 9174 1
= 10375 379
imp 10376 89
imp 7376 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10374 10382
imp 10383 89
imp 10370 10384
imp 10385 89
imp 10369 191
+ 4355 1
= 10388 379
imp 10389 89
imp 7376 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10374 10395
imp 10396 89
imp 10387 10397
imp 10398 89
imp 10399 104
imp 10386 10400
all 10401
= 1273 527
imp 10403 89
imp 1272 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 508 10409
imp 10410 89
imp 1268 10411
imp 10412 89
= 1286 527
imp 10414 89
imp 1272 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 508 10420
imp 10421 89
imp 1285 10422
imp 10423 89
imp 10424 104
imp 10413 10425
all 10426
all 10427
spec 1302 17 2189
spec 10428 112 10429
spec 10402 5 10430
spec 10368 1 10431
mp 10330 10432 2189
+ 253 0
= 10434 17
imp 10435 89
imp 374 10436
imp 10437 89
imp 10331 1267
* 379 17
+ 10440 1
= 10441 127
imp 10442 89
imp 10340 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10336 10448
imp 10449 89
imp 10439 10450
imp 10451 89
imp 10311 10452
imp 10359 10386
all 10454
= 1304 379
imp 10456 89
imp 438 10457
imp 10458 89
imp 10459 10413
all 10460
all 10461
spec 1312 17 2189
spec 10462 112 10463
spec 10455 1 10464
spec 10453 0 10465
= 0 112
imp 10467 89
= 2 127
imp 10469 89
all 10470
imp 10471 89
spec 8210 112 8211
spec 97 112 2189
mp 10472 10473 10474
subst 191 0 112 2189 8280
mp 10303 2189 10476
intro 10477
mp 10468 10475 10478
mp 374 2189 10479
+ 1247 0
= 10481 1
= 1 1247
spec 9855 1 9856
refl 253
law 10485
subst 10483 253 4617 10484 10486
+ 4617 0
add0 4617
law 10489
= 10481 7333
refl 10434
law 10492
subst 10491 253 4617 10484 10493
subst 10482 10488 4617 10490 10494
subst 10482 4617 253 10487 10495
subst 10482 253 17 2189 10496
mp 10435 10480 10497
intro 10498
mp 10438 10466 10499
mp 10318 10433 10500
refl 148
law 10502
subst 10306 5 1 10501 10503
subst 10305 253 17 2189 10504
mp 10302 2189 10505
intro 10506
* 0 5
* 0 17
= 10509 1
= 10508 1
= 10508 64
= 1 127
refl 112
law 10514
subst 10513 112 0 2189 10515
refl 48
law 10517
subst 10512 0 112 10516 10518
subst 10511 253 17 2189 10519
= 1 10508
spec 49 1 2189
subst 10521 48 0 10522 10518
spec 49 5 2189
subst 10510 0 48 10523 10524
subst 10510 48 17 10520 10525
* 1 17
= 146 10527
subst 10528 112 0 2189 10503
subst 10305 10508 17 10526 10529
mp 10302 2189 10530
intro 10531
mp 10304 10507 10532
intro 10533
dne 10534
mp 10302 2189 10535
intro 10536
gen 10537
mp 256 2189 10538
intro 10539
dne 10540
intro 10541
intro 10542
gen 10543
gen 10544
gen 10545
mp 1330 10301 10546
intro 10547
= 0 17
spec 2213 17 2214
= 231 168
imp 10551 89
all 10552
imp 10553 89
imp 186 244
imp 10554 10555
imp 108 244
imp 240 10557
all 10558
spec 125 51 2189
spec 10559 193 10560
spec 10556 17 10561
imp 97 235
spec 175 0 2189
spec 10563 1 10564
spec 97 1 2189
mp 97 10565 10566
mp 235 10562 10567
mp 438 2189 2189
intro 10569
intro 10570
mp 1307 2189 10571
intro 10572
dne 10573
mp 438 10568 10574
mp 508 10550 10575
= 1 112
refl 17
law 10578
subst 10577 17 0 2189 10579
mp 10549 10576 10580
intro 10581
dne 10582
intro 10583
mp 1268 2189 10584
spec 1278 1 2189
mp 1308 10586 2189
intro 10587
intro 10588
mp 1281 10585 10589
intro 10590
intro 10591
gen 10592
gen 10593
gen 10594
gen 10595
mp 1313 10548 10596
intro 10597
imp 1266 89
mp 1281 2189 2189
intro 10600
intro 10601
mp 1283 2189 10602
intro 10603
dne 10604
imp 10549 89
= 2 112
imp 10607 89
all 10608
imp 10609 89
spec 8210 17 8211
spec 97 17 2189
mp 10610 10611 10612
subst 191 0 17 2189 8280
mp 1266 2189 10614
intro 10615
mp 10606 10613 10616
mp 508 10605 10617
= 147 379
imp 10619 89
imp 1246 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 374 10625
imp 10626 89
imp 10319 10627
mp 10626 2189 2189
intro 10629
intro 10630
mp 10628 2189 10631
intro 10632
dne 10633
mp 374 10634 10479
= 112 17
imp 10636 187
+ 1237 5
= 10638 379
imp 10639 89
imp 526 10640
imp 10641 89
= 680 527
imp 10643 89
all 10644
imp 10645 89
+ 9120 17
= 10647 527
imp 10648 89
imp 10646 10649
imp 10650 89
= 10342 527
imp 10652 89
imp 10340 10653
imp 10654 89
= 127 112
imp 10656 1255
imp 10657 89
imp 10655 10658
imp 10651 10659
= 577 534
imp 10661 89
all 10662
imp 10663 89
* 527 379
+ 10665 112
= 10666 534
imp 10667 89
imp 10664 10668
imp 10669 89
= 10388 534
imp 10671 89
imp 7376 10672
imp 10673 89
= 112 1
imp 10675 89
imp 2240 10676
imp 10677 89
imp 10674 10678
imp 10670 10679
all 10680
= 680 705
imp 10682 89
all 10683
imp 10684 89
* 534 527
+ 10686 17
= 10687 705
imp 10688 89
imp 10685 10689
imp 10690 89
= 7 705
imp 10692 89
all 10693
imp 10694 89
* 534 5
+ 10696 1
= 10697 705
imp 10698 89
imp 10695 10699
imp 10700 89
= 527 5
imp 10702 1255
imp 10703 89
imp 10701 10704
imp 10691 10705
all 10706
all 10707
* 705 112
+ 10709 17
= 10710 782
imp 10711 89
imp 8030 10712
imp 10713 89
= 7 782
imp 10715 89
all 10716
imp 10717 89
* 705 5
+ 10719 1
= 10720 782
imp 10721 89
imp 10718 10722
imp 10723 89
imp 10724 1257
imp 10714 10725
all 10726
all 10727
all 10728
= 1238 789
imp 10730 89
imp 1236 10731
imp 10732 89
= 1248 789
imp 10734 89
imp 1246 10735
imp 10736 89
imp 10737 1257
imp 10733 10738
all 10739
all 10740
all 10741
all 10742
spec 1264 379 2189
spec 10743 127 10744
spec 10729 112 10745
spec 10708 5 10746
spec 10681 17 10747
spec 10660 1 10748
mp 10642 10749 2189
mp 10622 10750 2189
mp 10636 2189 2189
intro 10752
intro 10753
mp 10637 10751 10754
intro 10755
dne 10756
intro 10757
mp 10619 2189 2189
intro 10759
intro 10760
mp 10621 2189 10761
intro 10762
dne 10763
mp 10619 10758 10764
intro 10765
mp 1246 2189 2189
intro 10767
intro 10768
mp 10621 2189 10769
intro 10770
dne 10771
mp 1246 10766 10772
intro 10773
mp 10622 10774 2189
mp 10636 2189 10775
intro 10776
gen 10777
mp 10624 10635 10778
intro 10779
dne 10780
intro 10781
mp 1274 2189 2189
intro 10783
intro 10784
mp 1276 2189 10785
intro 10786
dne 10787
mp 1274 10782 10788
intro 10789
mp 1272 2189 2189
intro 10791
intro 10792
mp 1276 2189 10793
intro 10794
dne 10795
mp 1272 10790 10796
intro 10797
mp 1277 10798 2189
mp 37 2189 10799
intro 10800
gen 10801
mp 1279 10618 10802
intro 10803
dne 10804
mp 104 2189 10805
intro 10806
mp 1285 2189 2189
intro 10808
intro 10809
mp 1296 2189 10810
intro 10811
dne 10812
mp 1266 10813 2189
subst 5743 1 0 10814 6520
mp 1268 2189 2189
intro 10816
intro 10817
mp 1283 2189 10818
intro 10819
dne 10820
mp 1266 10821 2189
subst 1254 0 1 10815 10822
mp 104 2189 10823
intro 10824
mp 10599 10807 10825
intro 10826
dne 10827
intro 10828
intro 10829
gen 10830
gen 10831
gen 10832
gen 10833
mp 1303 10598 10834
intro 10835
= 379 193
imp 10837 89
all 10838
spec 352 127 2189
= 231 298
imp 10841 89
all 10842
imp 10843 89
imp 8042 244
imp 8081 10845
spec 10559 168 10560
spec 10846 127 10847
spec 10563 17 10564
mp 10610 10849 10612
mp 10844 10848 10850
mp 1236 2189 2189
intro 10852
intro 10853
mp 1241 2189 10854
intro 10855
dne 10856
mp 1236 10851 10857
mp 10336 10840 10858
= 127 17
imp 1253 89
imp 10860 10861
imp 10862 89
= 577 6
imp 10864 89
all 10865
imp 10866 89
* 193 127
+ 10868 112
= 10869 527
imp 10870 89
imp 10867 10871
imp 10872 89
* 193 17
+ 10874 5
= 10875 527
imp 10876 89
imp 173 10877
imp 10878 89
= 113 379
imp 10880 89
all 10881
imp 10882 89
= 775 112
imp 10884 89
all 10885
imp 10886 89
= 4511 5
imp 10888 89
all 10889
imp 10890 89
= 379 1
imp 8249 10892
imp 10891 10893
spec 214 127 2189
spec 10894 17 10895
= 680 168
imp 10897 89
all 10898
imp 10899 89
* 6 112
+ 10901 17
= 10902 534
+ 58 127
= 10904 534
imp 10905 378
imp 10903 10906
imp 10900 10907
= 577 298
imp 10909 89
all 10910
imp 10911 89
* 168 5
+ 10913 112
= 10914 705
* 168 1
+ 10916 379
= 10917 705
imp 10918 204
imp 10915 10919
imp 10912 10920
all 10921
= 988 576
imp 10923 89
all 10924
imp 10925 89
* 298 5
+ 10927 127
= 10928 782
= 602 782
imp 10930 204
imp 10929 10931
imp 10926 10932
all 10933
all 10934
= 584 789
= 587 789
imp 10937 204
imp 10936 10938
imp 582 10939
all 10940
all 10941
all 10942
= 584 1130
= 587 1130
imp 10945 204
imp 10944 10946
imp 582 10947
all 10948
all 10949
all 10950
all 10951
spec 596 527 2189
spec 10952 1 10953
spec 10943 5 10954
spec 10935 112 10955
spec 10922 17 10956
spec 10908 127 10957
mp 173 10958 2189
mp 10876 10959 2189
mp 10870 10960 2189
mp 10887 10896 10961
= 988 168
imp 10963 89
all 10964
imp 10965 89
* 6 379
+ 10967 127
= 10968 534
+ 58 17
= 10970 534
imp 10971 8249
imp 10969 10972
imp 10966 10973
= 8107 298
imp 10975 89
all 10976
imp 10977 89
+ 10913 379
= 10979 705
+ 10916 112
= 10981 705
imp 10982 204
imp 10980 10983
imp 10978 10984
all 10985
= 8230 576
imp 10987 89
all 10988
imp 10989 89
+ 10927 527
= 10991 782
imp 10992 10931
imp 10990 10993
all 10994
all 10995
spec 10943 112 10954
spec 10996 5 10997
spec 10986 127 10998
spec 10974 17 10999
mp 10867 11000 2189
mp 10870 11001 2189
mp 10876 11002 2189
mp 10883 10962 11003
mp 10860 2189 11004
+ 10868 5
= 10869 11006
= 6709 42
imp 11008 10860
= 4557 13
imp 11010 2240
all 11011
spec 46 112 2189
spec 11012 5 11013
spec 11009 10868 11014
= 10968 1
= 10902 10970
= 1 379
refl 127
law 11019
subst 11018 127 17 11004 11020
refl 10875
law 11022
subst 11017 17 127 11021 11023
= 1 10902
subst 11025 10875 527 2189 11023
subst 8452 10875 11006 11024 11026
subst 11016 527 11006 11027 2189
mp 11007 11015 11028
mp 1253 11005 11029
intro 11030
intro 11031
mp 10876 2189 2189
intro 11033
intro 11034
mp 10878 2189 11035
intro 11036
dne 11037
mp 10876 11032 11038
intro 11039
mp 173 2189 2189
intro 11041
intro 11042
mp 10878 2189 11043
intro 11044
dne 11045
mp 173 11040 11046
intro 11047
= 680 5
imp 11049 89
all 11050
imp 11051 89
+ 4617 17
= 11053 534
imp 11054 89
imp 11052 11055
imp 11056 89
subst 11057 379 193 2189 2189
mp 10879 11048 11058
intro 11059
mp 10870 2189 2189
intro 11061
intro 11062
mp 10872 2189 11063
intro 11064
dne 11065
mp 10870 11060 11066
intro 11067
mp 10867 2189 2189
intro 11069
intro 11070
mp 10872 2189 11071
intro 11072
dne 11073
mp 10867 11068 11074
intro 11075
+ 4675 127
= 11077 534
imp 11078 89
imp 8104 11079
imp 11080 89
subst 11081 379 193 2189 2189
mp 10873 11076 11082
mp 10863 2189 11083
intro 11084
gen 11085
mp 10839 10859 11086
intro 11087
dne 11088
intro 11089
intro 11090
gen 11091
gen 11092
gen 11093
gen 11094
gen 11095
gen 11096
mp 1265 10836 11097
intro 11098
= 25 298
imp 11100 89
all 11101
imp 11102 89
imp 11103 1222
all 11104
all 11105
imp 1225 11106
all 11107
= 25 0
imp 11109 89
all 11110
imp 11111 89
= 379 658
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 656 11117
imp 11118 89
imp 11119 754
imp 240 11120
imp 390 11121
imp 11112 11122
all 11123
all 11124
ind 1225
= 231 0
imp 11127 89
all 11128
imp 11129 89
spec 181 0 2189
imp 121 244
imp 508 11132
spec 10559 5 10560
spec 11133 0 11134
mp 240 11135 2189
mp 11112 11136 2189
mp 11130 11131 11137
intro 11138
dne 11139
intro 11140
intro 11141
intro 11142
intro 11143
gen 11144
gen 11145
mp 11125 11126 11146
= 5 168
imp 11148 89
= 113 127
imp 11150 89
all 11151
imp 11152 89
* 298 527
s 11154
= 7 11155
imp 11156 89
all 11157
imp 11158 89
* 1 11155
+ 11160 5
= 534 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11159 11166
imp 11167 89
imp 11168 754
imp 508 11169
imp 10883 11170
imp 11153 11171
= 25 527
imp 11173 89
all 11174
imp 11175 89
imp 714 754
imp 240 11177
imp 11176 11178
imp 748 11179
all 11180
spec 11181 5 2189
spec 11172 1 11182
= 680 6
imp 11184 89
all 11185
imp 11186 89
imp 11187 121
spec 267 5 2189
spec 11188 17 11189
imp 1255 11052
imp 121 11191
spec 210 5 2189
spec 11192 168 11193
mp 11103 11194 2189
mp 11149 11195 2189
mp 601 11190 11196
mp 390 11183 11197
mp 1206 11198 2189
mp 240 11199 2189
mp 1219 11200 2189
mp 754 2189 11201
intro 11202
= 775 1130
imp 11204 89
all 11205
imp 11206 89
= 680 2369
imp 11208 89
all 11209
imp 11210 89
+ 2374 112
= 1632 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11211 11217
imp 11218 89
imp 7762 941
imp 11219 11220
imp 1452 11221
imp 11207 11222
all 11223
all 11224
all 11225
all 11226
all 11227
* 1350 17
s 11229
= 7 11230
imp 11231 89
all 11232
imp 11233 89
* 1 11230
+ 11235 5
= 112 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11234 11241
imp 11242 89
imp 11243 89
imp 11228 11244
imp 11245 89
imp 11246 89
imp 905 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
= 680 127
imp 11258 89
all 11259
imp 11260 89
imp 1663 941
imp 1648 11262
imp 1129 11263
imp 1128 11264
all 11265
all 11266
all 11267
all 11268
all 11269
imp 11270 1186
imp 11271 89
imp 11272 89
imp 905 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 1246 11284
spec 11285 17 2189
= 8 379
imp 11287 89
all 11288
imp 11289 89
subst 11290 5 168 2189 2189
mp 11261 11286 11291
= 750 17
imp 11293 89
all 11294
imp 11295 89
= 750 112
imp 11297 89
all 11298
imp 11299 89
= 750 127
imp 11301 89
all 11302
imp 11303 89
* 1366 782
s 11305
= 7 11306
imp 11307 89
all 11308
imp 11309 89
* 1 11306
+ 11311 5
= 789 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11310 11317
imp 11318 89
imp 11319 89
all 11320
* 168 789
s 11322
= 7 11323
imp 11324 89
all 11325
imp 11326 89
* 1 11323
+ 11328 5
= 1130 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11327 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 1013 333
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 322 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
all 11349
spec 350 705 2189
spec 11350 534 11351
spec 11339 379 11352
= 750 379
imp 11354 89
all 11355
imp 11356 89
* 8288 782
s 11358
= 1102 11359
imp 11360 89
all 11361
imp 11362 89
* 1 11359
+ 11364 1100
= 789 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11363 11370
imp 11371 89
= 988 11359
imp 11373 89
all 11374
imp 11375 89
+ 11364 379
= 789 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
= 7 8970
imp 11385 89
all 11386
imp 11387 89
+ 8975 5
= 1130 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11396 10892
imp 8995 11397
= 169 1908
imp 11399 89
all 11400
imp 11401 89
+ 1913 17
= 1013 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 9019 104
imp 11410 11411
all 11412
* 298 1013
s 11414
= 169 11415
imp 11416 89
all 11417
imp 11418 89
* 1 11415
+ 11420 17
= 1020 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11419 11426
imp 11427 89
= 7 11415
imp 11429 89
all 11430
imp 11431 89
+ 11420 5
= 1020 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
imp 11440 104
imp 11428 11441
all 11442
all 11443
= 1632 477
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 475 11449
imp 11450 89
= 1632 632
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 631 11456
imp 11457 89
imp 11458 104
imp 11451 11459
all 11460
all 11461
all 11462
spec 645 782 2189
spec 11463 705 11464
spec 11444 1349 11465
spec 11413 127 11466
spec 11398 13 11467
* 6 789
s 11469
= 8107 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 527
= 1130 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
subst 11483 379 1349 2189 2189
mp 11384 11468 11484
* 8288 112
s 11486
= 169 11487
imp 11488 89
all 11489
imp 11490 89
* 1 11487
+ 11492 17
= 127 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11491 11498
imp 11499 89
= 775 1013
imp 11501 89
all 11502
imp 11503 89
= 780 1130
imp 1663 1075
imp 1648 11506
imp 11505 11507
imp 11504 11508
all 11509
all 11510
all 11511
all 11512
all 11513
= 8230 705
imp 11515 89
all 11516
imp 11517 89
= 8424 782
imp 11519 89
all 11520
imp 11521 89
= 775 1020
imp 11523 89
all 11524
imp 11525 89
imp 5924 1438
imp 5912 11527
imp 1705 11528
imp 11526 11529
all 11530
all 11531
all 11532
all 11533
all 11534
* 1568 127
s 11536
= 680 11537
imp 11538 89
all 11539
imp 11540 89
* 1 11537
+ 11542 112
= 379 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11541 11548
imp 11549 89
= 5340 8970
imp 11551 89
all 11552
imp 11553 89
+ 8975 5338
= 1130 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
imp 11550 11562
imp 11535 11563
imp 1403 11564
imp 8352 11565
imp 11522 11566
= 7050 789
imp 11568 89
all 11569
imp 11570 89
= 775 1632
imp 11572 89
all 11573
imp 11574 89
imp 1991 2100
imp 1976 11576
imp 2045 11577
imp 11575 11578
all 11579
all 11580
all 11581
all 11582
all 11583
* 1883 379
s 11585
= 169 11586
imp 11587 89
all 11588
imp 11589 89
* 1 11586
+ 11591 17
= 527 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11590 11597
imp 11598 89
= 1102 1908
imp 11600 89
all 11601
imp 11602 89
+ 1913 1100
= 1013 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11599 11611
imp 11584 11612
imp 2040 11613
imp 9119 11614
imp 11571 11615
all 11616
= 7055 1130
imp 11618 89
all 11619
imp 11620 89
= 534 1000
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 998 11626
imp 11627 89
= 775 1639
imp 11629 89
all 11630
imp 11631 89
= 1013 1052
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 1050 11637
imp 11638 89
= 1013 1067
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 1065 11644
imp 11645 89
imp 11639 11646
imp 2367 11647
imp 2355 11648
imp 2294 11649
imp 11632 11650
all 11651
all 11652
all 11653
all 11654
all 11655
* 2262 112
s 11657
= 169 11658
imp 11659 89
all 11660
imp 11661 89
* 1 11658
+ 11663 17
= 534 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11662 11669
imp 11670 89
= 1102 2451
imp 11672 89
all 11673
imp 11674 89
+ 2456 1100
= 1020 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11671 11683
imp 11656 11684
imp 11628 11685
imp 9173 11686
imp 11621 11687
all 11688
all 11689
= 7107 1013
imp 11691 89
all 11692
imp 11693 89
= 775 1800
imp 11695 89
all 11696
imp 11697 89
imp 2587 1075
imp 2572 11699
imp 2626 11700
imp 11698 11701
all 11702
all 11703
all 11704
all 11705
all 11706
* 2498 112
s 11708
= 169 11709
imp 11710 89
all 11711
imp 11712 89
* 1 11709
+ 11714 17
= 127 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11713 11720
imp 11721 89
= 1102 2500
imp 11723 89
all 11724
imp 11725 89
+ 2505 1100
= 1632 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
imp 11722 11734
imp 11707 11735
imp 1007 11736
imp 9240 11737
imp 11694 11738
all 11739
all 11740
all 11741
imp 2817 1075
imp 2802 11743
imp 1012 11744
imp 1011 11745
all 11746
all 11747
all 11748
all 11749
all 11750
= 1102 1707
imp 11752 89
all 11753
imp 11754 89
+ 1712 1100
= 1639 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11755 11761
imp 11762 89
imp 1099 11763
imp 11751 11764
imp 1007 11765
imp 2599 11766
imp 1704 11767
all 11768
all 11769
all 11770
all 11771
spec 11772 527 2189
spec 11742 112 11773
spec 11690 17 11774
spec 11617 5 11775
spec 11567 1 11776
= 8 782
imp 11778 89
all 11779
imp 11780 89
subst 11781 379 1349 2189 2189
mp 11518 11777 11782
mp 11319 11783 2189
mp 1007 11784 2189
mp 11514 11785 2189
mp 11500 11786 2189
mp 11372 11485 11787
subst 11018 127 13 11788 11020
= 527 0
imp 11790 89
= 750 1100
imp 11792 89
all 11793
imp 11794 89
= 750 18
imp 11796 89
all 11797
imp 11798 89
imp 754 11799
imp 11296 11800
all 11801
spec 743 749 2189
spec 11802 1 11803
spec 11801 5 11804
= 231 534
imp 11806 89
all 11807
imp 11808 89
+ 534 1
= 11810 705
imp 11811 89
all 11812
imp 11813 89
= 11810 534
imp 11815 89
all 11816
imp 11817 89
= 7810 705
imp 11819 89
all 11820
imp 11821 89
= 7810 782
imp 11823 89
all 11824
imp 11825 89
= 231 705
imp 11827 89
all 11828
imp 11829 89
imp 8352 754
imp 11830 11831
imp 11826 11832
imp 11822 11833
= 25 782
imp 11835 89
all 11836
imp 11837 89
= 25 789
imp 11839 89
all 11840
imp 11841 89
imp 8366 754
imp 240 11843
imp 11842 11844
imp 11838 11845
all 11846
spec 11847 527 2189
spec 11834 1 11848
spec 92 527 2189
mp 11818 11849 11850
= 11810 1366
imp 11852 89
all 11853
imp 11854 89
= 8424 5
imp 11856 89
all 11857
imp 11858 89
= 7810 5
imp 11860 89
all 11861
imp 11862 89
imp 11859 11863
imp 9379 11864
= 5819 17
imp 11866 89
all 11867
imp 11868 89
imp 108 9387
imp 11869 11870
all 11871
spec 125 527 2189
spec 11872 1349 11873
spec 11865 534 11874
spec 102 527 2189
mp 11855 11875 11876
mp 11518 11877 11782
mp 11814 11851 11878
= 0 527
imp 11880 89
= 2 534
imp 11882 89
all 11883
imp 11884 89
spec 8210 527 8211
spec 97 527 2189
mp 11885 11886 11887
subst 191 0 527 2189 8280
mp 11790 2189 11889
intro 11890
mp 11881 11888 11891
mp 11809 11879 11892
mp 11319 11893 2189
mp 754 11805 11894
= 7 11537
imp 11896 89
all 11897
imp 11898 89
+ 11542 5
= 379 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 754
= 8230 1366
imp 11909 89
all 11910
imp 11911 89
= 8 1567
imp 11913 89
all 11914
imp 11915 89
all 1220
imp 11916 11917
imp 11838 11844
all 11919
all 11920
imp 8317 754
imp 240 11922
imp 11842 11923
all 11924
all 11925
= 379 767
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 765 11931
imp 11932 89
= 789 821
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 819 11938
imp 11939 89
= 789 840
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 838 11945
imp 11946 89
imp 11940 11947
imp 5924 11948
imp 5912 11949
imp 1705 11950
imp 11526 11951
all 11952
all 11953
all 11954
all 11955
all 11956
= 534 333
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 322 11962
imp 11963 89
imp 11964 754
all 11965
imp 1588 11966
all 11967
imp 11957 11968
imp 11933 11969
imp 11926 11970
imp 11830 11971
= 231 782
imp 11973 89
all 11974
imp 11975 89
= 7 1927
imp 11977 89
all 11978
imp 11979 89
+ 1932 5
= 1632 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11980 11986
imp 11987 89
imp 11988 754
imp 240 11989
imp 8159 11990
all 11991
all 11992
imp 1991 848
imp 1976 11994
imp 2045 11995
imp 11575 11996
all 11997
all 11998
all 11999
all 12000
all 12001
imp 1925 863
all 12003
imp 12002 12004
imp 774 12005
imp 11993 12006
imp 11976 12007
all 12008
= 7 2428
imp 12010 89
all 12011
imp 12012 89
+ 2433 5
= 1639 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12013 12019
imp 12020 89
imp 12021 754
imp 240 12022
imp 748 12023
all 12024
all 12025
imp 2367 848
imp 2355 12027
imp 781 12028
imp 779 12029
all 12030
all 12031
all 12032
all 12033
all 12034
imp 12035 865
imp 774 12036
imp 12026 12037
imp 508 12038
all 12039
all 12040
= 1800 536
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 533 12046
imp 12047 89
imp 12048 754
imp 240 12049
imp 748 12050
all 12051
all 12052
= 2563 791
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 788 12058
imp 12059 89
= 2563 806
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 804 12065
imp 12066 89
imp 12067 848
imp 12060 12068
imp 781 12069
imp 779 12070
all 12071
all 12072
all 12073
all 12074
all 12075
imp 12076 865
imp 774 12077
imp 12053 12078
imp 508 12079
all 12080
all 12081
all 12082
spec 873 782 2189
spec 12083 705 12084
spec 12041 527 12085
spec 12009 112 12086
spec 11972 17 12087
mp 11809 12088 11892
= 113 789
imp 12090 89
all 12091
imp 12092 89
= 113 1130
imp 12094 89
all 12095
imp 12096 89
imp 11440 754
imp 508 12098
imp 12097 12099
imp 12093 12100
= 25 1013
imp 12102 89
all 12103
imp 12104 89
imp 12105 11990
imp 8159 12106
all 12107
spec 12108 5 2189
spec 12101 1 12109
mp 11838 12110 2189
= 5819 789
imp 12112 89
all 12113
imp 12114 89
imp 9397 121
imp 12093 12116
spec 8177 705 8178
spec 12117 782 12118
mp 11838 12119 2189
imp 8854 9397
imp 8091 12121
= 8096 17
imp 12123 89
all 12124
imp 12125 89
imp 108 8100
imp 12126 12127
all 12128
spec 125 705 2189
spec 12129 1567 12130
spec 12122 782 12131
spec 102 705 2189
mp 9383 12132 12133
subst 6020 534 1567 2189 2189
mp 11571 12134 12135
mp 12115 12120 12136
mp 11842 12111 12137
mp 240 12138 2189
mp 8366 12139 2189
intro 12140
intro 12141
intro 12142
gen 12143
gen 12144
mp 11921 12089 12145
mp 1007 12146 2189
mp 11514 12147 2189
spec 11918 1349 12148
spec 92 1349 2189
mp 11912 12149 12150
spec 11908 5 12151
mp 11500 12152 2189
mp 11296 11895 12153
mp 11795 2189 12154
intro 12155
* 749 51
= 12157 13
spec 11793 51 2189
= 12157 42
= 169 2767
imp 12161 89
all 12162
imp 12163 89
+ 2772 17
= 1130 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12164 12170
imp 12171 89
imp 7774 104
imp 12172 12173
= 169 1890
imp 12175 89
all 12176
imp 12177 89
+ 1895 17
= 1013 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12178 12184
imp 12185 89
= 7 1890
imp 12187 89
all 12188
imp 12189 89
+ 1895 5
= 1013 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 104
imp 12186 12199
all 12200
spec 11444 0 11465
spec 12201 1 12202
spec 12174 51 12203
= 169 11470
imp 12205 89
all 12206
imp 12207 89
+ 11475 17
= 1130 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12208 12214
imp 12215 89
subst 12216 527 0 2189 2189
mp 7707 12204 12217
mp 1566 12218 2189
subst 5743 1 51 12219 6520
= 12157 231
= 169 1454
imp 12222 89
all 12223
imp 12224 89
* 1 1454
+ 12226 17
= 127 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12225 12232
imp 12233 89
imp 910 11507
imp 909 12235
all 12236
all 12237
all 12238
all 12239
all 12240
imp 910 11528
imp 909 12242
all 12243
all 12244
all 12245
all 12246
all 12247
= 7 1905
imp 12249 89
all 12250
imp 12251 89
* 1 1905
+ 12253 5
= 379 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12252 12259
imp 12260 89
imp 12261 966
imp 12248 12262
imp 1403 12263
imp 5981 12264
= 527 898
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 896 12270
imp 12271 89
= 1130 918
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 916 12277
imp 12278 89
= 1130 933
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 931 12284
imp 12285 89
imp 12279 12286
imp 1991 12287
imp 1976 12288
imp 910 12289
imp 909 12290
all 12291
all 12292
all 12293
all 12294
all 12295
= 527 958
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 956 12301
imp 12302 89
imp 12303 966
imp 12296 12304
imp 12272 12305
imp 1903 12306
all 12307
imp 2367 941
imp 2355 12309
imp 910 12310
imp 909 12311
all 12312
all 12313
all 12314
all 12315
all 12316
imp 12317 967
imp 905 12318
imp 2479 12319
all 12320
all 12321
= 1632 883
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 881 12327
imp 12328 89
imp 12067 941
imp 12060 12330
imp 910 12331
imp 909 12332
all 12333
all 12334
all 12335
all 12336
all 12337
imp 12338 967
imp 905 12339
imp 12329 12340
all 12341
all 12342
all 12343
spec 974 782 2189
spec 12344 705 12345
spec 12322 112 12346
spec 12308 17 12347
spec 12265 5 12348
mp 1566 12349 2189
mp 1007 12350 2189
= 775 527
imp 12352 89
all 12353
imp 12354 89
= 780 379
imp 12356 11528
imp 12355 12357
all 12358
all 12359
all 12360
all 12361
all 12362
subst 12363 527 0 2189 2189
mp 12241 12351 12364
s 6
* 12366 127
s 12367
= 680 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 112
= 379 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
subst 12381 527 0 2189 2189
mp 12234 12365 12382
subst 2261 5 51 12383 4239
= 12157 1
* 4256 51
= 12386 1
* 51 51
+ 12388 12388
= 12389 1
+ 51 12388
= 12391 231
spec 56 51 2189
refl 12391
law 12394
subst 12392 12388 51 12393 12395
+ 1 12388
= 12389 12397
refl 12389
law 12399
subst 12398 12388 51 12393 12400
subst 12390 12391 4256 12396 12401
spec 4607 51 4614
subst 12387 12389 4256 12402 12403
= 12157 52
refl 12157
law 12406
subst 12405 749 4256 4486 12407
subst 12385 12386 4256 12404 12408
subst 12221 51 5 12384 12409
subst 12160 51 1 12220 12410
mp 12158 12159 12411
intro 12412
mp 11795 2189 12413
intro 12414
mp 11791 12156 12415
intro 12416
dne 12417
subst 754 13 127 11789 12418
mp 11357 2189 12419
intro 12420
gen 12421
mp 11321 11353 12422
intro 12423
dne 12424
intro 12425
mp 11243 2189 2189
intro 12427
intro 12428
mp 11245 2189 12429
intro 12430
dne 12431
mp 11243 12426 12432
intro 12433
mp 11228 2189 2189
intro 12435
intro 12436
mp 11245 2189 12437
intro 12438
dne 12439
mp 11228 12434 12440
intro 12441
mp 11246 2189 2189
intro 12443
intro 12444
mp 11248 2189 12445
intro 12446
dne 12447
mp 11246 12442 12448
intro 12449
mp 905 2189 2189
intro 12451
intro 12452
mp 11248 2189 12453
intro 12454
dne 12455
mp 905 12450 12456
intro 12457
mp 11249 12458 2189
mp 11304 2189 12459
intro 12460
gen 12461
mp 11251 2189 12462
intro 12463
dne 12464
mp 11300 2189 12465
intro 12466
gen 12467
mp 11254 2189 12468
intro 12469
dne 12470
mp 11296 2189 12471
intro 12472
gen 12473
mp 11257 11292 12474
intro 12475
dne 12476
mp 754 2189 12477
intro 12478
mp 11149 11203 12479
intro 12480
dne 12481
intro 12482
intro 12483
intro 12484
intro 12485
gen 12486
gen 12487
intro 12488
gen 12489
mp 11108 11147 12490
intro 12491
intro 12492
intro 12493
gen 12494
gen 12495
gen 12496
mp 1232 11099 12497
intro 12498
+ 0 12388
= 12500 1
+ 0 51
spec 3 51 2189
= 12500 2
refl 12500
law 12505
subst 12504 12388 51 12393 12506
subst 12501 12502 51 12503 12507
s 12500
+ 12509 1
= 12510 952
imp 12511 89
all 12512
imp 12513 89
+ 957 12500
= 112 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
= 7 1454
imp 12523 89
all 12524
imp 12525 89
+ 12226 5
= 127 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
imp 12534 104
imp 12234 12535
= 169 1905
imp 12537 89
all 12538
imp 12539 89
+ 12253 17
= 379 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12540 12546
imp 12547 89
imp 12261 104
imp 12548 12549
all 12550
= 169 399
imp 12552 89
all 12553
imp 12554 89
+ 1517 17
= 527 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12555 12561
imp 12562 89
imp 1525 104
imp 12563 12564
all 12565
all 12566
= 534 477
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 475 12572
imp 12573 89
= 534 632
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 631 12579
imp 12580 89
imp 12581 104
imp 12574 12582
all 12583
all 12584
all 12585
spec 645 17 2189
spec 12586 5 12587
spec 12567 51 12588
spec 12551 1 12589
spec 12536 12500 12590
mp 965 12591 2189
+ 0 0
= 12593 0
= 2 0
imp 12595 89
all 12596
imp 12597 89
= 875 2027
imp 12599 89
all 12600
imp 12601 89
+ 2032 51
= 527 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12602 12608
imp 12609 89
= 7 994
imp 12611 89
all 12612
imp 12613 89
+ 999 5
= 127 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12614 12620
imp 12621 89
+ 5 12388
s 12623
+ 12624 1
= 12625 1454
imp 12626 89
all 12627
imp 12628 89
+ 12226 12623
= 127 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12622 12637
imp 12610 12638
imp 12610 12639
imp 12594 12640
imp 12598 12641
= 875 1611
imp 12643 89
all 12644
imp 12645 89
+ 1616 51
= 534 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
= 7647 1905
imp 12655 89
all 12656
imp 12657 89
+ 12253 7645
= 379 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12658 12664
imp 12665 89
imp 7443 12666
imp 7887 12667
imp 12654 12668
imp 12594 12669
imp 12598 12670
all 12671
= 680 1332
imp 12673 89
all 12674
imp 12675 89
+ 1337 112
= 705 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
= 169 1332
imp 12685 89
all 12686
imp 12687 89
+ 1337 17
= 705 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
= 831 2448
imp 12697 89
all 12698
imp 12699 89
* 1 2448
+ 12701 829
= 527 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12700 12707
imp 12708 89
imp 7873 12709
imp 12696 12710
imp 12684 12711
imp 12594 12712
imp 12598 12713
all 12714
all 12715
= 7734 0
= 680 2409
imp 12718 89
all 12719
imp 12720 89
+ 2414 112
= 782 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 12721 12727
imp 12728 89
* 576 705
s 12730
= 169 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 17
= 782 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
= 831 2496
imp 12745 89
all 12746
imp 12747 89
+ 7423 829
= 534 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
imp 7899 12756
imp 12744 12757
imp 12729 12758
imp 12717 12759
imp 12598 12760
all 12761
all 12762
all 12763
spec 949 0 2189
spec 12764 0 12765
spec 12716 51 12766
spec 12672 51 12767
spec 12642 0 12768
spec 92 0 2189
mp 12598 12769 12770
add0 0
law 12772
mp 12594 12771 12773
mp 890 12774 2189
mp 890 12775 2189
mp 905 12776 2189
mp 12522 12592 12777
subst 104 12500 51 12508 12778
intro 12779
intro 12780
intro 12781
intro 12782
gen 12783
gen 12784
gen 12785
gen 12786
gen 12787
mp 975 12499 12788
intro 12789
= 7 576
imp 12791 89
all 12792
imp 12793 89
s 168
* 12795 112
s 12796
= 7 12797
imp 12798 89
all 12799
imp 12800 89
* 1 12797
+ 12802 5
= 127 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12801 12808
imp 12809 89
imp 12810 754
all 12811
imp 12794 12812
imp 864 12813
all 12814
= 2 298
imp 12816 89
all 12817
imp 12818 89
= 7 892
imp 12820 89
all 12821
imp 12822 89
+ 897 5
= 112 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12823 12829
imp 12830 89
imp 12831 754
all 12832
imp 12819 12833
ind 864
= 169 994
imp 12836 89
all 12837
imp 12838 89
+ 999 17
= 127 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12839 12845
imp 12846 89
imp 12622 104
imp 12847 12848
= 169 877
imp 12850 89
all 12851
imp 12852 89
+ 882 17
= 379 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 7443 104
imp 12861 12862
all 12863
spec 12567 0 12588
spec 12864 1 12865
spec 12849 0 12866
mp 12831 12867 2189
mp 905 12868 2189
subst 5743 1 0 12869 6520
* 749 0
= 12871 0
= 750 0
imp 12873 89
spec 12874 0 2189
= 12871 1
* 4256 0
mul0 4256
law 12878
= 12871 7977
refl 12871
law 12881
subst 12880 749 4256 4486 12882
subst 12876 12877 0 12879 12883
mp 12872 12875 12884
intro 12885
subst 754 0 1 12870 12886
intro 12887
gen 12888
intro 12889
mp 12834 12835 12890
= 169 578
imp 12892 89
all 12893
imp 12894 89
spec 11188 127 11189
mp 12895 12896 2189
= 7 12731
imp 12898 89
all 12899
imp 12900 89
+ 12736 5
= 782 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12901 12907
imp 12908 89
imp 12909 89
all 12910
= 7 1372
imp 12912 89
all 12913
imp 12914 89
+ 1377 5
= 789 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12915 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
= 1130 333
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 322 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
all 12936
spec 350 534 2189
spec 12937 527 12938
spec 12926 17 12939
imp 6050 89
all 12941
spec 11339 5 11352
* 1349 534
s 12944
= 7 12945
imp 12946 89
all 12947
imp 12948 89
* 1 12945
+ 12950 5
= 705 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12949 12956
imp 12957 89
imp 12958 89
all 12959
spec 5718 127 5731
+ 1 69
= 831 1352
imp 12963 89
all 12964
imp 12965 89
+ 1357 829
= 705 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
= 988 1352
imp 12975 89
all 12976
imp 12977 89
+ 1357 379
= 705 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12978 12984
imp 12985 89
* 8288 705
s 12987
= 8107 12988
imp 12989 89
all 12990
imp 12991 89
* 1 12988
+ 12993 527
= 782 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12992 12999
imp 13000 89
= 7 12988
imp 13002 89
all 13003
imp 13004 89
+ 12993 5
= 782 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
imp 13005 13011
imp 13012 89
imp 13013 10892
imp 13001 13014
= 169 1570
imp 13016 89
all 13017
imp 13018 89
+ 1575 17
= 789 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13019 13025
imp 13026 89
= 7 1570
imp 13028 89
all 13029
imp 13030 89
+ 1575 5
= 789 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13031 13037
imp 13038 89
imp 13039 104
imp 13027 13040
all 13041
spec 7022 578 7043
spec 13042 127 13043
spec 13015 12962 13044
mp 12986 13045 2189
* 576 789
s 13047
= 169 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 17
= 1130 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
* 1349 789
s 13062
= 680 13063
imp 13064 89
all 13065
imp 13066 89
* 1 13063
+ 13068 112
= 1130 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13067 13074
imp 13075 89
= 4554 705
= 4511 782
imp 13078 89
all 13079
imp 13080 89
= 11810 789
imp 13082 89
all 13083
imp 13084 89
+ 527 127
= 13086 782
* 1366 1130
s 13088
= 577 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 127
= 1013 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
* 1366 705
s 13103
= 7 13104
imp 13105 89
all 13106
imp 13107 89
* 1 13104
+ 13109 5
= 782 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13108 13115
imp 13116 89
= 8968 12988
imp 13118 89
all 13119
imp 13120 89
+ 12993 8966
= 782 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13121 13127
imp 13128 89
imp 13117 13129
imp 1145 13130
imp 13102 13131
imp 13087 13132
imp 13085 13133
= 7810 1130
imp 13135 89
all 13136
imp 13137 89
+ 534 379
= 13139 789
* 1567 1013
s 13141
= 988 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 379
= 1020 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
* 1349 1013
s 13156
= 169 13157
imp 13158 89
all 13159
imp 13160 89
* 1 13157
+ 13162 17
= 1020 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 13161 13168
imp 13169 89
* 1567 782
s 13171
= 7 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 5
= 789 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
+ 5 10440
s 13186
+ 13187 1
= 13188 1570
imp 13189 89
all 13190
imp 13191 89
+ 1575 13186
= 789 13193
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 13192 13198
imp 13199 89
imp 13185 13200
imp 13170 13201
imp 13155 13202
imp 13140 13203
imp 13138 13204
all 13205
= 5819 1013
imp 13207 89
all 13208
imp 13209 89
+ 705 527
= 13211 1130
* 1584 1020
s 13213
= 680 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 112
= 1632 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
* 1366 1020
s 13228
= 169 13229
imp 13230 89
all 13231
imp 13232 89
* 1 13229
+ 13234 17
= 1632 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13233 13240
imp 13241 89
* 1584 789
s 13243
= 7 13244
imp 13245 89
all 13246
imp 13247 89
* 1 13244
+ 13249 5
= 1130 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13248 13255
imp 13256 89
= 831 5956
imp 13258 89
all 13259
imp 13260 89
+ 5961 829
= 1130 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13261 13267
imp 13268 89
imp 13257 13269
imp 13242 13270
imp 13227 13271
imp 13212 13272
imp 13210 13273
all 13274
all 13275
= 8087 1020
imp 13277 89
all 13278
imp 13279 89
+ 782 112
= 13281 1013
* 1409 1632
s 13283
= 680 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 112
= 1639 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
* 1409 1130
s 13298
= 7 13299
imp 13300 89
all 13301
imp 13302 89
* 1 13299
+ 13304 5
= 1013 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13303 13310
imp 13311 89
= 831 5983
imp 13313 89
all 13314
imp 13315 89
+ 5988 829
= 1013 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13316 13322
imp 13323 89
imp 13312 13324
imp 1663 13325
imp 13297 13326
imp 13282 13327
imp 13280 13328
all 13329
all 13330
all 13331
imp 2045 5926
imp 11575 13333
all 13334
all 13335
all 13336
all 13337
spec 13338 379 2189
spec 13332 112 13339
spec 13276 17 13340
spec 13206 5 13341
spec 13134 1 13342
= 8107 1584
imp 13344 89
all 13345
imp 13346 89
= 8230 6
imp 13348 89
all 13349
imp 13350 89
= 11810 5
imp 13352 89
all 13353
imp 13354 89
imp 13351 13355
spec 267 379 2189
spec 13356 705 13357
mp 13347 13358 2189
mp 13081 13343 13359
mp 13077 13360 2189
mp 13076 13361 2189
mp 13061 13362 2189
mp 12958 13363 2189
mp 12974 13046 13364
subst 11018 127 12962 13365 11020
= 750 363
imp 13367 89
all 13368
imp 13369 89
spec 11801 69 11804
imp 13117 754
= 4511 1584
imp 13373 89
all 13374
imp 13375 89
= 4511 1349
imp 13377 89
all 13378
imp 13379 89
imp 8238 13355
imp 11855 13381
= 7810 17
imp 13383 89
all 13384
imp 13385 89
imp 108 11863
imp 13386 13387
all 13388
spec 125 379 2189
spec 13389 578 13390
spec 13382 1567 13391
spec 102 379 2189
mp 13380 13392 13393
mp 13347 13394 2189
mp 13376 2189 13395
spec 13372 1 13396
mp 12958 13397 2189
mp 754 13371 13398
imp 10369 89
= 750 1247
imp 13401 89
all 13402
imp 13403 89
imp 11304 13404
= 750 69
imp 13406 89
all 13407
imp 13408 89
imp 11296 13409
all 13410
spec 264 749 2189
spec 13411 17 13412
spec 13405 5 13413
= 7 13089
imp 13415 89
all 13416
imp 13417 89
+ 13094 5
= 1013 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 754
imp 11809 13427
imp 13085 13428
imp 8159 11923
all 13430
spec 13431 379 2189
spec 13429 17 13432
mp 13081 13433 13359
= 0 379
imp 13435 89
spec 8210 379 8211
spec 97 379 2189
mp 7418 13437 13438
subst 191 0 379 2189 8280
mp 10369 2189 13440
intro 13441
mp 13436 13439 13442
mp 10374 13434 13443
mp 13076 13444 2189
mp 11300 13414 13445
mp 13370 2189 13446
intro 13447
* 5 17
= 1 363
= 253 4617
spec 66 17 2189
spec 13451 5 13452
refl 69
law 13454
subst 13450 69 13449 13453 13455
= 750 148
imp 13457 89
all 13458
imp 13459 89
imp 11300 13460
spec 13411 5 13412
spec 13461 17 13462
= 128 782
imp 13464 89
all 13465
imp 13466 89
imp 1675 754
imp 10336 13468
imp 1011 13469
spec 13431 112 2189
spec 13470 5 13471
= 1 13086
+ 1 527
= 4511 13474
spec 15 379 2189
spec 13475 112 13476
refl 4554
law 13478
subst 13473 4554 4532 13477 13479
= 4532 4532
+ 127 527
= 128 13482
imp 13483 89
spec 13484 379 2189
refl 4532
law 13486
mp 13481 13485 13487
intro 13488
subst 8052 4532 4554 13480 13489
subst 8052 4554 705 2189 13490
mp 13467 13472 13491
= 782 1
= 6709 127
subst 8965 379 0 2189 9333
spec 3 112 2189
subst 13494 0 379 13495 13496
subst 13473 4554 705 2189 13479
subst 13493 4554 112 13497 13498
subst 244 705 112 13499 2189
mp 374 13492 13500
mp 13061 13501 2189
mp 11296 13463 13502
subst 754 13449 69 13456 13503
mp 13370 2189 13504
intro 13505
mp 13400 13448 13506
intro 13507
dne 13508
mp 13370 13399 13509
subst 754 12962 127 13366 13510
mp 11357 2189 13511
intro 13512
gen 13513
mp 12960 12961 13514
intro 13515
dne 13516
mp 11304 2189 13517
intro 13518
gen 13519
mp 12942 12943 13520
intro 13521
dne 13522
mp 11300 2189 13523
intro 13524
gen 13525
mp 12911 12940 13526
intro 13527
dne 13528
mp 11296 2189 13529
intro 13530
gen 13531
mp 747 12897 13532
intro 13533
dne 13534
intro 13535
gen 13536
intro 13537
intro 13538
gen 13539
mp 12815 12891 13540
intro 13541
intro 13542
intro 13543
intro 13544
gen 13545
gen 13546
gen 13547
gen 13548
gen 13549
mp 874 12790 13550
intro 13551
= 2246 6705
imp 13553 89
all 13554
imp 13555 89
= 2246 17
imp 13557 89
all 13558
= 4351 780
imp 13560 89
all 13561
imp 13562 89
= 4428 6705
spec 13561 8 2189
* 379 18
= 13566 1
+ 10440 5634
= 13568 1
+ 112 2246
+ 127 5634
= 13571 128
refl 13570
law 13573
subst 13572 2246 17 2189 13574
+ 1 5634
= 13568 13576
refl 4429
law 13578
subst 13577 1247 112 2189 13579
subst 13569 13570 6705 13575 13580
* 379 25
+ 10440 4351
= 13582 13583
spec 4359 5 4360
spec 13584 1 13585
subst 13567 4429 6705 13581 13586
mp 13564 13565 13587
intro 13588
mp 13563 2189 13589
intro 13590
gen 13591
mp 13559 2189 13592
intro 13593
dne 13594
mp 13556 2189 13595
intro 13596
gen 13597
mp 256 2189 13598
intro 13599
dne 13600
intro 13601
intro 13602
gen 13603
gen 13604
gen 13605
mp 744 13552 13606
intro 13607
imp 378 283
imp 244 13609
all 13610
+ 8182 1
= 13612 5
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13619 89
imp 244 13620
imp 13621 89
imp 13622 89
all 13623
+ 527 112
+ 13625 1
= 13626 5
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 286 13631
imp 13632 89
imp 13633 89
imp 244 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
spec 296 113 2189
spec 13639 5 13640
* 578 5
s 13642
= 577 13643
imp 13644 89
all 13645
imp 13646 89
* 1 13643
+ 13648 127
= 17 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13647 13654
imp 13655 89
= 169 534
imp 13657 89
all 13658
imp 13659 89
imp 5715 340
imp 13660 13661
all 13662
all 13663
imp 13664 89
imp 13656 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 714 665
imp 698 13674
all 13675
all 13676
imp 13677 89
all 13678
imp 11290 283
imp 244 13680
all 13681
imp 5715 665
imp 13660 13683
all 13684
all 13685
imp 13686 89
all 13687
imp 13688 89
imp 10891 13689
imp 13682 13690
imp 244 13691
imp 12923 665
imp 526 13693
all 13694
all 13695
imp 13696 89
all 13697
imp 13698 89
imp 13355 13699
imp 286 13700
imp 244 13701
all 13702
= 1130 536
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 533 13708
imp 13709 89
imp 13710 665
imp 526 13711
all 13712
all 13713
imp 13714 89
all 13715
imp 13716 89
imp 11863 13717
imp 286 13718
imp 244 13719
all 13720
all 13721
spec 678 127 2189
spec 13722 112 13723
spec 13703 17 13724
spec 13692 1 13725
mp 244 13726 2189
mp 13611 13727 2189
= 775 8182
imp 13729 89
all 13730
imp 13731 89
= 4511 13625
imp 13733 89
all 13734
imp 13735 89
imp 13630 10891
imp 13736 13737
= 11810 17
imp 13739 89
all 13740
imp 13741 89
imp 108 13355
imp 13742 13743
all 13744
spec 125 127 2189
spec 13745 4270 13746
spec 13738 1 13747
= 4270 4270
spec 13730 5 2189
mp 13749 13750 8186
intro 13751
mp 13732 13748 13752
mp 13616 13753 2189
mp 8052 13728 13754
* 1349 5
s 13756
= 988 13757
imp 13758 89
all 13759
imp 13760 89
* 1 13757
+ 13762 379
= 17 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13761 13768
imp 13769 89
= 169 705
imp 13771 89
all 13772
imp 13773 89
imp 12923 340
imp 13774 13775
all 13776
all 13777
imp 13778 89
imp 13770 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
* 578 112
s 13788
= 577 13789
imp 13790 89
all 13791
imp 13792 89
* 1 13789
+ 13794 127
= 5 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13793 13800
imp 13801 89
= 127 1212
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 1210 13807
imp 13808 89
= 112 1212
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 1210 13814
imp 13815 89
imp 13809 13816
imp 13660 13817
all 13818
all 13819
imp 13820 89
imp 13802 13821
imp 13822 89
imp 13823 89
all 13824
imp 11290 431
imp 244 13826
all 13827
imp 8249 512
imp 244 13829
all 13830
* 1349 127
s 13832
= 169 13833
imp 13834 89
all 13835
imp 13836 89
* 1 13833
+ 13838 17
= 5 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
= 379 536
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 533 13851
imp 13852 89
imp 13853 550
imp 13774 13854
all 13855
all 13856
imp 13857 89
imp 13846 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 279 13863
imp 13831 13864
imp 508 13865
imp 279 383
imp 244 13867
all 13868
= 5 12556
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 12555 13874
imp 13875 89
= 527 707
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 704 13881
imp 13882 89
= 112 707
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 704 13888
imp 13889 89
imp 13883 13890
imp 526 13891
all 13892
all 13893
imp 13894 89
imp 13876 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 378 13900
imp 13869 13901
imp 374 13902
all 13903
spec 566 1 2189
spec 565 5 13905
spec 13904 112 13906
spec 13866 17 13907
mp 240 13908 2189
mp 13828 13909 2189
= 13626 17
imp 13911 89
all 13912
imp 13913 89
= 113 13625
imp 13915 89
all 13916
imp 13917 89
= 128 8866
imp 13919 89
all 13920
imp 13921 89
+ 8866 1
= 13923 5
imp 13924 89
all 13925
imp 13926 89
imp 13927 650
imp 13922 13928
spec 8055 8182 8056
spec 13929 5 13930
= 8189 8182
spec 13916 379 2189
+ 1 112
= 113 13934
spec 15 17 2189
spec 13935 379 13936
mp 13932 13933 13937
intro 13938
mp 13918 13931 13939
mp 13914 13940 2189
mp 117 13910 13941
* 1366 5
s 13943
= 8107 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 527
= 17 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
= 169 782
imp 13958 89
all 13959
imp 13960 89
imp 11336 340
imp 13961 13962
all 13963
all 13964
imp 13965 89
imp 13957 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
spec 13972 1 2189
imp 5715 13816
imp 13660 13976
all 13977
all 13978
imp 13979 89
imp 13802 13980
imp 13981 89
spec 13782 17 2189
mp 13802 2189 2189
= 379 11161
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 11159 13989
imp 13990 89
= 127 11161
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 11159 13996
imp 13997 89
imp 13991 13998
imp 10685 13999
= 379 707
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 704 14005
imp 14006 89
imp 13883 14007
imp 13961 14008
all 14009
spec 14010 5 2189
spec 14000 1 14011
mp 13660 14012 2189
imp 6050 13991
imp 10685 14014
imp 11336 13883
imp 13961 14016
all 14017
spec 14018 5 2189
spec 14015 1 14019
mp 13660 14020 2189
mp 5715 14021 2189
mp 13809 14013 14022
intro 14023
intro 14024
gen 14025
gen 14026
mp 13979 13984 14027
intro 14028
mp 13982 13983 14029
intro 14030
mp 13784 13975 14031
intro 14032
intro 14033
mp 13820 2189 2189
intro 14035
intro 14036
mp 13822 2189 14037
intro 14038
dne 14039
mp 13820 14034 14040
intro 14041
intro 13984
intro 14043
mp 13822 2189 14044
intro 14045
dne 14046
mp 13802 14042 14047
intro 14048
mp 13823 14049 2189
mp 13974 2189 14050
intro 14051
gen 14052
mp 13825 13942 14053
intro 14054
dne 14055
mp 13787 2189 14056
intro 14057
gen 14058
mp 13679 13755 14059
intro 14060
dne 14061
intro 14062
mp 13616 2189 2189
intro 14064
intro 14065
mp 13618 2189 14066
intro 14067
dne 14068
mp 13616 14063 14069
intro 14070
mp 13611 2189 2189
intro 14072
intro 14073
mp 13618 2189 14074
intro 14075
dne 14076
mp 13611 14071 14077
intro 14078
mp 13619 2189 2189
intro 14080
intro 14081
mp 13621 2189 14082
intro 14083
dne 14084
mp 13619 14079 14085
intro 14086
mp 244 2189 2189
intro 14088
intro 14089
mp 13621 2189 14090
intro 14091
dne 14092
mp 244 14087 14093
intro 14094
mp 13622 14095 2189
mp 13673 2189 14096
intro 14097
gen 14098
mp 13624 13641 14099
intro 14100
dne 14101
gen 14102
gen 14103
gen 14104
gen 14105
mp 731 13608 14106
intro 14107
= 169 127
imp 14109 89
all 14110
imp 14111 89
imp 714 13816
imp 14112 14113
all 14114
all 14115
imp 14116 89
all 14117
imp 14118 89
imp 279 14119
all 14120
= 25 17
imp 14122 89
all 14123
imp 14124 89
spec 14120 5 2189
spec 92 5 2189
mp 14125 14126 14127
intro 14128
= 169 576
imp 14130 89
all 14131
imp 14132 89
imp 14133 14113
all 14134
all 14135
imp 14136 89
all 14137
imp 14138 89
imp 438 14139
imp 14120 14140
all 14141
= 169 0
imp 14143 89
all 14144
imp 14145 89
imp 14146 666
all 14147
all 14148
imp 14149 89
all 14150
imp 14151 89
imp 8208 14152
ind 14120
= 0 333
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 322 14159
imp 14160 89
imp 1219 14161
imp 14146 14162
all 14163
all 14164
spec 14150 0 2189
= 169 17
imp 14167 89
all 14168
imp 14169 89
spec 181 5 2189
= 680 0
imp 14172 89
all 14173
imp 14174 89
imp 97 11052
imp 14175 14176
= 577 17
imp 14178 89
all 14179
imp 14180 89
imp 108 8042
imp 14181 14182
all 14183
spec 125 6 2189
spec 14184 0 14185
spec 14177 5 14186
mp 14146 14187 2189
mp 8208 14188 8213
mp 14170 14171 14189
intro 14190
dne 14191
intro 14192
intro 14193
gen 14194
gen 14195
mp 14165 14166 14196
intro 14197
intro 14198
mp 14153 14154 14199
mp 279 2189 2189
imp 5715 550
imp 12895 14202
all 14203
all 14204
imp 14205 89
all 14206
imp 14207 89
imp 11168 89
all 14209
imp 714 89
all 14211
imp 14212 89
= 782 333
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 322 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
all 14223
spec 350 379 2189
spec 14224 127 14225
spec 14213 5 14226
= 169 1349
imp 14228 89
all 14229
imp 14230 89
imp 12923 13890
imp 14231 14232
all 14233
all 14234
imp 14235 89
all 14236
imp 14237 89
* 576 379
s 14239
= 169 14240
imp 14241 89
all 14242
imp 14243 89
* 1 14240
+ 14245 17
= 5 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 14244 14251
imp 14252 89
imp 14007 13890
imp 698 14254
all 14255
all 14256
imp 14257 89
imp 14253 14258
imp 14259 89
imp 14260 89
all 14261
= 59 527
imp 14263 89
all 14264
imp 14265 89
imp 11290 14266
imp 244 14267
all 14268
= 169 815
imp 14270 89
all 14271
imp 14272 89
+ 820 17
= 5 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14273 14279
imp 14280 89
= 527 5708
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 5706 14286
imp 14287 89
= 112 5708
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 5706 14293
imp 14294 89
imp 14288 14295
imp 13660 14296
all 14297
all 14298
imp 14299 89
imp 14281 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 11290 14305
imp 14269 14306
imp 10336 14307
= 59 534
imp 14309 89
all 14310
imp 14311 89
imp 279 14312
imp 244 14313
all 14314
= 5 7910
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 7908 14320
imp 14321 89
= 534 12916
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 12915 14327
imp 14328 89
= 112 12916
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 12915 14334
imp 14335 89
imp 14329 14336
imp 526 14337
all 14338
all 14339
imp 14340 89
imp 14322 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 8249 14346
imp 14315 14347
imp 10374 14348
all 14349
= 705 536
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 533 14355
imp 14356 89
imp 14357 550
imp 526 14358
all 14359
all 14360
imp 14361 89
imp 522 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 279 14367
imp 515 14368
imp 508 14369
all 14370
all 14371
spec 566 5 2189
spec 14372 112 14373
spec 14350 17 14374
spec 14308 1 14375
mp 374 14376 2189
imp 1496 14266
imp 244 14378
spec 14379 1 2189
mp 244 14380 2189
= 128 527
imp 14382 89
all 14383
imp 14384 89
imp 8052 108
imp 748 14386
spec 125 1 2189
spec 124 112 14388
spec 14387 379 14389
mp 378 14390 2189
mp 14385 14391 2189
mp 8249 14381 14392
intro 14393
intro 14394
gen 14395
mp 386 14377 14396
= 11810 127
imp 14398 89
all 14399
imp 14400 89
= 25 705
imp 14402 89
all 14403
imp 14404 89
imp 11863 108
imp 14405 14406
spec 124 527 14388
spec 14407 112 14408
* 576 534
s 14410
= 7 14411
imp 14412 89
all 14413
imp 14414 89
* 1 14411
+ 14416 5
= 705 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14415 14422
imp 14423 89
= 8 705
imp 14425 89
all 14426
imp 14427 89
imp 14424 14428
imp 5715 11781
all 14430
imp 5725 5827
all 14432
all 14433
spec 571 527 2189
spec 14434 379 14435
spec 14431 17 14436
spec 14429 1 14437
mp 11168 14438 2189
mp 1496 14409 14439
mp 14401 14440 2189
mp 378 14397 14441
= 169 1366
imp 14443 89
all 14444
imp 14445 89
imp 11336 14295
imp 14446 14447
all 14448
all 14449
imp 14450 89
all 14451
imp 14452 89
spec 14451 1 2189
= 5 379
imp 14455 89
= 680 534
imp 14457 89
all 14458
imp 14459 89
= 527 5850
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 5848 14465
imp 14466 89
= 127 5850
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 5848 14472
imp 14473 89
imp 14467 14474
imp 14460 14475
= 379 12916
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 12915 14481
imp 14482 89
imp 14329 14483
imp 13774 14484
all 14485
spec 14486 5 2189
spec 14476 1 14487
mp 698 14488 2189
imp 7018 14467
imp 14460 14490
imp 8366 14329
imp 13774 14492
all 14493
spec 14494 5 2189
spec 14491 1 14495
mp 698 14496 2189
mp 12923 14497 2189
mp 14007 14489 14498
intro 14499
spec 11192 379 11193
spec 11188 379 11189
mp 14231 14502 2189
mp 11176 14501 14503
mp 14456 14504 2189
mp 698 14500 14505
mp 13890 2189 14506
intro 14507
* 6 705
s 14509
= 169 14510
imp 14511 89
all 14512
imp 14513 89
* 1 14510
+ 14515 17
= 127 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 14514 14521
imp 14522 89
subst 2261 5 379 2189 4239
* 1349 782
s 14525
= 7 14526
imp 14527 89
all 14528
imp 14529 89
* 1 14526
+ 14531 5
= 789 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14530 14537
imp 14538 89
= 127 13110
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 13108 14544
imp 14545 89
= 577 14526
imp 14547 89
all 14548
imp 14549 89
+ 14531 127
= 789 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14550 14556
imp 14557 89
* 1366 789
s 14559
= 988 14560
imp 14561 89
all 14562
imp 14563 89
* 1 14560
+ 14565 379
= 1130 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
= 7 14560
imp 14574 89
all 14575
imp 14576 89
+ 14565 5
= 1130 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14577 14583
imp 14584 89
= 127 1
imp 14585 14586
imp 14573 14587
* 1567 1130
s 14589
= 169 14590
imp 14591 89
all 14592
imp 14593 89
* 1 14590
+ 14595 17
= 1013 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14594 14601
imp 14602 89
= 7 14590
imp 14604 89
all 14605
imp 14606 89
+ 14595 5
= 1013 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14607 14613
imp 14614 89
imp 14615 104
imp 14603 14616
all 14617
spec 11444 379 11465
spec 14618 112 14619
spec 14588 1 14620
mp 14558 14621 2189
mp 14539 14622 2189
subst 14546 112 1 14623 2189
intro 14624
subst 8965 379 5 14524 9333
subst 12216 5 379 14626 2189
mp 14539 14625 14627
subst 14523 379 5 14524 14628
mp 13890 2189 14629
intro 14630
mp 14456 14508 14631
intro 14632
dne 14633
intro 14634
intro 14635
gen 14636
gen 14637
mp 14235 14454 14638
intro 14639
intro 14640
mp 14257 2189 2189
intro 14642
intro 14643
mp 14259 2189 14644
intro 14645
dne 14646
mp 14257 14641 14647
intro 14648
mp 14253 2189 2189
intro 14650
intro 14651
mp 14259 2189 14652
intro 14653
dne 14654
mp 14253 14649 14655
intro 14656
mp 14260 14657 2189
mp 14453 2189 14658
intro 14659
gen 14660
mp 14262 14442 14661
intro 14662
dne 14663
mp 14238 2189 14664
intro 14665
gen 14666
mp 14210 14227 14667
intro 14668
dne 14669
mp 14208 2189 14670
intro 14671
gen 14672
mp 14118 14201 14673
intro 14674
dne 14675
intro 14676
= 25 168
imp 14678 89
all 14679
imp 14680 89
imp 186 108
imp 14681 14682
spec 124 193 14388
spec 14683 17 14684
spec 102 1 2189
mp 102 14685 14686
mp 438 14687 2189
mp 279 14677 14688
intro 14689
intro 14690
gen 14691
mp 14142 14200 14692
mp 14121 14129 14693
intro 14694
intro 14695
intro 14696
gen 14697
gen 14698
gen 14699
gen 14700
mp 679 14108 14701
intro 14702
+ 485 5
= 14704 379
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 631 14709
imp 14710 89
+ 485 17
= 14712 379
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 475 14717
imp 14718 89
= 680 14240
imp 14720 89
all 14721
imp 14722 89
* 14240 1
+ 14724 112
= 14725 527
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
= 7 14240
imp 14733 89
all 14734
imp 14735 89
+ 14724 5
= 14737 527
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14736 14742
imp 14743 89
imp 14744 1254
imp 14732 14745
* 815 1
+ 14747 17
= 14748 534
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14273 14753
imp 14754 89
+ 14747 5
= 14756 534
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 819 14761
imp 14762 89
imp 14763 104
imp 14755 14764
all 14765
= 602 705
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 601 14771
imp 14772 89
= 304 705
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 302 14778
imp 14779 89
imp 14780 104
imp 14773 14781
all 14782
all 14783
spec 621 127 2189
spec 14784 317 14785
spec 14766 5 14786
spec 14746 1 14787
+ 14245 5
= 527 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14736 14794
imp 14795 89
imp 14796 14744
* 529 1
+ 14798 5
= 14799 534
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 533 14804
imp 14805 89
imp 543 14806
all 14807
= 705 333
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 322 14813
imp 14814 89
= 324 705
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 322 14820
imp 14821 89
imp 14815 14822
all 14823
all 14824
spec 626 127 2189
spec 14825 112 14826
spec 14808 17 14827
spec 14797 5 14828
mp 484 14829 2189
mp 14719 14788 14830
spec 14797 1 14828
mp 639 14832 2189
mp 14711 14831 14833
intro 14834
intro 14835
gen 14836
gen 14837
gen 14838
gen 14839
gen 14840
mp 646 14703 14841
intro 14842
mp 322 2189 2189
intro 14844
intro 14845
mp 339 2189 14846
intro 14847
dne 14848
mp 322 2189 14849
mp 337 2189 2189
intro 14851
intro 14852
mp 339 2189 14853
intro 14854
dne 14855
spec 14714 1 2189
* 443 5
+ 14858 17
= 14859 1
subst 11018 127 333 2189 11020
= 14859 42
= 485 476
spec 66 318 2189
spec 14863 1 14864
refl 324
law 14866
subst 14862 323 332 14865 14867
subst 14860 333 127 14861 14868
mp 325 14857 14869
intro 14870
mp 14716 2189 14871
intro 14872
gen 14873
mp 336 14856 14874
intro 14875
dne 14876
mp 328 14850 14877
intro 14878
intro 14879
gen 14880
gen 14881
gen 14882
gen 14883
mp 627 14843 14884
intro 14885
imp 588 89
all 14887
+ 583 17
= 584 14889
= 6709 13934
imp 14891 10656
spec 11012 17 11013
spec 14892 583 14893
* 578 17
+ 14895 127
= 14896 1
* 578 1
+ 14898 112
+ 14895 112
= 14899 14900
imp 279 1254
imp 121 14902
spec 214 5 2189
spec 14903 1 14904
= 680 578
imp 14906 89
all 14907
imp 14908 89
= 577 1349
imp 14910 89
all 14911
imp 14912 89
+ 13642 112
= 14914 527
+ 14898 127
= 14916 527
imp 14917 204
imp 14915 14918
imp 14913 14919
= 988 1366
imp 14921 89
all 14922
imp 14923 89
+ 13756 127
= 14925 534
* 1349 1
+ 14927 379
= 14928 534
imp 14929 204
imp 14926 14930
imp 14924 14931
all 14932
= 8107 1567
imp 14934 89
all 14935
imp 14936 89
+ 13943 379
= 14938 705
* 1366 1
+ 14940 17
= 14941 705
imp 14942 204
imp 14939 14943
imp 14937 14944
all 14945
all 14946
= 577 1584
imp 14948 89
all 14949
imp 14950 89
* 1567 5
+ 14952 112
= 14953 782
* 1567 1
+ 14955 17
= 14956 782
imp 14957 204
imp 14954 14958
imp 14951 14959
all 14960
all 14961
all 14962
all 10943
spec 596 379 2189
spec 14964 127 14965
spec 14963 17 14966
spec 14947 112 14967
spec 14933 1 14968
spec 14920 5 14969
mp 14909 14970 2189
mp 588 14971 2189
mp 585 14972 2189
mp 108 14905 14973
= 988 1349
imp 14975 89
all 14976
imp 14977 89
= 14896 527
= 14899 527
imp 14980 279
imp 14979 14981
imp 14978 14982
= 8107 1366
imp 14984 89
all 14985
imp 14986 89
+ 13756 379
= 14988 534
+ 14927 127
= 14990 534
imp 14991 204
imp 14989 14992
imp 14987 14993
all 14994
= 8230 1567
imp 14996 89
all 14997
imp 14998 89
+ 13943 527
= 15000 705
imp 15001 14943
imp 14999 15002
all 15003
all 15004
spec 14963 112 14966
spec 15005 17 15006
spec 14995 5 15007
spec 14983 1 15008
mp 582 15009 2189
mp 585 15010 2189
mp 588 15011 2189
mp 204 14974 15012
subst 2261 5 1 15013 4239
subst 5743 1 5 15014 6520
refl 14889
law 15016
subst 14901 5 1 15015 15017
= 1 14914
refl 587
law 15020
subst 15019 587 379 2189 15021
subst 9020 587 14889 15018 15022
subst 14897 379 14889 15023 2189
mp 14890 14894 15024
mp 10636 2189 15025
intro 15026
gen 15027
mp 14888 2189 15028
intro 15029
dne 15030
mp 37 2189 15031
intro 15032
gen 15033
mp 605 2189 15034
intro 15035
dne 15036
intro 15037
mp 613 2189 2189
intro 15039
intro 15040
mp 615 2189 15041
intro 15042
dne 15043
mp 613 15038 15044
intro 15045
mp 302 2189 2189
intro 15047
intro 15048
mp 615 2189 15049
intro 15050
dne 15051
mp 302 15046 15052
intro 15053
mp 616 15054 2189
intro 15055
mp 606 2189 2189
intro 15057
intro 15058
mp 608 2189 15059
intro 15060
dne 15061
mp 606 15056 15062
intro 15063
mp 601 2189 2189
intro 15065
intro 15066
mp 608 2189 15067
intro 15068
dne 15069
mp 601 15064 15070
intro 15071
mp 609 15072 2189
intro 15073
intro 15074
gen 15075
gen 15076
gen 15077
gen 15078
mp 622 14886 15079
intro 15080
s 14896
+ 15082 1
= 15083 14896
imp 15084 89
all 15085
imp 15086 89
spec 181 584 2189
+ 14914 1
= 15089 14896
imp 15090 89
all 15091
imp 15092 89
= 15083 14914
imp 15094 89
all 15095
imp 15096 89
* 1349 112
+ 15098 379
s 15099
+ 15100 1
* 1349 17
+ 15102 127
= 15101 15103
imp 15104 89
all 15105
imp 15106 89
+ 15103 1
= 15108 5
imp 15109 89
all 15110
imp 15111 89
= 15101 5
imp 15113 89
all 15114
imp 15115 89
imp 15112 15116
imp 15107 15117
* 1366 127
+ 15119 527
s 15120
+ 15121 1
= 15122 17
imp 15123 89
all 15124
imp 15125 89
= 15122 5
imp 15127 89
all 15128
imp 15129 89
imp 108 15130
imp 15126 15131
all 15132
s 584
spec 125 15134 2189
spec 15133 587 15135
spec 15118 584 15136
+ 14895 578
+ 15138 1
= 15139 14914
imp 15140 89
all 15141
imp 15142 89
= 15083 15138
imp 15144 89
all 15145
imp 15146 89
+ 15098 1349
= 15101 15148
imp 15149 89
all 15150
imp 15151 89
+ 15148 1
= 15153 5
imp 15154 89
all 15155
imp 15156 89
imp 15157 15116
imp 15152 15158
+ 583 576
spec 15133 15160 15135
spec 15159 587 15161
+ 14895 576
+ 15163 1
= 15164 15138
imp 15165 89
all 15166
imp 15167 89
= 15083 15163
imp 15169 89
all 15170
imp 15171 89
+ 15098 578
= 15101 15173
imp 15174 89
all 15175
imp 15176 89
+ 15173 1
= 15178 5
imp 15179 89
all 15180
imp 15181 89
imp 15182 15116
imp 15177 15183
+ 583 298
spec 15133 15185 15135
spec 15184 15160 15186
= 15134 15185
= 15082 1
imp 15189 15116
spec 110 15134 2189
spec 15190 15185 15191
= 1 15163
addS 583 112
law 15194
refl 15185
law 15196
subst 15193 15185 15134 15195 15197
mp 15188 15192 15198
mp 15172 15187 15199
+ 14895 1
= 15201 14895
imp 15202 89
all 15203
imp 15204 89
+ 15098 1
= 15206 15098
imp 15207 89
all 15208
imp 15209 89
+ 15098 5
= 15178 15211
imp 15212 89
all 15213
imp 15214 89
imp 8104 15215
imp 15210 15216
+ 15119 1
= 15218 15119
imp 15219 89
all 15220
imp 15221 89
+ 15119 17
+ 15223 1
+ 15119 5
= 15224 15225
imp 15226 89
all 15227
imp 15228 89
imp 108 15229
imp 15222 15230
all 15231
* 1567 379
+ 15233 1
= 15234 112
imp 15235 89
all 15236
imp 15237 89
+ 15233 17
+ 15239 1
= 15240 135
imp 15241 89
all 15242
imp 15243 89
imp 108 15244
imp 15238 15245
all 15246
all 15247
spec 144 583 2189
spec 15248 583 15249
spec 15232 298 15250
spec 15217 576 15251
spec 92 583 2189
mp 15205 15252 15253
mp 582 15254 2189
mp 15168 15200 15255
mp 15147 15162 15256
+ 13642 1
= 15258 14914
imp 15259 89
all 15260
imp 15261 89
= 15139 13642
imp 15263 89
all 15264
imp 15265 89
= 15153 15102
imp 15267 89
all 15268
imp 15269 89
+ 15102 1
= 15271 5
imp 15272 89
all 15273
imp 15274 89
imp 15275 15157
imp 15270 15276
+ 15119 1366
+ 15278 1
= 15279 17
imp 15280 89
all 15281
imp 15282 89
= 15279 5
imp 15284 89
all 15285
imp 15286 89
imp 108 15287
imp 15283 15288
all 15289
spec 125 15160 2189
spec 15290 586 15291
spec 15277 587 15292
* 578 168
+ 15294 1
= 15295 13642
imp 15296 89
all 15297
imp 15298 89
= 15139 15294
imp 15300 89
all 15301
imp 15302 89
* 1349 298
= 15153 15304
imp 15305 89
all 15306
imp 15307 89
+ 15304 1
= 15309 5
imp 15310 89
all 15311
imp 15312 89
imp 15313 15157
imp 15308 15314
* 576 6
spec 15290 15316 15291
spec 15315 586 15317
= 15160 15316
= 15138 1
imp 15320 15157
spec 110 15160 2189
spec 15321 15316 15322
= 1 15294
mulS 576 5
law 15325
refl 15316
law 15327
subst 15324 15316 15160 15326 15328
mp 15319 15323 15329
mp 15303 15318 15330
= 988 578
imp 15332 89
all 15333
imp 15334 89
= 8107 1349
imp 15336 89
all 15337
imp 15338 89
= 15309 13756
imp 15340 89
all 15341
imp 15342 89
imp 11052 15343
imp 15339 15344
* 1366 17
+ 15346 1
= 15347 13943
imp 15348 89
all 15349
imp 15350 89
imp 108 15351
imp 11912 15352
all 15353
= 8424 112
imp 15355 89
all 15356
imp 15357 89
* 1567 17
+ 15359 1
= 15360 148
imp 15361 89
all 15362
imp 15363 89
imp 108 15364
imp 15358 15365
all 15366
all 15367
spec 157 576 2189
spec 15368 576 15369
spec 15354 6 15370
spec 15345 1 15371
spec 92 576 2189
mp 15335 15372 15373
mp 186 15374 2189
mp 15299 15331 15375
mp 15266 15293 15376
= 587 587
spec 15260 17 2189
mp 15378 15379 15021
intro 15380
mp 15262 15377 15381
mp 15143 15257 15382
mp 15097 15137 15383
= 587 584
= 14914 1
imp 15386 15112
spec 110 587 2189
spec 15387 584 15388
= 1 14896
refl 584
law 15391
subst 15390 584 379 2189 15392
subst 15386 379 584 15393 2189
mp 15385 15389 15394
mp 15093 15384 15395
mp 15087 15088 15396
intro 15397
imp 204 89
spec 574 1 2189
spec 573 5 15400
mp 15399 15401 2189
mp 186 15398 15402
intro 15403
dne 15404
intro 15405
intro 15406
intro 15407
gen 15408
gen 15409
gen 15410
gen 15411
gen 15412
gen 15413
mp 597 15081 15414
intro 15415
imp 5743 89
spec 210 1 2189
spec 209 5 15418
imp 287 279
spec 206 5 2189
spec 15420 1 15421
mp 200 15422 2189
mp 204 15419 15423
imp 1254 121
spec 110 5 2189
spec 15425 1 15426
subst 5743 1 5 2189 6520
mp 104 15427 15428
mp 108 2189 15429
intro 15430
mp 15417 15424 15431
intro 15432
gen 15433
gen 15434
mp 575 15416 15435
intro 15436
+ 5 332
= 15438 127
spec 746 332 2189
* 5 443
+ 17 15441
= 15442 1
= 25 42
spec 15 5 2189
spec 15444 332 15445
subst 15443 333 127 14861 15446
mp 15439 15440 15447
intro 15448
mp 748 2189 15449
intro 15450
gen 15451
mp 336 14856 15452
intro 15453
dne 15454
intro 15455
gen 15456
gen 15457
gen 15458
gen 15459
mp 572 15437 15460
intro 15461
s 10967
* 15463 1
* 14240 17
s 15465
= 15464 15466
imp 15467 89
all 15468
imp 15469 89
imp 1272 15470
all 15471
imp 15472 89
all 15473
imp 204 383
imp 244 15475
all 15476
* 6 527
s 15478
* 15479 1
* 11155 17
s 15481
= 15480 15482
imp 15483 89
all 15484
imp 15485 89
imp 438 15486
all 15487
imp 15488 89
all 15489
imp 15490 89
imp 15477 15491
imp 374 15492
spec 457 17 2189
spec 15493 5 15494
mp 508 15495 2189
mp 515 15496 2189
+ 14245 112
= 5 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 14723 15503
imp 15504 89
imp 714 13890
imp 698 15506
all 15507
all 15508
imp 15509 89
imp 15505 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
s 14858
* 442 379
+ 15517 17
* 15516 15518
+ 379 15519
= 15520 477
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 475 15525
imp 15526 89
* 815 112
s 15528
* 814 534
+ 15530 127
* 15529 15531
+ 534 15532
= 15533 536
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 533 15538
imp 15539 89
imp 543 15540
imp 526 15541
all 15542
all 15543
imp 15544 89
imp 15527 15545
imp 15546 89
s 323
* 317 127
+ 15549 5
* 15548 15550
+ 127 15551
spec 15513 15552 2189
= 25 442
imp 15554 89
all 15555
imp 15556 89
imp 121 11187
spec 175 5 2189
spec 15558 317 15559
= 128 442
imp 15561 89
all 15562
imp 15563 89
imp 8052 121
imp 10883 15565
spec 8177 112 8178
spec 15566 317 15567
mp 1206 15568 2189
+ 876 1
= 15570 442
imp 15571 89
all 15572
imp 15573 89
= 128 876
imp 15575 89
all 15576
imp 15577 89
= 775 2026
imp 15579 89
all 15580
imp 15581 89
+ 2026 1
= 15583 5
imp 15584 89
all 15585
imp 15586 89
imp 15587 8052
imp 15582 15588
= 4511 17
imp 15590 89
all 15591
imp 15592 89
imp 108 10891
imp 15593 15594
all 15595
spec 125 112 2189
spec 15596 993 15597
spec 15589 317 15598
= 112 993
imp 14586 8052
spec 110 112 2189
spec 15601 993 15602
= 1 876
refl 993
law 15605
subst 15604 993 112 5598 15606
mp 15600 15603 15607
mp 15578 15599 15608
= 128 127
imp 15610 89
all 15611
imp 15612 89
= 15583 583
imp 15614 89
all 15615
imp 15616 89
imp 8052 15617
imp 8081 15618
= 231 578
imp 15620 89
all 15621
imp 15622 89
+ 891 1
= 15624 13642
imp 15625 89
all 15626
imp 15627 89
imp 108 15628
imp 15623 15629
all 15630
= 15624 148
imp 15632 89
all 15633
imp 15634 89
imp 108 15635
imp 508 15636
all 15637
all 15638
spec 157 51 2189
spec 15639 168 15640
spec 15631 112 15641
spec 15619 112 15642
spec 235 17 2189
mp 10844 15643 15644
spec 92 112 2189
mp 15613 15645 15646
mp 15574 15609 15647
mp 15564 15569 15648
mp 15557 15560 15649
mp 475 2189 15650
* 1 15550
+ 15652 127
* 15653 318
+ 15654 5
= 15552 15655
spec 15522 15653 2189
s 485
* 15658 15518
+ 379 15659
* 1 15518
+ 15661 379
* 15662 443
+ 15663 17
= 15660 15664
s 14724
* 14239 527
+ 15667 5
* 15666 15668
+ 527 15669
* 1 15668
+ 15671 527
* 15672 14240
+ 15673 5
= 15670 15674
all 15675
s 14747
* 814 17
+ 15678 5
* 15677 15679
+ 17 15680
* 1 15679
+ 15682 17
* 15683 815
+ 15684 5
= 15681 15685
all 15686
all 15687
spec 470 317 2189
spec 15688 127 15689
spec 15676 5 15690
spec 15665 1 15691
mp 15656 15657 15692
intro 15693
mp 15524 15651 15694
intro 15695
mp 15527 2189 15696
= 14798 15532
imp 15698 89
all 15699
imp 15700 89
* 7904 1
= 15702 5
imp 15703 89
all 15704
imp 15705 89
+ 705 5
= 15707 7910
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 7908 15712
imp 15713 89
imp 15706 15714
imp 7917 15715
+ 15667 112
* 15466 15717
* 12731 1
= 15719 5
imp 15720 89
all 15721
imp 15722 89
= 10139 12737
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 12735 15728
imp 15729 89
imp 15723 15730
imp 12744 15731
all 15732
* 6037 1
= 15734 5
imp 15735 89
all 15736
imp 15737 89
= 9648 7533
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 7532 15743
imp 15744 89
imp 15738 15745
imp 7540 15746
all 15747
all 15748
+ 1130 5
= 15750 477
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
imp 475 15755
imp 15756 89
imp 489 15757
imp 7551 15758
all 15759
all 15760
all 15761
spec 503 527 2189
spec 15762 379 15763
spec 15749 5 15764
spec 15733 1 15765
spec 15716 15718 15766
mp 543 15767 2189
= 14798 15529
imp 15769 89
all 15770
imp 15771 89
* 12945 127
s 15773
= 15702 15774
imp 15775 89
all 15776
imp 15777 89
* 15774 5
= 15702 15779
imp 15780 89
all 15781
imp 15782 89
imp 15778 15783
= 15719 17
imp 15785 89
all 15786
imp 15787 89
= 15719 69
imp 15789 89
all 15790
imp 15791 89
imp 15788 15792
all 15793
spec 264 15463 2189
spec 15794 15466 15795
spec 15784 15717 15796
* 6 534
s 15798
* 15799 1
= 15800 15774
imp 15801 89
all 15802
imp 15803 89
imp 10340 15804
spec 15805 5 2189
mp 526 15806 2189
mp 15772 15797 15807
mp 15701 15768 15808
intro 15809
intro 15810
gen 15811
gen 15812
mp 15544 15697 15813
intro 15814
mp 15547 15553 15815
intro 15816
mp 15515 2189 15817
intro 15818
gen 15819
mp 15474 15497 15820
intro 15821
dne 15822
intro 15823
intro 15824
intro 15825
gen 15826
gen 15827
gen 15828
gen 15829
mp 567 15462 15830
intro 15831
mp 475 2189 2189
intro 15833
intro 15834
mp 483 2189 15835
intro 15836
dne 15837
mp 475 2189 15838
mp 481 2189 2189
intro 15840
intro 15841
mp 483 2189 15842
intro 15843
dne 15844
+ 527 17
= 15846 15498
imp 15847 89
all 15848
imp 15849 89
= 14724 17
imp 15851 89
all 15852
+ 534 112
+ 820 127
= 15854 15855
imp 15856 89
all 15857
imp 15858 89
* 8 14240
+ 15860 112
= 15846 15861
spec 15857 8 2189
* 18 815
+ 15864 127
= 13934 15865
* 5 14240
+ 15867 112
subst 8392 527 15868 2189 8960
* 17 815
+ 15870 127
+ 15871 1
= 15872 15865
* 815 5
= 1 15874
refl 14724
law 15876
subst 15875 14724 17 2189 15877
subst 10577 17 14724 15878 10579
+ 15871 15874
= 15880 1
* 1 9695
* 5 9695
* 5 379
+ 15884 112
+ 15883 15885
+ 5 15886
+ 4675 15887
+ 15882 15888
+ 1 15889
= 1 15865
= 15865 1
+ 15883 15884
+ 5 15893
+ 4675 15894
+ 15882 15895
+ 1 15896
+ 15897 112
* 379 527
* 5 15899
* 5 527
* 17 15899
* 17 527
+ 15902 15903
+ 17 15904
+ 15901 15905
+ 15900 15906
+ 5 15907
+ 15908 127
= 15909 1
+ 15896 112
+ 1 15911
+ 15907 127
+ 5 15913
= 15914 8
= 15913 1
+ 15895 112
+ 15882 15917
+ 15906 127
+ 15900 15919
+ 15900 1
= 15920 15921
= 15919 1
+ 15894 112
+ 4675 15924
+ 15905 127
+ 15901 15926
+ 15901 1
= 15927 15928
= 15926 1
+ 15893 112
+ 5 15931
+ 15904 127
+ 17 15933
= 15934 25
+ 15904 1
+ 15903 1
+ 15902 15937
= 15936 15938
* 527 534
* 112 15940
+ 15941 5
+ 15942 1
+ 15941 8
= 15943 15944
all 15945
spec 23 15883 2189
spec 15946 15884 15947
spec 15939 112 15948
refl 15932
law 15950
subst 15935 15931 15886 15949 15951
+ 15905 1
+ 17 15936
= 15953 15954
+ 112 8
= 159 15956
all 15957
spec 23 5 2189
spec 15958 15893 15959
spec 15955 112 15960
subst 15930 15932 15887 15952 15961
refl 15925
law 15963
subst 15929 15924 15887 15962 15964
+ 15906 1
+ 15901 15953
= 15966 15967
* 17 534
+ 15969 5
+ 15970 1
+ 15969 8
= 15971 15972
all 15973
spec 23 4675 2189
spec 15974 15894 15975
spec 15968 112 15976
subst 15923 15925 15888 15965 15977
refl 15918
law 15979
subst 15922 15917 15888 15978 15980
+ 15907 1
+ 15900 15966
= 15982 15983
* 17 15940
+ 15985 5
+ 15986 1
+ 15985 8
= 15987 15988
all 15989
spec 23 15882 2189
spec 15990 15895 15991
spec 15984 112 15992
subst 15916 15918 15889 15981 15993
refl 15912
law 15995
subst 15915 15911 15889 15994 15996
+ 15908 1
+ 5 15982
= 15998 15999
spec 22 15896 9719
spec 16000 112 16001
subst 15910 15912 15890 15997 16002
= 15865 6709
= 15864 1
+ 9695 379
+ 51 16006
* 13 16007
+ 15899 527
+ 51 16009
* 1100 16010
= 16011 1
+ 15882 4675
+ 1 16013
+ 16014 15894
+ 15900 15901
+ 5 16016
+ 16017 15905
= 16018 1
+ 16013 15894
+ 1 16020
+ 16016 15905
+ 5 16022
= 16023 8
+ 16016 1
+ 15900 15928
= 16025 16026
spec 15990 4675 15991
spec 16027 15894 16028
refl 16021
law 16030
subst 16024 16020 15896 16029 16031
+ 16017 1
+ 5 16025
= 16033 16034
spec 22 16013 9719
spec 16035 15894 16036
subst 16019 16021 15897 16032 16037
* 1 16007
* 5 16007
+ 16039 16040
* 5 16010
* 17 16010
+ 16042 16043
= 16044 1
+ 16014 16040
+ 16017 16043
= 16047 16033
= 16043 1
* 5 51
* 5 16006
+ 16050 16051
* 17 16009
+ 4407 16053
= 16054 1
+ 5 16051
+ 17 16053
= 16057 25
+ 15899 1
* 17 16059
+ 15902 70
= 16060 16061
* 112 8
+ 148 253
= 16063 16064
all 16065
spec 74 5 2189
spec 16066 9695 16067
spec 16062 379 16068
refl 16056
law 16070
subst 16058 16051 15893 16069 16071
+ 1 16053
= 16054 16073
spec 53 5 2189
refl 16052
law 16076
subst 16074 16050 5 16075 16077
subst 16055 16056 15894 16072 16078
* 17 231
+ 4407 70
= 16080 16081
spec 16066 51 16067
spec 16082 16006 16083
subst 16049 16052 15894 16079 16084
refl 16046
law 16086
subst 16048 16040 15894 16085 16087
+ 1 16043
= 16044 16089
= 16042 1
* 1 16006
+ 52 16092
* 5 16009
+ 16050 16094
= 16095 1
+ 1 16092
+ 5 16094
= 16098 8
* 5 16059
+ 15900 59
= 16100 16101
spec 74 1 2189
spec 73 9695 16103
spec 16102 379 16104
refl 16097
law 16106
subst 16099 16092 16013 16105 16107
+ 1 16094
= 16095 16109
spec 53 1 2189
refl 16093
law 16112
subst 16110 52 1 16111 16113
subst 16096 16097 16014 16108 16114
* 5 231
+ 16050 59
= 16116 16117
spec 73 51 16103
spec 16118 16006 16119
subst 16091 16093 16014 16115 16120
refl 16041
law 16122
subst 16090 16039 16014 16121 16123
subst 16045 16046 16015 16088 16124
* 1100 1
+ 59 70
= 16126 16127
spec 80 1 2189
spec 79 5 16129
spec 16128 16007 16130
subst 16012 16041 16015 16125 16131
subst 16012 16015 15897 16038 16132
* 13 14240
* 1100 815
= 16135 16126
= 815 1
+ 16006 51
+ 16009 51
= 16139 1
+ 51 379
+ 9695 16141
+ 15899 231
+ 51 16059
= 16143 16144
+ 15940 8
+ 15940 1
+ 5 16147
= 16146 16148
all 16149
spec 34 9695 2189
spec 16150 51 16151
spec 16145 379 16152
+ 379 51
+ 9695 16154
+ 527 51
+ 15899 16156
= 16157 16059
spec 13475 51 13476
refl 16155
law 16160
subst 16158 16154 16141 16159 16161
+ 16009 1
+ 15899 4511
= 16163 16164
+ 15940 5
+ 16166 1
= 16167 16146
all 16168
spec 23 9695 2189
spec 16169 379 16170
spec 16165 51 16171
subst 16140 16155 16142 16162 16172
subst 16140 16142 16007 16153 16173
s 16006
= 1 16139
+ 16006 0
s 16177
+ 16009 0
s 16179
= 16180 193
add0 16006
law 16182
refl 16178
law 16184
subst 16181 16177 16006 16183 16185
addS 16006 0
law 16187
subst 16140 16178 16175 16186 16188
refl 16138
law 16190
subst 16176 16138 16175 16189 16191
= 815 193
= 814 1
+ 51 127
* 16195 379
* 16141 527
= 16197 1
+ 379 9695
spec 13475 9695 13476
+ 2026 9695
+ 1610 15899
+ 1 15899
= 16202 16203
spec 56 379 2189
refl 16201
law 16206
subst 16204 2026 379 16205 16207
* 16141 1
+ 55 4351
= 16209 16210
spec 4612 127 4613
spec 16211 379 16212
subst 16198 16201 16199 16208 16213
subst 16198 16199 16006 16200 16214
* 1 527
= 814 16216
= 578 1
+ 127 51
spec 4558 51 4559
= 1 16154
= 16154 1
s 8255
s 8258
= 16224 193
refl 16223
law 16226
subst 16225 8255 127 8266 16227
addS 127 0
law 16229
subst 16222 16223 576 16228 16230
refl 16219
law 16232
subst 16221 16219 576 16231 16233
subst 16218 16219 16195 16220 16234
refl 14239
law 16236
subst 16217 576 16195 16235 16237
subst 16194 16196 16006 16215 16238
refl 14240
law 16240
subst 16193 14239 16006 16239 16241
subst 16137 16175 16138 16192 16242
subst 16137 16138 16007 16174 16243
refl 16134
law 16245
subst 16136 14240 16007 16244 16246
= 15864 820
spec 15444 1 15445
refl 15860
law 16250
subst 16248 8 13 16249 16251
subst 16005 16134 16008 16247 16252
subst 16005 16008 15897 16133 16253
refl 15861
law 16255
subst 16004 15860 15897 16254 16256
subst 15892 15898 15890 16003 16257
subst 15891 15861 15890 16258 16256
+ 15887 16014
+ 15903 127
+ 15902 16261
+ 17 16262
+ 16263 16017
= 16264 1
+ 4675 15886
+ 15882 16266
+ 1 16267
+ 5 16268
+ 15901 16262
+ 15900 16270
+ 5 16271
+ 17 16272
= 16273 1
+ 5 16267
+ 1 16275
+ 17 16271
+ 5 16277
= 16278 8
= 16277 1
+ 5 16266
+ 15882 16281
+ 17 16270
+ 15900 16283
= 16284 15921
+ 17 15928
+ 15901 25
= 16286 16287
+ 5 113
= 15956 16289
all 16290
spec 34 5 2189
spec 16291 4675 16292
spec 16288 15886 16293
refl 16282
law 16295
subst 16285 16281 15888 16294 16296
+ 17 15921
+ 15900 25
= 16298 16299
spec 16291 15882 16292
spec 16300 16266 16301
subst 16280 16282 15889 16297 16302
refl 16276
law 16304
subst 16279 16275 15889 16303 16305
spec 16291 1 16292
spec 32 16267 16307
subst 16274 16276 15890 16306 16308
+ 15886 16014
+ 5 16310
+ 16262 16017
+ 17 16312
= 16313 25
= 16312 1
+ 4675 15885
+ 15882 16316
+ 1 16317
+ 15883 16318
+ 15901 16261
+ 15900 16320
+ 5 16321
+ 15902 16322
= 16323 1
+ 15883 16317
+ 1 16325
+ 15902 16321
+ 5 16327
= 16328 8
= 16327 1
+ 15883 16316
+ 15882 16331
+ 15902 16320
+ 15900 16333
= 16334 15921
+ 15902 15928
+ 15902 1
+ 15901 16337
= 16336 16338
+ 15941 1
+ 5 16340
= 15944 16341
all 16342
spec 34 15883 2189
spec 16343 4675 16344
spec 16339 15885 16345
refl 16332
law 16347
subst 16335 16331 16266 16346 16348
+ 15902 15921
+ 15900 16337
= 16350 16351
spec 16343 15882 16344
spec 16352 16316 16353
subst 16330 16332 16267 16349 16354
refl 16326
law 16356
subst 16329 16325 16267 16355 16357
+ 15902 8
+ 5 16337
= 16359 16360
spec 16343 1 16344
spec 16361 16317 16362
subst 16324 16326 16268 16358 16363
+ 15885 16014
+ 15883 16365
+ 16261 16017
+ 15902 16367
= 16368 16337
= 16367 1
+ 4675 112
+ 15882 16371
+ 1 16372
+ 15884 16373
+ 15901 127
+ 15900 16375
+ 5 16376
+ 15903 16377
= 16378 1
+ 15884 16372
+ 1 16380
+ 15903 16376
+ 5 16382
= 16383 8
= 16382 1
+ 15884 16371
+ 15882 16386
+ 15903 16375
+ 15900 16388
= 16389 15921
+ 15903 15928
+ 15901 15937
= 16391 16392
* 112 534
+ 16394 8
+ 16394 1
+ 5 16396
= 16395 16397
all 16398
spec 34 15884 2189
spec 16399 4675 16400
spec 16393 112 16401
refl 16387
law 16403
subst 16390 16386 16316 16402 16404
+ 15903 15921
+ 15900 15937
= 16406 16407
spec 16399 15882 16400
spec 16408 16371 16409
subst 16385 16387 16317 16405 16410
refl 16381
law 16412
subst 16384 16380 16317 16411 16413
+ 15903 8
+ 5 15937
= 16415 16416
spec 16399 1 16400
spec 16417 16372 16418
subst 16379 16381 16318 16414 16419
+ 112 16014
+ 15884 16421
+ 127 16017
+ 15903 16423
= 16424 15937
= 16423 1
+ 112 16013
+ 1 16427
+ 127 16016
+ 5 16429
= 16430 8
= 16429 1
+ 112 4675
+ 15882 16433
+ 127 15901
+ 15900 16435
= 16436 15921
spec 6710 4675 6711
refl 16434
law 16439
subst 16437 16433 16371 16438 16440
+ 127 15921
+ 15900 128
= 16442 16443
spec 6568 15882 6569
spec 16444 4675 16445
subst 16432 16434 16372 16441 16446
refl 16428
law 16448
subst 16431 16427 16372 16447 16449
+ 5 128
= 4272 16451
spec 6568 1 6569
spec 16452 16013 16453
subst 16426 16428 16373 16450 16454
refl 16422
law 16456
subst 16425 16421 16373 16455 16457
+ 16261 1
+ 15903 128
= 16459 16460
+ 16394 5
+ 16462 1
= 16463 16395
all 16464
spec 23 15884 2189
spec 16465 112 16466
spec 16461 16014 16467
subst 16370 16422 16374 16458 16468
subst 16370 16374 16318 16420 16469
refl 16366
law 16471
subst 16369 16365 16318 16470 16472
+ 16262 1
+ 15902 16459
= 16474 16475
spec 15946 15885 15947
spec 16476 16014 16477
subst 16315 16366 16319 16473 16478
subst 16315 16319 16268 16364 16479
refl 16311
law 16481
subst 16314 16310 16268 16480 16482
+ 16263 1
+ 17 16474
= 16484 16485
spec 15958 15886 15959
spec 16486 16014 16487
subst 16265 16311 16269 16483 16488
subst 16265 16269 15890 16309 16489
+ 15887 14724
+ 16263 15874
= 16492 16484
= 15874 1
* 16007 1
* 16010 5
= 16496 1
* 16006 1
+ 55 16498
* 16009 5
+ 760 16500
= 16501 1
+ 1 16498
+ 5 16500
= 16504 8
= 16500 1
* 9695 1
+ 16507 4351
* 15899 5
+ 16509 4355
= 16510 1
+ 15882 4351
+ 15900 4355
= 16513 15921
= 4356 16216
spec 66 379 2189
spec 16515 1 16516
refl 16512
law 16518
subst 16514 4351 4675 16517 16519
+ 1 4355
= 16510 16521
= 16509 1
* 127 4675
* 379 15901
= 16525 1
* 5610 379
* 15884 1
* 5 4351
= 16528 16529
spec 86 1 2189
spec 85 127 16531
spec 16530 379 16532
* 2246 379
* 5634 527
= 16535 16216
= 4351 4675
spec 66 127 2189
spec 16537 1 16538
refl 16534
law 16540
subst 16536 2246 5610 16539 16541
= 1 16535
* 5634 1
* 379 59
= 16544 16545
* 4355 1
* 527 59
= 16547 16548
all 16549
spec 86 127 2189
spec 16550 1 16551
spec 16546 379 16552
subst 16543 16534 16524 16553 16541
subst 16526 16534 16527 16542 16554
subst 16526 16527 15882 16533 16555
* 127 4351
* 379 4355
= 16558 4351
refl 16557
law 16560
subst 16559 4351 4675 16517 16561
* 15899 1
* 379 4356
= 16563 16564
spec 16550 379 16551
spec 16565 1 16566
subst 16523 16557 16524 16562 16567
subst 16523 16524 15882 16556 16568
refl 16508
law 16570
subst 16522 16507 15882 16569 16571
subst 16511 16512 16013 16520 16572
* 16009 1
+ 16563 4356
= 16574 16575
* 16166 1
* 15940 1
+ 16578 59
= 16577 16579
all 16580
spec 80 9695 2189
spec 16581 379 16582
spec 16576 1 16583
subst 16506 16508 16013 16573 16584
refl 16503
law 16586
subst 16505 16498 16013 16585 16587
+ 1 16500
= 16501 16589
refl 16499
law 16591
subst 16590 55 1 9807 16592
subst 16502 16503 16014 16588 16593
* 16010 1
+ 55 16574
= 16595 16596
spec 4612 16006 4613
spec 16597 1 16598
subst 16497 16499 16014 16594 16599
= 15874 64
subst 16601 14240 16007 16244 15877
subst 16494 16495 16014 16600 16602
refl 16491
law 16604
subst 16493 14724 16014 16603 16605
+ 1 15874
= 15880 16607
= 15871 1
= 15871 6709
= 15870 1
= 15870 70
refl 15867
law 16613
subst 16612 14240 16007 16244 16614
subst 16611 16040 15894 16085 16615
refl 15868
law 16617
subst 16610 15867 15894 16616 16618
subst 16609 15924 15887 15962 16619
+ 15868 14724
refl 16621
law 16622
subst 16608 15868 15887 16620 16623
subst 15881 16491 16260 16606 16624
subst 15881 16260 15890 16490 16625
subst 15881 15890 15861 16259 16626
subst 15873 14724 17 15879 16627
subst 15866 15868 527 15869 16628
mp 15862 15863 16629
intro 16630
mp 15859 2189 16631
intro 16632
gen 16633
mp 15853 2189 16634
intro 16635
dne 16636
mp 15850 2189 16637
intro 16638
gen 16639
mp 480 15845 16640
intro 16641
dne 16642
mp 494 15839 16643
intro 16644
intro 16645
intro 16646
gen 16647
gen 16648
gen 16649
gen 16650
gen 16651
mp 504 15832 16652
intro 16653
* 681 1238
+ 112 16655
= 16656 1
* 5 112
* 1 16658
* 1 9416
* 112 112
* 17 16661
* 1 16662
+ 17 9416
+ 5 16664
+ 16663 16665
+ 16660 16666
+ 16659 16667
+ 64 16668
* 5 1238
+ 16670 112
* 16671 576
+ 16672 17
= 1 16673
= 16673 1
+ 16663 16664
+ 16660 16676
+ 16659 16677
+ 64 16678
+ 16679 5
* 17 127
* 5 16681
* 5 9439
* 127 127
* 112 16684
* 5 16685
+ 112 9439
+ 16686 16687
+ 16683 16688
+ 16682 16689
+ 13449 16690
+ 16691 17
= 16692 1
+ 16678 5
+ 64 16694
+ 16690 17
+ 13449 16696
+ 13449 1
= 16697 16698
= 16696 1
+ 16677 5
+ 16659 16701
+ 16689 17
+ 16682 16703
+ 16682 1
= 16704 16705
= 16703 1
+ 16676 5
+ 16660 16708
+ 16688 17
+ 16683 16710
+ 16683 1
= 16711 16712
= 16710 1
+ 16664 5
+ 16663 16715
+ 16687 17
+ 16686 16717
+ 16686 1
= 16718 16719
= 16717 1
+ 5 9416
+ 17 16722
+ 112 25
+ 17 113
= 16724 16725
all 16452
spec 34 17 2189
spec 16727 5 16728
spec 16726 9416 16729
+ 9416 5
+ 17 16731
+ 9439 17
+ 112 16733
= 16734 113
+ 1 9439
= 9496 16736
spec 15 9416 2189
spec 16737 5 16738
refl 16732
law 16740
subst 16735 16731 16722 16739 16741
+ 16687 1
+ 112 9496
= 16743 16744
spec 4274 9416 4275
spec 16745 5 16746
subst 16721 16732 16723 16742 16747
subst 16721 16723 16665 16730 16748
refl 16716
law 16750
subst 16720 16715 16665 16749 16751
+ 16688 1
+ 16686 16743
= 16753 16754
* 379 379
* 127 16756
* 17 16757
+ 16758 5
+ 16759 1
+ 16758 8
= 16760 16761
all 16762
spec 23 16663 2189
spec 16763 16664 16764
spec 16755 5 16765
subst 16714 16716 16666 16752 16766
refl 16709
law 16768
subst 16713 16708 16666 16767 16769
+ 16689 1
+ 16683 16753
= 16771 16772
* 17 9695
+ 16774 5
+ 16775 1
+ 16774 8
= 16776 16777
all 16778
spec 23 16660 2189
spec 16779 16676 16780
spec 16773 5 16781
subst 16707 16709 16667 16770 16782
refl 16702
law 16784
subst 16706 16701 16667 16783 16785
+ 16690 1
+ 16682 16771
= 16787 16788
* 112 379
* 17 16790
+ 16791 5
+ 16792 1
+ 16791 8
= 16793 16794
all 16795
spec 23 16659 2189
spec 16796 16677 16797
spec 16789 5 16798
subst 16700 16702 16668 16786 16799
refl 16695
law 16801
subst 16699 16694 16668 16800 16802
+ 16691 1
+ 13449 16787
= 16804 16805
+ 16731 1
+ 9416 8
= 16807 16808
all 16809
spec 23 64 2189
spec 16810 16678 16811
spec 16806 5 16812
subst 16693 16695 16669 16803 16813
= 16673 42
= 16672 1
+ 16660 17
+ 64 16817
+ 51 112
* 16818 16819
+ 16683 112
+ 13449 16821
* 16822 16195
= 16823 1
+ 64 16659
+ 16825 16677
+ 13449 16682
+ 16827 1
+ 13449 16705
= 16828 16829
spec 16810 16659 16811
spec 16830 16677 16831
* 64 16819
* 16817 16819
+ 16833 16834
* 13449 16195
* 16821 16195
+ 16836 16837
= 16838 1
+ 16825 16834
+ 16827 16837
= 16841 16828
= 16837 1
+ 16660 16663
+ 16844 16664
+ 16683 16686
+ 16846 1
+ 16683 16719
= 16847 16848
spec 16779 16663 16780
spec 16849 16664 16850
* 16660 16819
* 17 16819
+ 16852 16853
* 16683 16195
* 112 16195
+ 16855 16856
= 16857 1
+ 16844 16853
+ 16846 16856
= 16860 16847
= 16856 1
+ 4407 9416
+ 4409 9439
= 16864 16736
refl 16863
law 16866
subst 16865 4407 17 4415 16867
spec 4427 112 4433
subst 16862 16863 16664 16868 16869
refl 16859
law 16871
subst 16861 16853 16664 16870 16872
+ 1 16856
= 16857 16874
= 16855 1
* 16660 51
* 16660 112
+ 16877 16878
* 16683 51
* 16683 127
+ 16880 16881
= 16882 1
+ 16660 16878
+ 16683 16881
= 16885 16712
= 16881 1
* 9416 112
* 1 16888
* 9439 127
* 5 16890
= 16891 59
* 9439 1
* 112 2246
= 16893 16894
* 1247 1
* 127 59
= 16896 16897
all 16898
spec 86 17 2189
spec 16899 112 16900
spec 16895 112 16901
refl 16889
law 16903
subst 16892 16888 16662 16902 16904
* 16683 1
* 5 16893
= 16906 16907
spec 85 9416 16531
spec 16908 112 16909
subst 16887 16889 16663 16905 16910
refl 16884
law 16912
subst 16886 16878 16663 16911 16913
+ 1 16881
= 16882 16915
spec 53 16660 2189
refl 16879
law 16918
subst 16916 16877 16660 16917 16919
subst 16883 16884 16844 16914 16920
* 16683 231
+ 16880 16906
= 16922 16923
* 16774 8
* 16774 5
* 16774 1
+ 16926 16927
= 16925 16928
all 16929
spec 74 16660 2189
spec 16930 51 16931
spec 16924 112 16932
subst 16876 16879 16844 16921 16933
refl 16854
law 16935
subst 16875 16852 16844 16934 16936
subst 16858 16859 16845 16873 16937
* 16821 1
+ 16906 253
= 16939 16940
* 16775 1
+ 16927 59
= 16942 16943
all 16944
spec 80 16660 2189
spec 16945 17 16946
spec 16941 16819 16947
subst 16843 16854 16845 16938 16948
subst 16843 16845 16677 16851 16949
refl 16840
law 16951
subst 16842 16834 16677 16950 16952
+ 1 16837
= 16838 16954
= 16836 1
* 64 51
* 64 112
+ 16957 16958
* 13449 51
* 13449 127
+ 16960 16961
= 16962 1
+ 64 16958
+ 13449 16961
= 16965 16698
* 13449 1
* 5 70
= 16967 16968
spec 85 5 16531
spec 16969 112 16970
refl 16964
law 16972
subst 16966 16958 16659 16971 16973
+ 1 16961
= 16962 16975
spec 53 64 2189
refl 16959
law 16978
subst 16976 16957 64 16977 16979
subst 16963 16964 16825 16974 16980
* 13449 231
+ 16960 16967
= 16982 16983
* 9416 8
* 9416 5
* 9416 1
+ 16986 16987
= 16985 16988
all 16989
spec 74 64 2189
spec 16990 51 16991
spec 16984 112 16992
subst 16956 16959 16825 16981 16993
refl 16835
law 16995
subst 16955 16833 16825 16994 16996
subst 16839 16840 16826 16953 16997
* 16822 1
+ 16967 16939
= 16999 17000
* 16731 1
+ 16987 59
= 17002 17003
all 17004
spec 80 64 2189
spec 17005 16817 17006
spec 17001 16819 17007
subst 16824 16835 16826 16998 17008
subst 16824 16826 16679 16832 17009
* 16818 298
* 16822 576
= 17012 16999
= 576 1
+ 112 51
spec 6710 51 6711
= 1 16219
= 16219 1
+ 112 0
s 17019
= 16223 193
add0 112
law 17022
refl 17020
law 17024
subst 17021 17019 112 17023 17025
addS 112 0
law 17027
subst 17018 17020 298 17026 17028
refl 17015
law 17030
subst 17017 17015 298 17029 17031
subst 17014 17015 16819 17016 17032
refl 17011
law 17034
subst 17013 298 16819 17033 17035
* 1 576
= 16672 17037
= 16671 1
+ 64 16660
+ 17040 17
+ 13449 16683
+ 17042 1
+ 13449 16712
= 17043 17044
spec 16810 16660 16811
spec 17045 17 17046
= 16671 13934
= 16670 1
* 1 16722
* 5 25
+ 13449 59
= 17051 17052
spec 73 5 16103
spec 17053 9416 17054
= 16670 59
= 1238 1
= 1238 42
refl 460
law 17059
subst 17058 363 9416 9857 17060
subst 17057 16731 16722 16739 17061
refl 463
law 17063
subst 17056 460 16722 17062 17064
subst 17049 17050 17040 17055 17065
refl 464
law 17067
subst 17048 463 17040 17066 17068
subst 17039 17041 16818 17047 17069
refl 465
law 17071
subst 17038 464 16818 17070 17072
subst 16816 17011 16820 17036 17073
subst 16816 16820 16679 17010 17074
refl 466
law 17076
subst 16815 465 16679 17075 17077
subst 16675 16680 16669 16814 17078
subst 16674 466 16669 17079 17077
+ 16663 16722
+ 16660 17081
+ 16659 17082
+ 64 17083
+ 17 17084
+ 17 9439
+ 16686 17086
+ 16683 17087
+ 16682 17088
+ 13449 17089
+ 112 17090
= 17091 1
+ 17 17083
+ 64 17093
+ 112 17089
+ 13449 17095
= 17096 16698
= 17095 1
+ 17 17082
+ 16659 17099
+ 112 17088
+ 16682 17101
= 17102 16705
= 17101 1
+ 17 17081
+ 16660 17105
+ 112 17087
+ 16683 17107
= 17108 16712
= 17107 1
+ 16663 16723
+ 112 17086
+ 16686 17112
= 17113 16719
refl 17111
law 17115
subst 17114 16723 16665 16730 17116
+ 112 16719
+ 16686 113
= 17118 17119
spec 16727 16663 16728
spec 17120 16722 17121
subst 17110 17111 16666 17117 17122
refl 17106
law 17124
subst 17109 17105 16666 17123 17125
+ 112 16712
+ 16683 113
= 17127 17128
spec 16727 16660 16728
spec 17129 17081 17130
subst 17104 17106 16667 17126 17131
refl 17100
law 17133
subst 17103 17099 16667 17132 17134
+ 112 16705
+ 16682 113
= 17136 17137
spec 16727 16659 16728
spec 17138 17082 17139
subst 17098 17100 16668 17135 17140
refl 17094
law 17142
subst 17097 17093 16668 17141 17143
+ 112 16698
+ 13449 113
= 17145 17146
spec 16727 64 16728
spec 17147 17083 17148
subst 17092 17094 16669 17144 17149
= 16656 113
= 16655 1
+ 1 4617
+ 51 17153
* 17154 16722
* 5 127
+ 5 17156
+ 51 17157
* 17158 17086
= 17159 1
+ 16659 16844
+ 64 17161
+ 16722 17162
+ 16682 16846
+ 13449 17164
+ 17086 17165
= 17166 1
+ 16663 9416
+ 16660 17168
+ 16659 17169
+ 64 17170
+ 5 17171
+ 16686 9439
+ 16683 17173
+ 16682 17174
+ 13449 17175
+ 17 17176
= 17177 1
+ 5 17170
+ 64 17179
+ 17 17175
+ 13449 17181
= 17182 16698
= 17181 1
+ 5 17169
+ 16659 17185
+ 17 17174
+ 16682 17187
= 17188 16705
= 17187 1
+ 5 17168
+ 16660 17191
+ 17 17173
+ 16683 17193
= 17194 16712
+ 17 16719
+ 16686 25
= 17196 17197
spec 16291 16663 16292
spec 17198 9416 17199
refl 17192
law 17201
subst 17195 17191 17081 17200 17202
+ 17 16712
+ 16683 25
= 17204 17205
spec 16291 16660 16292
spec 17206 17168 17207
subst 17190 17192 17082 17203 17208
refl 17186
law 17210
subst 17189 17185 17082 17209 17211
+ 17 16705
+ 16682 25
= 17213 17214
spec 16291 16659 16292
spec 17215 17169 17216
subst 17184 17186 17083 17212 17217
refl 17180
law 17219
subst 17183 17179 17083 17218 17220
+ 17 16698
+ 13449 25
= 17222 17223
spec 16291 64 16292
spec 17224 17170 17225
subst 17178 17180 17084 17221 17226
+ 9416 17162
+ 5 17228
+ 9439 17165
+ 17 17230
= 17231 25
= 17230 1
+ 9416 17161
+ 64 17234
+ 9439 17164
+ 13449 17236
= 17237 16698
= 17236 1
+ 9416 16844
+ 16659 17240
+ 9439 16846
+ 16682 17242
= 17243 16705
= 17242 1
+ 9416 16663
+ 16660 17246
+ 9439 16686
+ 16683 17248
= 17249 16712
spec 16737 16663 16738
refl 17247
law 17252
subst 17250 17246 17168 17251 17253
+ 9439 16712
+ 16683 9496
= 17255 17256
spec 9700 16660 9701
spec 17257 16663 17258
subst 17245 17247 17169 17254 17259
refl 17241
law 17261
subst 17244 17240 17169 17260 17262
+ 9439 16705
+ 16682 9496
= 17264 17265
spec 9700 16659 9701
spec 17266 16844 17267
subst 17239 17241 17170 17263 17268
refl 17235
law 17270
subst 17238 17234 17170 17269 17271
+ 9439 16698
+ 13449 9496
= 17273 17274
spec 9700 64 9701
spec 17275 17161 17276
subst 17233 17235 17171 17272 17277
refl 17229
law 17279
subst 17232 17228 17171 17278 17280
+ 17086 1
+ 17 9496
= 17282 17283
spec 15958 9416 15959
spec 17284 17162 17285
subst 17167 17229 17172 17281 17286
subst 17167 17172 17084 17227 17287
* 51 16722
* 17153 16722
+ 17289 17290
* 51 17086
* 17157 17086
+ 17292 17293
= 17294 1
+ 16722 17290
+ 17086 17293
= 17297 17282
= 17293 1
+ 16659 16663
+ 17040 17300
+ 16682 16686
+ 17042 17302
= 17303 1
+ 16660 17300
+ 64 17305
+ 16683 17302
+ 13449 17307
= 17308 16698
+ 16683 16705
+ 16682 16712
= 17310 17311
+ 16774 1
+ 5 17313
= 16777 17314
all 17315
spec 34 16660 2189
spec 17316 16659 17317
spec 17312 16663 17318
refl 17306
law 17320
subst 17309 17305 17161 17319 17321
spec 17045 17300 17046
subst 17304 17306 17162 17322 17323
* 4617 16722
+ 17050 17325
* 5 17086
* 17156 17086
+ 17327 17328
= 17329 1
+ 17040 17325
+ 17042 17328
= 17332 17043
= 17328 1
* 4617 5
* 4617 9416
+ 17335 17336
* 17156 17
* 17156 9439
+ 17338 17339
= 17340 1
+ 16659 17336
+ 16682 17339
= 17343 16705
= 17339 1
* 112 9416
* 1 17346
* 127 9439
* 5 17348
= 17349 59
= 17348 1
* 363 112
* 1237 127
= 17353 5610
refl 17352
law 17355
subst 17354 363 9416 9857 17356
= 1 17353
* 1237 1
* 127 253
= 17359 17360
all 16546
spec 86 112 2189
spec 17362 17 17363
spec 17361 112 17364
subst 17358 17352 17346 17365 17356
subst 17351 17352 16888 17357 17366
subst 17351 16888 16662 16902 17367
refl 17347
law 17369
subst 17350 17346 16662 17368 17370
* 17156 1
* 5 2246
= 17372 17373
spec 85 112 16531
spec 17374 9416 17375
subst 17345 17347 16663 17371 17376
refl 17342
law 17378
subst 17344 17336 16663 17377 17379
+ 1 17339
= 17340 17381
= 17338 1
* 1 148
* 5 146
= 17385 59
spec 9855 5 9856
refl 17384
law 17388
subst 17386 148 16658 17387 17389
spec 17374 5 17375
subst 17383 17384 16659 17390 17391
refl 17337
law 17393
subst 17382 17335 16659 17392 17394
subst 17341 17342 17300 17380 17395
* 17156 25
+ 17338 17372
= 17397 17398
* 17 379
* 17400 8
* 17400 5
* 17400 1
+ 17402 17403
= 17401 17404
all 17405
spec 74 4617 2189
spec 17406 5 17407
spec 17399 9416 17408
subst 17334 17337 17300 17396 17409
refl 17331
law 17411
subst 17333 17325 17300 17410 17412
+ 1 17328
= 17329 17414
refl 17326
law 17416
subst 17415 17050 17040 17055 17417
subst 17330 17331 17301 17413 17418
* 17157 1
+ 59 17372
= 17420 17421
spec 79 4617 16129
spec 17422 16722 17423
subst 17299 17326 17301 17419 17424
subst 17299 17301 17162 17324 17425
refl 17296
law 17427
subst 17298 17290 17162 17426 17428
+ 1 17293
= 17294 17430
= 17292 1
+ 760 9793
+ 891 9795
= 17434 1
+ 5 9793
+ 17 9795
= 17437 25
refl 17436
law 17439
subst 17438 9793 9416 9801 17440
= 17434 9805
spec 56 5 2189
refl 17433
law 17444
subst 17442 760 5 17443 17445
subst 17435 17436 16722 17441 17446
* 51 25
+ 891 55
= 17448 17449
spec 5105 5 5106
spec 17450 9416 17451
subst 17432 17433 16722 17447 17452
refl 17291
law 17454
subst 17431 17289 16722 17453 17455
subst 17295 17296 17163 17429 17456
* 17158 1
+ 55 17420
= 17458 17459
spec 4612 17153 4613
spec 17460 16722 17461
subst 17160 17291 17163 17457 17462
subst 17160 17163 17084 17288 17463
* 17154 460
* 17158 1238
= 17466 17458
refl 17465
law 17468
subst 17467 460 16722 17062 17469
* 1 1238
= 16655 17471
= 681 1
+ 17153 51
+ 17157 51
= 17475 1
+ 51 4617
+ 1 17477
+ 5 231
= 17479 4683
spec 34 1 2189
spec 33 51 17481
spec 17480 4617 17482
+ 4617 51
+ 1 17484
+ 17156 51
+ 5 17486
= 17487 8
+ 17156 1
+ 1 17156
= 17489 17490
spec 15 4617 2189
spec 17491 51 17492
refl 17485
law 17494
subst 17488 17484 17477 17493 17495
+ 17157 1
+ 5 17489
= 17497 17498
spec 22 4617 9719
spec 17499 51 17500
subst 17476 17485 17478 17496 17501
subst 17476 17478 17154 17483 17502
s 17153
= 1 17475
+ 17153 0
s 17506
+ 17157 0
s 17508
= 17509 193
add0 17153
law 17511
refl 17507
law 17513
subst 17510 17506 17153 17512 17514
addS 17153 0
law 17516
subst 17476 17507 17504 17515 17517
refl 17474
law 17519
subst 17505 17474 17504 17518 17520
= 681 193
= 583 1
* 16819 1
* 16195 5
= 17525 1
+ 55 253
+ 760 1247
= 17528 1
+ 1 253
+ 5 1247
= 17531 8
refl 17530
law 17533
subst 17532 253 4617 10484 17534
+ 1 1247
= 17528 17536
refl 17527
law 17538
subst 17537 55 1 9807 17539
subst 17529 17530 17153 17535 17540
* 16195 1
+ 55 2246
= 17542 17543
spec 4612 112 4613
spec 17544 1 17545
subst 17526 17527 17153 17541 17546
= 583 64
refl 303
law 17549
subst 17548 298 16819 17033 17550
subst 17523 17524 17153 17547 17551
refl 459
law 17553
subst 17522 303 17153 17552 17554
subst 17473 17504 17474 17521 17555
subst 17473 17474 17154 17503 17556
refl 461
law 17558
subst 17472 459 17154 17557 17559
subst 17152 17465 17155 17470 17560
subst 17152 17155 17084 17464 17561
refl 462
law 17563
subst 17151 461 17084 17562 17564
subst 16657 17085 16669 17150 17565
subst 16657 16669 466 17080 17566
gen 17567
gen 17568
gen 17569
gen 17570
mp 471 16654 17571
intro 17572
imp 438 15470
all 17574
imp 17575 89
all 17576
imp 17577 89
imp 204 17578
all 17579
spec 17579 1 2189
spec 92 1 2189
mp 92 17581 17582
intro 17583
imp 302 15470
all 17585
imp 17586 89
all 17587
imp 17588 89
imp 394 17589
imp 17579 17590
all 17591
= 7 0
imp 17593 89
all 17594
imp 17595 89
imp 17596 449
all 17597
imp 17598 89
all 17599
imp 17600 89
imp 97 17601
ind 17579
s 10901
* 17604 1
* 318 0
s 17606
= 17605 17607
imp 17608 89
all 17609
imp 17610 89
imp 17596 17611
all 17612
spec 17599 0 2189
spec 181 1 2189
imp 97 186
imp 14146 17616
= 680 17
imp 17618 89
all 17619
imp 17620 89
imp 108 11052
imp 17621 17622
all 17623
spec 125 193 2189
spec 17624 0 17625
spec 17617 1 17626
mp 17596 17627 2189
mp 97 17628 10566
mp 180 17615 17629
intro 17630
dne 17631
intro 17632
gen 17633
mp 17613 17614 17634
intro 17635
intro 17636
mp 17602 17603 17637
spec 14683 5 14684
mp 102 17639 14686
mp 394 17640 2189
mp 204 2189 17641
* 815 17
s 17643
= 15480 17644
imp 17645 89
all 17646
imp 17647 89
imp 12794 17648
all 17649
imp 17650 89
all 17651
imp 17652 89
* 399 5
= 17654 15666
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
= 169 112
imp 17661 89
all 17662
imp 17663 89
= 113 112
imp 17665 89
all 17666
imp 17667 89
* 529 5
= 17669 15677
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 1272 17676
imp 15613 17677
imp 14269 17678
imp 10336 17679
imp 8249 14312
imp 244 17681
all 17682
* 700 5
s 15702
= 17684 17685
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 394 17692
imp 748 17693
imp 17683 17694
imp 10374 17695
all 17696
= 59 705
imp 17698 89
all 17699
imp 17700 89
imp 378 17701
imp 244 17702
all 17703
* 5702 5
* 5844 1
s 17706
= 17705 17707
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 394 17714
imp 390 17715
imp 17704 17716
imp 11809 17717
all 17718
all 17719
spec 415 112 2189
spec 17720 17 17721
spec 17697 17 17722
spec 17680 5 17723
mp 374 17724 2189
mp 386 17725 2189
spec 92 17 2189
mp 17668 17726 17727
mp 17664 17728 2189
= 7 578
imp 17730 89
all 17731
imp 17732 89
* 12945 17
s 17734
= 15800 17735
imp 17736 89
all 17737
imp 17738 89
imp 17733 17739
all 17740
imp 17741 89
all 17742
imp 17743 89
= 7 1349
imp 17745 89
all 17746
imp 17747 89
* 14510 1
* 13104 17
s 17750
= 17749 17751
imp 17752 89
all 17753
imp 17754 89
imp 17748 17755
all 17756
imp 17757 89
all 17758
imp 17759 89
* 127 17735
+ 17761 17
* 12945 17762
s 17763
= 15800 17764
imp 17765 89
all 17766
imp 17767 89
imp 17733 17768
all 17769
* 17 15666
+ 17771 1
spec 17758 17772 2189
* 5702 1
= 17774 5
imp 17775 89
all 17776
imp 17777 89
s 15874
* 15529 17779
* 112 17779
+ 17781 5
* 815 17782
s 17783
= 1 17764
* 12945 1
s 17786
* 127 17787
+ 17788 1
* 12945 17789
s 17790
* 15774 17787
= 17791 17792
* 13104 1
s 17794
* 5 17795
+ 17796 1
* 13104 17797
s 17798
* 13104 5
s 17800
* 17801 17795
= 17799 17802
all 17803
spec 426 815 2189
spec 17804 112 17805
spec 17793 5 17806
refl 17784
law 17808
subst 17785 17784 17780 17807 17809
imp 10513 89
* 15774 17735
= 15800 17812
imp 17813 89
all 17814
imp 17815 89
* 13104 379
s 17817
= 17774 17818
imp 17819 89
all 17820
imp 17821 89
* 17818 5
= 17774 17823
imp 17824 89
all 17825
imp 17826 89
imp 17822 17827
= 15734 17
imp 17829 89
all 17830
imp 17831 89
= 15734 69
imp 17833 89
all 17834
imp 17835 89
imp 17832 17836
all 17837
* 193 527
s 17839
spec 264 17840 2189
spec 17838 15529 17841
spec 17828 17779 17842
= 17749 17818
imp 17844 89
all 17845
imp 17846 89
imp 10340 17847
spec 17848 1 2189
spec 209 127 15418
spec 267 1 2189
spec 266 127 17851
mp 17733 17852 2189
mp 11290 17850 17853
mp 17811 17854 2189
mp 1246 17849 17855
mp 15804 17843 17856
mp 17816 2189 17857
intro 17858
* 13104 112
s 17860
* 17818 17861
= 17749 17862
imp 17863 89
all 17864
imp 17865 89
subst 5743 1 127 2189 6520
* 1349 705
s 17868
* 17869 1
= 17870 5
imp 17871 89
all 17872
imp 17873 89
* 17779 15529
= 1 17812
* 15774 1
* 1 15774
= 17877 17878
spec 66 15529 2189
spec 17879 17779 17880
refl 17780
law 17882
subst 17876 17780 17875 17881 17883
* 912 1
= 17885 17735
imp 17886 89
all 17887
imp 17888 89
= 17870 17861
imp 17890 89
all 17891
imp 17892 89
* 17861 5
= 17870 17894
imp 17895 89
all 17896
imp 17897 89
imp 17893 17898
* 11306 1
= 17900 17
imp 17901 89
all 17902
imp 17903 89
= 17900 69
imp 17905 89
all 17906
imp 17907 89
imp 17904 17908
all 17909
* 576 527
s 17911
spec 264 17912 2189
spec 17910 17779 17913
spec 17899 15529 17914
* 17912 17
= 17916 17779
spec 17887 17 2189
mp 17917 17918 2189
intro 17919
mp 17889 17915 17920
subst 17874 17875 17780 17884 17921
subst 17866 127 1 17867 17922
mp 17816 2189 17923
intro 17924
mp 17811 17859 17925
intro 17926
dne 17927
subst 17778 17780 17784 17810 17928
intro 17929
gen 17930
mp 17770 17773 17931
intro 17932
mp 17760 2189 17933
intro 17934
gen 17935
mp 17657 2189 17936
intro 17937
dne 17938
mp 17744 2189 17939
intro 17940
gen 17941
mp 17660 17729 17942
intro 17943
dne 17944
mp 17653 2189 17945
intro 17946
gen 17947
mp 17577 17642 17948
intro 17949
dne 17950
intro 17951
intro 17952
gen 17953
mp 17592 17638 17954
mp 17580 17584 17955
intro 17956
intro 17957
gen 17958
gen 17959
mp 458 17573 17960
intro 17961
s 148
* 17 17963
+ 17964 5
* 112 17965
s 17966
= 17967 1
* 17 17
* 5 17969
* 1 17970
+ 10527 13449
+ 17971 17972
+ 51 17973
s 363
* 17975 17963
= 1 17976
= 17976 1
+ 51 13449
+ 51 10527
* 17979 17980
+ 51 9416
+ 51 16658
* 17982 17983
= 17984 1
+ 17971 13449
+ 17980 17986
* 5 16662
+ 17988 9416
+ 17983 17989
= 17990 1
+ 10527 17986
+ 51 17992
+ 16658 17989
+ 51 17994
= 17995 231
+ 17988 1
+ 16658 17997
+ 16658 1
+ 17988 17999
= 17998 18000
+ 16681 8
+ 16681 1
+ 5 18003
= 18002 18004
all 18005
spec 34 10527 2189
spec 18006 17971 18007
spec 18001 13449 18008
refl 17993
law 18010
subst 17996 17992 17973 18009 18011
+ 17983 1
+ 51 17999
= 18013 18014
spec 4685 10527 4686
spec 18015 17986 18016
subst 17991 17993 17974 18012 18017
* 51 17980
* 13449 17980
+ 18019 18020
* 51 17983
* 9416 17983
+ 18022 18023
= 18024 1
+ 17980 18020
+ 17983 18023
= 18027 18013
= 18023 1
+ 13449 17971
+ 9416 1
= 18031 9661
spec 15 13449 2189
spec 18032 17971 18033
* 13449 10527
+ 16960 18035
* 9416 51
* 9416 16658
+ 18037 18038
= 18039 1
+ 13449 18035
+ 9416 18038
= 18042 18031
= 18038 1
* 1 17969
* 5 18045
* 5 16661
* 17 18047
= 18048 1
* 64 17969
spec 16969 17969 16970
* 59 17969
* 69 16661
* 1 16661
= 18053 18054
= 70 10527
spec 66 5 2189
spec 18056 1 18057
refl 18052
law 18059
subst 18055 59 64 18058 18060
= 1 18053
* 148 1
* 112 59
= 18063 18064
all 18065
spec 86 5 2189
spec 18066 1 18067
spec 84 17969 18068
subst 18062 18052 18046 18069 18060
subst 18049 18052 18050 18061 18070
subst 18049 18050 17971 18051 18071
* 17 10527
* 5 18073
* 112 16658
* 17 18075
= 18076 70
= 18075 1
* 10527 17
* 16658 1
* 5 253
= 18080 18081
spec 85 17 16531
spec 18082 17 18083
* 70 17
* 148 112
= 18086 4617
spec 13451 1 13452
refl 18085
law 18089
subst 18087 70 10527 18088 18090
= 1 18086
spec 16899 1 16900
spec 18065 17 18093
subst 18092 18085 18073 18094 18090
subst 18078 18085 18079 18091 18095
subst 18078 18079 18045 18084 18096
refl 18074
law 18098
subst 18077 18073 18045 18097 18099
* 17 253
= 16987 18101
spec 18066 17 18067
spec 18102 10527 18103
subst 18044 18074 18046 18100 18104
subst 18044 18046 17971 18072 18105
refl 18041
law 18107
subst 18043 18035 17971 18106 18108
+ 1 18038
= 18039 18110
spec 53 13449 2189
refl 18036
law 18113
subst 18111 16960 13449 18112 18114
subst 18040 18041 18030 18109 18115
* 9416 231
+ 18037 16987
= 18117 18118
* 9439 8
* 9439 5
+ 18121 16893
= 18120 18122
all 18123
spec 74 13449 2189
spec 18124 51 18125
spec 18119 10527 18126
subst 18029 18036 18030 18116 18127
subst 18029 18030 17986 18034 18128
refl 18026
law 18130
subst 18028 18020 17986 18129 18131
+ 1 18023
= 18024 18133
= 18022 1
* 51 10527
+ 12388 18136
* 51 16658
+ 12388 18138
= 18139 1
+ 51 18136
+ 51 18138
= 18142 231
spec 56 10527 2189
refl 18141
law 18145
subst 18143 18136 10527 18144 18146
+ 1 18138
= 18139 18148
refl 18137
law 18150
subst 18149 12388 51 12393 18151
subst 18140 18141 17980 18147 18152
* 51 231
+ 12388 55
= 18154 18155
spec 5105 51 5106
spec 18156 10527 18157
subst 18135 18137 17980 18153 18158
refl 18021
law 18160
subst 18134 18019 17980 18159 18161
subst 18025 18026 17987 18132 18162
* 17982 1
+ 55 16987
= 18164 18165
spec 4612 13449 4613
spec 18166 17980 18167
subst 17985 18021 17987 18163 18168
subst 17985 17987 17974 18018 18169
* 17979 417
* 17982 17963
= 18172 18164
= 17963 1
+ 10527 51
+ 1 16658
= 17999 18176
spec 15 10527 2189
spec 18177 51 18178
s 10527
+ 16658 51
= 1 18181
= 18181 1
+ 10527 0
s 18184
+ 16658 0
s 18186
= 18187 193
add0 10527
law 18189
refl 18185
law 18191
subst 18188 18184 10527 18190 18192
addS 10527 0
law 18194
subst 18183 18185 18180 18193 18195
refl 18175
law 18197
subst 18182 18175 18180 18196 18198
= 17963 193
refl 417
law 18201
subst 18200 70 10527 18088 18202
subst 18174 18180 18175 18199 18203
subst 18174 18175 17980 18179 18204
refl 18171
law 18206
subst 18173 417 17980 18205 18207
* 1 17963
= 17976 18209
= 17975 1
+ 13449 51
spec 18032 51 18033
s 13449
+ 9416 51
= 1 18215
= 18215 1
+ 13449 0
s 18218
+ 9416 0
s 18220
= 18221 193
add0 13449
law 18223
refl 18219
law 18225
subst 18222 18218 13449 18224 18226
addS 13449 0
law 18228
subst 18217 18219 18214 18227 18229
refl 18212
law 18231
subst 18216 18212 18214 18230 18232
= 17975 193
refl 422
law 18235
subst 18234 69 13449 13453 18236
subst 18211 18214 18212 18233 18237
subst 18211 18212 17979 18213 18238
refl 423
law 18240
subst 18210 422 17979 18239 18241
subst 17978 18171 17981 18208 18242
subst 17978 17981 17974 18170 18243
subst 17977 423 17974 18244 18241
+ 17973 51
+ 16658 9416
+ 17988 18247
+ 18248 51
= 18249 1
+ 51 17972
+ 17971 18251
+ 17988 231
+ 51 17997
= 18253 18254
* 17 16685
+ 18256 8
+ 18256 1
+ 5 18258
= 18257 18259
all 18260
spec 34 17971 2189
spec 18261 51 18262
spec 18255 17972 18263
+ 17972 51
+ 17971 18265
+ 18247 51
+ 17988 18267
= 18268 17997
= 18267 1
+ 10527 17979
+ 16658 231
= 18272 18014
spec 18006 51 18007
spec 18273 13449 18274
+ 10527 18212
+ 16658 18215
= 18277 17999
refl 18276
law 18279
subst 18278 18212 17979 18213 18280
+ 18247 1
+ 16658 18031
= 18282 18283
+ 16681 5
+ 18285 1
= 18286 18002
all 18287
spec 23 10527 2189
spec 18288 13449 18289
spec 18284 51 18290
subst 18270 18276 18271 18281 18291
subst 18270 18271 18251 18275 18292
refl 18266
law 18294
subst 18269 18265 18251 18293 18295
+ 18248 1
+ 17988 18282
= 18297 18298
+ 18256 5
+ 18300 1
= 18301 18257
all 18302
spec 23 17971 2189
spec 18303 17972 18304
spec 18299 51 18305
subst 18250 18266 18252 18296 18306
subst 18250 18252 17974 18264 18307
s 17973
= 1 18249
+ 17973 0
s 18311
+ 18248 0
s 18313
= 18314 193
add0 17973
law 18316
refl 18312
law 18318
subst 18315 18311 17973 18317 18319
addS 17973 0
law 18321
subst 18250 18312 18309 18320 18322
refl 18246
law 18324
subst 18310 18246 18309 18323 18325
= 17967 193
= 17966 1
* 1 13449
+ 18329 5
+ 1 18330
* 17 18331
* 5 9416
+ 18333 17
+ 5 18334
* 112 18335
= 18336 1
* 17 18330
+ 70 18338
* 112 18334
+ 148 18340
= 18341 1
+ 10527 18338
+ 16658 18340
= 18344 17999
= 18340 1
* 17 18329
+ 18347 69
* 112 18333
+ 18349 363
= 18350 1
+ 17971 69
+ 17988 363
= 18353 17997
refl 18352
law 18355
subst 18354 69 13449 13453 18356
= 18350 8964
= 18349 1
* 17 13449
* 1 18360
* 5 17346
= 18362 59
= 17346 1
* 13449 17
spec 18102 17 18103
* 69 17
= 17352 4617
refl 18367
law 18369
subst 18368 69 13449 13453 18370
= 1 17352
* 363 1
* 112 70
= 18373 18374
spec 16899 5 16900
spec 18375 17 18376
subst 18372 18367 18360 18377 18370
subst 18364 18367 18365 18371 18378
subst 18364 18365 17970 18366 18379
refl 18361
law 18381
subst 18363 18360 17970 18380 18382
* 10527 13449
spec 18082 13449 18083
* 70 13449
* 148 9416
= 18387 16660
refl 18386
law 18389
subst 18388 70 10527 18088 18390
= 1 18387
spec 18065 13449 18093
subst 18392 18386 18347 18393 18390
subst 18359 18386 18384 18391 18394
subst 18359 18384 18361 18385 18395
subst 18359 18361 17971 18383 18396
refl 18348
law 18398
subst 18358 18347 17971 18397 18399
subst 18351 18352 17986 18357 18400
+ 18333 1
* 112 18402
+ 18349 253
= 18403 18404
spec 4431 18329 4432
spec 18405 5 18406
subst 18346 18348 17986 18401 18407
refl 18343
law 18409
subst 18345 18338 17986 18408 18410
+ 1 18340
= 18341 18412
refl 18339
law 18414
subst 18413 70 10527 18088 18415
subst 18342 18343 17992 18411 18416
spec 4431 1 4432
spec 16065 18330 18418
subst 18337 18339 17992 18417 18419
subst 18337 17992 17973 18009 18420
= 17966 253
= 17965 1
+ 18330 1
+ 18334 5
= 18425 1
+ 18329 13
+ 18333 8
+ 5 18402
= 18428 18429
* 17 9439
+ 18431 8
+ 18431 1
+ 5 18433
= 18432 18434
all 18435
spec 34 18329 2189
spec 18436 1 18437
spec 18430 5 18438
+ 18329 8
+ 18333 18
= 18441 18402
refl 18440
law 18443
subst 18442 8 13 16249 18444
+ 18334 1
+ 18333 25
= 18446 18447
+ 18431 5
+ 18449 1
= 18450 18432
all 18451
spec 23 18329 2189
spec 18452 5 18453
spec 18448 1 18454
subst 18426 18440 18427 18445 18455
subst 18426 18427 18331 18439 18456
= 17965 13
= 17964 1
* 5 17980
* 17 17983
= 18461 1
+ 5 18329
spec 15444 18329 15445
* 5 10527
+ 16050 18465
* 17 16658
+ 4407 18467
= 18468 1
+ 5 18465
+ 17 18467
= 18471 25
= 18467 1
* 64 17
spec 16969 17 16970
* 59 17
* 69 112
= 18477 4617
refl 18476
law 18479
subst 18478 59 64 18058 18480
= 1 18477
spec 84 17 18068
subst 18482 18476 18465 18483 18480
subst 18473 18476 18474 18481 18484
subst 18473 18474 18329 18475 18485
refl 18470
law 18487
subst 18472 18465 18329 18486 18488
+ 1 18467
= 18468 18490
refl 18466
law 18492
subst 18491 16050 5 16075 18493
subst 18469 18470 18463 18489 18494
spec 16082 10527 16083
subst 18462 18466 18463 18495 18496
subst 18462 18463 18330 18464 18497
= 17964 70
refl 418
law 18500
subst 18499 417 17980 18205 18501
subst 18459 18460 18330 18498 18502
refl 419
law 18504
subst 18458 418 18330 18503 18505
subst 18423 18424 18331 18457 18506
refl 420
law 18508
subst 18422 419 18331 18507 18509
subst 18328 18332 17973 18421 18510
refl 421
law 18512
subst 18327 420 17973 18511 18513
subst 17968 18309 18246 18326 18514
subst 17968 18246 17974 18308 18515
subst 17968 17974 423 18245 18516
gen 18517
gen 18518
gen 18519
mp 427 17962 18520
intro 18521
* 11155 5
* 17912 1
s 18524
= 18523 18525
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
= 58 379
imp 18533 89
all 18534
spec 14268 193 2189
spec 235 1 2189
mp 235 18536 18537
imp 650 186
imp 14112 18539
spec 17624 17 17625
spec 18540 112 18541
+ 193 5
= 18543 17
spec 436 5 2189
+ 6 17
= 18546 1
+ 51 13
+ 168 5
= 1 18549
= 18549 1
+ 51 17
+ 18552 5
= 18553 1
+ 51 18
= 18555 231
refl 4683
law 18557
subst 18556 8 13 16249 18558
+ 18552 1
+ 51 25
= 18560 18561
spec 4685 5 4686
spec 18562 1 18563
subst 18554 4683 18548 18559 18564
= 18549 13
= 168 1
+ 5 51
spec 15444 51 15445
+ 17 51
= 1 18570
= 18570 1
+ 5 0
s 18573
+ 17 0
s 18575
= 18576 193
add0 5
law 18578
refl 18574
law 18580
subst 18577 18573 5 18579 18581
addS 5 0
law 18583
subst 18572 18574 6 18582 18584
refl 18568
law 18586
subst 18571 18568 6 18585 18587
subst 18567 18568 4608 18569 18588
refl 7
law 18590
subst 18566 6 4608 18589 18591
subst 18551 4682 18548 18565 18592
subst 18550 7 18548 18593 18591
+ 231 5
spec 4685 1 4686
spec 4684 5 18596
= 18546 42
= 6 1
+ 1 51
spec 15 1 2189
spec 14 51 18601
= 1 18568
= 18568 1
s 7333
= 18574 193
add0 1
law 18607
refl 18605
law 18609
subst 18606 7333 1 18608 18610
addS 1 0
law 18612
subst 18604 18605 193 18611 18613
refl 18600
law 18615
subst 18603 18600 193 18614 18616
subst 18599 18600 231 18602 18617
refl 18543
law 18619
subst 18598 193 231 18618 18620
subst 18547 18595 18548 18597 18621
subst 18547 18548 7 18594 18622
subst 18547 7 17 2189 18623
mp 18544 18545 18624
intro 18625
mp 438 18542 18626
mp 11153 18627 2189
mp 1272 18538 18628
* 14411 5
s 17885
= 18630 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
* 11155 1
* 11154 11154
* 11154 18640
s 18641
= 18639 18642
imp 18643 89
all 18644
= 231 11154
imp 18646 89
all 18647
imp 18648 89
spec 361 395 2189
= 231 583
imp 18651 89
all 18652
imp 18653 89
imp 244 18654
imp 8081 18655
spec 251 168 2189
spec 18656 379 18657
mp 10844 18658 15644
mp 10374 18659 2189
mp 18649 18650 18660
* 1046 5
s 17870
= 18662 18663
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
* 576 17
* 576 14410
* 18671 18672
+ 18673 5
* 14411 18674
= 18675 18631
imp 18676 89
all 18677
imp 18678 89
* 298 11154
* 10927 18680
+ 18681 1
spec 18668 18682 2189
* 11155 18682
* 17912 18681
s 18685
= 18684 18686
spec 18677 18681 2189
= 18675 1
* 11155 18681
+ 18690 18639
* 14411 18673
+ 18692 18630
= 18693 1
+ 18690 18642
* 14410 14410
* 14410 18696
s 18697
+ 18692 18698
= 18699 1
* 528 18681
s 18701
+ 18690 18702
* 7903 18673
s 18704
+ 18692 18705
= 18706 1
+ 11155 528
* 18708 18681
s 18709
+ 14411 7903
* 18711 18673
s 18712
* 1 18673
s 18714
= 18713 18715
= 1 912
= 912 1
+ 298 168
* 18719 527
s 18720
+ 576 298
* 18722 534
s 18723
= 18724 1
+ 11154 528
s 18726
= 1 18711
+ 14411 1
+ 14410 1
s 18730
= 18729 18731
spec 11 11154 2189
spec 18732 528 18733
refl 18708
law 18735
subst 18728 18708 18727 18734 18736
= 18724 193
* 18722 1
+ 586 303
= 18739 18740
+ 578 5
* 18742 1
+ 14898 59
= 18743 18744
all 18745
spec 80 298 2189
spec 18746 168 18747
spec 18741 527 18748
refl 18721
law 18750
subst 18738 18720 18726 18749 18751
subst 18725 18727 18708 18737 18752
* 1 534
s 18754
= 912 18755
+ 298 17
s 18757
= 1 18722
addS 298 17
law 18760
refl 18719
law 18762
subst 18759 18719 18758 18761 18763
= 578 193
+ 576 112
= 1 18766
refl 18757
law 18768
subst 18767 18757 127 2189 18769
refl 576
law 18771
subst 18765 127 18757 18770 18772
subst 16218 18758 18719 18764 18773
refl 17912
law 18775
subst 18756 576 18719 18774 18776
subst 18718 18721 18708 18753 18777
subst 18717 17912 18708 18778 18776
refl 18710
law 18780
subst 18716 18708 17912 18779 18781
+ 18690 18701
s 18783
+ 18692 18704
s 18785
= 18786 193
= 1 18712
* 18711 1
* 14411 1
* 7903 1
+ 18790 18791
= 18789 18792
+ 1046 5
* 18794 1
* 1046 1
+ 18796 59
= 18795 18797
all 18798
spec 80 11155 2189
spec 18799 528 18800
spec 18793 18681 18801
refl 18709
law 18803
subst 18788 18709 18783 18802 18804
refl 18784
law 18806
subst 18787 18783 18709 18805 18807
addS 18690 18701
law 18809
subst 18707 18784 18710 18808 18810
subst 18707 18710 18686 18782 18811
+ 18692 193
= 18699 18813
= 1 18704
= 18704 1
* 168 10927
* 527 18680
* 18817 18818
* 534 18672
* 1 18820
= 18821 18697
* 298 18671
= 1 18823
= 18823 1
* 298 10913
* 298 17
* 576 18827
= 18828 586
refl 18826
law 18830
subst 18829 10913 527 2189 18831
+ 18333 16658
+ 13449 18833
+ 5 18834
= 1 18828
= 18828 1
+ 5 13449
* 16819 18838
* 16195 16664
= 18840 1
+ 18838 18833
+ 16664 1
+ 17 18031
= 18843 18844
spec 15958 13449 15959
spec 18845 18833 18846
* 51 18838
* 112 18838
+ 18848 18849
* 51 16664
* 127 16664
+ 18851 18852
= 18853 1
+ 18838 18849
+ 16664 18852
= 18856 18843
= 18852 1
+ 16658 18333
+ 1 16681
= 18003 18860
spec 15 16658 2189
spec 18861 18333 18862
* 112 13449
+ 148 18864
* 127 9416
+ 146 18866
= 18867 1
+ 16658 18864
+ 16681 18866
= 18870 18003
= 18866 1
* 5 363
* 17 1237
= 18874 70
refl 18873
law 18876
subst 18875 363 9416 9857 18877
* 16658 17
* 16681 1
* 17 2246
= 18880 18881
spec 18066 112 18067
spec 18882 17 18883
* 148 17
* 146 112
= 18886 4617
refl 18885
law 18888
subst 18887 148 16658 17387 18889
= 1 18886
* 146 1
* 127 70
= 18892 18893
spec 17362 5 17363
spec 18894 17 18895
subst 18891 18885 18864 18896 18889
subst 18872 18885 18879 18890 18897
subst 18872 18879 18873 18884 18898
subst 18872 18873 18333 18878 18899
refl 18869
law 18901
subst 18871 18864 18333 18900 18902
+ 1 18866
= 18867 18904
refl 18865
law 18906
subst 18905 148 16658 17387 18907
subst 18868 18869 18859 18903 18908
* 127 25
+ 146 2246
= 18910 18911
spec 5637 5 5638
spec 18912 13449 18913
subst 18858 18865 18859 18909 18914
subst 18858 18859 18833 18863 18915
refl 18855
law 18917
subst 18857 18849 18833 18916 18918
+ 1 18852
= 18853 18920
= 18851 1
* 51 13449
+ 760 18923
+ 891 9793
= 18925 1
+ 5 18923
+ 17 9793
= 18928 25
spec 56 13449 2189
refl 18927
law 18931
subst 18929 18923 13449 18930 18932
= 18925 9798
refl 18924
law 18935
subst 18934 760 5 17443 18936
subst 18926 18927 18838 18933 18937
spec 17450 13449 17451
subst 18922 18924 18838 18938 18939
refl 18850
law 18941
subst 18921 18848 18838 18940 18942
subst 18854 18855 18842 18919 18943
spec 17544 18838 17545
subst 18841 18850 18842 18944 18945
subst 18841 18842 18835 18847 18946
* 16819 10913
* 16195 18827
= 18949 17542
= 18827 1
* 18552 5
* 16819 17
= 18953 1
+ 760 69
+ 891 363
= 18956 1
+ 5 69
+ 17 363
= 18959 25
refl 18958
law 18961
subst 18960 69 13449 13453 18962
= 18956 8964
refl 18955
law 18965
subst 18964 760 5 17443 18966
subst 18957 18958 18838 18963 18967
= 17524 17527
spec 4612 17 4613
spec 18969 5 18970
subst 18954 18955 18838 18968 18971
= 18827 10527
= 298 1
spec 13935 51 13936
= 1 17015
= 17015 1
= 17020 193
add0 17
law 18979
refl 18576
law 18981
subst 18978 18575 17 18980 18982
addS 17 0
law 18984
subst 18977 18576 168 18983 18985
refl 18570
law 18987
subst 18976 18570 168 18986 18988
subst 18974 18570 18552 18975 18989
refl 10913
law 18991
subst 18973 168 18552 18990 18992
subst 18951 18952 18838 18972 18993
refl 18948
law 18995
subst 18950 10913 18838 18994 18996
* 1 18827
= 18828 18998
subst 18999 298 16819 17033 18831
subst 18837 18948 18839 18997 19000
subst 18837 18839 18835 18947 19001
subst 18836 18826 18835 19002 18831
+ 5 16658
* 18552 19004
+ 17 16681
* 16819 19006
= 19007 1
+ 13449 18333
+ 19004 19009
+ 9416 18431
+ 19006 19011
= 19012 1
+ 16658 19009
+ 5 19014
+ 16681 19011
+ 17 19016
= 19017 25
= 19016 1
+ 13449 18859
+ 16681 18431
+ 9416 19021
= 19022 18031
refl 19020
law 19024
subst 19023 18859 18833 18863 19025
+ 16681 18031
+ 9416 18003
= 19027 19028
+ 16790 8
+ 16790 1
+ 5 19031
= 19030 19032
all 19033
spec 34 16658 2189
spec 19034 13449 19035
spec 19029 18333 19036
subst 19019 19020 18834 19026 19037
refl 19015
law 19039
subst 19018 19014 18834 19038 19040
+ 19006 1
+ 17 18003
= 19042 19043
spec 15958 16658 15959
spec 19044 19009 19045
subst 19013 19015 18835 19041 19046
* 51 19004
* 17 19004
+ 19048 19049
* 51 19006
* 112 19006
+ 19051 19052
= 19053 1
+ 19004 19049
+ 19006 19052
= 19056 19042
= 19052 1
+ 69 18467
* 112 16681
+ 363 19060
= 19061 1
+ 13449 18467
+ 9416 19060
= 19064 18031
= 19060 1
* 13449 112
spec 18102 112 18103
* 363 127
= 19069 5610
refl 18477
law 19071
subst 19070 69 13449 13453 19072
= 1 19069
spec 18375 112 18376
subst 19074 18477 18467 19075 19072
subst 19066 18477 19067 19073 19076
subst 19066 19067 18333 19068 19077
refl 19063
law 19079
subst 19065 18467 18333 19078 19080
+ 1 19060
= 19061 19082
refl 19059
law 19084
subst 19083 69 13449 13453 19085
subst 19062 19063 19009 19081 19086
* 112 25
+ 363 253
= 19088 19089
spec 4431 5 4432
spec 19090 16658 19091
subst 19058 19059 19009 19087 19092
refl 19055
law 19094
subst 19057 19049 19009 19093 19095
+ 1 19052
= 19053 19097
= 19051 1
+ 760 18138
* 51 16681
+ 891 19101
= 19102 1
+ 5 18138
+ 17 19101
= 19105 25
spec 56 16658 2189
refl 19104
law 19108
subst 19106 18138 16658 19107 19109
+ 1 19101
= 19102 19111
refl 19100
law 19113
subst 19112 760 5 17443 19114
subst 19103 19104 19004 19110 19115
spec 17450 16658 17451
subst 19099 19100 19004 19116 19117
refl 19050
law 19119
subst 19098 19048 19004 19118 19120
subst 19054 19055 19010 19096 19121
spec 18969 19004 18970
subst 19008 19050 19010 19122 19123
subst 19008 19010 18835 19047 19124
* 18552 10927
* 16819 18671
= 19127 17524
= 18671 1
* 16819 5
* 16195 17
= 19131 1
+ 760 148
+ 891 146
= 19134 1
+ 5 148
+ 17 146
= 19137 25
refl 19136
law 19139
subst 19138 148 16658 17387 19140
+ 1 146
= 19134 19142
refl 19133
law 19144
subst 19143 760 5 17443 19145
subst 19135 19136 19004 19141 19146
spec 17544 5 17545
subst 19132 19133 19004 19147 19148
= 18671 10527
refl 10927
law 19151
subst 19150 298 16819 17033 19152
subst 19129 19130 19004 19149 19153
refl 19126
law 19155
subst 19128 10927 19004 19154 19156
* 1 18671
= 18823 19158
refl 18817
law 19160
subst 19159 168 18552 18990 19161
subst 18825 19126 19005 19157 19162
subst 18825 19005 18835 19125 19163
subst 18825 18835 18826 19003 19164
subst 18825 18826 11154 18832 19165
subst 18824 18817 11154 19166 19161
* 14410 1
= 19168 18697
= 1 18820
= 18820 1
* 527 298
* 19172 11154
* 534 576
* 19174 14410
* 1 14410
= 19175 19176
* 534 1
= 19178 18754
spec 66 527 2189
spec 19179 298 19180
refl 19173
law 19182
subst 19177 19172 11154 19181 19183
= 1 19175
* 19174 1
* 534 586
= 19186 19187
* 10719 1
* 705 59
= 19189 19190
all 19191
spec 86 527 2189
spec 19192 298 19193
spec 19188 11154 19194
subst 19185 19173 18818 19195 19183
subst 19171 19173 18640 19184 19196
refl 18818
law 19198
subst 19170 18818 18640 19197 19199
refl 18641
law 19201
subst 19169 18640 18818 19200 19202
subst 18822 11154 18817 19167 19203
* 18671 1
* 7903 19205
* 18823 19178
= 19206 19207
* 12730 59
* 705 1
* 583 19210
= 19209 19211
all 19212
* 14895 59
* 13642 70
= 19214 19215
all 19216
all 19217
spec 369 168 2189
spec 19218 527 19219
spec 19213 10927 19220
spec 19208 18680 19221
subst 18816 18819 18641 19204 19222
refl 18701
law 19224
subst 18815 18701 18641 19223 19225
refl 18695
law 19227
subst 18814 18641 18701 19226 19228
subst 18700 18703 18686 18812 19229
+ 18692 1
= 18693 19231
refl 18691
law 19233
subst 19232 18639 18642 2189 19234
subst 18694 18695 18686 19230 19235
+ 18673 1
* 14411 19237
+ 18692 18790
= 19238 19239
* 1046 8
+ 18662 18796
= 19241 19242
all 19243
spec 74 11155 2189
spec 19244 18681 19245
spec 19240 1 19246
subst 18689 18691 18686 19236 19247
mp 18687 18688 19248
intro 19249
mp 18679 18683 19250
intro 19251
mp 18670 2189 19252
intro 19253
gen 19254
mp 18645 18661 19255
intro 19256
dne 19257
mp 18638 2189 19258
intro 19259
gen 19260
mp 18535 18629 19261
intro 19262
dne 19263
mp 18532 2189 19264
intro 19265
gen 19266
mp 393 2189 19267
intro 19268
dne 19269
intro 19270
intro 19271
intro 19272
intro 19273
gen 19274
gen 19275
gen 19276
gen 19277
mp 416 18522 19278
intro 19279
* 1237 69
= 19281 1
* 112 83
* 112 69
* 127 19284
= 19285 1
* 112 16968
* 146 148
= 1 19288
spec 18894 70 18895
refl 365
law 19291
subst 19289 365 19287 19290 19292
= 19285 2246
= 19284 1
* 17 148
= 1 19296
= 19296 1
= 19296 70
refl 16968
law 19300
subst 19299 70 10527 18088 19301
subst 19298 18465 18329 18486 19302
subst 19297 16968 18329 19303 19301
* 17 64
= 18864 1
* 1 69
= 18873 59
refl 19307
law 19309
subst 19308 69 13449 13453 19310
* 10527 5
spec 18082 5 18083
* 70 5
= 18885 10527
refl 19314
law 19316
subst 19315 70 10527 18088 19317
= 1 18885
spec 18065 5 18093
subst 19319 19314 19305 19320 19317
subst 19306 19314 19312 19318 19321
subst 19306 19312 19307 19313 19322
subst 19306 19307 18329 19311 19323
= 19284 253
refl 83
law 19326
subst 19325 59 64 18058 19327
subst 19295 19305 18329 19324 19328
subst 19295 18329 16968 19304 19329
refl 19283
law 19331
subst 19294 83 16968 19330 19332
subst 19286 19287 365 19293 19333
spec 17361 59 17364
subst 19282 19283 365 19334 19335
gen 19336
gen 19337
gen 19338
gen 19339
mp 370 19280 19340
intro 19341
spec 352 1 2189
mp 244 19343 2189
* 17 17969
s 19345
= 10916 19346
imp 19347 89
all 19348
imp 19349 89
s 59
* 6 19351
= 19352 356
spec 19348 19351 2189
s 64
* 193 19355
* 1 1
* 1 19357
s 19358
= 19356 19359
subst 2261 5 193 2189 4239
* 6 5
s 19362
* 12366 19363
= 19364 1
+ 19357 19358
+ 19357 19366
+ 19357 19367
+ 1 19368
+ 1 19369
+ 1 19370
+ 51 19371
+ 51 19372
* 193 193
* 193 19374
s 19375
* 6 6
* 6 19377
s 19378
= 1 19379
= 19379 1
+ 19372 51
+ 354 355
+ 354 19383
+ 354 19384
+ 5 19385
+ 5 19386
+ 5 19387
+ 51 19388
+ 19389 51
= 19390 1
+ 19371 51
+ 51 19392
+ 19388 51
+ 51 19394
= 19395 231
= 19394 1
+ 51 19370
+ 1 19398
spec 17480 19370 17482
+ 19370 51
+ 1 19401
+ 19387 51
+ 5 19403
= 19404 8
= 19403 1
+ 51 19369
+ 1 19407
spec 17480 19369 17482
+ 19369 51
+ 1 19410
+ 19386 51
+ 5 19412
= 19413 8
= 19412 1
+ 51 19368
+ 1 19416
spec 17480 19368 17482
+ 19368 51
+ 1 19419
+ 19385 51
+ 5 19421
= 19422 8
= 19421 1
+ 51 19367
+ 19357 19425
+ 354 231
+ 354 1
+ 51 19428
= 19427 19429
+ 17969 8
+ 17969 1
+ 5 19432
= 19431 19433
all 19434
spec 34 19357 2189
spec 19435 51 19436
spec 19430 19367 19437
+ 19367 51
+ 19357 19439
+ 19384 51
+ 354 19441
= 19442 19428
= 19441 1
+ 51 19366
+ 19357 19445
spec 19430 19366 19437
+ 19366 51
+ 19357 19448
+ 19383 51
+ 354 19450
= 19451 19428
= 19450 1
+ 51 19358
+ 19357 19454
spec 19430 19358 19437
+ 19358 51
+ 19357 19457
+ 355 51
+ 354 19459
= 19460 19428
+ 355 1
+ 1 355
= 19462 19463
spec 15 19358 2189
spec 19464 51 19465
refl 19458
law 19467
subst 19461 19457 19454 19466 19468
+ 19383 1
+ 354 19462
= 19470 19471
+ 17969 5
+ 19473 1
= 19474 19431
all 19475
spec 23 19357 2189
spec 19476 19358 19477
spec 19472 51 19478
subst 19453 19458 19455 19469 19479
subst 19453 19455 19445 19456 19480
refl 19449
law 19482
subst 19452 19448 19445 19481 19483
+ 19384 1
+ 354 19470
= 19485 19486
spec 19476 19366 19477
spec 19487 51 19488
subst 19444 19449 19446 19484 19489
subst 19444 19446 19425 19447 19490
refl 19440
law 19492
subst 19443 19439 19425 19491 19493
+ 19385 1
+ 354 19485
= 19495 19496
spec 19476 19367 19477
spec 19497 51 19498
subst 19424 19440 19426 19494 19499
subst 19424 19426 19416 19438 19500
refl 19420
law 19502
subst 19423 19419 19416 19501 19503
+ 19386 1
+ 5 19495
= 19505 19506
spec 22 19368 9719
spec 19507 51 19508
subst 19415 19420 19417 19504 19509
subst 19415 19417 19407 19418 19510
refl 19411
law 19512
subst 19414 19410 19407 19511 19513
+ 19387 1
+ 5 19505
= 19515 19516
spec 22 19369 9719
spec 19517 51 19518
subst 19406 19411 19408 19514 19519
subst 19406 19408 19398 19409 19520
refl 19402
law 19522
subst 19405 19401 19398 19521 19523
+ 19388 1
+ 5 19515
= 19525 19526
spec 22 19370 9719
spec 19527 51 19528
subst 19397 19402 19399 19524 19529
subst 19397 19399 19372 19400 19530
refl 19393
law 19532
subst 19396 19392 19372 19531 19533
+ 19389 1
+ 51 19525
= 19535 19536
spec 4685 19371 4686
spec 19537 51 19538
subst 19391 19393 19373 19534 19539
s 19372
= 1 19390
+ 19372 0
s 19543
+ 19389 0
s 19545
= 19546 193
add0 19372
law 19548
refl 19544
law 19550
subst 19547 19543 19372 19549 19551
addS 19372 0
law 19553
subst 19391 19544 19541 19552 19554
refl 19382
law 19556
subst 19542 19382 19541 19555 19557
= 19379 193
= 19378 1
+ 1 19357
+ 1 19561
+ 51 19562
* 231 19563
+ 5 354
+ 5 19565
+ 51 19566
* 4608 19567
= 19568 1
+ 1 19367
+ 19563 19570
+ 5 19384
+ 19567 19572
= 19573 1
+ 19562 19570
+ 51 19575
+ 19566 19572
+ 51 19577
= 19578 231
= 19577 1
+ 19561 19570
+ 1 19581
+ 19565 19572
+ 5 19583
= 19584 8
= 19583 1
+ 19357 19570
+ 1 19587
+ 354 19572
+ 5 19589
= 19590 8
+ 354 8
+ 5 19428
= 19592 19593
spec 19435 1 19436
spec 19594 19367 19595
refl 19588
law 19597
subst 19591 19587 19369 19596 19598
+ 19565 1
= 19600 19593
spec 22 19357 9719
spec 19601 19570 19602
subst 19586 19588 19370 19599 19603
refl 19582
law 19605
subst 19585 19581 19370 19604 19606
+ 19566 1
+ 5 19600
= 19608 19609
spec 22 19561 9719
spec 19610 19570 19611
subst 19580 19582 19371 19607 19612
refl 19576
law 19614
subst 19579 19575 19371 19613 19615
+ 19567 1
+ 51 19608
= 19617 19618
spec 4685 19562 4686
spec 19619 19570 19620
subst 19574 19576 19372 19616 19621
* 51 19563
* 1 19563
+ 19623 19624
* 51 19567
* 5 19567
+ 19626 19627
= 19628 1
+ 19563 19624
+ 19567 19627
= 19631 19617
= 19627 1
* 1 19562
+ 52 19634
* 5 19566
+ 16050 19636
= 19637 1
+ 1 19634
+ 5 19636
= 19640 8
= 19636 1
* 1 19561
+ 19357 19643
* 5 19565
+ 354 19645
= 19646 19428
* 5 8
+ 354 59
= 19648 19649
spec 73 1 16103
spec 19650 19357 19651
refl 19644
law 19653
subst 19647 19643 19366 19652 19654
spec 19650 19561 19651
subst 19642 19644 19367 19655 19656
refl 19639
law 19658
subst 19641 19634 19367 19657 19659
+ 1 19636
= 19637 19661
refl 19635
law 19663
subst 19662 52 1 16111 19664
subst 19638 19639 19570 19660 19665
spec 16118 19562 16119
subst 19633 19635 19570 19666 19667
refl 19630
law 19669
subst 19632 19624 19570 19668 19670
+ 1 19627
= 19628 19672
= 19626 1
* 51 19562
+ 12388 19675
* 51 19566
+ 12388 19677
= 19678 1
+ 51 19675
+ 51 19677
= 19681 231
= 19677 1
* 51 19561
+ 55 19684
* 51 19565
+ 760 19686
= 19687 1
+ 1 19684
+ 5 19686
= 19690 8
= 19686 1
* 51 19357
+ 55 19693
* 51 354
+ 760 19695
= 19696 1
+ 1 19693
+ 5 19695
= 19699 8
spec 56 19357 2189
refl 19698
law 19702
subst 19700 19693 19357 19701 19703
+ 1 19695
= 19696 19705
refl 19694
law 19707
subst 19706 55 1 9807 19708
subst 19697 19698 19561 19704 19709
spec 5104 19357 9812
subst 19692 19694 19561 19710 19711
refl 19689
law 19713
subst 19691 19684 19561 19712 19714
+ 1 19686
= 19687 19716
refl 19685
law 19718
subst 19717 55 1 9807 19719
subst 19688 19689 19562 19715 19720
spec 5104 19561 9812
subst 19683 19685 19562 19721 19722
refl 19680
law 19724
subst 19682 19675 19562 19723 19725
+ 1 19677
= 19678 19727
refl 19676
law 19729
subst 19728 12388 51 12393 19730
subst 19679 19680 19563 19726 19731
spec 18156 19562 18157
subst 19674 19676 19563 19732 19733
refl 19625
law 19735
subst 19673 19623 19563 19734 19736
subst 19629 19630 19571 19671 19737
spec 4612 1 4613
spec 4611 19563 19739
subst 19569 19625 19571 19738 19740
subst 19569 19571 19372 19622 19741
* 231 19374
* 4608 19377
= 19744 4609
= 19377 1
* 231 231
* 4608 4608
= 19748 1
+ 231 19561
spec 4684 19561 18596
* 1 231
+ 18154 19752
* 51 4608
* 5 4608
+ 19754 19755
= 19756 1
+ 231 19752
+ 4608 19755
= 19759 4682
= 19755 1
+ 52 19357
+ 16050 354
+ 1 354
= 19763 19764
refl 19762
law 19766
subst 19765 52 1 16111 19767
spec 16118 1 16119
subst 19761 19762 19561 19768 19769
refl 19758
law 19771
subst 19760 19752 19561 19770 19772
+ 1 19755
= 19756 19774
= 19754 1
+ 12388 760
= 19777 1
+ 51 55
+ 51 760
= 19780 231
refl 19779
law 19782
subst 19781 55 1 9807 19783
= 19777 10192
refl 18155
law 19786
subst 19785 12388 51 12393 19787
subst 19778 19779 231 19784 19788
spec 18156 1 18157
subst 19776 18155 231 19789 19790
refl 19753
law 19792
subst 19775 18154 231 19791 19793
subst 19757 19758 19750 19773 19794
spec 4611 231 19739
subst 19749 19753 19750 19795 19796
subst 19749 19750 19563 19751 19797
* 231 193
* 4608 6
= 19800 4609
refl 19799
law 19802
subst 19801 193 231 18618 19803
* 1 6
= 19377 19805
refl 19374
law 19807
subst 19806 193 231 18618 19808
subst 19746 19799 19747 19804 19809
subst 19746 19747 19563 19798 19810
refl 19743
law 19812
subst 19745 19374 19563 19811 19813
* 1 19377
= 19378 19815
refl 19375
law 19817
subst 19816 193 231 18618 19818
subst 19560 19743 19564 19814 19819
subst 19560 19564 19372 19742 19820
refl 19376
law 19822
subst 19559 19375 19372 19821 19823
subst 19381 19541 19382 19558 19824
subst 19381 19382 19373 19540 19825
subst 19380 19376 19373 19826 19823
+ 51 19561
* 4680 19828
+ 51 4608
+ 51 19565
* 19830 19831
= 19832 1
+ 1 19570
+ 51 19834
+ 19828 19835
+ 5 19572
+ 51 19837
+ 19831 19838
= 19839 1
+ 19561 19835
+ 51 19841
+ 19565 19838
+ 51 19843
= 19844 231
= 19843 1
+ 19357 19835
+ 1 19847
+ 354 19838
+ 5 19849
= 19850 8
= 19849 1
+ 19357 19834
+ 51 19853
+ 354 19837
+ 51 19855
= 19856 231
= 19855 1
spec 19594 19570 19595
subst 19858 19588 19370 19599 19859
refl 19854
law 19861
subst 19857 19853 19370 19860 19862
spec 19430 19834 19437
subst 19852 19854 19398 19863 19864
refl 19848
law 19866
subst 19851 19847 19398 19865 19867
spec 19601 19835 19602
subst 19846 19848 19399 19868 19869
subst 19846 19399 19372 19400 19870
refl 19842
law 19872
subst 19845 19841 19372 19871 19873
+ 19831 1
+ 51 19600
= 19875 19876
spec 4685 19561 4686
spec 19877 19835 19878
subst 19840 19842 19373 19874 19879
* 51 19828
* 231 19828
+ 19881 19882
* 51 19831
* 4608 19831
+ 19884 19885
= 19886 1
+ 19828 19882
+ 19831 19885
= 19889 19875
= 19885 1
+ 1 19366
+ 19828 19892
+ 5 19383
+ 19831 19894
= 19895 1
+ 19561 19892
+ 51 19897
+ 19565 19894
+ 51 19899
= 19900 231
= 19899 1
+ 19357 19892
+ 1 19903
+ 354 19894
+ 5 19905
= 19906 8
spec 19594 19366 19595
refl 19904
law 19909
subst 19907 19903 19570 19908 19910
spec 19601 19892 19602
subst 19902 19904 19834 19911 19912
refl 19898
law 19914
subst 19901 19897 19834 19913 19915
spec 19877 19892 19878
subst 19896 19898 19835 19916 19917
* 1 19828
+ 19881 19919
* 5 19831
+ 19884 19921
= 19922 1
+ 19828 19919
+ 19831 19921
= 19925 19875
= 19921 1
+ 52 19643
+ 16050 19645
= 19929 1
+ 1 19643
+ 5 19645
= 19932 8
refl 19931
law 19934
subst 19933 19643 19366 19652 19935
+ 1 19645
= 19929 19937
refl 19928
law 19939
subst 19938 52 1 16111 19940
subst 19930 19931 19892 19936 19941
spec 16118 19561 16119
subst 19927 19928 19892 19942 19943
refl 19924
law 19945
subst 19926 19919 19892 19944 19946
+ 1 19921
= 19922 19948
= 19884 1
+ 12388 19684
+ 12388 19686
= 19952 1
+ 51 19684
+ 51 19686
= 19955 231
refl 19954
law 19957
subst 19956 19684 19561 19712 19958
= 19952 19716
refl 19951
law 19961
subst 19960 12388 51 12393 19962
subst 19953 19954 19828 19959 19963
spec 18156 19561 18157
subst 19950 19951 19828 19964 19965
refl 19920
law 19967
subst 19949 19881 19828 19966 19968
subst 19923 19924 19893 19947 19969
spec 4611 19828 19739
subst 19891 19920 19893 19970 19971
subst 19891 19893 19835 19918 19972
refl 19888
law 19974
subst 19890 19882 19835 19973 19975
+ 1 19885
= 19886 19977
refl 19883
law 19979
subst 19978 19881 19828 19966 19980
subst 19887 19888 19836 19976 19981
* 19830 1
+ 55 4609
= 19983 19984
spec 4612 231 4613
spec 19985 19828 19986
subst 19833 19883 19836 19982 19987
subst 19833 19836 19373 19880 19988
* 193 1
s 19990
* 4680 19991
* 19830 19363
= 19993 19983
= 19363 1
+ 19561 51
+ 19565 51
= 19997 1
+ 51 19357
+ 1 19999
spec 17480 19357 17482
+ 19357 51
+ 1 20002
+ 354 51
+ 5 20004
= 20005 8
= 19428 19764
spec 15 19357 2189
spec 20007 51 20008
refl 20003
law 20010
subst 20006 20002 19999 20009 20011
spec 19601 51 19602
subst 19998 20003 20000 20012 20013
subst 19998 20000 19828 20001 20014
s 19561
= 1 19997
+ 19561 0
s 20018
+ 19565 0
s 20020
= 20021 193
add0 19561
law 20023
refl 20019
law 20025
subst 20022 20018 19561 20024 20026
addS 19561 0
law 20028
subst 19998 20019 20016 20027 20029
refl 19996
law 20031
subst 20017 19996 20016 20030 20032
= 19363 193
= 19362 1
* 231 1
* 4608 5
= 20037 1
+ 55 19357
+ 760 354
= 20040 19764
refl 20039
law 20042
subst 20041 55 1 9807 20043
spec 4611 1 19739
subst 20038 20039 19561 20044 20045
= 19362 64
refl 19990
law 20048
subst 20047 193 231 18618 20049
subst 20035 20036 19561 20046 20050
refl 19991
law 20052
subst 20034 19990 19561 20051 20053
subst 19995 20016 19996 20033 20054
subst 19995 19996 19828 20015 20055
refl 19992
law 20057
subst 19994 19991 19828 20056 20058
* 1 19363
= 19364 20060
s 193
= 12366 1
+ 231 51
+ 4608 51
= 20065 1
+ 51 18600
+ 51 18568
= 20068 231
refl 20067
law 20070
subst 20069 18600 231 18602 20071
spec 4684 51 18596
subst 20066 20067 4680 20072 20073
s 231
= 1 20065
+ 231 0
s 20077
+ 4608 0
s 20079
= 20080 193
add0 231
law 20082
refl 20078
law 20084
subst 20081 20077 231 20083 20085
addS 231 0
law 20087
subst 20066 20078 20075 20086 20088
refl 20064
law 20090
subst 20076 20064 20075 20089 20091
= 12366 193
refl 20062
law 20094
subst 20093 193 231 18618 20095
subst 20063 20075 20064 20092 20096
subst 20063 20064 4680 20074 20097
* 20062 19991
refl 20099
law 20100
subst 20061 20062 4680 20098 20101
subst 19365 19992 19829 20059 20102
subst 19365 19829 19373 19989 20103
subst 19365 19373 19376 19827 20104
subst 19360 193 5 19361 20105
mp 19353 19354 20106
intro 20107
mp 19350 2189 20108
intro 20109
gen 20110
mp 196 19344 20111
intro 20112
dne 20113
intro 20114
gen 20115
mp 362 19342 20116
intro 20117
spec 198 1 2189
spec 2213 1 2214
mp 244 20120 2189
subst 5743 1 0 2189 6520
mp 2211 20121 20122
intro 20123
mp 192 20119 20124
intro 20125
gen 20126
mp 353 20118 20127
intro 20128
imp 331 89
all 20130
= 14704 17
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
imp 631 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
* 193 5
spec 315 20142 2189
spec 20141 17 20143
imp 639 89
all 20145
imp 20146 89
spec 20145 1 2189
imp 14711 639
* 396 1
+ 20150 5
= 20151 527
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 1210 20156
imp 20157 89
imp 20158 1219
all 20159
= 324 534
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 322 20165
imp 20166 89
imp 20167 11964
all 20168
all 20169
spec 344 112 2189
spec 20170 17 20171
spec 20160 5 20172
spec 20149 1 20173
mp 331 20174 2189
mp 340 20148 20175
intro 20176
mp 20147 2189 20177
intro 20178
gen 20179
mp 20131 20144 20180
intro 20181
dne 20182
gen 20183
gen 20184
gen 20185
mp 351 20129 20186
intro 20187
mp 330 2189 14846
intro 20189
dne 20190
mp 322 2189 20191
mp 328 2189 2189
intro 20193
intro 20194
mp 330 2189 20195
intro 20196
dne 20197
spec 479 1 2189
= 1 14859
subst 20200 324 127 2189 14867
subst 10892 324 333 14868 20201
mp 334 20199 20202
intro 20203
mp 481 2189 20204
intro 20205
gen 20206
mp 327 20198 20207
intro 20208
dne 20209
mp 337 20192 20210
intro 20211
intro 20212
gen 20213
gen 20214
gen 20215
gen 20216
mp 345 20188 20217
intro 20218
= 304 168
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 302 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 314 20229
all 20230
= 7 168
imp 20232 89
all 20233
imp 20234 89
+ 10916 5
= 20236 0
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
imp 20235 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
ind 314
+ 58 0
= 20248 0
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 235 20253
imp 20254 89
spec 20244 0 2189
mp 235 2189 18537
* 193 0
+ 20258 0
= 20259 0
spec 20250 0 2189
* 6 0
+ 20262 0
= 20263 1
mul0 193
law 20265
add0 20258
law 20267
subst 20264 20258 0 20266 20268
mp 20260 20261 20269
intro 20270
mp 20252 20257 20271
intro 20272
mp 20255 20256 20273
intro 20274
mp 20246 20247 20275
+ 586 5
= 20277 298
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 12794 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
mp 308 2189 2189
intro 20288
intro 20289
mp 310 2189 20290
intro 20291
dne 20292
+ 14898 5
= 20294 576
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
imp 17733 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
= 6 298
imp 20305 89
+ 12795 1
= 20307 576
imp 20308 89
all 20309
imp 20310 89
+ 586 168
= 20312 298
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20311 20317
imp 20318 89
spec 20302 6 2189
imp 18567 89
+ 1497 1
= 20322 5
imp 20323 89
all 20324
imp 20325 89
imp 20321 20326
imp 11052 20327
spec 210 6 2189
spec 20328 298 20329
mp 14133 20330 2189
mp 20306 20331 2189
mp 20311 2189 20332
+ 303 6
= 20334 168
spec 20314 1 2189
+ 583 168
= 20337 1
s 304
s 14889
= 20340 193
refl 20339
law 20342
subst 20341 304 17 2189 20343
addS 303 5
law 20345
subst 20338 20339 168 20344 20346
mp 20335 20336 20347
intro 20348
mp 20316 20333 20349
intro 20350
mp 20319 20320 20351
intro 20352
mp 20304 2189 20353
intro 20354
+ 586 0
= 20356 298
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 8081 20361
imp 20362 89
spec 20302 0 2189
mp 8081 2189 8126
* 298 193
+ 20366 0
= 20367 168
spec 20358 193 2189
+ 15316 0
= 20370 1
+ 303 298
= 15160 1
+ 64 1
+ 64 168
= 20374 20375
= 1 576
= 1 168
refl 6
law 20379
subst 20378 6 298 2189 20380
refl 298
law 20382
subst 20377 298 6 20381 20383
+ 58 6
refl 20385
law 20386
subst 20376 6 298 20384 20387
subst 20373 20334 168 20347 20388
mulS 298 1
law 20390
add0 20366
law 20392
subst 20371 20366 20372 20391 20393
subst 20371 20372 168 20389 20394
mp 20368 20369 20395
intro 20396
mp 20360 20365 20397
intro 20398
mp 20363 20364 20399
intro 20400
mp 20304 2189 20401
intro 20402
mp 20306 20355 20403
intro 20404
dne 20405
mp 20304 2189 20406
intro 20407
gen 20408
mp 307 20293 20409
intro 20410
dne 20411
intro 20412
mp 310 2189 15049
intro 20414
dne 20415
mp 302 20413 20416
mp 20287 2189 20417
intro 20418
gen 20419
mp 313 2189 20420
intro 20421
dne 20422
intro 20423
gen 20424
mp 20231 20276 20425
gen 20426
mp 316 20219 20427
intro 20428
= 8 298
imp 20430 89
all 20431
imp 20432 89
imp 20433 283
imp 244 20434
all 20435
imp 20436 287
imp 20437 89
imp 20438 89
imp 244 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 295 20444
all 20445
imp 216 89
all 20447
imp 20448 89
imp 20449 283
imp 244 20450
all 20451
imp 20452 200
imp 20453 89
imp 20454 89
imp 244 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
ind 295
= 59 168
imp 20462 89
all 20463
imp 20464 89
imp 20449 20465
imp 244 20466
all 20467
imp 102 89
imp 20468 20469
imp 20470 89
imp 20471 89
imp 235 20472
imp 20473 89
spec 20458 193 2189
spec 10559 1 10560
spec 10558 0 20476
mp 244 20477 2189
mp 20449 20478 2189
mp 11130 11131 20479
intro 20480
dne 20481
intro 20482
intro 20483
gen 20484
mp 20468 2189 20485
mp 102 20486 14686
intro 20487
mp 20471 20257 20488
intro 20489
mp 20474 20475 20490
intro 20491
mp 20460 20461 20492
imp 861 283
imp 244 20494
all 20495
imp 650 89
imp 20496 20497
imp 20498 89
imp 20499 89
imp 244 20500
imp 20501 89
imp 20502 89
all 20503
imp 20504 89
* 5 168
= 231 20506
imp 20507 89
all 20508
imp 20509 89
* 17 298
= 59 20511
imp 20512 89
all 20513
imp 20514 89
imp 20433 20515
imp 244 20516
all 20517
= 113 20506
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 20518 20523
imp 20524 89
imp 20525 89
imp 20510 20526
imp 20527 89
spec 20503 19805 2189
spec 251 1 2189
spec 250 6 20530
mp 244 20531 2189
spec 235 5 2189
mp 10554 20532 20533
mp 20510 2189 20534
imp 20378 89
= 70 112
imp 20537 89
all 20538
imp 20539 89
= 70 148
imp 20541 89
all 20542
imp 20543 89
imp 20540 20544
spec 264 1 2189
spec 263 5 20546
spec 20545 168 20547
imp 378 431
imp 244 20549
spec 20550 1 2189
mp 244 20551 2189
spec 266 17 17851
spec 209 168 15418
mp 20433 20554 2189
mp 20536 20555 2189
mp 302 20553 20556
mp 279 20552 20557
mp 283 20548 20558
mp 20515 2189 20559
intro 20560
= 64 20506
spec 20513 5 2189
= 10527 20511
subst 5743 1 168 2189 6520
* 1 298
= 303 20566
spec 66 168 2189
spec 20567 5 20568
subst 20564 168 1 20565 20569
mp 20562 20563 20570
intro 20571
mp 20515 2189 20572
intro 20573
mp 20536 20561 20574
intro 20575
dne 20576
intro 20577
intro 20578
gen 20579
mp 20518 2189 20580
= 8 20506
imp 20582 89
all 20583
imp 20584 89
spec 8055 1 8056
spec 8176 19805 20586
mp 121 20587 2189
spec 274 1 2189
spec 273 6 20589
mp 10554 20590 20533
mp 20585 20588 20591
mp 20522 20581 20592
intro 20593
mp 20525 20535 20594
intro 20595
mp 20528 20529 20596
intro 20597
intro 20598
mp 121 2189 2189
intro 20600
intro 20601
mp 288 2189 20602
intro 20603
dne 20604
mp 121 20599 20605
intro 20606
mp 286 2189 2189
intro 20608
intro 20609
mp 288 2189 20610
intro 20611
dne 20612
mp 286 20607 20613
intro 20614
mp 289 2189 2189
intro 20616
intro 20617
mp 291 2189 20618
intro 20619
dne 20620
mp 289 20615 20621
intro 20622
mp 291 2189 14090
intro 20624
dne 20625
mp 244 20623 20626
intro 20627
mp 292 20628 2189
mp 20505 2189 20629
intro 20630
gen 20631
mp 294 2189 20632
intro 20633
dne 20634
intro 20635
gen 20636
mp 20446 20493 20637
gen 20638
mp 297 20429 20639
intro 20640
+ 4407 1
= 20642 69
imp 20643 89
all 20644
imp 20645 89
= 25 4407
imp 20647 89
all 20648
imp 20649 89
= 113 4409
imp 20651 89
all 20652
imp 20653 89
+ 4409 1
= 20655 5
imp 20656 89
all 20657
imp 20658 89
imp 20659 121
imp 20654 20660
spec 8177 16050 8178
spec 20661 59 20662
= 5 16050
spec 15425 16050 15426
= 1 4407
refl 16050
law 20667
subst 20666 16050 5 16075 20668
mp 20664 20665 20669
mp 20650 20663 20670
= 20655 148
imp 20672 89
all 20673
imp 20674 89
imp 244 20675
imp 17668 20676
= 147 1247
imp 20678 89
all 20679
imp 20680 89
imp 108 20681
imp 15613 20682
all 20683
= 10441 148
imp 20685 89
all 20686
imp 20687 89
imp 108 20688
imp 10887 20689
all 20690
all 20691
spec 157 5 2189
spec 20692 5 20693
spec 20684 51 20694
spec 20677 1 20695
mp 14125 20696 14127
mp 244 20697 2189
mp 20646 20671 20698
intro 20699
gen 20700
gen 20701
mp 275 20641 20702
intro 20703
+ 18570 1
= 20705 18568
imp 20706 89
all 20707
imp 20708 89
= 4271 18
imp 20710 89
all 20711
imp 20712 89
imp 20713 8174
all 20714
spec 166 5 2189
spec 20715 1 20716
spec 164 51 20717
= 169 18568
imp 20719 89
all 20720
imp 20721 89
= 20705 168
imp 20723 89
all 20724
imp 20725 89
+ 17015 1
= 20727 298
imp 20728 89
all 20729
imp 20730 89
= 20727 5
imp 20732 89
all 20733
imp 20734 89
imp 11052 20735
imp 20731 20736
+ 16219 1
= 20738 17
imp 20739 89
all 20740
imp 20741 89
= 20738 5
imp 20743 89
all 20744
imp 20745 89
imp 108 20746
imp 20742 20747
all 20748
spec 125 18568 2189
spec 20749 6 20750
spec 20737 18600 20751
= 18568 6
imp 18572 20735
spec 110 18568 2189
spec 20754 6 20755
subst 20378 6 4608 18589 20380
subst 18572 4608 6 20757 18569
mp 20753 20756 20758
mp 20726 20752 20759
= 7 18568
imp 20761 89
all 20762
imp 20763 89
imp 186 11052
imp 10900 20765
spec 14184 193 14185
spec 20766 18600 20767
mp 173 20768 2189
= 193 18600
imp 18599 186
spec 110 193 2189
spec 20771 18600 20772
subst 18603 18600 231 18602 18616
subst 18599 231 18600 20774 18618
mp 20770 20773 20775
mp 20764 20769 20776
mp 20722 20760 20777
mp 20709 20718 20778
intro 20779
gen 20780
gen 20781
mp 268 20704 20782
intro 20783
= 2246 363
imp 20785 89
all 20786
imp 20787 89
* 112 64
= 20789 69
spec 20786 64 2189
* 127 13449
= 20792 1
* 253 5
* 1247 17
= 20795 10527
refl 20794
law 20797
subst 20796 253 17 2189 20798
= 1 20795
spec 17362 1 17363
spec 16898 5 20801
subst 20800 20794 20789 20802 20798
subst 20793 20794 69 20799 20803
mp 20790 20791 20804
intro 20805
mp 20788 2189 20806
intro 20807
gen 20808
mp 256 2189 20809
intro 20810
dne 20811
intro 20812
gen 20813
gen 20814
gen 20815
mp 265 20784 20816
intro 20817
+ 12388 1
= 20819 69
imp 20820 89
all 20821
imp 20822 89
= 231 12388
imp 20824 89
all 20825
imp 20826 89
= 20819 5
imp 20828 89
all 20829
imp 20830 89
imp 20831 244
imp 20827 20832
spec 10559 12388 10560
spec 20833 59 20834
= 51 12388
= 51 1
imp 20837 244
spec 110 51 2189
spec 20838 12388 20839
= 1 12388
refl 12388
law 20842
subst 20841 12388 51 12393 20843
mp 20836 20840 20844
mp 20827 20835 20845
= 20819 148
imp 20847 89
all 20848
imp 20849 89
imp 244 20850
imp 508 20851
= 15624 1247
imp 20853 89
all 20854
imp 20855 89
imp 108 20856
imp 374 20857
all 20858
spec 15639 5 15640
spec 20859 51 20860
spec 20852 1 20861
mp 240 20862 2189
mp 244 20863 2189
mp 20823 20846 20864
intro 20865
intro 20866
gen 20867
gen 20868
mp 252 20818 20869
intro 20870
gen 10567
mp 236 20871 20872
intro 20873
imp 117 89
= 221 220
= 220 2228
= 17 112
imp 20877 20878
imp 11153 20879
= 2228 221
imp 20881 1253
imp 8174 20882
all 20883
spec 226 5 2189
spec 20884 17 20885
spec 20880 1 20886
imp 20497 378
spec 206 17 2189
spec 20888 5 20889
mp 20875 20890 2189
mp 390 20887 20891
* 112 6
= 1 20893
refl 220
law 20895
subst 20894 220 221 2189 20896
mp 20876 20892 20897
subst 2261 5 17 20898 4239
mp 37 2189 20899
intro 20900
= 2228 220
imp 20902 10636
imp 132 20903
= 2231 221
= 127 5
imp 20905 20906
imp 8048 20907
all 20908
spec 226 17 2189
spec 20909 5 20910
spec 20904 1 20911
mp 117 20912 2189
mp 222 20913 2189
mp 37 2189 20914
intro 20915
mp 20875 20901 20916
intro 20917
dne 20918
intro 20919
gen 20920
gen 20921
gen 20922
mp 230 20874 20923
intro 20924
= 19805 0
= 127 128
= 1 8255
refl 17019
law 20929
subst 20928 17019 112 17023 20930
subst 20927 0 1 20122 20931
subst 14586 113 17 2189 20932
intro 20933
= 20374 0
= 16698 0
imp 20936 191
spec 218 64 2189
spec 20937 1 20938
+ 13449 5
= 20940 1
= 1 20506
mulS 1 5
law 20943
refl 19805
law 20945
subst 20942 19805 20374 20944 20946
subst 20941 19805 0 2189 20947
mp 20935 20939 20948
mp 191 20934 20949
intro 20950
+ 20893 19805
+ 20893 0
= 20952 20953
+ 1 20506
= 20955 7333
= 20506 0
imp 20956 20957
+ 1 20511
= 20959 13
= 20511 5
imp 20960 20961
all 20962
spec 46 19805 2189
spec 20963 0 20964
spec 20958 20893 20965
* 127 168
+ 20967 20506
= 20968 1
* 113 6
* 4270 168
= 20971 1
* 17 6
* 112 168
= 20974 1
+ 20967 0
= 1 20976
add0 20893
law 20978
refl 20953
law 20980
subst 20977 20953 20893 20979 20981
= 1 20967
refl 20893
law 20984
subst 20983 20893 20973 2189 20985
subst 20975 20893 20953 20982 20986
* 1 168
= 20971 20988
refl 20970
law 20990
subst 20989 113 17 2189 20991
subst 20972 20973 20953 20987 20992
+ 16658 112
+ 64 20994
+ 1 20995
= 1 20971
* 13934 4608
* 8181 18552
= 20999 1
+ 1 64
+ 21001 20994
+ 18838 1
+ 5 16698
= 21003 21004
spec 22 64 9719
spec 21005 20994 21006
* 1 4608
* 112 4608
+ 21008 21009
* 5 18552
* 127 18552
+ 21011 21012
= 21013 1
+ 21001 21009
+ 18838 21012
= 21016 21003
= 21012 1
+ 112 16658
spec 6710 16658 6711
+ 4409 148
+ 4332 146
= 21022 1
+ 112 148
+ 127 146
= 21025 128
refl 21024
law 21027
subst 21026 148 16658 17387 21028
= 21022 19142
refl 21021
law 21031
subst 21030 4409 112 5620 21032
subst 21023 21024 21019 21029 21033
spec 5632 5 5639
subst 21018 21021 21019 21034 21035
subst 21018 21019 20994 21020 21036
refl 21015
law 21038
subst 21017 21009 20994 21037 21039
+ 1 21012
= 21013 21041
= 21011 1
+ 52 64
+ 16050 13449
+ 1 13449
= 21045 21046
refl 21044
law 21048
subst 21047 52 1 16111 21049
spec 16118 5 16119
subst 21043 21044 21001 21050 21051
refl 21010
law 21053
subst 21042 21008 21001 21052 21054
subst 21014 21015 21002 21040 21055
* 8181 1
+ 59 2246
= 21057 21058
spec 79 112 16129
spec 21059 4608 21060
subst 21000 21010 21002 21056 21061
subst 21000 21002 20996 21007 21062
* 13934 6
* 8181 168
= 21065 21057
refl 21064
law 21067
subst 21066 6 4608 18589 21068
spec 6710 1 6711
subst 20989 113 13934 21070 20991
subst 20972 21064 20998 21069 21071
subst 20972 20998 20996 21063 21072
subst 20997 20970 20996 21073 20991
+ 20994 21001
+ 16681 127
+ 21076 18838
= 21077 1
+ 64 112
+ 1 21079
+ 16658 21080
+ 13449 127
+ 5 21082
+ 16681 21083
= 21084 1
+ 16658 21079
+ 1 21086
+ 16681 21082
+ 5 21088
= 21089 8
+ 16681 16698
+ 13449 18003
= 21091 21092
spec 19034 64 19035
spec 21093 112 21094
refl 21087
law 21096
subst 21090 21086 20995 21095 21097
spec 19034 1 19035
spec 18005 21079 21099
subst 21085 21087 20996 21098 21100
+ 112 21001
+ 16658 21102
+ 127 18838
+ 16681 21104
= 21105 18003
= 21104 1
+ 112 64
+ 1 21108
+ 127 13449
+ 5 21110
= 21111 8
spec 6710 64 6711
refl 21109
law 21114
subst 21112 21108 21079 21113 21115
spec 16452 64 16453
subst 21107 21109 21080 21116 21117
refl 21103
law 21119
subst 21106 21102 21080 21118 21120
+ 21076 1
+ 16681 128
= 21122 21123
+ 16790 5
+ 21125 1
= 21126 19030
all 21127
spec 23 16658 2189
spec 21128 112 21129
spec 21124 21001 21130
subst 21078 21103 21081 21121 21131
subst 21078 21081 20996 21101 21132
+ 20994 19805
+ 21076 20506
= 21135 21122
= 20506 1
= 20506 59
subst 21138 6 4608 18589 20946
subst 21137 21008 21001 21052 21139
refl 21134
law 21141
subst 21136 19805 21001 21140 21142
= 20968 20955
= 20967 1
= 20967 2246
subst 21146 6 4608 18589 20985
subst 21145 21009 20994 21037 21147
refl 20952
law 21149
subst 21144 20893 20994 21148 21150
subst 20969 21134 21075 21143 21151
subst 20969 21075 20996 21133 21152
subst 20969 20996 20970 21074 21153
subst 20969 20970 20953 20993 21154
mp 20954 20966 21155
mp 20926 20951 21156
mp 10636 2189 21157
intro 21158
gen 21159
mp 116 2189 21160
intro 21161
dne 21162
intro 21163
intro 21164
gen 21165
gen 21166
gen 21167
mp 227 20925 21168
intro 21169
+ 5 193
= 21171 0
= 193 0
imp 21172 21173
imp 217 21174
all 21175
= 7333 0
= 0 0
imp 21177 21178
ind 217
intro 8280
mp 21179 21180 21181
= 9 0
nz 8
law 21184
s 18
= 21186 1
+ 17 6
= 1 21188
addS 5 1
law 21190
refl 21171
law 21192
subst 21189 21171 9 21191 21193
subst 21187 21171 0 2189 21194
mp 21183 21185 21195
intro 21196
dne 21197
intro 21198
intro 21199
gen 21200
mp 21176 21182 21201
gen 21202
mp 219 21170 21203
intro 21204
spec 14184 1 14185
spec 17623 5 21206
spec 11192 1 11193
mp 108 21208 2189
mp 187 21209 2189
mp 186 21207 21210
mp 204 21211 2189
mp 14170 14171 21212
intro 21213
dne 21214
intro 21215
intro 21216
gen 21217
gen 21218
mp 215 21205 21219
intro 21220
mp 192 20119 2189
= 577 112
imp 21223 89
all 21224
imp 21225 89
spec 21224 1 2189
+ 576 5
= 21228 1
= 1 133
refl 135
law 21231
subst 21230 135 17 2189 21232
subst 10577 17 135 21233 10579
= 21228 128
+ 51 13934
+ 112 193
+ 127 6
= 1 21238
= 21238 1
+ 112 231
+ 127 4608
= 21242 1
+ 51 113
+ 51 4270
= 21245 231
refl 21244
law 21247
subst 21246 113 13934 21070 21248
+ 127 231
+ 51 128
= 21250 21251
spec 6568 51 6569
spec 21252 1 21253
subst 21243 21244 21236 21249 21254
= 21238 128
refl 21237
law 21257
subst 21256 193 231 18618 21258
subst 21240 21241 21236 21255 21259
subst 21239 21237 21236 21260 21258
+ 16819 1
+ 16195 5
= 21263 1
+ 16195 1
= 21265 21251
spec 4685 112 4686
spec 21266 1 21267
subst 21264 21244 21236 21249 21268
= 21228 13
refl 680
law 21271
subst 21270 298 16819 17033 21272
subst 21229 21262 21236 21269 21273
subst 21229 21236 21237 21261 21274
subst 21235 193 5 19361 21275
subst 21229 135 17 21234 21276
mp 17618 21227 21277
intro 21278
mp 21226 2189 21279
intro 21280
gen 21281
mp 196 21222 21282
intro 21283
dne 21284
mp 17621 2189 21285
intro 21286
= 112 113
= 1 17019
refl 18575
law 21290
subst 21289 18575 17 18980 21291
subst 21288 0 1 20122 21292
subst 10675 25 5 2189 21293
mp 37 2189 21294
intro 21295
dne 21296
mp 17621 2189 21297
intro 21298
mp 192 21287 21299
intro 21300
dne 21301
mp 17621 2189 21302
intro 21303
gen 21304
mp 107 2189 21305
intro 21306
dne 21307
intro 21308
intro 21309
gen 21310
gen 21311
mp 211 21221 21312
intro 21313
imp 186 89
= 8 168
imp 21316 89
all 21317
imp 21318 89
imp 21315 21319
all 21320
imp 206 21321
all 21322
imp 97 89
imp 21324 20449
all 21325
ind 206
mp 97 2189 10566
intro 21328
dne 21329
intro 21330
gen 21331
mp 21326 21327 21332
spec 175 1 2189
spec 174 17 21334
spec 20888 1 2189
imp 650 10867
spec 175 17 2189
spec 21337 1 21338
mp 121 21339 2189
subst 8042 193 5 19361 21340
mp 17621 2189 21341
intro 21342
mp 287 21336 21343
mp 279 21335 21344
subst 861 193 5 19361 21345
mp 11103 2189 21346
intro 21347
gen 21348
mp 196 21222 21349
intro 21350
dne 21351
mp 21319 2189 21352
intro 21353
spec 97 6 2189
subst 20433 0 1 20122 21355
mp 21319 2189 21356
intro 21357
mp 192 21354 21358
intro 21359
dne 21360
intro 21361
gen 21362
intro 21363
gen 21364
mp 21323 21333 21365
mp 207 21314 21366
intro 21367
imp 21173 89
= 6 193
imp 21370 89
all 21371
imp 21372 89
imp 21369 21373
imp 198 21374
all 21375
imp 21178 89
= 0 193
imp 21378 89
all 21379
imp 21380 89
imp 21377 21381
ind 198
mp 21178 2189 8280
intro 21384
dne 21385
intro 21386
mp 21382 21383 21387
= 193 193
spec 21371 1 2189
refl 193
law 21391
mp 21389 21390 21392
intro 21393
intro 21394
intro 21395
gen 21396
mp 21376 21388 21397
mp 199 21368 21398
intro 21399
mp 186 21207 2189
spec 110 1 2189
spec 109 5 21402
subst 2261 5 1 2189 4239
mp 5743 21403 21404
mp 204 21401 21405
mp 14170 14171 21406
intro 21407
intro 21408
gen 21409
gen 21410
mp 190 21400 21411
intro 21412
nz 1
law 21414
= 21171 18573
+ 1 6
= 21417 7333
= 6 0
imp 21418 21419
+ 1 168
= 21421 13
= 168 5
imp 21422 21423
all 21424
spec 46 193 2189
spec 21425 0 21426
spec 21420 5 21427
= 21188 1
= 1 18575
refl 18573
law 21431
subst 21430 18573 5 18579 21432
subst 18551 5 18573 21433 2189
+ 17 4608
= 21435 1
+ 17 231
= 21437 18561
spec 16291 51 16292
spec 21438 1 21439
subst 21436 4683 18548 18559 21440
= 21188 25
subst 21442 193 231 18618 21193
subst 21429 17479 18548 21441 21443
subst 21429 18548 7 18594 21444
subst 21429 7 18573 21434 21445
mp 21416 21428 21446
mp 21173 21415 21447
mp 89 2189 21448
intro 21449
gen 21450
mp 179 2189 21451
intro 21452
dne 21453
intro 21454
gen 21455
mp 182 21413 21456
intro 21457
spec 10898 1 2189
+ 298 5
= 21460 193
= 1 135
refl 25
law 21463
subst 21462 25 5 2189 21464
subst 2261 5 25 21465 4239
= 21460 1
+ 51 42
s 25
s 135
= 1 21470
= 21470 1
+ 42 51
+ 5338 51
= 21474 1
+ 1 18552
spec 17480 17 17482
+ 1 18570
+ 5 17015
= 21479 8
refl 21478
law 21481
subst 21480 18570 18552 18975 21482
+ 5338 1
= 21484 16289
spec 22 17 9719
spec 21485 51 21486
subst 21475 21478 21476 21483 21487
subst 21475 21476 21468 21477 21488
s 42
= 1 21474
+ 42 0
s 21492
+ 5338 0
s 21494
= 21495 193
add0 42
law 21497
refl 21493
law 21499
subst 21496 21492 42 21498 21500
addS 42 0
law 21502
subst 21475 21493 21490 21501 21503
refl 21473
law 21505
subst 21491 21473 21490 21504 21506
= 21470 193
spec 13935 1 13936
refl 21469
law 21510
subst 21508 25 42 21509 21511
subst 21472 21490 21473 21507 21512
subst 21472 21473 21468 21489 21513
subst 21471 21469 21468 21514 21511
+ 16819 5
= 21516 1
+ 51 135
= 21518 231
refl 18561
law 21520
subst 21519 25 42 21509 21521
= 21262 21244
spec 4685 17 4686
spec 21523 1 21524
subst 21517 18561 21468 21522 21525
= 21460 13
refl 169
law 21528
subst 21527 168 18552 18990 21529
subst 21467 18560 21468 21526 21530
subst 21467 21468 21469 21515 21531
subst 21461 25 5 21466 21532
mp 170 21459 21533
intro 21534
mp 10900 2189 21535
intro 21536
gen 21537
mp 107 2189 21538
intro 21539
dne 21540
intro 21541
gen 21542
gen 21543
mp 176 21458 21544
intro 21545
spec 130 1 2189
+ 113 5
= 21548 18
= 4271 113
= 4270 112
imp 21550 21551
= 13612 8
= 8182 5
imp 21553 21554
all 21555
spec 40 113 2189
spec 21556 17 21557
spec 21552 5 21558
+ 4270 17
= 21560 1
+ 1 5338
+ 133 5
= 1 21563
= 21563 1
+ 4529 5
= 21566 1
+ 5 13934
spec 32 112 16307
+ 17 4270
= 21570 25
refl 16289
law 21572
subst 21571 113 13934 21070 21573
+ 4529 1
+ 17 128
= 21575 21576
spec 15958 112 15959
spec 21577 1 21578
subst 21567 16289 21568 21574 21579
subst 21567 21568 21562 21569 21580
= 21563 13
spec 6710 5 6711
refl 159
law 21584
subst 21582 135 5338 21583 21585
subst 21565 21484 21562 21581 21586
subst 21564 159 21562 21587 21585
+ 13934 5
+ 8181 17
= 21590 1
+ 1 135
+ 5 133
= 21593 8
refl 21592
law 21595
subst 21594 135 5338 21583 21596
+ 8181 1
= 21598 16451
spec 22 112 9719
spec 21599 5 21600
subst 21591 21592 21562 21597 21601
= 21560 42
refl 21548
law 21604
subst 21603 113 13934 21070 21605
subst 21561 21589 21562 21602 21606
subst 21561 21562 159 21588 21607
subst 21561 159 18 2189 21608
mp 21549 21559 21609
mp 114 21547 21610
intro 21611
mp 132 2189 21612
intro 21613
gen 21614
mp 162 2189 21615
intro 21616
dne 21617
intro 21618
gen 21619
gen 21620
gen 21621
mp 167 21546 21622
intro 21623
= 10342 146
imp 21625 89
all 21626
imp 21627 89
* 527 127
+ 21629 1
= 21630 10341
imp 21631 89
all 21632
imp 21633 89
+ 16658 2246
+ 10341 21635
= 21636 146
spec 21632 21635 2189
+ 16681 64
+ 21629 21639
= 21640 4617
= 1 15846
refl 490
law 21643
subst 21642 490 127 2189 21644
subst 11018 127 490 21645 11020
* 15846 5
+ 16681 21647
+ 21629 21648
* 15846 1
= 21649 21650
= 1 4270
refl 113
law 21653
subst 21652 113 17 2189 21654
subst 10577 17 113 21655 10579
= 21649 1
+ 16658 16790
+ 4675 21658
+ 64 21659
* 490 113
* 15846 4270
= 1 21662
= 21662 1
+ 5 379
* 21665 13934
+ 17 527
* 21667 8181
= 21668 1
+ 64 16658
+ 4675 16790
+ 21670 21671
+ 13449 16681
* 127 527
+ 15901 21674
+ 21673 21675
= 21676 1
+ 16658 21671
+ 64 21678
+ 16681 21675
+ 13449 21680
= 21681 16698
+ 16681 15928
+ 15901 18003
= 21683 21684
spec 19034 4675 19035
spec 21685 16790 21686
refl 21679
law 21688
subst 21682 21678 21659 21687 21689
+ 21673 1
= 21691 21092
spec 16810 16658 16811
spec 21692 21671 21693
subst 21677 21679 21660 21690 21694
* 5 13934
* 379 13934
+ 21696 21697
* 17 8181
* 527 8181
+ 21699 21700
= 21701 1
+ 21670 21697
+ 21673 21700
= 21704 21691
= 21700 1
+ 4351 10341
+ 4355 21629
= 21708 1
+ 4675 10341
+ 15901 21629
= 21711 15928
spec 16515 112 16516
refl 21710
law 21714
subst 21712 10341 16790 21713 21715
+ 1 21629
= 21708 21717
refl 21707
law 21719
subst 21718 4351 4675 16517 21720
subst 21709 21710 21671 21716 21721
* 534 8
+ 10696 19178
= 21723 21724
all 21725
spec 74 379 2189
spec 21726 1 21727
spec 4358 112 21728
subst 21706 21707 21671 21722 21729
refl 21703
law 21731
subst 21705 21697 21671 21730 21732
+ 1 21700
= 21701 21734
= 21699 1
+ 59 16658
+ 69 16681
= 21738 18860
refl 21737
law 21740
subst 21739 59 64 18058 21741
spec 16066 1 16067
spec 72 112 21743
subst 21736 21737 21670 21742 21744
refl 21698
law 21746
subst 21735 21696 21670 21745 21747
subst 21702 21703 21672 21733 21748
* 21667 1
+ 70 4356
= 21750 21751
* 135 1
+ 253 59
= 21753 21754
all 21755
spec 80 5 2189
spec 21756 379 21757
spec 21752 13934 21758
subst 21669 21698 21672 21749 21759
subst 21669 21672 21660 21695 21760
* 21665 113
* 21667 4270
= 21763 21750
refl 21762
law 21765
subst 21764 113 13934 21070 21766
* 1 4270
= 21662 21768
spec 13475 5 13476
refl 21661
law 21771
subst 21769 490 21665 21770 21772
subst 21664 21762 21666 21767 21773
subst 21664 21666 21660 21761 21774
subst 21663 21661 21660 21775 21772
+ 4675 16658
+ 64 21777
+ 16790 21778
+ 15901 16681
+ 13449 21780
+ 21674 21781
= 21782 1
+ 16790 21777
+ 64 21784
+ 21674 21780
+ 13449 21786
= 21787 16698
= 21786 1
+ 16790 16658
+ 4675 21790
+ 21674 16681
+ 15901 21792
= 21793 15928
+ 21674 1
+ 1 21674
= 21795 21796
spec 15 16790 2189
spec 21797 16658 21798
refl 21791
law 21800
subst 21794 21790 21658 21799 21801
+ 21674 15928
+ 15901 21795
= 21803 21804
* 379 534
+ 21806 8
+ 21806 1
+ 5 21808
= 21807 21809
all 21810
spec 34 16790 2189
spec 21811 4675 21812
spec 21805 16658 21813
subst 21789 21791 21659 21802 21814
refl 21785
law 21816
subst 21788 21784 21659 21815 21817
+ 21674 16698
+ 13449 21795
= 21819 21820
spec 21811 64 21812
spec 21821 21777 21822
subst 21783 21785 21660 21818 21823
+ 16658 6886
+ 16790 21825
+ 21674 21648
= 21827 21795
= 21648 1
+ 64 4675
+ 16658 21830
+ 13449 15901
+ 16681 21832
= 21833 1
+ 16658 4675
+ 64 21835
+ 16681 15901
+ 13449 21837
= 21838 16698
spec 18861 4675 18862
refl 21836
law 21841
subst 21839 21835 21777 21840 21842
spec 21093 4675 21094
subst 21834 21836 21778 21843 21844
= 21648 18003
= 21647 1
* 21665 1
* 21667 5
= 21849 1
+ 59 4351
+ 69 4355
= 21852 1
+ 64 4351
+ 13449 4355
= 21855 16698
refl 21854
law 21857
subst 21856 4351 4675 16517 21858
= 21852 16521
refl 21851
law 21861
subst 21860 59 64 18058 21862
subst 21853 21854 21830 21859 21863
spec 21752 1 21758
subst 21850 21851 21830 21864 21865
= 21647 64
refl 6886
law 21868
subst 21867 490 21665 21770 21869
subst 21847 21848 21830 21866 21870
refl 21825
law 21872
subst 21846 6886 21830 21871 21873
subst 21829 21831 21778 21845 21874
refl 21826
law 21876
subst 21828 21825 21778 21875 21877
+ 1 21648
= 21649 21879
+ 10341 21825
refl 21881
law 21882
subst 21880 10341 16790 21713 21883
subst 21657 21826 21779 21878 21884
subst 21657 21779 21660 21824 21885
subst 21657 21660 21661 21776 21886
subst 21651 113 17 21656 21887
subst 21641 490 127 21646 21888
mp 21637 21638 21889
intro 21890
mp 21634 2189 21891
intro 21892
gen 21893
mp 116 2189 21894
intro 21895
dne 21896
mp 21628 2189 21897
intro 21898
gen 21899
mp 131 2189 21900
intro 21901
dne 21902
intro 21903
intro 21904
gen 21905
gen 21906
gen 21907
gen 21908
mp 158 21624 21909
intro 21910
+ 4554 1
= 21912 133
imp 21913 89
all 21914
imp 21915 89
+ 13086 1
= 21917 4554
imp 21918 89
all 21919
imp 21920 89
+ 4554 8
= 21922 133
spec 21919 8 2189
+ 13086 18
= 21925 13934
+ 15846 1
= 21925 21927
= 21925 1
+ 5 4532
+ 1 21930
+ 490 113
+ 15846 4270
= 1 21933
= 21933 1
+ 21665 13934
+ 21667 8181
= 21937 1
+ 1 4532
+ 5 21939
spec 32 4532 16307
+ 379 13934
+ 5 21942
+ 527 8181
+ 17 21944
= 21945 25
= 21944 1
+ 1 4554
+ 5 13086
= 21949 8
refl 21948
law 21951
subst 21950 4554 4532 13477 21952
+ 534 8
+ 5 11810
= 21954 21955
all 21956
spec 34 379 2189
spec 21957 1 21958
spec 4513 112 21959
subst 21947 21948 21939 21953 21960
refl 21943
law 21962
subst 21946 21942 21939 21961 21963
+ 21667 1
+ 17 4511
= 21965 21966
spec 15958 379 15959
spec 21967 13934 21968
subst 21938 21943 21940 21964 21969
subst 21938 21940 21931 21941 21970
+ 21665 113
+ 21667 4270
= 21973 21965
refl 21972
law 21975
subst 21974 113 13934 21070 21976
+ 1 4270
= 21933 21978
refl 21932
law 21980
subst 21979 490 21665 21770 21981
subst 21935 21972 21936 21977 21982
subst 21935 21936 21931 21971 21983
subst 21934 21932 21931 21984 21981
+ 4532 13
+ 13482 1100
= 21987 1
+ 1 21665
+ 112 21989
+ 5 21667
+ 127 21991
= 21992 1
+ 112 21665
+ 1 21994
+ 127 21667
+ 5 21996
= 21997 8
+ 127 25
= 21999 21576
spec 6568 5 6569
spec 22000 379 22001
refl 21995
law 22003
subst 21998 21994 21930 22002 22004
spec 16452 21665 16453
subst 21993 21995 21931 22005 22006
+ 379 13
+ 112 22008
+ 527 1100
+ 127 22010
= 22011 128
= 22010 1
+ 1 490
+ 5 15846
= 22015 8
refl 22014
law 22017
subst 22016 490 21665 21770 22018
spec 4513 5 21959
subst 22013 22014 21989 22019 22020
refl 22009
law 22022
subst 22012 22008 21989 22021 22023
+ 13482 1
+ 127 4511
= 22025 22026
spec 6736 379 6737
spec 22027 13 22028
subst 21988 22009 21990 22024 22029
subst 21988 21990 21931 22007 22030
+ 4532 8
+ 13482 18
= 22033 22025
refl 22032
law 22035
subst 22034 8 13 16249 22036
+ 1 18
= 21925 22038
refl 21922
law 22040
subst 22039 4554 4532 13477 22041
subst 21929 22032 21986 22037 22042
subst 21929 21986 21931 22031 22043
subst 21929 21931 21932 21985 22044
subst 21928 113 17 21656 22045
subst 21926 490 127 21646 22046
mp 21923 21924 22047
intro 22048
mp 21921 2189 22049
intro 22050
gen 22051
mp 116 2189 22052
intro 22053
dne 22054
mp 21916 2189 22055
intro 22056
gen 22057
mp 131 2189 22058
intro 22059
dne 22060
intro 22061
intro 22062
gen 22063
gen 22064
gen 22065
gen 22066
mp 145 21911 22067
intro 22068
= 4272 17
spec 10885 8 2189
+ 379 18
= 22072 1
= 22072 13
subst 8183 4270 112 2189 8186
subst 10513 112 4270 22075 10515
+ 1 8181
+ 8182 5
= 1 22078
= 22078 1
+ 8189 5
= 22081 1
+ 5 6709
spec 32 127 16307
+ 17 490
= 22085 25
spec 4558 1 4559
refl 16451
law 22088
subst 22086 128 6709 22087 22089
+ 8189 1
+ 17 775
= 22091 22092
spec 15958 127 15959
spec 22093 1 22094
subst 22082 16451 22083 22090 22095
subst 22082 22083 22077 22084 22096
= 22078 13
refl 4271
law 22099
subst 22098 4270 8181 8184 22100
subst 22080 21598 22077 22097 22101
subst 22079 4271 22077 22102 22100
+ 127 13
+ 379 1100
= 22105 1
+ 5 8182
= 22107 8
refl 21978
law 22109
subst 22108 4270 8181 8184 22110
spec 4514 1 4515
spec 6567 5 22112
subst 22106 21978 22077 22111 22113
= 22072 775
refl 4272
law 22116
subst 22115 8 13 16249 22117
subst 22073 22104 22077 22114 22118
subst 22073 22077 4271 22103 22119
subst 22074 4270 112 22076 22120
subst 22073 113 17 21656 22121
mp 22070 22071 22122
intro 22123
mp 10887 2189 22124
intro 22125
gen 22126
mp 116 2189 22127
intro 22128
dne 22129
mp 8174 2189 22130
intro 22131
gen 22132
mp 116 2189 22133
intro 22134
dne 22135
intro 22136
intro 22137
gen 22138
gen 22139
gen 22140
mp 126 22069 22141
intro 22142
= 18573 1
spec 106 0 2189
= 18575 1
subst 22146 5 1 2189 18579
mp 22144 22145 22147
intro 22148
intro 22149
gen 22150
gen 22151
mp 111 22143 22152
intro 22153
= 18600 193
spec 100 51 2189
= 1 6
subst 22157 193 231 18618 21392
subst 18604 231 193 22158 18602
mp 22155 22156 22159
intro 22160
gen 22161
mp 103 22154 22162
intro 22163
spec 95 1 2189
spec 3 1 2189
mp 3 22165 22166
intro 22167
gen 22168
mp 98 22164 22169
intro 22170
= 7333 1
spec 90 0 2189
mp 22172 22173 18608
intro 22174
gen 22175
mp 93 22171 22176
intro 22177
* 69 193
* 17 221
= 22179 22180
imp 84 22181
all 22182
* 59 0
* 5 7977
= 22184 22185
ind 84
* 69 0
= 22188 1
* 5 0
* 17 0
= 22191 70
= 1 22190
mul0 1
law 22194
refl 7977
law 22196
subst 22193 7977 0 22195 22197
refl 22190
law 22199
subst 22192 0 7977 22198 22200
= 1 22191
mul0 5
law 22203
subst 22202 22190 0 22204 22200
subst 2211 22190 22185 22201 22205
mul0 59
law 22207
subst 22189 0 22185 22206 22208
mp 22186 22187 22209
* 363 6
= 22211 1
+ 82 69
* 363 5
+ 22214 363
= 22215 1
+ 83 69
+ 19284 363
= 22218 1
+ 59 5
* 17 22220
+ 69 17
* 112 22222
= 22223 253
= 1 20973
mulS 5 1
law 22226
refl 221
law 22228
subst 22225 221 22220 22227 22229
refl 22221
law 22231
subst 22224 22220 221 22230 22232
= 1 22223
* 112 1304
+ 19284 253
= 22235 22236
spec 4431 59 4432
spec 22237 5 22238
subst 22234 22221 22217 22239 22232
subst 22219 22221 22180 22233 22240
= 22215 8964
refl 22213
law 22243
subst 22242 82 83 2189 22244
subst 22216 22217 22180 22241 22245
mulS 69 1
law 22247
subst 22212 22213 22180 22246 22248
intro 22249
gen 22250
mp 22183 22210 22251
gen 22252
gen 22253
mp 87 22178 22254
intro 22255
* 6705 5
= 22257 1
* 1 18
* 5 6705
= 22260 1
+ 10527 64
+ 16658 13449
= 22263 1
+ 70 64
+ 148 13449
= 22266 1286
spec 66 1 2189
spec 65 5 22268
refl 22265
law 22270
subst 22267 64 59 22269 22271
= 22263 21046
spec 65 17 22268
refl 22262
law 22275
subst 22273 10527 70 22274 22276
subst 22264 22265 77 22272 22277
* 5 113
+ 16658 59
= 22279 22280
spec 73 17 16103
spec 22281 5 22282
subst 22261 22262 77 22278 22283
* 6705 1
* 1 6705
= 22285 22286
spec 66 18 2189
spec 22287 1 22288
subst 22258 22259 77 22284 22289
gen 22290
gen 22291
gen 22292
mp 81 22256 22293
intro 22294
* 17 21171
+ 69 220
= 22296 22297
imp 72 22298
all 22299
* 5 7333
+ 59 22190
= 22301 22302
ind 72
* 17 18573
= 22305 1
= 69 1
+ 59 0
+ 69 0
= 22309 1304
refl 22308
law 22311
subst 22310 0 22190 22205 22312
= 1 22309
add0 59
law 22315
subst 22314 22308 59 22316 22312
subst 22307 22308 22302 22313 22317
= 22305 70
refl 22301
law 22320
subst 22319 7333 1 18608 22321
subst 22306 59 22302 22318 22322
mp 22303 22304 22323
* 112 21188
= 22325 1
* 17 9
* 112 21186
= 22328 1
+ 68 17
* 112 18
+ 22331 112
= 22332 1
+ 71 17
+ 363 148
+ 22335 112
= 22336 1
+ 70 17
+ 69 22338
+ 148 112
+ 363 22340
= 22341 1273
mulS 17 1
law 22343
subst 20894 220 22338 22344 20896
refl 22339
law 22346
subst 22342 22338 220 22345 22347
+ 22335 1
+ 363 1286
= 22349 22350
+ 10638 1
+ 1237 8
= 22352 22353
all 22354
spec 23 69 2189
spec 22355 70 22356
spec 22351 17 22357
subst 22337 22339 22297 22348 22358
= 22332 13934
refl 22330
law 22361
subst 22360 68 71 2189 22362
subst 22333 22334 22297 22359 22363
mulS 17 8
law 22365
subst 22329 22330 22297 22364 22366
= 22325 253
refl 22296
law 22369
subst 22368 21171 9 21191 22370
subst 22326 22327 22297 22367 22371
intro 22372
gen 22373
mp 22300 22324 22374
gen 22375
gen 22376
mp 75 22295 22377
intro 22378
= 221 20142
imp 65 22380
all 22381
= 7977 48
ind 65
= 22190 1
subst 22385 0 48 10523 22195
mp 22383 22384 22386
= 20973 1
= 22222 1
+ 64 5
* 6 17
= 1 22391
spec 62 1 2189
spec 61 5 22393
refl 20142
law 22395
subst 22392 20142 22390 22394 22396
= 22222 42
refl 22220
law 22399
subst 22398 59 64 2189 22400
subst 22389 22390 20142 22397 22401
subst 22388 22220 20142 22402 22227
intro 22403
gen 22404
mp 22382 22387 22405
gen 22406
mp 67 22379 22407
intro 22408
* 6 193
+ 221 193
= 22410 22411
imp 61 22412
all 22413
+ 7977 0
= 20258 22415
ind 61
= 20262 1
+ 22190 0
= 1 22419
add0 7977
law 22421
refl 22415
law 22423
subst 22420 22415 7977 22422 22424
subst 2211 7977 22415 22425 22198
subst 22418 0 22415 22426 20266
mp 22416 22417 22427
* 168 6
= 22429 1
+ 10913 168
= 22431 1
+ 60 6
+ 69 5
+ 22434 168
= 22435 1
+ 60 5
s 22437
+ 22434 17
s 22439
= 22440 1
+ 22220 1
s 22442
+ 22222 5
s 22444
= 22445 1
+ 22220 193
+ 22222 6
= 22448 21417
refl 22447
law 22450
subst 22449 22220 221 22230 22451
= 1 22448
addS 22220 1
law 22454
subst 22453 22447 22443 22455 22451
subst 22446 22447 22411 22452 22456
= 22440 193
+ 22434 1
+ 1304 5
= 22459 22460
+ 460 1
+ 1273 5
= 22462 22463
all 22464
spec 29 59 2189
spec 22465 1 22466
spec 22461 5 22467
refl 22438
law 22469
subst 22458 22437 22442 22468 22470
subst 22441 22443 22411 22457 22471
addS 60 5
law 22473
subst 22436 22438 22411 22472 22474
= 22431 21421
subst 22476 58 60 2189 20387
subst 22432 22433 22411 22475 22477
mulS 6 1
law 22479
subst 22430 20385 22411 22478 22480
intro 22481
gen 22482
mp 22414 22428 22483
gen 22484
mp 63 22409 22485
intro 22486
* 51 193
= 22488 193
imp 56 22489
all 22490
* 51 0
= 22492 0
ind 56
mul0 51
law 22495
mp 22493 22494 22496
* 51 6
= 22498 1
+ 55 51
+ 760 51
= 22501 1
+ 55 0
s 22503
+ 760 0
s 22505
= 22506 1
s 55
= 761 193
refl 22508
law 22510
subst 22509 55 1 2189 22511
= 22506 193
add0 55
law 22514
refl 22504
law 22516
subst 22513 22503 55 22515 22517
subst 22507 22508 193 22512 22518
addS 55 0
law 22520
subst 22502 22504 193 22519 22521
mulS 51 1
law 22523
subst 22499 22500 193 22522 22524
intro 22525
gen 22526
mp 22491 22497 22527
mp 57 22487 22528
intro 22529
= 16050 1
+ 7977 1
+ 22190 5
= 22533 1
= 22533 13
refl 22532
law 22536
subst 22535 7977 0 22195 22537
subst 22534 2 1 22166 22538
mulS 1 0
law 22540
subst 22531 22532 1 22539 22541
gen 22542
mp 54 22530 22543
intro 22544
* 0 193
= 22546 0
imp 49 22547
all 22548
* 0 0
= 22550 0
ind 49
mul0 0
law 22553
mp 22551 22552 22554
* 0 6
= 22556 1
+ 48 0
+ 10508 0
= 22559 1
add0 48
law 22561
subst 22560 48 0 2189 22562
mulS 0 1
law 22564
subst 22557 22558 0 22563 22565
intro 22566
gen 22567
mp 22549 22555 22568
mp 50 22545 22569
intro 22570
= 113 25
imp 22572 10636
= 128 8
imp 22574 20906
all 22575
spec 40 17 2189
spec 22576 5 22577
spec 22573 1 22578
= 135 1
= 5338 1
spec 14 5 18601
subst 22581 13 8 22582 2189
subst 22580 42 8 22583 21509
mp 36 22579 22584
intro 22585
gen 22586
gen 22587
gen 22588
mp 47 22571 22589
intro 22590
+ 17 193
= 22592 21171
imp 22593 37
imp 38 22594
all 22595
= 18573 7333
imp 22597 104
ind 38
subst 22146 7333 1 18608 2189
subst 1254 18573 1 22600 21433
intro 22601
mp 22598 22599 22602
= 21469 9
inj 25 8
law 22605
+ 112 6
= 22607 1
subst 22608 21171 9 21191 2189
= 1 22607
addS 17 1
law 22611
refl 22592
law 22613
subst 22610 22592 21469 22612 22614
subst 21472 22592 9 22609 22615
mp 22604 22606 22616
mp 36 2189 22617
intro 22618
intro 22619
gen 22620
mp 22596 22603 22621
gen 22622
gen 22623
mp 41 22591 22624
intro 22625
+ 112 18
= 22627 1
+ 6705 5
= 22629 1
+ 1100 1
+ 6643 1
= 22632 16725
spec 15958 17 15959
spec 22633 1 22634
= 22629 13
spec 13935 5 13936
refl 19
law 22638
subst 22636 18 1100 22637 22639
subst 22630 22631 31 22635 22640
= 1 22629
+ 6705 1
= 22643 16724
spec 4274 5 4275
spec 22644 1 22645
subst 22642 19 20 22646 22639
subst 22628 19 31 22641 22647
gen 22648
gen 22649
gen 22650
mp 35 22626 22651
intro 22652
+ 17 13
+ 135 17
= 1 22655
spec 4274 1 4275
spec 15957 5 22657
refl 26
law 22659
subst 22656 26 22654 22658 22660
= 22627 113
refl 20
law 22663
subst 22662 8 13 16249 22664
subst 22628 22654 26 22661 22665
subst 22630 20 26 22666 22646
gen 22667
gen 22668
gen 22669
mp 30 22653 22670
intro 22671
+ 18 193
+ 17 21171
= 22673 22674
imp 21 22675
all 22676
+ 8 0
+ 5 7333
= 22678 22679
ind 21
+ 18 0
= 22682 1
= 18 25
= 1 18573
refl 7333
law 22686
subst 22685 7333 1 18608 22687
refl 8
law 22689
subst 22684 1 7333 22688 22690
add0 8
law 22692
subst 22683 8 22679 22691 22693
mp 22680 22681 22694
+ 6705 6
= 22696 1
s 19
s 22629
= 22699 1
s 20
s 22627
= 22702 1
+ 17 9
+ 112 21186
= 22705 113
refl 22704
law 22707
subst 22706 9 21171 21194 22708
= 1 22705
addS 17 8
law 22711
subst 22710 22704 22701 22712 22708
subst 22703 22704 22674 22709 22713
= 22699 193
refl 22698
law 22716
subst 22715 19 20 2189 22717
subst 22700 22701 22674 22714 22718
addS 18 1
law 22720
subst 22697 22698 22674 22719 22721
intro 22722
gen 22723
mp 22677 22695 22724
gen 22725
gen 22726
mp 24 22672 22727
intro 22728
= 21171 18543
imp 14 22730
all 22731
= 7333 2
ind 14
+ 0 5
= 1 22735
refl 2
law 22737
subst 22736 2 1 22166 22738
subst 22144 1 2 22739 18608
mp 22733 22734 22740
s 13
= 1 18546
spec 11 1 2189
spec 10 5 22744
subst 22743 18543 22742 22745 18620
= 21186 193
refl 9
law 22748
subst 22747 8 13 2189 22749
subst 21187 22742 18543 22746 22750
subst 21429 9 18543 22751 21191
intro 22752
gen 22753
mp 22732 22741 22754
gen 22755
mp 16 22729 22756
intro 22757
+ 6 193
s 21171
= 22759 22760
imp 10 22761
all 22762
+ 193 0
= 22764 18605
ind 10
+ 6 0
= 22767 1
subst 21370 1 7333 22688 21392
add0 193
law 22770
subst 22768 193 18605 22769 22771
mp 22765 22766 22772
+ 168 6
= 22774 1
s 7
s 18549
= 22777 1
s 9
s 21186
= 22780 193
refl 22779
law 22782
subst 22781 9 21171 21194 22783
= 22777 193
refl 22776
law 22786
subst 22785 7 9 2189 22787
subst 22778 22779 22760 22784 22788
addS 6 1
law 22790
subst 22775 22776 22760 22789 22791
intro 22792
gen 22793
mp 22763 22773 22794
gen 22795
mp 12 22758 22796
intro 22797
+ 0 193
= 22799 193
imp 3 22800
all 22801
ind 3
mp 12594 22803 12773
+ 0 6
= 22805 1
s 2
s 22735
= 22808 193
refl 22807
law 22810
subst 22809 2 1 2189 22811
addS 0 1
law 22813
subst 22806 22807 193 22812 22814
intro 22815
gen 22816
mp 22802 22804 22817
mp 4 22798 22818"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + n13) = n3) → False)) → False) → (((n8 + n9) = n3) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + (n7 + n6))) → False)) → False) → False)) → False))))))))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + n12) = n3) → False)) → False) → (((n7 + n8) = n3) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n16)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((n17 + n22) = n12) → False)) → False) → (((n17 + n18) = n12) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n19)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n18) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n18) * n1))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n22 : Nat, ((n13 = ((n22 * (Nat.succ ((Nat.succ n17) * n14))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 + (n19 * n20))) + n22) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n22 : Nat, ((n13 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + (n21 + (n19 * n20)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n14))) + n15)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 + n15)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + n15))) → False)) → False) → False)) → False))))))))))) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n3)) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 + n13) = (Nat.succ n3)) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n12) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n13)) + n14) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n12) * n1))) + ((Nat.succ (Nat.succ 0)) * n13))) → False)) → False) → False)) → False) → False)) → False)))) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, (((n12 + n17) = (Nat.succ n3)) → False)) → False) → (((n12 + n13) = (Nat.succ n3)) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n12) * n5))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n16 + (n14 * n15)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((n12 + n13) = n3) → (((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n14)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + ((Nat.succ (Nat.succ 0)) * n14))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n15)) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + ((Nat.succ (Nat.succ 0)) * n15))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n12) * n7))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + (n16 + (n14 * n15)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n3) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n1))) + ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → False)) → False) → (n9 = (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + ((Nat.succ (Nat.succ 0)) * n10))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n8 + n13) = n3)) → (((n8 + n9) = n3) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + (n7 + n6))))))))))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n7 + n12) = n3)) → (((n7 + n8) = n3) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6))))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n4 + n6) = n3)) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) * n6) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, ((n17 + n22) = n12)) → (((n17 + n18) = n12) → (((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n19)))) → (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n18) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n18) * n1))) + n20)))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n22 : Nat, (n13 = ((n22 * (Nat.succ ((Nat.succ n17) * n14))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 + (n19 * n20))) + n22) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n22 : Nat, (n13 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + (n21 + (n19 * n20)))))))))))))))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n14))) + n15)))) → ((∃ n17 : Nat, (((Nat.succ (n16 + n15)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + n15))))))))))))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n3)) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + ((Nat.succ (Nat.succ 0)) * n8))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 + n13) = (Nat.succ n3))) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n12)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n13)) + n14) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n12) * n1))) + ((Nat.succ (Nat.succ 0)) * n13))))))))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, ((n12 + n17) = (Nat.succ n3))) → (((n12 + n13) = (Nat.succ n3)) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n12) * n5))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n16 + (n14 * n15)))))))))))))))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((n12 + n13) = n3) → (((∃ n17 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n14)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + ((Nat.succ (Nat.succ 0)) * n14))))) → (((∃ n17 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n15)) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + ((Nat.succ (Nat.succ 0)) * n15))))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n12) * n7))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + (n16 + (n14 * n15)))))))))))))))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n3) * n7))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n5))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n1))) + ((Nat.succ (Nat.succ 0)) * n9))))) → (n9 = (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + ((Nat.succ (Nat.succ 0)) * n10)))))))))))))))))))))))))))))) :=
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
