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
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
* 9 1
v n5
= 20 21
imp 22 5
all 23
imp 24 5
v n4
= 20 26
imp 27 5
all 28
imp 29 5
v n6
= 2 31
imp 32 5
all 33
imp 34 5
= 2 21
imp 36 5
all 37
imp 38 5
imp 39 8
imp 35 40
all 41
imp 42 5
imp 30 43
imp 44 5
imp 45 5
imp 25 46
imp 47 5
= 2 26
imp 49 5
all 50
imp 51 5
imp 52 13
imp 35 53
all 54
imp 55 5
imp 8 56
imp 57 5
imp 58 5
imp 39 59
imp 60 5
imp 61 49
imp 48 62
all 63
all 64
* 3 1
* 9 0
= 66 67
imp 68 5
all 69
imp 70 5
imp 65 71
imp 71 65
imp 73 5
imp 72 74
imp 75 5
imp 19 76
all 77
all 78
all 79
imp 52 17
all 81
= 20 0
imp 83 5
all 84
imp 85 5
* 26 3
= 2 87
imp 88 5
all 89
imp 90 5
* 21 26
= 2 92
imp 93 5
all 94
imp 95 5
imp 8 13
imp 96 97
all 98
imp 99 5
imp 13 100
imp 101 5
imp 102 5
imp 91 103
imp 104 5
= 1 9
imp 105 106
all 107
imp 86 108
imp 82 109
all 110
all 111
all 112
imp 8 16
imp 52 114
all 115
imp 82 116
imp 86 117
all 118
all 119
all 120
= 66 9
imp 122 5
all 123
imp 124 5
imp 19 82
imp 125 126
all 127
all 128
all 129
imp 13 114
all 131
imp 19 132
all 133
all 134
imp 52 97
all 136
imp 137 5
imp 13 138
imp 139 5
imp 140 5
imp 8 141
imp 142 5
imp 143 13
all 144
all 145
all 146
s 15
+ 148 1
* 15 0
s 150
= 149 151
imp 152 5
all 153
imp 154 5
* 1 151
+ 156 15
= 9 157
imp 158 5
all 159
imp 160 5
imp 161 5
imp 155 162
imp 163 5
s 9
+ 165 1
v n7
= 166 167
imp 168 5
all 169
imp 170 5
s 0
+ 172 1
* 165 3
s 174
= 173 175
imp 176 5
all 177
imp 178 5
* 1 175
+ 180 0
= 26 181
imp 182 5
all 183
imp 184 5
imp 185 5
imp 179 186
imp 187 5
v n9
* 0 189
s 190
+ 191 1
s 165
* 193 3
s 194
= 192 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 190
= 26 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 188 208
imp 171 209
all 210
all 211
s 26
+ 213 1
s 21
* 215 0
s 216
= 214 217
imp 218 5
all 219
imp 220 5
* 1 217
+ 222 26
= 9 223
imp 224 5
all 225
imp 226 5
imp 227 5
imp 221 228
imp 229 5
imp 230 5
imp 212 231
imp 232 5
imp 233 5
imp 164 234
imp 235 5
imp 236 5
all 237
imp 238 5
imp 239 5
all 240
imp 241 5
v n8
* 0 243
s 244
+ 245 1
= 246 195
imp 247 5
all 248
imp 249 5
+ 200 244
= 26 251
imp 252 5
all 253
imp 254 5
imp 255 5
imp 250 256
imp 257 5
imp 188 258
imp 171 259
all 260
all 261
s 3
+ 263 1
= 264 217
imp 265 5
all 266
imp 267 5
+ 222 3
= 9 269
imp 270 5
all 271
imp 272 5
imp 273 5
imp 268 274
imp 275 5
imp 276 5
imp 262 277
imp 278 5
imp 279 5
imp 164 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
* 189 243
* 0 289
s 290
+ 291 1
= 292 195
imp 293 5
all 294
imp 295 5
+ 200 290
= 26 297
imp 298 5
all 299
imp 300 5
imp 301 5
imp 296 302
imp 303 5
imp 188 304
imp 171 305
all 306
all 307
s 87
+ 309 1
= 310 217
imp 311 5
all 312
imp 313 5
+ 222 87
= 9 315
imp 316 5
all 317
imp 318 5
imp 319 5
imp 314 320
imp 321 5
imp 322 5
imp 308 323
imp 324 5
imp 325 5
imp 164 326
imp 327 5
imp 328 5
all 329
imp 330 5
imp 331 5
all 332
imp 333 5
imp 288 334
imp 242 335
all 336
all 337
all 338
all 339
all 340
= 166 21
imp 342 5
all 343
imp 344 5
* 0 15
s 346
+ 347 1
= 348 195
imp 349 5
all 350
imp 351 5
+ 200 346
= 26 353
imp 354 5
all 355
imp 356 5
imp 357 5
imp 352 358
imp 359 5
imp 188 360
imp 345 361
all 362
all 363
* 263 0
s 365
= 149 366
imp 367 5
all 368
imp 369 5
* 1 366
+ 371 15
= 9 372
imp 373 5
all 374
imp 375 5
imp 376 5
imp 370 377
imp 378 5
imp 379 5
imp 364 380
imp 381 5
imp 382 5
imp 164 383
imp 384 5
imp 385 5
all 386
imp 387 5
imp 388 5
all 389
imp 390 5
all 391
= 166 15
imp 393 5
all 394
imp 395 5
* 0 21
s 397
+ 398 1
= 399 195
imp 400 5
all 401
imp 402 5
+ 200 397
= 26 404
imp 405 5
all 406
imp 407 5
imp 408 5
imp 403 409
imp 410 5
imp 188 411
imp 396 412
all 413
all 414
* 148 0
s 416
= 264 417
imp 418 5
all 419
imp 420 5
* 1 417
+ 422 3
= 9 423
imp 424 5
all 425
imp 426 5
imp 427 5
imp 421 428
imp 429 5
imp 430 5
imp 415 431
imp 432 5
imp 433 5
imp 164 434
imp 435 5
imp 436 5
all 437
imp 438 5
imp 439 5
all 440
imp 441 5
all 442
= 66 0
imp 444 5
all 445
imp 446 5
imp 86 447
imp 125 448
all 449
all 450
all 451
* 213 0
s 453
= 264 454
imp 455 5
all 456
imp 457 5
* 1 454
+ 459 3
= 9 460
imp 461 5
all 462
imp 463 5
imp 464 5
imp 458 465
imp 466 5
= 166 31
imp 468 5
all 469
imp 470 5
* 165 167
s 472
= 173 473
imp 474 5
all 475
imp 476 5
* 1 473
+ 478 0
= 243 479
imp 480 5
all 481
imp 482 5
imp 483 5
imp 477 484
imp 485 5
imp 486 188
imp 471 487
all 488
all 489
imp 490 5
imp 467 491
imp 492 5
imp 493 5
all 494
imp 495 5
imp 496 5
all 497
imp 498 5
all 499
all 500
all 501
all 502
= 0 14
imp 504 5
+ 15 1
= 506 0
imp 507 5
all 508
imp 509 5
+ 0 1
= 511 9
imp 512 5
all 513
imp 514 5
imp 515 5
imp 510 516
imp 517 5
imp 13 518
imp 505 519
all 520
all 521
imp 515 505
imp 510 523
all 524
all 525
* 15 1
= 527 0
imp 528 5
all 529
imp 530 5
all 531
= 166 14
imp 533 5
all 534
imp 535 5
* 0 31
s 537
+ 538 1
= 539 195
imp 540 5
all 541
imp 542 5
+ 200 537
= 26 544
imp 545 5
all 546
imp 547 5
imp 548 5
imp 543 549
imp 550 5
imp 188 551
imp 536 552
all 553
all 554
= 264 151
imp 556 5
all 557
imp 558 5
+ 156 3
= 9 560
imp 561 5
all 562
imp 563 5
imp 564 5
imp 559 565
imp 566 5
imp 567 5
imp 555 568
imp 569 5
imp 570 5
imp 164 571
imp 572 5
imp 573 5
all 574
imp 575 5
imp 576 5
all 577
imp 578 5
imp 579 16
all 580
all 581
imp 582 5
imp 532 583
imp 584 5
imp 585 5
imp 526 586
imp 587 5
imp 588 5
imp 522 589
imp 590 5
imp 591 5
imp 503 592
imp 593 5
imp 594 5
imp 452 595
imp 596 5
imp 597 5
imp 443 598
imp 599 5
imp 600 5
imp 392 601
imp 602 5
imp 603 5
imp 341 604
imp 605 5
imp 606 5
imp 147 607
imp 608 5
imp 609 5
imp 135 610
imp 611 5
imp 612 5
imp 130 613
imp 614 5
imp 615 5
imp 121 616
imp 617 5
imp 618 5
imp 113 619
imp 620 5
imp 621 5
imp 80 622
imp 623 5"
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
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
= 25 69
imp 716 89
all 717
imp 718 89
imp 269 719
all 720
all 721
imp 207 123
imp 434 723
all 724
all 725
= 48 5
imp 727 89
all 728
imp 729 89
imp 730 206
all 731
imp 254 119
imp 434 733
all 734
all 735
imp 314 206
+ 163 1
= 738 142
imp 739 89
imp 540 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 320 745
imp 746 89
imp 737 747
imp 748 89
imp 749 119
imp 553 750
all 751
all 752
all 753
all 754
= 738 17
imp 756 89
imp 540 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 320 762
imp 763 89
imp 737 764
imp 765 89
imp 766 431
imp 403 767
all 768
all 769
all 770
= 321 69
imp 772 89
all 773
imp 774 89
imp 403 775
all 776
all 777
all 778
imp 314 89
imp 711 434
imp 780 781
all 782
all 783
all 784
= 321 438
imp 786 89
all 787
imp 788 89
= 321 142
imp 790 89
all 791
imp 792 89
v n6
= 59 794
imp 795 89
all 796
imp 797 89
imp 512 377
imp 798 799
all 800
imp 801 89
imp 793 802
imp 803 89
imp 804 89
imp 789 805
imp 806 89
* 17 438
= 59 808
imp 809 89
all 810
imp 811 89
* 17 142
= 59 813
imp 814 89
all 815
imp 816 89
* 17 127
= 59 818
imp 819 89
all 820
imp 821 89
imp 817 822
imp 812 823
imp 807 824
all 825
all 826
all 827
all 828
all 829
= 0 0
imp 831 206
= 265 0
imp 833 89
all 834
imp 835 89
= 7 0
imp 837 89
all 838
imp 839 89
* 0 5
+ 841 1
= 842 17
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 836 849
imp 850 89
imp 832 851
imp 852 89
imp 853 206
all 854
all 855
= 70 142
imp 857 89
all 858
imp 859 89
= 70 127
imp 861 89
all 862
imp 863 89
imp 377 373
imp 512 865
all 866
imp 867 89
imp 864 868
imp 869 89
imp 870 89
imp 860 871
imp 872 89
= 300 599
imp 874 89
imp 299 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 345 880
imp 881 89
imp 559 882
imp 883 89
= 474 5
imp 885 89
all 886
imp 887 89
= 441 5
imp 889 89
all 890
imp 891 89
imp 888 434
imp 892 893
all 894
imp 895 89
imp 411 896
imp 897 89
imp 898 89
imp 888 899
imp 900 89
imp 884 901
imp 873 902
all 903
all 904
all 905
all 906
imp 119 434
all 908
all 909
= 1 51
imp 254 911
imp 373 912
all 913
= 55 17
imp 915 89
all 916
imp 917 89
= 59 51
imp 919 89
all 920
imp 921 89
imp 254 922
imp 373 923
all 924
imp 925 89
imp 97 926
imp 927 89
imp 928 89
imp 918 929
imp 930 89
imp 914 931
all 932
all 933
= 70 69
imp 935 89
all 936
imp 937 89
= 59 69
imp 939 89
all 940
imp 941 89
= 707 5
imp 943 89
all 944
imp 945 89
imp 434 946
imp 411 947
all 948
imp 949 89
imp 942 950
imp 951 89
imp 952 89
imp 938 953
imp 954 89
imp 914 955
all 956
all 957
imp 377 912
all 959
imp 373 911
imp 512 961
all 962
imp 960 963
imp 434 964
imp 499 965
all 966
all 967
all 968
all 969
= 70 438
imp 971 89
all 972
imp 973 89
imp 512 373
imp 798 975
all 976
imp 977 89
imp 860 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 798 387
all 984
imp 985 89
imp 373 986
imp 987 89
imp 988 89
imp 512 989
imp 990 89
imp 991 374
imp 983 992
all 993
all 994
imp 995 775
imp 775 995
imp 997 89
imp 996 998
imp 999 89
imp 914 1000
all 1001
all 1002
all 1003
imp 682 119
imp 873 1005
all 1006
all 1007
all 1008
all 1009
imp 254 961
all 1011
= 59 541
imp 1013 89
all 1014
imp 1015 89
imp 1016 373
imp 373 1016
imp 1018 89
imp 1017 1019
imp 1020 89
imp 1012 1021
all 1022
all 1023
all 1024
imp 914 960
imp 403 1026
all 1027
all 1028
all 1029
imp 914 1012
all 1031
all 1032
= 59 599
imp 1034 89
all 1035
imp 1036 89
* 438 142
= 59 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 378
all 1043
imp 1044 89
imp 254 1045
imp 1046 89
imp 1047 89
imp 1037 1048
imp 1049 89
imp 1050 340
all 1051
imp 434 1052
imp 960 1053
all 1054
all 1055
all 1056
imp 377 961
all 1058
imp 960 1059
imp 434 1060
all 1061
all 1062
all 1063
imp 386 254
all 1065
all 1066
all 1067
= 184 277
imp 1069 89
all 1070
imp 1071 89
+ 282 17
= 1073 142
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
= 283 142
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 281 1085
imp 1086 89
imp 1087 119
imp 1080 1088
all 1089
all 1090
all 1091
all 1092
* 183 127
s 1094
= 7 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 5
= 142 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
* 1095 1
+ 1109 5
= 1110 142
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1099 1115
imp 1116 89
imp 1108 1117
all 1118
all 1119
all 1120
all 1121
* 277 142
s 1123
= 184 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 17
= 438 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
= 7 1124
imp 1138 89
all 1139
imp 1140 89
+ 1129 5
= 438 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 119
imp 1137 1150
all 1151
all 1152
all 1153
all 1154
all 1155
s 51
+ 1157 1
* 51 5
s 1159
= 1158 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 51
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
= 184 0
imp 1174 89
all 1175
imp 1176 89
* 5 794
s 1178
+ 1179 1
s 183
* 1181 127
s 1182
= 1180 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 1178
= 142 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1108 1196
imp 1177 1197
all 1198
all 1199
= 594 1160
imp 1201 89
all 1202
imp 1203 89
+ 1165 127
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 1212 89
imp 1200 1213
imp 1214 89
imp 1215 89
imp 1173 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 911
all 1225
all 1226
* 5 438
s 1228
+ 1229 1
= 1230 1183
imp 1231 89
all 1232
imp 1233 89
+ 1188 1228
= 142 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 1108 1242
imp 1177 1243
all 1244
all 1245
imp 1173 89
imp 1246 1247
imp 1248 89
imp 1249 89
imp 1173 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
imp 1117 1108
all 1260
all 1261
all 1262
all 1263
imp 1108 89
all 1265
imp 1266 89
all 1267
all 1268
all 1269
s 794
= 184 1271
imp 1272 89
all 1273
imp 1274 89
v n7
* 5 1276
s 1277
+ 1278 1
= 1279 1183
imp 1280 89
all 1281
imp 1282 89
+ 1188 1277
= 142 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 1108 1291
imp 1275 1292
all 1293
all 1294
s 572
* 1296 5
s 1297
= 594 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 1173 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 184 1276
imp 1324 89
all 1325
imp 1326 89
v n8
* 5 1328
s 1329
+ 1330 1
= 1331 1183
imp 1332 89
all 1333
imp 1334 89
+ 1188 1329
= 142 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1108 1343
imp 1327 1344
all 1345
all 1346
* 574 5
s 1348
= 594 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1347 1363
imp 1364 89
imp 1365 89
imp 1173 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
* 1 127
= 5 1375
imp 1376 89
imp 1374 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1323 1382
all 1383
all 1384
all 1385
= 265 69
imp 1387 89
all 1388
imp 1389 89
imp 269 1390
imp 345 1391
all 1392
all 1393
= 8 127
imp 1395 89
all 1396
imp 1397 89
imp 1398 254
imp 269 1399
all 1400
imp 136 89
imp 1401 1402
imp 1403 89
imp 1404 89
imp 269 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
all 1410
all 1411
* 5 5
* 5 1413
s 1414
= 58 1415
imp 1416 89
all 1417
imp 1418 89
imp 269 1419
all 1420
* 541 59
* 163 70
= 1422 1423
all 1424
all 1425
all 1426
all 1427
= 8 142
imp 1429 89
all 1430
imp 1431 89
imp 1432 512
imp 269 1433
all 1434
* 183 438
s 1436
* 1437 5
* 277 438
s 1439
* 1440 1
s 1441
= 1438 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 349 1449
imp 692 1450
imp 1435 1451
imp 658 1452
all 1453
all 1454
all 1455
all 1456
s 70
* 5 1458
+ 1459 1
* 17 1460
s 1461
s 69
* 1463 1458
= 1462 1464
all 1465
all 1466
all 1467
imp 219 373
imp 269 1469
all 1470
* 6 142
s 1472
* 1473 1
* 1124 17
s 1475
= 1474 1476
imp 1477 89
all 1478
imp 1479 89
imp 299 1480
all 1481
imp 1482 89
all 1483
imp 1484 89
imp 1471 1485
imp 345 1486
all 1487
all 1488
s 282
+ 541 5
* 1490 1491
+ 17 1492
* 1 1491
+ 1494 17
* 1495 277
+ 1496 5
= 1493 1497
all 1498
all 1499
all 1500
all 1501
* 1124 1
= 1503 5
imp 1504 89
all 1505
imp 1506 89
+ 438 5
= 1508 1130
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1128 1513
imp 1514 89
imp 1507 1515
imp 1137 1516
all 1517
all 1518
all 1519
all 1520
all 1521
imp 1398 377
imp 269 1523
all 1524
= 5 1130
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1128 1530
imp 1531 89
= 184 438
imp 1533 89
all 1534
imp 1535 89
* 183 794
s 1537
= 7 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 5
= 1276 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
= 127 1544
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1542 1556
imp 1557 89
imp 1551 1558
imp 1536 1559
all 1560
all 1561
imp 1562 89
imp 1532 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1398 1568
imp 1525 1569
imp 320 1570
all 1571
all 1572
all 1573
all 1574
imp 1108 1432
all 1576
all 1577
all 1578
all 1579
= 143 5
imp 1581 89
all 1582
imp 1583 89
* 183 142
s 1585
= 7 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 5
= 127 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
imp 1551 1599
imp 1536 1600
all 1601
all 1602
imp 1603 89
all 1604
imp 1605 89
imp 1584 1606
imp 1401 1607
imp 269 1608
all 1609
all 1610
all 1611
all 1612
s 579
= 594 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 127
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
= 184 794
imp 1628 89
all 1629
imp 1630 89
* 183 1276
s 1632
= 7 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 5
= 1328 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 1108
imp 1631 1647
all 1648
all 1649
imp 1650 89
imp 1627 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
all 1659
all 1660
all 1661
all 1662
* 183 1328
s 1664
= 7 1665
imp 1666 89
all 1667
imp 1668 89
v n9
* 1 1665
+ 1671 5
= 1670 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1669 1677
imp 1678 89
imp 1679 1551
imp 1536 1680
all 1681
all 1682
= 184 127
imp 1684 89
all 1685
imp 1686 89
= 438 1592
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1590 1692
imp 1693 89
imp 1694 1551
imp 1687 1695
imp 1683 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
imp 1631 1292
all 1705
all 1706
imp 1627 89
imp 1707 1708
imp 1709 89
imp 1710 89
imp 1173 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
* 127 438
s 1720
+ 1721 1
= 1722 1298
imp 1723 89
all 1724
imp 1725 89
+ 1303 1720
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1295 1735
imp 1736 89
imp 1737 89
imp 1173 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1719 1746
all 1747
all 1748
all 1749
* 5 1670
s 1751
+ 1752 1
= 1753 1183
imp 1754 89
all 1755
imp 1756 89
+ 1188 1751
= 142 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 1108 1765
imp 1327 1766
all 1767
all 1768
= 573 1349
imp 1770 89
all 1771
imp 1772 89
+ 1354 142
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1773 1779
imp 1780 89
imp 1781 89
imp 1769 1782
imp 1783 89
imp 1784 89
imp 1173 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
* 1670 1328
* 5 1794
s 1795
+ 1796 1
= 1797 1183
imp 1798 89
all 1799
imp 1800 89
+ 1188 1795
= 142 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 1108 1809
imp 1327 1810
all 1811
all 1812
s 599
+ 1814 1
= 1815 1349
imp 1816 89
all 1817
imp 1818 89
+ 1354 599
= 17 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1819 1825
imp 1826 89
imp 1827 89
imp 1813 1828
imp 1829 89
imp 1830 89
imp 1173 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1374 1839
imp 1793 1840
all 1841
all 1842
all 1843
all 1844
all 1845
* 5 51
s 1847
+ 1848 1
= 1849 1183
imp 1850 89
all 1851
imp 1852 89
+ 1188 1847
= 142 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 1108 1861
imp 1536 1862
all 1863
all 1864
* 277 5
s 1866
= 1158 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 51
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1865 1881
imp 1882 89
imp 1883 89
imp 1173 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
all 1892
= 184 51
imp 1894 89
all 1895
imp 1896 89
imp 1897 1243
all 1898
all 1899
* 1157 5
s 1901
= 594 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 127
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1900 1916
imp 1917 89
imp 1918 89
imp 1173 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
all 1927
imp 339 89
imp 219 89
imp 269 1930
imp 1931 89
imp 254 1932
imp 1929 1933
all 1934
all 1935
imp 219 1929
imp 269 1937
all 1938
all 1939
imp 1227 89
imp 98 1941
imp 1942 89
imp 1943 89
imp 1940 1944
imp 1945 89
imp 1946 89
imp 1936 1947
imp 1948 89
imp 1949 89
imp 1663 1950
imp 1951 89
imp 1952 89
imp 706 1953
imp 1954 89
imp 1955 89
imp 1928 1956
imp 1957 89
imp 1958 89
imp 1893 1959
imp 1960 89
imp 1961 89
imp 1846 1962
imp 1963 89
imp 1964 89
imp 1068 1965
imp 1966 89
imp 1967 89
imp 1033 1968
imp 1969 89
imp 1970 89
imp 1030 1971
imp 1972 89
imp 1973 89
imp 1064 1974
imp 1975 89
imp 1976 89
imp 1057 1977
imp 1978 89
hyp
mp 1004 1980 1980
mp 1057 1980 1980
mp 1064 1980 1980
mp 1030 1980 1980
mp 1033 1980 1980
mp 1068 1980 1980
mp 1846 1980 1980
mp 1893 1980 1980
mp 1928 1980 1980
mp 706 1980 1980
mp 1663 1980 1980
mp 1936 1980 1980
mp 1940 1980 1980
mp 98 1980 1980
mp 1227 1994 1980
intro 1995
mp 1943 1993 1996
intro 1997
mp 1946 1992 1998
intro 1999
mp 1949 1991 2000
intro 2001
mp 1952 1990 2002
intro 2003
mp 1955 1989 2004
intro 2005
mp 1958 1988 2006
intro 2007
mp 1961 1987 2008
intro 2009
mp 1964 1986 2010
intro 2011
mp 1967 1985 2012
intro 2013
mp 1970 1984 2014
intro 2015
mp 1973 1983 2016
intro 2017
mp 1976 1982 2018
intro 2019
mp 1979 1981 2020
intro 2021
intro 2022
spec 97 1 1980
gen 2024
mp 98 2023 2025
intro 2026
spec 196 0 1980
imp 123 269
imp 345 2029
all 2030
spec 140 51 1980
spec 2031 1 2032
spec 2030 0 2033
mp 269 2034 1980
subst 123 5 0 1980 1980
mp 248 2035 2036
mp 836 2028 2037
intro 2038
intro 2039
intro 2040
gen 2041
gen 2042
mp 1940 2027 2043
intro 2044
= 0 1
imp 2046 89
imp 2047 269
imp 112 2048
spec 225 0 1980
spec 2049 1 2050
spec 112 1 1980
mp 112 2051 2052
= 48 17
imp 2054 89
all 2055
imp 2056 89
spec 731 5 1980
subst 373 1 0 1980 1980
mp 2057 2058 2059
mp 339 1980 2060
intro 2061
refl 0
law 2063
subst 206 0 1 1980 2064
mp 206 2062 2065
intro 2066
mp 2047 2053 2067
mp 269 1980 2068
spec 725 1 1980
spec 724 5 2070
mp 254 2071 1980
mp 1929 2072 1980
mp 219 2069 2073
intro 2074
intro 2075
intro 2076
gen 2077
gen 2078
mp 1936 2045 2079
intro 2080
imp 1897 1197
all 2082
all 2083
imp 2084 1916
imp 2085 89
imp 2086 89
imp 1173 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
spec 56 1 1980
* 127 142
s 2097
+ 2098 1
= 2099 1902
imp 2100 89
all 2101
imp 2102 89
+ 1907 2097
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
imp 2111 89
imp 2084 2112
imp 2113 89
imp 2114 89
imp 1173 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 1224 2123
spec 1749 1 1980
spec 1748 0 2125
spec 2124 51 2126
spec 1258 1 1980
mp 1258 2127 2128
subst 2095 55 1 2096 2129
gen 2130
mp 1928 2081 2131
intro 2132
= 184 574
imp 2134 89
all 2135
imp 2136 89
imp 2137 1862
all 2138
all 2139
s 277
* 2141 5
s 2142
= 1158 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 51
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
imp 2156 89
imp 2140 2157
imp 2158 89
imp 2159 89
imp 1173 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 1892 2168
all 2169
imp 1177 1862
all 2171
all 2172
imp 2173 1247
imp 2174 89
imp 2175 89
imp 1173 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
ind 1892
spec 1258 51 1980
mp 2184 2185 2186
imp 1275 1862
all 2188
all 2189
imp 2190 1312
imp 2191 89
imp 2192 89
imp 1173 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
* 51 51
spec 56 51 1980
imp 1631 1862
all 2204
all 2205
imp 2206 1708
imp 2207 89
imp 2208 89
imp 1173 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
* 127 51
s 2218
+ 2219 1
= 2220 1298
imp 2221 89
all 2222
imp 2223 89
+ 1303 2218
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2190 2233
imp 2234 89
imp 2235 89
imp 1173 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2217 2244
all 2245
spec 1749 51 1980
spec 2246 1 2247
spec 2245 51 2248
mp 1892 2249 1980
subst 2201 2202 51 2203 2250
intro 2251
gen 2252
mp 2170 2187 2253
mp 1893 2133 2254
intro 2255
s 1276
= 184 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 1766
all 2262
all 2263
s 574
* 2265 5
s 2266
= 573 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 142
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 1173 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2261 1344
all 2293
all 2294
= 594 2267
imp 2296 89
all 2297
imp 2298 89
+ 2272 127
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 2307 89
imp 2295 2308
imp 2309 89
imp 2310 89
imp 1173 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2261 1810
all 2320
all 2321
= 1815 2267
imp 2323 89
all 2324
imp 2325 89
+ 2272 599
= 17 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
imp 2334 89
imp 2322 2335
imp 2336 89
imp 2337 89
imp 1173 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2319 2346
imp 2292 2347
all 2348
all 2349
imp 1843 2350
all 2351
imp 1177 1344
all 2353
all 2354
= 573 1160
imp 2356 89
all 2357
imp 2358 89
+ 1165 142
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 2367 89
imp 2355 2368
imp 2369 89
imp 2370 89
imp 1173 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1177 1292
all 2380
all 2381
imp 2382 1213
imp 2383 89
imp 2384 89
imp 1173 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
* 1328 1276
* 5 2394
s 2395
+ 2396 1
= 2397 1183
imp 2398 89
all 2399
imp 2400 89
+ 1188 2395
= 142 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 1108 2409
imp 1177 2410
all 2411
all 2412
= 1815 1160
imp 2414 89
all 2415
imp 2416 89
+ 1165 599
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 89
imp 2413 2426
imp 2427 89
imp 2428 89
imp 1173 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2393 2437
imp 2379 2438
all 2439
all 2440
ind 1843
imp 1177 1810
all 2443
all 2444
imp 2445 1213
imp 2446 89
imp 2447 89
imp 1173 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
= 1 69
= 64 51
imp 1177 1766
all 2459
all 2460
imp 2461 1213
imp 2462 89
imp 2463 89
imp 1173 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 911
spec 1226 127 1980
spec 2473 5 2474
mp 2379 2475 1980
refl 5
law 2477
subst 340 5 51 2476 2478
= 55 51
= 1 5
imp 2355 1213
imp 2482 89
imp 2483 89
imp 1173 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 911
spec 1226 17 1980
spec 2493 1 2494
mp 2393 2495 1980
refl 1
law 2497
subst 2481 1 51 2496 2498
subst 2480 51 1 2499 2203
subst 2458 51 5 2479 2500
refl 59
law 2502
subst 2457 59 51 2501 2503
spec 1258 541 1980
subst 2456 51 59 2504 2505
intro 2506
intro 2507
gen 2508
gen 2509
mp 2441 2442 2510
= 184 1328
imp 2512 89
all 2513
imp 2514 89
v n10
* 5 2516
s 2517
+ 2518 1
= 2519 1183
imp 2520 89
all 2521
imp 2522 89
+ 1188 2517
= 142 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 1108 2531
imp 2515 2532
all 2533
all 2534
* 1271 5
s 2536
= 594 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 127
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 2535 2551
imp 2552 89
imp 2553 89
imp 1173 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
* 1 438
= 17 2563
imp 2564 89
imp 2562 2565
imp 2566 89
imp 2567 89
all 2568
s 1328
= 184 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 2532
all 2575
all 2576
s 1271
* 2578 5
s 2579
= 594 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 127
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2577 2594
imp 2595 89
imp 2596 89
imp 1173 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 184 1670
imp 2606 89
all 2607
imp 2608 89
v n11
* 5 2610
s 2611
+ 2612 1
= 2613 1183
imp 2614 89
all 2615
imp 2616 89
+ 1188 2611
= 142 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 1108 2625
imp 2609 2626
all 2627
all 2628
* 2257 5
s 2630
= 594 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 127
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2629 2645
imp 2646 89
imp 2647 89
imp 1173 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
* 1 794
= 5 2657
imp 2658 89
imp 2656 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2605 2664
imp 1275 2626
all 2666
all 2667
imp 2668 1312
imp 2669 89
imp 2670 89
imp 1173 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
v n12
* 5 2680
s 2681
+ 2682 1
= 2683 1183
imp 2684 89
all 2685
imp 2686 89
+ 1188 2681
= 142 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 1108 2695
imp 1327 2696
all 2697
all 2698
imp 2699 1363
imp 2700 89
imp 2701 89
imp 1173 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 1 1276
= 5 2711
imp 2712 89
imp 2710 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2679 2718
all 2719
spec 1385 142 1980
spec 2720 17 2721
spec 2665 5 2722
mp 2292 2723 1980
* 2516 1670
* 5 2725
s 2726
+ 2727 1
= 2728 1183
imp 2729 89
all 2730
imp 2731 89
+ 1188 2726
= 142 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 1108 2740
imp 2574 2741
all 2742
all 2743
s 1038
+ 2745 1
= 2746 2580
imp 2747 89
all 2748
imp 2749 89
+ 2585 1038
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 89
imp 2744 2759
imp 2760 89
imp 2761 89
imp 1173 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2609 2532
all 2771
all 2772
imp 2773 2645
imp 2774 89
imp 2775 89
imp 1173 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 2565
imp 2785 89
imp 2786 89
all 2787
imp 2574 1766
all 2789
all 2790
= 573 2580
imp 2792 89
all 2793
imp 2794 89
+ 2585 142
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
imp 2803 89
imp 2791 2804
imp 2805 89
imp 2806 89
imp 1173 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
s 1670
= 184 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 2532
all 2821
all 2822
s 2257
* 2824 5
s 2825
= 594 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 127
= 17 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
imp 2839 89
imp 2823 2840
imp 2841 89
imp 2842 89
imp 1173 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
= 184 2516
imp 2852 89
all 2853
imp 2854 89
imp 2855 2626
all 2856
all 2857
* 2570 5
s 2859
= 594 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 127
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2858 2874
imp 2875 89
imp 2876 89
imp 1173 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 2659
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2851 2890
spec 2720 127 2721
spec 2891 5 2892
mp 2815 2893 1980
* 2610 2516
* 5 2895
s 2896
+ 2897 1
= 2898 1183
imp 2899 89
all 2900
imp 2901 89
+ 1188 2896
= 142 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 1108 2910
imp 2820 2911
all 2912
all 2913
* 794 438
s 2915
+ 2916 1
= 2917 2826
imp 2918 89
all 2919
imp 2920 89
+ 2831 2915
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 2929 89
imp 2914 2930
imp 2931 89
imp 2932 89
imp 1173 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
s 2516
= 184 2942
imp 2943 89
all 2944
imp 2945 89
* 2680 2610
* 5 2947
s 2948
+ 2949 1
= 2950 1183
imp 2951 89
all 2952
imp 2953 89
+ 1188 2948
= 142 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 1108 2962
imp 2946 2963
all 2964
all 2965
s 2570
* 2967 5
s 2968
= 594 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 127
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2966 2983
imp 2984 89
imp 2985 89
imp 1173 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
* 59 2915
= 1 599
* 1276 794
* 69 2997
= 1375 2998
= 1 142
refl 127
law 3001
subst 3000 127 1178 1980 3002
* 17 1276
* 3004 1
= 3005 2998
refl 17
law 3007
subst 315 17 2563 1980 3008
* 3004 1178
= 3010 1
* 438 794
* 5 3012
* 1 3013
= 1 2998
= 2998 1
* 64 3012
* 5 17
* 3018 1
* 5 70
= 3019 3020
spec 86 1 1980
spec 85 5 3022
spec 3021 3012 3023
* 64 2915
* 3018 2997
= 3026 3019
* 1276 1
= 3028 2711
spec 66 794 1980
spec 3029 438 3030
refl 3025
law 3032
subst 3027 2915 3012 3031 3033
* 1 2997
= 2998 3035
* 1 17
= 70 3037
spec 66 5 1980
spec 3038 1 3039
refl 2995
law 3041
subst 3036 59 64 3040 3042
subst 3016 3025 3017 3034 3043
subst 3016 3017 3014 3024 3044
subst 3015 2995 3014 3045 3042
* 1 3012
* 5 3047
* 794 1276
* 5 3049
* 17 3050
= 3051 1
* 59 3012
* 69 3049
* 1 3049
= 3054 3055
refl 3053
law 3057
subst 3056 59 64 3040 3058
= 1 3054
* 163 1
* 127 59
= 3061 3062
all 3063
spec 86 5 1980
spec 3064 1 3065
spec 84 3012 3066
subst 3060 3053 3048 3067 3058
subst 3052 3053 3017 3059 3068
subst 3052 3017 3014 3024 3069
* 794 2563
* 5 3071
* 1276 1178
* 17 3073
= 3074 70
= 3073 1
* 1 2915
* 5 2997
= 3078 59
refl 3077
law 3080
subst 3079 2915 3012 3031 3081
* 2657 438
* 1277 1
* 5 3028
= 3084 3085
spec 85 794 3022
spec 3086 438 3087
* 794 1
* 3089 438
* 1276 5
* 3091 794
= 3092 2657
spec 3029 1 3030
refl 3090
law 3095
subst 3093 3089 2657 3094 3096
= 1 3092
* 3091 1
* 1276 59
= 3099 3100
* 1328 5
* 3102 1
* 1328 59
= 3103 3104
all 3105
spec 86 794 1980
spec 3106 1 3107
spec 3101 438 3108
subst 3098 3090 3071 3109 3096
subst 3076 3090 3083 3097 3110
subst 3076 3083 3077 3088 3111
subst 3076 3077 3047 3082 3112
refl 3072
law 3114
subst 3075 3071 3047 3113 3115
* 17 3028
= 3005 3117
spec 3064 794 3065
spec 3118 2563 3119
subst 3011 3072 3048 3116 3120
subst 3011 3048 3014 3070 3121
subst 3011 3014 2995 3046 3122
subst 3006 2563 17 3009 3123
subst 2999 1178 127 3003 3124
refl 541
law 3126
subst 2996 541 2995 3125 3127
imp 2609 2911
all 3129
all 3130
= 1815 2631
imp 3132 89
all 3133
imp 3134 89
+ 2636 599
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
imp 3143 89
imp 3131 3144
imp 3145 89
imp 3146 89
imp 1173 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 2855 2963
all 3156
all 3157
imp 3158 2874
imp 3159 89
imp 3160 89
imp 1173 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
* 127 2725
s 3170
+ 3171 1
= 3172 2969
imp 3173 89
all 3174
imp 3175 89
+ 2974 3170
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 2966 3185
imp 3186 89
imp 3187 89
imp 1173 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3169 3196
v n13
* 3198 2680
* 5 3199
s 3200
+ 3201 1
= 3202 1183
imp 3203 89
all 3204
imp 3205 89
+ 1188 3200
= 142 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 1108 3214
imp 1631 3215
all 3216
all 3217
imp 3218 1708
imp 3219 89
imp 3220 89
imp 1173 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 1275 3215
all 3230
all 3231
* 127 2895
s 3233
+ 3234 1
= 3235 1298
imp 3236 89
all 3237
imp 3238 89
+ 1303 3233
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 3247 89
imp 3232 3248
imp 3249 89
imp 3250 89
imp 1173 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3229 3259
all 3260
spec 1749 2915 1980
spec 3261 142 3262
spec 3197 59 3263
= 573 2631
imp 3265 89
all 3266
imp 3267 89
+ 2636 142
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
imp 3276 89
imp 2629 3277
imp 3278 89
imp 3279 89
imp 1173 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 2855 2696
all 3289
all 3290
+ 574 1
= 3292 2860
imp 3293 89
all 3294
imp 3295 89
+ 2865 438
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3291 3305
imp 3306 89
imp 3307 89
imp 1173 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
* 438 127
s 3317
+ 3318 1
= 3319 2860
imp 3320 89
all 3321
imp 3322 89
+ 2865 3317
= 17 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3323 3329
imp 3330 89
imp 3331 89
imp 3158 3332
imp 3333 89
imp 3334 89
imp 1173 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 2885 3343
imp 3316 3344
= 184 2610
imp 3346 89
all 3347
imp 3348 89
* 5 3198
s 3350
+ 3351 1
= 3352 1183
imp 3353 89
all 3354
imp 3355 89
+ 1188 3350
= 142 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 1108 3364
imp 3349 3365
all 3366
all 3367
* 2816 5
s 3369
= 573 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 142
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3368 3384
imp 3385 89
imp 3386 89
imp 1173 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3349 2696
all 3396
all 3397
= 594 3370
imp 3399 89
all 3400
imp 3401 89
+ 3375 127
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 3398 3411
imp 3412 89
imp 3413 89
imp 1173 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3349 3215
all 3423
all 3424
= 1815 3370
imp 3426 89
all 3427
imp 3428 89
+ 3375 599
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
imp 3437 89
imp 3425 3438
imp 3439 89
imp 3440 89
imp 1173 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3422 3449
imp 3395 3450
all 3451
spec 3452 5 1980
spec 3345 1 3453
mp 3288 3454 1980
mp 2784 3455 1980
mp 3155 3264 3456
subst 2994 2995 541 3128 3457
intro 3458
mp 2564 1980 1980
intro 3460
intro 3461
mp 2785 1980 3462
intro 3463
dne 3464
mp 2564 3459 3465
intro 3466
mp 2784 1980 1980
intro 3468
intro 3469
mp 2785 1980 3470
intro 3471
dne 3472
mp 2784 3467 3473
intro 3474
mp 2786 3475 1980
mp 2941 1980 3476
intro 3477
gen 3478
mp 2788 2894 3479
intro 3480
dne 3481
intro 3482
mp 2566 1980 3462
intro 3484
dne 3485
mp 2564 3483 3486
intro 3487
mp 2562 1980 1980
intro 3489
intro 3490
mp 2566 1980 3491
intro 3492
dne 3493
mp 2562 3488 3494
intro 3495
mp 2567 3496 1980
mp 2770 1980 3497
intro 3498
gen 3499
mp 2569 2724 3500
intro 3501
dne 3502
intro 3503
intro 3504
gen 3505
gen 3506
intro 3507
gen 3508
mp 2352 2511 3509
gen 3510
gen 3511
mp 1846 2256 3512
intro 3513
* 142 794
s 3515
+ 3516 1
= 3517 2267
imp 3518 89
all 3519
imp 3520 89
+ 2272 3515
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3521 3527
imp 3528 89
imp 3529 89
imp 2295 3530
imp 3531 89
imp 3532 89
imp 1173 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
* 438 1276
s 3542
+ 3543 1
= 3544 2580
imp 3545 89
all 3546
imp 3547 89
+ 2585 3542
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 89
imp 2791 3557
imp 3558 89
imp 3559 89
imp 1173 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
= 7 1437
imp 3569 89
all 3570
imp 3571 89
* 1 1437
+ 3573 5
= 794 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 1108
imp 2574 3582
all 3583
all 3584
imp 3585 89
imp 3556 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 1551 1108
imp 2820 3594
all 3595
all 3596
imp 3597 89
imp 2839 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
= 1670 1639
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 1637 3611
imp 3612 89
imp 3613 1108
imp 1631 3614
all 3615
all 3616
imp 3617 89
imp 1627 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
all 3626
all 3627
spec 1662 5 1980
spec 3628 1 3629
spec 1660 277 3630
spec 3606 813 3631
* 794 1328
s 3633
+ 3634 1
= 3635 2826
imp 3636 89
all 3637
imp 3638 89
+ 2831 3633
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 3647 89
imp 2823 3648
imp 3649 89
imp 3650 89
imp 1173 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2946 2626
all 3660
all 3661
* 1276 1670
s 3663
+ 3664 1
= 3665 2969
imp 3666 89
all 3667
imp 3668 89
+ 2974 3663
= 17 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3669 3675
imp 3676 89
imp 3677 89
imp 3662 3678
imp 3679 89
imp 3680 89
imp 1173 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
= 127 1166
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 1164 3694
imp 3695 89
= 438 1101
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 1099 3701
imp 3702 89
= 438 2524
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 2523 3708
imp 3709 89
imp 3703 3710
imp 2820 3711
all 3712
all 3713
= 127 3640
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3639 3719
imp 3720 89
imp 3721 89
imp 3714 3722
imp 3723 89
imp 3724 89
imp 3696 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
spec 3687 5 1980
spec 3728 1 1980
* 51 127
s 3733
= 1158 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 51
= 142 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
= 265 1271
imp 3748 89
all 3749
imp 3750 89
= 265 2257
imp 3752 89
all 3753
imp 3754 89
* 51 142
s 3756
= 7 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 5
= 438 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
* 51 17
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 127 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
imp 3770 3785
imp 3755 3786
spec 3584 0 1980
spec 3787 51 3788
spec 275 438 1980
mp 3751 3789 3790
mp 3747 3791 1980
mp 1173 1980 3792
= 5 1276
imp 3794 89
* 1181 438
s 3796
= 1753 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 1751
= 794 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
+ 1181 1
= 3811 2570
imp 3812 89
all 3813
imp 3814 89
+ 2141 1
= 3816 2816
imp 3817 89
all 3818
imp 3819 89
* 2141 794
s 3821
= 7 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 5
= 1276 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
* 2141 142
s 3836
= 7 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 5
= 438 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3835 3850
imp 3820 3851
* 1 1328
imp 1646 3581
imp 2946 3854
all 3855
spec 3856 6 1980
spec 3852 3853 3857
= 594 5
imp 3859 89
all 3860
imp 3861 89
= 3816 6
imp 3863 89
all 3864
imp 3865 89
imp 3862 3866
spec 190 6 1980
spec 3867 1276 3868
mp 2515 3869 1980
mp 3815 3858 3870
= 594 1670
imp 3872 89
all 3873
imp 3874 89
* 277 794
s 3876
= 7 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 5
= 1276 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
= 2519 3822
imp 3891 89
all 3892
imp 3893 89
+ 3827 2517
= 1276 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
imp 3890 3902
imp 3875 3903
* 1181 1276
s 3905
= 2613 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 2611
= 1328 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
imp 1646 3919
imp 2855 3920
all 3921
spec 3922 5 1980
spec 3904 1 3923
mp 2515 3924 1980
all 3856
s 2610
= 184 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 1680
all 3932
all 3933
= 594 2816
imp 3935 89
all 3936
imp 3937 89
imp 1149 3890
imp 3938 3939
imp 3934 3940
s 2680
= 184 3942
imp 3943 89
all 3944
imp 3945 89
* 183 1670
s 3947
= 7 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 5
= 2516 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 1646
imp 3946 3962
all 3963
all 3964
imp 3581 1646
imp 2946 3966
imp 3965 3967
all 3968
* 183 2516
s 3970
= 7 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 5
= 2610 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 1679
imp 1536 3985
all 3986
all 3987
imp 1551 1679
imp 1687 3989
imp 3988 3990
all 3991
all 3992
* 183 2610
s 3994
= 7 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 5
= 2680 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
= 2516 1544
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 1542 4013
imp 4014 89
imp 4008 4015
imp 1536 4016
all 4017
all 4018
= 1328 1592
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 1590 4024
imp 4025 89
imp 4026 3961
imp 1687 4027
imp 4019 4028
all 4029
all 4030
all 4031
* 183 2680
s 4033
= 7 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 5
= 3198 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 1551
imp 1536 4048
all 4049
all 4050
imp 1694 3984
imp 1687 4052
imp 4051 4053
all 4054
all 4055
all 4056
all 4057
v n14
= 4059 1672
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 1669 4064
imp 4065 89
imp 4066 1551
imp 1536 4067
all 4068
all 4069
= 2680 1544
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 1542 4075
imp 4076 89
imp 1694 4077
imp 1687 4078
imp 4070 4079
all 4080
all 4081
all 4082
all 4083
all 4084
spec 1703 438 1980
spec 4085 142 4086
spec 4058 127 4087
spec 4032 17 4088
spec 3993 2257 4089
spec 3969 5 4090
spec 3941 1 4091
mp 3926 4092 1980
mp 2574 4093 1980
mp 1108 4094 1980
mp 3581 3925 4095
mp 3810 3871 4096
intro 4097
= 25 1328
imp 4099 89
all 4100
imp 4101 89
imp 616 3862
imp 136 4103
spec 225 5 1980
spec 4104 1276 4105
= 594 6
imp 4107 89
all 4108
imp 4109 89
imp 4110 136
spec 368 5 1980
spec 4111 1276 4112
mp 2574 4113 1980
mp 4102 4106 4114
mp 3795 4115 1980
mp 2515 4098 4116
mp 1765 1980 4117
intro 4118
* 17 2516
s 4120
+ 4121 1
s 6
* 4123 142
s 4124
= 4122 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 4120
= 438 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
subst 340 5 1276 1980 2478
s 2816
* 4140 142
s 4141
= 2519 4142
imp 4143 89
all 4144
imp 4145 89
* 1 4142
+ 4147 2517
= 438 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4146 4153
imp 4154 89
* 2570 127
s 4156
= 7 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 5
= 142 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
+ 2257 1
= 4171 4157
imp 4172 89
all 4173
imp 4174 89
+ 4162 1276
= 142 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
+ 2570 1
* 2816 142
s 4185
= 4184 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 1328
= 438 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
= 7 4186
imp 4200 89
all 4201
imp 4202 89
+ 4191 5
= 438 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
= 1276 1
imp 4211 4212
imp 4199 4213
* 2942 438
s 4215
= 184 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 17
= 794 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
= 7 4216
imp 4230 89
all 4231
imp 4232 89
+ 4221 5
= 794 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
imp 4241 119
imp 4229 4242
all 4243
= 184 3877
imp 4245 89
all 4246
imp 4247 89
+ 3882 17
= 1276 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
imp 3890 119
imp 4256 4257
all 4258
all 4259
= 1328 1130
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 1128 4265
imp 4266 89
= 1328 1142
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 1141 4272
imp 4273 89
imp 4274 119
imp 4267 4275
all 4276
all 4277
all 4278
spec 1155 127 1980
spec 4279 17 4280
spec 4260 1276 4281
spec 4244 794 4282
spec 4214 1 4283
* 2570 438
s 4285
= 4171 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 1276
= 794 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
= 4184 2570
imp 4300 89
all 4301
imp 4302 89
+ 2816 1
= 4304 2816
imp 4305 89
all 4306
imp 4307 89
* 2816 794
s 4309
= 7 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 5
= 1276 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 4211
imp 4308 4324
spec 3856 1276 1980
spec 4325 794 4326
spec 107 2257 1980
mp 4303 4327 4328
mp 4299 4329 1980
mp 4183 4284 4330
= 184 1473
imp 4332 89
all 4333
imp 4334 89
* 1 1473
+ 4336 17
= 438 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
subst 4344 5 1276 1980 1980
mp 4170 4331 4345
subst 4155 794 1 4346 1980
subst 4138 1276 5 4139 4347
mp 1765 1980 4348
intro 4349
mp 3795 4119 4350
intro 4351
dne 4352
intro 4353
intro 4354
gen 4355
gen 4356
mp 2791 1980 4357
mp 3556 4358 1980
intro 4359
mp 3559 3793 4360
intro 4361
mp 3562 3732 4362
intro 4363
mp 3730 3731 4364
intro 4365
intro 4366
mp 3585 1980 1980
intro 4368
intro 4369
mp 3587 1980 4370
intro 4371
dne 4372
mp 3585 4367 4373
intro 4374
mp 3556 1980 1980
intro 4376
intro 4377
mp 3587 1980 4378
intro 4379
dne 4380
mp 3556 4375 4381
intro 4382
mp 3588 4383 1980
mp 3689 1980 4384
intro 4385
gen 4386
mp 3590 1980 4387
intro 4388
dne 4389
mp 3659 1980 4390
intro 4391
gen 4392
mp 3593 3632 4393
intro 4394
dne 4395
intro 4396
mp 1627 1980 1980
intro 4398
intro 4399
mp 1709 1980 4400
intro 4401
dne 4402
mp 1627 4397 4403
intro 4404
mp 1707 1980 1980
intro 4406
intro 4407
mp 1709 1980 4408
intro 4409
dne 4410
mp 1707 4405 4411
intro 4412
mp 1710 1980 1980
intro 4414
intro 4415
mp 1712 1980 4416
intro 4417
dne 4418
mp 1710 4413 4419
intro 4420
mp 1173 1980 1980
intro 4422
intro 4423
mp 1712 1980 4424
intro 4425
dne 4426
mp 1173 4421 4427
intro 4428
mp 1713 4429 1980
mp 3568 1980 4430
intro 4431
gen 4432
mp 1715 1980 4433
intro 4434
dne 4435
mp 3541 1980 4436
intro 4437
gen 4438
mp 1718 1980 4439
intro 4440
dne 4441
intro 4442
gen 4443
gen 4444
gen 4445
mp 1750 3514 4446
intro 4447
* 277 1276
s 4449
= 7 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 5
= 1328 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
all 4464
imp 1679 89
all 4466
imp 4467 89
= 2516 1101
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 1099 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
all 4478
spec 1269 794 1980
spec 4479 438 4480
spec 4468 5 4481
= 184 4450
imp 4483 89
all 4484
imp 4485 89
+ 4455 17
= 1328 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
* 572 1328
s 4495
= 7 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 5
= 1670 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
= 184 1440
imp 4510 89
all 4511
imp 4512 89
* 1 1440
+ 4514 17
= 794 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
= 7 1440
imp 4523 89
all 4524
imp 4525 89
+ 4514 5
= 794 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
* 572 794
s 4535
= 184 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 17
= 1276 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
= 7 4536
imp 4550 89
all 4551
imp 4552 89
+ 4541 5
= 1276 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 119
imp 4549 4562
* 574 1276
s 4564
= 184 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 17
= 1328 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
= 7 4565
imp 4579 89
all 4580
imp 4581 89
+ 4570 5
= 1328 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
imp 4590 119
imp 4578 4591
all 4592
* 277 1328
s 4594
= 184 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 17
= 1670 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
= 7 4595
imp 4609 89
all 4610
imp 4611 89
+ 4600 5
= 1670 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 119
imp 4608 4621
all 4622
all 4623
= 2516 1130
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 1128 4629
imp 4630 89
= 2516 1142
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 1141 4636
imp 4637 89
imp 4638 119
imp 4631 4639
all 4640
all 4641
all 4642
spec 1155 438 1980
spec 4643 142 4644
spec 4624 17 4645
spec 4593 1 4646
spec 4563 5 4647
= 594 142
imp 4649 89
all 4650
imp 4651 89
= 573 438
imp 4653 89
all 4654
imp 4655 89
imp 4509 4561
imp 4656 4657
imp 1631 3962
all 4659
spec 4660 17 1980
spec 4658 1 4661
mp 4652 4662 1980
mp 4463 4663 1980
mp 4534 4648 4664
mp 4522 4665 1980
subst 4509 1 5 4666 1980
mp 4494 1980 4667
intro 4668
gen 4669
mp 4465 4482 4670
intro 4671
dne 4672
intro 4673
intro 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
gen 4680
gen 4681
gen 4682
mp 1704 4448 4683
intro 4684
imp 1432 254
imp 269 4686
all 4687
+ 438 17
+ 4689 1
= 4690 5
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
imp 4697 89
imp 269 4698
imp 4699 89
imp 4700 89
all 4701
+ 794 127
+ 4703 1
= 4704 5
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 1401 4709
imp 4710 89
imp 4711 89
imp 269 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
spec 1411 128 1980
spec 4717 5 4718
imp 1679 1108
imp 1327 4720
all 4721
all 4722
imp 4723 89
imp 1781 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 1646 1599
imp 1631 4733
all 4734
all 4735
imp 4736 89
all 4737
+ 438 1
= 4739 5
imp 4740 89
all 4741
imp 4742 89
= 8 438
imp 4744 89
all 4745
imp 4746 89
imp 4747 254
imp 269 4748
all 4749
+ 794 1
= 4751 5
imp 4752 89
all 4753
imp 4754 89
imp 1679 1599
imp 1327 4756
all 4757
all 4758
imp 4759 89
all 4760
imp 4761 89
imp 4755 4762
imp 4750 4763
imp 269 4764
+ 1276 1
= 4766 5
imp 4767 89
all 4768
imp 4769 89
imp 3961 1599
imp 1536 4771
all 4772
all 4773
imp 4774 89
all 4775
imp 4776 89
imp 4770 4777
imp 1401 4778
imp 269 4779
all 4780
+ 1328 1
= 4782 5
imp 4783 89
all 4784
imp 4785 89
= 2610 1544
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 1542 4791
imp 4792 89
imp 4793 1599
imp 1536 4794
all 4795
all 4796
imp 4797 89
all 4798
imp 4799 89
imp 4786 4800
imp 1401 4801
imp 269 4802
all 4803
all 4804
spec 1612 142 1980
spec 4805 127 4806
spec 4781 17 4807
spec 4765 1 4808
mp 269 4809 1980
mp 4688 4810 1980
= 4739 4689
imp 4812 89
all 4813
imp 4814 89
= 4751 4703
imp 4816 89
all 4817
imp 4818 89
imp 4708 4755
imp 4819 4820
= 4766 17
imp 4822 89
all 4823
imp 4824 89
imp 123 4770
imp 4825 4826
all 4827
+ 142 5
spec 140 142 1980
spec 4828 4829 4830
spec 4821 1 4831
= 4829 4829
spec 4813 5 1980
refl 4829
law 4835
mp 4833 4834 4836
intro 4837
mp 4815 4832 4838
mp 4694 4839 1980
mp 4743 4811 4840
= 3292 2537
imp 4842 89
all 4843
imp 4844 89
+ 2542 438
= 17 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
imp 3961 1108
imp 2515 4854
all 4855
all 4856
imp 4857 89
imp 4853 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
* 574 127
s 4867
= 573 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 142
= 5 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
= 142 3574
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 3572 4886
imp 4887 89
= 127 3574
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 3572 4893
imp 4894 89
imp 4888 4895
imp 1327 4896
all 4897
all 4898
imp 4899 89
imp 4881 4900
imp 4901 89
imp 4902 89
all 4903
imp 4747 373
imp 269 4905
all 4906
= 8 794
imp 4908 89
all 4909
imp 4910 89
imp 4911 377
imp 269 4912
all 4913
* 1271 142
s 4915
= 184 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 17
= 5 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
= 438 1544
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 1542 4934
imp 4935 89
imp 4936 1558
imp 2515 4937
all 4938
all 4939
imp 4940 89
imp 4929 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 1398 4946
imp 4914 4947
imp 320 4948
imp 1398 512
imp 269 4950
all 4951
= 5 4515
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4513 4957
imp 4958 89
= 794 1639
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 1637 4964
imp 4965 89
= 127 1639
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 1637 4971
imp 4972 89
imp 4966 4973
imp 1536 4974
all 4975
all 4976
imp 4977 89
imp 4959 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 1432 4983
imp 4952 4984
imp 658 4985
all 4986
spec 1574 1 1980
spec 1573 5 4988
spec 4987 127 4989
spec 4949 17 4990
mp 345 4991 1980
mp 4907 4992 1980
= 4704 17
imp 4994 89
all 4995
imp 4996 89
= 128 4703
imp 4998 89
all 4999
imp 5000 89
+ 1276 142
= 143 5002
imp 5003 89
all 5004
imp 5005 89
+ 5002 1
= 5007 5
imp 5008 89
all 5009
imp 5010 89
imp 5011 1584
imp 5006 5012
= 4739 17
imp 5014 89
all 5015
imp 5016 89
imp 123 4743
imp 5017 5018
all 5019
spec 140 17 1980
spec 5020 4689 5021
spec 5013 5 5022
+ 17 438
= 5024 4689
spec 4999 438 1980
+ 1 127
= 128 5027
spec 15 17 1980
spec 5028 438 5029
mp 5025 5026 5030
intro 5031
mp 5001 5023 5032
mp 4997 5033 1980
mp 132 4993 5034
+ 1271 1
= 5036 2631
imp 5037 89
all 5038
imp 5039 89
+ 2636 794
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 3984 1108
imp 2609 5049
all 5050
all 5051
imp 5052 89
imp 5048 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
spec 5059 1 1980
imp 1679 4895
imp 1327 5063
all 5064
all 5065
imp 5066 89
imp 4881 5067
imp 5068 89
spec 4861 17 1980
mp 4881 1980 1980
= 594 1328
imp 5072 89
all 5073
imp 5074 89
= 438 3883
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 3881 5080
imp 5081 89
= 142 3883
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 3881 5087
imp 5088 89
imp 5082 5089
imp 5075 5090
= 438 1639
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 1637 5096
imp 5097 89
imp 4966 5098
imp 2609 5099
all 5100
spec 5101 5 1980
spec 5091 1 5102
mp 1327 5103 1980
* 277 1670
s 5105
= 7 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 5
= 2516 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 5082
imp 5075 5120
imp 3984 4966
imp 2609 5122
all 5123
spec 5124 5 1980
spec 5121 1 5125
mp 1327 5126 1980
mp 1679 5127 1980
mp 4888 5104 5128
intro 5129
intro 5130
gen 5131
gen 5132
mp 5066 5071 5133
intro 5134
mp 5069 5070 5135
intro 5136
mp 4863 5062 5137
intro 5138
intro 5139
mp 4899 1980 1980
intro 5141
intro 5142
mp 4901 1980 5143
intro 5144
dne 5145
mp 4899 5140 5146
intro 5147
intro 5071
intro 5149
mp 4901 1980 5150
intro 5151
dne 5152
mp 4881 5148 5153
intro 5154
mp 4902 5155 1980
mp 5061 1980 5156
intro 5157
gen 5158
mp 4904 5035 5159
intro 5160
dne 5161
mp 4866 1980 5162
intro 5163
gen 5164
mp 4738 4841 5165
intro 5166
dne 5167
intro 5168
mp 4694 1980 1980
intro 5170
intro 5171
mp 4696 1980 5172
intro 5173
dne 5174
mp 4694 5169 5175
intro 5176
mp 4688 1980 1980
intro 5178
intro 5179
mp 4696 1980 5180
intro 5181
dne 5182
mp 4688 5177 5183
intro 5184
mp 4697 1980 1980
intro 5186
intro 5187
mp 4699 1980 5188
intro 5189
dne 5190
mp 4697 5185 5191
intro 5192
mp 269 1980 1980
intro 5194
intro 5195
mp 4699 1980 5196
intro 5197
dne 5198
mp 269 5193 5199
intro 5200
mp 4700 5201 1980
mp 4732 1980 5202
intro 5203
gen 5204
mp 4702 4719 5205
intro 5206
dne 5207
gen 5208
gen 5209
gen 5210
gen 5211
mp 1663 4685 5212
intro 5213
imp 1646 4895
imp 662 5215
all 5216
all 5217
imp 5218 89
all 5219
imp 5220 89
imp 1398 5221
all 5222
= 25 17
imp 5224 89
all 5225
imp 5226 89
spec 5222 5 1980
spec 107 5 1980
mp 5227 5228 5229
intro 5230
= 184 572
imp 5232 89
all 5233
imp 5234 89
imp 5235 5215
all 5236
all 5237
imp 5238 89
all 5239
imp 5240 89
imp 299 5241
imp 5222 5242
all 5243
= 2 17
imp 5245 89
all 5246
imp 5247 89
imp 1177 1600
all 5249
all 5250
imp 5251 89
all 5252
imp 5253 89
imp 5248 5254
ind 5222
= 0 1101
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 1099 5261
imp 5262 89
imp 3581 5263
imp 1177 5264
all 5265
all 5266
spec 5252 0 1980
= 184 17
imp 5269 89
all 5270
imp 5271 89
spec 196 5 1980
= 594 0
imp 5274 89
all 5275
imp 5276 89
imp 112 3862
imp 5277 5278
= 573 17
imp 5280 89
all 5281
imp 5282 89
= 573 5
imp 5284 89
all 5285
imp 5286 89
imp 123 5287
imp 5283 5288
all 5289
spec 140 6 1980
spec 5290 0 5291
spec 5279 5 5292
mp 1177 5293 1980
spec 112 5 1980
mp 5248 5294 5295
mp 5272 5273 5296
intro 5297
dne 5298
intro 5299
intro 5300
gen 5301
gen 5302
mp 5267 5268 5303
intro 5304
intro 5305
mp 5255 5256 5306
mp 1398 1980 1980
imp 1679 1558
imp 2137 5309
all 5310
all 5311
imp 5312 89
all 5313
imp 5314 89
imp 3890 89
all 5316
imp 1646 89
all 5318
imp 5319 89
= 1670 1101
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 1099 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
all 5330
spec 1269 438 1980
spec 5331 142 5332
spec 5320 5 5333
imp 3961 4973
imp 1275 5335
all 5336
all 5337
imp 5338 89
all 5339
imp 5340 89
* 572 438
s 5342
= 184 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 17
= 5 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5098 4973
imp 1631 5357
all 5358
all 5359
imp 5360 89
imp 5356 5361
imp 5362 89
imp 5363 89
all 5364
= 265 438
imp 5366 89
all 5367
imp 5368 89
imp 4747 798
imp 269 5370
all 5371
* 574 794
s 5373
= 184 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 17
= 5 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
= 794 1672
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 1669 5392
imp 5393 89
= 127 1672
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 1669 5399
imp 5400 89
imp 5394 5401
imp 1327 5402
all 5403
all 5404
imp 5405 89
imp 5387 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 4747 5411
imp 5372 5412
imp 5369 5413
= 265 794
imp 5415 89
all 5416
imp 5417 89
= 59 1276
imp 5419 89
all 5420
imp 5421 89
imp 1398 5422
imp 269 5423
all 5424
= 5 4487
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 4486 5430
imp 5431 89
= 1276 3954
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 3952 5437
imp 5438 89
= 127 3954
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 3952 5444
imp 5445 89
imp 5439 5446
imp 1536 5447
all 5448
all 5449
imp 5450 89
imp 5432 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 4911 5456
imp 5425 5457
imp 5418 5458
all 5459
= 1328 1544
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 1542 5465
imp 5466 89
imp 5467 1558
imp 1536 5468
all 5469
all 5470
imp 5471 89
imp 1532 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 1398 5477
imp 1525 5478
imp 320 5479
all 5480
all 5481
spec 1574 5 1980
spec 5482 127 5483
spec 5460 17 5484
spec 5414 1 5485
mp 658 5486 1980
= 8 1276
imp 5488 89
all 5489
imp 5490 89
imp 5491 798
imp 269 5492
spec 5493 1 1980
mp 269 5494 1980
= 143 794
imp 5496 89
all 5497
imp 5498 89
= 25 438
imp 5500 89
all 5501
imp 5502 89
imp 4743 123
imp 5503 5504
spec 140 1 1980
spec 139 127 5506
spec 5505 438 5507
mp 1432 5508 1980
mp 5499 5509 1980
mp 4911 5495 5510
intro 5511
intro 5512
gen 5513
mp 1435 5487 5514
= 4766 142
imp 5516 89
all 5517
imp 5518 89
imp 4786 123
imp 4102 5520
spec 139 794 5506
spec 5521 127 5522
* 572 1276
s 5524
= 7 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5
= 1328 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
= 8 1328
imp 5539 89
all 5540
imp 5541 89
imp 5538 5542
= 8 1670
imp 5544 89
all 5545
imp 5546 89
imp 1679 5547
all 5548
= 8 2516
imp 5550 89
all 5551
imp 5552 89
imp 4475 5553
all 5554
all 5555
spec 1579 794 1980
spec 5556 438 5557
spec 5549 17 5558
spec 5543 1 5559
mp 3890 5560 1980
mp 5491 5523 5561
mp 5519 5562 1980
mp 1432 5515 5563
imp 3984 5401
imp 2261 5565
all 5566
all 5567
imp 5568 89
all 5569
imp 5570 89
spec 5569 1 1980
= 5 438
imp 5573 89
= 594 1276
imp 5575 89
all 5576
imp 5577 89
= 794 4613
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 4612 5583
imp 5584 89
= 142 4613
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 4612 5590
imp 5591 89
imp 5585 5592
imp 5578 5593
= 438 3954
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 3952 5599
imp 5600 89
imp 5439 5601
imp 2515 5602
all 5603
spec 5604 5 1980
spec 5594 1 5605
mp 1631 5606 1980
* 277 2516
s 5608
= 7 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 5
= 2610 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 5585
imp 5578 5623
imp 4008 5439
imp 2515 5625
all 5626
spec 5627 5 1980
spec 5624 1 5628
mp 1631 5629 1980
mp 3961 5630 1980
mp 5098 5607 5631
intro 5632
= 25 794
imp 5634 89
all 5635
imp 5636 89
spec 4104 438 4105
spec 4111 438 4112
mp 1275 5639 1980
mp 5637 5638 5640
mp 5574 5641 1980
mp 1631 5633 5642
mp 4973 1980 5643
intro 5644
* 6 1328
s 5646
= 184 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 17
= 142 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
subst 340 5 438 1980 2478
* 1271 1670
s 5662
= 7 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 5
= 2516 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
* 2257 1328
s 5677
= 7 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 5
= 142 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
= 573 5663
imp 5692 89
all 5693
imp 5694 89
+ 5668 142
= 2516 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
* 2257 2516
s 5704
= 3292 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 438
= 2610 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
= 7 5705
imp 5719 89
all 5720
imp 5721 89
+ 5710 5
= 2610 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5722 5728
imp 5729 89
= 142 1
imp 5730 5731
imp 5718 5732
* 2570 2610
s 5734
= 184 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 17
= 2680 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
= 7 5735
imp 5749 89
all 5750
imp 5751 89
+ 5740 5
= 2680 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
imp 5760 119
imp 5748 5761
all 5762
* 277 2680
s 5764
= 184 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 17
= 3198 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
= 7 5765
imp 5779 89
all 5780
imp 5781 89
+ 5770 5
= 3198 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5782 5788
imp 5789 89
imp 5790 119
imp 5778 5791
all 5792
all 5793
= 4059 1130
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 1128 5799
imp 5800 89
= 4059 1142
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 1141 5806
imp 5807 89
imp 5808 119
imp 5801 5809
all 5810
all 5811
all 5812
spec 1155 1670 1980
spec 5813 1328 5814
spec 5794 438 5815
spec 5763 127 5816
spec 5733 1 5817
mp 5703 5818 1980
mp 5676 5819 1980
subst 5691 127 1 5820 1980
intro 5821
* 6 2516
s 5823
= 184 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 17
= 2610 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
= 1 794
refl 438
law 5839
subst 5838 438 5 5661 5840
subst 5837 5 438 5841 1980
mp 5676 5822 5842
subst 5660 438 5 5661 5843
mp 4973 1980 5844
intro 5845
mp 5574 5645 5846
intro 5847
dne 5848
intro 5849
intro 5850
gen 5851
gen 5852
mp 5338 5572 5853
intro 5854
intro 5855
mp 5360 1980 1980
intro 5857
intro 5858
mp 5362 1980 5859
intro 5860
dne 5861
mp 5360 5856 5862
intro 5863
mp 5356 1980 1980
intro 5865
intro 5866
mp 5362 1980 5867
intro 5868
dne 5869
mp 5356 5864 5870
intro 5871
mp 5363 5872 1980
mp 5571 1980 5873
intro 5874
gen 5875
mp 5365 5564 5876
intro 5877
dne 5878
mp 5341 1980 5879
intro 5880
gen 5881
mp 5317 5334 5882
intro 5883
dne 5884
mp 5315 1980 5885
intro 5886
gen 5887
mp 5220 5308 5888
intro 5889
dne 5890
intro 5891
= 25 183
imp 5893 89
all 5894
imp 5895 89
imp 201 123
imp 5896 5897
spec 139 208 5506
spec 5898 17 5899
spec 117 1 1980
mp 117 5900 5901
mp 299 5902 1980
mp 1398 5892 5903
intro 5904
intro 5905
gen 5906
mp 5244 5307 5907
mp 5223 5231 5908
intro 5909
intro 5910
intro 5911
gen 5912
gen 5913
gen 5914
gen 5915
mp 1613 5214 5916
intro 5917
mp 1105 1980 1980
intro 5919
intro 5920
mp 1107 1980 5921
intro 5922
dne 5923
+ 5 1100
= 5925 142
spec 5501 1100 1980
* 5 1124
+ 17 5928
= 5929 1
= 1 438
refl 142
law 5932
subst 5931 142 1101 1980 5933
= 25 42
spec 15 5 1980
spec 5935 1100 5936
subst 5930 1101 142 5934 5937
mp 5926 5927 5938
intro 5939
mp 5503 1980 5940
intro 5941
gen 5942
mp 1104 5924 5943
intro 5944
dne 5945
intro 5946
gen 5947
gen 5948
gen 5949
gen 5950
mp 1580 5918 5951
intro 5952
* 6 438
s 5954
* 5955 1
* 5343 17
s 5957
= 5956 5958
imp 5959 89
all 5960
imp 5961 89
imp 540 5962
all 5963
imp 5964 89
all 5965
imp 219 512
imp 269 5967
all 5968
* 6 794
s 5970
* 5971 1
* 3877 17
s 5973
= 5972 5974
imp 5975 89
all 5976
imp 5977 89
imp 299 5978
all 5979
imp 5980 89
all 5981
imp 5982 89
imp 5969 5983
imp 658 5984
spec 1488 17 1980
spec 5985 5 5986
mp 320 5987 1980
mp 1525 5988 1980
= 594 5343
imp 5990 89
all 5991
imp 5992 89
+ 5348 127
= 5 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 1646 4973
imp 1631 6002
all 6003
all 6004
imp 6005 89
imp 6001 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
* 1124 5
s 6012
* 1123 438
+ 6014 17
* 6013 6015
+ 438 6016
= 6017 1130
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 1128 6022
imp 6023 89
* 5374 127
s 6025
* 5373 1276
+ 6027 142
* 6026 6028
+ 1276 6029
= 6030 1544
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 1542 6035
imp 6036 89
imp 1551 6037
imp 1536 6038
all 6039
all 6040
imp 6041 89
imp 6024 6042
imp 6043 89
s 1109
* 1094 142
+ 6046 5
* 6045 6047
+ 142 6048
spec 6009 6049 1980
= 25 1123
imp 6051 89
all 6052
imp 6053 89
imp 136 4110
spec 190 5 1980
spec 6055 1094 6056
= 143 1123
imp 6058 89
all 6059
imp 6060 89
= 25 142
imp 6062 89
all 6063
imp 6064 89
= 128 438
imp 6066 89
all 6067
imp 6068 89
imp 4743 136
imp 6069 6070
= 143 17
imp 6072 89
all 6073
imp 6074 89
imp 123 1584
imp 6075 6076
all 6077
spec 140 5 1980
spec 6078 127 6079
spec 6071 1094 6080
mp 6065 6081 1980
+ 3756 1
= 6083 1123
imp 6084 89
all 6085
imp 6086 89
= 143 3756
imp 6088 89
all 6089
imp 6090 89
* 51 438
= 4739 6092
imp 6093 89
all 6094
imp 6095 89
+ 6092 1
= 6097 5
imp 6098 89
all 6099
imp 6100 89
imp 6101 4743
imp 6096 6102
= 4751 17
imp 6104 89
all 6105
imp 6106 89
imp 123 4755
imp 6107 6108
all 6109
spec 140 127 1980
spec 6110 3733 6111
spec 6103 1094 6112
= 127 3733
imp 5731 4743
spec 125 127 1980
spec 6115 3733 6116
= 1 3756
spec 56 127 1980
refl 3733
law 6120
subst 6118 3733 127 6119 6121
mp 6114 6117 6122
mp 6091 6113 6123
= 143 142
imp 6125 89
all 6126
imp 6127 89
= 265 277
imp 6129 89
all 6130
imp 6131 89
= 265 572
imp 6133 89
all 6134
imp 6135 89
= 6097 579
imp 6137 89
all 6138
imp 6139 89
imp 4743 6140
imp 6136 6141
= 265 574
imp 6143 89
all 6144
imp 6145 89
+ 3771 1
= 6147 1348
imp 6148 89
all 6149
imp 6150 89
imp 123 6151
imp 6146 6152
all 6153
= 6147 163
imp 6155 89
all 6156
imp 6157 89
imp 123 6158
imp 320 6159
all 6160
all 6161
spec 172 51 1980
spec 6162 183 6163
spec 6154 127 6164
spec 6142 127 6165
spec 275 17 1980
mp 6132 6166 6167
spec 107 127 1980
mp 6128 6168 6169
mp 6087 6124 6170
mp 6061 6082 6171
mp 6054 6057 6172
mp 1128 1980 6173
* 1 6047
+ 6175 142
* 6176 1095
+ 6177 5
= 6049 6178
spec 6019 6176 1980
s 1503
* 6181 6015
+ 438 6182
* 1 6015
+ 6184 438
* 6185 1124
+ 6186 17
= 6183 6187
* 5343 1
s 6189
* 5342 794
+ 6191 5
* 6190 6192
+ 794 6193
* 1 6192
+ 6195 794
* 6196 5343
+ 6197 5
= 6194 6198
all 6199
* 5374 1
s 6201
* 5373 17
+ 6203 5
* 6202 6204
+ 17 6205
* 1 6204
+ 6207 17
* 6208 5374
+ 6209 5
= 6206 6210
all 6211
all 6212
spec 1501 1094 1980
spec 6213 142 6214
spec 6200 5 6215
spec 6188 1 6216
mp 6179 6180 6217
intro 6218
mp 6021 6174 6219
intro 6220
mp 6024 1980 6221
* 1538 1
= 6223 6029
imp 6224 89
all 6225
imp 6226 89
* 4450 1
= 6228 5
imp 6229 89
all 6230
imp 6231 89
+ 1328 5
= 6233 4487
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 4486 6238
imp 6239 89
imp 6232 6240
imp 4494 6241
+ 6191 127
* 5958 6243
= 184 4496
imp 6245 89
all 6246
imp 6247 89
+ 4501 17
= 1670 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
* 4496 1
= 6257 5
imp 6258 89
all 6259
imp 6260 89
+ 1670 5
= 6262 6249
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6248 6267
imp 6268 89
imp 6261 6269
imp 6256 6270
all 6271
= 184 5106
imp 6273 89
all 6274
imp 6275 89
+ 5111 17
= 2516 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
* 5106 1
= 6285 5
imp 6286 89
all 6287
imp 6288 89
+ 2516 5
= 6290 6277
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6276 6295
imp 6296 89
imp 6289 6297
imp 6284 6298
all 6299
all 6300
= 2610 1130
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 1128 6306
imp 6307 89
+ 2610 5
= 6309 1130
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 1128 6314
imp 6315 89
imp 1507 6316
imp 6308 6317
all 6318
all 6319
all 6320
spec 1521 794 1980
spec 6321 438 6322
spec 6301 5 6323
spec 6272 1 6324
spec 6242 6244 6325
mp 1551 6326 1980
= 6223 6026
imp 6328 89
all 6329
imp 6330 89
* 1271 1276
s 6332
* 6333 142
s 6334
= 6228 6335
imp 6336 89
all 6337
imp 6338 89
* 6335 5
= 6228 6340
imp 6341 89
all 6342
imp 6343 89
imp 6339 6344
= 6257 17
imp 6346 89
all 6347
imp 6348 89
= 6257 69
imp 6350 89
all 6351
imp 6352 89
imp 6349 6353
all 6354
spec 778 5955 1980
spec 6355 5958 6356
spec 6345 6243 6357
= 7 794
imp 6359 89
all 6360
imp 6361 89
* 6 1276
s 6363
* 6364 1
= 6365 6335
imp 6366 89
all 6367
imp 6368 89
imp 6362 6369
spec 6370 5 1980
mp 1536 6371 1980
mp 6331 6358 6372
mp 6227 6327 6373
intro 6374
intro 6375
gen 6376
gen 6377
mp 6041 6222 6378
intro 6379
mp 6044 6050 6380
intro 6381
mp 6011 1980 6382
intro 6383
gen 6384
mp 5966 5989 6385
intro 6386
dne 6387
intro 6388
intro 6389
intro 6390
gen 6391
gen 6392
gen 6393
gen 6394
mp 1575 5953 6395
intro 6396
mp 1128 1980 1980
intro 6398
intro 6399
mp 1136 1980 6400
intro 6401
dne 6402
mp 1128 1980 6403
mp 1134 1980 1980
intro 6405
intro 6406
mp 1136 1980 6407
intro 6408
dne 6409
+ 794 17
= 6411 5994
imp 6412 89
all 6413
imp 6414 89
= 6189 17
imp 6416 89
all 6417
+ 1276 127
+ 5379 142
= 6419 6420
imp 6421 89
all 6422
imp 6423 89
* 8 5343
+ 6425 127
= 6411 6426
spec 6422 8 1980
* 18 5374
+ 6429 142
= 5027 6430
* 5 5343
+ 6432 127
= 1 1276
refl 794
law 6435
subst 6434 794 6433 1980 6436
* 17 5374
+ 6438 142
+ 6439 1
= 6440 6430
* 5374 5
= 1 6442
refl 6189
law 6444
subst 6443 6189 17 1980 6445
subst 315 17 6189 6446 3008
+ 6439 6442
= 6448 1
* 142 438
* 1 6450
* 5 6450
+ 1228 127
+ 6452 6453
+ 5 6454
+ 2563 6455
+ 6451 6456
+ 1 6457
= 1 6430
= 6430 1
+ 6452 1228
+ 5 6461
+ 2563 6462
+ 6451 6463
+ 1 6464
+ 6465 127
* 17 3012
* 17 794
+ 6467 6468
+ 17 6469
+ 1178 6470
+ 3013 6471
+ 5 6472
+ 6473 142
= 6474 1
+ 6464 127
+ 1 6476
+ 6472 142
+ 5 6478
= 6479 8
= 6478 1
+ 6463 127
+ 6451 6482
+ 6471 142
+ 3013 6484
+ 3013 1
= 6485 6486
= 6484 1
+ 6462 127
+ 2563 6489
+ 6470 142
+ 1178 6491
+ 1178 1
= 6492 6493
= 6491 1
+ 6461 127
+ 5 6496
+ 6469 142
+ 17 6498
= 6499 25
+ 6469 1
+ 6468 1
+ 6467 6502
= 6501 6503
* 127 3049
+ 6505 5
+ 6506 1
+ 6505 8
= 6507 6508
all 6509
spec 23 6452 1980
spec 6510 1228 6511
spec 6504 127 6512
refl 6497
law 6514
subst 6500 6496 6454 6513 6515
+ 6470 1
+ 17 6501
= 6517 6518
+ 127 8
= 174 6520
all 6521
spec 23 5 1980
spec 6522 6461 6523
spec 6519 127 6524
subst 6495 6497 6455 6516 6525
refl 6490
law 6527
subst 6494 6489 6455 6526 6528
+ 6471 1
+ 1178 6517
= 6530 6531
+ 3004 5
+ 6533 1
+ 3004 8
= 6534 6535
all 6536
spec 23 2563 1980
spec 6537 6462 6538
spec 6532 127 6539
subst 6488 6490 6456 6529 6540
refl 6483
law 6542
subst 6487 6482 6456 6541 6543
+ 6472 1
+ 3013 6530
= 6545 6546
* 17 3049
+ 6548 5
+ 6549 1
+ 6548 8
= 6550 6551
all 6552
spec 23 6451 1980
spec 6553 6463 6554
spec 6547 127 6555
subst 6481 6483 6457 6544 6556
refl 6477
law 6558
subst 6480 6476 6457 6557 6559
+ 6473 1
+ 5 6545
= 6561 6562
spec 23 1 1980
spec 22 6464 6564
spec 6563 127 6565
subst 6475 6477 6458 6560 6566
+ 1 142
= 6430 6568
= 6429 1
+ 6450 438
+ 51 6571
* 13 6572
+ 5 17
+ 3012 794
+ 51 6575
* 6574 6576
= 6577 1
+ 6451 2563
+ 1 6579
+ 6580 6462
+ 3013 1178
+ 5 6582
+ 6583 6470
= 6584 1
+ 6579 6462
+ 1 6586
+ 6582 6470
+ 5 6588
= 6589 8
+ 6582 1
+ 3013 6493
= 6591 6592
spec 6553 2563 6554
spec 6593 6462 6594
refl 6587
law 6596
subst 6590 6586 6464 6595 6597
+ 6583 1
+ 5 6591
= 6599 6600
spec 22 6579 6564
spec 6601 6462 6602
subst 6585 6587 6465 6598 6603
* 1 6572
* 5 6572
+ 6605 6606
* 5 6576
* 17 6576
+ 6608 6609
= 6610 1
+ 6580 6606
+ 6583 6609
= 6613 6599
= 6609 1
* 5 6571
+ 1847 6616
* 17 51
* 17 6575
+ 6618 6619
= 6620 1
+ 5 6616
+ 17 6619
= 6623 25
+ 3012 1
* 17 6625
+ 6467 70
= 6626 6627
* 127 8
+ 163 321
= 6629 6630
all 6631
spec 74 5 1980
spec 6632 6450 6633
spec 6628 438 6634
refl 6622
law 6636
subst 6624 6616 6461 6635 6637
+ 1 6619
= 6620 6639
spec 53 5 1980
refl 6617
law 6642
subst 6640 1847 5 6641 6643
subst 6621 6622 6462 6638 6644
* 17 265
+ 6618 70
= 6646 6647
spec 6632 51 6633
spec 6648 6571 6649
subst 6615 6617 6462 6645 6650
refl 6612
law 6652
subst 6614 6606 6462 6651 6653
+ 1 6609
= 6610 6655
= 6608 1
* 1 6571
+ 52 6658
* 5 6575
+ 1847 6660
= 6661 1
+ 1 6658
+ 5 6660
= 6664 8
* 5 6625
+ 3013 59
= 6666 6667
spec 74 1 1980
spec 73 6450 6669
spec 6668 438 6670
refl 6663
law 6672
subst 6665 6658 6579 6671 6673
+ 1 6660
= 6661 6675
spec 53 1 1980
refl 6659
law 6678
subst 6676 52 1 6677 6679
subst 6662 6663 6580 6674 6680
* 5 265
+ 1847 59
= 6682 6683
spec 73 51 6669
spec 6684 6571 6685
subst 6657 6659 6580 6681 6686
refl 6607
law 6688
subst 6656 6605 6580 6687 6689
subst 6611 6612 6581 6654 6690
* 6574 1
+ 59 70
= 6692 6693
spec 80 1 1980
spec 79 5 6695
spec 6694 6572 6696
subst 6578 6607 6581 6691 6697
subst 6578 6581 6465 6604 6698
* 13 5343
* 6574 5374
= 6701 6692
= 5374 1
+ 6571 51
+ 6575 51
= 6705 1
+ 51 438
+ 6450 6707
+ 3012 265
+ 51 6625
= 6709 6710
+ 3049 8
+ 3049 1
+ 5 6713
= 6712 6714
all 6715
spec 34 6450 1980
spec 6716 51 6717
spec 6711 438 6718
+ 438 51
+ 6450 6720
+ 794 51
+ 3012 6722
= 6723 6625
+ 1 794
= 4751 6725
spec 15 438 1980
spec 6726 51 6727
refl 6721
law 6729
subst 6724 6720 6707 6728 6730
+ 6575 1
+ 3012 4751
= 6732 6733
+ 3049 5
+ 6735 1
= 6736 6712
all 6737
spec 23 6450 1980
spec 6738 438 6739
spec 6734 51 6740
subst 6706 6721 6708 6731 6741
subst 6706 6708 6572 6719 6742
s 6571
= 1 6705
+ 6571 0
s 6746
+ 6575 0
s 6748
= 6749 208
add0 6571
law 6751
refl 6747
law 6753
subst 6750 6746 6571 6752 6754
addS 6571 0
law 6756
subst 6706 6747 6744 6755 6757
refl 6704
law 6759
subst 6745 6704 6744 6758 6760
= 5374 208
= 5373 1
+ 51 142
* 6764 438
* 6707 794
= 6766 1
+ 438 6450
spec 6726 6450 6727
+ 6092 6450
* 51 794
+ 6771 3012
+ 1 3012
= 6772 6773
spec 56 438 1980
refl 6770
law 6776
subst 6774 6092 438 6775 6777
* 6707 1
+ 55 441
= 6779 6780
+ 51 5
* 6782 1
+ 55 59
= 6783 6784
all 6785
spec 80 51 1980
spec 6786 142 6787
spec 6781 438 6788
subst 6767 6770 6768 6778 6789
subst 6767 6768 6571 6769 6790
= 5373 2657
= 574 1
+ 142 51
+ 1 438
= 4739 6795
spec 15 142 1980
spec 6796 51 6797
= 1 6720
= 6720 1
+ 142 0
s 6801
+ 438 0
s 6803
= 6804 208
add0 142
law 6806
refl 6802
law 6808
subst 6805 6801 142 6807 6809
addS 142 0
law 6811
subst 6800 6802 572 6810 6812
refl 6794
law 6814
subst 6799 6794 572 6813 6815
subst 6793 6794 6764 6798 6816
refl 5342
law 6818
subst 6792 572 6764 6817 6819
subst 6763 6765 6571 6791 6820
refl 5343
law 6822
subst 6762 5342 6571 6821 6823
subst 6703 6744 6704 6761 6824
subst 6703 6704 6572 6743 6825
refl 6700
law 6827
subst 6702 5343 6572 6826 6828
= 6429 5379
spec 5935 1 5936
refl 6425
law 6832
subst 6830 8 13 6831 6833
subst 6570 6700 6573 6829 6834
subst 6570 6573 6465 6699 6835
refl 6426
law 6837
subst 6569 6425 6465 6836 6838
subst 6460 6466 6458 6567 6839
subst 6459 6426 6458 6840 6838
+ 6455 6580
+ 6468 142
+ 6467 6843
+ 17 6844
+ 6845 6583
= 6846 1
+ 2563 6454
+ 6451 6848
+ 1 6849
+ 5 6850
+ 1178 6844
+ 3013 6852
+ 5 6853
+ 17 6854
= 6855 1
+ 5 6849
+ 1 6857
+ 17 6853
+ 5 6859
= 6860 8
= 6859 1
+ 5 6848
+ 6451 6863
+ 17 6852
+ 3013 6865
= 6866 6486
+ 17 6493
+ 1178 25
= 6868 6869
+ 5 128
= 6520 6871
all 6872
spec 34 5 1980
spec 6873 2563 6874
spec 6870 6454 6875
refl 6864
law 6877
subst 6867 6863 6456 6876 6878
+ 17 6486
+ 3013 25
= 6880 6881
spec 6873 6451 6874
spec 6882 6848 6883
subst 6862 6864 6457 6879 6884
refl 6858
law 6886
subst 6861 6857 6457 6885 6887
spec 6873 1 6874
spec 32 6849 6889
subst 6856 6858 6458 6888 6890
+ 6454 6580
+ 5 6892
+ 6844 6583
+ 17 6894
= 6895 25
= 6894 1
+ 2563 6453
+ 6451 6898
+ 1 6899
+ 6452 6900
+ 1178 6843
+ 3013 6902
+ 5 6903
+ 6467 6904
= 6905 1
+ 6452 6899
+ 1 6907
+ 6467 6903
+ 5 6909
= 6910 8
= 6909 1
+ 6452 6898
+ 6451 6913
+ 6467 6902
+ 3013 6915
= 6916 6486
+ 6467 6493
+ 6467 1
+ 1178 6919
= 6918 6920
+ 6505 1
+ 5 6922
= 6508 6923
all 6924
spec 34 6452 1980
spec 6925 2563 6926
spec 6921 6453 6927
refl 6914
law 6929
subst 6917 6913 6848 6928 6930
+ 6467 6486
+ 3013 6919
= 6932 6933
spec 6925 6451 6926
spec 6934 6898 6935
subst 6912 6914 6849 6931 6936
refl 6908
law 6938
subst 6911 6907 6849 6937 6939
+ 6467 8
+ 5 6919
= 6941 6942
spec 6925 1 6926
spec 6943 6899 6944
subst 6906 6908 6850 6940 6945
+ 6453 6580
+ 6452 6947
+ 6843 6583
+ 6467 6949
= 6950 6919
= 6949 1
+ 2563 127
+ 6451 6953
+ 1 6954
+ 1228 6955
+ 1178 142
+ 3013 6957
+ 5 6958
+ 6468 6959
= 6960 1
+ 1228 6954
+ 1 6962
+ 6468 6958
+ 5 6964
= 6965 8
= 6964 1
+ 1228 6953
+ 6451 6968
+ 6468 6957
+ 3013 6970
= 6971 6486
+ 6468 6493
+ 1178 6502
= 6973 6974
* 127 1276
+ 6976 8
+ 6976 1
+ 5 6978
= 6977 6979
all 6980
spec 34 1228 1980
spec 6981 2563 6982
spec 6975 127 6983
refl 6969
law 6985
subst 6972 6968 6898 6984 6986
+ 6468 6486
+ 3013 6502
= 6988 6989
spec 6981 6451 6982
spec 6990 6953 6991
subst 6967 6969 6899 6987 6992
refl 6963
law 6994
subst 6966 6962 6899 6993 6995
+ 6468 8
+ 5 6502
= 6997 6998
spec 6981 1 6982
spec 6999 6954 7000
subst 6961 6963 6900 6996 7001
+ 127 6580
+ 1228 7003
+ 142 6583
+ 6468 7005
= 7006 6502
= 7005 1
+ 127 6579
+ 1 7009
+ 142 6582
+ 5 7011
= 7012 8
= 7011 1
+ 127 2563
+ 6451 7015
+ 142 1178
+ 3013 7017
= 7018 6486
= 143 6568
spec 15 127 1980
spec 7020 2563 7021
refl 7016
law 7023
subst 7019 7015 6953 7022 7024
+ 142 6486
+ 3013 143
= 7026 7027
+ 438 8
+ 5 4739
= 7029 7030
all 7031
spec 34 127 1980
spec 7032 6451 7033
spec 7028 2563 7034
subst 7014 7016 6954 7025 7035
refl 7010
law 7037
subst 7013 7009 6954 7036 7038
+ 142 8
+ 5 143
= 7040 7041
spec 7032 1 7033
spec 7042 6579 7043
subst 7008 7010 6955 7039 7044
refl 7004
law 7046
subst 7007 7003 6955 7045 7047
+ 6843 1
+ 6468 143
= 7049 7050
+ 6976 5
+ 7052 1
= 7053 6977
all 7054
spec 23 1228 1980
spec 7055 127 7056
spec 7051 6580 7057
subst 6952 7004 6956 7048 7058
subst 6952 6956 6900 7002 7059
refl 6948
law 7061
subst 6951 6947 6900 7060 7062
+ 6844 1
+ 6467 7049
= 7064 7065
spec 6510 6453 6511
spec 7066 6580 7067
subst 6897 6948 6901 7063 7068
subst 6897 6901 6850 6946 7069
refl 6893
law 7071
subst 6896 6892 6850 7070 7072
+ 6845 1
+ 17 7064
= 7074 7075
spec 6522 6454 6523
spec 7076 6580 7077
subst 6847 6893 6851 7073 7078
subst 6847 6851 6458 6891 7079
+ 6455 6189
+ 6845 6442
= 7082 7074
= 6442 1
* 6572 1
* 6576 5
= 7086 1
* 6571 1
+ 55 7088
* 6575 5
+ 1159 7090
= 7091 1
+ 1 7088
+ 5 7090
= 7094 8
= 7090 1
* 6450 1
+ 7097 441
* 3012 5
* 794 5
+ 7099 7100
= 7101 1
+ 6451 441
+ 3013 7100
= 7104 6486
= 3089 2657
spec 66 438 1980
spec 7106 1 7107
refl 7103
law 7109
subst 7105 441 2563 7108 7110
+ 1 7100
= 7101 7112
= 7099 1
* 142 2563
* 438 1178
= 7116 1
* 1 142
* 7118 438
* 1228 1
* 5 441
= 7120 7121
spec 85 142 3022
spec 7122 438 7123
* 474 438
* 439 794
= 7126 2657
= 441 2563
spec 66 142 1980
spec 7128 1 7129
refl 7125
law 7131
subst 7127 474 7118 7130 7132
= 1 7126
* 439 1
* 438 59
= 7135 7136
* 7100 1
* 794 59
= 7138 7139
all 7140
spec 86 142 1980
spec 7141 1 7142
spec 7137 438 7143
subst 7134 7125 7115 7144 7132
subst 7117 7125 7119 7133 7145
subst 7117 7119 6451 7124 7146
* 142 441
* 438 7100
= 7149 441
refl 7148
law 7151
subst 7150 441 2563 7108 7152
* 3012 1
* 438 3089
= 7154 7155
spec 7141 438 7142
spec 7156 1 7157
subst 7114 7148 7115 7153 7158
subst 7114 7115 6451 7147 7159
refl 7098
law 7161
subst 7113 7097 6451 7160 7162
subst 7102 7103 6579 7111 7163
* 6575 1
+ 7154 3089
= 7165 7166
* 6735 1
* 3049 1
+ 7169 59
= 7168 7170
all 7171
spec 80 6450 1980
spec 7172 438 7173
spec 7167 1 7174
subst 7096 7098 6579 7164 7175
refl 7093
law 7177
subst 7095 7088 6579 7176 7178
+ 1 7090
= 7091 7180
refl 7089
law 7182
subst 7181 55 1 2096 7183
subst 7092 7093 6580 7179 7184
* 6576 1
+ 55 7165
= 7186 7187
spec 6786 6571 6787
spec 7188 1 7189
subst 7087 7089 6580 7185 7190
= 6442 64
subst 7192 5343 6572 6826 6445
subst 7084 7085 6580 7191 7193
refl 7081
law 7195
subst 7083 6189 6580 7194 7196
+ 1 6442
= 6448 7198
= 6439 1
= 6439 6568
= 6438 1
= 6438 70
refl 6432
law 7204
subst 7203 5343 6572 6826 7205
subst 7202 6606 6462 6651 7206
refl 6433
law 7208
subst 7201 6432 6462 7207 7209
subst 7200 6489 6455 6526 7210
+ 6433 6189
refl 7212
law 7213
subst 7199 6433 6455 7211 7214
subst 6449 7081 6842 7197 7215
subst 6449 6842 6458 7080 7216
subst 6449 6458 6426 6841 7217
subst 6441 6189 17 6447 7218
subst 6431 6433 794 6437 7219
mp 6427 6428 7220
intro 7221
mp 6424 1980 7222
intro 7223
gen 7224
mp 6418 1980 7225
intro 7226
dne 7227
mp 6415 1980 7228
intro 7229
gen 7230
mp 1133 6410 7231
intro 7232
dne 7233
mp 1512 6404 7234
intro 7235
intro 7236
intro 7237
gen 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 1522 6397 7243
intro 7244
* 1614 600
+ 127 7246
= 7247 1
* 5 127
* 1 7249
* 1 818
* 127 127
* 17 7252
* 1 7253
+ 17 818
+ 5 7255
+ 7254 7256
+ 7251 7257
+ 7250 7258
+ 64 7259
* 5 600
+ 7261 127
* 7262 572
+ 7263 17
= 1 7264
= 7264 1
+ 7254 7255
+ 7251 7267
+ 7250 7268
+ 64 7269
+ 7270 5
* 5 813
* 5 2097
* 142 142
* 127 7274
* 5 7275
+ 127 2097
+ 7276 7277
+ 7273 7278
+ 7272 7279
+ 3018 7280
+ 7281 17
= 7282 1
+ 7269 5
+ 64 7284
+ 7280 17
+ 3018 7286
+ 3018 1
= 7287 7288
= 7286 1
+ 7268 5
+ 7250 7291
+ 7279 17
+ 7272 7293
+ 7272 1
= 7294 7295
= 7293 1
+ 7267 5
+ 7251 7298
+ 7278 17
+ 7273 7300
+ 7273 1
= 7301 7302
= 7300 1
+ 7255 5
+ 7254 7305
+ 7277 17
+ 7276 7307
+ 7276 1
= 7308 7309
= 7307 1
+ 5 818
+ 17 7312
+ 127 25
+ 17 128
= 7314 7315
all 7042
spec 34 17 1980
spec 7317 5 7318
spec 7316 818 7319
+ 818 5
+ 17 7321
+ 2097 17
+ 127 7323
= 7324 128
+ 2097 1
+ 1 2097
= 7326 7327
spec 15 818 1980
spec 7328 5 7329
refl 7322
law 7331
subst 7325 7321 7312 7330 7332
+ 7277 1
+ 127 7326
= 7334 7335
+ 4829 1
= 7337 7040
all 7338
spec 23 17 1980
spec 7339 818 7340
spec 7336 5 7341
subst 7311 7322 7313 7333 7342
subst 7311 7313 7256 7320 7343
refl 7306
law 7345
subst 7310 7305 7256 7344 7346
+ 7278 1
+ 7276 7334
= 7348 7349
* 438 438
* 142 7351
* 17 7352
+ 7353 5
+ 7354 1
+ 7353 8
= 7355 7356
all 7357
spec 23 7254 1980
spec 7358 7255 7359
spec 7350 5 7360
subst 7304 7306 7257 7347 7361
refl 7299
law 7363
subst 7303 7298 7257 7362 7364
+ 7279 1
+ 7273 7348
= 7366 7367
* 17 6450
+ 7369 5
+ 7370 1
+ 7369 8
= 7371 7372
all 7373
spec 23 7251 1980
spec 7374 7267 7375
spec 7368 5 7376
subst 7297 7299 7258 7365 7377
refl 7292
law 7379
subst 7296 7291 7258 7378 7380
+ 7280 1
+ 7272 7366
= 7382 7383
* 17 1720
+ 7385 5
+ 7386 1
+ 7385 8
= 7387 7388
all 7389
spec 23 7250 1980
spec 7390 7268 7391
spec 7384 5 7392
subst 7290 7292 7259 7381 7393
refl 7285
law 7395
subst 7289 7284 7259 7394 7396
+ 7281 1
+ 3018 7382
= 7398 7399
+ 7321 1
+ 818 8
= 7401 7402
all 7403
spec 23 64 1980
spec 7404 7269 7405
spec 7400 5 7406
subst 7283 7285 7260 7397 7407
= 7264 42
= 7263 1
+ 7251 17
+ 64 7411
+ 51 127
* 7412 7413
+ 7273 127
+ 3018 7415
* 7416 6764
= 7417 1
+ 64 7250
+ 7419 7268
+ 3018 7272
+ 7421 1
+ 3018 7295
= 7422 7423
spec 7404 7250 7405
spec 7424 7268 7425
* 64 7413
* 7411 7413
+ 7427 7428
* 3018 6764
* 7415 6764
+ 7430 7431
= 7432 1
+ 7419 7428
+ 7421 7431
= 7435 7422
= 7431 1
+ 7251 7254
+ 7438 7255
+ 7273 7276
+ 7440 1
+ 7273 7309
= 7441 7442
spec 7374 7254 7375
spec 7443 7255 7444
* 7251 7413
* 17 7413
+ 7446 7447
* 7273 6764
* 127 6764
+ 7449 7450
= 7451 1
+ 7438 7447
+ 7440 7450
= 7454 7441
= 7450 1
+ 6618 818
+ 2218 2097
= 7458 7327
spec 53 17 1980
refl 7457
law 7461
subst 7459 6618 17 7460 7462
* 127 265
+ 2218 321
= 7464 7465
* 142 8
+ 472 474
= 7467 7468
all 7469
spec 74 17 1980
spec 7470 51 7471
spec 7466 127 7472
subst 7456 7457 7255 7463 7473
refl 7453
law 7475
subst 7455 7447 7255 7474 7476
+ 1 7450
= 7451 7478
= 7449 1
* 7251 51
* 7251 127
+ 7481 7482
* 7273 51
* 7273 142
+ 7484 7485
= 7486 1
+ 7251 7482
+ 7273 7485
= 7489 7302
= 7485 1
* 818 127
* 1 7492
* 2097 142
* 5 7494
= 7495 59
* 2097 1
* 127 474
= 7497 7498
* 472 1
* 142 59
= 7500 7501
all 7502
spec 86 17 1980
spec 7503 127 7504
spec 7499 127 7505
refl 7493
law 7507
subst 7496 7492 7253 7506 7508
* 7273 1
* 5 7497
= 7510 7511
spec 85 818 3022
spec 7512 127 7513
subst 7491 7493 7254 7509 7514
refl 7488
law 7516
subst 7490 7482 7254 7515 7517
+ 1 7485
= 7486 7519
spec 53 7251 1980
refl 7483
law 7522
subst 7520 7481 7251 7521 7523
subst 7487 7488 7438 7518 7524
* 7273 265
+ 7484 7510
= 7526 7527
* 7369 8
* 7369 5
* 7369 1
+ 7530 7531
= 7529 7532
all 7533
spec 74 7251 1980
spec 7534 51 7535
spec 7528 127 7536
subst 7480 7483 7438 7525 7537
refl 7448
law 7539
subst 7479 7446 7438 7538 7540
subst 7452 7453 7439 7477 7541
* 7415 1
+ 7510 321
= 7543 7544
* 7370 1
+ 7531 59
= 7546 7547
all 7548
spec 80 7251 1980
spec 7549 17 7550
spec 7545 7413 7551
subst 7437 7448 7439 7542 7552
subst 7437 7439 7268 7445 7553
refl 7434
law 7555
subst 7436 7428 7268 7554 7556
+ 1 7431
= 7432 7558
= 7430 1
* 64 51
* 64 127
+ 7561 7562
* 3018 51
* 3018 142
+ 7564 7565
= 7566 1
+ 64 7562
+ 3018 7565
= 7569 7288
spec 3021 127 3023
refl 7568
law 7572
subst 7570 7562 7250 7571 7573
+ 1 7565
= 7566 7575
spec 53 64 1980
refl 7563
law 7578
subst 7576 7561 64 7577 7579
subst 7567 7568 7419 7574 7580
* 3018 265
+ 7564 3019
= 7582 7583
* 818 8
* 818 5
* 818 1
+ 7586 7587
= 7585 7588
all 7589
spec 74 64 1980
spec 7590 51 7591
spec 7584 127 7592
subst 7560 7563 7419 7581 7593
refl 7429
law 7595
subst 7559 7427 7419 7594 7596
subst 7433 7434 7420 7557 7597
* 7416 1
+ 3019 7543
= 7599 7600
* 7321 1
+ 7587 59
= 7602 7603
all 7604
spec 80 64 1980
spec 7605 7411 7606
spec 7601 7413 7607
subst 7418 7429 7420 7598 7608
subst 7418 7420 7270 7426 7609
* 7412 277
* 7416 572
= 7612 7599
= 572 1
+ 127 51
spec 7020 51 7021
= 1 6794
= 6794 1
+ 127 0
s 7619
= 6802 208
add0 127
law 7622
refl 7620
law 7624
subst 7621 7619 127 7623 7625
addS 127 0
law 7627
subst 7618 7620 277 7626 7628
refl 7615
law 7630
subst 7617 7615 277 7629 7631
subst 7614 7615 7413 7616 7632
refl 7611
law 7634
subst 7613 277 7413 7633 7635
* 1 572
= 7263 7637
= 7262 1
+ 64 7251
+ 7640 17
+ 3018 7273
+ 7642 1
+ 3018 7302
= 7643 7644
spec 7404 7251 7405
spec 7645 17 7646
= 7262 5027
= 7261 1
* 1 7312
* 5 25
+ 3018 59
= 7651 7652
spec 73 5 6669
spec 7653 818 7654
= 7261 59
= 600 1
= 600 42
= 474 7118
spec 66 127 1980
spec 7659 17 7660
refl 1491
law 7662
subst 7658 541 818 7661 7663
subst 7657 7321 7312 7330 7664
refl 1494
law 7666
subst 7656 1491 7312 7665 7667
subst 7649 7650 7640 7655 7668
refl 1495
law 7670
subst 7648 1494 7640 7669 7671
subst 7639 7641 7412 7647 7672
refl 1496
law 7674
subst 7638 1495 7412 7673 7675
subst 7410 7611 7414 7636 7676
subst 7410 7414 7270 7610 7677
refl 1497
law 7679
subst 7409 1496 7270 7678 7680
subst 7266 7271 7260 7408 7681
subst 7265 1497 7260 7682 7680
+ 7254 7312
+ 7251 7684
+ 7250 7685
+ 64 7686
+ 17 7687
+ 17 2097
+ 7276 7689
+ 7273 7690
+ 7272 7691
+ 3018 7692
+ 127 7693
= 7694 1
+ 17 7686
+ 64 7696
+ 127 7692
+ 3018 7698
= 7699 7288
= 7698 1
+ 17 7685
+ 7250 7702
+ 127 7691
+ 7272 7704
= 7705 7295
= 7704 1
+ 17 7684
+ 7251 7708
+ 127 7690
+ 7273 7710
= 7711 7302
= 7710 1
+ 7254 7313
+ 127 7689
+ 7276 7715
= 7716 7309
refl 7714
law 7718
subst 7717 7313 7256 7320 7719
+ 127 7309
+ 7276 128
= 7721 7722
spec 7317 7254 7318
spec 7723 7312 7724
subst 7713 7714 7257 7720 7725
refl 7709
law 7727
subst 7712 7708 7257 7726 7728
+ 127 7302
+ 7273 128
= 7730 7731
spec 7317 7251 7318
spec 7732 7684 7733
subst 7707 7709 7258 7729 7734
refl 7703
law 7736
subst 7706 7702 7258 7735 7737
+ 127 7295
+ 7272 128
= 7739 7740
spec 7317 7250 7318
spec 7741 7685 7742
subst 7701 7703 7259 7738 7743
refl 7697
law 7745
subst 7700 7696 7259 7744 7746
+ 127 7288
+ 3018 128
= 7748 7749
spec 7317 64 7318
spec 7750 7686 7751
subst 7695 7697 7260 7747 7752
= 7247 128
= 7246 1
+ 1 1375
+ 51 7756
* 7757 7312
* 5 142
+ 5 7759
+ 51 7760
* 7761 7689
= 7762 1
+ 7250 7438
+ 64 7764
+ 7312 7765
+ 7272 7440
+ 3018 7767
+ 7689 7768
= 7769 1
+ 7254 818
+ 7251 7771
+ 7250 7772
+ 64 7773
+ 5 7774
+ 7276 2097
+ 7273 7776
+ 7272 7777
+ 3018 7778
+ 17 7779
= 7780 1
+ 5 7773
+ 64 7782
+ 17 7778
+ 3018 7784
= 7785 7288
= 7784 1
+ 5 7772
+ 7250 7788
+ 17 7777
+ 7272 7790
= 7791 7295
= 7790 1
+ 5 7771
+ 7251 7794
+ 17 7776
+ 7273 7796
= 7797 7302
+ 17 7309
+ 7276 25
= 7799 7800
spec 6873 7254 6874
spec 7801 818 7802
refl 7795
law 7804
subst 7798 7794 7684 7803 7805
+ 17 7302
+ 7273 25
= 7807 7808
spec 6873 7251 6874
spec 7809 7771 7810
subst 7793 7795 7685 7806 7811
refl 7789
law 7813
subst 7792 7788 7685 7812 7814
+ 17 7295
+ 7272 25
= 7816 7817
spec 6873 7250 6874
spec 7818 7772 7819
subst 7787 7789 7686 7815 7820
refl 7783
law 7822
subst 7786 7782 7686 7821 7823
+ 17 7288
+ 3018 25
= 7825 7826
spec 6873 64 6874
spec 7827 7773 7828
subst 7781 7783 7687 7824 7829
+ 818 7765
+ 5 7831
+ 2097 7768
+ 17 7833
= 7834 25
= 7833 1
+ 818 7764
+ 64 7837
+ 2097 7767
+ 3018 7839
= 7840 7288
= 7839 1
+ 818 7438
+ 7250 7843
+ 2097 7440
+ 7272 7845
= 7846 7295
= 7845 1
+ 818 7254
+ 7251 7849
+ 2097 7276
+ 7273 7851
= 7852 7302
spec 7328 7254 7329
refl 7850
law 7855
subst 7853 7849 7771 7854 7856
+ 2097 7302
+ 7273 7326
= 7858 7859
+ 6450 8
+ 6450 1
+ 5 7862
= 7861 7863
all 7864
spec 34 818 1980
spec 7865 7251 7866
spec 7860 7254 7867
subst 7848 7850 7772 7857 7868
refl 7844
law 7870
subst 7847 7843 7772 7869 7871
+ 2097 7295
+ 7272 7326
= 7873 7874
spec 7865 7250 7866
spec 7875 7438 7876
subst 7842 7844 7773 7872 7877
refl 7838
law 7879
subst 7841 7837 7773 7878 7880
+ 2097 7288
+ 3018 7326
= 7882 7883
spec 7865 64 7866
spec 7884 7764 7885
subst 7836 7838 7774 7881 7886
refl 7832
law 7888
subst 7835 7831 7774 7887 7889
+ 7689 1
+ 17 7326
= 7891 7892
spec 6522 818 6523
spec 7893 7765 7894
subst 7770 7832 7775 7890 7895
subst 7770 7775 7687 7830 7896
* 51 7312
* 7756 7312
+ 7898 7899
* 51 7689
* 7760 7689
+ 7901 7902
= 7903 1
+ 7312 7899
+ 7689 7902
= 7906 7891
= 7902 1
+ 7250 7254
+ 7640 7909
+ 7272 7276
+ 7642 7911
= 7912 1
+ 7251 7909
+ 64 7914
+ 7273 7911
+ 3018 7916
= 7917 7288
+ 7273 7295
+ 7272 7302
= 7919 7920
+ 7369 1
+ 5 7922
= 7372 7923
all 7924
spec 34 7251 1980
spec 7925 7250 7926
spec 7921 7254 7927
refl 7915
law 7929
subst 7918 7914 7764 7928 7930
spec 7645 7909 7646
subst 7913 7915 7765 7931 7932
* 1375 7312
+ 7650 7934
* 5 7689
* 7759 7689
+ 7936 7937
= 7938 1
+ 7640 7934
+ 7642 7937
= 7941 7643
= 7937 1
* 1375 5
* 1375 818
+ 7944 7945
* 7759 17
* 7759 2097
+ 7947 7948
= 7949 1
+ 7250 7945
+ 7272 7948
= 7952 7295
= 7948 1
* 127 818
* 1 7955
* 142 2097
* 5 7957
= 7958 59
= 7957 1
* 541 127
* 599 142
= 7962 7118
refl 7961
law 7964
subst 7963 541 818 7661 7965
= 1 7962
* 599 1
* 142 321
= 7968 7969
all 7137
spec 86 127 1980
spec 7971 17 7972
spec 7970 127 7973
subst 7967 7961 7955 7974 7965
subst 7960 7961 7492 7966 7975
subst 7960 7492 7253 7506 7976
refl 7956
law 7978
subst 7959 7955 7253 7977 7979
* 7759 1
* 5 474
= 7981 7982
spec 85 127 3022
spec 7983 818 7984
subst 7954 7956 7254 7980 7985
refl 7951
law 7987
subst 7953 7945 7254 7986 7988
+ 1 7948
= 7949 7990
= 7947 1
* 1 163
* 5 161
= 7994 59
spec 7659 5 7660
refl 7993
law 7997
subst 7995 163 7249 7996 7998
spec 7983 5 7984
subst 7992 7993 7250 7999 8000
refl 7946
law 8002
subst 7991 7944 7250 8001 8003
subst 7950 7951 7909 7989 8004
* 7759 25
+ 7947 7981
= 8006 8007
* 808 8
* 808 5
* 808 1
+ 8010 8011
= 8009 8012
all 8013
spec 74 1375 1980
spec 8014 5 8015
spec 8008 818 8016
subst 7943 7946 7909 8005 8017
refl 7940
law 8019
subst 7942 7934 7909 8018 8020
+ 1 7937
= 7938 8022
refl 7935
law 8024
subst 8023 7650 7640 7655 8025
subst 7939 7940 7910 8021 8026
* 7760 1
+ 59 7981
= 8028 8029
spec 79 1375 6695
spec 8030 7312 8031
subst 7908 7935 7910 8027 8032
subst 7908 7910 7765 7933 8033
refl 7905
law 8035
subst 7907 7899 7765 8034 8036
+ 1 7902
= 7903 8038
= 7901 1
* 51 818
+ 1159 8041
* 51 2097
+ 3771 8043
= 8044 1
+ 5 8041
+ 17 8043
= 8047 25
spec 56 818 1980
refl 8046
law 8050
subst 8048 8041 818 8049 8051
+ 1 8043
= 8044 8053
spec 56 5 1980
refl 8042
law 8056
subst 8054 1159 5 8055 8057
subst 8045 8046 7312 8052 8058
* 51 25
+ 3771 55
= 8060 8061
* 51 8
+ 1159 55
= 8063 8064
all 8065
spec 74 51 1980
spec 8066 5 8067
spec 8062 818 8068
subst 8040 8042 7312 8059 8069
refl 7900
law 8071
subst 8039 7898 7312 8070 8072
subst 7904 7905 7766 8037 8073
* 7761 1
+ 55 8028
= 8075 8076
spec 6786 7756 6787
spec 8077 7312 8078
subst 7763 7900 7766 8074 8079
subst 7763 7766 7687 7897 8080
* 7757 1491
* 7761 600
= 8083 8075
refl 8082
law 8085
subst 8084 1491 7312 7665 8086
* 1 600
= 7246 8088
= 1614 1
+ 7756 51
+ 7760 51
= 8092 1
+ 51 1375
+ 1 8094
+ 5 265
+ 51 8
= 8096 8097
spec 34 1 1980
spec 33 51 8099
spec 8098 1375 8100
+ 1375 51
+ 1 8102
+ 7759 51
+ 5 8104
= 8105 8
+ 7759 1
+ 1 7759
= 8107 8108
spec 15 1375 1980
spec 8109 51 8110
refl 8103
law 8112
subst 8106 8102 8094 8111 8113
+ 7760 1
+ 5 8107
= 8115 8116
spec 22 1375 6564
spec 8117 51 8118
subst 8093 8103 8095 8114 8119
subst 8093 8095 7757 8101 8120
s 7756
= 1 8092
+ 7756 0
s 8124
+ 7760 0
s 8126
= 8127 208
add0 7756
law 8129
refl 8125
law 8131
subst 8128 8124 7756 8130 8132
addS 7756 0
law 8134
subst 8093 8125 8122 8133 8135
refl 8091
law 8137
subst 8123 8091 8122 8136 8138
= 1614 208
= 579 1
* 7413 1
* 6764 5
= 8143 1
+ 55 321
+ 1159 472
= 8146 1
+ 1 321
+ 5 472
= 8149 8
spec 7659 1 7660
refl 8148
law 8152
subst 8150 321 1375 8151 8153
+ 1 472
= 8146 8155
refl 8145
law 8157
subst 8156 55 1 2096 8158
subst 8147 8148 7756 8154 8159
* 6764 1
+ 55 474
= 8161 8162
spec 6786 127 6787
spec 8163 1 8164
subst 8144 8145 7756 8160 8165
= 579 64
refl 282
law 8168
subst 8167 277 7413 7633 8169
subst 8141 8142 7756 8166 8170
refl 1490
law 8172
subst 8140 282 7756 8171 8173
subst 8090 8122 8091 8139 8174
subst 8090 8091 7757 8121 8175
refl 1492
law 8177
subst 8089 1490 7757 8176 8178
subst 7755 8082 7758 8087 8179
subst 7755 7758 7687 8081 8180
refl 1493
law 8182
subst 7754 1492 7687 8181 8183
subst 7248 7688 7260 7753 8184
subst 7248 7260 1497 7683 8185
gen 8186
gen 8187
gen 8188
gen 8189
mp 1502 7245 8190
intro 8191
imp 299 5962
all 8193
imp 8194 89
all 8195
imp 8196 89
imp 219 8197
all 8198
spec 8198 1 1980
spec 107 1 1980
mp 107 8200 8201
intro 8202
imp 281 5962
all 8204
imp 8205 89
all 8206
imp 8207 89
imp 349 8208
imp 8198 8209
all 8210
imp 840 1480
all 8212
imp 8213 89
all 8214
imp 8215 89
imp 112 8216
ind 8198
* 6 127
s 8219
* 8220 1
* 1095 0
s 8222
= 8221 8223
imp 8224 89
all 8225
imp 8226 89
imp 840 8227
all 8228
spec 8214 0 1980
spec 196 1 1980
imp 112 201
imp 1177 8232
= 594 17
imp 8234 89
all 8235
imp 8236 89
imp 123 3862
imp 8237 8238
all 8239
spec 140 208 1980
spec 8240 0 8241
spec 8233 1 8242
mp 840 8243 1980
mp 112 8244 2052
mp 195 8231 8245
intro 8246
dne 8247
intro 8248
gen 8249
mp 8229 8230 8250
intro 8251
intro 8252
mp 8217 8218 8253
spec 5898 5 5899
mp 117 8255 5901
mp 349 8256 1980
mp 219 1980 8257
= 7 572
imp 8259 89
all 8260
imp 8261 89
* 5374 17
s 8263
= 5972 8264
imp 8265 89
all 8266
imp 8267 89
imp 8262 8268
all 8269
imp 8270 89
all 8271
imp 8272 89
* 1440 5
= 8274 6190
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
= 128 127
imp 8281 89
all 8282
imp 8283 89
* 1538 5
= 8285 6202
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 540 8292
imp 6128 8293
imp 5372 8294
imp 5369 8295
imp 4911 5422
imp 269 8297
all 8298
* 1633 5
s 6228
= 8300 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 349 8308
imp 5503 8309
imp 8299 8310
imp 5418 8311
all 8312
= 265 1276
imp 8314 89
all 8315
imp 8316 89
= 59 1328
imp 8318 89
all 8319
imp 8320 89
imp 1432 8321
imp 269 8322
all 8323
* 1665 5
* 4595 1
s 8326
= 8325 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 349 8334
imp 692 8335
imp 8324 8336
imp 8317 8337
all 8338
all 8339
spec 1456 127 1980
spec 8340 17 8341
spec 8313 17 8342
spec 8296 5 8343
mp 658 8344 1980
mp 1435 8345 1980
spec 107 17 1980
mp 8284 8346 8347
mp 1687 8348 1980
= 7 574
imp 8350 89
all 8351
imp 8352 89
* 6333 17
s 8354
= 6365 8355
imp 8356 89
all 8357
imp 8358 89
imp 8353 8359
all 8360
imp 8361 89
all 8362
imp 8363 89
= 7 1271
imp 8365 89
all 8366
imp 8367 89
* 5647 1
* 5678 17
s 8370
= 8369 8371
imp 8372 89
all 8373
imp 8374 89
imp 8368 8375
all 8376
imp 8377 89
all 8378
imp 8379 89
* 142 8355
+ 8381 17
* 6333 8382
s 8383
= 6365 8384
imp 8385 89
all 8386
imp 8387 89
imp 8353 8388
all 8389
* 17 6190
+ 8391 1
spec 8378 8392 1980
* 1665 1
= 8394 5
imp 8395 89
all 8396
imp 8397 89
s 6442
* 6026 8399
* 127 8399
+ 8401 5
* 5374 8402
s 8403
= 1 8384
* 6333 1
s 8406
* 142 8407
+ 8408 1
* 6333 8409
s 8410
* 6335 8407
= 8411 8412
* 5678 1
s 8414
* 5 8415
+ 8416 1
* 5678 8417
s 8418
* 5678 5
s 8420
* 8421 8415
= 8419 8422
all 8423
spec 1467 5374 1980
spec 8424 127 8425
spec 8413 5 8426
refl 8404
law 8428
subst 8405 8404 8400 8427 8429
imp 3000 89
* 6335 8355
= 6365 8432
imp 8433 89
all 8434
imp 8435 89
* 5678 438
s 8437
= 8394 8438
imp 8439 89
all 8440
imp 8441 89
* 8438 5
= 8394 8443
imp 8444 89
all 8445
imp 8446 89
imp 8442 8447
= 6285 17
imp 8449 89
all 8450
imp 8451 89
= 6285 69
imp 8453 89
all 8454
imp 8455 89
imp 8452 8456
all 8457
* 208 794
s 8459
spec 778 8460 1980
spec 8458 6026 8461
spec 8448 8399 8462
= 8369 8438
imp 8464 89
all 8465
imp 8466 89
imp 6362 8467
spec 8468 1 1980
spec 225 1 1980
spec 224 142 8470
spec 368 1 1980
spec 367 142 8472
mp 8353 8473 1980
mp 4747 8471 8474
mp 8431 8475 1980
mp 608 8469 8476
mp 6369 8463 8477
mp 8436 1980 8478
intro 8479
* 5678 127
s 8481
* 8438 8482
= 8369 8483
imp 8484 89
all 8485
imp 8486 89
subst 2481 1 142 1980 2498
* 1271 1328
s 8489
* 8490 1
= 8491 5
imp 8492 89
all 8493
imp 8494 89
* 8399 6026
= 1 8432
* 6335 1
* 1 6335
= 8498 8499
spec 66 6026 1980
spec 8500 8399 8501
refl 8400
law 8503
subst 8497 8400 8496 8502 8504
* 4565 1
= 8506 8355
imp 8507 89
all 8508
imp 8509 89
= 8491 8482
imp 8511 89
all 8512
imp 8513 89
* 8482 5
= 8491 8515
imp 8516 89
all 8517
imp 8518 89
imp 8514 8519
* 2257 1670
s 8521
* 8522 1
= 8523 17
imp 8524 89
all 8525
imp 8526 89
= 8523 69
imp 8528 89
all 8529
imp 8530 89
imp 8527 8531
all 8532
spec 778 4536 1980
spec 8533 8399 8534
spec 8520 6026 8535
* 4536 17
= 8537 8399
spec 8508 17 1980
mp 8538 8539 1980
intro 8540
mp 8510 8536 8541
subst 8495 8496 8400 8505 8542
subst 8487 142 1 8488 8543
mp 8436 1980 8544
intro 8545
mp 8431 8480 8546
intro 8547
dne 8548
subst 8398 8400 8404 8430 8549
intro 8550
gen 8551
mp 8390 8393 8552
intro 8553
mp 8380 1980 8554
intro 8555
gen 8556
mp 8277 1980 8557
intro 8558
dne 8559
mp 8364 1980 8560
intro 8561
gen 8562
mp 8280 8349 8563
intro 8564
dne 8565
mp 8273 1980 8566
intro 8567
gen 8568
mp 8196 8258 8569
intro 8570
dne 8571
intro 8572
intro 8573
gen 8574
mp 8211 8254 8575
mp 8199 8203 8576
intro 8577
intro 8578
gen 8579
gen 8580
mp 1489 8192 8581
intro 8582
s 163
* 17 8584
+ 8585 5
* 127 8586
s 8587
= 8588 1
* 17 17
* 5 8590
* 1 8591
+ 3037 3018
+ 8592 8593
+ 51 8594
s 541
* 8596 8584
= 1 8597
= 8597 1
+ 51 3018
+ 51 3037
* 8600 8601
+ 51 818
+ 51 7249
* 8603 8604
= 8605 1
+ 8592 3018
+ 8601 8607
* 5 7253
+ 8609 818
+ 8604 8610
= 8611 1
+ 3037 8607
+ 51 8613
+ 7249 8610
+ 51 8615
= 8616 265
+ 8609 1
+ 7249 8618
+ 7249 1
+ 8609 8620
= 8619 8621
+ 813 8
+ 813 1
+ 5 8624
= 8623 8625
all 8626
spec 34 3037 1980
spec 8627 8592 8628
spec 8622 3018 8629
refl 8614
law 8631
subst 8617 8613 8594 8630 8632
+ 8604 1
+ 51 8620
= 8634 8635
+ 6782 1
= 8637 8097
all 8638
spec 23 51 1980
spec 8639 3037 8640
spec 8636 8607 8641
subst 8612 8614 8595 8633 8642
* 51 8601
* 3018 8601
+ 8644 8645
* 51 8604
* 818 8604
+ 8647 8648
= 8649 1
+ 8601 8645
+ 8604 8648
= 8652 8634
= 8648 1
+ 3018 8592
+ 818 1
+ 1 818
= 8656 8657
spec 15 3018 1980
spec 8658 8592 8659
* 3018 3037
+ 7564 8661
* 818 51
* 818 7249
+ 8663 8664
= 8665 1
+ 3018 8661
+ 818 8664
= 8668 8656
= 8664 1
* 1 8590
* 5 8671
* 5 7252
* 17 8673
= 8674 1
* 64 8590
spec 3021 8590 3023
* 59 8590
* 69 7252
* 1 7252
= 8679 8680
refl 8678
law 8682
subst 8681 59 64 3040 8683
= 1 8679
spec 84 8590 3066
subst 8685 8678 8672 8686 8683
subst 8675 8678 8676 8684 8687
subst 8675 8676 8592 8677 8688
* 17 3037
* 5 8690
* 127 7249
* 17 8692
= 8693 70
= 8692 1
* 3037 17
* 7249 1
* 5 321
= 8697 8698
spec 85 17 3022
spec 8699 17 8700
* 70 17
* 163 127
= 8703 1375
= 321 1375
spec 66 17 1980
spec 8705 1 8706
refl 8702
law 8708
subst 8704 70 3037 8707 8709
= 1 8703
spec 7503 1 7504
spec 3063 17 8712
subst 8711 8702 8690 8713 8709
subst 8695 8702 8696 8710 8714
subst 8695 8696 8671 8701 8715
refl 8691
law 8717
subst 8694 8690 8671 8716 8718
* 17 321
= 7587 8720
spec 3064 17 3065
spec 8721 3037 8722
subst 8670 8691 8672 8719 8723
subst 8670 8672 8592 8689 8724
refl 8667
law 8726
subst 8669 8661 8592 8725 8727
+ 1 8664
= 8665 8729
spec 53 3018 1980
refl 8662
law 8732
subst 8730 7564 3018 8731 8733
subst 8666 8667 8655 8728 8734
* 818 265
+ 8663 7587
= 8736 8737
* 2097 8
* 2097 5
+ 8740 7497
= 8739 8741
all 8742
spec 74 3018 1980
spec 8743 51 8744
spec 8738 3037 8745
subst 8654 8662 8655 8735 8746
subst 8654 8655 8607 8660 8747
refl 8651
law 8749
subst 8653 8645 8607 8748 8750
+ 1 8648
= 8649 8752
= 8647 1
* 51 3037
+ 2202 8755
* 51 7249
+ 2202 8757
= 8758 1
+ 51 8755
+ 51 8757
= 8761 265
spec 56 3037 1980
refl 8760
law 8764
subst 8762 8755 3037 8763 8765
+ 1 8757
= 8758 8767
refl 8756
law 8769
subst 8768 2202 51 2203 8770
subst 8759 8760 8601 8766 8771
* 51 265
+ 2202 55
= 8773 8774
spec 8066 51 8067
spec 8775 3037 8776
subst 8754 8756 8601 8772 8777
refl 8646
law 8779
subst 8753 8644 8601 8778 8780
subst 8650 8651 8608 8751 8781
* 8603 1
+ 55 7587
= 8783 8784
spec 6786 3018 6787
spec 8785 8601 8786
subst 8606 8646 8608 8782 8787
subst 8606 8608 8595 8643 8788
* 8600 1458
* 8603 8584
= 8791 8783
= 8584 1
+ 3037 51
+ 1 7249
= 8620 8795
spec 15 3037 1980
spec 8796 51 8797
s 3037
+ 7249 51
= 1 8800
= 8800 1
+ 3037 0
s 8803
+ 7249 0
s 8805
= 8806 208
add0 3037
law 8808
refl 8804
law 8810
subst 8807 8803 3037 8809 8811
addS 3037 0
law 8813
subst 8802 8804 8799 8812 8814
refl 8794
law 8816
subst 8801 8794 8799 8815 8817
= 8584 208
refl 1458
law 8820
subst 8819 70 3037 8707 8821
subst 8793 8799 8794 8818 8822
subst 8793 8794 8601 8798 8823
refl 8790
law 8825
subst 8792 1458 8601 8824 8826
* 1 8584
= 8597 8828
= 8596 1
+ 3018 51
spec 8658 51 8659
s 3018
+ 818 51
= 1 8834
= 8834 1
+ 3018 0
s 8837
+ 818 0
s 8839
= 8840 208
add0 3018
law 8842
refl 8838
law 8844
subst 8841 8837 3018 8843 8845
addS 3018 0
law 8847
subst 8836 8838 8833 8846 8848
refl 8831
law 8850
subst 8835 8831 8833 8849 8851
= 8596 208
spec 8705 5 8706
refl 1463
law 8855
subst 8853 69 3018 8854 8856
subst 8830 8833 8831 8852 8857
subst 8830 8831 8600 8832 8858
refl 1464
law 8860
subst 8829 1463 8600 8859 8861
subst 8599 8790 8602 8827 8862
subst 8599 8602 8595 8789 8863
subst 8598 1464 8595 8864 8861
+ 8594 51
+ 7249 818
+ 8609 8867
+ 8868 51
= 8869 1
+ 51 8593
+ 8592 8871
+ 8609 265
+ 51 8618
= 8873 8874
* 17 7275
+ 8876 8
+ 8876 1
+ 5 8878
= 8877 8879
all 8880
spec 34 8592 1980
spec 8881 51 8882
spec 8875 8593 8883
+ 8593 51
+ 8592 8885
+ 8867 51
+ 8609 8887
= 8888 8618
= 8887 1
+ 3037 8600
+ 7249 265
= 8892 8635
spec 8627 51 8628
spec 8893 3018 8894
+ 3037 8831
+ 7249 8834
= 8897 8620
refl 8896
law 8899
subst 8898 8831 8600 8832 8900
+ 8867 1
+ 7249 8656
= 8902 8903
+ 813 5
+ 8905 1
= 8906 8623
all 8907
spec 23 3037 1980
spec 8908 3018 8909
spec 8904 51 8910
subst 8890 8896 8891 8901 8911
subst 8890 8891 8871 8895 8912
refl 8886
law 8914
subst 8889 8885 8871 8913 8915
+ 8868 1
+ 8609 8902
= 8917 8918
+ 8876 5
+ 8920 1
= 8921 8877
all 8922
spec 23 8592 1980
spec 8923 8593 8924
spec 8919 51 8925
subst 8870 8886 8872 8916 8926
subst 8870 8872 8595 8884 8927
s 8594
= 1 8869
+ 8594 0
s 8931
+ 8868 0
s 8933
= 8934 208
add0 8594
law 8936
refl 8932
law 8938
subst 8935 8931 8594 8937 8939
addS 8594 0
law 8941
subst 8870 8932 8929 8940 8942
refl 8866
law 8944
subst 8930 8866 8929 8943 8945
= 8588 208
= 8587 1
* 1 3018
+ 8949 5
+ 1 8950
* 17 8951
* 5 818
+ 8953 17
+ 5 8954
* 127 8955
= 8956 1
* 17 8950
+ 70 8958
* 127 8954
+ 163 8960
= 8961 1
+ 3037 8958
+ 7249 8960
= 8964 8620
= 8960 1
* 17 8949
+ 8967 69
* 127 8953
+ 8969 541
= 8970 1
+ 8592 69
+ 8609 541
= 8973 8618
refl 8972
law 8975
subst 8974 69 3018 8854 8976
+ 1 541
= 8970 8978
= 8969 1
* 17 3018
* 1 8981
* 5 7955
= 8983 59
= 7955 1
* 3018 17
spec 8721 17 8722
* 69 17
= 7961 1375
refl 8988
law 8990
subst 8989 69 3018 8854 8991
= 1 7961
* 127 70
= 707 8994
spec 7503 5 7504
spec 8995 17 8996
subst 8993 8988 8981 8997 8991
subst 8985 8988 8986 8992 8998
subst 8985 8986 8591 8987 8999
refl 8982
law 9001
subst 8984 8981 8591 9000 9002
* 3037 3018
spec 8699 3018 8700
* 70 3018
* 163 818
= 9007 7251
refl 9006
law 9009
subst 9008 70 3037 8707 9010
= 1 9007
spec 3063 3018 8712
subst 9012 9006 8967 9013 9010
subst 8980 9006 9004 9011 9014
subst 8980 9004 8982 9005 9015
subst 8980 8982 8592 9003 9016
refl 8968
law 9018
subst 8979 8967 8592 9017 9019
subst 8971 8972 8607 8977 9020
+ 8953 1
* 127 9022
+ 8969 321
= 9023 9024
spec 7470 8949 7471
spec 9025 5 9026
subst 8966 8968 8607 9021 9027
refl 8963
law 9029
subst 8965 8958 8607 9028 9030
+ 1 8960
= 8961 9032
refl 8959
law 9034
subst 9033 70 3037 8707 9035
subst 8962 8963 8613 9031 9036
spec 7470 1 7471
spec 6631 8950 9038
subst 8957 8959 8613 9037 9039
subst 8957 8613 8594 8630 9040
= 8587 321
= 8586 1
+ 8950 1
+ 8954 5
= 9045 1
+ 8949 13
+ 8953 8
+ 5 9022
= 9048 9049
* 17 2097
+ 9051 8
+ 9051 1
+ 5 9053
= 9052 9054
all 9055
spec 34 8949 1980
spec 9056 1 9057
spec 9050 5 9058
+ 8949 8
+ 8953 18
= 9061 9022
refl 9060
law 9063
subst 9062 8 13 6831 9064
+ 8954 1
+ 8953 25
= 9066 9067
+ 9051 5
+ 9069 1
= 9070 9052
all 9071
spec 23 8949 1980
spec 9072 5 9073
spec 9068 1 9074
subst 9046 9060 9047 9065 9075
subst 9046 9047 8951 9059 9076
= 8586 13
= 8585 1
* 5 8601
* 17 8604
= 9081 1
+ 5 8949
spec 5935 8949 5936
* 5 3037
+ 1847 9085
* 17 7249
+ 6618 9087
= 9088 1
+ 5 9085
+ 17 9087
= 9091 25
= 9087 1
* 64 17
spec 3021 17 3023
* 59 17
* 69 127
= 9097 1375
refl 9096
law 9099
subst 9098 59 64 3040 9100
= 1 9097
spec 84 17 3066
subst 9102 9096 9085 9103 9100
subst 9093 9096 9094 9101 9104
subst 9093 9094 8949 9095 9105
refl 9090
law 9107
subst 9092 9085 8949 9106 9108
+ 1 9087
= 9088 9110
refl 9086
law 9112
subst 9111 1847 5 6641 9113
subst 9089 9090 9083 9109 9114
spec 6648 3037 6649
subst 9082 9086 9083 9115 9116
subst 9082 9083 8950 9084 9117
= 8585 70
refl 1459
law 9120
subst 9119 1458 8601 8824 9121
subst 9079 9080 8950 9118 9122
refl 1460
law 9124
subst 9078 1459 8950 9123 9125
subst 9043 9044 8951 9077 9126
refl 1461
law 9128
subst 9042 1460 8951 9127 9129
subst 8948 8952 8594 9041 9130
refl 1462
law 9132
subst 8947 1461 8594 9131 9133
subst 8589 8929 8866 8946 9134
subst 8589 8866 8595 8928 9135
subst 8589 8595 1464 8865 9136
gen 9137
gen 9138
gen 9139
mp 1468 8583 9140
intro 9141
* 3877 5
* 4536 1
s 9144
= 9143 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
= 58 438
imp 9153 89
all 9154
spec 5371 208 1980
spec 275 1 1980
mp 275 9156 9157
= 128 142
imp 9159 89
all 9160
imp 9161 89
imp 1584 201
imp 662 9163
spec 8240 17 8241
spec 9164 127 9165
+ 208 5
= 9167 17
spec 297 5 1980
+ 6 17
= 9170 1
+ 51 13
+ 183 5
= 1 9173
= 9173 1
+ 51 17
+ 9176 5
= 9177 1
+ 51 18
= 9179 265
refl 8097
law 9181
subst 9180 8 13 6831 9182
+ 9176 1
+ 51 25
= 9184 9185
spec 8639 5 8640
spec 9186 1 9187
subst 9178 8097 9172 9183 9188
= 9173 13
= 183 1
+ 5 51
spec 5935 51 5936
+ 17 51
= 1 9194
= 9194 1
+ 5 0
s 9197
+ 17 0
s 9199
= 9200 208
add0 5
law 9202
refl 9198
law 9204
subst 9201 9197 5 9203 9205
addS 5 0
law 9207
subst 9196 9198 6 9206 9208
refl 9192
law 9210
subst 9195 9192 6 9209 9211
subst 9191 9192 6782 9193 9212
refl 7
law 9214
subst 9190 6 6782 9213 9215
subst 9175 8637 9172 9189 9216
subst 9174 7 9172 9217 9215
+ 265 5
spec 8639 1 8640
spec 8638 5 9220
= 9170 42
= 6 1
+ 1 51
spec 15 1 1980
spec 14 51 9225
= 1 9192
= 9192 1
+ 1 0
s 9229
= 9198 208
add0 1
law 9232
refl 9230
law 9234
subst 9231 9229 1 9233 9235
addS 1 0
law 9237
subst 9228 9230 208 9236 9238
refl 9224
law 9240
subst 9227 9224 208 9239 9241
subst 9223 9224 265 9226 9242
refl 9167
law 9244
subst 9222 208 265 9243 9245
subst 9171 9219 9172 9221 9246
subst 9171 9172 7 9218 9247
subst 9171 7 17 1980 9248
mp 9168 9169 9249
intro 9250
mp 299 9166 9251
mp 9162 9252 1980
mp 540 9158 9253
* 5525 5
s 8506
= 9255 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
* 3877 1
* 3876 3876
* 3876 9265
s 9266
= 9264 9267
imp 9268 89
all 9269
= 265 3876
imp 9271 89
all 9272
imp 9273 89
spec 1420 1436 1980
= 265 579
imp 9276 89
all 9277
imp 9278 89
imp 269 9279
imp 6136 9280
spec 1393 183 1980
spec 9281 438 9282
mp 6132 9283 6167
mp 5418 9284 1980
mp 9274 9275 9285
* 574 1328
s 9287
* 9288 5
s 8491
= 9289 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
* 572 17
* 572 5524
* 9298 9299
+ 9300 5
* 5525 9301
= 9302 9256
imp 9303 89
all 9304
imp 9305 89
* 277 3876
* 1866 9307
+ 9308 1
spec 9295 9309 1980
* 3877 9309
* 4536 9308
s 9312
= 9311 9313
spec 9304 9308 1980
= 9302 1
* 3877 9308
+ 9317 9264
* 5525 9300
+ 9319 9255
= 9320 1
+ 9317 9267
* 5524 5524
* 5524 9323
s 9324
+ 9319 9325
= 9326 1
* 1537 9308
s 9328
+ 9317 9329
* 4449 9300
s 9331
+ 9319 9332
= 9333 1
+ 3877 1537
* 9335 9308
s 9336
+ 5525 4449
* 9338 9300
s 9339
* 1 9300
s 9341
= 9340 9342
= 1 4565
= 4565 1
+ 277 183
* 9346 794
s 9347
+ 572 277
* 9349 1276
s 9350
= 9351 1
+ 3876 1537
s 9353
= 1 9338
+ 5525 1
+ 5524 1
s 9357
= 9356 9358
spec 11 3876 1980
spec 9359 1537 9360
refl 9335
law 9362
subst 9355 9335 9354 9361 9363
= 9351 208
* 9349 1
+ 582 282
= 9366 9367
+ 574 5
* 9369 1
* 574 1
+ 9371 59
= 9370 9372
all 9373
spec 80 277 1980
spec 9374 183 9375
spec 9368 794 9376
refl 9348
law 9378
subst 9365 9347 9353 9377 9379
subst 9352 9354 9335 9364 9380
s 2711
= 4565 9382
+ 277 17
s 9384
= 1 9349
addS 277 17
law 9387
refl 9346
law 9389
subst 9386 9346 9385 9388 9390
= 574 208
+ 572 127
= 1 9393
refl 9384
law 9395
subst 9394 9384 142 1980 9396
refl 572
law 9398
subst 9392 142 9384 9397 9399
subst 6793 9385 9346 9391 9400
refl 4536
law 9402
subst 9383 572 9346 9401 9403
subst 9345 9348 9335 9381 9404
subst 9344 4536 9335 9405 9403
refl 9337
law 9407
subst 9343 9335 4536 9406 9408
+ 9317 9328
s 9410
+ 9319 9331
s 9412
= 9413 208
= 1 9339
* 9338 1
* 5525 1
* 4449 1
+ 9417 9418
= 9416 9419
+ 9288 5
* 9421 1
* 9288 1
+ 9423 59
= 9422 9424
all 9425
spec 80 3877 1980
spec 9426 1537 9427
spec 9420 9308 9428
refl 9336
law 9430
subst 9415 9336 9410 9429 9431
refl 9411
law 9433
subst 9414 9410 9336 9432 9434
addS 9317 9328
law 9436
subst 9334 9411 9337 9435 9437
subst 9334 9337 9313 9409 9438
+ 9319 208
= 9326 9440
= 1 9331
= 9331 1
* 183 1866
* 794 9307
* 9444 9445
* 1276 9299
* 1 9447
= 9448 9324
* 277 9298
= 1 9450
= 9450 1
* 183 5
* 277 9453
* 277 17
* 572 9455
= 9456 582
refl 9454
law 9458
subst 9457 9453 794 1980 9459
+ 8953 7249
+ 3018 9461
+ 5 9462
= 1 9456
= 9456 1
+ 5 3018
* 7413 9466
* 6764 7255
= 9468 1
+ 9466 9461
+ 7255 1
+ 17 8656
= 9471 9472
spec 6522 3018 6523
spec 9473 9461 9474
* 51 9466
* 127 9466
+ 9476 9477
* 51 7255
* 142 7255
+ 9479 9480
= 9481 1
+ 9466 9477
+ 7255 9480
= 9484 9471
= 9480 1
+ 7249 8953
+ 1 813
= 8624 9488
spec 15 7249 1980
spec 9489 8953 9490
* 127 3018
+ 163 9492
* 142 818
+ 161 9494
= 9495 1
+ 7249 9492
+ 813 9494
= 9498 8624
= 9494 1
* 5 541
* 17 599
= 9502 70
refl 9501
law 9504
subst 9503 541 818 7661 9505
* 7249 17
* 813 1
* 17 474
= 9508 9509
spec 3064 127 3065
spec 9510 17 9511
* 163 17
* 161 127
= 9514 1375
refl 9513
law 9516
subst 9515 163 7249 7996 9517
= 1 9514
* 161 1
* 142 70
= 9520 9521
spec 7971 5 7972
spec 9522 17 9523
subst 9519 9513 9492 9524 9517
subst 9500 9513 9507 9518 9525
subst 9500 9507 9501 9512 9526
subst 9500 9501 8953 9506 9527
refl 9497
law 9529
subst 9499 9492 8953 9528 9530
+ 1 9494
= 9495 9532
refl 9493
law 9534
subst 9533 163 7249 7996 9535
subst 9496 9497 9487 9531 9536
* 142 25
+ 161 474
= 9538 9539
* 438 8
+ 439 441
= 9541 9542
all 9543
spec 74 127 1980
spec 9544 5 9545
spec 9540 3018 9546
subst 9486 9493 9487 9537 9547
subst 9486 9487 9461 9491 9548
refl 9483
law 9550
subst 9485 9477 9461 9549 9551
+ 1 9480
= 9481 9553
= 9479 1
* 51 3018
+ 1159 9556
+ 3771 8041
= 9558 1
+ 5 9556
+ 17 8041
= 9561 25
spec 56 3018 1980
refl 9560
law 9564
subst 9562 9556 3018 9563 9565
+ 1 8041
= 9558 9567
refl 9557
law 9569
subst 9568 1159 5 8055 9570
subst 9559 9560 9466 9566 9571
spec 8062 3018 8068
subst 9555 9557 9466 9572 9573
refl 9478
law 9575
subst 9554 9476 9466 9574 9576
subst 9482 9483 9470 9552 9577
spec 8163 9466 8164
subst 9469 9478 9470 9578 9579
subst 9469 9470 9463 9475 9580
* 7413 9453
* 6764 9455
= 9583 8161
= 9455 1
* 9176 5
* 7413 17
= 9587 1
+ 1159 69
+ 3771 541
= 9590 1
+ 5 69
+ 17 541
= 9593 25
refl 9592
law 9595
subst 9594 69 3018 8854 9596
= 9590 8978
refl 9589
law 9599
subst 9598 1159 5 8055 9600
subst 9591 9592 9466 9597 9601
= 8142 8145
spec 6786 17 6787
spec 9603 5 9604
subst 9588 9589 9466 9602 9605
= 9455 3037
= 277 1
spec 5028 51 5029
= 1 7615
= 7615 1
= 7620 208
add0 17
law 9613
refl 9200
law 9615
subst 9612 9199 17 9614 9616
addS 17 0
law 9618
subst 9611 9200 183 9617 9619
refl 9194
law 9621
subst 9610 9194 183 9620 9622
subst 9608 9194 9176 9609 9623
refl 9453
law 9625
subst 9607 183 9176 9624 9626
subst 9585 9586 9466 9606 9627
refl 9582
law 9629
subst 9584 9453 9466 9628 9630
* 1 9455
= 9456 9632
subst 9633 277 7413 7633 9459
subst 9465 9582 9467 9631 9634
subst 9465 9467 9463 9581 9635
subst 9464 9454 9463 9636 9459
+ 5 7249
* 9176 9638
+ 17 813
* 7413 9640
= 9641 1
+ 3018 8953
+ 9638 9643
+ 818 9051
+ 9640 9645
= 9646 1
+ 7249 9643
+ 5 9648
+ 813 9645
+ 17 9650
= 9651 25
= 9650 1
+ 3018 9487
+ 813 9051
+ 818 9655
= 9656 8656
refl 9654
law 9658
subst 9657 9487 9461 9491 9659
+ 813 8656
+ 818 8624
= 9661 9662
+ 1720 8
+ 1720 1
+ 5 9665
= 9664 9666
all 9667
spec 34 7249 1980
spec 9668 3018 9669
spec 9663 8953 9670
subst 9653 9654 9462 9660 9671
refl 9649
law 9673
subst 9652 9648 9462 9672 9674
+ 9640 1
+ 17 8624
= 9676 9677
spec 6522 7249 6523
spec 9678 9643 9679
subst 9647 9649 9463 9675 9680
* 51 9638
* 17 9638
+ 9682 9683
* 51 9640
* 127 9640
+ 9685 9686
= 9687 1
+ 9638 9683
+ 9640 9686
= 9690 9676
= 9686 1
+ 69 9087
* 127 813
+ 541 9694
= 9695 1
+ 3018 9087
+ 818 9694
= 9698 8656
= 9694 1
* 3018 127
spec 8721 127 8722
* 541 142
= 9703 7118
refl 9097
law 9705
subst 9704 69 3018 8854 9706
= 1 9703
spec 8995 127 8996
subst 9708 9097 9087 9709 9706
subst 9700 9097 9701 9707 9710
subst 9700 9701 8953 9702 9711
refl 9697
law 9713
subst 9699 9087 8953 9712 9714
+ 1 9694
= 9695 9716
refl 9693
law 9718
subst 9717 69 3018 8854 9719
subst 9696 9697 9643 9715 9720
* 127 25
+ 541 321
= 9722 9723
spec 7470 5 7471
spec 9724 7249 9725
subst 9692 9693 9643 9721 9726
refl 9689
law 9728
subst 9691 9683 9643 9727 9729
+ 1 9686
= 9687 9731
= 9685 1
+ 1159 8757
* 51 813
+ 3771 9735
= 9736 1
+ 5 8757
+ 17 9735
= 9739 25
spec 56 7249 1980
refl 9738
law 9742
subst 9740 8757 7249 9741 9743
+ 1 9735
= 9736 9745
refl 9734
law 9747
subst 9746 1159 5 8055 9748
subst 9737 9738 9638 9744 9749
spec 8062 7249 8068
subst 9733 9734 9638 9750 9751
refl 9684
law 9753
subst 9732 9682 9638 9752 9754
subst 9688 9689 9644 9730 9755
spec 9603 9638 9604
subst 9642 9684 9644 9756 9757
subst 9642 9644 9463 9681 9758
* 9176 1866
* 7413 9298
= 9761 8142
= 9298 1
* 7413 5
* 6764 17
= 9765 1
+ 1159 163
+ 3771 161
= 9768 1
+ 5 163
+ 17 161
= 9771 25
refl 9770
law 9773
subst 9772 163 7249 7996 9774
+ 1 161
= 9768 9776
refl 9767
law 9778
subst 9777 1159 5 8055 9779
subst 9769 9770 9638 9775 9780
spec 8163 5 8164
subst 9766 9767 9638 9781 9782
= 9298 3037
refl 1866
law 9785
subst 9784 277 7413 7633 9786
subst 9763 9764 9638 9783 9787
refl 9760
law 9789
subst 9762 1866 9638 9788 9790
* 1 9298
= 9450 9792
refl 9444
law 9794
subst 9793 183 9176 9624 9795
subst 9452 9760 9639 9791 9796
subst 9452 9639 9463 9759 9797
subst 9452 9463 9454 9637 9798
subst 9452 9454 3876 9460 9799
subst 9451 9444 3876 9800 9795
* 5524 1
= 9802 9324
= 1 9447
= 9447 1
* 794 277
* 9806 3876
* 1276 572
* 9808 5524
* 1 5524
= 9809 9810
spec 3029 277 3030
refl 9807
law 9813
subst 9811 9806 3876 9812 9814
= 1 9809
* 9808 1
* 1276 582
= 9817 9818
spec 3106 277 3107
spec 9819 3876 9820
subst 9816 9807 9445 9821 9814
subst 9805 9807 9265 9815 9822
refl 9445
law 9824
subst 9804 9445 9265 9823 9825
refl 9266
law 9827
subst 9803 9265 9445 9826 9828
subst 9449 3876 9444 9801 9829
* 9298 1
* 4449 9831
* 9450 3028
= 9832 9833
* 4495 59
* 1328 1
* 579 9836
= 9835 9837
all 9838
* 574 17
* 9840 59
* 1348 70
= 9841 9842
all 9843
all 9844
spec 1427 183 1980
spec 9845 794 9846
spec 9839 1866 9847
spec 9834 9307 9848
subst 9443 9446 9266 9830 9849
refl 9328
law 9851
subst 9442 9328 9266 9850 9852
refl 9322
law 9854
subst 9441 9266 9328 9853 9855
subst 9327 9330 9313 9439 9856
+ 9319 1
= 9320 9858
refl 9318
law 9860
subst 9859 9264 9267 1980 9861
subst 9321 9322 9313 9857 9862
+ 9300 1
* 5525 9864
+ 9319 9417
= 9865 9866
* 9288 8
+ 9289 9423
= 9868 9869
all 9870
spec 74 3877 1980
spec 9871 9308 9872
spec 9867 1 9873
subst 9316 9318 9313 9863 9874
mp 9314 9315 9875
intro 9876
mp 9306 9310 9877
intro 9878
mp 9297 1980 9879
intro 9880
gen 9881
mp 9270 9286 9882
intro 9883
dne 9884
mp 9263 1980 9885
intro 9886
gen 9887
mp 9155 9254 9888
intro 9889
dne 9890
mp 9152 1980 9891
intro 9892
gen 9893
mp 348 1980 9894
intro 9895
dne 9896
intro 9897
intro 9898
intro 9899
intro 9900
gen 9901
gen 9902
gen 9903
gen 9904
mp 1457 9142 9905
intro 9906
* 599 69
= 9908 1
* 127 83
* 127 69
* 142 9911
= 9912 1
* 127 3020
* 161 163
= 1 9915
spec 9522 70 9523
refl 1423
law 9918
subst 9916 1423 9914 9917 9919
= 9912 474
= 9911 1
* 17 163
= 1 9923
= 9923 1
= 9923 70
refl 3020
law 9927
subst 9926 70 3037 8707 9928
subst 9925 9085 8949 9106 9929
subst 9924 3020 8949 9930 9928
* 17 64
= 9492 1
* 1 69
= 9501 59
refl 9934
law 9936
subst 9935 69 3018 8854 9937
* 3037 5
spec 8699 5 8700
* 70 5
= 9513 3037
refl 9941
law 9943
subst 9942 70 3037 8707 9944
= 1 9513
spec 3063 5 8712
subst 9946 9941 9932 9947 9944
subst 9933 9941 9939 9945 9948
subst 9933 9939 9934 9940 9949
subst 9933 9934 8949 9938 9950
= 9911 321
refl 83
law 9953
subst 9952 59 64 3040 9954
subst 9922 9932 8949 9951 9955
subst 9922 8949 3020 9931 9956
refl 9910
law 9958
subst 9921 83 3020 9957 9959
subst 9913 9914 1423 9920 9960
spec 7970 59 7973
subst 9909 9910 1423 9961 9962
gen 9963
gen 9964
gen 9965
gen 9966
mp 1428 9907 9967
intro 9968
spec 270 1 1980
mp 269 9970 1980
* 183 1
* 17 8590
s 9973
= 9972 9974
imp 9975 89
all 9976
imp 9977 89
s 59
* 6 9979
= 9980 1415
spec 9976 9979 1980
s 64
* 208 9983
* 1 1
* 1 9985
s 9986
= 9984 9987
subst 340 5 208 1980 2478
* 6 5
s 9990
* 4123 9991
= 9992 1
+ 9985 9986
+ 9985 9994
+ 9985 9995
+ 1 9996
+ 1 9997
+ 1 9998
+ 51 9999
+ 51 10000
* 208 208
* 208 10002
s 10003
* 6 6
* 6 10005
s 10006
= 1 10007
= 10007 1
+ 10000 51
+ 1413 1414
+ 1413 10011
+ 1413 10012
+ 5 10013
+ 5 10014
+ 5 10015
+ 51 10016
+ 10017 51
= 10018 1
+ 9999 51
+ 51 10020
+ 10016 51
+ 51 10022
= 10023 265
= 10022 1
+ 51 9998
+ 1 10026
spec 8098 9998 8100
+ 9998 51
+ 1 10029
+ 10015 51
+ 5 10031
= 10032 8
= 10031 1
+ 51 9997
+ 1 10035
spec 8098 9997 8100
+ 9997 51
+ 1 10038
+ 10014 51
+ 5 10040
= 10041 8
= 10040 1
+ 51 9996
+ 1 10044
spec 8098 9996 8100
+ 9996 51
+ 1 10047
+ 10013 51
+ 5 10049
= 10050 8
= 10049 1
+ 51 9995
+ 9985 10053
+ 1413 265
+ 1413 1
+ 51 10056
= 10055 10057
+ 8590 8
+ 8590 1
+ 5 10060
= 10059 10061
all 10062
spec 34 9985 1980
spec 10063 51 10064
spec 10058 9995 10065
+ 9995 51
+ 9985 10067
+ 10012 51
+ 1413 10069
= 10070 10056
= 10069 1
+ 51 9994
+ 9985 10073
spec 10058 9994 10065
+ 9994 51
+ 9985 10076
+ 10011 51
+ 1413 10078
= 10079 10056
= 10078 1
+ 51 9986
+ 9985 10082
spec 10058 9986 10065
+ 9986 51
+ 9985 10085
+ 1414 51
+ 1413 10087
= 10088 10056
+ 1414 1
+ 1 1414
= 10090 10091
spec 15 9986 1980
spec 10092 51 10093
refl 10086
law 10095
subst 10089 10085 10082 10094 10096
+ 10011 1
+ 1413 10090
= 10098 10099
+ 8590 5
+ 10101 1
= 10102 10059
all 10103
spec 23 9985 1980
spec 10104 9986 10105
spec 10100 51 10106
subst 10081 10086 10083 10097 10107
subst 10081 10083 10073 10084 10108
refl 10077
law 10110
subst 10080 10076 10073 10109 10111
+ 10012 1
+ 1413 10098
= 10113 10114
spec 10104 9994 10105
spec 10115 51 10116
subst 10072 10077 10074 10112 10117
subst 10072 10074 10053 10075 10118
refl 10068
law 10120
subst 10071 10067 10053 10119 10121
+ 10013 1
+ 1413 10113
= 10123 10124
spec 10104 9995 10105
spec 10125 51 10126
subst 10052 10068 10054 10122 10127
subst 10052 10054 10044 10066 10128
refl 10048
law 10130
subst 10051 10047 10044 10129 10131
+ 10014 1
+ 5 10123
= 10133 10134
spec 22 9996 6564
spec 10135 51 10136
subst 10043 10048 10045 10132 10137
subst 10043 10045 10035 10046 10138
refl 10039
law 10140
subst 10042 10038 10035 10139 10141
+ 10015 1
+ 5 10133
= 10143 10144
spec 22 9997 6564
spec 10145 51 10146
subst 10034 10039 10036 10142 10147
subst 10034 10036 10026 10037 10148
refl 10030
law 10150
subst 10033 10029 10026 10149 10151
+ 10016 1
+ 5 10143
= 10153 10154
spec 22 9998 6564
spec 10155 51 10156
subst 10025 10030 10027 10152 10157
subst 10025 10027 10000 10028 10158
refl 10021
law 10160
subst 10024 10020 10000 10159 10161
+ 10017 1
+ 51 10153
= 10163 10164
spec 8639 9999 8640
spec 10165 51 10166
subst 10019 10021 10001 10162 10167
s 10000
= 1 10018
+ 10000 0
s 10171
+ 10017 0
s 10173
= 10174 208
add0 10000
law 10176
refl 10172
law 10178
subst 10175 10171 10000 10177 10179
addS 10000 0
law 10181
subst 10019 10172 10169 10180 10182
refl 10010
law 10184
subst 10170 10010 10169 10183 10185
= 10007 208
= 10006 1
+ 1 9985
+ 1 10189
+ 51 10190
* 265 10191
+ 5 1413
+ 5 10193
+ 51 10194
* 6782 10195
= 10196 1
+ 1 9995
+ 10191 10198
+ 5 10012
+ 10195 10200
= 10201 1
+ 10190 10198
+ 51 10203
+ 10194 10200
+ 51 10205
= 10206 265
= 10205 1
+ 10189 10198
+ 1 10209
+ 10193 10200
+ 5 10211
= 10212 8
= 10211 1
+ 9985 10198
+ 1 10215
+ 1413 10200
+ 5 10217
= 10218 8
+ 1413 8
+ 5 10056
= 10220 10221
spec 10063 1 10064
spec 10222 9995 10223
refl 10216
law 10225
subst 10219 10215 9997 10224 10226
+ 10193 1
= 10228 10221
spec 22 9985 6564
spec 10229 10198 10230
subst 10214 10216 9998 10227 10231
refl 10210
law 10233
subst 10213 10209 9998 10232 10234
+ 10194 1
+ 5 10228
= 10236 10237
spec 22 10189 6564
spec 10238 10198 10239
subst 10208 10210 9999 10235 10240
refl 10204
law 10242
subst 10207 10203 9999 10241 10243
+ 10195 1
+ 51 10236
= 10245 10246
spec 8639 10190 8640
spec 10247 10198 10248
subst 10202 10204 10000 10244 10249
* 51 10191
* 1 10191
+ 10251 10252
* 51 10195
* 5 10195
+ 10254 10255
= 10256 1
+ 10191 10252
+ 10195 10255
= 10259 10245
= 10255 1
* 1 10190
+ 52 10262
* 5 10194
+ 1847 10264
= 10265 1
+ 1 10262
+ 5 10264
= 10268 8
= 10264 1
* 1 10189
+ 9985 10271
* 5 10193
+ 1413 10273
= 10274 10056
* 5 8
+ 1413 59
= 10276 10277
spec 73 1 6669
spec 10278 9985 10279
refl 10272
law 10281
subst 10275 10271 9994 10280 10282
spec 10278 10189 10279
subst 10270 10272 9995 10283 10284
refl 10267
law 10286
subst 10269 10262 9995 10285 10287
+ 1 10264
= 10265 10289
refl 10263
law 10291
subst 10290 52 1 6677 10292
subst 10266 10267 10198 10288 10293
spec 6684 10190 6685
subst 10261 10263 10198 10294 10295
refl 10258
law 10297
subst 10260 10252 10198 10296 10298
+ 1 10255
= 10256 10300
= 10254 1
* 51 10190
+ 2202 10303
* 51 10194
+ 2202 10305
= 10306 1
+ 51 10303
+ 51 10305
= 10309 265
= 10305 1
* 51 10189
+ 55 10312
* 51 10193
+ 1159 10314
= 10315 1
+ 1 10312
+ 5 10314
= 10318 8
= 10314 1
* 51 9985
+ 55 10321
* 51 1413
+ 1159 10323
= 10324 1
+ 1 10321
+ 5 10323
= 10327 8
spec 56 9985 1980
refl 10326
law 10330
subst 10328 10321 9985 10329 10331
+ 1 10323
= 10324 10333
refl 10322
law 10335
subst 10334 55 1 2096 10336
subst 10325 10326 10189 10332 10337
spec 8066 1 8067
spec 8065 9985 10339
subst 10320 10322 10189 10338 10340
refl 10317
law 10342
subst 10319 10312 10189 10341 10343
+ 1 10314
= 10315 10345
refl 10313
law 10347
subst 10346 55 1 2096 10348
subst 10316 10317 10190 10344 10349
spec 8065 10189 10339
subst 10311 10313 10190 10350 10351
refl 10308
law 10353
subst 10310 10303 10190 10352 10354
+ 1 10305
= 10306 10356
refl 10304
law 10358
subst 10357 2202 51 2203 10359
subst 10307 10308 10191 10355 10360
spec 8775 10190 8776
subst 10302 10304 10191 10361 10362
refl 10253
law 10364
subst 10301 10251 10191 10363 10365
subst 10257 10258 10199 10299 10366
spec 6786 1 6787
spec 6785 10191 10368
subst 10197 10253 10199 10367 10369
subst 10197 10199 10000 10250 10370
* 265 10002
* 6782 10005
= 10373 6783
= 10005 1
* 265 265
* 6782 6782
= 10377 1
+ 265 10189
spec 8638 10189 9220
* 1 265
+ 8773 10381
* 51 6782
* 5 6782
+ 10383 10384
= 10385 1
+ 265 10381
+ 6782 10384
= 10388 8637
= 10384 1
+ 52 9985
+ 1847 1413
+ 1 1413
= 10392 10393
refl 10391
law 10395
subst 10394 52 1 6677 10396
spec 6684 1 6685
subst 10390 10391 10189 10397 10398
refl 10387
law 10400
subst 10389 10381 10189 10399 10401
+ 1 10384
= 10385 10403
= 10383 1
+ 2202 1159
= 10406 1
+ 51 55
+ 51 1159
= 10409 265
refl 10408
law 10411
subst 10410 55 1 2096 10412
+ 1 1159
= 10406 10414
refl 8774
law 10416
subst 10415 2202 51 2203 10417
subst 10407 10408 265 10413 10418
spec 8775 1 8776
subst 10405 8774 265 10419 10420
refl 10382
law 10422
subst 10404 8773 265 10421 10423
subst 10386 10387 10379 10402 10424
spec 6785 265 10368
subst 10378 10382 10379 10425 10426
subst 10378 10379 10191 10380 10427
* 265 208
* 6782 6
= 10430 6783
refl 10429
law 10432
subst 10431 208 265 9243 10433
* 1 6
= 10005 10435
refl 10002
law 10437
subst 10436 208 265 9243 10438
subst 10375 10429 10376 10434 10439
subst 10375 10376 10191 10428 10440
refl 10372
law 10442
subst 10374 10002 10191 10441 10443
* 1 10005
= 10006 10445
refl 10003
law 10447
subst 10446 208 265 9243 10448
subst 10188 10372 10192 10444 10449
subst 10188 10192 10000 10371 10450
refl 10004
law 10452
subst 10187 10003 10000 10451 10453
subst 10009 10169 10010 10186 10454
subst 10009 10010 10001 10168 10455
subst 10008 10004 10001 10456 10453
+ 51 265
+ 51 10189
* 10458 10459
+ 51 6782
+ 51 10193
* 10461 10462
= 10463 1
+ 1 10198
+ 51 10465
+ 10459 10466
+ 5 10200
+ 51 10468
+ 10462 10469
= 10470 1
+ 10189 10466
+ 51 10472
+ 10193 10469
+ 51 10474
= 10475 265
= 10474 1
+ 9985 10466
+ 1 10478
+ 1413 10469
+ 5 10480
= 10481 8
= 10480 1
+ 9985 10465
+ 51 10484
+ 1413 10468
+ 51 10486
= 10487 265
= 10486 1
spec 10222 10198 10223
subst 10489 10216 9998 10227 10490
refl 10485
law 10492
subst 10488 10484 9998 10491 10493
spec 10058 10465 10065
subst 10483 10485 10026 10494 10495
refl 10479
law 10497
subst 10482 10478 10026 10496 10498
spec 10229 10466 10230
subst 10477 10479 10027 10499 10500
subst 10477 10027 10000 10028 10501
refl 10473
law 10503
subst 10476 10472 10000 10502 10504
+ 10462 1
+ 51 10228
= 10506 10507
spec 8639 10189 8640
spec 10508 10466 10509
subst 10471 10473 10001 10505 10510
* 51 10459
* 265 10459
+ 10512 10513
* 51 10462
* 6782 10462
+ 10515 10516
= 10517 1
+ 10459 10513
+ 10462 10516
= 10520 10506
= 10516 1
+ 1 9994
+ 10459 10523
+ 5 10011
+ 10462 10525
= 10526 1
+ 10189 10523
+ 51 10528
+ 10193 10525
+ 51 10530
= 10531 265
= 10530 1
+ 9985 10523
+ 1 10534
+ 1413 10525
+ 5 10536
= 10537 8
spec 10222 9994 10223
refl 10535
law 10540
subst 10538 10534 10198 10539 10541
spec 10229 10523 10230
subst 10533 10535 10465 10542 10543
refl 10529
law 10545
subst 10532 10528 10465 10544 10546
spec 10508 10523 10509
subst 10527 10529 10466 10547 10548
* 1 10459
+ 10512 10550
* 5 10462
+ 10515 10552
= 10553 1
+ 10459 10550
+ 10462 10552
= 10556 10506
= 10552 1
+ 52 10271
+ 1847 10273
= 10560 1
+ 1 10271
+ 5 10273
= 10563 8
refl 10562
law 10565
subst 10564 10271 9994 10280 10566
+ 1 10273
= 10560 10568
refl 10559
law 10570
subst 10569 52 1 6677 10571
subst 10561 10562 10523 10567 10572
spec 6684 10189 6685
subst 10558 10559 10523 10573 10574
refl 10555
law 10576
subst 10557 10550 10523 10575 10577
+ 1 10552
= 10553 10579
= 10515 1
+ 2202 10312
+ 2202 10314
= 10583 1
+ 51 10312
+ 51 10314
= 10586 265
refl 10585
law 10588
subst 10587 10312 10189 10341 10589
= 10583 10345
refl 10582
law 10592
subst 10591 2202 51 2203 10593
subst 10584 10585 10459 10590 10594
spec 8775 10189 8776
subst 10581 10582 10459 10595 10596
refl 10551
law 10598
subst 10580 10512 10459 10597 10599
subst 10554 10555 10524 10578 10600
spec 6785 10459 10368
subst 10522 10551 10524 10601 10602
subst 10522 10524 10466 10549 10603
refl 10519
law 10605
subst 10521 10513 10466 10604 10606
+ 1 10516
= 10517 10608
refl 10514
law 10610
subst 10609 10512 10459 10597 10611
subst 10518 10519 10467 10607 10612
* 10461 1
+ 55 6783
= 10614 10615
spec 6786 265 6787
spec 10616 10459 10617
subst 10464 10514 10467 10613 10618
subst 10464 10467 10001 10511 10619
* 208 1
s 10621
* 10458 10622
* 10461 9991
= 10624 10614
= 9991 1
+ 10189 51
+ 10193 51
= 10628 1
+ 51 9985
+ 1 10630
spec 8098 9985 8100
+ 9985 51
+ 1 10633
+ 1413 51
+ 5 10635
= 10636 8
= 10056 10393
spec 15 9985 1980
spec 10638 51 10639
refl 10634
law 10641
subst 10637 10633 10630 10640 10642
spec 10229 51 10230
subst 10629 10634 10631 10643 10644
subst 10629 10631 10459 10632 10645
s 10189
= 1 10628
+ 10189 0
s 10649
+ 10193 0
s 10651
= 10652 208
add0 10189
law 10654
refl 10650
law 10656
subst 10653 10649 10189 10655 10657
addS 10189 0
law 10659
subst 10629 10650 10647 10658 10660
refl 10627
law 10662
subst 10648 10627 10647 10661 10663
= 9991 208
= 9990 1
* 265 1
* 6782 5
= 10668 1
+ 55 9985
+ 1159 1413
= 10671 10393
refl 10670
law 10673
subst 10672 55 1 2096 10674
spec 6785 1 10368
subst 10669 10670 10189 10675 10676
= 9990 64
refl 10621
law 10679
subst 10678 208 265 9243 10680
subst 10666 10667 10189 10677 10681
refl 10622
law 10683
subst 10665 10621 10189 10682 10684
subst 10626 10647 10627 10664 10685
subst 10626 10627 10459 10646 10686
refl 10623
law 10688
subst 10625 10622 10459 10687 10689
* 1 9991
= 9992 10691
s 208
= 4123 1
+ 265 51
+ 6782 51
= 10696 1
+ 51 9224
+ 51 9192
= 10699 265
refl 10698
law 10701
subst 10700 9224 265 9226 10702
spec 8638 51 9220
subst 10697 10698 10458 10703 10704
s 265
= 1 10696
+ 265 0
s 10708
+ 6782 0
s 10710
= 10711 208
add0 265
law 10713
refl 10709
law 10715
subst 10712 10708 265 10714 10716
addS 265 0
law 10718
subst 10697 10709 10706 10717 10719
refl 10695
law 10721
subst 10707 10695 10706 10720 10722
= 4123 208
refl 10693
law 10725
subst 10724 208 265 9243 10726
subst 10694 10706 10695 10723 10727
subst 10694 10695 10458 10705 10728
* 10693 10622
refl 10730
law 10731
subst 10692 10693 10458 10729 10732
subst 9993 10623 10460 10690 10733
subst 9993 10460 10001 10620 10734
subst 9993 10001 10004 10457 10735
subst 9988 208 5 9989 10736
mp 9981 9982 10737
intro 10738
mp 9978 1980 10739
intro 10740
gen 10741
mp 211 9971 10742
intro 10743
dne 10744
intro 10745
gen 10746
mp 1421 9969 10747
intro 10748
= 8 277
imp 10750 89
all 10751
imp 10752 89
imp 10753 254
imp 269 10754
all 10755
imp 10756 1402
imp 10757 89
imp 10758 89
imp 269 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 1410 10764
all 10765
imp 248 254
imp 269 10767
all 10768
imp 10769 215
imp 10770 89
imp 10771 89
imp 269 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
ind 1410
= 59 183
imp 10779 89
all 10780
imp 10781 89
imp 248 10782
imp 269 10783
all 10784
imp 117 89
imp 10785 10786
imp 10787 89
imp 10788 89
imp 275 10789
imp 10790 89
spec 10775 208 1980
mp 275 1980 9157
mp 248 2035 1980
mp 836 2028 10794
intro 10795
dne 10796
intro 10797
intro 10798
gen 10799
mp 10785 1980 10800
mp 117 10801 5901
intro 10802
mp 10788 10793 10803
intro 10804
mp 10791 10792 10805
intro 10806
mp 10777 10778 10807
= 8 572
imp 10809 89
all 10810
imp 10811 89
imp 10812 254
imp 269 10813
all 10814
imp 1584 89
imp 10815 10816
imp 10817 89
imp 10818 89
imp 269 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
* 5 183
= 265 10825
imp 10826 89
all 10827
imp 10828 89
* 17 277
= 59 10830
imp 10831 89
all 10832
imp 10833 89
imp 10753 10834
imp 269 10835
all 10836
= 128 10825
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10837 10842
imp 10843 89
imp 10844 89
imp 10829 10845
imp 10846 89
spec 10822 10435 1980
= 265 183
imp 10849 89
all 10850
imp 10851 89
spec 1393 1 1980
spec 1392 6 10853
mp 269 10854 1980
spec 275 5 1980
mp 10852 10855 10856
mp 10829 1980 10857
= 1 183
imp 10859 89
= 70 163
imp 10861 89
all 10862
imp 10863 89
imp 864 10864
spec 778 1 1980
spec 777 5 10866
spec 10865 183 10867
imp 1432 373
imp 269 10869
spec 10870 1 1980
mp 269 10871 1980
spec 367 17 8472
spec 224 183 8470
mp 10753 10874 1980
mp 10860 10875 1980
mp 281 10873 10876
mp 1398 10872 10877
mp 254 10868 10878
mp 10834 1980 10879
intro 10880
= 64 10825
spec 10832 5 1980
= 3037 10830
subst 2481 1 183 1980 2498
* 1 277
= 282 10886
spec 66 183 1980
spec 10887 5 10888
subst 10884 183 1 10885 10889
mp 10882 10883 10890
intro 10891
mp 10834 1980 10892
intro 10893
mp 10860 10881 10894
intro 10895
dne 10896
intro 10897
intro 10898
gen 10899
mp 10837 1980 10900
= 8 10825
imp 10902 89
all 10903
imp 10904 89
spec 5020 1 5021
spec 6077 10435 10906
mp 136 10907 1980
spec 721 1 1980
spec 720 6 10909
mp 10852 10910 10856
mp 10905 10908 10911
mp 10841 10901 10912
intro 10913
mp 10844 10858 10914
intro 10915
mp 10847 10848 10916
intro 10917
intro 10918
mp 136 1980 1980
intro 10920
intro 10921
mp 1403 1980 10922
intro 10923
dne 10924
mp 136 10919 10925
intro 10926
mp 1401 1980 1980
intro 10928
intro 10929
mp 1403 1980 10930
intro 10931
dne 10932
mp 1401 10927 10933
intro 10934
mp 1404 1980 1980
intro 10936
intro 10937
mp 1406 1980 10938
intro 10939
dne 10940
mp 1404 10935 10941
intro 10942
mp 1406 1980 5196
intro 10944
dne 10945
mp 269 10943 10946
intro 10947
mp 1407 10948 1980
mp 10824 1980 10949
intro 10950
gen 10951
mp 1409 1980 10952
intro 10953
dne 10954
intro 10955
gen 10956
mp 10766 10808 10957
gen 10958
mp 1412 10749 10959
intro 10960
+ 2202 1
= 10962 69
imp 10963 89
all 10964
imp 10965 89
= 265 2202
imp 10967 89
all 10968
imp 10969 89
= 10962 5
imp 10971 89
all 10972
imp 10973 89
imp 10974 269
imp 10970 10975
spec 2031 2202 2032
spec 10976 59 10977
= 51 2202
= 51 1
imp 10980 269
spec 125 51 1980
spec 10981 2202 10982
= 1 2202
refl 2202
law 10985
subst 10984 2202 51 2203 10986
mp 10979 10983 10987
mp 10970 10978 10988
= 10962 163
imp 10990 89
all 10991
imp 10992 89
imp 269 10993
imp 320 10994
= 6147 472
imp 10996 89
all 10997
imp 10998 89
imp 123 10999
imp 658 11000
all 11001
spec 6162 5 6163
spec 11002 51 11003
spec 10995 1 11004
mp 345 11005 1980
mp 269 11006 1980
mp 10966 10989 11007
intro 11008
intro 11009
gen 11010
gen 11011
mp 1394 10961 11012
intro 11013
imp 2515 1766
all 11015
all 11016
imp 11017 2551
imp 11018 89
imp 11019 89
imp 1173 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
= 17 7118
imp 11029 89
imp 11028 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
= 127 2563
imp 11036 89
imp 2784 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
s 9840
= 7 11043
imp 11044 89
all 11045
imp 11046 89
* 1 11043
+ 11048 5
= 127 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11047 11054
imp 11055 89
imp 11056 89
all 11057
imp 3703 89
all 11059
imp 11060 89
all 11061
spec 1269 5 1980
spec 11062 1 11063
spec 1267 127 11064
= 142 2657
imp 11066 89
imp 2885 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
spec 11070 1 1980
= 142 1166
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 1164 11078
imp 11079 89
= 794 1101
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 1099 11085
imp 11086 89
= 794 1758
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 1757 11092
imp 11093 89
imp 11087 11094
imp 2515 11095
all 11096
all 11097
= 184 2537
imp 11099 89
all 11100
imp 11101 89
+ 2542 17
= 142 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
imp 11110 89
imp 11098 11111
imp 11112 89
imp 11113 89
imp 11080 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
spec 2782 17 1980
= 1158 3772
imp 11121 89
all 11122
imp 11123 89
+ 3777 51
= 127 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
* 1181 142
s 11133
= 1331 11134
imp 11135 89
all 11136
imp 11137 89
* 1 11134
+ 11139 1329
= 438 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11138 11145
imp 11146 89
imp 1694 11147
imp 1327 11148
all 11149
all 11150
imp 11151 11057
imp 11152 89
imp 11153 89
imp 11132 11154
imp 11155 89
spec 11117 5 1980
mp 11132 1980 1980
= 594 2570
imp 11159 89
all 11160
imp 11161 89
* 2141 438
s 11163
= 1753 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 1751
= 794 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
imp 4534 11177
imp 11162 11178
* 1181 794
s 11180
= 2519 11181
imp 11182 89
all 11183
imp 11184 89
* 1 11181
+ 11186 2517
= 1276 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
imp 1551 11194
imp 2820 11195
all 11196
spec 11197 5 1980
spec 11179 1 11198
= 4766 2257
imp 11200 89
all 11201
imp 11202 89
imp 4786 3862
imp 5075 11204
spec 5290 794 5291
spec 11205 1271 11206
mp 1327 11207 1980
spec 117 794 1980
mp 11203 11208 11209
mp 2261 11199 11210
mp 1694 11211 1980
intro 11212
intro 11213
gen 11214
gen 11215
mp 11151 1980 11216
mp 11056 11217 1980
intro 11218
mp 11153 11158 11219
intro 11220
mp 11156 11157 11221
intro 11222
mp 11119 11120 11223
intro 11224
mp 2784 1980 11225
* 2265 17
s 11227
= 1180 11228
imp 11229 89
all 11230
imp 11231 89
* 1 11228
+ 11233 1178
= 127 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11232 11239
imp 11240 89
= 573 11228
imp 11242 89
all 11243
imp 11244 89
+ 11233 142
= 127 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
* 2578 127
s 11254
= 3292 11255
imp 11256 89
all 11257
imp 11258 89
* 1 11255
+ 11260 438
= 142 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11259 11266
imp 11267 89
= 7 11255
imp 11269 89
all 11270
imp 11271 89
+ 11260 5
= 142 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11272 11278
imp 11279 89
imp 11280 5731
imp 11268 11281
* 2824 142
s 11283
= 184 11284
imp 11285 89
all 11286
imp 11287 89
* 1 11284
+ 11289 17
= 438 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
= 7 11284
imp 11298 89
all 11299
imp 11300 89
+ 11289 5
= 438 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11301 11307
imp 11308 89
imp 11309 119
imp 11297 11310
all 11311
imp 4534 119
imp 4522 11313
all 11314
all 11315
= 1276 1130
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 1128 11321
imp 11322 89
= 1276 1142
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 1141 11328
imp 11329 89
imp 11330 119
imp 11323 11331
all 11332
all 11333
all 11334
spec 1155 17 1980
spec 11335 5 11336
spec 11316 572 11337
spec 11312 127 11338
spec 11282 2563 11339
mp 11253 11340 1980
= 3292 574
imp 11342 89
all 11343
imp 11344 89
= 5036 1271
imp 11346 89
all 11347
imp 11348 89
* 1271 127
s 11350
= 7 11351
imp 11352 89
all 11353
imp 11354 89
* 1 11351
+ 11356 5
= 142 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11355 11362
imp 11363 89
= 1279 11255
imp 11365 89
all 11366
imp 11367 89
+ 11260 1277
= 142 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
imp 11364 11376
imp 11349 11377
imp 2261 11148
all 11379
spec 11380 142 1980
spec 11378 1 11381
spec 107 572 1980
mp 11345 11382 11383
mp 11056 11384 1980
mp 11241 11341 11385
mp 11036 11226 11386
intro 11387
mp 11039 11073 11388
intro 11389
mp 11072 1980 11390
intro 11391
gen 11392
mp 11058 11065 11393
intro 11394
dne 11395
intro 11396
mp 1311 1980 1980
intro 11398
intro 11399
mp 1313 1980 11400
intro 11401
dne 11402
mp 1311 11397 11403
intro 11404
mp 1295 1980 1980
intro 11406
intro 11407
mp 1313 1980 11408
intro 11409
dne 11410
mp 1295 11405 11411
intro 11412
mp 1314 1980 1980
intro 11414
intro 11415
mp 1316 1980 11416
intro 11417
dne 11418
mp 1314 11413 11419
intro 11420
mp 1316 1980 4424
intro 11422
dne 11423
mp 1173 11421 11424
intro 11425
mp 1317 11426 1980
mp 11042 1980 11427
intro 11428
gen 11429
mp 1319 1980 11430
intro 11431
dne 11432
mp 11035 1980 11433
intro 11434
gen 11435
mp 1322 1980 11436
intro 11437
dne 11438
intro 11439
gen 11440
gen 11441
gen 11442
mp 1386 11014 11443
intro 11444
imp 1117 89
all 11446
+ 1503 5
= 11448 17
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 1141 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
* 208 5
spec 294 11459 1980
spec 11458 17 11460
imp 1149 89
all 11462
imp 11463 89
spec 11462 1 1980
= 11448 438
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 1141 11470
imp 11471 89
imp 11472 1149
* 1437 1
+ 11474 5
= 11475 794
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 3572 11480
imp 11481 89
imp 11482 3581
all 11483
= 1110 1276
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 1099 11489
imp 11490 89
= 1276 1101
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 1099 11496
imp 11497 89
imp 11491 11498
all 11499
all 11500
spec 1263 127 1980
spec 11501 17 11502
spec 11484 5 11503
spec 11473 1 11504
mp 1117 11505 1980
mp 1108 11465 11506
intro 11507
mp 11464 1980 11508
intro 11509
gen 11510
mp 11447 11461 11511
intro 11512
dne 11513
gen 11514
gen 11515
gen 11516
mp 1270 11445 11517
intro 11518
mp 1099 1980 1980
intro 11520
intro 11521
mp 1116 1980 11522
intro 11523
dne 11524
mp 1099 1980 11525
mp 1114 1980 1980
intro 11527
intro 11528
mp 1116 1980 11529
intro 11530
dne 11531
spec 1132 1 1980
= 438 1
+ 6012 17
= 11535 42
= 1503 1129
spec 66 1095 1980
spec 11537 1 11538
refl 1110
law 11540
subst 11536 1109 1100 11539 11541
= 1 11535
subst 11543 1110 142 1980 11541
subst 11534 1110 1101 11542 11544
mp 1102 11533 11545
intro 11546
mp 1134 1980 11547
intro 11548
gen 11549
mp 1113 11532 11550
intro 11551
dne 11552
mp 1105 11526 11553
intro 11554
intro 11555
gen 11556
gen 11557
gen 11558
gen 11559
mp 1264 11519 11560
intro 11561
= 51 1166
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 1164 11567
imp 11568 89
= 51 1101
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 1099 11574
imp 11575 89
s 7759
+ 11577 1
= 11578 1183
imp 11579 89
all 11580
imp 11581 89
+ 1188 7759
= 51 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11582 11588
imp 11589 89
imp 11576 11590
imp 1177 11591
all 11592
all 11593
imp 11569 89
imp 11594 11595
imp 11596 89
imp 11597 89
imp 11569 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
spec 1256 51 1980
s 2202
= 1158 11605
imp 11606 89
all 11607
imp 11608 89
* 1 11605
+ 11610 51
= 51 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11609 11616
imp 11617 89
* 183 51
s 11619
= 7 11620
imp 11621 89
all 11622
imp 11623 89
* 1 11620
+ 11625 5
= 51 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
s 7249
+ 11634 1
* 1181 51
s 11636
= 11635 11637
imp 11638 89
all 11639
imp 11640 89
* 1 11637
+ 11642 7249
= 51 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11641 11648
imp 11649 89
imp 11633 11650
imp 1177 11651
all 11652
all 11653
imp 11618 89
imp 11654 11655
imp 11656 89
imp 11657 89
imp 11618 11658
imp 11659 89
spec 11601 51 1980
+ 1157 0
= 11662 11605
spec 11607 0 1980
= 11662 1
+ 51 51
= 1 11605
= 11605 1
= 1 11666
= 11666 1
+ 51 0
s 11671
= 11672 208
add0 51
law 11674
refl 11672
law 11676
subst 11673 11671 51 11675 11677
addS 51 0
law 11679
subst 11670 11672 1157 11678 11680
refl 11666
law 11682
subst 11669 11666 1157 11681 11683
= 11605 208
refl 11605
law 11686
subst 11685 2202 51 2203 11687
subst 11668 1157 11666 11684 11688
subst 11667 11605 11666 11689 11687
+ 11666 0
add0 11666
law 11692
= 11662 9229
refl 11662
law 11695
subst 11694 1157 11666 11684 11696
subst 11665 11691 11666 11693 11697
subst 11665 11666 11605 11690 11698
mp 11663 11664 11699
intro 11700
mp 11609 1980 11701
* 0 11605
+ 11703 51
= 51 11704
spec 11613 0 1980
= 1 11704
= 11704 1
+ 0 51
spec 3 51 1980
= 11704 9224
= 11703 1
* 0 11666
spec 49 11666 1980
= 11703 48
refl 11703
law 11716
subst 11715 11605 11666 11689 11717
subst 11712 11713 0 11714 11718
refl 11704
law 11720
subst 11711 11703 0 11719 11721
subst 11708 11709 51 11710 11722
subst 11707 11704 51 11723 11721
mp 11705 11706 11724
intro 11725
mp 11615 11702 11726
intro 11727
mp 11618 1980 11728
mp 11654 1980 5303
mp 11618 11730 11728
intro 11731
mp 11657 11729 11732
intro 11733
mp 11660 11661 11734
intro 11735
mp 11603 11604 11736
intro 11737
gen 11738
mp 1259 11562 11739
intro 11740
= 5 51
= 17 51
= 573 3772
imp 11744 89
all 11745
imp 11746 89
+ 3777 142
= 127 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11747 11753
imp 11754 89
= 127 1
imp 3785 11756
imp 11755 11757
= 184 3734
imp 11759 89
all 11760
imp 11761 89
+ 3739 17
= 142 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11762 11768
imp 11769 89
= 7 3734
imp 11771 89
all 11772
imp 11773 89
+ 3739 5
= 142 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11774 11780
imp 11781 89
imp 11782 119
imp 11770 11783
all 11784
= 794 1130
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 1128 11790
imp 11791 89
= 794 1142
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 1141 11797
imp 11798 89
imp 11799 119
imp 11792 11800
all 11801
all 11802
all 11803
spec 1155 5 1980
spec 11804 1 11805
spec 1153 0 11806
spec 11785 17 11807
spec 11758 51 11808
mp 1212 11809 1980
mp 1173 11810 1980
intro 11811
mp 1212 1980 1980
intro 11813
intro 11814
mp 1214 1980 11815
intro 11816
dne 11817
mp 1212 11812 11818
intro 11819
mp 1200 1980 1980
intro 11821
intro 11822
mp 1214 1980 11823
intro 11824
dne 11825
mp 1200 11820 11826
intro 11827
mp 1215 1980 1980
intro 11829
intro 11830
mp 1217 1980 11831
intro 11832
dne 11833
mp 1215 11828 11834
intro 11835
mp 1217 1980 4424
intro 11837
dne 11838
mp 1173 11836 11839
intro 11840
mp 1218 11841 1980
mp 11743 1980 11842
intro 11843
gen 11844
mp 1220 1980 11845
intro 11846
dne 11847
mp 11742 1980 11848
intro 11849
gen 11850
mp 1223 1980 11851
intro 11852
dne 11853
intro 11854
gen 11855
gen 11856
mp 1227 11741 11857
intro 11858
+ 1503 17
= 11860 438
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 1128 11865
imp 11866 89
+ 6189 127
= 11868 794
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 5993 11873
imp 11874 89
= 7 5343
imp 11876 89
all 11877
imp 11878 89
+ 6189 5
= 11880 794
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11879 11885
imp 11886 89
imp 11887 615
imp 11875 11888
+ 6201 17
= 11890 1276
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 5378 11895
imp 11896 89
= 7 5374
imp 11898 89
all 11899
imp 11900 89
+ 6201 5
= 11902 1276
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 11901 11907
imp 11908 89
imp 11909 119
imp 11897 11910
all 11911
= 1073 1328
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 1072 11917
imp 11918 89
= 283 1328
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 281 11924
imp 11925 89
imp 11926 119
imp 11919 11927
all 11928
all 11929
spec 1092 142 1980
spec 11930 1094 11931
spec 11912 5 11932
spec 11889 1 11933
+ 5348 5
= 794 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11879 11940
imp 11941 89
imp 11942 11887
+ 6223 5
= 11944 1276
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 1542 11949
imp 11950 89
imp 1551 11951
all 11952
= 1328 1101
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 1099 11958
imp 11959 89
= 1110 1328
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 1099 11965
imp 11966 89
imp 11960 11967
all 11968
all 11969
spec 1121 142 1980
spec 11970 127 11971
spec 11953 17 11972
spec 11943 5 11973
mp 1137 11974 1980
mp 11867 11934 11975
spec 11943 1 11973
mp 1149 11977 1980
mp 11472 11976 11978
intro 11979
intro 11980
gen 11981
gen 11982
gen 11983
gen 11984
gen 11985
mp 1156 11859 11986
intro 11987
mp 1107 1980 11522
intro 11989
dne 11990
mp 1099 1980 11991
spec 11862 1 1980
= 11535 1
subst 11994 1101 142 5934 11542
mp 1111 11993 11995
intro 11996
mp 11864 1980 11997
intro 11998
gen 11999
mp 1104 5924 12000
intro 12001
dne 12002
mp 1114 11992 12003
intro 12004
intro 12005
gen 12006
gen 12007
gen 12008
gen 12009
mp 1122 11988 12010
intro 12011
imp 584 89
all 12013
= 127 17
+ 579 17
= 580 12016
= 6568 5027
= 142 127
imp 12018 12019
= 6795 13
= 438 5
imp 12021 12022
all 12023
spec 46 127 1980
spec 12024 17 12025
spec 12020 579 12026
+ 9840 142
= 12028 1
= 794 1
+ 9371 127
+ 9840 127
= 12031 12032
imp 1398 615
imp 136 12034
spec 229 5 1980
spec 12035 1 12036
= 594 574
imp 12038 89
all 12039
imp 12040 89
= 573 1271
imp 12042 89
all 12043
imp 12044 89
+ 1348 127
= 12046 794
+ 9371 142
= 12048 794
imp 12049 219
imp 12047 12050
imp 12045 12051
= 3292 2257
imp 12053 89
all 12054
imp 12055 89
+ 2536 142
= 12057 1276
* 1271 1
+ 12059 438
= 12060 1276
imp 12061 219
imp 12058 12062
imp 12056 12063
all 12064
= 5036 2570
imp 12066 89
all 12067
imp 12068 89
+ 2630 438
= 12070 1328
* 2257 1
+ 12072 17
= 12073 1328
imp 12074 219
imp 12071 12075
imp 12069 12076
all 12077
all 12078
= 573 2816
imp 12080 89
all 12081
imp 12082 89
+ 2859 127
= 12084 1670
* 2570 1
+ 12086 17
= 12087 1670
imp 12088 219
imp 12085 12089
imp 12083 12090
all 12091
all 12092
all 12093
= 580 2516
= 583 2516
imp 12096 219
imp 12095 12097
imp 578 12098
all 12099
all 12100
all 12101
all 12102
spec 592 438 1980
spec 12103 142 12104
spec 12094 17 12105
spec 12079 127 12106
spec 12065 1 12107
spec 12052 5 12108
mp 12041 12109 1980
mp 584 12110 1980
mp 581 12111 1980
mp 123 12037 12112
= 3292 1271
imp 12114 89
all 12115
imp 12116 89
= 12028 794
= 12031 794
imp 12119 1398
imp 12118 12120
imp 12117 12121
= 5036 2257
imp 12123 89
all 12124
imp 12125 89
+ 2536 438
= 12127 1276
+ 12059 142
= 12129 1276
imp 12130 219
imp 12128 12131
imp 12126 12132
all 12133
= 4171 2570
imp 12135 89
all 12136
imp 12137 89
+ 2630 794
= 12139 1328
imp 12140 12075
imp 12138 12141
all 12142
all 12143
spec 12094 127 12105
spec 12144 17 12145
spec 12134 5 12146
spec 12122 1 12147
mp 578 12148 1980
mp 581 12149 1980
mp 584 12150 1980
mp 219 12113 12151
subst 340 5 1 12152 2478
subst 2481 1 5 12153 2498
refl 12016
law 12155
subst 12033 5 1 12154 12156
= 1 12046
refl 583
law 12159
subst 12158 583 438 1980 12160
subst 12030 583 12016 12157 12161
subst 12029 438 12016 12162 1980
mp 12017 12027 12163
mp 12015 1980 12164
intro 12165
gen 12166
mp 12014 1980 12167
intro 12168
dne 12169
mp 37 1980 12170
intro 12171
gen 12172
mp 1076 1980 12173
intro 12174
dne 12175
intro 12176
mp 1084 1980 1980
intro 12178
intro 12179
mp 1086 1980 12180
intro 12181
dne 12182
mp 1084 12177 12183
intro 12184
mp 281 1980 1980
intro 12186
intro 12187
mp 1086 1980 12188
intro 12189
dne 12190
mp 281 12185 12191
intro 12192
mp 1087 12193 1980
intro 12194
mp 1077 1980 1980
intro 12196
intro 12197
mp 1079 1980 12198
intro 12199
dne 12200
mp 1077 12195 12201
intro 12202
mp 1072 1980 1980
intro 12204
intro 12205
mp 1079 1980 12206
intro 12207
dne 12208
mp 1072 12203 12209
intro 12210
mp 1080 12211 1980
intro 12212
intro 12213
gen 12214
gen 12215
gen 12216
gen 12217
mp 1093 12012 12218
intro 12219
mp 383 1980 1980
intro 12221
intro 12222
mp 385 1980 12223
intro 12224
dne 12225
mp 254 1980 1980
intro 12227
intro 12228
mp 382 12226 12229
intro 12230
dne 12231
intro 12232
gen 12233
gen 12234
gen 12235
mp 1068 12220 12236
intro 12237
spec 962 1 1980
mp 377 12239 1980
imp 860 893
spec 705 1 1980
spec 704 17 12242
spec 12241 5 12243
mp 373 12244 1980
mp 403 12245 1980
mp 254 12240 12246
intro 12247
intro 12248
gen 12249
intro 12250
intro 12251
gen 12252
gen 12253
gen 12254
mp 1064 12238 12255
intro 12256
= 321 599
imp 12258 89
all 12259
imp 12260 89
imp 373 377
imp 1042 12262
all 12263
imp 12264 89
imp 403 12265
imp 12266 89
imp 12267 89
imp 12261 12268
imp 12269 89
= 70 1038
imp 12271 89
all 12272
imp 12273 89
= 59 2915
imp 12275 89
all 12276
imp 12277 89
imp 12278 865
all 12279
imp 12280 89
imp 864 12281
imp 12282 89
imp 12283 89
imp 12274 12284
imp 12285 89
imp 12278 387
all 12287
imp 12288 89
imp 373 12289
imp 12290 89
imp 12291 89
imp 1042 12292
imp 12293 89
imp 12294 119
imp 12286 12295
= 70 2915
imp 12297 89
all 12298
imp 12299 89
= 59 2997
imp 12301 89
all 12302
imp 12303 89
imp 12304 975
all 12305
imp 12306 89
imp 860 12307
imp 12308 89
imp 12309 89
imp 12300 12310
imp 12311 89
imp 12304 513
all 12313
imp 12314 89
imp 377 12315
imp 12316 89
imp 12317 89
imp 12278 12318
imp 12319 89
imp 12320 119
imp 12312 12321
all 12322
= 70 2997
imp 12324 89
all 12325
imp 12326 89
= 59 2394
imp 12328 89
all 12329
imp 12330 89
imp 12331 865
all 12332
imp 12333 89
imp 864 12334
imp 12335 89
imp 12336 89
imp 12327 12337
imp 12338 89
imp 12331 387
all 12340
imp 12341 89
imp 373 12342
imp 12343 89
imp 12344 89
imp 12304 12345
imp 12346 89
imp 12347 119
imp 12339 12348
all 12349
all 12350
spec 1009 541 1980
spec 12351 5 12352
spec 12323 1 12353
spec 12296 17 12354
mp 1050 12355 1980
= 818 541
spec 12259 127 1980
subst 2996 541 818 7661 3127
mp 12357 12358 12359
intro 12360
mp 12261 1980 12361
mp 403 1980 1980
= 59 6450
imp 12364 89
all 12365
imp 12366 89
imp 12367 377
imp 377 12367
imp 12369 89
imp 12368 12370
imp 798 911
imp 254 12372
all 12373
imp 5422 911
imp 254 12375
all 12376
= 59 3012
imp 12378 89
all 12379
imp 12380 89
imp 12381 512
imp 512 12381
imp 12383 89
imp 12382 12384
imp 12385 89
imp 12377 12386
* 794 17
= 59 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 798
imp 798 12392
imp 12394 89
imp 12393 12395
imp 12396 89
imp 1012 12397
all 12398
spec 1024 127 1980
spec 12399 142 12400
spec 12387 1 12401
imp 377 12372
all 12403
imp 512 912
all 12405
imp 12406 914
imp 860 12407
spec 1029 1 1980
spec 1028 17 12409
spec 12408 142 12410
mp 373 12411 1980
imp 377 911
imp 798 12413
all 12414
imp 5422 912
all 12416
imp 12417 12377
spec 1032 142 1980
spec 12418 17 12419
mp 12415 12420 1980
mp 12404 12412 12421
mp 12374 12402 12422
mp 12368 1980 1980
intro 12424
intro 12425
mp 12371 12423 12426
intro 12427
dne 12428
spec 7128 127 7129
subst 434 599 2097 12430 1980
mp 12367 12429 12431
intro 12432
intro 12433
gen 12434
mp 12264 12363 12435
intro 12436
mp 12267 12362 12437
intro 12438
mp 12270 12356 12439
intro 12440
gen 12441
intro 12442
intro 12443
gen 12444
gen 12445
gen 12446
mp 1057 12257 12447
intro 12448
spec 1058 1 1980
mp 373 12450 1980
mp 254 12451 1980
intro 12452
intro 12453
gen 12454
intro 12455
gen 12456
gen 12457
mp 1033 12449 12458
intro 12459
imp 892 434
imp 974 12461
spec 704 127 12242
spec 12462 17 12463
mp 377 12464 1980
mp 499 12465 1980
mp 373 12450 12466
mp 254 12467 1980
intro 12468
intro 12469
gen 12470
intro 12471
intro 12472
gen 12473
gen 12474
gen 12475
mp 1030 12460 12476
intro 12477
= 59 163
imp 12479 89
all 12480
imp 12481 89
imp 373 922
imp 254 12483
all 12484
imp 12485 89
imp 918 12486
imp 12487 89
imp 12488 89
imp 97 12489
imp 12490 89
= 55 127
imp 12492 89
all 12493
imp 12494 89
imp 377 922
imp 373 12496
all 12497
imp 12498 89
imp 12495 12499
imp 12500 89
imp 12501 89
imp 918 12502
imp 12503 89
= 59 161
imp 12505 89
all 12506
imp 12507 89
* 142 51
= 59 12509
imp 12510 89
all 12511
imp 12512 89
imp 1037 12513
imp 12508 12514
imp 12504 12515
= 55 142
imp 12517 89
all 12518
imp 12519 89
imp 512 922
imp 377 12521
all 12522
imp 12523 89
imp 12520 12524
imp 12525 89
imp 12526 89
imp 12495 12527
imp 12528 89
= 59 6618
imp 12530 89
all 12531
imp 12532 89
imp 817 12533
imp 822 12534
imp 12529 12535
all 12536
imp 798 377
imp 512 12538
all 12539
imp 12540 89
imp 789 12541
imp 12542 89
imp 12543 89
imp 793 12544
imp 12545 89
imp 812 822
imp 817 12547
imp 12546 12548
all 12549
all 12550
spec 829 1 1980
spec 828 5 12552
spec 12551 51 12553
spec 12537 17 12554
spec 12516 1 12555
spec 933 1 1980
spec 932 5 12557
mp 1012 12558 1980
mp 12491 12556 12559
= 3037 70
spec 12480 17 1980
= 1 163
refl 70
law 12564
subst 12563 70 3037 8707 12565
mp 12561 12562 12566
intro 12567
mp 12482 12560 12568
mp 1016 12569 1980
subst 434 6618 17 7460 12570
intro 12571
mp 1017 1980 12572
= 70 472
imp 12574 89
all 12575
imp 12576 89
imp 860 12577
spec 777 17 10866
spec 12578 5 12579
mp 373 12580 1980
intro 12581
mp 1018 12573 12582
intro 12583
intro 12584
gen 12585
gen 12586
gen 12587
mp 1025 12478 12588
intro 12589
imp 373 615
imp 411 12591
spec 735 5 1980
spec 12592 1 12593
mp 679 1980 1980
intro 12595
intro 12596
mp 681 1980 12597
intro 12598
dne 12599
mp 676 1980 1980
intro 12601
intro 12602
mp 678 12600 12603
intro 12604
dne 12605
spec 675 5 12606
mp 860 1980 1980
intro 12608
intro 12609
mp 872 1980 12610
intro 12611
dne 12612
mp 860 12607 12613
mp 870 1980 1980
intro 12615
intro 12616
mp 872 1980 12617
intro 12618
dne 12619
mp 864 1980 1980
intro 12621
intro 12622
mp 869 12620 12623
intro 12624
dne 12625
mp 864 12614 12626
mp 434 12594 12627
mp 867 1980 1980
intro 12629
intro 12630
mp 869 12620 12631
intro 12632
dne 12633
spec 866 1 12634
mp 377 1980 1980
intro 12636
intro 12637
mp 681 1980 12638
intro 12639
dne 12640
mp 377 12635 12641
mp 373 1980 1980
intro 12643
intro 12644
mp 678 12600 12645
intro 12646
dne 12647
mp 373 12642 12648
mp 254 12628 12649
intro 12650
intro 12651
gen 12652
gen 12653
gen 12654
gen 12655
mp 1010 12590 12656
intro 12657
imp 682 89
all 12659
imp 798 378
all 12661
imp 12662 89
imp 254 12663
imp 12664 89
imp 12665 89
imp 512 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
spec 700 17 1980
spec 12671 5 12672
= 474 541
imp 12674 89
all 12675
imp 12676 89
imp 991 89
all 12678
imp 5422 378
all 12680
imp 12681 89
imp 254 12682
imp 12683 89
imp 12684 89
imp 798 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
spec 700 127 1980
spec 12690 5 12691
= 441 599
imp 12693 89
all 12694
imp 12695 89
= 321 794
imp 12697 89
all 12698
imp 12699 89
imp 5422 12538
all 12701
imp 12702 89
imp 789 12703
imp 12704 89
imp 12705 89
imp 12700 12706
imp 12707 89
imp 5422 513
all 12709
imp 12710 89
imp 377 12711
imp 12712 89
imp 12713 89
imp 798 12714
imp 12715 89
imp 12716 971
imp 12708 12717
= 70 1276
imp 12719 89
all 12720
imp 12721 89
= 70 794
imp 12723 89
all 12724
imp 12725 89
imp 5422 373
imp 8321 12727
all 12728
imp 12729 89
imp 12726 12730
imp 12731 89
imp 12732 89
imp 12722 12733
imp 12734 89
imp 798 254
imp 8321 12736
all 12737
imp 12738 89
imp 512 12739
imp 12740 89
imp 12741 89
imp 5422 12742
imp 12743 89
imp 12744 795
imp 12735 12745
all 12746
spec 12747 5 1980
spec 12718 1 12748
mp 983 12749 1980
mp 991 12750 1980
= 7587 599
imp 12752 89
all 12753
imp 12754 89
= 82 818
imp 12756 89
all 12757
imp 12758 89
= 707 2097
imp 12760 89
all 12761
imp 12762 89
= 7497 5
imp 12764 89
all 12765
imp 12766 89
imp 12767 946
imp 12763 12768
= 7968 17
imp 12770 89
all 12771
imp 12772 89
= 7968 5
imp 12774 89
all 12775
imp 12776 89
imp 434 12777
imp 12773 12778
all 12779
spec 705 59 1980
spec 12780 3018 12781
spec 12769 541 12782
= 9520 472
imp 12784 89
all 12785
imp 12786 89
imp 434 12787
all 12788
spec 714 5 1980
spec 12789 1 12790
spec 712 17 12791
mp 988 1980 1980
intro 12793
intro 12794
mp 990 1980 12795
intro 12796
dne 12797
mp 987 12798 12645
intro 12799
dne 12800
mp 373 12792 12801
mp 12759 12783 12802
mp 980 1980 1980
intro 12804
intro 12805
mp 982 1980 12806
intro 12807
dne 12808
mp 979 12809 12610
intro 12810
dne 12811
= 7497 1038
imp 12813 89
all 12814
imp 12815 89
spec 12814 1 1980
= 8740 1
* 70 127
* 163 142
= 12820 7118
refl 12819
law 12822
subst 12821 70 142 1980 12823
= 1 12820
= 12820 1
* 3037 127
spec 8699 127 8700
subst 12821 70 3037 8707 12823
subst 12826 12827 7251 12828 12829
subst 12825 12819 7251 12830 12823
* 17 1375
* 127 7759
= 12833 1
spec 3063 127 8712
subst 12825 12819 12832 12835 12823
subst 12834 12819 12827 12829 12836
subst 12834 12827 7251 12828 12837
* 127 472
= 12839 321
refl 8720
law 12841
subst 12840 321 1375 8151 12842
spec 7499 1 7505
subst 12818 8720 12832 12843 12844
subst 12818 12832 7251 12838 12845
subst 12818 7251 12819 12831 12846
subst 12818 12819 599 12824 12847
mp 12752 12817 12848
intro 12849
mp 12816 1980 12850
intro 12851
gen 12852
mp 859 12812 12853
intro 12854
dne 12855
mp 12755 12803 12856
subst 1042 59 142 12751 12857
mp 12696 1980 12858
intro 12859
gen 12860
mp 12679 12692 12861
intro 12862
dne 12863
mp 12677 1980 12864
intro 12865
gen 12866
mp 12660 12673 12867
intro 12868
dne 12869
intro 12870
mp 996 1980 12871
= 441 69
imp 12873 89
all 12874
imp 12875 89
= 82 438
imp 12877 89
all 12878
imp 12879 89
= 69 1
imp 1016 12881
imp 946 12882
spec 735 59 1980
spec 12883 142 12884
= 321 163
imp 12886 89
all 12887
imp 12888 89
= 9520 5
imp 12890 89
all 12891
imp 12892 89
imp 434 12893
imp 888 12894
all 12895
imp 12896 89
imp 12482 12897
imp 12898 89
imp 12899 89
imp 12889 12900
imp 12901 89
imp 960 12902
spec 957 5 1980
spec 12903 1 12904
imp 512 12413
all 12906
imp 798 912
all 12908
imp 12909 1059
imp 434 12910
imp 789 12911
= 474 794
imp 12913 89
all 12914
imp 12915 89
imp 12417 963
imp 434 12917
imp 12916 12918
all 12919
= 441 127
imp 12921 89
all 12922
imp 12923 89
imp 798 961
all 12925
imp 960 12926
imp 434 12927
imp 12924 12928
all 12929
all 12930
spec 969 5 1980
spec 12931 127 12932
spec 12920 1 12933
spec 12912 17 12934
mp 860 12935 12812
mp 373 12936 12801
mp 12907 12937 1980
mp 914 12905 12938
mp 952 1980 1980
intro 12940
intro 12941
mp 954 12939 12942
intro 12943
dne 12944
mp 949 1980 1980
intro 12946
intro 12947
mp 951 12945 12948
intro 12949
dne 12950
spec 948 142 12951
mp 974 1980 1980
intro 12953
intro 12954
mp 982 1980 12955
intro 12956
dne 12957
mp 974 12952 12958
mp 512 1980 1980
intro 12960
intro 12961
mp 990 1980 12962
intro 12963
dne 12964
mp 512 12959 12965
mp 12880 12885 12966
= 441 818
imp 12968 89
all 12969
imp 12970 89
= 441 808
imp 12972 89
all 12973
imp 12974 89
imp 5422 975
all 12976
imp 12977 89
imp 860 12978
imp 12979 89
imp 12980 89
imp 12726 12981
imp 12982 89
* 127 794
= 59 12984
imp 12985 89
all 12986
imp 12987 89
= 59 2097
imp 12989 89
all 12990
imp 12991 89
imp 12992 1016
imp 12988 12993
imp 12983 12994
= 321 1276
imp 12996 89
all 12997
imp 12998 89
imp 8321 12538
all 13000
imp 13001 89
imp 789 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
= 59 3004
imp 13008 89
all 13009
imp 13010 89
imp 13011 12547
imp 13007 13012
all 13013
= 321 1328
imp 13015 89
all 13016
imp 13017 89
= 59 1670
imp 13019 89
all 13020
imp 13021 89
imp 5422 377
imp 13022 13023
all 13024
imp 13025 89
imp 12700 13026
imp 13027 89
imp 13028 89
imp 13018 13029
imp 13030 89
* 17 1328
= 59 13032
imp 13033 89
all 13034
imp 13035 89
= 59 6468
imp 13037 89
all 13038
imp 13039 89
imp 13040 822
imp 13036 13041
imp 13031 13042
all 13043
all 13044
= 321 1670
imp 13046 89
all 13047
imp 13048 89
= 59 2516
imp 13050 89
all 13051
imp 13052 89
imp 13053 799
all 13054
imp 13055 89
imp 793 13056
imp 13057 89
imp 13058 89
imp 13049 13059
imp 13060 89
* 17 1670
= 59 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 823
imp 13061 13067
all 13068
all 13069
all 13070
spec 829 142 1980
spec 13071 17 13072
spec 13045 1 13073
spec 13014 5 13074
spec 12995 142 13075
mp 991 13076 1980
= 472 7759
spec 12973 5 1980
spec 7128 5 7129
mp 13078 13079 13080
intro 13081
mp 12975 13077 13082
= 3089 5
imp 13084 89
all 13085
imp 13086 89
= 441 2097
imp 13088 89
all 13089
imp 13090 89
= 441 1720
imp 13092 89
all 13093
imp 13094 89
= 59 3515
imp 13096 89
all 13097
imp 13098 89
imp 12367 1037
imp 13099 13100
imp 12708 13101
= 474 1276
imp 13103 89
all 13104
imp 13105 89
imp 5422 512
imp 8321 13107
all 13108
imp 13109 89
imp 12916 13110
imp 13111 89
imp 13112 89
imp 13106 13113
imp 13114 89
imp 13040 817
imp 13011 13116
imp 13115 13117
all 13118
imp 8321 377
imp 13022 13120
all 13121
imp 13122 89
imp 12999 13123
imp 13124 89
imp 13125 89
imp 13018 13126
imp 13127 89
imp 13011 822
imp 13036 13129
imp 13128 13130
all 13131
all 13132
spec 13071 127 13072
spec 13133 5 13134
spec 13119 17 13135
spec 13102 142 13136
mp 983 13137 1980
= 161 813
spec 13093 17 1980
spec 7128 17 7129
mp 13139 13140 13141
intro 13142
mp 13095 13138 13143
subst 13087 541 818 7661 1980
mp 13091 13144 13145
subst 13087 69 3018 8854 13146
mp 12971 13083 13147
mp 12876 12967 13148
intro 13149
intro 13150
gen 13151
gen 13152
intro 13153
mp 997 12872 13154
intro 13155
intro 13156
gen 13157
gen 13158
gen 13159
mp 1004 12658 13160
intro 13161
= 441 142
imp 13163 89
all 13164
imp 13165 89
imp 13087 434
imp 12726 13167
spec 704 142 12242
spec 13168 127 13169
mp 512 13170 1980
mp 13166 13171 1980
mp 377 12239 13172
mp 254 13173 12246
intro 13174
intro 13175
gen 13176
intro 13177
intro 13178
intro 13179
gen 13180
gen 13181
gen 13182
gen 13183
mp 970 13162 13184
intro 13185
= 51 0
imp 13187 99
= 265 51
imp 13189 89
all 13190
imp 13191 89
= 7 51
imp 13193 89
all 13194
imp 13195 89
* 51 69
+ 13197 1
= 13198 69
imp 13199 89
imp 13196 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13192 13205
imp 13206 89
imp 13188 13207
imp 13208 89
imp 377 12483
all 13210
imp 13211 89
imp 918 13212
imp 13213 89
imp 13214 89
imp 12495 13215
imp 13216 89
imp 13187 206
+ 1159 1
= 13219 541
imp 13220 89
imp 13196 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13192 13226
imp 13227 89
imp 13218 13228
imp 13229 89
imp 411 434
imp 888 13231
all 13232
imp 13233 89
imp 434 13234
imp 13235 89
imp 13236 89
imp 411 13237
imp 13238 89
imp 13230 13239
imp 13217 13240
imp 798 865
all 13242
imp 13243 89
imp 864 13244
imp 13245 89
imp 13246 89
imp 974 13247
imp 13248 89
= 300 3317
imp 13250 89
imp 299 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 345 13256
imp 13257 89
imp 559 13258
imp 13259 89
imp 13087 893
all 13261
imp 13262 89
imp 411 13263
imp 13264 89
imp 13265 89
imp 892 13266
imp 13267 89
imp 13260 13268
imp 13249 13269
all 13270
all 13271
spec 906 5 1980
spec 13272 1 13273
spec 904 51 13274
spec 13241 59 13275
imp 377 923
all 13277
imp 13278 89
imp 97 13279
imp 13280 89
imp 13281 89
imp 12495 13282
imp 13283 89
imp 960 13284
spec 933 5 1980
spec 13285 1 13286
mp 914 13287 1980
mp 931 13276 13288
* 51 59
+ 13290 0
= 13291 59
imp 13292 89
imp 13192 13293
imp 13294 89
= 69 0
imp 13187 13296
* 51 541
+ 13298 1
= 13299 541
imp 13300 89
imp 13196 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13192 13306
imp 13307 89
imp 13297 13308
imp 13309 89
imp 13202 13310
imp 13187 339
= 6147 599
imp 13313 89
imp 13196 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13192 13319
imp 13320 89
imp 13312 13321
imp 13322 89
imp 13223 13323
all 13324
= 542 1038
imp 13326 89
imp 540 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 320 13332
imp 13333 89
imp 536 13334
imp 13335 89
imp 877 13336
all 13337
all 13338
spec 557 59 1980
spec 13339 51 13340
spec 13325 59 13341
spec 13311 0 13342
spec 275 0 1980
mp 13192 1980 13344
+ 13197 0
= 13346 1
subst 2457 59 64 3040 2503
+ 64 0
add0 64
law 13350
= 13346 9229
= 13197 1
* 51 64
spec 56 64 1980
= 13197 55
refl 13290
law 13357
subst 13356 59 64 3040 13358
subst 13353 13354 64 13355 13359
refl 13291
law 13361
subst 13352 13290 64 13360 13362
subst 13347 13349 64 13351 13363
subst 13347 64 59 13348 13364
mp 13292 13345 13365
intro 13366
mp 13295 13343 13367
mp 13209 13289 13368
intro 13369
gen 13370
gen 13371
mp 958 13186 13372
intro 13373
spec 97 5 1980
mp 918 1980 13375
mp 97 1980 2024
spec 909 1 1980
spec 908 51 13378
mp 911 13379 12452
intro 13380
intro 13381
gen 13382
mp 925 13377 13383
intro 13384
mp 928 13376 13385
intro 13386
intro 13387
gen 13388
gen 13389
mp 934 13374 13390
intro 13391
spec 92 5 1980
subst 411 5 1 1980 13393
intro 13394
gen 13395
gen 13396
mp 910 13392 13397
intro 13398
= 441 17
imp 13400 89
all 13401
imp 13402 89
spec 13401 1 1980
= 127 208
imp 13405 89
all 13406
spec 213 17 1980
mp 780 13408 1980
= 439 17
* 439 208
= 13411 235
* 12388 208
* 127 208
= 13413 13414
= 12388 127
imp 13415 13416
* 1276 127
* 13418 208
= 13419 236
= 13418 5
imp 13420 13421
all 13422
spec 244 439 1980
spec 13423 17 13424
spec 13417 1 13425
* 12388 1
= 13427 321
* 12388 142
= 13429 1
* 438 163
* 794 161
= 13432 1
= 2915 1
imp 652 314
+ 599 1
= 13436 2915
imp 13437 89
imp 608 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 658 13443
imp 13444 89
imp 13435 13445
imp 13446 89
= 474 2915
imp 13448 89
all 13449
imp 13450 89
= 441 2997
imp 13452 89
all 13453
imp 13454 89
= 142 0
imp 13456 206
+ 439 1
= 13458 2997
imp 13459 89
imp 6362 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 5369 13465
imp 13466 89
imp 13457 13467
imp 13468 89
imp 13469 13448
imp 13455 13470
= 3089 17
imp 13472 89
all 13473
imp 13474 89
= 438 0
imp 13476 206
= 7 1276
imp 13478 89
all 13479
imp 13480 89
+ 7100 1
= 13482 17
imp 13483 89
imp 13481 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 5418 13489
imp 13490 89
imp 13477 13491
imp 13492 89
imp 13493 889
imp 13475 13494
all 13495
spec 770 127 1980
spec 13496 1038 13497
spec 13471 17 13498
= 441 1276
imp 13500 89
all 13501
imp 13502 89
= 441 3091
imp 13504 89
all 13505
imp 13506 89
imp 13503 13507
= 3089 69
imp 13509 89
all 13510
imp 13511 89
imp 13475 13512
all 13513
spec 778 127 1980
spec 13514 438 13515
spec 13508 142 13516
= 474 438
imp 13518 89
all 13519
imp 13520 89
imp 798 512
imp 5422 13522
all 13523
imp 13524 89
imp 13521 13525
imp 13526 89
imp 13527 89
imp 12916 13528
mp 12916 1980 1980
intro 13530
intro 13531
mp 13529 1980 13532
intro 13533
dne 13534
mp 12916 13517 13535
mp 13451 13499 13536
mp 13447 13537 1980
subst 2996 541 1038 13538 3127
subst 13434 541 818 7661 13539
= 13432 3089
refl 13431
law 13542
subst 13541 163 142 1980 13543
subst 13433 1038 818 13540 13544
* 5 1720
= 1 13432
* 438 7249
* 794 813
= 13549 1
* 5 3317
* 794 142
* 17 13552
= 13553 70
spec 7106 127 7107
refl 13551
law 13556
subst 13554 3317 1720 13555 13557
* 1228 127
* 6468 1
* 17 3089
= 13560 13561
spec 3064 438 3065
spec 13562 127 13563
* 439 127
= 13429 7118
spec 7106 5 7107
refl 13565
law 13568
subst 13566 439 1228 13567 13569
= 1 13429
* 794 70
= 13427 13572
all 3101
spec 86 438 1980
spec 13574 5 13575
spec 13573 127 13576
subst 13571 13565 13548 13577 13569
subst 13550 13565 13559 13570 13578
subst 13550 13559 13551 13564 13579
subst 13550 13551 13546 13558 13580
subst 13541 163 7249 7996 13543
subst 13433 13548 13546 13581 13582
subst 13547 13431 13546 13583 13543
* 6468 142
= 13585 1
subst 13586 13551 13546 13558 13564
subst 13430 13559 13546 13587 13570
subst 13430 13546 13431 13584 13588
subst 13430 13431 818 13545 13589
subst 13428 127 208 1980 13590
mp 13412 13426 13591
mp 13410 1980 13592
intro 13593
gen 13594
mp 13407 13409 13595
intro 13596
dne 13597
mp 885 13404 13598
intro 13599
mp 13403 1980 13600
intro 13601
gen 13602
mp 863 12626 13603
intro 13604
dne 13605
mp 888 1980 13606
= 474 17
imp 13608 89
all 13609
imp 13610 89
spec 13609 1 1980
= 472 17
* 472 208
= 13614 235
* 438 17
* 13616 208
= 13617 13414
= 13616 127
imp 13618 13619
* 794 127
* 13621 208
= 13622 236
= 13621 5
imp 13623 13624
all 13625
spec 244 472 1980
spec 13626 17 13627
spec 13620 1 13628
* 13616 1
= 13630 321
* 13616 142
= 13632 1
* 161 438
= 13634 1
= 13634 2563
refl 12820
law 13637
subst 13636 163 438 1980 13638
subst 13635 1038 818 13540 13639
= 1 13634
* 7249 142
spec 9510 142 9511
subst 13636 163 7249 7996 13638
subst 13635 13642 7273 13643 13644
subst 13641 12820 7273 13645 13638
* 7759 127
* 808 142
= 13648 1
* 5 599
* 17 1038
= 13651 70
refl 13650
law 13653
subst 13652 599 2097 12430 13654
* 17 441
= 8011 13656
spec 3064 142 3065
spec 13657 127 13658
subst 13649 13650 7273 13655 13659
= 13632 7118
* 472 127
refl 13662
law 13663
subst 13661 472 7759 13080 13664
subst 13633 13647 7273 13660 13665
subst 13633 7273 12820 13646 13666
subst 13633 12820 818 13640 13667
subst 13631 127 208 1980 13668
mp 13615 13629 13669
mp 13613 1980 13670
intro 13671
gen 13672
mp 13407 13409 13673
intro 13674
dne 13675
mp 408 13612 13676
intro 13677
mp 13611 1980 13678
intro 13679
gen 13680
mp 859 12613 13681
intro 13682
dne 13683
mp 411 1980 13684
= 441 7759
imp 13686 89
all 13687
= 441 1228
imp 13689 89
all 13690
imp 13691 89
= 441 1178
imp 13693 89
all 13694
imp 13695 89
imp 13529 89
= 441 794
imp 13698 89
all 13699
imp 13700 89
imp 5422 798
imp 8321 13702
all 13703
imp 13704 89
imp 13701 13705
imp 13706 89
imp 13707 89
imp 13503 13708
imp 13709 89
imp 13040 812
imp 13011 13711
imp 13710 13712
= 3089 1328
imp 13714 89
all 13715
imp 13716 89
= 3089 1276
imp 13718 89
all 13719
imp 13720 89
imp 8321 5422
imp 13022 13722
all 13723
imp 13724 89
imp 13721 13725
imp 13726 89
imp 13727 89
imp 13717 13728
imp 13729 89
imp 13011 13040
imp 13036 13731
imp 13730 13732
all 13733
imp 13022 377
imp 13053 13735
all 13736
imp 13737 89
imp 13018 13738
imp 13739 89
imp 13740 89
imp 13049 13741
imp 13742 89
imp 13036 822
imp 13066 13744
imp 13743 13745
all 13746
all 13747
= 321 2516
imp 13749 89
all 13750
imp 13751 89
= 59 2610
imp 13753 89
all 13754
imp 13755 89
imp 13756 799
all 13757
imp 13758 89
imp 793 13759
imp 13760 89
imp 13761 89
imp 13752 13762
imp 13763 89
= 59 4120
imp 13765 89
all 13766
imp 13767 89
imp 13768 823
imp 13764 13769
all 13770
all 13771
all 13772
spec 829 438 1980
spec 13773 142 13774
spec 13748 127 13775
spec 13734 1 13776
spec 13713 142 13777
mp 13697 13778 1980
= 1 7100
refl 441
law 13781
subst 13780 441 5 1980 13782
subst 615 441 2563 7108 13783
subst 13087 5 2563 13784 1980
mp 13696 13779 13785
spec 13690 1 1980
mp 7659 13787 7130
intro 13788
mp 13692 13786 13789
spec 497 1 1980
= 438 208
imp 13792 89
all 13793
imp 13456 89
spec 213 142 1980
mp 13795 13796 1980
= 472 127
= 13614 13414
* 142 208
= 13617 13800
= 13616 142
imp 13801 13802
spec 13626 127 13627
spec 13803 1 13804
= 13630 474
* 13616 794
= 13807 1
* 1038 5
* 2915 17
= 13810 1
* 2997 5
* 2394 17
= 13813 1
* 1276 7100
* 1276 17
* 1328 13816
= 13817 1
* 1276 808
* 1328 12984
= 13820 1
* 13816 438
* 1328 127
* 13823 794
= 13824 2657
refl 13822
law 13826
subst 13825 13816 127 1980 13827
* 17 3542
= 1 13824
= 13824 1
* 3004 438
* 127 1328
* 13833 794
= 13834 1
* 1276 438
* 17 13836
* 1328 794
* 127 13838
= 13839 321
= 9836 3853
spec 66 1276 1980
spec 13841 438 13842
refl 13837
law 13844
subst 13840 13836 3542 13843 13845
* 13833 1
* 127 9836
= 13847 13848
spec 7503 1276 7504
spec 13849 438 13850
subst 13835 13837 13829 13846 13851
spec 13841 17 13842
subst 13825 13816 3004 13853 13827
subst 13831 13832 13829 13852 13854
subst 13830 13822 13829 13855 13827
* 13823 1
* 1328 321
= 13857 13858
* 1670 5
* 13860 1
* 1670 59
= 13861 13862
all 13863
spec 86 1276 1980
spec 13864 17 13865
spec 13859 438 13866
subst 13830 13822 13819 13867 13827
subst 13821 13822 13832 13854 13868
subst 13821 13832 13837 13851 13869
subst 13821 13837 13829 13846 13870
subst 13821 13829 13822 13856 13871
subst 13821 13822 1720 13828 13872
= 13817 9836
refl 13815
law 13875
subst 13874 7100 808 1980 13876
subst 13818 13819 1720 13873 13877
= 1 13817
* 1328 3004
= 13880 1
* 17 2394
= 13882 70
spec 13841 794 13842
refl 3078
law 13885
subst 13883 2997 3049 13884 13886
* 1277 794
* 13032 1
* 17 9836
= 13889 13890
spec 3064 1276 3065
spec 13891 794 13892
* 1328 17
* 13894 1276
= 13895 2711
spec 13841 5 13842
refl 3092
law 13898
subst 13896 3091 1277 13897 13899
= 1 13895
* 13894 1
* 1328 70
= 13902 13903
spec 13864 5 13865
spec 13904 794 13905
subst 13901 3092 3073 13906 13899
subst 13881 3092 13888 13900 13907
subst 13881 13888 3078 13893 13908
subst 13881 3078 3050 13887 13909
spec 3029 5 3030
subst 13874 7100 1178 13911 13876
subst 13818 3073 3050 13910 13912
subst 13879 13815 3050 13913 13876
* 3049 5
* 1276 1328
* 13916 17
= 13917 1
* 794 1277
* 1276 13032
= 13920 1
* 1178 1276
spec 3118 1276 3119
* 7100 1276
* 13816 1328
= 13925 3853
refl 13924
law 13927
subst 13926 7100 1178 13911 13928
= 1 13925
* 13816 1
* 1276 70
= 13931 13932
spec 3106 5 3107
spec 13933 1276 13934
subst 13930 13924 13919 13935 13928
subst 13921 13924 13922 13929 13936
subst 13921 13922 3050 13923 13937
* 794 3091
* 1276 13894
= 13940 3028
refl 13939
law 13942
subst 13941 3091 1277 13897 13943
* 13916 1
* 1276 9836
= 13945 13946
spec 3106 1276 3107
spec 13947 5 13948
subst 13918 13939 13919 13944 13949
subst 13918 13919 3050 13938 13950
= 13813 3037
refl 13812
law 13953
subst 13952 2997 3049 13884 13954
subst 13814 13915 3050 13951 13955
subst 13814 3050 13815 13914 13956
subst 13814 13815 1720 13878 13957
= 13810 3037
imp 13476 13456
+ 2915 1
= 13961 2394
imp 13962 89
imp 13481 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 5418 13968
imp 13969 89
imp 13960 13970
imp 13971 89
= 3089 2394
imp 13973 89
all 13974
imp 13975 89
= 3028 1794
imp 13977 89
all 13978
imp 13979 89
= 794 0
imp 13981 206
= 7 1328
imp 13983 89
all 13984
imp 13985 89
+ 3091 1
= 13987 1794
imp 13988 89
imp 13986 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 8317 13994
imp 13995 89
imp 13982 13996
imp 13997 89
imp 13998 13973
imp 13980 13999
= 9836 17
imp 14001 89
all 14002
imp 14003 89
= 1276 0
imp 14005 206
= 265 1328
imp 14007 89
all 14008
imp 14009 89
= 7 1670
imp 14011 89
all 14012
imp 14013 89
+ 3102 1
= 14015 17
imp 14016 89
imp 14014 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14010 14022
imp 14023 89
imp 14006 14024
imp 14025 89
= 3028 5
imp 14026 14027
imp 14004 14028
all 14029
spec 770 438 1980
spec 14030 2997 14031
spec 14000 142 14032
= 3028 1670
imp 14034 89
all 14035
imp 14036 89
= 3028 13860
imp 14038 89
all 14039
imp 14040 89
imp 14037 14041
= 9836 69
imp 14043 89
all 14044
imp 14045 89
imp 14004 14046
all 14047
spec 778 438 1980
spec 14048 1276 14049
spec 14042 794 14050
mp 13717 1980 1980
intro 14052
intro 14053
mp 13729 1980 14054
intro 14055
dne 14056
mp 13717 14051 14057
mp 13976 14033 14058
mp 13972 14059 1980
refl 13809
law 14061
subst 13959 1038 2997 14060 14062
subst 13811 13812 1720 13958 14063
= 1 13810
* 6450 5
* 3012 17
= 14067 1
* 142 1228
* 438 6468
= 14070 1
* 7759 438
spec 13657 438 13658
* 472 438
= 13807 2657
refl 14074
law 14076
subst 14075 472 7759 13080 14077
= 1 13807
* 438 70
= 13630 14080
spec 7141 5 7142
spec 14081 438 14082
subst 14079 14074 14069 14083 14077
subst 14071 14074 14072 14078 14084
subst 14071 14072 6452 14073 14085
* 142 439
* 438 12388
= 14088 441
refl 14087
law 14090
subst 14089 439 1228 13567 14091
spec 7156 5 7157
subst 14068 14087 14069 14092 14093
subst 14068 14069 6452 14086 14094
spec 7106 142 7107
subst 13959 1038 6450 14096 14062
subst 13811 14066 6452 14095 14097
subst 14065 13809 6452 14098 14062
subst 13808 14072 6452 14073 14078
subst 13808 6452 13809 14099 14100
subst 13808 13809 1720 14064 14101
subst 13806 438 208 1980 14102
mp 13799 13805 14103
mp 13798 1980 14104
intro 14105
gen 14106
mp 13794 13797 14107
intro 14108
dne 14109
mp 400 13791 14110
intro 14111
mp 499 1980 14112
intro 14113
gen 14114
mp 13688 13790 14115
intro 14116
dne 14117
mp 403 1980 14118
intro 14119
gen 14120
mp 891 1980 14121
intro 14122
dne 14123
intro 14124
intro 14125
gen 14126
mp 895 13685 14127
intro 14128
mp 898 13607 14129
intro 14130
mp 901 1980 14131
intro 14132
imp 13087 12461
all 14134
imp 14135 89
imp 888 14136
imp 14137 89
imp 14138 89
imp 892 14139
imp 14140 89
= 842 599
imp 14142 89
imp 840 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 836 14148
imp 14149 89
imp 832 14150
imp 14151 89
= 842 1038
imp 14153 89
imp 840 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 836 14159
imp 14160 89
imp 832 14161
imp 14162 89
imp 14163 206
spec 855 541 1980
spec 14164 1 14165
imp 206 339
= 7288 1038
imp 14168 89
imp 349 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 269 14174
imp 14175 89
imp 14167 14176
imp 14177 89
subst 14178 5 0 1980 1980
mp 14152 14166 14179
subst 2481 1 0 14180 2498
= 321 0
imp 14182 89
all 14183
imp 14184 89
imp 888 730
imp 892 14186
all 14187
imp 14188 89
imp 14185 14189
imp 14190 89
= 474 0
imp 14192 89
all 14193
imp 14194 89
spec 102 127 1980
mp 14195 1980 14196
spec 102 17 1980
mp 14185 1980 14198
imp 13087 888
imp 12916 14200
imp 434 892
imp 13403 14202
all 14203
spec 705 17 1980
spec 14204 142 14205
spec 14201 1 14206
mp 789 1980 1980
intro 14208
intro 14209
mp 806 1980 14210
intro 14211
dne 14212
mp 789 14207 14213
mp 892 14214 1980
subst 254 17 0 1980 14215
intro 14216
intro 14217
gen 14218
mp 14188 14199 14219
intro 14220
mp 14191 14197 14221
intro 14222
subst 14141 0 1 14181 14223
mp 901 1980 14224
intro 14225
mp 1929 14133 14226
intro 14227
dne 14228
intro 14229
intro 14230
gen 14231
gen 14232
gen 14233
gen 14234
mp 907 13399 14235
intro 14236
mp 832 1980 1980
intro 14238
intro 14239
mp 852 1980 14240
intro 14241
dne 14242
mp 831 14243 2064
intro 14244
gen 14245
gen 14246
mp 856 14237 14247
intro 14248
= 59 1720
imp 14250 89
all 14251
imp 14252 89
* 142 1276
= 59 14254
imp 14255 89
all 14256
imp 14257 89
imp 13099 254
imp 14258 14259
all 14260
imp 14261 89
imp 14253 14262
imp 14263 89
imp 14264 89
imp 12988 14265
imp 14266 89
imp 14267 89
all 14268
* 438 1328
= 59 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 378
all 14275
imp 14276 89
imp 254 14277
imp 14278 89
imp 14279 89
imp 14258 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
spec 700 7759 1980
spec 14285 7249 14286
= 70 2097
imp 14288 89
all 14289
imp 14290 89
= 321 1720
imp 14292 89
all 14293
imp 14294 89
= 321 12984
imp 14296 89
all 14297
imp 14298 89
mp 14264 1980 1980
intro 14300
intro 14301
mp 14266 1980 14302
intro 14303
dne 14304
mp 14261 1980 1980
intro 14306
intro 14307
mp 14263 14305 14308
intro 14309
dne 14310
spec 14260 17 14311
= 808 808
spec 14297 438 1980
refl 808
law 14315
mp 14313 14314 14316
intro 14317
mp 14299 14312 14318
= 813 813
spec 14293 142 1980
refl 813
law 14322
mp 14320 14321 14323
intro 14324
mp 14295 14319 14325
= 321 6450
imp 14327 89
all 14328
imp 14329 89
= 70 6450
imp 14331 89
all 14332
imp 14333 89
imp 411 888
imp 499 14335
spec 14204 5 14205
spec 14336 2097 14337
= 321 3515
imp 14339 89
all 14340
imp 14341 89
= 321 14254
imp 14343 89
all 14344
imp 14345 89
= 59 3542
imp 14347 89
all 14348
imp 14349 89
imp 14350 373
imp 14274 14351
= 70 3515
imp 14353 89
all 14354
imp 14355 89
all 14352
imp 14357 89
imp 14356 14358
= 70 14254
imp 14360 89
all 14361
imp 14362 89
imp 14359 89
imp 14364 89
imp 14363 14365
mp 14364 1980 1980
intro 14367
intro 14368
mp 14366 1980 14369
intro 14370
dne 14371
mp 14357 1980 1980
intro 14373
intro 14374
mp 14359 14372 14375
intro 14376
dne 14377
spec 14352 17 14378
mp 14346 14379 1980
mp 14342 14380 1980
mp 403 14338 14381
= 13630 439
imp 14383 89
all 14384
imp 14385 89
imp 434 14386
= 13427 7100
imp 14388 89
all 14389
imp 14390 89
imp 434 14391
all 14392
spec 714 127 1980
spec 14393 1 14394
spec 14387 142 14395
mp 13707 1980 1980
intro 14397
intro 14398
mp 13709 1980 14399
intro 14400
dne 14401
mp 13704 1980 1980
intro 14403
intro 14404
mp 13706 14402 14405
intro 14406
dne 14407
spec 13703 1 14408
= 7500 14254
imp 14410 89
all 14411
imp 14412 89
imp 652 89
imp 14386 434
imp 13795 14415
imp 13476 89
imp 14391 434
imp 14417 14418
all 14419
spec 784 127 1980
spec 14420 1 14421
spec 14416 794 14422
mp 14414 14423 1980
= 1 472
refl 321
law 14426
subst 14425 321 5 1980 14427
mp 14363 1980 1980
intro 14429
intro 14430
mp 14366 1980 14431
intro 14432
dne 14433
subst 14274 5 321 14428 14434
mp 14413 14424 14435
mp 5422 14409 14436
= 7500 3515
imp 14438 89
all 14439
imp 14440 89
spec 14416 438 14422
mp 14414 14442 1980
mp 14356 1980 1980
intro 14444
intro 14445
mp 14359 14372 14446
intro 14447
dne 14448
subst 14350 5 321 14428 14449
mp 14441 14443 14450
mp 798 14437 14451
mp 512 14396 14452
subst 12381 321 5 1980 14453
mp 14334 14382 14454
mp 14330 1980 14455
intro 14456
gen 14457
mp 410 14326 14458
intro 14459
dne 14460
mp 14291 1980 14461
intro 14462
gen 14463
mp 14269 14287 14464
intro 14465
dne 14466
mp 822 1980 14467
intro 14468
= 1 818
= 1375 0
subst 340 5 0 1980 2478
spec 49 17 1980
subst 14471 0 5 14472 14473
refl 3018
law 14475
subst 14470 3018 0 14474 14476
spec 102 1 1980
subst 434 0 3018 14477 14478
mp 822 1980 14479
intro 14480
mp 1929 14469 14481
intro 14482
dne 14483
intro 14484
intro 14485
intro 14486
gen 14487
gen 14488
gen 14489
gen 14490
gen 14491
mp 830 14249 14492
intro 14493
spec 401 1 1980
= 142 208
imp 14496 89
all 14497
spec 213 127 1980
mp 14414 14499 1980
= 163 17
* 163 208
= 14502 235
* 161 208
= 14504 13414
= 161 127
imp 14505 14506
* 3317 208
= 14508 236
= 3317 5
imp 14509 14510
all 14511
spec 244 163 1980
spec 14512 17 14513
spec 14507 1 14514
= 9520 321
* 599 5
* 1038 17
= 14518 1
subst 14519 161 813 13141 1980
= 1 14518
* 6450 17
= 14522 1
* 142 808
= 14524 1
spec 9522 142 9523
subst 13641 12820 12833 14526 13638
subst 14525 12820 13642 13644 14527
subst 14525 13642 7273 13643 14528
* 142 13616
= 14530 474
refl 12839
law 14532
subst 14531 472 7759 13080 14533
= 7097 7148
spec 7971 142 7972
spec 14535 5 14536
subst 14523 12839 12833 14534 14537
subst 14523 12833 7273 14529 14538
= 14518 3037
refl 14517
law 14541
subst 14540 599 2097 12430 14542
subst 14519 8740 7273 14539 14543
subst 14521 14517 7273 14544 14542
subst 13635 7273 14517 14545 13645
subst 13635 14517 813 14520 14546
subst 14516 142 208 1980 14547
mp 14503 14515 14548
mp 14501 1980 14549
intro 14550
gen 14551
mp 14498 14500 14552
intro 14553
dne 14554
mp 431 14495 14555
intro 14556
mp 403 1980 14557
intro 14558
gen 14559
mp 710 1980 14560
intro 14561
dne 14562
intro 14563
intro 14564
gen 14565
gen 14566
gen 14567
mp 785 14494 14568
intro 14569
* 127 64
= 14571 69
spec 12675 64 1980
* 142 3018
= 14574 1
* 321 5
* 472 17
= 14577 3037
refl 14576
law 14579
subst 14578 321 17 1980 14580
= 1 14577
spec 7971 1 7972
spec 7502 5 14583
subst 14582 14576 14571 14584 14580
subst 14575 14576 69 14581 14585
mp 14572 14573 14586
intro 14587
mp 12677 1980 14588
intro 14589
gen 14590
mp 402 1980 14591
intro 14592
dne 14593
intro 14594
gen 14595
gen 14596
gen 14597
mp 779 14570 14598
intro 14599
= 161 1
= 161 474
imp 652 206
= 609 127
imp 14604 89
imp 608 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 658 14610
imp 14611 89
imp 14603 14612
imp 14613 89
imp 652 339
= 162 127
imp 14616 89
imp 608 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 658 14622
imp 14623 89
imp 14615 14624
imp 14625 89
imp 13456 314
+ 3317 1
= 14628 142
imp 14629 89
imp 6362 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 5369 14635
imp 14636 89
imp 14627 14637
imp 14638 89
= 13458 142
imp 14640 89
imp 6362 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 5369 14646
imp 14647 89
imp 13457 14648
imp 14649 89
imp 14650 615
imp 14639 14651
imp 13476 339
+ 12388 1
= 14654 438
imp 14655 89
imp 13481 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 5418 14661
imp 14662 89
imp 14653 14663
imp 14664 89
= 13482 438
imp 14666 89
imp 13481 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 5418 14672
imp 14673 89
imp 13477 14674
imp 14675 89
imp 14676 119
imp 14665 14677
all 14678
= 542 794
imp 14680 89
imp 540 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 320 14686
imp 14687 89
imp 536 14688
imp 14689 89
= 738 794
imp 14691 89
imp 540 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 320 14697
imp 14698 89
imp 737 14699
imp 14700 89
imp 14701 119
imp 14690 14702
all 14703
all 14704
spec 754 17 1980
spec 14705 127 14706
spec 14679 5 14707
spec 14652 1 14708
mp 14626 14709 1980
+ 321 0
= 14711 17
imp 14712 89
imp 658 14713
imp 14714 89
imp 13456 339
+ 13616 1
= 14717 142
imp 14718 89
imp 6362 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 5369 14724
imp 14725 89
imp 14716 14726
imp 14727 89
imp 14607 14728
imp 14643 14665
all 14730
= 300 438
imp 14732 89
imp 299 14733
imp 14734 89
imp 14735 14690
all 14736
all 14737
spec 557 17 1980
spec 14738 127 14739
spec 14731 1 14740
spec 14729 0 14741
= 0 127
imp 14743 89
= 2 142
imp 14745 89
all 14746
imp 14747 89
spec 2049 127 2050
spec 112 127 1980
mp 14748 14749 14750
subst 206 0 127 1980 2064
mp 652 1980 14752
intro 14753
mp 14744 14751 14754
mp 658 1980 14755
+ 472 0
= 14757 1
subst 14425 321 1375 8151 14427
+ 1375 0
add0 1375
law 14761
= 14757 9229
refl 14711
law 14764
subst 14763 321 1375 8151 14765
subst 14758 14760 1375 14762 14766
subst 14758 1375 321 14759 14767
subst 14758 321 17 1980 14768
mp 14712 14756 14769
intro 14770
mp 14715 14742 14771
mp 14614 14710 14772
refl 163
law 14774
subst 14602 5 1 14773 14775
subst 14601 321 17 1980 14776
mp 14501 1980 14777
intro 14778
* 0 17
= 14780 1
= 841 1
= 841 64
subst 3000 127 0 1980 3002
refl 48
law 14785
subst 14783 0 127 14784 14786
subst 14782 321 17 1980 14787
= 1 841
spec 49 1 1980
subst 14789 48 0 14790 14786
spec 49 5 1980
subst 14781 0 48 14791 14792
subst 14781 48 17 14788 14793
= 161 3037
subst 14795 127 0 1980 14775
subst 14601 841 17 14794 14796
mp 14501 1980 14797
intro 14798
mp 14414 14779 14799
intro 14800
dne 14801
mp 14501 1980 14802
intro 14803
gen 14804
mp 402 1980 14805
intro 14806
dne 14807
intro 14808
intro 14809
gen 14810
gen 14811
gen 14812
mp 771 14600 14813
intro 14814
mp 550 1980 1980
intro 14816
intro 14817
mp 552 1980 14818
intro 14819
dne 14820
= 0 17
imp 14822 89
= 2 127
imp 14824 89
all 14825
imp 14826 89
spec 2049 17 2050
spec 112 17 1980
mp 14827 14828 14829
subst 206 0 17 1980 2064
mp 314 1980 14831
intro 14832
mp 14823 14830 14833
mp 320 14821 14834
= 162 438
imp 14836 89
imp 608 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 658 14842
imp 14843 89
imp 14615 14844
mp 14843 1980 1980
intro 14846
intro 14847
mp 14845 1980 14848
intro 14849
dne 14850
mp 658 14851 14755
imp 12015 202
+ 599 5
= 14854 438
imp 14855 89
imp 1536 14856
imp 14857 89
= 594 794
imp 14859 89
all 14860
imp 14861 89
+ 1038 17
= 14863 794
imp 14864 89
imp 14862 14865
imp 14866 89
= 14628 794
imp 14868 89
imp 6362 14869
imp 14870 89
imp 12019 616
imp 14872 89
imp 14871 14873
imp 14867 14874
= 573 1276
imp 14876 89
all 14877
imp 14878 89
+ 2915 127
= 14880 1276
imp 14881 89
imp 14879 14882
imp 14883 89
= 13482 1276
imp 14885 89
imp 13481 14886
imp 14887 89
imp 11756 89
imp 12022 14889
imp 14890 89
imp 14888 14891
imp 14884 14892
all 14893
+ 2997 17
= 14895 1328
imp 14896 89
imp 5075 14897
imp 14898 89
= 13987 1328
imp 14900 89
imp 13986 14901
imp 14902 89
= 794 5
imp 14904 616
imp 14905 89
imp 14903 14906
imp 14899 14907
all 14908
all 14909
+ 13823 17
= 14911 1670
imp 14912 89
imp 3875 14913
imp 14914 89
= 14015 1670
imp 14916 89
imp 14014 14917
imp 14918 89
imp 14919 618
imp 14915 14920
all 14921
all 14922
all 14923
= 600 2516
imp 14925 89
imp 598 14926
imp 14927 89
= 609 2516
imp 14929 89
imp 608 14930
imp 14931 89
imp 14932 618
imp 14928 14933
all 14934
all 14935
all 14936
all 14937
spec 625 438 1980
spec 14938 142 14939
spec 14924 127 14940
spec 14910 5 14941
spec 14894 17 14942
spec 14875 1 14943
mp 14858 14944 1980
mp 14839 14945 1980
mp 12015 1980 1980
intro 14947
intro 14948
mp 14853 14946 14949
intro 14950
dne 14951
intro 14952
mp 14836 1980 1980
intro 14954
intro 14955
mp 14838 1980 14956
intro 14957
dne 14958
mp 14836 14953 14959
intro 14960
mp 608 1980 1980
intro 14962
intro 14963
mp 14838 1980 14964
intro 14965
dne 14966
mp 608 14961 14967
intro 14968
mp 14839 14969 1980
mp 12015 1980 14970
intro 14971
gen 14972
mp 14841 14852 14973
intro 14974
dne 14975
intro 14976
mp 543 1980 1980
intro 14978
intro 14979
mp 545 1980 14980
intro 14981
dne 14982
mp 543 14977 14983
intro 14984
mp 540 1980 1980
intro 14986
intro 14987
mp 545 1980 14988
intro 14989
dne 14990
mp 540 14985 14991
intro 14992
mp 546 14993 1980
mp 37 1980 14994
intro 14995
gen 14996
mp 548 14835 14997
intro 14998
dne 14999
mp 119 1980 15000
intro 15001
mp 737 1980 1980
intro 15003
intro 15004
mp 748 1980 15005
intro 15006
dne 15007
mp 314 15008 1980
subst 2481 1 0 15009 2498
mp 536 1980 1980
intro 15011
intro 15012
mp 552 1980 15013
intro 15014
dne 15015
mp 314 15016 1980
subst 615 0 1 15010 15017
mp 119 1980 15018
intro 15019
mp 780 15002 15020
intro 15021
dne 15022
intro 15023
intro 15024
gen 15025
gen 15026
gen 15027
gen 15028
mp 755 14815 15029
intro 15030
imp 207 136
imp 411 15032
spec 725 5 1980
spec 15033 1 15034
mp 434 15035 1980
mp 207 15036 1980
mp 123 12037 15037
mp 219 15038 2073
mp 119 1980 15039
intro 15040
subst 119 0 5 14472 1980
intro 15042
mp 339 15043 2060
subst 2481 1 5 15044 2498
mp 119 1980 15045
intro 15046
mp 207 15041 15047
intro 15048
dne 15049
mp 119 1980 15050
intro 15051
subst 2481 1 0 1980 2498
subst 615 0 1 15053 1980
intro 15054
spec 731 1 1980
subst 254 5 0 1980 1980
mp 730 15056 15057
mp 206 15055 15058
mp 119 1980 15059
intro 15060
mp 1929 15052 15061
intro 15062
dne 15063
intro 15064
intro 15065
gen 15066
gen 15067
mp 736 15031 15068
intro 15069
subst 14789 48 5 1980 14786
subst 615 48 0 14790 15071
mp 339 1980 15072
intro 15073
gen 15074
mp 729 1980 15075
intro 15076
dne 15077
intro 15078
gen 15079
mp 732 15070 15080
intro 15081
all 757
imp 15083 89
= 128 163
imp 15085 89
all 15086
imp 15087 89
= 143 161
imp 15089 89
all 15090
imp 15091 89
= 162 5
imp 15093 89
all 15094
imp 15095 89
imp 15096 1584
imp 15092 15097
spec 5020 70 5021
spec 15098 5 15099
= 143 472
imp 15101 89
all 15102
imp 15103 89
imp 269 15104
spec 721 17 1980
spec 15105 1 15106
mp 206 1980 2065
intro 15108
mp 2047 2053 15109
mp 269 15107 15110
mp 15088 15100 15111
= 163 1
imp 15113 15096
spec 125 70 1980
spec 15114 5 15115
mp 431 15116 1980
mp 15084 15112 15117
intro 15118
* 17 0
mul0 17
law 15121
= 163 321
subst 15123 1 0 1980 12565
subst 15113 15120 0 15122 15124
subst 12563 70 5 1980 12565
subst 615 70 0 15125 15126
mp 339 1980 15127
intro 15128
mp 207 15119 15129
mp 132 1980 15130
intro 15131
gen 15132
mp 433 1980 15133
intro 15134
dne 15135
intro 15136
intro 15137
gen 15138
gen 15139
mp 726 15082 15140
intro 15141
+ 6618 1
= 15143 69
imp 15144 89
all 15145
imp 15146 89
= 25 6618
imp 15148 89
all 15149
imp 15150 89
= 128 2218
imp 15152 89
all 15153
imp 15154 89
+ 2218 1
= 15156 5
imp 15157 89
all 15158
imp 15159 89
imp 15160 136
imp 15155 15161
spec 6078 1847 6079
spec 15162 59 15163
= 5 1847
imp 615 136
spec 125 5 1980
spec 15166 1847 15167
= 1 6618
refl 1847
law 15170
subst 15169 1847 5 6641 15171
mp 15165 15168 15172
mp 15151 15164 15173
= 15156 163
imp 15175 89
all 15176
imp 15177 89
imp 269 15178
imp 8284 15179
= 162 472
imp 15181 89
all 15182
imp 15183 89
imp 123 15184
imp 6128 15185
all 15186
= 4739 127
imp 15188 89
all 15189
imp 15190 89
= 14717 163
imp 15192 89
all 15193
imp 15194 89
imp 123 15195
imp 15191 15196
all 15197
all 15198
spec 172 5 1980
spec 15199 5 15200
spec 15187 51 15201
spec 15180 1 15202
mp 5227 15203 5229
mp 269 15204 1980
mp 15147 15174 15205
intro 15206
gen 15207
gen 15208
mp 722 15142 15209
intro 15210
= 7968 161
imp 15212 89
all 15213
imp 15214 89
spec 15213 1 1980
= 14517 1
* 142 163
= 15218 474
refl 8994
law 15220
subst 15219 70 5 1980 15221
= 1 15218
= 15218 1
* 127 3037
* 142 7249
= 15226 1
* 1 541
= 13650 59
refl 15228
law 15230
subst 15229 541 818 7661 15231
* 1375 17
spec 7983 17 7984
* 321 17
= 13662 1375
refl 15235
law 15237
subst 15236 321 1375 8151 15238
= 1 13662
spec 7502 17 14583
subst 15240 15235 15225 15241 15238
subst 15227 15235 15233 15239 15242
subst 15227 15233 15228 15234 15243
subst 15227 15228 7251 15232 15244
subst 15219 70 3037 8707 15221
subst 15224 15225 7251 15245 15246
subst 15223 8994 7251 15247 15221
= 14517 64
refl 707
law 15250
subst 15249 541 818 7661 15251
subst 15217 7587 7251 12846 15252
subst 15217 7251 8994 15248 15253
subst 15217 8994 163 15222 15254
mp 708 15216 15255
intro 15256
mp 15215 1980 15257
intro 15258
gen 15259
mp 433 1980 15260
intro 15261
dne 15262
intro 15263
gen 15264
gen 15265
gen 15266
mp 715 15211 15267
intro 15268
= 7501 17
spec 12922 59 1980
* 438 69
= 15272 1
* 13616 5
= 15274 1
= 15274 64
refl 7500
law 15277
subst 15276 472 127 1980 15278
subst 15275 321 17 1980 15279
= 1 15274
spec 14081 1 14082
subst 15281 7500 7501 15282 15278
subst 15273 7500 17 15280 15283
mp 15270 15271 15284
intro 15285
mp 12924 1980 15286
intro 15287
gen 15288
mp 402 1980 15289
intro 15290
dne 15291
mp 13611 1980 15292
intro 15293
gen 15294
mp 402 1980 15295
intro 15296
dne 15297
intro 15298
intro 15299
gen 15300
gen 15301
gen 15302
mp 706 15269 15303
intro 15304
imp 512 378
all 15306
imp 15307 89
imp 254 15308
imp 15309 89
imp 15310 89
imp 377 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 8284 15316
imp 6065 695
all 15318
spec 698 5 1980
spec 15319 5 15320
spec 15317 1 15321
mp 5227 15322 5229
gen 15323
gen 15324
mp 701 15305 15325
intro 15326
= 25 277
imp 15328 89
all 15329
imp 15330 89
imp 15331 695
all 15332
all 15333
imp 698 15334
all 15335
= 25 0
imp 15337 89
all 15338
imp 15339 89
imp 15340 695
all 15341
all 15342
ind 698
imp 373 255
all 15345
imp 15346 89
imp 92 15347
imp 15348 89
imp 15349 89
imp 254 15350
imp 15351 89
spec 693 1 1980
= 70 17
imp 15354 89
all 15355
imp 15356 89
imp 373 373
imp 254 15358
all 15359
imp 15360 89
imp 15357 15361
imp 15362 89
imp 15363 89
imp 434 15364
imp 15365 89
spec 249 5 1980
mp 15340 15367 1980
subst 340 5 0 15368 2478
spec 263 1 1980
subst 15366 0 5 15369 15370
mp 15352 15353 15371
intro 15372
intro 15373
gen 15374
gen 15375
mp 15343 15344 15376
imp 314 2481
= 322 17
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 299 15383
imp 15384 89
imp 320 15385
imp 15386 89
imp 15378 15387
imp 15388 89
imp 15389 89
all 15390
spec 365 1 1980
spec 364 5 15392
imp 12660 89
imp 529 89
all 15395
imp 5503 695
imp 5637 695
all 15398
spec 15399 1 1980
spec 15397 17 15400
spec 367 127 8472
= 128 572
imp 15403 89
all 15404
imp 15405 89
spec 9164 277 9165
mp 15386 1980 1980
intro 15408
intro 15409
mp 15388 1980 15410
intro 15411
dne 15412
mp 320 15413 14834
mp 299 1980 1980
intro 15415
intro 15416
mp 15384 15414 15417
intro 15418
dne 15419
mp 299 15407 15420
mp 15406 15421 1980
mp 8262 15402 15422
mp 1432 15401 15423
imp 798 513
all 15425
imp 15426 89
imp 377 15427
imp 15428 89
imp 15429 89
imp 512 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
spec 15433 1 1980
= 17 127
imp 13456 15437
+ 441 127
= 15439 142
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 598 15444
imp 15445 89
imp 5369 15446
imp 15447 89
imp 15438 15448
imp 15449 89
imp 377 12736
all 15451
imp 15452 89
imp 512 15453
imp 15454 89
imp 15455 89
imp 373 15456
imp 15457 89
imp 15458 15432
imp 15450 15459
= 5 142
imp 13476 15461
+ 3089 17
= 15463 438
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 1631 15468
imp 15469 89
imp 5418 15470
imp 15471 89
imp 15462 15472
imp 15473 89
imp 5422 254
imp 373 15475
all 15476
imp 15477 89
imp 798 15478
imp 15479 89
imp 15480 89
imp 254 15481
imp 15482 89
imp 5422 12736
all 15484
imp 15485 89
imp 512 15486
imp 15487 89
imp 15488 89
imp 798 15489
imp 15490 89
imp 15483 15491
imp 15474 15492
all 15493
imp 13981 653
+ 3028 17
= 15496 127
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 1327 15501
imp 15502 89
imp 8317 15503
imp 15504 89
imp 15495 15505
imp 15506 89
imp 8321 254
imp 373 15508
all 15509
imp 15510 89
imp 5422 15511
imp 15512 89
imp 15513 89
imp 254 15514
imp 15515 89
imp 8321 387
all 15517
imp 15518 89
imp 373 15519
imp 15520 89
imp 15521 89
imp 5422 15522
imp 15523 89
imp 15516 15524
imp 15507 15525
all 15526
all 15527
spec 687 127 1980
spec 15528 17 15529
spec 15494 5 15530
spec 15460 1 15531
mp 674 15532 1980
mp 529 15533 1980
mp 682 15436 15534
intro 15535
mp 15435 1980 15536
intro 15537
gen 15538
mp 15396 15424 15539
intro 15540
dne 15541
mp 15394 1980 15542
intro 15543
gen 15544
mp 15391 15393 15545
intro 15546
dne 15547
mp 695 1980 15548
intro 15549
subst 15366 0 5 14472 15370
mp 15352 15353 15551
intro 15552
mp 695 1980 15553
intro 15554
mp 1929 15550 15555
intro 15556
dne 15557
intro 15558
gen 15559
gen 15560
intro 15561
gen 15562
mp 15336 15377 15563
mp 699 15327 15564
intro 15565
imp 512 12736
all 15567
imp 15568 89
imp 512 15569
imp 15570 89
imp 15571 89
imp 377 15572
imp 15573 89
imp 15574 15432
imp 373 12736
all 15576
imp 15577 89
imp 512 15578
imp 15579 89
imp 15580 89
imp 254 15581
imp 15582 89
imp 12668 15583
all 15584
spec 398 17 1980
spec 15585 127 15586
spec 15575 1 15587
+ 142 441
= 450 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
+ 142 7100
+ 438 3089
= 15597 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15458 15574
imp 15605 15606
+ 438 3091
+ 127 3028
= 15608 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 512 15475
all 15617
imp 15618 89
imp 798 15619
imp 15620 89
imp 15621 89
imp 377 15622
imp 15623 89
imp 15624 15483
imp 15616 15625
all 15626
+ 142 3102
+ 127 9836
= 15628 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 377 15508
all 15637
imp 15638 89
imp 5422 15639
imp 15640 89
imp 15641 89
imp 373 15642
imp 15643 89
imp 15644 15516
imp 15636 15645
all 15646
all 15647
spec 534 127 1980
spec 15648 5 15649
spec 15627 17 15650
spec 15607 1 15651
imp 13456 315
+ 441 5
= 15654 142
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 608 15659
imp 15660 89
imp 5369 15661
imp 15662 89
imp 15653 15663
imp 15664 89
+ 17 7100
= 15666 15598
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15665 15673
imp 339 3000
= 350 438
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 349 15680
imp 15681 89
imp 345 15682
imp 15683 89
imp 15675 15684
imp 15685 89
+ 794 321
= 422 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15686 15694
all 15695
spec 650 17 1980
spec 15696 127 15697
spec 15674 5 15698
mp 674 15699 1980
mp 15596 15652 15700
mp 529 15701 1980
mp 521 15588 15702
intro 15703
intro 15704
gen 15705
gen 15706
gen 15707
gen 15708
mp 688 15566 15709
intro 15710
imp 749 89
all 15712
imp 14735 89
all 15714
imp 15715 89
imp 345 15716
imp 15717 89
imp 559 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
spec 567 17 1980
spec 15723 5 15724
+ 438 474
= 473 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
spec 15731 1 1980
+ 5 70
+ 127 15120
= 15735 15736
spec 642 0 1980
= 422 1
+ 163 17
= 15740 1
* 127 0
+ 142 15742
= 1 15743
= 15743 1
= 15743 143
refl 15736
law 15747
subst 15746 15120 0 15122 15748
subst 15745 7619 127 7623 15749
subst 15744 15736 127 15750 15748
= 5 127
imp 314 15752
+ 321 17
= 15754 142
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 1687 15759
imp 15760 89
imp 320 15761
imp 15762 89
imp 15753 15763
imp 15764 89
imp 14845 89
imp 652 3000
+ 474 5
= 15768 438
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 540 15773
imp 15774 89
imp 658 15775
imp 15776 89
imp 15767 15777
imp 15778 89
imp 15779 739
imp 15766 15780
= 14717 794
imp 15782 89
imp 6362 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 5369 15788
imp 15789 89
imp 14716 15790
imp 15791 89
imp 13456 5931
= 15654 794
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 608 15798
imp 15799 89
imp 5369 15800
imp 15801 89
imp 15793 15802
imp 15803 89
imp 15804 610
imp 15792 15805
all 15806
= 542 1276
imp 15808 89
imp 540 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 320 15814
imp 15815 89
imp 536 15816
imp 15817 89
imp 314 5838
= 322 1276
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 299 15824
imp 15825 89
imp 320 15826
imp 15827 89
imp 15819 15828
imp 15829 89
= 300 794
imp 15830 15831
imp 15818 15832
all 15833
all 15834
spec 638 127 1980
spec 15835 17 15836
spec 15807 1 15837
spec 15781 5 15838
mp 749 15839 1980
mp 15765 15840 1980
subst 15741 127 15736 15751 15841
+ 3037 5
= 1 15740
= 15740 42
refl 350
law 15846
subst 15845 70 3037 8707 15847
subst 15844 350 15843 15848 15847
+ 5 3037
spec 5935 3037 5936
= 422 25
refl 15735
law 15853
subst 15852 70 3037 8707 15854
subst 15739 15850 15843 15851 15855
subst 15739 15843 350 15849 15856
subst 15739 350 15736 15842 15857
mp 15737 15738 15858
intro 15859
mp 644 15734 15860
intro 15861
mp 15733 1980 15862
intro 15863
gen 15864
mp 15713 15725 15865
intro 15866
dne 15867
intro 15868
gen 15869
gen 15870
gen 15871
mp 651 15711 15872
intro 15873
= 13436 438
imp 15875 89
imp 608 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 658 15881
imp 15882 89
imp 13435 15883
imp 15884 89
imp 15779 546
imp 15885 15886
imp 658 15887
imp 15804 613
imp 15792 15889
imp 5369 15890
all 15891
imp 15831 89
imp 299 15893
imp 15894 89
imp 15830 15895
imp 15818 15896
imp 320 15897
all 15898
all 15899
spec 632 127 1980
spec 15900 17 15901
spec 15892 5 15902
spec 15888 1 15903
mp 320 15904 14834
mp 553 15905 1980
mp 333 15906 1980
mp 301 1980 1980
intro 15908
intro 15909
mp 303 15907 15910
intro 15911
dne 15912
mp 301 1980 15913
intro 15914
= 1491 1
mp 316 1980 1980
intro 15917
intro 15918
mp 332 1980 15919
intro 15920
dne 15921
mp 314 15922 1980
spec 3 1 1980
= 1491 13
= 541 1
= 541 3037
refl 69
law 15928
subst 15927 17 0 1980 15929
subst 15926 841 0 14792 15930
refl 300
law 15932
subst 15925 69 0 15931 15933
subst 15916 2 1 15924 15934
subst 15916 1 127 15923 15935
mp 301 1980 15936
intro 15937
mp 780 15915 15938
intro 15939
dne 15940
intro 15941
intro 15942
gen 15943
gen 15944
gen 15945
gen 15946
mp 639 15874 15947
intro 15948
mp 320 14821 1980
= 1491 142
imp 15951 89
imp 662 15952
imp 15953 89
= 663 438
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
imp 662 15959
imp 15960 89
imp 598 15956
imp 15962 89
+ 1038 1
= 15964 794
imp 15965 89
imp 6362 15966
imp 15967 89
imp 653 89
imp 11756 15969
= 13458 794
imp 15971 89
imp 6362 15972
imp 15973 89
= 142 5
imp 15975 616
imp 15976 89
imp 15974 15977
imp 14867 15978
spec 14894 1 14942
spec 15979 17 15980
mp 14858 15981 1980
mp 15963 15982 1980
mp 653 1980 1980
intro 15984
intro 15985
mp 15970 15983 15986
intro 15987
dne 15988
subst 15968 5 17 15989 1980
intro 15990
mp 598 1980 1980
mp 15955 15992 1980
intro 15993
mp 15963 15991 15994
mp 604 1980 15995
intro 15996
gen 15997
mp 15957 1980 15998
intro 15999
dne 16000
intro 16001
mp 15958 1980 1980
intro 16003
intro 16004
mp 15960 1980 16005
intro 16006
dne 16007
mp 15958 16002 16008
intro 16009
mp 662 1980 1980
intro 16011
intro 16012
mp 15960 1980 16013
intro 16014
dne 16015
mp 662 16010 16016
intro 16017
imp 652 15461
imp 658 15961
imp 16020 89
imp 16019 16021
mp 16020 1980 1980
intro 16023
intro 16024
mp 16022 1980 16025
intro 16026
dne 16027
mp 658 16028 1980
mp 15961 16018 16029
intro 16030
mp 543 16031 14983
intro 16032
mp 540 16033 14991
intro 16034
mp 546 16035 1980
mp 15954 1980 16036
intro 16037
gen 16038
mp 548 15950 16039
intro 16040
dne 16041
intro 16042
intro 16043
intro 16044
gen 16045
gen 16046
gen 16047
gen 16048
mp 633 15949 16049
intro 16050
spec 270 142 1980
imp 5287 269
imp 6136 16053
spec 2031 183 2032
spec 16054 142 16055
imp 112 275
spec 190 0 1980
spec 16057 17 16058
mp 14827 16059 14829
mp 6132 16056 16060
intro 15992
intro 16062
mp 603 1980 16063
intro 16064
dne 16065
mp 598 16061 16066
mp 5369 16052 16067
= 142 17
imp 614 89
imp 16069 16070
imp 16071 89
= 573 6
imp 16073 89
all 16074
imp 16075 89
* 208 142
+ 16077 127
= 16078 794
imp 16079 89
imp 16076 16080
imp 16081 89
* 208 17
+ 16083 5
= 16084 794
imp 16085 89
imp 188 16086
imp 16087 89
imp 4911 11534
imp 4755 16089
spec 229 142 1980
spec 16090 17 16091
= 594 183
imp 16093 89
all 16094
imp 16095 89
+ 8219 17
= 16097 1276
+ 58 142
= 16099 1276
imp 16100 1432
imp 16098 16101
imp 16096 16102
= 573 277
imp 16104 89
all 16105
imp 16106 89
+ 9453 127
= 16108 1328
+ 9972 438
= 16110 1328
imp 16111 219
imp 16109 16112
imp 16107 16113
all 16114
= 3292 572
imp 16116 89
all 16117
imp 16118 89
+ 1866 142
= 16120 1670
= 1073 1670
imp 16122 219
imp 16121 16123
imp 16119 16124
all 16125
all 16126
= 580 2610
= 583 2610
imp 16129 219
imp 16128 16130
imp 578 16131
all 16132
all 16133
all 16134
all 16135
spec 592 794 1980
spec 16136 1 16137
spec 12102 5 16138
spec 16127 127 16139
spec 16115 17 16140
spec 16103 142 16141
mp 188 16142 1980
mp 16085 16143 1980
mp 16079 16144 1980
mp 15191 16092 16145
= 3292 183
imp 16147 89
all 16148
imp 16149 89
+ 5954 142
= 16151 1276
+ 58 17
= 16153 1276
imp 16154 4911
imp 16152 16155
imp 16150 16156
= 5036 277
imp 16158 89
all 16159
imp 16160 89
+ 9453 438
= 16162 1328
+ 9972 127
= 16164 1328
imp 16165 219
imp 16163 16166
imp 16161 16167
all 16168
= 4171 572
imp 16170 89
all 16171
imp 16172 89
+ 1866 794
= 16174 1670
imp 16175 16123
imp 16173 16176
all 16177
all 16178
spec 12102 127 16138
spec 16179 5 16180
spec 16169 142 16181
spec 16157 17 16182
mp 16076 16183 1980
mp 16079 16184 1980
mp 16085 16185 1980
mp 6069 16146 16186
mp 16069 1980 16187
+ 16077 5
= 16078 16189
= 6568 42
imp 16191 16069
spec 12024 5 12025
spec 16192 16077 16193
= 16151 1
= 16097 16153
subst 5931 142 17 16187 5933
refl 16084
law 16198
subst 16196 17 142 16197 16199
= 1 16097
subst 16201 16084 794 1980 16199
subst 4212 16084 16189 16200 16202
subst 16195 794 16189 16203 1980
mp 16190 16194 16204
mp 614 16188 16205
intro 16206
intro 16207
mp 16085 1980 1980
intro 16209
intro 16210
mp 16087 1980 16211
intro 16212
dne 16213
mp 16085 16208 16214
intro 16215
mp 188 1980 1980
intro 16217
intro 16218
mp 16087 1980 16219
intro 16220
dne 16221
mp 188 16216 16222
intro 16223
+ 1375 17
= 16225 1276
imp 16226 89
imp 3862 16227
imp 16228 89
subst 16229 438 208 1980 1980
mp 16088 16224 16230
intro 16231
mp 16079 1980 1980
intro 16233
intro 16234
mp 16081 1980 16235
intro 16236
dne 16237
mp 16079 16232 16238
intro 16239
mp 16076 1980 1980
intro 16241
intro 16242
mp 16081 1980 16243
intro 16244
dne 16245
mp 16076 16240 16246
intro 16247
= 3292 5
imp 16249 89
all 16250
imp 16251 89
+ 2563 142
= 16253 1276
imp 16254 89
imp 16252 16255
imp 16256 89
subst 16257 438 208 1980 1980
mp 16082 16248 16258
mp 16072 1980 16259
intro 16260
gen 16261
mp 13794 16068 16262
intro 16263
dne 16264
intro 16265
intro 16266
gen 16267
gen 16268
gen 16269
gen 16270
gen 16271
gen 16272
mp 626 16051 16273
intro 16274
s 12028
+ 16276 1
= 16277 12028
imp 16278 89
all 16279
imp 16280 89
spec 196 580 1980
+ 12046 1
= 16283 12028
imp 16284 89
all 16285
imp 16286 89
= 16277 12046
imp 16288 89
all 16289
imp 16290 89
+ 11350 438
s 16292
+ 16293 1
* 1271 17
+ 16295 142
= 16294 16296
imp 16297 89
all 16298
imp 16299 89
+ 16296 1
= 16301 5
imp 16302 89
all 16303
imp 16304 89
= 16294 5
imp 16306 89
all 16307
imp 16308 89
imp 16305 16309
imp 16300 16310
* 2257 142
+ 16312 794
s 16313
+ 16314 1
= 16315 17
imp 16316 89
all 16317
imp 16318 89
= 16315 5
imp 16320 89
all 16321
imp 16322 89
imp 123 16323
imp 16319 16324
all 16325
s 580
spec 140 16327 1980
spec 16326 583 16328
spec 16311 580 16329
+ 9840 574
+ 16331 1
= 16332 12046
imp 16333 89
all 16334
imp 16335 89
= 16277 16331
imp 16337 89
all 16338
imp 16339 89
+ 11350 1271
= 16294 16341
imp 16342 89
all 16343
imp 16344 89
+ 16341 1
= 16346 5
imp 16347 89
all 16348
imp 16349 89
imp 16350 16309
imp 16345 16351
+ 579 572
spec 16326 16353 16328
spec 16352 583 16354
+ 9840 572
+ 16356 1
= 16357 16331
imp 16358 89
all 16359
imp 16360 89
= 16277 16356
imp 16362 89
all 16363
imp 16364 89
+ 11350 574
= 16294 16366
imp 16367 89
all 16368
imp 16369 89
+ 16366 1
= 16371 5
imp 16372 89
all 16373
imp 16374 89
imp 16375 16309
imp 16370 16376
+ 579 277
spec 16326 16378 16328
spec 16377 16353 16379
= 16327 16378
= 16276 1
imp 16382 16309
spec 125 16327 1980
spec 16383 16378 16384
= 1 16356
addS 579 127
law 16387
refl 16378
law 16389
subst 16386 16378 16327 16388 16390
mp 16381 16385 16391
mp 16365 16380 16392
+ 9840 1
= 16394 9840
imp 16395 89
all 16396
imp 16397 89
+ 11350 1
= 16399 11350
imp 16400 89
all 16401
imp 16402 89
+ 11350 5
= 16371 16404
imp 16405 89
all 16406
imp 16407 89
imp 16252 16408
imp 16403 16409
+ 16312 1
= 16411 16312
imp 16412 89
all 16413
imp 16414 89
+ 16312 17
+ 16416 1
+ 16312 5
= 16417 16418
imp 16419 89
all 16420
imp 16421 89
imp 123 16422
imp 16415 16423
all 16424
+ 4285 1
= 16426 127
imp 16427 89
all 16428
imp 16429 89
+ 4285 17
+ 16431 1
= 16432 150
imp 16433 89
all 16434
imp 16435 89
imp 123 16436
imp 16430 16437
all 16438
all 16439
spec 159 579 1980
spec 16440 579 16441
spec 16425 277 16442
spec 16410 572 16443
spec 107 579 1980
mp 16398 16444 16445
mp 578 16446 1980
mp 16361 16393 16447
mp 16340 16355 16448
+ 1348 1
= 16450 12046
imp 16451 89
all 16452
imp 16453 89
= 16332 1348
imp 16455 89
all 16456
imp 16457 89
= 16346 16295
imp 16459 89
all 16460
imp 16461 89
+ 16295 1
= 16463 5
imp 16464 89
all 16465
imp 16466 89
imp 16467 16350
imp 16462 16468
+ 16312 2257
+ 16470 1
= 16471 17
imp 16472 89
all 16473
imp 16474 89
= 16471 5
imp 16476 89
all 16477
imp 16478 89
imp 123 16479
imp 16475 16480
all 16481
spec 140 16353 1980
spec 16482 582 16483
spec 16469 583 16484
* 574 183
+ 16486 1
= 16487 1348
imp 16488 89
all 16489
imp 16490 89
= 16332 16486
imp 16492 89
all 16493
imp 16494 89
* 1271 277
= 16346 16496
imp 16497 89
all 16498
imp 16499 89
+ 16496 1
= 16501 5
imp 16502 89
all 16503
imp 16504 89
imp 16505 16350
imp 16500 16506
* 572 6
spec 16482 16508 16483
spec 16507 582 16509
= 16353 16508
= 16331 1
imp 16512 16350
spec 125 16353 1980
spec 16513 16508 16514
= 1 16486
mulS 572 5
law 16517
refl 16508
law 16519
subst 16516 16508 16353 16518 16520
mp 16511 16515 16521
mp 16495 16510 16522
= 16501 2536
imp 16524 89
all 16525
imp 16526 89
imp 3862 16527
imp 11349 16528
= 4171 2257
imp 16530 89
all 16531
imp 16532 89
* 2257 17
+ 16534 1
= 16535 2630
imp 16536 89
all 16537
imp 16538 89
imp 123 16539
imp 16533 16540
all 16541
= 4184 127
imp 16543 89
all 16544
imp 16545 89
* 2570 17
+ 16547 1
= 16548 163
imp 16549 89
all 16550
imp 16551 89
imp 123 16552
imp 16546 16553
all 16554
all 16555
spec 172 572 1980
spec 16556 572 16557
spec 16542 6 16558
spec 16529 1 16559
mp 11345 16560 11383
mp 201 16561 1980
mp 16491 16523 16562
mp 16458 16485 16563
= 583 583
spec 16452 17 1980
mp 16565 16566 12160
intro 16567
mp 16454 16564 16568
mp 16336 16449 16569
mp 16291 16330 16570
= 583 580
= 12046 1
imp 16573 16305
spec 125 583 1980
spec 16574 580 16575
= 1 12028
refl 580
law 16578
subst 16577 580 438 1980 16579
subst 16573 438 580 16580 1980
mp 16572 16576 16581
mp 16287 16571 16582
mp 16281 16282 16583
intro 16584
spec 570 1 1980
spec 569 5 16586
mp 1930 16587 1980
mp 201 16585 16588
intro 16589
dne 16590
intro 16591
intro 16592
intro 16593
gen 16594
gen 16595
gen 16596
gen 16597
gen 16598
gen 16599
mp 593 16275 16600
intro 16601
imp 2481 89
spec 224 5 8470
imp 1402 1398
spec 221 5 1980
spec 16605 1 16606
mp 215 16607 1980
mp 219 16604 16608
spec 15166 1 15167
subst 2481 1 5 1980 2498
mp 119 16610 16611
mp 123 1980 16612
intro 16613
mp 16603 16609 16614
intro 16615
gen 16616
gen 16617
mp 571 16602 16618
intro 16619
= 300 142
imp 16621 89
imp 299 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 269 16630
spec 312 5 1980
spec 16631 1 16632
mp 269 16633 15110
imp 15713 89
imp 613 89
all 16636
imp 16637 89
imp 658 16638
imp 16639 89
imp 14603 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
spec 16643 5 1980
imp 546 15885
imp 613 15792
all 16648
imp 15895 15818
all 16650
all 16651
spec 557 127 1980
spec 16652 17 16653
spec 16649 5 16654
spec 16647 1 16655
mp 304 16656 1980
mp 553 16646 16657
intro 16658
mp 16645 1980 16659
intro 16660
gen 16661
mp 306 1980 16662
intro 16663
dne 16664
mp 16635 1980 16665
intro 16666
gen 16667
mp 309 16634 16668
intro 16669
dne 16670
mp 566 1980 16671
intro 16672
imp 206 831
* 5 0
+ 16675 1
= 16676 17
imp 16677 89
imp 349 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 269 16683
imp 16684 89
imp 16674 16685
imp 16686 89
spec 564 0 1980
intro 2064
mp 16674 1980 16689
imp 269 2047
spec 204 0 1980
spec 16691 1 16692
mp 269 16693 1980
mp 2046 16694 15053
intro 16695
dne 16696
intro 16697
mp 16684 16690 16698
intro 16699
mp 16687 16688 16700
intro 16701
mp 566 1980 16702
intro 16703
mp 207 16673 16704
intro 16705
dne 16706
gen 16707
gen 16708
mp 568 16620 16709
intro 16710
spec 16691 17 16692
imp 201 269
imp 10852 16713
spec 2031 208 2032
spec 16714 17 16715
spec 16057 1 16058
mp 112 16717 2052
mp 275 16716 16718
mp 303 1980 15417
intro 16720
dne 16721
mp 299 16719 16722
mp 320 16712 16723
subst 315 17 0 1980 3008
mp 14822 16724 16725
intro 16726
dne 16727
intro 16728
mp 536 1980 16729
spec 547 1 1980
mp 304 16731 1980
intro 16732
intro 16733
mp 550 16730 16734
intro 16735
intro 16736
gen 16737
gen 16738
gen 16739
gen 16740
mp 558 16711 16741
intro 16742
+ 127 69
+ 0 70
= 16744 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
spec 436 1 1980
spec 435 5 16753
+ 142 69
= 16755 16745
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
+ 142 70
= 16744 16763
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
+ 142 163
+ 438 321
= 16771 16772
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
+ 438 163
+ 17 321
= 16780 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
= 16771 16781
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16788 16795
imp 16779 16796
+ 438 472
= 16798 484
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
= 16798 475
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 482 16812
imp 16805 16813
all 16814
spec 470 1 1980
spec 469 5 16816
spec 16815 17 16817
spec 16797 0 16818
+ 127 70
= 16755 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
= 422 16772
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16788 16834
spec 494 1 1980
spec 493 17 16836
spec 16835 5 16837
+ 438 7100
+ 17 3089
= 16839 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 16788
imp 974 16848
+ 127 3091
+ 17 3028
= 16850 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 482
imp 12700 16859
all 16860
spec 504 1 1980
spec 503 127 16862
spec 16861 17 16863
spec 16849 5 16864
mp 518 1980 1980
intro 16866
intro 16867
mp 520 1980 16868
intro 16869
dne 16870
mp 517 16871 12638
intro 16872
dne 16873
mp 377 16865 16874
mp 449 16875 1980
mp 16827 16838 16876
mp 16770 16819 16877
spec 507 1 1980
spec 506 17 16879
mp 520 1980 12645
intro 16881
dne 16882
mp 373 16880 16883
mp 16762 16878 16884
mp 16752 16754 16885
mp 254 1980 16886
mp 377 1980 16874
imp 798 373
imp 512 16889
all 16890
imp 16891 89
imp 974 16892
imp 16893 89
imp 16894 89
imp 860 16895
mp 16894 1980 1980
intro 16897
intro 16898
mp 16896 1980 16899
intro 16900
dne 16901
mp 16891 1980 1980
intro 16903
intro 16904
mp 16893 16902 16905
intro 16906
dne 16907
spec 16890 1 16908
+ 438 69
= 16910 16745
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
spec 435 127 16753
= 16910 16763
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
+ 794 163
= 16926 16772
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
= 16926 16781
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16788 16940
imp 16933 16941
+ 1276 472
= 16943 484
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
= 16943 475
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 482 16957
imp 16950 16958
all 16959
spec 469 127 16816
spec 16960 17 16961
spec 16942 0 16962
+ 438 70
= 16755 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
spec 16835 127 16837
= 15608 16851
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 16788
imp 12726 16980
+ 127 3102
+ 17 9836
= 16982 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 482
imp 12999 16991
all 16992
spec 503 142 16862
spec 16993 17 16994
spec 16981 127 16995
mp 512 16996 1980
+ 142 3089
= 16839 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
+ 794 3091
= 17006 16851
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
+ 17 3091
+ 794 3028
= 17014 17015
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17013 17022
+ 17 3102
= 17024 15629
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 16990 17031
all 17032
spec 494 142 1980
spec 17033 127 17034
spec 17023 17 17035
mp 17005 17036 1980
mp 15605 16997 17037
mp 16971 16972 17038
mp 16925 16963 17039
mp 373 16880 1980
mp 16762 17040 17041
mp 16917 16918 17042
mp 377 16909 17043
mp 512 17044 1980
intro 17045
intro 17046
gen 17047
mp 523 16888 17048
intro 17049
mp 526 16887 17050
intro 17051
intro 17052
intro 17053
gen 17054
gen 17055
gen 17056
gen 17057
mp 535 16743 17058
intro 17059
+ 0 474
= 473 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
+ 17 15742
= 17069 423
imp 17070 89
all 17071
imp 17072 89
spec 17066 0 1980
+ 5 15120
= 17075 16745
spec 17071 1 1980
= 17069 1
+ 0 163
= 1 17079
= 17079 1
+ 0 3037
spec 3 3037 1980
= 17079 2
refl 16745
law 17085
subst 17084 70 3037 8707 17086
subst 17081 17082 3037 17083 17087
subst 17080 16745 3037 17088 17086
subst 15113 3037 16745 17089 8707
subst 615 70 16745 17090 15126
= 17069 25
refl 17075
law 17093
subst 17092 15120 0 15122 17094
subst 17078 9197 5 9203 17095
subst 17078 5 16745 17091 17096
mp 17076 17077 17097
intro 17098
mp 17073 17074 17099
intro 17100
mp 17068 1980 17101
intro 17102
gen 17103
mp 433 1980 17104
intro 17105
dne 17106
intro 17107
gen 17108
gen 17109
mp 508 17060 17110
intro 17111
+ 127 3089
= 15597 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
+ 142 3028
= 15608 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
+ 794 3102
+ 438 9836
= 17129 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
* 1276 541
+ 438 17138
= 17139 17121
imp 17140 89
all 17141
imp 17142 89
spec 17135 69 1980
* 794 69
+ 142 17145
+ 127 13572
= 17146 17147
spec 17141 70 1980
= 17139 1
* 12388 5
+ 142 17151
* 13418 17
+ 438 17153
= 17154 1
+ 438 12388
= 17156 1
= 15597 1
+ 127 13427
* 13418 5
+ 142 17160
= 17161 1
* 1 6468
+ 17163 127
* 1276 163
+ 142 17165
= 1 17166
= 17166 1
+ 127 17163
spec 7020 17163 7021
= 17166 143
= 17165 1
* 794 3037
* 1276 7249
= 17174 1
* 1 12388
* 5 13418
= 17177 59
spec 3029 17 3030
refl 17176
law 17180
subst 17178 12388 6468 17179 17181
* 2657 17
spec 3086 17 3087
* 3089 17
* 3091 127
= 17186 1375
refl 17185
law 17188
subst 17187 3089 2657 3094 17189
= 1 17186
spec 3101 17 3108
subst 17191 17185 17173 17192 17189
subst 17175 17185 17183 17190 17193
subst 17175 17183 17176 17184 17194
subst 17175 17176 17163 17182 17195
= 17165 3028
refl 13572
law 17198
subst 17197 70 3037 8707 17199
subst 17172 17173 17163 17196 17200
refl 17147
law 17202
subst 17171 13572 17163 17201 17203
subst 17168 17169 17164 17170 17204
subst 17167 17147 17164 17205 17203
= 17161 143
= 17160 1
* 6976 5
= 17209 1
* 17 2657
* 127 1277
= 17212 1
* 3037 794
spec 8699 794 8700
* 70 794
* 163 1276
= 17217 2711
refl 17216
law 17219
subst 17218 70 3037 8707 17220
= 1 17217
spec 3063 794 8712
subst 17222 17216 17211 17223 17220
subst 17213 17216 17214 17221 17224
subst 17213 17214 17163 17215 17225
* 127 3091
= 17227 321
refl 13561
law 17229
subst 17228 3089 2657 3094 17230
* 6976 1
* 127 3028
= 17232 17233
spec 7503 794 7504
spec 17234 1 17235
subst 17210 13561 17211 17231 17236
subst 17210 17211 17163 17226 17237
= 17160 64
refl 13427
law 17240
subst 17239 12388 6468 17179 17241
subst 17208 13560 17163 17238 17242
refl 17159
law 17244
subst 17207 13427 17163 17243 17245
subst 17162 17169 17164 17170 17246
subst 17162 17164 17147 17206 17247
+ 142 64
= 15597 17249
= 1 13418
refl 12388
law 17252
subst 17251 12388 438 1980 17253
refl 442
law 17255
subst 17250 438 12388 17254 17256
subst 17158 17159 17147 17248 17257
subst 17157 442 17147 17258 1980
+ 438 3037
= 17154 17260
refl 17152
law 17262
subst 17261 12388 438 1980 17263
subst 17155 440 17147 17259 17264
* 5 6468
+ 17266 142
= 1 17154
+ 142 17266
spec 6796 17266 6797
= 17154 4739
= 17153 1
* 6468 5
* 6976 17
= 17274 1
* 17 1178
* 127 3004
= 17277 1
* 3018 794
spec 8721 794 8722
* 69 794
* 541 1276
= 17282 2711
refl 17281
law 17284
subst 17283 69 3018 8854 17285
= 1 17282
spec 8995 794 8996
subst 17287 17281 17276 17288 17285
subst 17278 17281 17279 17286 17289
subst 17278 17279 17266 17280 17290
* 17 7100
* 127 13816
= 17293 321
refl 17292
law 17295
subst 17294 7100 1178 13911 17296
spec 17234 5 17235
subst 17275 17292 17276 17297 17298
subst 17275 17276 17266 17291 17299
= 17153 3037
refl 17151
law 17302
subst 17301 12388 6468 17179 17303
subst 17272 17273 17266 17300 17304
subst 17271 17151 17266 17305 17263
subst 17155 17269 17267 17270 17306
subst 17268 17152 17267 17307 17263
= 17139 4739
= 17138 1
* 794 3018
* 1276 818
= 17312 1
* 5 12388
* 17 13418
= 17315 70
refl 17314
law 17317
subst 17316 12388 6468 17179 17318
* 1178 17
spec 3118 17 3119
* 7100 17
* 13816 127
= 17323 1375
refl 17322
law 17325
subst 17324 7100 1178 13911 17326
= 1 17323
spec 13933 17 13934
subst 17328 17322 17311 17329 17326
subst 17313 17322 17320 17327 17330
subst 17313 17320 17314 17321 17331
subst 17313 17314 17266 17319 17332
= 17138 3028
refl 17145
law 17335
subst 17334 69 3018 8854 17336
subst 17310 17311 17266 17333 17337
refl 17146
law 17339
subst 17309 17145 17266 17338 17340
subst 17150 17269 17267 17270 17341
subst 17150 17267 17152 17308 17342
subst 17150 17152 17147 17265 17343
mp 17148 17149 17344
intro 17345
mp 17143 17144 17346
intro 17347
mp 17137 1980 17348
intro 17349
gen 17350
mp 445 1980 17351
intro 17352
dne 17353
mp 17128 1980 17354
intro 17355
gen 17356
mp 448 1980 17357
intro 17358
dne 17359
mp 17120 1980 17360
intro 17361
gen 17362
mp 498 1980 17363
intro 17364
dne 17365
intro 17366
intro 17367
gen 17368
gen 17369
gen 17370
gen 17371
mp 505 17112 17372
intro 17373
spec 15603 1 1980
= 475 473
spec 15591 5 1980
+ 142 13616
= 1 17378
refl 473
law 17380
subst 17379 473 475 1980 17381
mp 17376 17377 17382
intro 17383
mp 15593 17375 17384
intro 17385
mp 15605 1980 17386
intro 17387
gen 17388
mp 478 1980 17389
intro 17390
dne 17391
mp 15596 1980 17392
intro 17393
gen 17394
mp 481 1980 17395
intro 17396
dne 17397
intro 17398
gen 17399
gen 17400
gen 17401
mp 495 17374 17402
intro 17403
= 16839 17113
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
= 17006 17121
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
+ 1276 3102
= 17419 17130
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
+ 1328 13860
* 1670 1
+ 794 17428
= 17427 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
* 1328 148
+ 1276 17437
= 17438 17130
imp 17439 89
all 17440
imp 17441 89
spec 17434 150 1980
* 1276 150
+ 794 17444
* 1276 25
+ 142 17446
= 17445 17447
spec 17440 25 1980
= 17438 1
+ 794 13418
+ 17451 3091
* 1328 142
+ 1276 17453
+ 17454 13894
= 17455 1
+ 438 13816
+ 17457 3091
+ 794 13823
+ 17459 13894
= 17460 1
+ 15608 13816
+ 794 13894
+ 17463 13823
= 17464 1
+ 17121 13816
+ 438 3102
+ 17467 13823
= 17468 1
+ 3004 142
+ 2711 17470
* 1328 150
+ 438 17472
= 1 17473
= 17473 1
+ 2711 3004
+ 142 17476
+ 1329 13833
+ 438 17478
= 17479 1
+ 142 3004
+ 2711 17481
+ 438 13833
+ 1329 17483
+ 1329 1
= 17484 17485
spec 6796 3004 6797
refl 17482
law 17488
subst 17486 17481 17470 17487 17489
+ 438 17485
+ 1329 4739
= 17491 17492
+ 794 8
+ 5 4751
= 17494 17495
all 17496
spec 34 142 1980
spec 17497 2711 17498
spec 17493 3004 17499
subst 17480 17482 17471 17490 17500
= 17473 4739
= 17472 1
* 1276 42
+ 5 127
* 1328 17505
= 17506 1
+ 3028 13816
+ 3102 13823
= 17509 1
+ 2711 13816
+ 1329 13823
= 17512 17485
refl 17511
law 17514
subst 17513 13816 3004 13853 17515
+ 1 13823
= 17509 17517
spec 13841 1 13842
refl 17508
law 17520
subst 17518 3028 2711 17519 17521
subst 17510 17511 17476 17516 17522
* 1328 8
+ 3102 9836
= 17524 17525
* 1670 8
+ 13860 17428
= 17527 17528
all 17529
spec 74 1276 1980
spec 17530 1 17531
spec 17526 17 17532
subst 17507 17508 17476 17523 17533
= 17472 9836
spec 5028 1 5029
refl 17446
law 17537
subst 17535 25 42 17536 17538
subst 17503 17504 17476 17534 17539
refl 17447
law 17541
subst 17502 17446 17476 17540 17542
subst 17475 17477 17471 17501 17543
subst 17474 17447 17471 17544 17542
+ 2711 142
+ 17546 3004
+ 1329 438
+ 17548 13833
= 17549 1
+ 17548 1
= 17551 17492
+ 13062 5
+ 17553 1
+ 13062 8
= 17554 17555
all 17556
spec 23 2711 1980
spec 17557 142 17558
spec 17552 3004 17559
subst 17550 17482 17471 17490 17560
+ 17546 13816
+ 17548 13823
= 17563 17551
refl 17562
law 17565
subst 17564 13816 3004 13853 17566
= 17468 17517
= 17467 1
+ 142 2711
spec 6796 2711 6797
= 17467 4739
refl 17121
law 17573
subst 17572 3028 2711 17519 17574
subst 17569 17570 17546 17571 17575
refl 17466
law 17577
subst 17568 17121 17546 17576 17578
subst 17469 17562 17547 17567 17579
subst 17469 17547 17471 17561 17580
subst 17469 17471 17447 17545 17581
= 17464 17517
refl 17462
law 17584
subst 17583 15608 17121 1980 17585
subst 17465 17466 17447 17582 17586
+ 3004 438
+ 1277 17588
= 1 17464
+ 1277 438
+ 17591 3004
+ 13032 794
+ 17593 13833
= 17594 1
+ 438 3004
+ 1277 17596
+ 794 13833
+ 13032 17598
+ 13032 1
= 17599 17600
spec 6726 3004 6727
refl 17597
law 17603
subst 17601 17596 17588 17602 17604
+ 17593 1
+ 13032 4751
= 17606 17607
* 127 1670
+ 17609 5
+ 17610 1
+ 17609 8
= 17611 17612
all 17613
spec 23 1277 1980
spec 17614 438 17615
spec 17608 3004 17616
subst 17595 17597 17589 17605 17617
+ 17591 13816
+ 17593 13823
= 17620 17606
refl 17619
law 17622
subst 17621 13816 3004 13853 17623
= 17463 1
+ 438 1277
spec 6726 1277 6727
= 17463 4751
refl 15608
law 17629
subst 17628 3091 1277 13897 17630
subst 17625 17626 17591 17627 17631
subst 17583 15608 17591 17632 17585
subst 17465 17619 17592 17624 17633
subst 17465 17592 17589 17618 17634
subst 17590 17462 17589 17635 17585
+ 17588 1277
+ 13833 794
+ 17638 13032
= 17639 1
+ 3004 17591
+ 13833 17600
+ 13833 1
+ 13032 17643
= 17642 17644
* 142 1670
+ 17646 8
+ 17646 1
+ 5 17648
= 17647 17649
all 17650
spec 34 3004 1980
spec 17651 1277 17652
spec 17645 438 17653
+ 3004 17626
+ 794 13032
+ 13833 17656
= 17657 17643
refl 17655
law 17659
subst 17658 17626 17591 17627 17660
+ 17638 1
+ 13833 4751
= 17662 17663
+ 17646 5
+ 17665 1
= 17666 17647
all 17667
spec 23 3004 1980
spec 17668 438 17669
spec 17664 1277 17670
subst 17640 17655 17641 17661 17671
subst 17640 17641 17589 17654 17672
+ 17588 3091
+ 17638 13894
= 17675 17662
refl 17674
law 17677
subst 17676 3091 1277 13897 17678
+ 1 13894
= 17460 17680
= 17459 1
= 17459 4751
refl 17457
law 17684
subst 17683 13816 3004 13853 17685
subst 17682 17596 17588 17602 17686
refl 17458
law 17688
subst 17681 17457 17588 17687 17689
subst 17461 17674 17637 17679 17690
subst 17461 17637 17589 17673 17691
subst 17461 17589 17462 17636 17692
subst 17461 17462 17447 17587 17693
= 17455 17680
refl 17452
law 17696
subst 17695 17451 17457 1980 17697
subst 17456 17458 17447 17694 17698
+ 6976 794
+ 1277 17700
= 1 17455
+ 17700 1277
* 142 1328
+ 17704 1276
+ 17705 13032
= 17706 1
+ 1277 794
+ 6976 17708
+ 17704 17600
+ 17704 1
+ 13032 17711
= 17710 17712
* 438 1670
+ 17714 8
+ 17714 1
+ 5 17716
= 17715 17717
all 17718
spec 34 6976 1980
spec 17719 1277 17720
spec 17713 794 17721
+ 794 1277
+ 6976 17723
+ 1276 13032
+ 17704 17725
= 17726 17711
+ 1 1276
= 4766 17728
spec 15 794 1980
spec 17729 1277 17730
refl 17724
law 17732
subst 17727 17723 17708 17731 17733
+ 17705 1
+ 17704 4766
= 17735 17736
+ 17714 5
+ 17738 1
= 17739 17715
all 17740
spec 23 6976 1980
spec 17741 794 17742
spec 17737 1277 17743
subst 17707 17724 17709 17734 17744
subst 17707 17709 17701 17722 17745
+ 17700 3091
+ 17705 13894
= 17748 17735
refl 17747
law 17750
subst 17749 3091 1277 13897 17751
= 17454 1
+ 794 6976
spec 17729 6976 17730
= 17454 4766
spec 13841 127 13842
refl 17451
law 17758
subst 17756 13418 6976 17757 17759
subst 17753 17754 17700 17755 17760
subst 17695 17451 17700 17761 17697
subst 17456 17747 17703 17752 17762
subst 17456 17703 17701 17746 17763
subst 17702 17452 17701 17764 17697
+ 1277 6976
+ 794 17766
+ 13032 17704
+ 1276 17768
= 17769 1
+ 1277 17754
+ 1276 17704
+ 13032 17772
= 17773 17600
refl 17771
law 17775
subst 17774 17754 17700 17755 17776
+ 1276 17600
+ 13032 4766
= 17778 17779
+ 1328 8
+ 5 4782
= 17781 17782
all 17783
spec 34 794 1980
spec 17784 1277 17785
spec 17780 6976 17786
subst 17770 17771 17701 17777 17787
= 17438 4766
= 17437 1
* 1276 17505
+ 17 142
* 1328 17792
= 17793 1
+ 3091 13418
+ 13894 17453
= 17796 1
+ 1277 13418
+ 13032 17453
= 17799 17600
refl 17798
law 17801
subst 17800 13418 6976 17757 17802
+ 1 17453
= 17796 17804
refl 17795
law 17806
subst 17805 3091 1277 13897 17807
subst 17797 17798 17766 17803 17808
* 1328 25
+ 13894 9836
= 17810 17811
spec 17530 5 17531
spec 17812 127 17813
subst 17794 17795 17766 17809 17814
= 17437 9836
spec 7020 5 7021
refl 17444
law 17818
subst 17816 150 17505 17817 17819
subst 17790 17791 17766 17815 17820
refl 17445
law 17822
subst 17789 17444 17766 17821 17823
subst 17450 17767 17701 17788 17824
subst 17450 17701 17452 17765 17825
subst 17450 17452 17447 17699 17826
mp 17448 17449 17827
intro 17828
mp 17442 17443 17829
intro 17830
mp 17436 1980 17831
intro 17832
gen 17833
mp 17124 1980 17834
intro 17835
dne 17836
mp 17426 1980 17837
intro 17838
gen 17839
mp 17127 1980 17840
intro 17841
dne 17842
mp 17418 1980 17843
intro 17844
gen 17845
mp 445 1980 17846
intro 17847
dne 17848
mp 17411 1980 17849
intro 17850
gen 17851
mp 448 1980 17852
intro 17853
dne 17854
intro 17855
intro 17856
gen 17857
gen 17858
gen 17859
gen 17860
mp 471 17404 17861
intro 17862
+ 127 161
= 474 17864
imp 17865 89
all 17866
imp 17867 89
= 474 161
imp 17869 89
all 17870
imp 17871 89
= 441 4829
imp 17873 89
all 17874
imp 17875 89
imp 17876 13166
imp 892 17877
= 3089 18
imp 17879 89
all 17880
imp 17881 89
imp 17882 13475
imp 13087 17883
all 17884
spec 420 127 1980
spec 17885 17 17886
spec 17878 163 17887
= 163 163
spec 17870 5 1980
mp 17889 17890 14775
intro 17891
mp 17872 17888 17892
= 321 422
spec 17866 1 1980
= 472 1
= 1 17864
refl 422
law 17898
subst 17897 422 423 1980 17899
+ 0 472
= 1 17901
= 17901 1
+ 0 1375
spec 3 1375 1980
= 17901 2
refl 423
law 17907
subst 17906 321 1375 8151 17908
subst 17903 17904 1375 17905 17909
subst 17902 423 1375 17910 17908
subst 17896 1375 423 17911 8151
subst 17896 423 422 17900 17912
mp 17894 17895 17913
intro 17914
mp 17868 17893 17915
mp 499 1980 17916
intro 17917
gen 17918
mp 426 1980 17919
intro 17920
dne 17921
mp 403 1980 17922
intro 17923
gen 17924
mp 429 1980 17925
intro 17926
dne 17927
intro 17928
gen 17929
gen 17930
mp 437 17863 17931
intro 17932
= 321 6574
imp 17934 89
all 17935
imp 17936 89
= 474 18
imp 17938 89
all 17939
imp 17940 89
imp 17941 888
imp 13611 17942
= 441 18
imp 17944 89
all 17945
imp 17946 89
imp 17947 892
imp 13403 17948
all 17949
spec 415 17 1980
spec 17950 1 17951
spec 17943 5 17952
mp 411 17953 1980
subst 888 8 13 6831 1980
mp 17937 17954 17955
intro 17956
intro 17957
gen 17958
gen 17959
gen 17960
mp 421 17933 17961
intro 17962
+ 127 17
= 474 17964
imp 17965 89
all 17966
+ 142 127
+ 17968 1
= 17969 142
imp 17970 89
all 17971
imp 17972 89
spec 102 142 1980
subst 13087 0 17 16725 17974
intro 17975
= 128 0
imp 17977 89
all 17978
imp 17979 89
spec 249 17 1980
+ 127 142
+ 17982 1
+ 0 142
= 17983 17984
imp 17985 89
all 17986
imp 17987 89
+ 0 5
= 7337 17989
imp 17990 89
all 17991
imp 17992 89
= 143 0
imp 17994 89
all 17995
imp 17996 89
imp 17993 17997
+ 1508 1
= 17999 18
imp 18000 89
all 18001
imp 18002 89
imp 18003 5017
all 18004
spec 181 17 1980
spec 18005 0 18006
spec 17998 127 18007
= 17969 17984
imp 18009 89
all 18010
imp 18011 89
= 17983 17968
imp 18013 89
all 18014
imp 18015 89
+ 142 438
+ 18017 1
+ 438 142
= 18018 18019
imp 18020 89
all 18021
imp 18022 89
+ 18019 1
= 18024 5
imp 18025 89
all 18026
imp 18027 89
= 18018 5
imp 18029 89
all 18030
imp 18031 89
imp 18028 18032
imp 18023 18033
+ 0 127
+ 438 794
+ 18036 1
= 18037 17
imp 18038 89
all 18039
imp 18040 89
= 18037 5
imp 18042 89
all 18043
imp 18044 89
imp 123 18045
imp 18041 18046
all 18047
+ 17 127
spec 140 18049 1980
spec 18048 17964 18050
spec 18034 18035 18051
= 18049 17964
= 17982 1
imp 18054 18032
spec 125 18049 1980
spec 18055 17964 18056
= 1 17968
spec 7020 17 7021
refl 17964
law 18060
subst 18058 17964 18049 18059 18061
mp 18053 18057 18062
mp 18016 18052 18063
= 143 17984
imp 18065 89
all 18066
imp 18067 89
= 18024 438
imp 18069 89
all 18070
imp 18071 89
imp 4743 18028
imp 18072 18073
+ 794 438
+ 18075 1
= 18076 17
imp 18077 89
all 18078
imp 18079 89
= 18076 5
imp 18081 89
all 18082
imp 18083 89
imp 123 18084
imp 18080 18085
all 18086
spec 140 17964 1980
spec 18087 127 18088
spec 18074 18035 18089
mp 17973 18090 1980
= 127 18035
spec 6115 18035 6116
= 1 17984
spec 3 127 1980
refl 18035
law 18096
subst 18094 18035 127 18095 18097
mp 18092 18093 18098
mp 18068 18091 18099
mp 18012 18064 18100
mp 17988 18008 18101
mp 17980 17981 18102
mp 314 17976 18103
intro 18104
all 14641
imp 18106 89
= 17969 439
imp 18108 89
all 18109
imp 18110 89
= 18024 12388
imp 18112 89
all 18113
imp 18114 89
= 14654 5
imp 18116 89
all 18117
imp 18118 89
imp 18119 18028
imp 18115 18120
spec 18087 474 18088
spec 18121 127 18122
= 17964 474
= 17968 1
imp 18125 18028
spec 125 17964 1980
spec 18126 474 18127
= 1 439
refl 474
law 18130
subst 18129 474 17964 1980 18131
mp 18124 18128 18132
mp 18111 18123 18133
all 14719
imp 18135 89
= 13458 13616
imp 18137 89
all 18138
imp 18139 89
= 14654 13621
imp 18141 89
all 18142
imp 18143 89
+ 13621 1
= 18145 5
imp 18146 89
all 18147
imp 18148 89
imp 18149 18119
imp 18144 18150
+ 13418 1
= 18152 17
imp 18153 89
all 18154
imp 18155 89
= 18152 5
imp 18157 89
all 18158
imp 18159 89
imp 123 18160
imp 18156 18161
all 18162
spec 140 474 1980
spec 18163 472 18164
spec 18151 127 18165
= 4739 438
imp 18167 89
all 18168
imp 18169 89
= 4751 794
imp 18171 89
all 18172
imp 18173 89
= 14654 7100
imp 18175 89
all 18176
imp 18177 89
imp 123 18178
imp 18174 18179
= 4766 1276
imp 18181 89
all 18182
imp 18183 89
+ 13816 1
= 18185 3091
imp 18186 89
all 18187
imp 18188 89
imp 123 18189
imp 18184 18190
all 18191
= 4782 127
imp 18193 89
all 18194
imp 18195 89
+ 13894 1
= 18197 163
imp 18198 89
all 18199
imp 18200 89
imp 123 18201
imp 18196 18202
all 18203
all 18204
spec 172 142 1980
spec 18205 142 18206
spec 18192 1 18207
spec 18180 5 18208
spec 107 142 1980
mp 18170 18209 18210
mp 219 18211 16608
mp 18140 18166 18212
= 13616 1
imp 18214 18149
spec 125 472 1980
spec 18215 127 18216
mp 13798 18217 1980
mp 18136 18213 18218
mp 18107 18134 18219
mp 17973 18105 18220
mp 12924 1980 18221
intro 18222
= 3089 142
imp 18224 89
all 18225
imp 18226 89
spec 18225 1 1980
= 15589 17968
= 7112 6568
= 7100 142
imp 18230 18231
+ 1 13816
= 18233 13
= 13816 5
imp 18234 18235
all 18236
spec 46 441 1980
spec 18237 127 18238
spec 18232 142 18239
= 16839 1
+ 13616 441
+ 13621 7100
= 18243 1
* 438 25
* 794 150
= 18246 1
= 18246 3089
refl 18245
law 18249
subst 18248 25 5 1980 18250
subst 18247 439 17968 1980 18251
= 1 18246
* 794 128
+ 13621 3089
= 18254 18255
* 1276 8
+ 3091 3028
= 18257 18258
all 18259
spec 74 438 1980
spec 18260 17 18261
spec 18256 1 18262
subst 18253 18245 18242 18263 18250
subst 18244 18245 17968 18252 18264
= 16839 7112
= 1 13621
refl 13616
law 18268
subst 18267 13616 142 1980 18269
refl 15589
law 18271
subst 18266 142 13616 18270 18272
subst 18241 18242 17968 18265 18273
mp 18229 18240 18274
mp 12921 18228 18275
intro 18276
mp 18227 1980 18277
intro 18278
gen 18279
mp 122 1980 18280
intro 18281
dne 18282
mp 12924 1980 18283
intro 18284
mp 215 18223 18285
intro 18286
dne 18287
mp 12924 1980 18288
intro 18289
gen 18290
mp 17967 1980 18291
intro 18292
dne 18293
mp 13611 1980 18294
intro 18295
gen 18296
mp 402 1980 18297
intro 18298
dne 18299
intro 18300
intro 18301
gen 18302
gen 18303
gen 18304
mp 416 17963 18305
intro 18306
mp 254 1980 12232
mp 385 1980 12645
intro 18309
dne 18310
mp 373 1980 18311
mp 377 12635 1980
mp 373 18313 1980
intro 18314
intro 18315
gen 18316
mp 389 18312 18317
intro 18318
mp 392 18308 18319
intro 18320
intro 18321
gen 18322
gen 18323
gen 18324
mp 399 18307 18325
intro 18326
+ 9194 1
= 18328 9192
imp 18329 89
all 18330
imp 18331 89
= 7337 18
imp 18333 89
all 18334
imp 18335 89
imp 18336 6075
all 18337
spec 181 5 1980
spec 18338 1 18339
spec 179 51 18340
= 184 9192
imp 18342 89
all 18343
imp 18344 89
= 18328 183
imp 18346 89
all 18347
imp 18348 89
+ 7615 1
= 18350 277
imp 18351 89
all 18352
imp 18353 89
= 18350 5
imp 18355 89
all 18356
imp 18357 89
imp 3862 18358
imp 18354 18359
+ 6794 1
= 18361 17
imp 18362 89
all 18363
imp 18364 89
= 18361 5
imp 18366 89
all 18367
imp 18368 89
imp 123 18369
imp 18365 18370
all 18371
spec 140 9192 1980
spec 18372 6 18373
spec 18360 9224 18374
= 9192 6
imp 9196 18358
spec 125 9192 1980
spec 18377 6 18378
refl 6
law 18380
subst 10859 6 6782 9213 18381
subst 9196 6782 6 18382 9193
mp 18376 18379 18383
mp 18349 18375 18384
= 7 9192
imp 18386 89
all 18387
imp 18388 89
imp 201 3862
imp 16096 18390
spec 5290 208 5291
spec 18391 9224 18392
mp 188 18393 1980
= 208 9224
imp 9223 201
spec 125 208 1980
spec 18396 9224 18397
subst 9227 9224 265 9226 9241
subst 9223 265 9224 18399 9243
mp 18395 18398 18400
mp 18389 18394 18401
mp 18345 18385 18402
mp 18332 18341 18403
intro 18404
gen 18405
gen 18406
mp 369 18327 18407
intro 18408
imp 333 89
all 18410
imp 18411 89
imp 15779 89
all 18413
imp 18414 89
spec 18413 1 1980
imp 546 15779
imp 613 15804
all 18418
imp 15895 15830
all 18420
all 18421
spec 337 127 1980
spec 18422 17 18423
spec 18419 5 18424
spec 18417 1 18425
mp 304 18426 1980
mp 333 18416 18427
intro 18428
mp 18415 1980 18429
intro 18430
gen 18431
mp 306 1980 18432
intro 18433
dne 18434
mp 18412 1980 18435
intro 18436
gen 18437
mp 309 16634 18438
intro 18439
dne 18440
mp 364 1980 18441
intro 18442
= 5 5
imp 206 18444
+ 59 17
= 18446 17
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 201 18451
imp 18452 89
imp 269 18453
imp 18454 89
imp 18445 18455
imp 18456 89
spec 362 5 1980
intro 2478
mp 18445 1980 18459
mp 18454 18460 16698
intro 18461
mp 18457 18458 18462
intro 18463
mp 364 1980 18464
intro 18465
mp 207 18443 18466
intro 18467
dne 18468
gen 18469
gen 18470
mp 366 18409 18471
intro 18472
mp 316 1980 16729
mp 299 1980 16722
spec 324 5 1980
mp 303 1980 15910
intro 18477
dne 18478
mp 301 18476 18479
intro 18480
mp 326 18475 18481
intro 18482
intro 18483
mp 330 18474 18484
intro 18485
intro 18486
gen 18487
gen 18488
gen 18489
gen 18490
mp 338 18473 18491
intro 18492
imp 745 89
all 18494
imp 18495 89
imp 15716 89
all 18497
imp 18498 89
= 7 183
imp 18500 89
all 18501
imp 18502 89
+ 9972 5
= 18504 142
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 18503 18509
imp 18510 89
imp 18511 89
all 18512
spec 294 1 1980
spec 293 17 18514
+ 1866 1
= 18516 438
imp 18517 89
imp 8262 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
+ 579 1
= 18527 794
imp 18528 89
imp 8353 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
spec 18535 1 1980
imp 1072 18506
imp 18539 89
spec 18521 5 1980
mp 18505 12204 1980
intro 18542
mp 18540 18541 18543
intro 18544
mp 18523 18538 18545
intro 18546
mp 18537 1980 18547
intro 18548
gen 18549
mp 18507 1980 18550
intro 18551
dne 18552
intro 18553
mp 18508 1980 1980
intro 18555
intro 18556
mp 18510 1980 18557
intro 18558
dne 18559
mp 18508 18554 18560
intro 18561
mp 18503 1980 1980
intro 18563
intro 18564
mp 18510 1980 18565
intro 18566
dne 18567
mp 18503 18562 18568
intro 18569
mp 18511 18570 1980
mp 18526 1980 18571
intro 18572
gen 18573
mp 18513 18515 18574
intro 18575
dne 18576
subst 18499 208 5 9989 18577
mp 18496 1980 18578
intro 18579
gen 18580
mp 211 9971 18581
intro 18582
dne 18583
intro 18584
gen 18585
gen 18586
mp 313 18493 18587
intro 18588
= 283 183
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 281 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 293 18599
all 18600
= 18504 0
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
imp 18503 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
ind 293
+ 58 0
= 18613 0
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 275 18618
imp 18619 89
spec 18609 0 1980
* 208 0
+ 18622 0
= 18623 0
spec 18615 0 1980
* 6 0
+ 18626 0
= 18627 1
mul0 208
law 18629
add0 18622
law 18631
subst 18628 18622 0 18630 18632
mp 18624 18625 18633
intro 18634
mp 18617 10793 18635
intro 18636
mp 18620 18621 18637
intro 18638
mp 18611 18612 18639
+ 582 5
= 18641 277
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 8262 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
mp 287 1980 1980
intro 18652
intro 18653
mp 289 1980 18654
intro 18655
dne 18656
+ 9371 5
= 18658 572
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 8353 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
= 6 277
imp 18669 89
= 3811 572
imp 18671 89
all 18672
imp 18673 89
+ 582 183
= 18675 277
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 18674 18680
imp 18681 89
spec 18666 6 1980
imp 9191 89
= 3816 5
imp 18685 89
all 18686
imp 18687 89
imp 18684 18688
imp 3862 18689
spec 225 6 1980
spec 18690 277 18691
mp 5235 18692 1980
mp 18670 18693 1980
mp 18674 1980 18694
+ 282 6
= 18696 183
spec 18677 1 1980
+ 579 183
= 18699 1
s 283
s 12016
= 18702 208
refl 18701
law 18704
subst 18703 283 17 1980 18705
addS 282 5
law 18707
subst 18700 18701 183 18706 18708
mp 18697 18698 18709
intro 18710
mp 18679 18695 18711
intro 18712
mp 18682 18683 18713
intro 18714
mp 18668 1980 18715
intro 18716
+ 582 0
= 18718 277
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 6136 18723
imp 18724 89
spec 18666 0 1980
spec 275 127 1980
mp 6136 1980 18727
* 277 208
+ 18729 0
= 18730 183
spec 18720 208 1980
+ 16508 0
= 18733 1
+ 282 277
= 16353 1
+ 64 1
+ 64 183
= 18737 18738
= 1 572
subst 10859 6 277 1980 18381
refl 277
law 18742
subst 18740 277 6 18741 18743
+ 58 6
refl 18745
law 18746
subst 18739 6 277 18744 18747
subst 18736 18696 183 18709 18748
mulS 277 1
law 18750
add0 18729
law 18752
subst 18734 18729 18735 18751 18753
subst 18734 18735 183 18749 18754
mp 18731 18732 18755
intro 18756
mp 18722 18728 18757
intro 18758
mp 18725 18726 18759
intro 18760
mp 18668 1980 18761
intro 18762
mp 18670 18717 18763
intro 18764
dne 18765
mp 18668 1980 18766
intro 18767
gen 18768
mp 286 18657 18769
intro 18770
dne 18771
intro 18772
mp 289 1980 12188
intro 18774
dne 18775
mp 281 18773 18776
mp 18651 1980 18777
intro 18778
gen 18779
mp 292 1980 18780
intro 18781
dne 18782
intro 18783
gen 18784
mp 18601 18640 18785
gen 18786
mp 295 18589 18787
intro 18788
gen 16718
mp 276 18789 18790
intro 18791
spec 213 1 1980
mp 207 18793 16696
intro 18794
gen 18795
mp 271 18792 18796
intro 18797
mp 102 1980 14478
spec 92 1 1980
mp 92 1980 18800
intro 1980
intro 18802
gen 18803
mp 257 18801 18804
intro 18805
mp 260 18799 18806
intro 18807
gen 18808
mp 264 18798 18809
intro 18810
spec 229 1 1980
spec 228 0 18812
mp 248 18813 1980
mp 112 18814 2052
intro 18815
gen 18816
mp 250 18811 18817
intro 18818
imp 132 89
= 236 235
= 235 13414
imp 18822 15437
imp 9162 18823
= 13414 236
imp 18825 614
imp 6075 18826
all 18827
spec 241 5 1980
spec 18828 17 18829
spec 18824 1 18830
imp 10816 1432
spec 221 17 1980
spec 18832 5 18833
mp 18820 18834 1980
mp 692 18831 18835
* 127 6
= 1 18837
refl 235
law 18839
subst 18838 235 236 1980 18840
mp 18821 18836 18841
subst 340 5 17 18842 2478
mp 37 1980 18843
intro 18844
= 13414 235
imp 18846 12015
imp 147 18847
= 13800 236
imp 18849 15975
imp 5017 18850
all 18851
spec 241 17 1980
spec 18852 5 18853
spec 18848 1 18854
mp 132 18855 1980
mp 237 18856 1980
mp 37 1980 18857
intro 18858
mp 18820 18845 18859
intro 18860
dne 18861
intro 18862
gen 18863
gen 18864
gen 18865
mp 245 18819 18866
intro 18867
= 10435 0
= 142 143
= 1 6801
refl 7619
law 18872
subst 18871 7619 127 7623 18873
subst 18870 0 1 15053 18874
subst 5731 128 17 1980 18875
intro 18876
= 18737 0
= 7288 0
imp 18879 206
spec 233 64 1980
spec 18880 1 18881
+ 3018 5
= 18883 1
= 1 10825
mulS 1 5
law 18886
refl 10435
law 18888
subst 18885 10435 18737 18887 18889
subst 18884 10435 0 1980 18890
mp 18878 18882 18891
mp 206 18877 18892
intro 18893
+ 18837 10435
+ 18837 0
= 18895 18896
+ 1 10825
= 18898 9229
= 10825 0
imp 18899 18900
+ 1 10830
= 18902 13
= 10830 5
imp 18903 18904
all 18905
spec 46 10435 1980
spec 18906 0 18907
spec 18901 18837 18908
* 142 183
+ 18910 10825
= 18911 1
* 128 6
* 4829 183
= 18914 1
* 17 6
* 127 183
= 18917 1
+ 18910 0
= 1 18919
add0 18837
law 18921
refl 18896
law 18923
subst 18920 18896 18837 18922 18924
= 1 18910
refl 18837
law 18927
subst 18926 18837 18916 1980 18928
subst 18918 18837 18896 18925 18929
* 1 183
= 18914 18931
refl 18913
law 18933
subst 18932 128 17 1980 18934
subst 18915 18916 18896 18930 18935
+ 7249 127
+ 64 18937
+ 1 18938
= 1 18914
* 5027 6782
+ 5 142
* 18942 9176
= 18943 1
+ 1 64
+ 18945 18937
+ 9466 1
+ 5 7288
= 18947 18948
spec 22 64 6564
spec 18949 18937 18950
* 1 6782
* 127 6782
+ 18952 18953
* 5 9176
* 142 9176
+ 18955 18956
= 18957 1
+ 18945 18953
+ 9466 18956
= 18960 18947
= 18956 1
+ 127 7249
spec 7020 7249 7021
+ 2218 163
+ 12509 161
= 18966 1
+ 127 163
+ 142 161
= 18969 143
refl 18968
law 18971
subst 18970 163 7249 7996 18972
= 18966 9776
spec 53 127 1980
refl 18965
law 18976
subst 18974 2218 127 18975 18977
subst 18967 18968 18963 18973 18978
* 142 265
+ 12509 474
= 18980 18981
spec 9544 51 9545
spec 18982 5 18983
subst 18962 18965 18963 18979 18984
subst 18962 18963 18937 18964 18985
refl 18959
law 18987
subst 18961 18953 18937 18986 18988
+ 1 18956
= 18957 18990
= 18955 1
+ 52 64
+ 1847 3018
+ 1 3018
= 18994 18995
refl 18993
law 18997
subst 18996 52 1 6677 18998
spec 6684 5 6685
subst 18992 18993 18945 18999 19000
refl 18954
law 19002
subst 18991 18952 18945 19001 19003
subst 18958 18959 18946 18989 19004
* 18942 1
+ 59 474
= 19006 19007
spec 79 127 6695
spec 19008 6782 19009
subst 18944 18954 18946 19005 19010
subst 18944 18946 18939 18951 19011
* 5027 6
* 18942 183
= 19014 19006
refl 19013
law 19016
subst 19015 6 6782 9213 19017
spec 7020 1 7021
subst 18932 128 5027 19019 18934
subst 18915 19013 18941 19018 19020
subst 18915 18941 18939 19012 19021
subst 18940 18913 18939 19022 18934
+ 18937 18945
+ 813 142
+ 19025 9466
= 19026 1
+ 64 127
+ 1 19028
+ 7249 19029
+ 3018 142
+ 5 19031
+ 813 19032
= 19033 1
+ 7249 19028
+ 1 19035
+ 813 19031
+ 5 19037
= 19038 8
+ 813 7288
+ 3018 8624
= 19040 19041
spec 9668 64 9669
spec 19042 127 19043
refl 19036
law 19045
subst 19039 19035 18938 19044 19046
spec 9668 1 9669
spec 8626 19028 19048
subst 19034 19036 18939 19047 19049
+ 127 18945
+ 7249 19051
+ 142 9466
+ 813 19053
= 19054 8624
= 19053 1
+ 127 64
+ 1 19057
+ 142 3018
+ 5 19059
= 19060 8
spec 7020 64 7021
refl 19058
law 19063
subst 19061 19057 19028 19062 19064
spec 7042 64 7043
subst 19056 19058 19029 19065 19066
refl 19052
law 19068
subst 19055 19051 19029 19067 19069
+ 19025 1
+ 813 143
= 19071 19072
+ 1720 5
+ 19074 1
= 19075 9664
all 19076
spec 23 7249 1980
spec 19077 127 19078
spec 19073 18945 19079
subst 19027 19052 19030 19070 19080
subst 19027 19030 18939 19050 19081
+ 18937 10435
+ 19025 10825
= 19084 19071
= 10825 1
= 10825 59
subst 19087 6 6782 9213 18889
subst 19086 18952 18945 19001 19088
refl 19083
law 19090
subst 19085 10435 18945 19089 19091
= 18911 18898
= 18910 1
= 18910 474
subst 19095 6 6782 9213 18928
subst 19094 18953 18937 18986 19096
refl 18895
law 19098
subst 19093 18837 18937 19097 19099
subst 18912 19083 19024 19092 19100
subst 18912 19024 18939 19082 19101
subst 18912 18939 18913 19023 19102
subst 18912 18913 18896 18936 19103
mp 18897 18909 19104
mp 18869 18894 19105
mp 12015 1980 19106
intro 19107
gen 19108
mp 131 1980 19109
intro 19110
dne 19111
intro 19112
intro 19113
gen 19114
gen 19115
gen 19116
mp 242 18868 19117
intro 19118
+ 5 208
= 19120 0
= 208 0
imp 19121 19122
imp 232 19123
all 19124
= 9229 0
imp 19126 831
ind 232
mp 19127 19128 16689
= 9 0
nz 8
law 19131
s 18
= 19133 1
+ 17 6
= 1 19135
addS 5 1
law 19137
refl 19120
law 19139
subst 19136 19120 9 19138 19140
subst 19134 19120 0 1980 19141
mp 19130 19132 19142
intro 19143
dne 19144
intro 19145
intro 19146
gen 19147
mp 19125 19129 19148
gen 19149
mp 234 19119 19150
intro 19151
spec 5290 1 5291
spec 8239 5 19153
spec 4104 1 4105
mp 123 19155 1980
mp 202 19156 1980
mp 201 19154 19157
mp 219 19158 1980
mp 5272 5273 19159
intro 19160
dne 19161
intro 19162
intro 19163
gen 19164
gen 19165
mp 230 19152 19166
intro 19167
mp 207 18793 1980
= 573 127
imp 19170 89
all 19171
imp 19172 89
spec 19171 1 1980
+ 572 5
= 19175 1
= 1 148
refl 150
law 19178
subst 19177 150 17 1980 19179
subst 315 17 150 19180 3008
= 19175 143
+ 51 5027
+ 127 208
+ 142 6
= 1 19185
= 19185 1
+ 127 265
+ 142 6782
= 19189 1
+ 51 128
+ 51 4829
= 19192 265
refl 19191
law 19194
subst 19193 128 5027 19019 19195
+ 142 265
+ 51 143
= 19197 19198
spec 7032 51 7033
spec 19199 1 19200
subst 19190 19191 19183 19196 19201
= 19185 143
refl 19184
law 19204
subst 19203 208 265 9243 19205
subst 19187 19188 19183 19202 19206
subst 19186 19184 19183 19207 19205
+ 7413 1
+ 6764 5
= 19210 1
+ 6764 1
= 19212 19198
spec 8639 127 8640
spec 19213 1 19214
subst 19211 19191 19183 19196 19215
= 19175 13
refl 594
law 19218
subst 19217 277 7413 7633 19219
subst 19176 19209 19183 19216 19220
subst 19176 19183 19184 19208 19221
subst 19182 208 5 9989 19222
subst 19176 150 17 19181 19223
mp 8234 19174 19224
intro 19225
mp 19173 1980 19226
intro 19227
gen 19228
mp 211 19169 19229
intro 19230
dne 19231
mp 8237 1980 19232
intro 19233
= 127 128
= 1 7619
refl 9199
law 19237
subst 19236 9199 17 9614 19238
subst 19235 0 1 15053 19239
subst 11756 25 5 1980 19240
mp 37 1980 19241
intro 19242
dne 19243
mp 8237 1980 19244
intro 19245
mp 207 19234 19246
intro 19247
dne 19248
mp 8237 1980 19249
intro 19250
gen 19251
mp 122 1980 19252
intro 19253
dne 19254
intro 19255
intro 19256
gen 19257
gen 19258
mp 226 19168 19259
intro 19260
imp 201 89
= 8 183
imp 19263 89
all 19264
imp 19265 89
imp 19262 19266
all 19267
imp 221 19268
all 19269
imp 112 89
imp 19271 248
all 19272
ind 221
mp 112 1980 2052
intro 19275
dne 19276
intro 19277
gen 19278
mp 19273 19274 19279
spec 190 1 1980
spec 189 17 19281
spec 18832 1 1980
imp 1584 16076
spec 190 17 1980
spec 19284 1 19285
mp 136 19286 1980
subst 5287 208 5 9989 19287
mp 8237 1980 19288
intro 19289
mp 1402 19283 19290
mp 1398 19282 19291
subst 10812 208 5 9989 19292
mp 15331 1980 19293
intro 19294
gen 19295
mp 211 19169 19296
intro 19297
dne 19298
mp 19266 1980 19299
intro 19300
spec 112 6 1980
subst 10753 0 1 15053 19302
mp 19266 1980 19303
intro 19304
mp 207 19301 19305
intro 19306
dne 19307
intro 19308
gen 19309
intro 19310
gen 19311
mp 19270 19280 19312
mp 222 19261 19313
intro 19314
imp 19122 89
= 6 208
imp 19317 89
all 19318
imp 19319 89
imp 19316 19320
imp 213 19321
all 19322
imp 831 89
= 0 208
imp 19325 89
all 19326
imp 19327 89
imp 19324 19328
ind 213
mp 831 1980 2064
intro 19331
dne 19332
intro 19333
mp 19329 19330 19334
= 208 208
spec 19318 1 1980
refl 208
law 19338
mp 19336 19337 19339
intro 19340
intro 19341
intro 19342
gen 19343
mp 19323 19335 19344
mp 214 19315 19345
intro 19346
mp 201 19154 1980
spec 125 1 1980
spec 124 5 19349
subst 340 5 1 1980 2478
mp 2481 19350 19351
mp 219 19348 19352
mp 5272 5273 19353
intro 19354
intro 19355
gen 19356
gen 19357
mp 205 19347 19358
intro 19359
nz 1
law 19361
= 19120 9197
+ 1 6
= 19364 9229
= 6 0
imp 19365 19366
+ 1 183
= 19368 13
= 183 5
imp 19369 19370
all 19371
spec 46 208 1980
spec 19372 0 19373
spec 19367 5 19374
= 19135 1
= 1 9199
refl 9197
law 19378
subst 19377 9197 5 9203 19379
subst 9175 5 9197 19380 1980
+ 17 6782
= 19382 1
+ 17 265
= 19384 9185
spec 6873 51 6874
spec 19385 1 19386
subst 19383 8097 9172 9183 19387
= 19135 25
subst 19389 208 265 9243 19140
subst 19376 8096 9172 19388 19390
subst 19376 9172 7 9218 19391
subst 19376 7 9197 19381 19392
mp 19363 19375 19393
mp 19122 19362 19394
mp 89 1980 19395
intro 19396
gen 19397
mp 194 1980 19398
intro 19399
dne 19400
intro 19401
gen 19402
mp 197 19360 19403
intro 19404
spec 16094 1 1980
+ 277 5
= 19407 208
= 1 150
refl 25
law 19410
subst 19409 25 5 1980 19411
subst 340 5 25 19412 2478
= 19407 1
+ 51 42
s 25
s 150
= 1 19417
= 19417 1
+ 42 51
+ 17505 51
= 19421 1
+ 1 9176
spec 8098 17 8100
+ 1 9194
+ 5 7615
= 19426 8
refl 19425
law 19428
subst 19427 9194 9176 9609 19429
+ 17505 1
= 19431 6871
spec 22 17 6564
spec 19432 51 19433
subst 19422 19425 19423 19430 19434
subst 19422 19423 19415 19424 19435
s 42
= 1 19421
+ 42 0
s 19439
+ 17505 0
s 19441
= 19442 208
add0 42
law 19444
refl 19440
law 19446
subst 19443 19439 42 19445 19447
addS 42 0
law 19449
subst 19422 19440 19437 19448 19450
refl 19420
law 19452
subst 19438 19420 19437 19451 19453
= 19417 208
refl 19416
law 19456
subst 19455 25 42 17536 19457
subst 19419 19437 19420 19454 19458
subst 19419 19420 19415 19436 19459
subst 19418 19416 19415 19460 19457
+ 7413 5
= 19462 1
+ 51 150
= 19464 265
refl 9185
law 19466
subst 19465 25 42 17536 19467
= 19209 19191
spec 8639 17 8640
spec 19469 1 19470
subst 19463 9185 19415 19468 19471
= 19407 13
refl 184
law 19474
subst 19473 183 9176 9624 19475
subst 19414 9184 19415 19472 19476
subst 19414 19415 19416 19461 19477
subst 19408 25 5 19413 19478
mp 185 19406 19479
intro 19480
mp 16096 1980 19481
intro 19482
gen 19483
mp 122 1980 19484
intro 19485
dne 19486
intro 19487
gen 19488
gen 19489
mp 191 19405 19490
intro 19491
spec 145 1 1980
+ 128 5
= 19494 18
= 7337 128
= 4829 127
imp 19496 19497
= 4690 8
= 4689 5
imp 19499 19500
all 19501
spec 40 128 1980
spec 19502 17 19503
spec 19498 5 19504
+ 4829 17
= 19506 1
+ 1 17505
+ 148 5
= 1 19509
= 19509 1
+ 17792 5
= 19512 1
+ 5 5027
spec 32 127 6889
+ 17 4829
= 19516 25
refl 6871
law 19518
subst 19517 128 5027 19019 19519
+ 17792 1
+ 17 143
= 19521 19522
spec 6522 127 6523
spec 19523 1 19524
subst 19513 6871 19514 19520 19525
subst 19513 19514 19508 19515 19526
= 19509 13
refl 174
law 19529
subst 19528 150 17505 17817 19530
subst 19511 19431 19508 19527 19531
subst 19510 174 19508 19532 19530
+ 5027 5
+ 18942 17
= 19535 1
+ 1 150
+ 5 148
= 19538 8
refl 19537
law 19540
subst 19539 150 17505 17817 19541
+ 18942 1
= 19543 7041
spec 22 127 6564
spec 19544 5 19545
subst 19536 19537 19508 19542 19546
= 19506 42
refl 19494
law 19549
subst 19548 128 5027 19019 19550
subst 19507 19534 19508 19547 19551
subst 19507 19508 174 19533 19552
subst 19507 174 18 1980 19553
mp 19495 19505 19554
mp 129 19493 19555
intro 19556
mp 147 1980 19557
intro 19558
gen 19559
mp 177 1980 19560
intro 19561
dne 19562
intro 19563
gen 19564
gen 19565
gen 19566
mp 182 19492 19567
intro 19568
= 14628 161
imp 19570 89
all 19571
imp 19572 89
+ 13552 1
= 19574 3317
imp 19575 89
all 19576
imp 19577 89
+ 7249 474
+ 3317 19579
= 19580 161
spec 19576 19579 1980
+ 813 64
+ 13552 19583
= 19584 1375
= 1 6411
refl 1508
law 19587
subst 19586 1508 142 1980 19588
subst 5931 142 1508 19589 5933
* 6411 5
+ 813 19591
+ 13552 19592
* 6411 1
= 19593 19594
= 1 4829
refl 128
law 19597
subst 19596 128 17 1980 19598
subst 315 17 128 19599 3008
= 19593 1
+ 7249 1720
+ 2563 19602
+ 64 19603
* 1508 128
* 6411 4829
= 1 19606
= 19606 1
+ 5 438
* 19609 5027
+ 17 794
* 19611 18942
= 19612 1
+ 64 7249
+ 2563 1720
+ 19614 19615
+ 3018 813
+ 1178 3515
+ 19617 19618
= 19619 1
+ 7249 19615
+ 64 19621
+ 813 19618
+ 3018 19623
= 19624 7288
+ 813 6493
+ 1178 8624
= 19626 19627
spec 9668 2563 9669
spec 19628 1720 19629
refl 19622
law 19631
subst 19625 19621 19603 19630 19632
+ 19617 1
= 19634 19041
spec 7404 7249 7405
spec 19635 19615 19636
subst 19620 19622 19604 19633 19637
* 5 5027
* 438 5027
+ 19639 19640
* 17 18942
* 794 18942
+ 19642 19643
= 19644 1
+ 19614 19640
+ 19617 19643
= 19647 19634
= 19643 1
+ 441 3317
+ 7100 13552
= 19651 1
+ 2563 3317
+ 1178 13552
= 19654 6493
refl 19653
law 19656
subst 19655 3317 1720 13555 19657
+ 1 13552
= 19651 19659
refl 19650
law 19661
subst 19660 441 2563 7108 19662
subst 19652 19653 19615 19658 19663
* 794 8
+ 7100 3089
= 19665 19666
spec 18260 1 18261
spec 19667 127 19668
subst 19649 19650 19615 19664 19669
refl 19646
law 19671
subst 19648 19640 19615 19670 19672
+ 1 19643
= 19644 19674
= 19642 1
+ 59 7249
+ 69 813
= 19678 9488
refl 19677
law 19680
subst 19679 59 64 3040 19681
spec 6632 1 6633
spec 72 127 19683
subst 19676 19677 19614 19682 19684
refl 19641
law 19686
subst 19675 19639 19614 19685 19687
subst 19645 19646 19616 19673 19688
* 19611 1
+ 70 3089
= 19690 19691
* 150 1
+ 321 59
= 19693 19694
all 19695
spec 80 5 1980
spec 19696 438 19697
spec 19692 5027 19698
subst 19613 19641 19616 19689 19699
subst 19613 19616 19604 19638 19700
* 19609 128
* 19611 4829
= 19703 19690
refl 19702
law 19705
subst 19704 128 5027 19019 19706
* 1 4829
= 19606 19708
spec 6726 5 6727
refl 19605
law 19711
subst 19709 1508 19609 19710 19712
subst 19608 19702 19610 19707 19713
subst 19608 19610 19604 19701 19714
subst 19607 19605 19604 19715 19712
+ 2563 7249
+ 64 19717
+ 1720 19718
+ 1178 813
+ 3018 19720
+ 3515 19721
= 19722 1
+ 1720 19717
+ 64 19724
+ 3515 19720
+ 3018 19726
= 19727 7288
= 19726 1
+ 1720 7249
+ 2563 19730
+ 3515 813
+ 1178 19732
= 19733 6493
+ 3515 1
+ 1 3515
= 19735 19736
spec 15 1720 1980
spec 19737 7249 19738
refl 19731
law 19740
subst 19734 19730 19602 19739 19741
+ 3515 6493
+ 1178 19735
= 19743 19744
+ 3542 8
+ 3542 1
+ 5 19747
= 19746 19748
all 19749
spec 34 1720 1980
spec 19750 2563 19751
spec 19745 7249 19752
subst 19729 19731 19603 19742 19753
refl 19725
law 19755
subst 19728 19724 19603 19754 19756
+ 3515 7288
+ 3018 19735
= 19758 19759
spec 19750 64 19751
spec 19760 19717 19761
subst 19723 19725 19604 19757 19762
* 1508 1
+ 7249 19764
+ 1720 19765
+ 3515 19592
= 19767 19735
= 19592 1
+ 64 2563
+ 7249 19770
+ 3018 1178
+ 813 19772
= 19773 1
+ 7249 2563
+ 64 19775
+ 813 1178
+ 3018 19777
= 19778 7288
spec 9489 2563 9490
refl 19776
law 19781
subst 19779 19775 19717 19780 19782
spec 19042 2563 19043
subst 19774 19776 19718 19783 19784
= 19592 8624
= 19591 1
* 19609 1
* 19611 5
= 19789 1
+ 59 441
+ 69 7100
= 19792 1
+ 64 441
+ 3018 7100
= 19795 7288
refl 19794
law 19797
subst 19796 441 2563 7108 19798
= 19792 7112
refl 19791
law 19801
subst 19800 59 64 3040 19802
subst 19793 19794 19770 19799 19803
spec 19692 1 19698
subst 19790 19791 19770 19804 19805
= 19591 64
refl 19764
law 19808
subst 19807 1508 19609 19710 19809
subst 19787 19788 19770 19806 19810
refl 19765
law 19812
subst 19786 19764 19770 19811 19813
subst 19769 19771 19718 19785 19814
refl 19766
law 19816
subst 19768 19765 19718 19815 19817
+ 1 19592
= 19593 19819
+ 3317 19765
refl 19821
law 19822
subst 19820 3317 1720 13555 19823
subst 19601 19766 19719 19818 19824
subst 19601 19719 19604 19763 19825
subst 19601 19604 19605 19716 19826
subst 19595 128 17 19600 19827
subst 19585 1508 142 19590 19828
mp 19581 19582 19829
intro 19830
mp 19578 1980 19831
intro 19832
gen 19833
mp 131 1980 19834
intro 19835
dne 19836
mp 19573 1980 19837
intro 19838
gen 19839
mp 146 1980 19840
intro 19841
dne 19842
intro 19843
intro 19844
gen 19845
gen 19846
gen 19847
gen 19848
mp 173 19569 19849
intro 19850
+ 438 127
+ 19852 1
= 19853 148
imp 19854 89
all 19855
imp 19856 89
+ 794 142
+ 19858 1
= 19859 19852
imp 19860 89
all 19861
imp 19862 89
+ 19852 8
= 19864 148
spec 19861 8 1980
+ 19858 18
= 19867 5027
+ 6411 1
= 19867 19869
= 19867 1
+ 127 438
+ 5 19872
+ 1 19873
+ 1508 128
+ 6411 4829
= 1 19876
= 19876 1
+ 19609 5027
+ 19611 18942
= 19880 1
+ 1 19872
+ 5 19882
spec 32 19872 6889
+ 438 5027
+ 5 19885
+ 794 18942
+ 17 19887
= 19888 25
= 19887 1
+ 1 19852
+ 5 19858
= 19892 8
spec 6726 127 6727
refl 19891
law 19895
subst 19893 19852 19872 19894 19896
+ 1276 8
+ 5 4766
= 19898 19899
all 19900
spec 34 438 1980
spec 19901 1 19902
spec 17496 127 19903
subst 19890 19891 19882 19897 19904
refl 19886
law 19906
subst 19889 19885 19882 19905 19907
+ 19611 1
+ 17 4751
= 19909 19910
spec 6522 438 6523
spec 19911 5027 19912
subst 19881 19886 19883 19908 19913
subst 19881 19883 19874 19884 19914
+ 19609 128
+ 19611 4829
= 19917 19909
refl 19916
law 19919
subst 19918 128 5027 19019 19920
+ 1 4829
= 19876 19922
refl 19875
law 19924
subst 19923 1508 19609 19710 19925
subst 19878 19916 19879 19921 19926
subst 19878 19879 19874 19915 19927
subst 19877 19875 19874 19928 19925
+ 19872 13
+ 142 794
+ 19931 6574
= 19932 1
+ 1 19609
+ 127 19934
+ 5 19611
+ 142 19936
= 19937 1
+ 127 19609
+ 1 19939
+ 142 19611
+ 5 19941
= 19942 8
+ 142 25
= 19944 19522
spec 7032 5 7033
spec 19945 438 19946
refl 19940
law 19948
subst 19943 19939 19873 19947 19949
spec 7042 19609 7043
subst 19938 19940 19874 19950 19951
+ 438 13
+ 127 19953
+ 794 6574
+ 142 19955
= 19956 143
= 19955 1
+ 1 1508
+ 5 6411
= 19960 8
refl 19959
law 19962
subst 19961 1508 19609 19710 19963
spec 17496 5 19903
subst 19958 19959 19934 19964 19965
refl 19954
law 19967
subst 19957 19953 19934 19966 19968
+ 19931 1
+ 142 4751
= 19970 19971
= 17999 7029
all 19973
spec 23 127 1980
spec 19974 438 19975
spec 19972 13 19976
subst 19933 19954 19935 19969 19977
subst 19933 19935 19874 19952 19978
+ 19872 8
+ 19931 18
= 19981 19970
refl 19980
law 19983
subst 19982 8 13 6831 19984
+ 1 18
= 19867 19986
refl 19864
law 19988
subst 19987 19852 19872 19894 19989
subst 19871 19980 19930 19985 19990
subst 19871 19930 19874 19979 19991
subst 19871 19874 19875 19929 19992
subst 19870 128 17 19600 19993
subst 19868 1508 142 19590 19994
mp 19865 19866 19995
intro 19996
mp 19863 1980 19997
intro 19998
gen 19999
mp 131 1980 20000
intro 20001
dne 20002
mp 19857 1980 20003
intro 20004
gen 20005
mp 146 1980 20006
intro 20007
dne 20008
intro 20009
intro 20010
gen 20011
gen 20012
gen 20013
gen 20014
mp 160 19851 20015
intro 20016
= 7040 17
spec 15189 8 1980
+ 438 18
= 20020 1
= 20020 13
= 1 4689
subst 20023 4829 127 1980 4836
subst 3000 127 4829 20024 3002
+ 1 18942
+ 4689 5
= 1 20027
= 20027 1
+ 5024 5
= 20030 1
+ 5 6568
spec 32 142 6889
+ 17 1508
= 20034 25
spec 6796 1 6797
refl 7041
law 20037
subst 20035 143 6568 20036 20038
+ 5024 1
+ 17 4739
= 20040 20041
spec 6522 142 6523
spec 20042 1 20043
subst 20031 7041 20032 20039 20044
subst 20031 20032 20026 20033 20045
= 20027 13
spec 6796 5 6797
refl 7337
law 20049
subst 20047 4829 18942 20048 20050
subst 20029 19543 20026 20046 20051
subst 20028 7337 20026 20052 20050
+ 142 13
+ 438 6574
= 20055 1
+ 5 4689
= 20057 8
refl 19922
law 20059
subst 20058 4829 18942 20048 20060
spec 17497 1 17498
spec 7031 5 20062
subst 20056 19922 20026 20061 20063
= 20020 4739
refl 7040
law 20066
subst 20065 8 13 6831 20067
subst 20021 20054 20026 20064 20068
subst 20021 20026 7337 20053 20069
subst 20022 4829 127 20025 20070
subst 20021 128 17 19600 20071
mp 20018 20019 20072
intro 20073
mp 15191 1980 20074
intro 20075
gen 20076
mp 131 1980 20077
intro 20078
dne 20079
mp 6075 1980 20080
intro 20081
gen 20082
mp 131 1980 20083
intro 20084
dne 20085
intro 20086
intro 20087
gen 20088
gen 20089
gen 20090
mp 141 20017 20091
intro 20092
= 9197 1
spec 121 0 1980
= 9199 1
subst 20096 5 1 1980 9203
mp 20094 20095 20097
intro 20098
intro 20099
gen 20100
gen 20101
mp 126 20093 20102
intro 20103
= 9224 208
spec 115 51 1980
= 1 6
subst 20107 208 265 9243 19339
subst 9228 265 208 20108 9226
mp 20105 20106 20109
intro 20110
gen 20111
mp 118 20104 20112
intro 20113
spec 110 1 1980
mp 3 20115 15924
intro 20116
gen 20117
mp 113 20114 20118
intro 20119
= 9229 1
spec 105 0 1980
mp 20121 20122 9233
intro 20123
gen 20124
mp 108 20120 20125
intro 20126
* 1 0
= 20128 0
spec 100 0 1980
mul0 1
law 20131
mp 20129 20130 20132
intro 20133
gen 20134
mp 103 20127 20135
intro 20136
spec 95 1 1980
mp 56 20138 2096
intro 20139
gen 20140
mp 98 20137 20141
intro 20142
spec 90 51 1980
mp 53 20144 6677
intro 20145
gen 20146
mp 93 20143 20147
intro 20148
* 69 208
* 17 236
= 20150 20151
imp 84 20152
all 20153
* 59 0
* 5 20128
= 20155 20156
ind 84
* 69 0
= 20159 1
= 15120 70
= 1 16675
refl 20128
law 20163
subst 20162 20128 0 20132 20164
refl 16675
law 20166
subst 20161 0 20128 20165 20167
= 1 15120
mul0 5
law 20170
subst 20169 16675 0 20171 20167
subst 2046 16675 20156 20168 20172
mul0 59
law 20174
subst 20160 0 20156 20173 20175
mp 20157 20158 20176
* 541 6
= 20178 1
+ 82 69
* 541 5
+ 20181 541
= 20182 1
+ 83 69
+ 9911 541
= 20185 1
+ 59 5
* 17 20187
+ 69 17
* 127 20189
= 20190 321
= 1 18916
mulS 5 1
law 20193
refl 236
law 20195
subst 20192 236 20187 20194 20196
refl 20188
law 20198
subst 20191 20187 236 20197 20199
= 1 20190
* 127 300
+ 9911 321
= 20202 20203
spec 7470 59 7471
spec 20204 5 20205
subst 20201 20188 20184 20206 20199
subst 20186 20188 20151 20200 20207
= 20182 8978
refl 20180
law 20210
subst 20209 82 83 1980 20211
subst 20183 20184 20151 20208 20212
mulS 69 1
law 20214
subst 20179 20180 20151 20213 20215
intro 20216
gen 20217
mp 20154 20177 20218
gen 20219
gen 20220
mp 87 20149 20221
intro 20222
* 17964 5
= 20224 1
* 1 18
* 5 17964
= 20227 1
+ 3037 64
+ 7249 3018
= 20230 1
+ 70 64
+ 163 3018
= 20233 738
spec 66 1 1980
spec 65 5 20235
refl 20232
law 20237
subst 20234 64 59 20236 20238
= 20230 18995
spec 65 17 20235
refl 20229
law 20242
subst 20240 3037 70 20241 20243
subst 20231 20232 77 20239 20244
* 5 128
+ 7249 59
= 20246 20247
spec 73 17 6669
spec 20248 5 20249
subst 20228 20229 77 20245 20250
* 17964 1
* 1 17964
= 20252 20253
spec 66 18 1980
spec 20254 1 20255
subst 20225 20226 77 20251 20256
gen 20257
gen 20258
gen 20259
mp 81 20223 20260
intro 20261
* 17 19120
+ 69 235
= 20263 20264
imp 72 20265
all 20266
* 5 9229
+ 59 16675
= 20268 20269
ind 72
* 17 9197
= 20272 1
+ 59 0
+ 69 0
= 20275 300
refl 20274
law 20277
subst 20276 0 16675 20172 20278
= 1 20275
add0 59
law 20281
subst 20280 20274 59 20282 20278
subst 12881 20274 20269 20279 20283
= 20272 70
refl 20268
law 20286
subst 20285 9229 1 9233 20287
subst 20273 59 20269 20284 20288
mp 20270 20271 20289
* 127 19135
= 20291 1
* 17 9
* 127 19133
= 20294 1
+ 68 17
* 127 18
+ 20297 127
= 20298 1
+ 71 17
+ 541 163
+ 20301 127
= 20302 1
+ 70 17
+ 69 20304
+ 163 127
+ 541 20306
= 20307 542
mulS 17 1
law 20309
subst 18838 235 20304 20310 18840
refl 20305
law 20312
subst 20308 20304 235 20311 20313
+ 20301 1
+ 541 738
= 20315 20316
+ 14854 1
+ 599 8
= 20318 20319
all 20320
spec 23 69 1980
spec 20321 70 20322
spec 20317 17 20323
subst 20303 20305 20264 20314 20324
= 20298 5027
refl 20296
law 20327
subst 20326 68 71 1980 20328
subst 20299 20300 20264 20325 20329
mulS 17 8
law 20331
subst 20295 20296 20264 20330 20332
= 20291 321
refl 20263
law 20335
subst 20334 19120 9 19138 20336
subst 20292 20293 20264 20333 20337
intro 20338
gen 20339
mp 20267 20290 20340
gen 20341
gen 20342
mp 75 20262 20343
intro 20344
= 236 11459
imp 65 20346
all 20347
= 20128 48
ind 65
= 16675 1
subst 20351 0 48 14791 20132
mp 20349 20350 20352
= 18916 1
= 20189 1
+ 64 5
* 6 17
= 1 20357
spec 62 1 1980
spec 61 5 20359
refl 11459
law 20361
subst 20358 11459 20356 20360 20362
= 20189 42
refl 20187
law 20365
subst 20364 59 64 1980 20366
subst 20355 20356 11459 20363 20367
subst 20354 20187 11459 20368 20194
intro 20369
gen 20370
mp 20348 20353 20371
gen 20372
mp 67 20345 20373
intro 20374
* 6 208
+ 236 208
= 20376 20377
imp 61 20378
all 20379
+ 20128 0
= 18622 20381
ind 61
= 18626 1
+ 16675 0
= 1 20385
add0 20128
law 20387
refl 20381
law 20389
subst 20386 20381 20128 20388 20390
subst 2046 20128 20381 20391 20165
subst 20384 0 20381 20392 18630
mp 20382 20383 20393
* 183 6
= 20395 1
+ 9453 183
= 20397 1
+ 60 6
+ 69 5
+ 20400 183
= 20401 1
+ 60 5
s 20403
+ 20400 17
s 20405
= 20406 1
+ 20187 1
s 20408
+ 20189 5
s 20410
= 20411 1
+ 20187 208
+ 20189 6
= 20414 19364
refl 20413
law 20416
subst 20415 20187 236 20197 20417
= 1 20414
addS 20187 1
law 20420
subst 20419 20413 20409 20421 20417
subst 20412 20413 20377 20418 20422
= 20406 208
+ 20400 1
+ 300 5
= 20425 20426
+ 1491 1
+ 542 5
= 20428 20429
all 20430
spec 29 59 1980
spec 20431 1 20432
spec 20427 5 20433
refl 20404
law 20435
subst 20424 20403 20408 20434 20436
subst 20407 20409 20377 20423 20437
addS 60 5
law 20439
subst 20402 20404 20377 20438 20440
= 20397 19368
subst 20442 58 60 1980 18747
subst 20398 20399 20377 20441 20443
mulS 6 1
law 20445
subst 20396 18745 20377 20444 20446
intro 20447
gen 20448
mp 20380 20394 20449
gen 20450
mp 63 20375 20451
intro 20452
* 51 208
= 20454 208
imp 56 20455
all 20456
* 51 0
= 20458 0
ind 56
mul0 51
law 20461
mp 20459 20460 20462
* 51 6
= 20464 1
+ 55 51
+ 1159 51
= 20467 1
+ 55 0
s 20469
+ 1159 0
s 20471
= 20472 1
s 55
= 1160 208
refl 20474
law 20476
subst 20475 55 1 1980 20477
= 20472 208
add0 55
law 20480
refl 20470
law 20482
subst 20479 20469 55 20481 20483
subst 20473 20474 208 20478 20484
addS 55 0
law 20486
subst 20468 20470 208 20485 20487
mulS 51 1
law 20489
subst 20465 20466 208 20488 20490
intro 20491
gen 20492
mp 20457 20463 20493
mp 57 20453 20494
intro 20495
= 1847 1
+ 20128 1
+ 16675 5
= 20499 1
= 20499 13
refl 20498
law 20502
subst 20501 20128 0 20132 20503
subst 20500 2 1 15924 20504
mulS 1 0
law 20506
subst 20497 20498 1 20505 20507
gen 20508
mp 54 20496 20509
intro 20510
* 0 208
= 20512 0
imp 49 20513
all 20514
* 0 0
= 20516 0
ind 49
mul0 0
law 20519
mp 20517 20518 20520
* 0 6
= 20522 1
+ 48 0
+ 841 0
= 20525 1
add0 48
law 20527
subst 20526 48 0 1980 20528
mulS 0 1
law 20530
subst 20523 20524 0 20529 20531
intro 20532
gen 20533
mp 20515 20521 20534
mp 50 20511 20535
intro 20536
= 128 25
imp 20538 12015
= 143 8
imp 20540 15975
all 20541
spec 40 17 1980
spec 20542 5 20543
spec 20539 1 20544
= 150 1
= 17505 1
spec 14 5 9225
subst 20547 13 8 20548 1980
subst 20546 42 8 20549 17536
mp 36 20545 20550
intro 20551
gen 20552
gen 20553
gen 20554
mp 47 20537 20555
intro 20556
+ 17 208
= 20558 19120
imp 20559 37
imp 38 20560
all 20561
= 9197 9229
imp 20563 119
ind 38
subst 20096 9229 1 9233 1980
subst 615 9197 1 20566 19380
intro 20567
mp 20564 20565 20568
= 19416 9
inj 25 8
law 20571
+ 127 6
= 20573 1
subst 20574 19120 9 19138 1980
= 1 20573
addS 17 1
law 20577
refl 20558
law 20579
subst 20576 20558 19416 20578 20580
subst 19419 20558 9 20575 20581
mp 20570 20572 20582
mp 36 1980 20583
intro 20584
intro 20585
gen 20586
mp 20562 20569 20587
gen 20588
gen 20589
mp 41 20557 20590
intro 20591
+ 127 18
= 20593 1
+ 17964 5
= 20595 1
+ 6574 1
+ 18049 1
= 20598 7315
spec 6522 17 6523
spec 20599 1 20600
= 20595 13
spec 5028 5 5029
refl 19
law 20604
subst 20602 18 6574 20603 20605
subst 20596 20597 31 20601 20606
= 1 20595
+ 17964 1
= 20609 7314
spec 7339 5 7340
spec 20610 1 20611
subst 20608 19 20 20612 20605
subst 20594 19 31 20607 20613
gen 20614
gen 20615
gen 20616
mp 35 20592 20617
intro 20618
+ 17 13
+ 150 17
= 1 20621
spec 7339 1 7340
spec 6521 5 20623
refl 26
law 20625
subst 20622 26 20620 20624 20626
= 20593 128
refl 20
law 20629
subst 20628 8 13 6831 20630
subst 20594 20620 26 20627 20631
subst 20596 20 26 20632 20612
gen 20633
gen 20634
gen 20635
mp 30 20619 20636
intro 20637
+ 18 208
+ 17 19120
= 20639 20640
imp 21 20641
all 20642
+ 8 0
+ 5 9229
= 20644 20645
ind 21
+ 18 0
= 20648 1
= 18 25
= 1 9197
refl 9229
law 20652
subst 20651 9229 1 9233 20653
refl 8
law 20655
subst 20650 1 9229 20654 20656
add0 8
law 20658
subst 20649 8 20645 20657 20659
mp 20646 20647 20660
+ 17964 6
= 20662 1
s 19
s 20595
= 20665 1
s 20
s 20593
= 20668 1
+ 17 9
+ 127 19133
= 20671 128
refl 20670
law 20673
subst 20672 9 19120 19141 20674
= 1 20671
addS 17 8
law 20677
subst 20676 20670 20667 20678 20674
subst 20669 20670 20640 20675 20679
= 20665 208
refl 20664
law 20682
subst 20681 19 20 1980 20683
subst 20666 20667 20640 20680 20684
addS 18 1
law 20686
subst 20663 20664 20640 20685 20687
intro 20688
gen 20689
mp 20643 20661 20690
gen 20691
gen 20692
mp 24 20638 20693
intro 20694
= 19120 9167
imp 14 20696
all 20697
= 9229 2
ind 14
= 1 17989
refl 2
law 20702
subst 20701 2 1 15924 20703
subst 20094 1 2 20704 9233
mp 20699 20700 20705
s 13
= 1 9170
spec 11 1 1980
spec 10 5 20709
subst 20708 9167 20707 20710 9245
= 19133 208
refl 9
law 20713
subst 20712 8 13 1980 20714
subst 19134 20707 9167 20711 20715
subst 19376 9 9167 20716 19138
intro 20717
gen 20718
mp 20698 20706 20719
gen 20720
mp 16 20695 20721
intro 20722
+ 6 208
s 19120
= 20724 20725
imp 10 20726
all 20727
+ 208 0
= 20729 9230
ind 10
+ 6 0
= 20732 1
subst 19317 1 9229 20654 19339
add0 208
law 20735
subst 20733 208 9230 20734 20736
mp 20730 20731 20737
+ 183 6
= 20739 1
s 7
s 9173
= 20742 1
s 9
s 19133
= 20745 208
refl 20744
law 20747
subst 20746 9 19120 19141 20748
= 20742 208
refl 20741
law 20751
subst 20750 7 9 1980 20752
subst 20743 20744 20725 20749 20753
addS 6 1
law 20755
subst 20740 20741 20725 20754 20756
intro 20757
gen 20758
mp 20728 20738 20759
gen 20760
mp 12 20723 20761
intro 20762
+ 0 208
= 20764 208
imp 3 20765
all 20766
+ 0 0
= 20768 0
ind 3
add0 0
law 20771
mp 20769 20770 20772
+ 0 6
= 20774 1
s 2
s 17989
= 20777 208
refl 20776
law 20779
subst 20778 2 1 1980 20780
addS 0 1
law 20782
subst 20775 20776 208 20781 20783
intro 20784
gen 20785
mp 20767 20773 20786
mp 4 20763 20787"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 13 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 6 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0))))) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0)))))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))) ∧ ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∀ n3 : Nat, (((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n3 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4)))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))))))))))))))))) :=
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
