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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
imp 9 9
all 10
all 11
z
= 0 13
imp 14 6
* 4 2
= 16 0
s 13
+ 18 2
= 19 0
imp 20 6
all 21
imp 22 6
+ 0 2
v n3
= 24 25
imp 26 6
all 27
imp 28 6
= 4 13
= 2 13
imp 30 31
s 4
+ 33 2
= 34 25
imp 35 6
all 36
imp 37 6
* 0 4
+ 39 2
= 40 25
imp 41 6
imp 38 42
imp 43 6
imp 44 6
all 45
imp 46 6
imp 23 47
imp 48 6
imp 32 49
imp 50 6
= 19 4
imp 52 6
all 53
imp 54 6
imp 55 6
imp 51 56
imp 57 6
imp 58 6
imp 29 59
imp 60 6
imp 61 6
imp 23 62
imp 63 6
imp 17 64
imp 15 65
all 66
all 67
all 68
+ 4 2
= 70 0
imp 71 6
all 72
imp 73 6
imp 30 6
imp 74 75
imp 55 76
all 77
all 78
v n4
= 80 13
imp 81 6
s 80
+ 83 2
= 84 0
imp 85 6
all 86
imp 87 6
* 25 0
= 89 80
= 16 80
imp 91 38
imp 90 92
imp 88 93
imp 82 94
all 95
all 96
all 97
all 98
all 99
* 2 4
= 101 0
imp 17 102
all 103
all 104
all 105
= 18 13
imp 107 107
= 19 18
imp 109 6
all 110
imp 111 6
= 34 18
imp 113 6
all 114
imp 115 6
* 18 18
+ 117 2
= 118 18
imp 119 6
imp 116 120
imp 121 6
imp 122 6
all 123
imp 124 6
imp 112 125
imp 126 6
imp 108 127
imp 128 6
= 117 18
imp 130 6
imp 129 131
imp 132 6
* 25 2
= 134 0
imp 135 6
all 136
imp 137 6
imp 14 31
= 19 25
imp 140 6
all 141
imp 142 6
= 34 80
imp 144 6
all 145
imp 146 6
* 25 4
+ 148 2
= 149 0
imp 150 6
imp 147 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 143 156
imp 157 6
imp 139 158
imp 159 6
* 0 2
= 161 4
imp 160 162
imp 138 163
all 164
all 165
all 166
imp 17 6
all 168
imp 169 6
imp 74 6
imp 55 171
imp 172 6
imp 170 173
imp 75 174
all 175
all 176
* 18 2
= 178 4
imp 179 6
all 180
imp 181 6
all 182
= 16 4
imp 184 6
all 185
imp 186 6
all 187
imp 188 6
imp 183 189
imp 190 6
imp 191 6
imp 177 192
imp 193 6
imp 194 6
imp 167 195
imp 196 6
imp 197 6
imp 133 198
imp 199 6
imp 200 6
imp 106 201
imp 202 6
imp 203 6
imp 100 204
imp 205 6
imp 206 6
imp 79 207
imp 208 6
imp 209 6
imp 69 210
imp 211 6
imp 212 6
imp 12 213
imp 214 6"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 55 5
imp 88 83
all 89
imp 90 83
all 91
= 8 5
imp 93 83
all 94
imp 95 83
all 96
= 2 5
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
s 17
+ 158 1
= 159 6
imp 160 83
all 161
imp 162 83
imp 107 163
all 164
all 165
= 7 5
imp 167 83
all 168
imp 169 83
imp 170 83
all 171
= 159 5
imp 173 83
all 174
imp 175 83
imp 103 83
imp 176 177
all 178
all 179
= 1 0
imp 181 83
s 1
= 5 183
imp 184 83
all 185
imp 186 83
imp 182 187
all 188
imp 107 83
= 8 17
imp 191 83
all 192
imp 193 83
imp 190 194
all 195
all 196
imp 177 176
imp 107 198
all 199
all 200
imp 194 103
imp 107 202
all 203
all 204
imp 176 176
all 206
all 207
+ 51 1
= 209 5
imp 210 83
all 211
imp 212 83
= 25 69
imp 214 83
all 215
imp 216 83
imp 213 217
all 218
all 219
= 70 5
imp 221 83
all 222
imp 223 83
imp 182 107
imp 224 225
all 226
all 227
= 7 111
imp 229 83
all 230
imp 231 83
+ 69 1
= 233 111
imp 234 83
imp 232 235
imp 236 83
= 17 0
= 5 0
imp 238 239
= 209 111
imp 241 83
all 242
imp 243 83
= 7 126
imp 245 83
all 246
imp 247 83
* 111 17
+ 249 1
= 250 126
imp 251 83
imp 248 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 244 257
imp 258 83
imp 240 259
imp 260 83
imp 237 261
all 262
all 263
all 264
all 265
imp 238 83
= 59 17
= 209 17
imp 269 83
all 270
imp 271 83
= 25 111
imp 273 83
all 274
imp 275 83
imp 239 181
imp 237 83
all 278
imp 279 83
imp 272 280
imp 281 83
imp 277 282
imp 283 83
imp 213 83
imp 284 285
imp 286 83
imp 287 83
imp 276 288
imp 289 83
imp 290 83
imp 272 291
imp 292 83
imp 268 293
imp 267 294
all 295
all 296
all 297
imp 239 83
imp 194 299
imp 213 300
all 301
all 302
= 7 17
imp 304 83
all 305
imp 306 83
imp 190 307
all 308
all 309
s 126
+ 311 1
= 312 111
imp 313 83
all 314
imp 315 83
s 145
+ 317 1
= 318 147
imp 319 83
all 320
imp 321 83
imp 107 322
imp 272 323
imp 316 324
all 325
all 326
all 327
all 328
= 126 0
imp 330 83
= 312 17
imp 332 83
all 333
imp 334 83
= 249 126
= 59 126
imp 337 232
imp 336 338
imp 335 339
imp 331 340
all 341
all 342
all 343
all 344
all 345
= 64 17
imp 268 347
all 348
all 349
all 350
= 51 0
imp 352 352
= 209 51
imp 354 83
all 355
imp 356 83
= 7 51
imp 358 83
all 359
imp 360 83
* 51 51
+ 362 1
= 363 51
imp 364 83
imp 361 365
imp 366 83
imp 367 83
all 368
imp 369 83
imp 357 370
imp 371 83
imp 353 372
imp 373 83
= 362 51
imp 375 83
imp 374 376
imp 377 83
imp 213 187
all 379
v n5
s 381
= 312 382
imp 383 83
all 384
imp 385 83
* 311 5
+ 387 111
= 388 381
* 311 1
+ 390 17
= 391 381
imp 392 194
imp 389 393
imp 386 394
all 395
all 396
all 397
all 398
all 399
all 400
s 111
+ 402 1
= 403 381
imp 404 83
all 405
imp 406 83
* 126 111
+ 408 17
= 409 381
imp 410 83
imp 407 411
imp 412 83
= 7 381
imp 414 83
all 415
imp 416 83
* 126 5
+ 418 1
= 419 381
imp 420 83
imp 417 421
imp 422 83
= 111 5
= 17 1
imp 425 83
imp 424 426
imp 427 83
imp 423 428
imp 413 429
all 430
all 431
all 432
all 433
all 434
all 435
imp 238 181
+ 147 1
= 438 126
imp 439 83
imp 248 440
imp 441 83
imp 442 83
all 443
imp 444 83
imp 244 445
imp 446 83
imp 437 447
imp 448 83
imp 449 103
imp 261 450
all 451
all 452
all 453
all 454
* 111 1
= 456 17
imp 457 83
all 458
imp 459 83
= 438 17
imp 461 83
imp 248 462
imp 463 83
imp 464 83
all 465
imp 466 83
imp 244 467
imp 468 83
imp 437 469
imp 470 83
imp 471 221
imp 460 472
all 473
all 474
all 475
= 48 5
imp 477 83
all 478
imp 479 83
imp 480 181
all 481
imp 268 83
all 483
imp 484 83
imp 194 83
imp 213 486
imp 487 83
imp 485 488
imp 299 489
all 490
all 491
imp 87 83
imp 92 493
imp 494 83
imp 495 83
imp 492 496
imp 497 83
imp 498 83
imp 476 499
imp 500 83
imp 501 83
imp 378 502
imp 503 83
imp 504 83
imp 351 505
imp 506 83
imp 507 83
imp 346 508
imp 509 83
imp 510 83
imp 303 511
imp 512 83
imp 513 83
imp 298 514
imp 515 83
hyp
mp 208 517 517
mp 298 517 517
mp 303 517 517
mp 346 517 517
mp 351 517 517
mp 378 517 517
mp 476 517 517
mp 492 517 517
mp 92 517 517
mp 87 526 517
intro 527
mp 495 525 528
intro 529
mp 498 524 530
intro 531
mp 501 523 532
intro 533
mp 504 522 534
intro 535
mp 507 521 536
intro 537
mp 510 520 538
intro 539
mp 513 519 540
intro 541
mp 516 518 542
intro 543
intro 544
spec 86 1 517
gen 546
mp 87 545 547
intro 548
spec 91 1 517
gen 550
mp 92 549 551
intro 552
= 0 1
imp 554 83
imp 555 213
imp 101 556
spec 200 0 517
spec 557 1 558
spec 101 1 517
mp 101 559 560
= 48 17
imp 562 83
all 563
imp 564 83
spec 481 5 517
= 59 111
imp 567 83
all 568
imp 569 83
subst 570 1 0 517 517
mp 565 566 571
mp 239 517 572
intro 573
refl 0
law 575
subst 181 0 1 517 576
mp 181 574 577
intro 578
mp 555 561 579
mp 213 517 580
spec 227 1 517
spec 226 5 582
mp 485 583 517
mp 299 584 517
mp 194 581 585
intro 586
intro 587
intro 588
gen 589
gen 590
mp 492 553 591
intro 592
spec 49 1 517
* 0 5
= 1 595
refl 48
law 597
subst 596 48 5 517 598
subst 425 48 0 594 599
mp 239 517 600
intro 601
gen 602
mp 479 517 603
intro 604
dne 605
intro 606
gen 607
mp 482 593 608
intro 609
= 147 17
= 111 0
imp 612 83
= 145 1
* 126 1
= 145 615
imp 612 181
= 209 126
imp 618 83
all 619
imp 620 83
= 419 111
imp 622 83
imp 417 623
imp 624 83
imp 625 83
all 626
imp 627 83
imp 621 628
imp 629 83
imp 617 630
imp 631 83
imp 612 239
= 146 111
imp 634 83
imp 417 635
imp 636 83
imp 637 83
all 638
imp 639 83
imp 621 640
imp 641 83
imp 633 642
imp 643 83
imp 330 238
= 209 381
imp 646 83
all 647
imp 648 83
v n6
= 7 650
imp 651 83
all 652
imp 653 83
* 381 111
+ 655 1
= 656 126
imp 657 83
imp 654 658
imp 659 83
imp 660 83
all 661
imp 662 83
imp 649 663
imp 664 83
imp 645 665
imp 666 83
imp 330 181
* 381 5
+ 669 1
= 670 126
imp 671 83
imp 654 672
imp 673 83
imp 674 83
all 675
imp 676 83
imp 649 677
imp 678 83
imp 668 679
imp 680 83
imp 681 425
imp 667 682
= 381 0
imp 684 239
= 209 650
imp 686 83
all 687
imp 688 83
v n7
= 7 690
imp 691 83
all 692
imp 693 83
* 650 17
+ 695 1
= 696 381
imp 697 83
imp 694 698
imp 699 83
imp 700 83
all 701
imp 702 83
imp 689 703
imp 704 83
imp 685 705
imp 706 83
imp 684 181
* 650 5
+ 709 1
= 710 381
imp 711 83
imp 694 712
imp 713 83
imp 714 83
all 715
imp 716 83
imp 689 717
imp 718 83
imp 708 719
imp 720 83
imp 721 103
imp 707 722
all 723
= 250 650
imp 725 83
imp 248 726
imp 727 83
imp 728 83
all 729
imp 730 83
imp 244 731
imp 732 83
imp 240 733
imp 734 83
= 438 650
imp 736 83
imp 248 737
imp 738 83
imp 739 83
all 740
imp 741 83
imp 244 742
imp 743 83
imp 437 744
imp 745 83
imp 746 103
imp 735 747
all 748
all 749
spec 454 17 517
spec 750 111 751
spec 724 5 752
spec 683 1 753
mp 644 754 517
+ 456 0
= 756 17
imp 757 83
imp 621 758
imp 759 83
imp 330 239
* 381 17
+ 762 1
= 763 126
imp 764 83
imp 654 765
imp 766 83
imp 767 83
all 768
imp 769 83
imp 649 770
imp 771 83
imp 761 772
imp 773 83
imp 625 774
imp 674 707
all 776
= 233 381
imp 778 83
imp 232 779
imp 780 83
imp 781 735
all 782
all 783
spec 265 17 517
spec 784 111 785
spec 777 1 786
spec 775 0 787
= 0 111
imp 789 83
= 2 126
imp 791 83
all 792
imp 793 83
spec 557 111 558
spec 101 111 517
mp 794 795 796
subst 181 0 111 517 576
mp 612 517 798
intro 799
mp 790 797 800
mp 621 517 801
+ 418 0
= 803 1
* 1 111
= 1 418
* 1 126
= 615 807
spec 66 111 517
spec 808 1 809
refl 456
law 811
subst 806 456 805 810 812
+ 805 0
add0 805
law 815
+ 1 0
= 803 817
refl 756
law 819
subst 818 456 805 810 820
subst 804 814 805 816 821
subst 804 805 456 813 822
subst 804 456 17 517 823
mp 757 802 824
intro 825
mp 760 788 826
mp 632 755 827
refl 147
law 829
subst 616 5 1 828 830
subst 614 456 17 517 831
mp 611 517 832
intro 833
* 0 17
= 835 1
= 595 1
= 595 64
= 1 126
refl 111
law 840
subst 839 111 0 517 841
subst 838 0 111 842 598
subst 837 456 17 517 843
subst 596 48 0 594 598
spec 49 5 517
subst 836 0 48 845 846
subst 836 48 17 844 847
* 1 17
= 145 849
subst 850 111 0 517 830
subst 614 595 17 848 851
mp 611 517 852
intro 853
mp 613 834 854
intro 855
dne 856
mp 611 517 857
intro 858
gen 859
mp 459 517 860
intro 861
dne 862
intro 863
intro 864
gen 865
gen 866
gen 867
mp 476 610 868
intro 869
mp 258 517 517
intro 871
intro 872
mp 260 517 873
intro 874
dne 875
= 0 17
imp 877 83
= 2 111
imp 879 83
all 880
imp 881 83
spec 557 17 558
spec 101 17 517
mp 882 883 884
subst 181 0 17 517 576
mp 238 517 886
intro 887
mp 878 885 888
mp 244 876 889
= 146 381
imp 891 83
imp 417 892
imp 893 83
imp 894 83
all 895
imp 896 83
imp 621 897
imp 898 83
imp 633 899
mp 898 517 517
intro 901
intro 902
mp 900 517 903
intro 904
dne 905
mp 621 906 801
= 111 17
imp 908 177
= 159 381
imp 910 83
all 911
imp 912 83
+ 408 5
= 914 381
imp 915 83
imp 913 916
imp 917 83
= 403 650
imp 919 83
all 920
imp 921 83
* 381 126
+ 923 17
= 924 650
imp 925 83
imp 922 926
imp 927 83
= 656 650
imp 929 83
imp 654 930
imp 931 83
= 126 111
imp 933 426
imp 934 83
imp 932 935
imp 928 936
= 312 690
imp 938 83
all 939
imp 940 83
* 650 381
+ 942 111
= 943 690
imp 944 83
imp 941 945
imp 946 83
= 710 690
imp 948 83
imp 694 949
imp 950 83
= 381 5
= 111 1
imp 953 83
imp 952 954
imp 955 83
imp 951 956
imp 947 957
all 958
v n8
= 403 960
imp 961 83
all 962
imp 963 83
* 690 650
+ 965 17
= 966 960
imp 967 83
imp 964 968
imp 969 83
= 7 960
imp 971 83
all 972
imp 973 83
* 690 5
+ 975 1
= 976 960
imp 977 83
imp 974 978
imp 979 83
= 650 5
imp 981 426
imp 982 83
imp 980 983
imp 970 984
all 985
all 986
v n9
= 403 988
imp 989 83
all 990
imp 991 83
* 960 111
+ 993 17
= 994 988
imp 995 83
imp 992 996
imp 997 83
= 7 988
imp 999 83
all 1000
imp 1001 83
* 960 5
+ 1003 1
= 1004 988
imp 1005 83
imp 1002 1006
imp 1007 83
imp 1008 428
imp 998 1009
all 1010
all 1011
all 1012
v n10
= 409 1014
imp 1015 83
imp 407 1016
imp 1017 83
= 419 1014
imp 1019 83
imp 417 1020
imp 1021 83
imp 1022 428
imp 1018 1023
all 1024
all 1025
all 1026
all 1027
spec 435 381 517
spec 1028 126 1029
spec 1013 111 1030
spec 987 5 1031
spec 959 17 1032
spec 937 1 1033
mp 918 1034 517
mp 894 1035 517
mp 908 517 517
intro 1037
intro 1038
mp 909 1036 1039
intro 1040
dne 1041
intro 1042
mp 891 517 517
intro 1044
intro 1045
mp 893 517 1046
intro 1047
dne 1048
mp 891 1043 1049
intro 1050
mp 417 517 517
intro 1052
intro 1053
mp 893 517 1054
intro 1055
dne 1056
mp 417 1051 1057
intro 1058
mp 894 1059 517
mp 908 517 1060
intro 1061
gen 1062
mp 896 907 1063
intro 1064
dne 1065
intro 1066
mp 251 517 517
intro 1068
intro 1069
mp 253 517 1070
intro 1071
dne 1072
mp 251 1067 1073
intro 1074
mp 248 517 517
intro 1076
intro 1077
mp 253 517 1078
intro 1079
dne 1080
mp 248 1075 1081
intro 1082
mp 254 1083 517
mp 37 517 1084
intro 1085
gen 1086
mp 256 890 1087
intro 1088
dne 1089
mp 103 517 1090
intro 1091
= 1 5
mp 437 517 517
intro 1094
intro 1095
mp 448 517 1096
intro 1097
dne 1098
mp 238 1099 517
refl 1
law 1101
subst 1093 1 0 1100 1102
mp 240 517 517
intro 1104
intro 1105
mp 260 517 1106
intro 1107
dne 1108
mp 238 1109 517
subst 425 0 1 1103 1110
mp 103 517 1111
intro 1112
mp 267 1092 1113
intro 1114
dne 1115
intro 1116
intro 1117
gen 1118
gen 1119
gen 1120
gen 1121
mp 455 870 1122
intro 1123
= 381 183
imp 1125 83
all 1126
spec 379 126 517
= 209 402
imp 1129 83
all 1130
imp 1131 83
= 209 311
imp 1133 83
all 1134
imp 1135 83
= 312 5
imp 1137 83
all 1138
imp 1139 83
imp 1140 213
imp 1136 1141
imp 107 213
imp 272 1143
all 1144
spec 124 51 517
spec 1145 158 1146
spec 1142 126 1147
= 209 6
imp 1149 83
all 1150
imp 1151 83
imp 101 1152
spec 165 0 517
spec 1153 17 1154
mp 882 1155 884
mp 1132 1148 1156
mp 407 517 517
intro 1158
intro 1159
mp 412 517 1160
intro 1161
dne 1162
mp 407 1157 1163
mp 649 1128 1164
= 126 17
imp 424 83
imp 1166 1167
imp 1168 83
= 312 6
imp 1170 83
all 1171
imp 1172 83
* 183 126
+ 1174 111
= 1175 650
imp 1176 83
imp 1173 1177
imp 1178 83
* 183 17
+ 1180 5
= 1181 650
imp 1182 83
imp 163 1183
imp 1184 83
= 112 381
imp 1186 83
all 1187
imp 1188 83
+ 381 1
= 1190 111
imp 1191 83
all 1192
imp 1193 83
+ 650 1
= 1195 5
imp 1196 83
all 1197
imp 1198 83
= 8 650
imp 1200 83
all 1201
imp 1202 83
= 381 1
imp 1203 1204
imp 1199 1205
spec 204 126 517
spec 1206 17 1207
= 403 158
imp 1209 83
all 1210
imp 1211 83
* 6 111
+ 1213 17
= 1214 690
+ 58 126
= 1216 690
= 8 126
imp 1218 83
all 1219
imp 1220 83
imp 1217 1221
imp 1215 1222
imp 1212 1223
= 312 402
imp 1225 83
all 1226
imp 1227 83
* 158 5
+ 1229 111
= 1230 960
* 158 1
+ 1232 381
= 1233 960
imp 1234 194
imp 1231 1235
imp 1228 1236
all 1237
+ 382 1
= 1239 311
imp 1240 83
all 1241
imp 1242 83
* 402 5
+ 1244 126
= 1245 988
* 402 1
+ 1247 17
= 1248 988
imp 1249 194
imp 1246 1250
imp 1243 1251
all 1252
all 1253
= 388 1014
= 391 1014
imp 1256 194
imp 1255 1257
imp 386 1258
all 1259
all 1260
all 1261
v n11
= 388 1263
= 391 1263
imp 1265 194
imp 1264 1266
imp 386 1267
all 1268
all 1269
all 1270
all 1271
spec 400 650 517
spec 1272 1 1273
spec 1262 5 1274
spec 1254 111 1275
spec 1238 17 1276
spec 1224 126 1277
mp 163 1278 517
mp 1182 1279 517
mp 1176 1280 517
mp 1194 1208 1281
= 1239 158
imp 1283 83
all 1284
imp 1285 83
* 6 381
+ 1287 126
= 1288 690
+ 58 17
= 1290 690
imp 1291 1203
imp 1289 1292
imp 1286 1293
s 650
+ 1295 1
= 1296 402
imp 1297 83
all 1298
imp 1299 83
+ 1229 381
= 1301 960
+ 1232 111
= 1303 960
imp 1304 194
imp 1302 1305
imp 1300 1306
all 1307
s 690
+ 1309 1
= 1310 311
imp 1311 83
all 1312
imp 1313 83
+ 1244 650
= 1315 988
imp 1316 1250
imp 1314 1317
all 1318
all 1319
spec 1262 111 1274
spec 1320 5 1321
spec 1308 126 1322
spec 1294 17 1323
mp 1173 1324 517
mp 1176 1325 517
mp 1182 1326 517
mp 1189 1282 1327
mp 1166 517 1328
+ 1174 5
= 1175 1330
+ 1 126
= 1332 42
imp 1333 1166
+ 1 381
= 1335 13
imp 1336 952
all 1337
spec 46 111 517
spec 1338 5 1339
spec 1334 1174 1340
= 1288 1
= 690 1
= 1214 1290
= 1 381
refl 126
law 1346
subst 1345 126 17 1328 1347
refl 1181
law 1349
subst 1344 17 126 1348 1350
= 1 1214
subst 1352 1181 650 517 1350
subst 1343 1181 1330 1351 1353
subst 1342 650 1330 1354 517
mp 1331 1341 1355
mp 424 1329 1356
intro 1357
intro 1358
mp 1182 517 517
intro 1360
intro 1361
mp 1184 517 1362
intro 1363
dne 1364
mp 1182 1359 1365
intro 1366
mp 163 517 517
intro 1368
intro 1369
mp 1184 517 1370
intro 1371
dne 1372
mp 163 1367 1373
intro 1374
= 403 5
imp 1376 83
all 1377
imp 1378 83
+ 805 17
= 1380 690
imp 1381 83
imp 1379 1382
imp 1383 83
subst 1384 381 183 517 517
mp 1185 1375 1385
intro 1386
mp 1176 517 517
intro 1388
intro 1389
mp 1178 517 1390
intro 1391
dne 1392
mp 1176 1387 1393
intro 1394
mp 1173 517 517
intro 1396
intro 1397
mp 1178 517 1398
intro 1399
dne 1400
mp 1173 1395 1401
intro 1402
= 1239 5
imp 1404 83
all 1405
imp 1406 83
* 1 381
+ 1408 126
= 1409 690
imp 1410 83
imp 1407 1411
imp 1412 83
subst 1413 381 183 517 517
mp 1179 1403 1414
mp 1169 517 1415
intro 1416
gen 1417
mp 1127 1165 1418
intro 1419
dne 1420
intro 1421
intro 1422
gen 1423
gen 1424
gen 1425
gen 1426
gen 1427
gen 1428
mp 436 1124 1429
intro 1430
* 382 17
+ 1432 126
s 1433
+ 1434 1
= 1435 1433
imp 1436 83
all 1437
imp 1438 83
spec 171 388 517
* 382 5
+ 1441 111
+ 1442 1
= 1443 1433
imp 1444 83
all 1445
imp 1446 83
= 1435 1442
imp 1448 83
all 1449
imp 1450 83
* 1295 111
+ 1452 381
s 1453
+ 1454 1
* 1295 17
+ 1456 126
= 1455 1457
imp 1458 83
all 1459
imp 1460 83
+ 1457 1
= 1462 5
imp 1463 83
all 1464
imp 1465 83
= 1455 5
imp 1467 83
all 1468
imp 1469 83
imp 1466 1470
imp 1461 1471
* 1309 126
+ 1473 650
s 1474
+ 1475 1
= 1476 17
imp 1477 83
all 1478
imp 1479 83
= 1476 5
imp 1481 83
all 1482
imp 1483 83
imp 107 1484
imp 1480 1485
all 1486
s 388
spec 124 1488 517
spec 1487 391 1489
spec 1472 388 1490
+ 1432 382
+ 1492 1
= 1493 1442
imp 1494 83
all 1495
imp 1496 83
= 1435 1492
imp 1498 83
all 1499
imp 1500 83
+ 1452 1295
= 1455 1502
imp 1503 83
all 1504
imp 1505 83
+ 1502 1
= 1507 5
imp 1508 83
all 1509
imp 1510 83
imp 1511 1470
imp 1506 1512
+ 387 311
spec 1487 1514 1489
spec 1513 391 1515
+ 1432 311
+ 1517 1
= 1518 1492
imp 1519 83
all 1520
imp 1521 83
= 1435 1517
imp 1523 83
all 1524
imp 1525 83
+ 1452 382
= 1455 1527
imp 1528 83
all 1529
imp 1530 83
+ 1527 1
= 1532 5
imp 1533 83
all 1534
imp 1535 83
imp 1536 1470
imp 1531 1537
+ 387 402
spec 1487 1539 1489
spec 1538 1514 1540
= 1488 1539
= 1434 1
imp 1543 1470
spec 109 1488 517
spec 1544 1539 1545
= 1 1517
addS 387 111
law 1548
refl 1539
law 1550
subst 1547 1539 1488 1549 1551
mp 1542 1546 1552
mp 1526 1541 1553
+ 1432 1
= 1555 1432
imp 1556 83
all 1557
imp 1558 83
+ 1452 1
= 1560 1452
imp 1561 83
all 1562
imp 1563 83
+ 1452 5
= 1532 1565
imp 1566 83
all 1567
imp 1568 83
imp 1407 1569
imp 1564 1570
+ 1473 1
= 1572 1473
imp 1573 83
all 1574
imp 1575 83
+ 1473 17
+ 1577 1
+ 1473 5
= 1578 1579
imp 1580 83
all 1581
imp 1582 83
imp 107 1583
imp 1576 1584
all 1585
s 960
* 1587 381
+ 1588 1
= 1589 111
imp 1590 83
all 1591
imp 1592 83
+ 1588 17
+ 1594 1
= 1595 134
imp 1596 83
all 1597
imp 1598 83
imp 107 1599
imp 1593 1600
all 1601
all 1602
spec 143 387 517
spec 1603 387 1604
spec 1586 402 1605
spec 1571 311 1606
spec 96 387 517
mp 1559 1607 1608
mp 386 1609 517
mp 1522 1554 1610
mp 1501 1516 1611
+ 1441 1
= 1613 1442
imp 1614 83
all 1615
imp 1616 83
= 1493 1441
imp 1618 83
all 1619
imp 1620 83
= 1507 1456
imp 1622 83
all 1623
imp 1624 83
+ 1456 1
= 1626 5
imp 1627 83
all 1628
imp 1629 83
imp 1630 1511
imp 1625 1631
+ 1473 1309
+ 1633 1
= 1634 17
imp 1635 83
all 1636
imp 1637 83
= 1634 5
imp 1639 83
all 1640
imp 1641 83
imp 107 1642
imp 1638 1643
all 1644
spec 124 1514 517
spec 1645 390 1646
spec 1632 391 1647
* 382 158
+ 1649 1
= 1650 1441
imp 1651 83
all 1652
imp 1653 83
= 1493 1649
imp 1655 83
all 1656
imp 1657 83
* 1295 402
= 1507 1659
imp 1660 83
all 1661
imp 1662 83
+ 1659 1
= 1664 5
imp 1665 83
all 1666
imp 1667 83
imp 1668 1511
imp 1663 1669
* 311 6
spec 1645 1671 1646
spec 1670 390 1672
= 1514 1671
= 1492 1
imp 1675 1511
spec 109 1514 517
spec 1676 1671 1677
= 1 1649
mulS 311 5
law 1680
refl 1671
law 1682
subst 1679 1671 1514 1681 1683
mp 1674 1678 1684
mp 1658 1673 1685
= 1239 382
imp 1687 83
all 1688
imp 1689 83
= 1296 1295
imp 1691 83
all 1692
imp 1693 83
* 1295 5
= 1664 1695
imp 1696 83
all 1697
imp 1698 83
imp 1379 1699
imp 1694 1700
= 1310 1309
imp 1702 83
all 1703
imp 1704 83
* 1309 17
+ 1706 1
* 1309 5
= 1707 1708
imp 1709 83
all 1710
imp 1711 83
imp 107 1712
imp 1705 1713
all 1714
+ 1587 1
= 1716 111
imp 1717 83
all 1718
imp 1719 83
* 1587 17
+ 1721 1
= 1722 147
imp 1723 83
all 1724
imp 1725 83
imp 107 1726
imp 1720 1727
all 1728
all 1729
spec 156 311 517
spec 1730 311 1731
spec 1715 6 1732
spec 1701 1 1733
spec 96 311 517
mp 1690 1734 1735
mp 176 1736 517
mp 1654 1686 1737
mp 1621 1648 1738
= 391 391
spec 1615 17 517
refl 391
law 1742
mp 1740 1741 1743
intro 1744
mp 1617 1739 1745
mp 1497 1612 1746
mp 1451 1491 1747
= 391 388
= 1442 1
imp 1750 1466
spec 109 391 517
spec 1751 388 1752
= 1 1433
refl 388
law 1755
subst 1754 388 381 517 1756
subst 1750 381 388 1757 517
mp 1749 1753 1758
mp 1447 1748 1759
mp 1439 1440 1760
intro 1761
spec 309 1 517
spec 308 5 1763
mp 486 1764 517
mp 176 1762 1765
intro 1766
dne 1767
intro 1768
intro 1769
intro 1770
gen 1771
gen 1772
gen 1773
gen 1774
gen 1775
gen 1776
mp 401 1431 1777
intro 1778
spec 188 1 517
imp 213 555
spec 179 0 517
spec 1781 1 1782
mp 213 1783 517
subst 1093 1 0 517 1102
mp 554 1784 1785
intro 1786
mp 182 1780 1787
intro 1788
gen 1789
mp 380 1779 1790
intro 1791
+ 362 0
= 1793 51
imp 1794 83
imp 357 1795
imp 1796 83
imp 367 374
* 51 5
+ 1799 1
= 1800 51
imp 1801 83
imp 361 1802
imp 1803 83
imp 352 239
* 51 17
+ 1806 1
= 1807 51
imp 1808 83
imp 361 1809
imp 1810 83
imp 1811 83
all 1812
imp 1813 83
imp 357 1814
imp 1815 83
imp 1805 1816
imp 1817 83
imp 1804 1818
all 1819
= 233 51
imp 1821 83
imp 232 1822
imp 1823 83
= 250 51
imp 1825 83
imp 248 1826
imp 1827 83
imp 1828 83
all 1829
imp 1830 83
imp 244 1831
imp 1832 83
imp 240 1833
imp 1834 83
imp 1824 1835
all 1836
all 1837
spec 265 51 517
spec 1838 51 1839
spec 1820 51 1840
spec 1798 0 1841
spec 96 51 517
mp 357 517 1843
= 1793 1
+ 51 0
add0 51
law 1847
= 1793 817
spec 56 51 517
refl 1793
law 1851
subst 1849 362 51 1850 1852
subst 1845 1846 51 1848 1853
mp 1794 1844 1854
intro 1855
mp 1797 1842 1856
mp 374 517 1857
mp 375 1858 1850
intro 1859
mp 378 1792 1860
intro 1861
* 5 17
= 1863 1
= 1 69
= 70 849
spec 66 5 517
spec 1866 1 1867
refl 59
law 1869
subst 1865 59 64 1868 1870
subst 1864 59 17 517 1871
intro 1872
gen 1873
gen 1874
gen 1875
mp 351 1862 1876
intro 1877
imp 120 83
= 127 5
imp 1880 83
all 1881
imp 1882 83
imp 1883 83
imp 1884 248
spec 309 17 517
spec 1885 1 1886
= 1239 381
imp 1888 83
all 1889
imp 1890 83
spec 171 126 517
= 1296 5
imp 1893 83
all 1894
imp 1895 83
= 7 249
imp 1897 83
all 1898
imp 1899 83
= 1239 111
imp 1901 83
all 1902
imp 1903 83
s 923
+ 1905 1
= 1906 147
imp 1907 83
all 1908
imp 1909 83
imp 1883 1910
imp 621 1911
imp 1904 1912
= 1296 126
imp 1914 83
all 1915
imp 1916 83
s 695
+ 1918 1
= 1919 418
imp 1920 83
all 1921
imp 1922 83
imp 107 1923
imp 272 1924
imp 1917 1925
all 1926
= 1310 111
imp 1928 83
all 1929
imp 1930 83
* 690 17
s 1932
+ 1933 1
= 1934 147
imp 1935 83
all 1936
imp 1937 83
imp 107 1938
imp 272 1939
imp 1931 1940
all 1941
all 1942
spec 328 111 517
spec 1943 5 1944
spec 1927 17 1945
spec 1913 1 1946
mp 335 1947 517
= 408 1
* 111 0
mul0 111
law 1951
* 126 0
= 615 1953
= 1 111
refl 17
law 1956
subst 1955 17 0 517 1957
refl 1950
law 1959
subst 1954 0 17 1958 1960
subst 1949 1950 0 1952 1961
= 1 408
refl 249
law 1964
subst 1963 249 126 517 1965
subst 1204 249 0 1962 1966
mp 330 517 1967
intro 1968
mp 238 1969 886
intro 1970
mp 878 885 1971
mp 244 1948 1972
mp 120 1973 517
subst 1900 249 126 517 1974
subst 1896 59 126 517 1975
mp 1891 1892 1976
intro 1977
mp 1879 1887 1978
intro 1979
intro 1980
intro 1981
intro 1982
gen 1983
gen 1984
gen 1985
gen 1986
gen 1987
mp 346 1878 1988
intro 1989
* 311 17
+ 1991 1
= 1992 147
imp 1993 83
all 1994
imp 1995 83
= 318 1991
imp 1997 83
all 1998
imp 1999 83
s 655
+ 2001 1
* 382 111
= 2002 2003
imp 2004 83
all 2005
imp 2006 83
+ 2003 1
= 2008 5
imp 2009 83
all 2010
imp 2011 83
= 2002 5
imp 2013 83
all 2014
imp 2015 83
imp 2012 2016
imp 2007 2017
* 650 126
s 2019
+ 2020 1
= 2021 17
imp 2022 83
all 2023
imp 2024 83
= 2021 5
imp 2026 83
all 2027
imp 2028 83
imp 107 2029
imp 2025 2030
all 2031
s 147
spec 124 2033 517
spec 2032 1244 2034
spec 2018 70 2035
+ 145 51
+ 2037 1
= 2038 1991
imp 2039 83
all 2040
imp 2041 83
= 318 2037
imp 2043 83
all 2044
imp 2045 83
+ 655 51
= 2002 2047
imp 2048 83
all 2049
imp 2050 83
+ 2047 1
= 2052 5
imp 2053 83
all 2054
imp 2055 83
imp 2056 2016
imp 2051 2057
+ 147 51
spec 2032 2059 2034
spec 2058 1244 2060
= 2033 2059
= 317 1
imp 2063 2016
spec 109 2033 517
spec 2064 2059 2065
* 5 111
+ 51 2067
= 1 2037
= 2037 1
+ 2067 51
* 17 126
+ 2072 1
+ 1 2072
= 2073 2074
spec 15 2067 517
spec 2075 51 2076
+ 1 51
= 2037 2078
spec 808 5 809
refl 2059
law 2081
subst 2079 147 2067 2080 2082
subst 2070 2071 2068 2077 2083
subst 2069 2059 2068 2084 2082
s 2067
+ 2072 51
= 1 2087
= 2087 1
+ 2067 0
s 2090
+ 2072 0
s 2092
= 2093 183
add0 2067
law 2095
refl 2091
law 2097
subst 2094 2090 2067 2096 2098
addS 2067 0
law 2100
subst 2089 2091 2086 2099 2101
refl 2071
law 2103
subst 2088 2071 2086 2102 2104
= 317 183
refl 2033
law 2107
subst 2106 147 2067 2080 2108
subst 2063 2086 2071 2105 2109
subst 2063 2071 2068 2077 2110
subst 2063 2068 2059 2085 2111
mp 2062 2066 2112
mp 2046 2061 2113
+ 145 17
+ 2115 1
= 2116 1991
imp 2117 83
all 2118
imp 2119 83
= 2038 2115
imp 2121 83
all 2122
imp 2123 83
+ 655 111
= 2052 2125
imp 2126 83
all 2127
imp 2128 83
+ 2125 1
= 2130 5
imp 2131 83
all 2132
imp 2133 83
imp 2134 2056
imp 2129 2135
+ 2019 51
+ 2137 1
= 2138 17
imp 2139 83
all 2140
imp 2141 83
= 2138 5
imp 2143 83
all 2144
imp 2145 83
imp 107 2146
imp 2142 2147
all 2148
+ 147 5
spec 124 2059 517
spec 2149 2150 2151
spec 2136 1244 2152
= 146 145
imp 2154 83
all 2155
imp 2156 83
= 656 655
imp 2158 83
all 2159
imp 2160 83
+ 655 5
= 2052 2162
imp 2163 83
all 2164
imp 2165 83
imp 213 2166
imp 2161 2167
+ 2019 1
= 2169 2019
imp 2170 83
all 2171
imp 2172 83
+ 2019 17
+ 2174 1
+ 2019 5
= 2175 2176
imp 2177 83
all 2178
imp 2179 83
imp 107 2180
imp 2173 2181
all 2182
* 690 381
+ 2184 1
= 2185 111
imp 2186 83
all 2187
imp 2188 83
+ 2184 17
+ 2190 1
= 2191 134
imp 2192 83
all 2193
imp 2194 83
imp 107 2195
imp 2189 2196
all 2197
all 2198
spec 143 147 517
spec 2199 147 2200
spec 2183 51 2201
spec 2168 5 2202
spec 96 147 517
mp 2157 2203 2204
mp 272 2205 517
mp 2124 2153 2206
= 2150 1244
= 2115 1
imp 2209 2134
spec 109 2150 517
spec 2210 1244 2211
+ 5 2067
= 1 1991
= 1991 1
+ 51 111
* 2216 5
+ 51 126
* 2218 17
= 2219 1
+ 1799 147
+ 1806 145
= 2222 1
+ 5 147
+ 17 145
= 2225 25
refl 2224
law 2227
subst 2226 147 2067 2080 2228
+ 1 145
= 2222 2230
spec 56 5 517
refl 2221
law 2233
subst 2231 1799 5 2232 2234
subst 2223 2224 2213 2229 2235
* 2218 1
+ 55 615
= 2237 2238
+ 51 5
* 2240 1
+ 55 59
= 2241 2242
all 2243
spec 80 51 517
spec 2244 111 2245
spec 2239 5 2246
subst 2220 2221 2213 2236 2247
= 1991 849
= 311 1
+ 111 51
= 127 1332
spec 15 111 517
spec 2252 51 2253
+ 126 51
= 1 2255
= 2255 1
+ 111 0
s 2258
+ 126 0
s 2260
= 2261 183
add0 111
law 2263
refl 2259
law 2265
subst 2262 2258 111 2264 2266
addS 111 0
law 2268
subst 2257 2259 402 2267 2269
refl 2251
law 2271
subst 2256 2251 402 2270 2272
subst 2250 2251 2216 2254 2273
refl 1244
law 2275
subst 2249 402 2216 2274 2276
subst 2215 2217 2213 2248 2277
subst 2214 1244 2213 2278 2276
+ 2067 5
spec 2075 5 2076
= 2115 42
refl 2150
law 2283
subst 2282 147 2067 2080 2284
subst 2209 2280 2213 2281 2285
subst 2209 2213 1244 2279 2286
mp 2208 2212 2287
mp 2120 2207 2288
mp 2042 2114 2289
mp 2000 2036 2290
= 1239 126
imp 2292 83
all 2293
imp 2294 83
= 2008 418
imp 2296 83
all 2297
imp 2298 83
imp 120 2299
imp 2295 2300
= 1296 381
imp 2302 83
all 2303
imp 2304 83
= 1626 669
imp 2306 83
all 2307
imp 2308 83
imp 107 2309
imp 2305 2310
all 2311
= 1707 147
imp 2313 83
all 2314
imp 2315 83
imp 107 2316
imp 1931 2317
all 2318
all 2319
spec 156 402 517
spec 2320 17 2321
spec 2312 5 2322
spec 2301 1 2323
mp 316 2324 517
mp 107 2325 517
mp 1996 2291 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
gen 2333
mp 329 1990 2334
intro 2335
imp 1093 83
spec 200 1 517
spec 199 5 2338
= 8 111
imp 2340 83
all 2341
imp 2342 83
imp 1879 2343
spec 196 5 517
spec 2344 1 2345
mp 190 2346 517
mp 194 2339 2347
imp 425 120
spec 109 5 517
spec 2349 1 2350
subst 1093 1 5 517 1102
mp 103 2351 2352
mp 107 517 2353
intro 2354
mp 2337 2348 2355
intro 2356
gen 2357
gen 2358
mp 310 2336 2359
intro 2360
= 209 0
imp 2362 83
all 2363
imp 2364 83
spec 171 0 517
= 8 0
imp 2367 83
all 2368
imp 2369 83
spec 1145 1 1146
spec 1144 0 2371
mp 213 2372 517
subst 107 5 0 517 517
mp 2370 2373 2374
mp 2365 2366 2375
intro 2376
intro 2377
intro 2378
gen 2379
gen 2380
mp 303 2361 2381
intro 2382
= 0 5
imp 2384 83
= 2 17
imp 2386 83
all 2387
imp 2388 83
spec 557 5 558
spec 101 5 517
mp 2389 2390 2391
= 69 1
= 64 595
= 1 17
refl 5
law 2396
subst 2395 5 0 517 2397
subst 2394 0 5 2398 598
subst 2393 48 0 594 2399
subst 1865 59 17 517 1870
subst 953 59 0 2400 2401
mp 238 517 2402
intro 2403
subst 181 0 5 517 576
mp 239 2404 2405
intro 2406
mp 2385 2392 2407
mp 272 517 2408
= 70 111
imp 2410 83
all 2411
imp 2412 83
= 456 5
imp 2414 83
all 2415
imp 2416 83
imp 182 120
imp 2417 2418
spec 227 5 517
spec 2419 17 2420
spec 2411 1 517
mp 268 2422 517
intro 2423
mp 2413 2421 2424
mp 267 2425 517
mp 276 517 2426
+ 59 0
= 2428 17
imp 2429 83
imp 272 2430
imp 2431 83
imp 900 83
imp 442 2433
all 2434
spec 784 5 785
spec 2435 1 2436
spec 262 0 2437
+ 69 0
= 2439 1
+ 64 0
add0 64
law 2442
= 2439 817
refl 2428
law 2445
subst 2444 59 64 1868 2446
subst 2440 2441 64 2443 2447
subst 2440 64 59 1871 2448
subst 2440 59 17 517 2449
mp 2429 2409 2450
intro 2451
mp 2432 2438 2452
mp 284 517 2453
* 5 0
mul0 5
law 2456
* 17 0
= 70 2458
refl 2455
law 2460
subst 2459 0 1 1785 2461
subst 2393 2455 0 2457 2462
subst 953 59 0 2463 2401
mp 238 517 2464
intro 2465
mp 181 2466 577
intro 2467
mp 555 561 2468
mp 213 2454 2469
intro 2470
mp 287 2427 2471
intro 2472
mp 290 2409 2473
intro 2474
intro 2475
intro 2476
gen 2477
gen 2478
gen 2479
mp 298 2383 2480
intro 2481
spec 1781 17 1782
= 209 158
imp 2484 83
all 2485
imp 2486 83
imp 176 213
imp 2487 2488
spec 1145 183 1146
spec 2489 17 2490
spec 1153 1 1154
mp 101 2492 560
mp 1152 2491 2493
mp 232 517 517
intro 2495
intro 2496
mp 236 517 2497
intro 2498
dne 2499
mp 232 2494 2500
mp 244 2483 2501
mp 877 2502 1958
intro 2503
dne 2504
intro 2505
mp 240 517 2506
spec 255 1 517
mp 237 2508 517
intro 2509
intro 2510
mp 258 2507 2511
intro 2512
intro 2513
gen 2514
gen 2515
gen 2516
gen 2517
mp 266 2482 2518
intro 2519
all 462
imp 2521 83
= 112 147
imp 2523 83
all 2524
imp 2525 83
= 127 145
imp 2527 83
all 2528
imp 2529 83
= 146 5
imp 2531 83
all 2532
imp 2533 83
imp 2534 1883
imp 2530 2535
= 1190 17
imp 2537 83
all 2538
imp 2539 83
= 1190 5
imp 2541 83
all 2542
imp 2543 83
imp 107 2544
imp 2540 2545
all 2546
spec 124 17 517
spec 2547 70 2548
spec 2536 5 2549
= 127 418
imp 2551 83
all 2552
imp 2553 83
imp 213 2554
spec 219 17 517
spec 2555 1 2556
mp 181 517 577
intro 2558
mp 555 561 2559
mp 213 2557 2560
mp 2526 2550 2561
= 147 1
imp 2563 2534
spec 109 70 517
spec 2564 5 2565
mp 221 2566 517
mp 2522 2562 2567
intro 2568
mul0 17
law 2570
= 147 456
refl 70
law 2573
subst 2572 1 0 517 2574
subst 2563 2458 0 2571 2575
= 1 147
subst 2577 70 5 517 2574
subst 425 70 0 2576 2578
mp 239 517 2579
intro 2580
mp 182 2569 2581
mp 116 517 2582
intro 2583
gen 2584
mp 223 517 2585
intro 2586
dne 2587
intro 2588
intro 2589
gen 2590
gen 2591
mp 228 2520 2592
intro 2593
* 17 51
+ 2595 1
= 2596 69
imp 2597 83
all 2598
imp 2599 83
= 25 2595
imp 2601 83
all 2602
imp 2603 83
* 111 51
= 112 2605
imp 2606 83
all 2607
imp 2608 83
+ 2605 1
= 2610 5
imp 2611 83
all 2612
imp 2613 83
imp 2614 120
imp 2609 2615
= 127 17
imp 2617 83
all 2618
imp 2619 83
imp 107 1883
imp 2620 2621
all 2622
* 5 51
spec 124 5 517
spec 2623 2624 2625
spec 2616 59 2626
= 5 2624
spec 2349 2624 2350
= 1 2595
spec 53 5 517
refl 2624
law 2632
subst 2630 2624 5 2631 2633
mp 2628 2629 2634
mp 2604 2627 2635
= 25 17
imp 2637 83
all 2638
imp 2639 83
= 112 111
imp 2641 83
all 2642
imp 2643 83
= 2610 147
imp 2645 83
all 2646
imp 2647 83
imp 213 2648
imp 2644 2649
= 127 126
imp 2651 83
all 2652
imp 2653 83
= 146 418
imp 2655 83
all 2656
imp 2657 83
imp 107 2658
imp 2654 2659
all 2660
= 763 147
imp 2662 83
all 2663
imp 2664 83
imp 107 2665
imp 1194 2666
all 2667
all 2668
spec 156 5 517
spec 2669 5 2670
spec 2661 51 2671
spec 2650 1 2672
spec 96 5 517
mp 2640 2673 2674
mp 213 2675 517
mp 2600 2636 2676
intro 2677
gen 2678
gen 2679
mp 220 2594 2680
intro 2681
intro 517
gen 2683
gen 2684
mp 208 2682 2685
intro 2686
= 159 17
imp 2688 83
all 2689
imp 2690 83
spec 171 5 517
= 403 17
imp 2693 83
all 2694
imp 2695 83
imp 107 1379
imp 2696 2697
imp 107 1140
imp 335 2699
all 2700
spec 124 6 517
spec 2701 1 2702
spec 2698 5 2703
imp 426 1379
imp 120 2705
spec 200 5 517
spec 2706 1 2707
mp 107 2708 517
mp 177 2709 517
mp 176 2704 2710
mp 194 2711 517
mp 2691 2692 2712
intro 2713
dne 2714
intro 2715
intro 2716
gen 2717
gen 2718
mp 205 2687 2719
intro 2720
mp 182 1780 517
spec 314 1 517
+ 311 5
= 2724 1
= 1 132
refl 134
law 2727
subst 2726 134 17 517 2728
subst 1955 17 134 2729 1957
= 2724 127
subst 2395 5 183 517 2397
+ 1 111
+ 51 2733
+ 111 183
+ 126 6
= 1 2736
= 2736 1
+ 111 209
+ 126 2240
= 2740 1
+ 51 112
+ 126 5
+ 51 2743
= 2744 209
spec 2252 1 2253
refl 2742
law 2747
subst 2745 112 2733 2746 2748
+ 126 209
+ 51 127
= 2750 2751
+ 381 8
+ 5 1190
= 2753 2754
all 2755
spec 34 111 517
spec 2756 51 2757
spec 2752 1 2758
subst 2741 2742 2734 2749 2759
= 2736 127
= 6 1
spec 15 1 517
spec 14 51 2763
+ 5 51
= 1 2765
= 2765 1
s 817
+ 5 0
s 2769
= 2770 183
add0 1
law 2772
refl 2768
law 2774
subst 2771 817 1 2773 2775
addS 1 0
law 2777
subst 2767 2768 183 2776 2778
refl 2078
law 2780
subst 2766 2078 183 2779 2781
subst 2762 2078 209 2764 2782
refl 2735
law 2784
subst 2761 183 209 2783 2785
subst 2738 2739 2734 2760 2786
subst 2737 2735 2734 2787 2785
+ 2216 1
+ 2218 5
= 2790 1
+ 2218 1
= 2792 2751
+ 2240 1
+ 51 8
= 2794 2795
all 2796
spec 23 51 517
spec 2797 111 2798
spec 2793 1 2799
subst 2791 2742 2734 2749 2800
= 2724 13
refl 403
law 2803
subst 2802 402 2216 2274 2804
subst 2725 2789 2734 2801 2805
subst 2725 2734 2735 2788 2806
subst 2731 183 5 2732 2807
subst 2725 134 17 2730 2808
mp 2693 2723 2809
intro 2810
mp 316 517 2811
intro 2812
gen 2813
mp 186 2722 2814
intro 2815
dne 2816
mp 2696 517 2817
intro 2818
= 111 112
= 1 2258
+ 17 0
add0 17
law 2823
refl 2822
law 2825
subst 2821 2822 17 2824 2826
subst 2820 0 1 1785 2827
subst 953 25 5 517 2828
mp 37 517 2829
intro 2830
dne 2831
mp 2696 517 2832
intro 2833
mp 182 2819 2834
intro 2835
dne 2836
mp 2696 517 2837
intro 2838
gen 2839
mp 106 517 2840
intro 2841
dne 2842
intro 2843
intro 2844
gen 2845
gen 2846
mp 201 2721 2847
intro 2848
imp 176 83
= 8 158
imp 2851 83
all 2852
imp 2853 83
imp 2850 2854
all 2855
imp 196 2856
all 2857
imp 101 83
imp 2859 2370
all 2860
ind 196
mp 101 517 560
intro 2863
dne 2864
intro 2865
gen 2866
mp 2861 2862 2867
= 25 402
imp 2869 83
all 2870
imp 2871 83
= 8 311
imp 2873 83
all 2874
imp 2875 83
spec 165 1 517
spec 164 17 2877
imp 1884 1221
spec 2879 1 517
imp 1883 1173
spec 165 17 517
spec 2881 1 2882
mp 120 2883 517
subst 1140 183 5 2732 2884
mp 2696 517 2885
intro 2886
mp 1879 2880 2887
mp 2343 2878 2888
subst 2876 183 5 2732 2889
mp 2872 517 2890
intro 2891
gen 2892
mp 186 2722 2893
intro 2894
dne 2895
mp 2854 517 2896
intro 2897
= 8 402
imp 2899 83
all 2900
imp 2901 83
spec 101 6 517
subst 2902 0 1 1785 2903
mp 2854 517 2904
intro 2905
mp 182 2898 2906
intro 2907
dne 2908
intro 2909
gen 2910
intro 2911
gen 2912
mp 2858 2868 2913
mp 197 2849 2914
intro 2915
= 183 0
imp 2917 83
= 6 183
imp 2919 83
all 2920
imp 2921 83
imp 2918 2922
imp 188 2923
all 2924
= 0 0
imp 2926 83
= 0 183
imp 2928 83
all 2929
imp 2930 83
imp 2927 2931
ind 188
mp 2926 517 576
intro 2934
dne 2935
intro 2936
mp 2932 2933 2937
= 183 183
spec 2920 1 517
refl 183
law 2941
mp 2939 2940 2942
intro 2943
intro 2944
intro 2945
gen 2946
mp 2925 2938 2947
mp 189 2916 2948
intro 2949
mp 176 2704 517
spec 109 1 517
spec 108 5 2952
subst 2395 5 1 517 2397
mp 1093 2953 2954
mp 194 2951 2955
mp 2691 2692 2956
intro 2957
intro 2958
gen 2959
gen 2960
mp 180 2950 2961
intro 2962
nz 1
law 2964
+ 5 183
= 2966 2769
+ 1 6
= 2968 817
= 6 0
imp 2969 2970
+ 1 158
= 2972 13
= 158 5
imp 2973 2974
all 2975
spec 46 183 517
spec 2976 0 2977
spec 2971 5 2978
+ 17 6
= 2980 1
+ 158 5
= 2982 1
= 1 2822
add0 5
law 2985
refl 2769
law 2987
subst 2984 2769 5 2986 2988
subst 2983 5 2769 2989 517
+ 51 13
= 1 2982
+ 51 17
+ 2993 5
= 2994 1
+ 51 18
= 2996 209
= 25 42
spec 15 5 517
spec 2998 1 2999
refl 2795
law 3001
subst 2997 8 13 3000 3002
+ 2993 1
+ 51 25
= 3004 3005
spec 2797 5 2798
spec 3006 1 3007
subst 2995 2795 2991 3003 3008
= 2982 13
= 158 1
spec 2998 51 2999
+ 17 51
= 1 3013
= 3013 1
s 2822
= 3016 183
refl 2770
law 3018
subst 3017 2769 5 2986 3019
addS 5 0
law 3021
subst 3015 2770 6 3020 3022
refl 2765
law 3024
subst 3014 2765 6 3023 3025
subst 3011 2765 2240 3012 3026
refl 7
law 3028
subst 3010 6 2240 3027 3029
subst 2983 2794 2991 3009 3030
subst 2992 7 2991 3031 3029
+ 5 209
+ 17 2240
= 3034 1
+ 17 209
= 3036 3005
+ 111 8
+ 5 112
= 3038 3039
all 3040
spec 34 5 517
spec 3041 51 3042
spec 3037 1 3043
subst 3035 2795 2991 3003 3044
= 2980 25
refl 2966
law 3047
subst 3046 183 209 2783 3048
subst 2981 3033 2991 3045 3049
subst 2981 2991 7 3032 3050
subst 2981 7 2769 2990 3051
mp 2967 2979 3052
mp 2917 2965 3053
mp 83 517 3054
intro 3055
gen 3056
mp 169 517 3057
intro 3058
dne 3059
intro 3060
gen 3061
mp 172 2963 3062
intro 3063
spec 1210 1 517
+ 402 5
= 3066 183
= 1 134
refl 25
law 3069
subst 3068 25 5 517 3070
subst 2395 5 25 3071 2397
= 3066 1
+ 51 42
s 25
s 134
= 1 3076
= 3076 1
+ 42 51
+ 5 111
+ 3080 51
= 3081 1
+ 1 2993
= 3033 2795
spec 34 1 517
spec 33 51 3085
spec 3084 17 3086
+ 1 3013
+ 5 2251
= 3089 8
= 112 2733
spec 15 17 517
spec 3091 51 3092
refl 3088
law 3094
subst 3090 3013 2993 3093 3095
+ 3080 1
= 3097 3039
spec 23 1 517
spec 22 17 3099
spec 3098 51 3100
subst 3082 3088 3083 3096 3101
subst 3082 3083 3074 3087 3102
s 42
= 1 3081
+ 42 0
s 3106
+ 3080 0
s 3108
= 3109 183
add0 42
law 3111
refl 3107
law 3113
subst 3110 3106 42 3112 3114
addS 42 0
law 3116
subst 3082 3107 3104 3115 3117
refl 3079
law 3119
subst 3105 3079 3104 3118 3120
= 3076 183
spec 3091 1 3092
refl 3075
law 3124
subst 3122 25 42 3123 3125
subst 3078 3104 3079 3121 3126
subst 3078 3079 3074 3103 3127
subst 3077 3075 3074 3128 3125
+ 2216 5
= 3130 1
+ 51 134
= 3132 209
refl 3005
law 3134
subst 3133 25 42 3123 3135
= 2789 2742
spec 2797 17 2798
spec 3137 1 3138
subst 3131 3005 3074 3136 3139
= 3066 13
= 402 1
= 1 2251
= 2251 1
= 2259 183
refl 3016
law 3146
subst 3145 2822 17 2824 3147
addS 17 0
law 3149
subst 3144 3016 158 3148 3150
refl 3013
law 3152
subst 3143 3013 158 3151 3153
subst 3142 3013 2993 3093 3154
refl 159
law 3156
subst 3141 158 2993 3155 3157
subst 3073 3004 3074 3140 3158
subst 3073 3074 3075 3129 3159
subst 3067 25 5 3072 3160
mp 160 3065 3161
intro 3162
mp 1212 517 3163
intro 3164
gen 3165
mp 106 517 3166
intro 3167
dne 3168
intro 3169
gen 3170
gen 3171
mp 166 3064 3172
intro 3173
= 656 145
imp 3175 83
all 3176
imp 3177 83
= 2169 655
imp 3179 83
all 3180
imp 3181 83
+ 2067 615
+ 655 3183
= 3184 145
spec 3180 3183 517
+ 2072 64
+ 2019 3187
= 3188 805
+ 381 5
+ 650 17
= 1 3191
refl 3190
law 3193
subst 3192 3190 126 517 3194
subst 1345 126 3190 3195 1347
* 3191 5
+ 2072 3197
+ 2019 3198
* 3191 1
= 3199 3200
= 1 2743
refl 112
law 3203
subst 3202 112 17 517 3204
subst 1955 17 112 3205 1957
= 3199 1
* 111 381
+ 2067 3208
+ 1408 3209
+ 64 3210
* 3190 112
* 3191 2743
= 1 3213
= 3213 1
+ 5 381
* 3216 2733
+ 17 650
+ 5 126
* 3218 3219
= 3220 1
+ 64 2067
+ 1408 3208
+ 3222 3223
+ 1863 2072
* 5 650
* 126 650
+ 3226 3227
+ 3225 3228
= 3229 1
+ 2067 3223
+ 64 3231
+ 2072 3228
+ 1863 3233
+ 1863 1
= 3234 3235
+ 3226 1
+ 2072 3237
+ 3226 2073
= 3238 3239
+ 3208 8
+ 3208 1
+ 5 3242
= 3241 3243
all 3244
spec 34 2067 517
spec 3245 1408 3246
spec 3240 3208 3247
refl 3232
law 3249
subst 3236 3231 3210 3248 3250
+ 3225 1
+ 1863 2073
= 3252 3253
* 17 111
+ 3255 5
+ 3256 1
+ 3255 8
= 3257 3258
all 3259
spec 23 64 517
spec 3260 2067 3261
spec 3254 3223 3262
subst 3230 3232 3211 3251 3263
* 5 2733
* 381 2733
+ 3265 3266
* 17 3219
* 650 3219
+ 3268 3269
= 3270 1
+ 3222 3266
+ 3225 3269
= 3273 3252
= 3269 1
* 381 1
+ 3276 655
+ 709 2019
= 3278 1
+ 1408 655
+ 3226 2019
= 3281 3237
* 650 1
* 1 650
= 3283 3284
spec 66 381 517
spec 3285 111 3286
refl 3280
law 3288
subst 3282 655 3208 3287 3289
+ 1 2019
= 3278 3291
spec 3285 1 3286
refl 3277
law 3294
subst 3292 3276 1408 3293 3295
subst 3279 3280 3223 3290 3296
* 650 8
+ 709 3283
= 3298 3299
* 690 8
* 690 1
+ 975 3302
= 3301 3303
all 3304
spec 74 381 517
spec 3305 1 3306
spec 3300 111 3307
subst 3275 3277 3223 3297 3308
refl 3272
law 3310
subst 3274 3266 3223 3309 3311
+ 1 3269
= 3270 3313
= 3268 1
+ 59 2067
+ 69 2072
= 3317 2074
refl 3316
law 3319
subst 3318 59 64 1868 3320
* 111 8
+ 147 456
= 3322 3323
all 3324
spec 74 5 517
spec 3325 1 3326
spec 72 111 3327
subst 3315 3316 3222 3321 3328
refl 3267
law 3330
subst 3314 3265 3222 3329 3331
subst 3271 3272 3224 3312 3332
* 3218 1
+ 70 3283
= 3334 3335
* 134 1
+ 456 59
= 3337 3338
all 3339
spec 80 5 517
spec 3340 381 3341
spec 3336 2733 3342
subst 3221 3267 3224 3333 3343
subst 3221 3224 3211 3264 3344
* 3216 112
* 3218 2743
= 3347 3334
refl 3346
law 3349
subst 3348 112 2733 2746 3350
* 1 2743
= 3213 3352
+ 1 650
= 1195 3354
spec 15 381 517
spec 3355 5 3356
refl 3212
law 3358
subst 3353 3190 3216 3357 3359
subst 3215 3346 3217 3351 3360
subst 3215 3217 3211 3345 3361
subst 3214 3212 3211 3362 3359
+ 1408 2067
+ 64 3364
+ 3208 3365
+ 3226 2072
+ 1863 3367
+ 3227 3368
= 3369 1
+ 3208 3364
+ 64 3371
+ 3227 3367
+ 1863 3373
= 3374 3235
= 3373 1
+ 3208 2067
+ 1408 3377
+ 3227 2072
+ 3226 3379
= 3380 3237
+ 3227 1
+ 1 3227
= 3382 3383
spec 15 3208 517
spec 3384 2067 3385
refl 3378
law 3387
subst 3381 3377 3209 3386 3388
+ 3227 3237
+ 3226 3382
= 3390 3391
* 381 690
+ 3393 8
+ 3393 1
+ 5 3395
= 3394 3396
all 3397
spec 34 3208 517
spec 3398 1408 3399
spec 3392 2067 3400
subst 3376 3378 3210 3389 3401
refl 3372
law 3403
subst 3375 3371 3210 3402 3404
+ 3227 3235
+ 1863 3382
= 3406 3407
spec 3398 64 3399
spec 3408 3364 3409
subst 3370 3372 3211 3405 3410
* 3190 1
+ 2067 3412
+ 3208 3413
+ 3227 3198
= 3415 3382
= 3198 1
+ 64 1408
+ 2067 3418
+ 1863 3226
+ 2072 3420
= 3421 1
+ 2067 1408
+ 64 3423
+ 2072 3226
+ 1863 3425
= 3426 3235
spec 2075 1408 2076
refl 3424
law 3429
subst 3427 3423 3364 3428 3430
+ 2072 3235
= 3432 3253
spec 3245 64 3246
spec 3433 1408 3434
subst 3422 3424 3365 3431 3435
= 3198 2073
= 3197 1
* 3216 1
* 3218 5
= 3440 1
+ 59 3276
+ 69 709
= 3443 1
+ 64 3276
+ 1863 709
= 3446 3235
refl 3445
law 3448
subst 3447 3276 1408 3293 3449
+ 1 709
= 3443 3451
refl 3442
law 3453
subst 3452 59 64 1868 3454
subst 3444 3445 3418 3450 3455
spec 3336 1 3342
subst 3441 3442 3418 3456 3457
= 3197 64
refl 3412
law 3460
subst 3459 3190 3216 3357 3461
subst 3438 3439 3418 3458 3462
refl 3413
law 3464
subst 3437 3412 3418 3463 3465
subst 3417 3419 3365 3436 3466
refl 3414
law 3468
subst 3416 3413 3365 3467 3469
+ 1 3198
= 3199 3471
+ 655 3413
refl 3473
law 3474
subst 3472 655 3208 3287 3475
subst 3207 3414 3366 3470 3476
subst 3207 3366 3211 3411 3477
subst 3207 3211 3212 3363 3478
subst 3201 112 17 3206 3479
subst 3189 3190 126 3196 3480
mp 3185 3186 3481
intro 3482
mp 3182 517 3483
intro 3484
gen 3485
mp 115 517 3486
intro 3487
dne 3488
mp 3178 517 3489
intro 3490
gen 3491
mp 130 517 3492
intro 3493
dne 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 157 3174 3501
intro 3502
+ 381 111
+ 3504 1
= 3505 132
imp 3506 83
all 3507
imp 3508 83
+ 650 126
+ 3510 1
= 3511 3504
imp 3512 83
all 3513
imp 3514 83
+ 3504 8
= 3516 132
spec 3513 8 517
+ 3510 18
= 3519 2733
+ 3191 1
= 3519 3521
= 3519 1
+ 111 381
+ 5 3524
+ 1 3525
+ 3190 112
+ 3191 2743
= 1 3528
= 3528 1
+ 3216 2733
+ 3218 3219
= 3532 1
+ 1 3524
+ 5 3534
spec 3041 1 3042
spec 32 3524 3536
+ 381 2733
+ 5 3538
+ 650 3219
+ 17 3540
= 3541 25
= 3540 1
+ 1 3504
+ 5 3510
= 3545 8
spec 3355 111 3356
refl 3544
law 3548
subst 3546 3504 3524 3547 3549
+ 650 8
+ 5 1195
= 3551 3552
+ 690 8
+ 690 1
+ 5 3555
= 3554 3556
all 3557
spec 34 381 517
spec 3558 1 3559
spec 3553 111 3560
subst 3543 3544 3534 3550 3561
refl 3539
law 3563
subst 3542 3538 3534 3562 3564
+ 3218 1
+ 17 1195
= 3566 3567
+ 134 1
= 3569 3038
all 3570
spec 23 5 517
spec 3571 381 3572
spec 3568 2733 3573
subst 3533 3539 3535 3565 3574
subst 3533 3535 3526 3537 3575
+ 3216 112
+ 3218 2743
= 3578 3566
refl 3577
law 3580
subst 3579 112 2733 2746 3581
+ 1 2743
= 3528 3583
refl 3527
law 3585
subst 3584 3190 3216 3357 3586
subst 3530 3577 3531 3582 3587
subst 3530 3531 3526 3576 3588
subst 3529 3527 3526 3589 3586
+ 3524 13
+ 126 650
+ 5 17
+ 3592 3593
= 3594 1
+ 1 3216
+ 111 3596
+ 5 3218
+ 126 3598
= 3599 1
+ 111 3216
+ 1 3601
+ 126 3218
+ 5 3603
= 3604 8
+ 126 25
+ 17 127
= 3606 3607
spec 2756 5 2757
spec 3608 381 3609
refl 3602
law 3611
subst 3605 3601 3525 3610 3612
+ 126 8
+ 5 127
= 3614 3615
spec 2756 1 2757
spec 3616 3216 3617
subst 3600 3602 3526 3613 3618
+ 381 13
+ 111 3620
+ 650 3593
+ 126 3622
= 3623 127
= 3622 1
+ 1 3190
+ 5 3191
= 3627 8
refl 3626
law 3629
subst 3628 3190 3216 3357 3630
spec 3553 5 3560
subst 3625 3626 3596 3631 3632
refl 3621
law 3634
subst 3624 3620 3596 3633 3635
+ 3592 1
+ 126 1195
= 3637 3638
+ 3190 1
= 3640 2753
all 3641
spec 23 111 517
spec 3642 381 3643
spec 3639 13 3644
subst 3595 3621 3597 3636 3645
subst 3595 3597 3526 3619 3646
+ 3524 8
+ 3592 18
= 3649 3637
refl 3648
law 3651
subst 3650 8 13 3000 3652
+ 1 18
= 3519 3654
refl 3516
law 3656
subst 3655 3504 3524 3547 3657
subst 3523 3648 3591 3653 3658
subst 3523 3591 3526 3647 3659
subst 3523 3526 3527 3590 3660
subst 3522 112 17 3206 3661
subst 3520 3190 126 3196 3662
mp 3517 3518 3663
intro 3664
mp 3515 517 3665
intro 3666
gen 3667
mp 115 517 3668
intro 3669
dne 3670
mp 3509 517 3671
intro 3672
gen 3673
mp 130 517 3674
intro 3675
dne 3676
intro 3677
intro 3678
gen 3679
gen 3680
gen 3681
gen 3682
mp 144 3503 3683
intro 3684
= 3614 17
spec 1192 8 517
+ 381 18
= 3688 1
= 3688 13
+ 381 17
= 1 3691
refl 2743
law 3693
subst 3692 2743 111 517 3694
subst 839 111 2743 3695 841
+ 1 3219
+ 2743 1
+ 3691 5
= 1 3699
= 3699 1
+ 3219 1
+ 17 381
+ 3703 5
= 3704 1
+ 5 1332
spec 32 126 3536
+ 17 3190
= 3708 25
= 1190 1335
spec 15 126 517
spec 3710 1 3711
refl 3615
law 3713
subst 3709 127 1332 3712 3714
+ 3703 1
+ 17 1190
= 3716 3717
spec 3571 126 3572
spec 3718 1 3719
subst 3705 3615 3706 3715 3720
subst 3705 3706 3697 3707 3721
= 3699 13
spec 3710 5 3711
refl 3698
law 3725
subst 3723 2743 3219 3724 3726
subst 3701 3702 3697 3722 3727
subst 3700 3698 3697 3728 3726
+ 126 13
+ 381 3593
= 3731 1
+ 5 3691
= 3733 8
refl 3583
law 3735
subst 3734 2743 3219 3724 3736
all 3553
spec 34 126 517
spec 3738 1 3739
spec 2755 5 3740
subst 3732 3583 3697 3737 3741
= 3688 1190
refl 3614
law 3744
subst 3743 8 13 3000 3745
subst 3689 3730 3697 3742 3746
subst 3689 3697 3698 3729 3747
subst 3690 2743 111 3696 3748
subst 3689 112 17 3206 3749
mp 3686 3687 3750
intro 3751
mp 1194 517 3752
intro 3753
gen 3754
mp 115 517 3755
intro 3756
dne 3757
mp 2620 517 3758
intro 3759
gen 3760
mp 115 517 3761
intro 3762
dne 3763
intro 3764
intro 3765
gen 3766
gen 3767
gen 3768
mp 125 3685 3769
intro 3770
= 2769 1
spec 105 0 517
= 2822 1
subst 3774 5 1 517 2986
mp 3772 3773 3775
intro 3776
intro 3777
gen 3778
gen 3779
mp 110 3771 3780
intro 3781
spec 99 1 517
spec 3 1 517
mp 3 3783 3784
intro 3785
gen 3786
mp 102 3782 3787
intro 3788
= 817 1
spec 94 0 517
mp 3790 3791 2773
intro 3792
gen 3793
mp 97 3789 3794
intro 3795
spec 89 1 517
spec 56 1 517
mp 56 3797 3798
intro 3799
gen 3800
mp 92 3796 3801
intro 3802
spec 84 51 517
spec 53 1 517
mp 53 3804 3805
intro 3806
gen 3807
mp 87 3803 3808
intro 3809
+ 111 17
* 3811 5
= 3812 1
* 1 18
* 5 3811
= 3815 1
+ 849 64
+ 2067 1863
= 3818 1
+ 70 64
+ 147 1863
= 3821 438
spec 66 1 517
spec 65 5 3823
refl 3820
law 3825
subst 3822 64 59 3824 3826
+ 1 1863
= 3818 3828
spec 65 17 3823
refl 3817
law 3831
subst 3829 849 70 3830 3832
subst 3819 3820 77 3827 3833
* 5 112
+ 2067 59
= 3835 3836
spec 74 1 517
spec 73 17 3838
spec 3837 5 3839
subst 3816 3817 77 3834 3840
* 3811 1
* 1 3811
= 3842 3843
spec 66 18 517
spec 3844 1 3845
subst 3813 3814 77 3841 3846
gen 3847
gen 3848
gen 3849
mp 81 3810 3850
intro 3851
* 17 2966
* 17 183
+ 69 3854
= 3853 3855
imp 72 3856
all 3857
* 5 817
+ 59 2455
= 3859 3860
ind 72
* 17 2769
= 3863 1
= 2439 233
= 1 2458
subst 3866 2455 0 2457 2461
subst 3865 0 2455 3867 2446
= 1 2439
add0 59
law 3870
subst 3869 2428 59 3871 2446
subst 2393 2428 3860 3868 3872
= 3863 70
refl 3859
law 3875
subst 3874 817 1 2773 3876
subst 3864 59 3860 3873 3877
mp 3861 3862 3878
* 111 2980
= 3880 1
* 17 9
s 18
* 111 3883
= 3884 1
+ 68 17
* 111 18
+ 3887 111
= 3888 1
+ 71 17
+ 249 147
+ 3891 111
= 3892 1
+ 70 17
+ 69 3894
+ 147 111
+ 249 3896
= 3897 250
* 111 6
= 1 3899
mulS 17 1
law 3901
refl 3854
law 3903
subst 3900 3854 3894 3902 3904
refl 3895
law 3906
subst 3898 3894 3854 3905 3907
+ 3891 1
+ 249 438
= 3909 3910
+ 914 1
+ 408 8
= 3912 3913
all 3914
spec 23 69 517
spec 3915 70 3916
spec 3911 17 3917
subst 3893 3895 3855 3908 3918
= 3888 2733
refl 3886
law 3921
subst 3920 68 71 517 3922
subst 3889 3890 3855 3919 3923
mulS 17 8
law 3925
subst 3885 3886 3855 3924 3926
= 3880 456
addS 5 1
law 3929
refl 3853
law 3931
subst 3928 2966 9 3930 3932
subst 3881 3882 3855 3927 3933
intro 3934
gen 3935
mp 3858 3879 3936
gen 3937
gen 3938
mp 75 3852 3939
intro 3940
* 5 183
* 183 5
= 3942 3943
imp 65 3944
all 3945
* 1 0
= 3947 48
ind 65
= 2455 1
mul0 1
law 3951
subst 3950 0 48 845 3952
mp 3948 3949 3953
* 17 6
= 3955 1
+ 59 5
+ 69 17
= 3958 1
+ 64 5
* 6 17
= 1 3961
spec 62 1 517
spec 61 5 3963
refl 3943
law 3965
subst 3962 3943 3960 3964 3966
= 3958 42
refl 3957
law 3969
subst 3968 59 64 517 3970
subst 3959 3960 3943 3967 3971
mulS 5 1
law 3973
subst 3956 3957 3943 3972 3974
intro 3975
gen 3976
mp 3946 3954 3977
gen 3978
mp 67 3941 3979
intro 3980
* 6 183
+ 3942 183
= 3982 3983
imp 61 3984
all 3985
* 183 0
+ 3947 0
= 3987 3988
ind 61
* 6 0
= 3991 1
+ 2455 0
= 1 3993
add0 3947
law 3995
refl 3988
law 3997
subst 3994 3988 3947 3996 3998
= 1 2455
refl 3947
law 4001
subst 4000 3947 0 3952 4002
subst 554 3947 3988 3999 4003
mul0 183
law 4005
subst 3992 0 3988 4004 4006
mp 3989 3990 4007
* 158 6
= 4009 1
+ 58 6
+ 1229 158
= 4012 1
+ 60 6
+ 69 5
+ 4015 158
= 4016 1
+ 60 5
s 4018
+ 4015 17
s 4020
= 4021 1
+ 3957 1
s 4023
+ 3958 5
s 4025
= 4026 1
+ 3957 183
+ 3958 6
= 4029 2968
= 1 3955
refl 3942
law 4032
subst 4031 3942 3957 3974 4033
refl 4028
law 4035
subst 4030 3957 3942 4034 4036
= 1 4029
addS 3957 1
law 4039
subst 4038 4028 4024 4040 4036
subst 4027 4028 3983 4037 4041
= 4021 183
+ 4015 1
+ 233 5
= 4044 4045
+ 249 5
+ 4047 1
+ 250 5
= 4048 4049
all 4050
spec 29 59 517
spec 4051 1 4052
spec 4046 5 4053
refl 4019
law 4055
subst 4043 4018 4023 4054 4056
subst 4022 4024 3983 4042 4057
addS 60 5
law 4059
subst 4017 4019 3983 4058 4060
= 4012 2972
refl 4011
law 4063
subst 4062 58 60 517 4064
subst 4013 4014 3983 4061 4065
mulS 6 1
law 4067
subst 4010 4011 3983 4066 4068
intro 4069
gen 4070
mp 3986 4008 4071
gen 4072
mp 63 3981 4073
intro 4074
* 51 183
= 4076 183
imp 56 4077
all 4078
* 51 0
= 4080 0
ind 56
mul0 51
law 4083
mp 4081 4082 4084
* 51 6
= 4086 1
+ 55 51
+ 1799 51
= 4089 1
+ 55 0
s 4091
+ 1799 0
s 4093
= 4094 1
s 55
s 1799
= 4097 183
refl 4096
law 4099
subst 4098 55 1 517 4100
= 4094 183
add0 55
law 4103
refl 4092
law 4105
subst 4102 4091 55 4104 4106
subst 4095 4096 183 4101 4107
addS 55 0
law 4109
subst 4090 4092 183 4108 4110
mulS 51 1
law 4112
subst 4087 4088 183 4111 4113
intro 4114
gen 4115
mp 4079 4085 4116
mp 57 4075 4117
intro 4118
= 2624 1
+ 3947 1
+ 2455 5
= 4122 1
= 4122 13
refl 4121
law 4125
subst 4124 3947 0 3952 4126
subst 4123 2 1 3784 4127
mulS 1 0
law 4129
subst 4120 4121 1 4128 4130
gen 4131
mp 54 4119 4132
intro 4133
* 0 183
= 4135 0
imp 49 4136
all 4137
* 0 0
= 4139 0
ind 49
mul0 0
law 4142
mp 4140 4141 4143
* 0 6
= 4145 1
+ 48 0
+ 595 0
= 4148 1
add0 48
law 4150
subst 4149 48 0 517 4151
mulS 0 1
law 4153
subst 4146 4147 0 4152 4154
intro 4155
gen 4156
mp 4138 4144 4157
mp 50 4134 4158
intro 4159
= 112 25
imp 4161 908
= 127 8
= 126 5
imp 4163 4164
all 4165
spec 40 17 517
spec 4166 5 4167
spec 4162 1 4168
= 134 1
= 3080 1
spec 14 5 2763
subst 4171 13 8 4172 517
subst 4170 42 8 4173 3123
mp 36 4169 4174
intro 4175
gen 4176
gen 4177
gen 4178
mp 47 4160 4179
intro 4180
+ 17 183
= 4182 2966
imp 4183 37
imp 38 4184
all 4185
= 2769 817
imp 4187 103
ind 38
subst 3774 817 1 2773 517
subst 425 2769 1 4190 2989
intro 4191
mp 4188 4189 4192
= 3075 9
inj 25 8
law 4195
+ 111 6
= 4197 1
subst 4198 2966 9 3930 517
= 1 4197
addS 17 1
law 4201
refl 4182
law 4203
subst 4200 4182 3075 4202 4204
subst 3078 4182 9 4199 4205
mp 4194 4196 4206
mp 36 517 4207
intro 4208
intro 4209
gen 4210
mp 4186 4193 4211
gen 4212
gen 4213
mp 41 4181 4214
intro 4215
+ 111 18
= 4217 1
+ 3811 5
= 4219 1
+ 3593 1
+ 17 111
+ 4222 1
+ 17 112
= 4223 4224
spec 3571 17 3572
spec 4225 1 4226
= 4219 13
spec 3091 5 3092
refl 19
law 4230
subst 4228 18 3593 4229 4231
subst 4220 4221 31 4227 4232
= 1 4219
+ 3811 1
+ 111 25
= 4235 4236
= 3698 3614
all 4238
spec 23 17 517
spec 4239 5 4240
spec 4237 1 4241
subst 4234 19 20 4242 4231
subst 4218 19 31 4233 4243
gen 4244
gen 4245
gen 4246
mp 35 4216 4247
intro 4248
+ 17 13
+ 134 17
= 1 4251
spec 4239 1 4240
spec 3570 5 4253
refl 26
law 4255
subst 4252 26 4250 4254 4256
= 4217 112
refl 20
law 4259
subst 4258 8 13 3000 4260
subst 4218 4250 26 4257 4261
subst 4220 20 26 4262 4242
gen 4263
gen 4264
gen 4265
mp 30 4249 4266
intro 4267
+ 18 183
+ 17 2966
= 4269 4270
imp 21 4271
all 4272
+ 8 0
+ 5 817
= 4274 4275
ind 21
+ 18 0
= 4278 1
= 18 25
= 1 2769
refl 817
law 4282
subst 4281 817 1 2773 4283
refl 8
law 4285
subst 4280 1 817 4284 4286
add0 8
law 4288
subst 4279 8 4275 4287 4289
mp 4276 4277 4290
+ 3811 6
= 4292 1
s 19
s 4219
= 4295 1
s 20
s 4217
= 4298 1
+ 17 9
+ 111 3883
= 4301 112
= 1 2980
subst 4303 2966 9 3930 3048
refl 4300
law 4305
subst 4302 9 2966 4304 4306
= 1 4301
addS 17 8
law 4309
subst 4308 4300 4297 4310 4306
subst 4299 4300 4270 4307 4311
= 4295 183
refl 4294
law 4314
subst 4313 19 20 517 4315
subst 4296 4297 4270 4312 4316
addS 18 1
law 4318
subst 4293 4294 4270 4317 4319
intro 4320
gen 4321
mp 4273 4291 4322
gen 4323
gen 4324
mp 24 4268 4325
intro 4326
+ 183 5
= 2966 4328
imp 14 4329
all 4330
= 817 2
ind 14
+ 0 5
= 1 4334
refl 2
law 4336
subst 4335 2 1 3784 4337
subst 3772 1 2 4338 2773
mp 4332 4333 4339
= 3883 1
s 13
+ 6 17
= 1 4343
spec 11 1 517
spec 10 5 4345
refl 4328
law 4347
subst 4344 4328 4342 4346 4348
= 3883 183
refl 9
law 4351
subst 4350 8 13 517 4352
subst 4341 4342 4328 4349 4353
subst 2981 9 4328 4354 3930
intro 4355
gen 4356
mp 4331 4340 4357
gen 4358
mp 16 4327 4359
intro 4360
+ 6 183
s 2966
= 4362 4363
imp 10 4364
all 4365
+ 183 0
= 4367 2768
ind 10
+ 6 0
= 4370 1
subst 2919 1 817 4284 2942
add0 183
law 4373
subst 4371 183 2768 4372 4374
mp 4368 4369 4375
+ 158 6
= 4377 1
s 7
s 2982
= 4380 1
s 9
s 3883
= 4383 183
refl 4382
law 4385
subst 4384 9 2966 4304 4386
= 4380 183
refl 4379
law 4389
subst 4388 7 9 517 4390
subst 4381 4382 4363 4387 4391
addS 6 1
law 4393
subst 4378 4379 4363 4392 4394
intro 4395
gen 4396
mp 4366 4376 4397
gen 4398
mp 12 4361 4399
intro 4400
+ 0 183
= 4402 183
imp 3 4403
all 4404
+ 0 0
= 4406 0
ind 3
add0 0
law 4409
mp 4407 4408 4410
+ 0 6
= 4412 1
s 2
s 4334
= 4415 183
refl 4414
law 4417
subst 4416 2 1 517 4418
addS 0 1
law 4420
subst 4413 4414 183 4419 4421
intro 4422
gen 4423
mp 4405 4411 4424
mp 4 4401 4425"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) → ((((((((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) → ((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0)) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) ∧ (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) ∧ ((((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) → (∃ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) ∧ ((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)))))) ∧ (((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0)))))))))))) :=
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
