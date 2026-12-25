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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
= 18 12
imp 19 7
all 20
imp 21 7
v n3
= 11 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 22 28
imp 10 29
all 30
= 3 1
imp 32 7
= 3 5
imp 33 34
imp 16 35
all 36
imp 37 7
imp 10 38
imp 39 7
imp 31 40
imp 16 41
imp 10 42
all 43
all 44
* 2 3
= 46 5
imp 47 7
all 48
imp 49 7
imp 50 7
s 2
= 18 52
imp 53 7
all 54
imp 55 7
imp 16 7
imp 56 57
imp 10 58
all 59
imp 51 60
all 61
v n4
= 18 63
imp 64 7
all 65
imp 66 7
imp 67 28
imp 10 68
all 69
imp 67 57
imp 10 71
all 72
imp 70 73
imp 16 74
all 75
all 76
all 77
+ 52 3
= 79 5
imp 80 7
all 81
imp 82 7
+ 46 1
= 5 84
imp 85 7
all 86
imp 87 7
+ 12 2
= 18 89
imp 90 7
all 91
imp 92 7
imp 93 28
imp 10 94
all 95
imp 57 96
imp 31 97
imp 88 98
imp 83 99
all 100
all 101
= 4 23
imp 103 7
all 104
imp 105 7
= 11 63
imp 107 7
all 108
imp 109 7
= 3 23
imp 33 111
imp 110 112
all 113
imp 114 7
imp 106 115
imp 116 7
* 12 5
= 118 23
* 23 3
= 120 12
imp 121 7
all 122
imp 123 7
imp 124 7
* 5 5
* 126 3
= 127 63
imp 128 7
all 129
imp 130 7
= 127 12
imp 132 7
all 133
imp 134 7
imp 131 135
imp 125 136
imp 119 137
imp 40 138
imp 117 139
all 140
all 141
all 142
all 143
= 5 0
imp 145 7
s 12
+ 147 3
= 148 126
imp 149 7
all 150
imp 151 7
= 127 23
imp 153 7
all 154
imp 155 7
imp 156 7
imp 40 157
all 158
imp 31 159
imp 152 160
imp 146 161
all 162
all 163
imp 158 7
imp 165 7
all 166
imp 167 7
imp 135 168
imp 33 169
all 170
all 171
= 12 0
= 3 0
imp 173 174
+ 1 3
= 176 23
imp 177 7
all 178
imp 179 7
* 23 5
+ 181 3
= 182 12
imp 183 7
imp 67 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 180 189
imp 190 7
imp 175 191
imp 192 7
* 12 3
= 194 5
imp 193 195
imp 124 196
all 197
all 198
all 199
= 4 2
imp 201 7
all 202
imp 203 7
= 11 2
imp 205 7
all 206
imp 207 7
= 3 2
imp 33 209
imp 208 210
all 211
imp 212 7
imp 204 213
imp 214 7
= 4 12
imp 216 7
all 217
imp 218 7
= 3 12
imp 33 220
imp 27 221
all 222
imp 223 7
imp 219 224
imp 225 7
imp 195 7
all 227
imp 228 7
= 5 3
imp 229 230
imp 230 229
imp 232 7
imp 231 233
imp 234 7
imp 40 235
imp 226 236
all 237
all 238
imp 239 7
imp 215 240
imp 241 7
imp 242 7
imp 200 243
imp 244 7
imp 245 7
imp 172 246
imp 247 7
imp 248 7
imp 164 249
imp 250 7
imp 251 7
imp 144 252
imp 253 7
imp 254 7
imp 102 255
imp 256 7
imp 257 7
imp 78 258
imp 259 7
imp 260 7
imp 62 261
imp 262 7
imp 263 7
imp 45 264
imp 265 7
imp 135 7
imp 40 267
all 268
imp 40 269
all 270
* 23 12
= 127 272
imp 273 7
all 274
imp 275 7
imp 276 7
imp 40 277
all 278
imp 16 32
imp 27 280
all 281
imp 269 7
imp 159 283
imp 284 7
imp 285 7
imp 282 286
imp 287 7
imp 279 288
imp 288 279
imp 290 7
imp 289 291
imp 292 7
all 293
all 294
= 12 1
imp 296 7
* 1 5
s 298
= 4 299
imp 300 7
all 301
imp 302 7
* 3 299
+ 304 1
= 12 305
imp 306 7
all 307
imp 308 7
imp 309 7
imp 303 310
imp 311 7
v n6
= 148 313
imp 314 7
all 315
imp 316 7
* 147 23
s 318
= 18 319
imp 320 7
all 321
imp 322 7
* 3 319
+ 324 5
= 63 325
imp 326 7
all 327
imp 328 7
imp 329 7
imp 323 330
imp 331 7
v n7
* 5 333
s 334
+ 335 3
s 147
* 337 23
s 338
= 336 339
imp 340 7
all 341
imp 342 7
* 3 339
+ 344 334
= 63 345
imp 346 7
all 347
imp 348 7
imp 349 7
imp 343 350
imp 351 7
imp 332 352
imp 317 353
all 354
all 355
s 23
+ 357 3
s 63
* 359 5
s 360
= 358 361
imp 362 7
all 363
imp 364 7
* 3 361
+ 366 23
= 12 367
imp 368 7
all 369
imp 370 7
imp 371 7
imp 365 372
imp 373 7
imp 374 7
imp 356 375
imp 376 7
imp 377 7
imp 312 378
imp 379 7
imp 380 7
all 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 131 7
imp 40 387
all 388
= 5 1
imp 390 7
imp 389 391
imp 392 7
imp 269 393
imp 393 269
imp 395 7
imp 394 396
imp 397 7
imp 386 398
imp 146 399
imp 297 400
all 401
all 402
all 403
+ 5 3
= 405 12
imp 406 7
all 407
imp 408 7
imp 409 7
imp 156 410
imp 411 7
imp 412 7
imp 40 413
imp 414 7
imp 415 7
all 416
imp 417 7
imp 135 418
imp 10 419
all 420
all 421
imp 386 7
all 423
imp 424 7
all 425
all 426
+ 12 3
= 428 5
imp 429 7
all 430
imp 431 7
imp 27 432
imp 40 433
all 434
imp 435 31
all 436
all 437
= 120 118
imp 439 7
all 440
imp 441 7
= 120 5
imp 443 7
all 444
imp 445 7
imp 125 446
imp 442 447
imp 447 442
imp 449 7
imp 448 450
imp 451 7
imp 117 452
all 453
all 454
all 455
imp 456 7
imp 438 457
imp 458 7
imp 459 7
imp 427 460
imp 461 7
imp 462 7
imp 422 463
imp 464 7
imp 465 7
imp 404 466
imp 467 7
imp 468 7
imp 295 469
imp 470 7
imp 471 7
imp 271 472
imp 473 7
imp 474 7
imp 266 475
imp 476 7"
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
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 206
all 250
+ 51 1
= 252 5
imp 253 89
all 254
imp 255 89
= 25 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
= 70 5
imp 264 89
all 265
imp 266 89
imp 207 123
imp 267 268
all 269
all 270
* 127 1
= 272 17
imp 273 89
all 274
imp 275 89
= 272 5
imp 277 89
all 278
imp 279 89
imp 267 280
imp 276 281
all 282
all 283
all 284
s 51
+ 286 1
= 287 5
imp 288 89
all 289
imp 290 89
= 59 17
imp 292 89
all 293
imp 294 89
= 7 17
imp 296 89
all 297
imp 298 89
= 59 127
imp 300 89
all 301
imp 302 89
imp 303 89
imp 299 304
imp 291 305
all 306
= 1 51
imp 308 89
= 1 5
imp 309 310
imp 295 311
all 312
imp 313 89
imp 291 314
imp 315 89
imp 307 316
imp 295 317
imp 291 318
all 319
all 320
imp 188 123
all 322
all 323
* 286 1
= 325 5
imp 326 89
all 327
imp 328 89
imp 329 89
s 286
= 7 331
imp 332 89
all 333
imp 334 89
imp 295 89
imp 335 336
imp 291 337
all 338
imp 330 339
all 340
= 7 142
imp 342 89
all 343
imp 344 89
imp 345 304
imp 291 346
all 347
imp 345 336
imp 291 349
all 350
imp 348 351
imp 295 352
all 353
all 354
all 355
imp 215 299
all 357
all 358
imp 201 89
imp 360 219
all 361
all 362
+ 331 1
= 364 5
imp 365 89
all 366
imp 367 89
+ 325 51
= 5 369
imp 370 89
all 371
imp 372 89
+ 17 286
= 7 374
imp 375 89
all 376
imp 377 89
imp 378 304
imp 291 379
all 380
imp 336 381
imp 307 382
imp 373 383
imp 368 384
all 385
all 386
imp 231 89
all 388
imp 389 89
imp 390 206
all 391
imp 295 295
imp 102 393
all 394
imp 395 89
imp 92 396
imp 397 89
imp 398 89
imp 102 399
imp 400 89
all 401
imp 256 212
all 403
= 252 6
imp 405 89
all 406
imp 407 89
all 408
s 127
= 7 410
imp 411 89
all 412
imp 413 89
* 410 1
+ 415 5
= 416 17
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
all 427
= 7 127
imp 429 89
all 430
imp 431 89
+ 69 1
= 433 127
imp 434 89
imp 432 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 256 443
all 444
all 445
= 17 0
= 1 127
imp 447 448
= 252 127
imp 450 89
all 451
imp 452 89
+ 272 5
= 454 142
imp 455 89
all 456
imp 457 89
imp 458 89
imp 432 459
imp 460 89
imp 453 461
imp 462 89
imp 449 463
imp 464 89
imp 437 465
all 466
all 467
all 468
all 469
= 5 0
= 1 17
imp 471 472
= 252 17
imp 474 89
all 475
imp 476 89
+ 70 5
= 478 127
imp 479 89
all 480
imp 481 89
imp 482 89
imp 299 483
imp 484 89
imp 477 485
imp 486 89
imp 473 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 59 142
imp 495 89
all 496
imp 497 89
imp 303 295
imp 498 499
all 500
imp 501 89
imp 295 502
imp 503 89
imp 504 89
imp 303 505
imp 506 89
imp 498 295
imp 303 508
all 509
imp 510 89
imp 303 511
imp 512 89
imp 513 89
imp 295 514
imp 515 89
imp 507 516
all 517
all 518
all 519
= 272 18
imp 521 89
all 522
imp 523 89
imp 524 280
imp 276 525
all 526
all 527
all 528
imp 524 276
imp 280 530
all 531
all 532
all 533
+ 17 163
+ 0 272
= 535 536
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 267
all 544
all 545
v n5
* 547 5
+ 142 548
* 547 1
+ 127 550
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
+ 127 548
+ 17 550
= 559 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 549 560
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 567 574
imp 558 575
all 576
all 577
all 578
all 579
* 142 5
+ 127 581
* 142 1
+ 17 583
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
+ 17 581
+ 127 583
= 592 593
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 591 600
all 601
all 602
all 603
= 583 127
imp 605 89
all 606
imp 607 89
imp 591 567
imp 608 609
all 610
all 611
all 612
all 613
imp 267 543
all 615
all 616
= 59 547
imp 618 89
all 619
imp 620 89
imp 621 295
imp 498 622
all 623
imp 624 89
imp 498 625
imp 626 89
imp 627 89
imp 303 628
imp 629 89
imp 303 622
all 631
imp 632 89
imp 498 633
imp 634 89
imp 635 89
imp 295 636
imp 637 89
imp 630 638
imp 558 639
all 640
all 641
all 642
all 643
imp 447 471
* 127 17
+ 646 1
= 647 142
imp 648 89
imp 345 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 453 654
imp 655 89
imp 645 656
imp 657 89
imp 437 658
all 659
all 660
all 661
all 662
imp 471 206
imp 477 440
imp 665 89
imp 664 666
imp 667 89
imp 668 89
all 669
imp 670 89
all 671
all 672
s 142
+ 674 1
s 547
= 675 676
imp 677 89
all 678
imp 679 89
* 674 5
+ 681 127
= 682 547
* 674 1
+ 684 17
= 685 547
imp 686 219
imp 683 687
imp 680 688
all 689
all 690
all 691
all 692
all 693
all 694
+ 410 1
= 696 547
imp 697 89
all 698
imp 699 89
* 142 127
+ 701 17
= 702 547
imp 703 89
imp 700 704
imp 705 89
= 7 547
imp 707 89
all 708
imp 709 89
+ 581 1
= 711 547
imp 712 89
imp 710 713
imp 714 89
= 127 5
= 17 1
imp 717 89
imp 716 718
imp 719 89
imp 715 720
imp 706 721
all 722
all 723
all 724
all 725
all 726
all 727
imp 465 437
imp 658 729
imp 453 730
all 731
all 732
all 733
all 734
imp 465 434
imp 658 736
all 737
all 738
all 739
all 740
+ 142 272
= 535 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 489 749
all 750
all 751
all 752
= 127 0
= 5 17
imp 754 755
= 252 142
imp 757 89
all 758
imp 759 89
= 184 142
imp 761 89
all 762
imp 763 89
+ 583 17
= 765 127
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 760 772
imp 773 89
imp 756 774
imp 775 89
imp 621 508
all 777
imp 778 89
imp 303 779
imp 780 89
imp 781 89
imp 498 782
imp 783 89
imp 638 784
imp 776 785
all 786
all 787
all 788
all 789
= 25 127
imp 791 89
all 792
imp 793 89
imp 507 89
all 795
imp 796 89
imp 794 797
all 798
all 799
all 800
all 797
all 802
* 646 1
= 804 163
imp 805 89
all 806
imp 807 89
imp 267 808
all 809
all 810
all 811
imp 447 89
imp 808 267
imp 813 814
all 815
all 816
all 817
= 272 547
imp 819 89
all 820
imp 821 89
= 272 142
imp 823 89
all 824
imp 825 89
v n6
= 59 827
imp 828 89
all 829
imp 830 89
imp 621 498
imp 831 832
all 833
imp 834 89
imp 826 835
imp 836 89
imp 837 89
imp 822 838
imp 839 89
* 17 547
= 59 841
imp 842 89
all 843
imp 844 89
* 17 142
= 59 846
imp 847 89
all 848
imp 849 89
* 17 127
= 59 851
imp 852 89
all 853
imp 854 89
imp 850 855
imp 845 856
imp 840 857
all 858
all 859
all 860
all 861
all 862
imp 119 267
all 864
all 865
imp 295 308
imp 303 867
all 868
= 55 17
imp 870 89
all 871
imp 872 89
= 59 51
imp 874 89
all 875
imp 876 89
imp 295 877
imp 303 878
all 879
imp 880 89
imp 97 881
imp 882 89
imp 883 89
imp 873 884
imp 885 89
imp 869 886
all 887
all 888
= 272 69
imp 890 89
all 891
imp 892 89
imp 276 893
all 894
all 895
all 896
imp 303 308
imp 295 898
all 899
= 59 646
imp 901 89
all 902
imp 903 89
imp 904 303
imp 303 904
imp 906 89
imp 905 907
imp 908 89
imp 900 909
all 910
all 911
all 912
imp 498 867
all 914
imp 869 915
imp 276 916
all 917
all 918
all 919
imp 498 308
imp 295 921
all 922
imp 904 295
imp 295 904
imp 925 89
imp 924 926
imp 927 89
imp 923 928
all 929
all 930
all 931
imp 869 900
all 933
all 934
= 59 701
imp 936 89
all 937
imp 938 89
imp 939 867
all 940
imp 869 89
imp 915 942
imp 943 89
imp 941 944
imp 944 941
imp 946 89
imp 945 947
imp 948 89
all 949
all 950
all 951
= 287 17
imp 953 89
all 954
imp 955 89
imp 309 472
imp 303 957
all 958
imp 959 89
imp 956 960
imp 961 89
imp 267 89
imp 869 963
imp 963 869
imp 965 89
imp 964 966
imp 967 89
imp 962 968
all 969
all 970
imp 267 119
imp 864 89
imp 972 973
imp 974 89
imp 316 975
imp 962 976
all 977
all 978
= 287 127
imp 980 89
all 981
imp 982 89
imp 309 448
imp 498 984
all 985
imp 986 89
imp 983 987
imp 988 89
= 69 127
imp 276 89
* 5 5
* 992 1
= 993 142
imp 994 89
all 995
imp 996 89
= 993 17
imp 998 89
all 999
imp 1000 89
imp 997 1001
imp 991 1002
imp 990 1003
imp 316 1004
imp 989 1005
all 1006
all 1007
all 1008
all 1009
imp 316 291
all 1011
imp 471 89
= 184 992
imp 1014 89
all 1015
imp 1016 89
= 993 127
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 316 1022
all 1023
imp 307 1024
imp 1017 1025
imp 1013 1026
all 1027
all 1028
imp 316 89
imp 310 89
imp 1031 89
imp 309 1032
imp 1033 89
imp 1034 89
imp 295 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1030 1040
imp 291 1041
all 1042
imp 207 1013
imp 267 1044
all 1045
all 1046
imp 299 89
imp 291 1048
imp 1049 89
imp 1050 89
imp 295 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1030 1056
imp 291 1057
all 1058
* 0 0
+ 1060 1
= 1061 0
imp 1062 89
all 1063
imp 1064 89
* 51 51
= 252 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
s 992
+ 1074 1
* 6 6
= 1075 1076
imp 1077 89
all 1078
imp 1079 89
all 1080
+ 992 1
= 1082 992
imp 1083 89
all 1084
imp 1085 89
imp 1080 89
imp 1086 1087
imp 1088 89
all 1089
= 1082 17
imp 1091 89
all 1092
imp 1093 89
= 184 1076
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1094 1099
imp 1100 89
= 1082 410
imp 1102 89
all 1103
imp 1104 89
s 410
+ 1106 1
= 1107 1076
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1101 1117
all 1118
all 1119
imp 1101 89
all 1121
imp 1122 89
all 1123
= 5 51
imp 1125 89
imp 202 1030
imp 1126 1127
imp 267 1128
all 1129
all 1130
imp 201 1030
imp 956 1132
imp 267 1133
all 1134
all 1135
= 675 127
imp 1137 89
all 1138
imp 1139 89
s 161
+ 1141 1
= 1142 163
imp 1143 89
all 1144
imp 1145 89
imp 123 1146
imp 477 1147
imp 1140 1148
all 1149
all 1150
all 1151
all 1152
= 7 992
imp 1154 89
all 1155
imp 1156 89
imp 291 1157
all 1158
imp 1101 299
imp 956 1160
all 1161
all 1162
all 1160
imp 291 1164
all 1165
* 17 17
+ 1167 1
= 1168 127
imp 1169 89
all 1170
imp 1171 89
= 1082 127
imp 1173 89
all 1174
imp 1175 89
= 696 1076
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1176 1181
imp 1182 89
imp 1183 123
imp 1172 1184
all 1185
all 1186
all 1187
all 1184
imp 1189 336
imp 291 1190
all 1191
imp 1192 89
imp 291 1193
imp 1194 89
imp 316 1195
imp 1195 316
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
imp 219 304
imp 291 1202
all 1203
imp 1204 962
imp 1098 1205
imp 956 1206
all 1207
all 1208
= 287 286
imp 1210 89
all 1211
imp 1212 89
= 59 286
imp 1214 89
all 1215
imp 1216 89
= 1 286
imp 309 1218
imp 1217 1219
all 1220
imp 1221 89
imp 1213 1222
imp 1223 89
imp 316 336
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 309 1229
all 1230
imp 295 119
imp 267 1232
all 1233
all 1234
imp 877 308
all 1236
imp 877 89
imp 316 1238
all 1239
imp 1229 309
imp 1241 89
imp 1230 1242
imp 1243 89
all 1244
imp 1023 89
imp 1246 89
all 1247
imp 1248 89
imp 1001 1249
imp 309 1250
all 1251
all 1252
imp 447 206
+ 163 1
= 1255 142
imp 1256 89
imp 345 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 453 1262
imp 1263 89
imp 1254 1264
imp 1265 89
imp 1266 119
imp 658 1267
all 1268
all 1269
all 1270
all 1271
= 1255 17
imp 1273 89
imp 345 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 453 1279
imp 1280 89
imp 1254 1281
imp 1282 89
imp 1283 264
imp 276 1284
all 1285
all 1286
all 1287
imp 316 256
all 1289
imp 1001 89
imp 316 1291
all 1292
imp 316 1293
all 1294
imp 280 89
imp 893 89
imp 1296 1297
imp 991 1298
imp 989 1299
all 1300
all 1301
all 1302
imp 498 898
all 1304
imp 1305 868
all 1306
all 1307
all 1308
= 993 646
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 316 1314
all 1315
imp 1293 89
imp 1024 1317
imp 1318 89
imp 1319 89
imp 869 1320
imp 1321 89
imp 1316 1322
imp 1322 1316
imp 1324 89
imp 1323 1325
imp 1326 89
all 1327
all 1328
* 51 5
s 1330
= 287 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 51
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
= 184 0
imp 1345 89
all 1346
imp 1347 89
* 183 127
s 1349
= 7 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 5
= 142 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
* 5 547
s 1364
+ 1365 1
s 183
* 1367 127
s 1368
= 1366 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 1364
= 142 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1363 1382
imp 1348 1383
all 1384
all 1385
imp 1344 89
imp 1386 1387
imp 1388 89
imp 1389 89
imp 1344 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
all 1398
= 252 69
imp 1400 89
all 1401
imp 1402 89
imp 256 1403
imp 477 1404
all 1405
all 1406
= 8 127
imp 1408 89
all 1409
imp 1410 89
imp 1411 295
imp 256 1412
all 1413
imp 136 89
imp 1414 1415
imp 1416 89
imp 1417 89
imp 256 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
all 1423
all 1424
* 1350 1
+ 1426 5
= 1427 142
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1354 1432
imp 1433 89
imp 1434 1363
all 1435
all 1436
all 1437
all 1438
imp 1363 89
all 1440
imp 1441 89
all 1442
all 1443
all 1444
* 5 992
s 1446
= 58 1447
imp 1448 89
all 1449
imp 1450 89
imp 256 1451
all 1452
* 646 59
* 163 70
= 1454 1455
all 1456
all 1457
all 1458
all 1459
= 8 142
imp 1461 89
all 1462
imp 1463 89
imp 1464 621
imp 256 1465
all 1466
* 183 547
s 1468
* 1469 5
* 410 547
s 1471
* 1472 1
s 1473
= 1470 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 299 1481
imp 794 1482
imp 1467 1483
imp 760 1484
all 1485
all 1486
all 1487
all 1488
s 70
* 5 1490
+ 1491 1
* 17 1492
s 1493
s 69
* 1495 1490
= 1494 1496
all 1497
all 1498
all 1499
imp 219 303
imp 256 1501
all 1502
* 6 142
s 1504
* 1505 1
* 410 142
s 1507
* 1508 17
s 1509
= 1506 1510
imp 1511 89
all 1512
imp 1513 89
imp 432 1514
all 1515
imp 1516 89
all 1517
imp 1518 89
imp 1503 1519
imp 477 1520
all 1521
all 1522
s 415
+ 646 5
* 1524 1525
+ 17 1526
* 1 1525
+ 1528 17
* 1529 410
+ 1530 5
= 1527 1531
all 1532
all 1533
all 1534
all 1535
= 184 1508
imp 1537 89
all 1538
imp 1539 89
* 1 1508
+ 1541 17
= 547 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
* 1508 1
= 1550 5
imp 1551 89
all 1552
imp 1553 89
+ 547 5
= 1555 1542
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1540 1560
imp 1561 89
imp 1554 1562
imp 1549 1563
all 1564
all 1565
all 1566
all 1567
all 1568
imp 1411 498
imp 256 1570
all 1571
= 5 1542
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1540 1577
imp 1578 89
= 184 547
imp 1580 89
all 1581
imp 1582 89
* 183 827
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
v n7
* 1 1585
+ 1591 5
= 1590 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1589 1597
imp 1598 89
= 127 1592
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1589 1604
imp 1605 89
imp 1599 1606
imp 1583 1607
all 1608
all 1609
imp 1610 89
imp 1579 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1411 1616
imp 1572 1617
imp 453 1618
all 1619
all 1620
all 1621
all 1622
imp 1363 1464
all 1624
all 1625
all 1626
all 1627
= 184 410
imp 1629 89
all 1630
imp 1631 89
+ 415 17
= 1633 142
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
= 416 142
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 414 1645
imp 1646 89
imp 1647 119
imp 1640 1648
all 1649
all 1650
all 1651
all 1652
imp 1363 1434
all 1654
all 1655
all 1656
all 1657
= 7 1508
imp 1659 89
all 1660
imp 1661 89
+ 1541 5
= 547 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 119
imp 1549 1671
all 1672
all 1673
all 1674
all 1675
all 1676
= 143 5
imp 1678 89
all 1679
imp 1680 89
* 183 142
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 127 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1599 1696
imp 1583 1697
all 1698
all 1699
imp 1700 89
all 1701
imp 1702 89
imp 1681 1703
imp 1414 1704
imp 256 1705
all 1706
all 1707
all 1708
all 1709
s 681
= 696 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 184 827
imp 1725 89
all 1726
imp 1727 89
* 183 1590
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
v n8
* 1 1730
+ 1736 5
= 1735 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1734 1742
imp 1743 89
imp 1744 1363
imp 1728 1745
all 1746
all 1747
imp 1748 89
imp 1724 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
all 1757
all 1758
all 1759
all 1760
* 183 1735
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
v n9
* 1 1763
+ 1769 5
= 1768 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1767 1775
imp 1776 89
imp 1777 1599
imp 1583 1778
all 1779
all 1780
= 184 127
imp 1782 89
all 1783
imp 1784 89
= 547 1689
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1687 1790
imp 1791 89
imp 1792 1599
imp 1785 1793
imp 1781 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
* 5 1590
s 1803
+ 1804 1
= 1805 1369
imp 1806 89
all 1807
imp 1808 89
+ 1374 1803
= 142 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1363 1817
imp 1728 1818
all 1819
all 1820
imp 1724 89
imp 1821 1822
imp 1823 89
imp 1824 89
imp 1344 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
s 827
= 184 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 1818
all 1839
all 1840
* 127 547
s 1842
+ 1843 1
s 674
* 1845 5
s 1846
= 1844 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 1842
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1841 1861
imp 1862 89
imp 1863 89
imp 1344 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1833 1872
all 1873
all 1874
all 1875
imp 1833 89
all 1877
imp 1878 89
all 1879
all 1880
* 5 827
s 1882
+ 1883 1
= 1884 1369
imp 1885 89
all 1886
imp 1887 89
+ 1374 1882
= 142 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1363 1896
imp 1348 1897
all 1898
all 1899
= 696 1331
imp 1901 89
all 1902
imp 1903 89
+ 1336 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 1344 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 308
all 1925
all 1926
= 696 1847
imp 1928 89
all 1929
imp 1930 89
+ 1852 127
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1841 1940
imp 1941 89
imp 1942 89
imp 1344 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 184 1590
imp 1952 89
all 1953
imp 1954 89
* 5 1735
s 1956
+ 1957 1
= 1958 1369
imp 1959 89
all 1960
imp 1961 89
+ 1374 1956
= 142 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1363 1970
imp 1955 1971
all 1972
all 1973
* 676 5
s 1975
= 696 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 127
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1974 1990
imp 1991 89
imp 1992 89
imp 1344 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
* 1 127
= 5 2002
imp 2003 89
imp 2001 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1951 2009
all 2010
all 2011
all 2012
= 675 1976
imp 2014 89
all 2015
imp 2016 89
+ 1981 142
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
imp 1974 2026
imp 2027 89
imp 2028 89
imp 1344 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2001 119
imp 2037 2038
all 2039
all 2040
all 2041
all 2042
* 5 1768
s 2044
+ 2045 1
= 2046 1369
imp 2047 89
all 2048
imp 2049 89
+ 1374 2044
= 142 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 1363 2058
imp 1728 2059
all 2060
all 2061
imp 2062 1822
imp 2063 89
imp 2064 89
imp 1344 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
+ 1735 827
= 184 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 2059
all 2079
all 2080
* 547 127
s 2082
+ 2083 1
+ 827 142
s 2085
* 2086 5
s 2087
= 2084 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 2082
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2081 2102
imp 2103 89
imp 2104 89
imp 1344 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2073 2113
all 2114
all 2115
imp 1833 2116
all 2117
all 2118
all 2119
= 184 1735
imp 2121 89
all 2122
imp 2123 89
imp 2124 2059
all 2125
all 2126
* 1834 5
s 2128
= 675 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 142
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2127 2143
imp 2144 89
imp 2145 89
imp 1344 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 1955 2059
all 2155
all 2156
imp 2157 1990
imp 2158 89
imp 2159 89
imp 1344 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 267
imp 2154 2169
imp 147 2170
all 2171
all 2172
all 2173
all 2174
all 2175
= 184 51
imp 2177 89
all 2178
imp 2179 89
imp 2180 1383
all 2181
all 2182
* 286 5
s 2184
= 696 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2183 2199
imp 2200 89
imp 2201 89
imp 1344 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
all 2210
= 17 51
imp 2212 89
imp 997 89
imp 316 2214
all 2215
imp 2216 1126
imp 2217 89
imp 1293 2218
imp 2218 1293
imp 2220 89
imp 2219 2221
imp 2222 89
imp 1833 2223
imp 1013 2224
imp 2213 2225
all 2226
all 2227
all 2228
imp 219 89
imp 1021 2230
imp 2231 89
imp 2232 89
imp 316 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 1001 2238
imp 291 2239
all 2240
all 2241
imp 303 123
imp 316 2243
all 2244
imp 2245 307
all 2246
all 2247
imp 991 280
imp 893 2249
imp 2249 893
imp 2251 89
imp 2250 2252
imp 2253 89
imp 989 2254
all 2255
all 2256
all 2257
imp 2258 89
imp 2248 2259
imp 2260 89
imp 2261 89
imp 1881 2262
imp 2263 89
imp 2264 89
imp 2242 2265
imp 2266 89
imp 2267 89
imp 2229 2268
imp 2269 89
imp 2270 89
imp 1329 2271
imp 2272 89
imp 2273 89
imp 1295 2274
imp 2275 89
imp 979 89
imp 1224 2277
imp 2278 89
imp 2279 89
imp 1288 2280
imp 2281 89
imp 2282 89
imp 1253 2283
imp 2284 89
imp 2285 89
imp 1029 2286
imp 2287 89
imp 2288 89
imp 1010 2289
imp 2290 89
imp 2291 89
imp 387 2292
imp 2293 89
imp 2294 89
imp 356 2295
imp 2296 89
imp 2297 89
imp 341 2298
imp 2299 89
imp 2300 89
imp 321 2301
imp 2302 89
hyp
mp 321 2304 2304
mp 341 2304 2304
mp 356 2304 2304
mp 387 2304 2304
mp 1010 2304 2304
mp 1029 2304 2304
mp 1253 2304 2304
mp 1288 2304 2304
mp 1224 2304 2304
mp 979 2313 2304
intro 2314
mp 2279 2312 2315
intro 2316
mp 2282 2311 2317
intro 2318
mp 2285 2310 2319
intro 2320
mp 2288 2309 2321
intro 2322
mp 2291 2308 2323
intro 2324
mp 2294 2307 2325
intro 2326
mp 2297 2306 2327
intro 2328
mp 2300 2305 2329
intro 2330
mp 2303 2304 2331
mp 1295 2304 2304
mp 1329 2304 2304
mp 2229 2304 2304
mp 2242 2304 2304
mp 1881 2304 2304
mp 2248 2304 2304
mp 2258 2338 2304
intro 2339
mp 2261 2337 2340
intro 2341
mp 2264 2336 2342
intro 2343
mp 2267 2335 2344
intro 2345
mp 2270 2334 2346
intro 2347
mp 2273 2333 2348
intro 2349
mp 2276 2332 2350
intro 2351
intro 2352
imp 893 280
imp 280 893
imp 2355 89
imp 2354 2356
imp 621 308
imp 295 2358
all 2359
= 59 161
imp 2361 89
all 2362
imp 2363 89
imp 2364 295
imp 295 2364
imp 2366 89
imp 2365 2367
imp 2368 89
imp 2360 2369
all 2370
spec 931 5 2304
spec 2371 1 2372
spec 929 17 2373
= 1 142
imp 309 2375
imp 621 2376
= 287 142
imp 2378 89
all 2379
imp 2380 89
all 2377
imp 2382 89
imp 2381 2383
mp 2382 2304 2304
intro 2385
intro 2386
mp 2384 2304 2387
intro 2388
dne 2389
spec 2377 1 2390
mp 498 2391 2304
mp 309 2392 2304
subst 498 1 127 2393 2304
mp 608 2304 2394
intro 2395
dne 2396
intro 2397
intro 2398
gen 2399
mp 1305 2374 2400
mp 2354 2304 2304
intro 2402
intro 2403
mp 2357 2401 2404
intro 2405
dne 2406
mp 893 2407 2304
intro 2408
intro 2409
mp 2250 2304 2410
= 583 5
imp 2412 89
all 2413
imp 2414 89
= 1 69
* 1 17
= 70 2417
spec 66 5 2304
spec 2418 1 2419
refl 59
law 2421
subst 2416 59 64 2420 2422
= 583 17
imp 2424 89
all 2425
imp 2426 89
= 583 69
imp 2428 89
all 2429
imp 2430 89
imp 2427 2431
= 550 17
imp 2433 89
all 2434
imp 2435 89
= 550 69
imp 2437 89
all 2438
imp 2439 89
imp 2436 2440
all 2441
spec 896 17 2304
spec 2442 1 2443
spec 2432 5 2444
mp 991 2304 2304
mp 280 2445 2446
subst 2415 64 59 2423 2447
mp 893 2304 2448
intro 2449
= 583 163
imp 2451 89
all 2452
imp 2453 89
imp 608 2454
spec 2442 5 2443
spec 2455 1 2456
mp 276 2457 2304
mp 893 2304 2458
intro 2459
mp 991 2450 2460
intro 2461
dne 2462
intro 2463
mp 2251 2411 2464
intro 2465
intro 2466
gen 2467
gen 2468
gen 2469
mp 2258 2353 2470
intro 2471
spec 1244 1 2304
mp 1230 2304 2304
intro 2474
intro 2475
mp 1243 2473 2476
intro 2477
dne 2478
= 51 1
imp 2480 89
imp 291 2481
spec 204 51 2304
spec 2482 1 2483
mp 291 2484 2304
refl 1
law 2486
subst 310 1 51 2304 2487
mp 2480 2485 2488
intro 2489
mp 309 2479 2490
= 184 17
imp 2492 89
all 2493
imp 2494 89
spec 196 5 2304
= 696 142
imp 2497 89
all 2498
imp 2499 89
= 696 5
imp 2501 89
all 2502
imp 2503 89
imp 1681 2504
imp 2500 2505
= 675 17
imp 2507 89
all 2508
imp 2509 89
= 675 5
imp 2511 89
all 2512
imp 2513 89
imp 123 2514
imp 2510 2515
all 2516
spec 140 6 2304
spec 2517 17 2518
spec 2506 5 2519
mp 1785 2520 2304
= 143 17
imp 2522 89
all 2523
imp 2524 89
imp 123 1681
imp 2525 2526
+ 547 1
= 2528 17
imp 2529 89
all 2530
imp 2531 89
= 2528 5
imp 2533 89
all 2534
imp 2535 89
imp 123 2536
imp 2532 2537
all 2538
spec 140 17 2304
spec 2539 1 2540
spec 2527 5 2541
imp 621 1681
imp 316 2543
spec 2544 1 2304
mp 316 2545 2304
= 70 142
imp 2547 89
all 2548
imp 2549 89
= 70 127
imp 2551 89
all 2552
imp 2553 89
imp 280 267
imp 2554 2555
spec 284 1 2304
spec 283 5 2557
spec 2556 127 2558
mp 295 2559 2304
mp 2550 2560 2304
mp 498 2546 2561
mp 136 2542 2562
spec 270 1 2304
spec 269 5 2564
mp 295 2565 2304
= 0 5
= 0 1
imp 2568 89
imp 256 2569
spec 204 0 2304
spec 2570 5 2571
= 252 286
imp 2573 89
all 2574
imp 2575 89
imp 291 256
imp 2576 2577
imp 123 256
imp 477 2579
all 2580
spec 140 51 2304
spec 2581 286 2582
spec 2578 5 2583
spec 117 51 2304
mp 2576 2584 2585
mp 956 2586 2304
mp 477 2572 2587
refl 5
law 2589
subst 472 5 0 2304 2590
mp 2567 2588 2591
intro 2592
mp 1013 2566 2593
mp 219 2563 2594
mp 132 2521 2595
mp 2495 2496 2596
intro 2597
mp 295 2304 2304
intro 2599
intro 2600
mp 1225 2304 2601
intro 2602
dne 2603
mp 295 2598 2604
intro 2605
mp 316 2304 2304
intro 2607
intro 2608
mp 1225 2304 2609
intro 2610
dne 2611
mp 316 2606 2612
intro 2613
mp 1226 2614 2304
mp 89 2304 2615
intro 2616
gen 2617
mp 1228 2491 2618
intro 2619
dne 2620
intro 2621
intro 2622
intro 2623
gen 2624
intro 2625
gen 2626
gen 2627
mp 2248 2472 2628
intro 2629
imp 1411 89
imp 997 2631
imp 2632 89
imp 2633 89
imp 316 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
spec 2637 1 2304
* 1167 1
= 2641 142
imp 2642 89
all 2643
imp 2644 89
* 127 127
* 2646 1
= 2647 142
imp 2648 89
all 2649
imp 2650 89
= 2641 2646
imp 2652 89
all 2653
imp 2654 89
* 142 142
= 2647 2656
imp 2657 89
all 2658
imp 2659 89
* 2656 1
= 2661 5
imp 2662 89
all 2663
imp 2664 89
= 2647 5
imp 2666 89
all 2667
imp 2668 89
imp 2665 2669
imp 2660 2670
= 2661 17
imp 2672 89
all 2673
imp 2674 89
imp 267 2665
imp 2675 2676
all 2677
spec 284 992 2304
spec 2678 1167 2679
spec 2671 127 2680
* 1 1
* 992 2682
= 2683 1167
spec 2653 2682 2304
* 1167 992
= 2686 2682
subst 2416 59 17 2304 2422
refl 17
law 2689
subst 448 17 59 2688 2690
= 2686 1
* 1 992
* 1 2693
* 59 59
* 69 69
= 1 2696
= 2696 1
* 64 64
* 5 17
* 2700 2700
= 2701 1
* 5 64
* 1 2703
* 17 2700
* 5 2705
= 2706 59
= 2705 1
* 64 5
* 2700 1
* 5 70
= 2710 2711
spec 86 1 2304
spec 85 5 2713
spec 2712 5 2714
* 59 5
* 69 17
= 2717 2417
refl 2716
law 2719
subst 2718 59 64 2420 2720
= 1 2717
* 163 1
* 127 59
= 2723 2724
all 2725
spec 86 5 2304
spec 2726 1 2727
spec 84 5 2728
subst 2722 2716 2703 2729 2720
subst 2708 2716 2709 2721 2730
subst 2708 2709 2693 2715 2731
refl 2704
law 2733
subst 2707 2703 2693 2732 2734
spec 2712 64 2714
subst 2702 2704 2694 2735 2736
* 64 59
* 2700 69
= 2739 2710
refl 2738
law 2741
subst 2740 59 64 2420 2742
* 1 69
= 2696 2744
refl 2695
law 2746
subst 2745 59 64 2420 2747
subst 2698 2738 2699 2743 2748
subst 2698 2699 2694 2737 2749
subst 2697 2695 2694 2750 2747
* 1 64
* 5 2752
* 5 2700
* 17 2754
= 2755 1
* 59 64
* 69 2700
* 1 2700
= 2758 2759
refl 2757
law 2761
subst 2760 59 64 2420 2762
= 1 2758
spec 84 64 2728
subst 2764 2757 2753 2765 2762
subst 2756 2757 2699 2763 2766
subst 2756 2699 2704 2736 2767
subst 2756 2704 2694 2735 2768
* 5 2682
* 5 2770
* 17 992
* 17 2772
= 2773 70
= 2772 1
* 1 59
* 5 69
= 2777 59
refl 2776
law 2779
subst 2778 59 64 2420 2780
* 64 1
spec 2712 1 2714
* 59 1
* 69 5
= 2785 64
refl 2784
law 2787
subst 2786 59 64 2420 2788
= 1 2785
spec 84 1 2728
subst 2790 2784 2770 2791 2788
subst 2775 2784 2782 2789 2792
subst 2775 2782 2776 2783 2793
subst 2775 2776 2752 2781 2794
refl 2771
law 2796
subst 2774 2770 2752 2795 2797
* 17 70
= 2641 2799
spec 2726 5 2727
spec 2800 2682 2801
subst 2692 2771 2753 2798 2802
subst 2692 2753 2694 2769 2803
subst 2692 2694 2695 2751 2804
subst 2687 59 17 2691 2805
mp 2684 2685 2806
intro 2807
mp 2655 2681 2808
mp 2651 2809 2304
mp 2645 2304 2810
intro 2811
gen 2812
mp 294 2304 2813
intro 2814
dne 2815
mp 1021 2304 2816
mp 219 2817 2594
intro 2818
mp 2232 2607 2819
intro 2820
mp 2235 2640 2821
intro 2822
intro 2823
mp 295 2824 2604
intro 2825
mp 316 2826 2612
intro 2827
mp 1226 2828 2304
mp 2639 2304 2829
intro 2830
gen 2831
mp 1228 2491 2832
intro 2833
dne 2834
intro 2835
intro 2836
gen 2837
gen 2838
mp 2242 2630 2839
intro 2840
imp 2180 1818
all 2842
all 2843
+ 676 1
= 2845 2185
imp 2846 89
all 2847
imp 2848 89
+ 2190 547
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2844 2858
imp 2859 89
imp 2860 89
imp 1344 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2844 2199
imp 2870 89
imp 2871 89
imp 1344 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2180 1971
all 2881
all 2882
= 675 2185
imp 2884 89
all 2885
imp 2886 89
+ 2190 142
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2887 2893
imp 2894 89
imp 2895 89
imp 2883 2896
imp 2897 89
imp 2898 89
imp 1344 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2883 2199
imp 2908 89
imp 2909 89
imp 1344 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 119
imp 2907 2919
imp 2180 2059
all 2921
all 2922
imp 2923 2896
imp 2924 89
imp 2925 89
imp 1344 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2923 2199
imp 2935 89
imp 2936 89
imp 1344 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 119
imp 2934 2946
all 2947
v n10
* 5 2949
s 2950
+ 2951 1
= 2952 1369
imp 2953 89
all 2954
imp 2955 89
+ 1374 2950
= 142 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2956 2962
imp 2963 89
imp 1363 2964
imp 1955 2965
all 2966
all 2967
imp 2968 2026
imp 2969 89
imp 2970 89
imp 1344 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2968 1990
imp 2980 89
imp 2981 89
imp 1344 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 119
imp 2979 2991
all 2992
all 2993
spec 2042 17 2304
spec 2994 51 2995
spec 2948 1 2996
spec 2920 17 2997
imp 1583 1971
all 2999
all 3000
* 410 5
s 3002
= 675 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 142
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
imp 3016 89
imp 3001 3017
imp 3018 89
imp 3019 89
imp 1344 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
subst 3028 5 51 2304 2304
mp 2880 2998 3029
spec 2210 17 2304
mp 2869 3030 3031
subst 1293 1 17 3032 2304
mp 2216 2304 3033
mp 1125 3034 2304
intro 3035
intro 3036
imp 1292 89
imp 3038 89
all 3039
spec 1252 1 2304
spec 1251 17 3041
mp 2213 3042 2304
= 184 286
imp 3044 89
all 3045
imp 3046 89
imp 3047 1818
all 3048
all 3049
* 547 547
s 3051
+ 3052 1
* 331 5
s 3054
= 3053 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 3051
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3050 3069
imp 3070 89
imp 3071 89
imp 1344 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3047 1971
all 3081
all 3082
* 827 827
s 3084
+ 3085 1
= 3086 3055
imp 3087 89
all 3088
imp 3089 89
+ 3060 3084
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3090 3096
imp 3097 89
imp 3098 89
imp 3083 3099
imp 3100 89
imp 3101 89
imp 1344 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 2001 2665
imp 3110 3111
imp 983 3112
imp 3047 2059
all 3114
all 3115
= 675 3055
imp 3117 89
all 3118
imp 3119 89
+ 3060 142
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
imp 3128 89
imp 3116 3129
imp 3130 89
imp 3131 89
imp 1344 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
= 696 2129
imp 3141 89
all 3142
imp 3143 89
+ 2134 127
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 2127 3153
imp 3154 89
imp 3155 89
imp 1344 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 267
imp 3140 3165
imp 2381 3166
all 3167
imp 3047 2965
all 3169
all 3170
imp 3171 3129
imp 3172 89
imp 3173 89
imp 1344 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 2990 267
imp 3182 3183
imp 983 3184
all 3185
all 3186
v n11
* 5 3188
s 3189
+ 3190 1
= 3191 1369
imp 3192 89
all 3193
imp 3194 89
+ 1374 3189
= 142 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 1363 3203
imp 2124 3204
all 3205
all 3206
imp 3207 2143
imp 3208 89
imp 3209 89
imp 1344 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 1955 3204
all 3219
all 3220
imp 3221 1990
imp 3222 89
imp 3223 89
imp 1344 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 267
imp 3218 3233
imp 147 3234
all 3235
all 3236
all 3237
spec 2175 17 2304
spec 3238 286 3239
spec 3187 5 3240
spec 3168 1167 3241
spec 3113 1 3242
= 17 208
imp 3244 89
all 3245
spec 213 5 2304
mp 1013 3247 2304
subst 448 17 208 2304 2690
= 287 6
imp 3250 89
all 3251
imp 3252 89
imp 256 3253
spec 190 51 2304
spec 3254 1 3255
imp 2569 256
imp 112 3257
spec 225 0 2304
spec 3258 1 3259
spec 112 1 2304
mp 112 3260 3261
= 127 1
= 208 51
subst 310 1 0 2304 2487
refl 51
law 3266
subst 3264 0 1 3265 3267
subst 3263 208 51 3268 2304
mp 2212 2304 3269
intro 3270
refl 0
law 3272
subst 206 0 1 2304 3273
mp 206 3271 3274
intro 3275
mp 2569 3262 3276
mp 256 3256 3277
subst 291 208 17 3249 3278
mp 983 2304 3279
intro 3280
gen 3281
mp 3246 3248 3282
intro 3283
dne 3284
mp 956 3243 3285
* 127 827
s 3287
+ 3288 1
= 3289 3055
imp 3290 89
all 3291
imp 3292 89
+ 3060 3287
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3083 3302
imp 3303 89
imp 3304 89
imp 1344 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2918 3313
imp 1838 2059
all 3315
all 3316
* 127 1590
s 3318
+ 3319 1
= 3320 1847
imp 3321 89
all 3322
imp 3323 89
+ 1852 3318
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3317 3333
imp 3334 89
imp 3335 89
imp 1344 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 2073 3344
all 3345
spec 1875 17 2304
spec 3346 51 3347
spec 3314 17 3348
mp 2869 3349 3031
mp 3080 3286 3350
mp 1833 3351 2304
mp 2669 3043 3352
spec 1023 1 2304
mp 316 3354 2304
mp 1001 3355 2304
intro 3356
mp 1001 2304 2304
intro 3358
intro 3359
mp 1292 2304 3360
intro 3361
dne 3362
mp 1001 3357 3363
intro 3364
mp 1292 2304 2609
intro 3366
dne 3367
mp 316 3365 3368
intro 3369
mp 3038 3370 2304
mp 89 2304 3371
intro 3372
gen 3373
mp 3040 3353 3374
intro 3375
dne 3376
intro 3377
dne 3378
mp 1125 3037 3379
intro 3380
mp 2219 2304 3381
subst 310 1 17 3032 2487
subst 1293 17 1 3383 2304
intro 3384
mp 1125 2304 2304
intro 3386
intro 3387
mp 2217 2304 3388
intro 3389
dne 3390
mp 1125 3385 3391
intro 3392
mp 2216 2304 2304
intro 3394
intro 3395
mp 2217 2304 3396
intro 3397
dne 3398
mp 2216 3393 3399
intro 3400
mp 2218 3401 2304
intro 3402
mp 2220 3382 3403
intro 3404
intro 3405
intro 3406
intro 3407
gen 3408
gen 3409
gen 3410
mp 2229 2841 3411
intro 3412
imp 2180 1897
all 3414
all 3415
imp 3416 2199
imp 3417 89
imp 3418 89
imp 1344 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
spec 56 1 2304
* 127 142
s 3429
+ 3430 1
= 3431 2185
imp 3432 89
all 3433
imp 3434 89
+ 2190 3429
= 17 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 3443 89
imp 3416 3444
imp 3445 89
imp 3446 89
imp 1344 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 1924 3455
spec 1875 1 2304
spec 1874 0 3457
spec 3456 51 3458
spec 1398 1 2304
mp 1398 3459 3460
subst 3427 55 1 3428 3461
gen 3462
mp 2211 3413 3463
intro 3464
imp 1728 3204
all 3466
all 3467
imp 3468 1822
imp 3469 89
imp 3470 89
imp 1344 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
v n12
* 5 3482
s 3483
+ 3484 1
= 3485 1369
imp 3486 89
all 3487
imp 3488 89
+ 1374 3483
= 142 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3489 3495
imp 3496 89
imp 1363 3497
imp 1728 3498
all 3499
all 3500
imp 3501 1822
imp 3502 89
imp 3503 89
imp 1344 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
spec 1880 547 2304
spec 3515 1 3516
= 550 5
imp 3518 89
all 3519
imp 3520 89
= 184 1768
imp 3522 89
all 3523
imp 3524 89
imp 3525 3204
all 3526
all 3527
s 1590
* 3529 5
s 3530
= 2845 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 547
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 89
imp 3528 3545
imp 3546 89
imp 3547 89
imp 1344 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 827 127
s 3557
+ 3558 1
= 3559 3531
imp 3560 89
all 3561
imp 3562 89
+ 3536 3557
= 17 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3563 3569
imp 3570 89
imp 3571 89
imp 3528 3572
imp 3573 89
imp 3574 89
imp 1344 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
= 184 2949
imp 3584 89
all 3585
imp 3586 89
imp 3587 3498
all 3588
all 3589
* 1590 142
s 3591
+ 3592 1
s 1735
* 3594 5
s 3595
= 3593 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 3591
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3609 89
imp 3590 3610
imp 3611 89
imp 3612 89
imp 1344 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 696 3596
imp 3622 89
all 3623
imp 3624 89
+ 3601 127
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 3633 89
imp 3590 3634
imp 3635 89
imp 3636 89
imp 1344 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
= 581 1
imp 3645 3646
imp 3621 3647
= 184 3188
imp 3649 89
all 3650
imp 3651 89
v n13
* 5 3653
s 3654
+ 3655 1
= 3656 1369
imp 3657 89
all 3658
imp 3659 89
+ 1374 3654
= 142 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 1363 3668
imp 3652 3669
all 3670
all 3671
s 1768
* 3673 5
s 3674
= 675 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 142
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 89
imp 3672 3689
imp 3690 89
imp 3691 89
imp 1344 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
= 696 3675
imp 3701 89
all 3702
imp 3703 89
+ 3680 127
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3711 89
imp 3712 89
imp 3672 3713
imp 3714 89
imp 3715 89
imp 1344 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 119
imp 3700 3725
all 3726
v n14
* 5 3728
s 3729
+ 3730 1
= 3731 1369
imp 3732 89
all 3733
imp 3734 89
+ 1374 3729
= 142 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 1363 3743
imp 1955 3744
all 3745
all 3746
imp 3747 2026
imp 3748 89
imp 3749 89
imp 1344 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3747 1990
imp 3759 89
imp 3760 89
imp 1344 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 119
imp 3758 3770
all 3771
all 3772
spec 2042 827 2304
spec 3773 142 3774
spec 3727 272 3775
spec 3648 17 3776
imp 1583 3498
all 3778
all 3779
= 3593 3003
imp 3781 89
all 3782
imp 3783 89
+ 3008 3591
= 17 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 3792 89
imp 3780 3793
imp 3794 89
imp 3795 89
imp 1344 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 1955 3498
all 3805
all 3806
imp 3807 1990
imp 3808 89
imp 3809 89
imp 1344 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
+ 3188 1590
= 184 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 3498
all 3824
all 3825
* 1590 127
s 3827
+ 3828 1
+ 1768 547
s 3830
* 3831 5
s 3832
= 3829 3833
imp 3834 89
all 3835
imp 3836 89
* 1 3833
+ 3838 3827
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3837 3844
imp 3845 89
imp 3846 89
imp 3826 3847
imp 3848 89
imp 3849 89
imp 1344 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3818 3858
imp 1728 3669
all 3860
all 3861
imp 3862 1822
imp 3863 89
imp 3864 89
imp 1344 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
+ 3482 827
= 184 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 3669
all 3879
all 3880
* 1735 127
s 3882
+ 3883 1
+ 2949 142
s 3885
* 3886 5
s 3887
= 3884 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 3882
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3881 3902
imp 3903 89
imp 3904 89
imp 1344 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3873 3913
all 3914
imp 3587 3204
all 3916
all 3917
+ 1834 1
= 3919 3596
imp 3920 89
all 3921
imp 3922 89
+ 3601 827
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
imp 3918 3932
imp 3933 89
imp 3934 89
imp 1344 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3652 3498
all 3944
all 3945
imp 3946 3713
imp 3947 89
imp 3948 89
imp 1344 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 1728 3744
all 3958
all 3959
imp 3960 1822
imp 3961 89
imp 3962 89
imp 1344 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
+ 3653 827
= 184 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 3744
all 3977
all 3978
+ 3188 142
s 3980
* 3981 5
s 3982
= 2084 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 2082
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 89
imp 3979 3997
imp 3998 89
imp 3999 89
imp 1344 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3971 4008
all 4009
all 4010
imp 3957 4011
v n15
* 5 4013
s 4014
+ 4015 1
= 4016 1369
imp 4017 89
all 4018
imp 4019 89
+ 1374 4014
= 142 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 1363 4028
imp 1728 4029
all 4030
all 4031
imp 4032 1822
imp 4033 89
imp 4034 89
imp 1344 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 2078 4029
all 4044
all 4045
imp 4046 2102
imp 4047 89
imp 4048 89
imp 1344 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4043 4057
all 4058
all 4059
imp 3873 4060
all 4061
spec 2119 827 2304
spec 4062 547 4063
spec 4012 127 4064
mp 3943 4065 2304
spec 3915 5 4066
spec 3859 1 4067
mp 3479 4068 2304
subst 3804 1555 142 2304 4069
mp 3583 3777 4070
mp 3556 4071 2304
= 272 272
= 583 581
imp 4074 89
spec 4075 1 2304
refl 272
law 4077
mp 4073 4076 4078
intro 4079
subst 3521 272 17 4072 4080
mp 608 2304 4081
intro 4082
gen 4083
mp 3481 3517 4084
intro 4085
dne 4086
mp 276 2304 4087
intro 4088
gen 4089
mp 146 2304 4090
intro 4091
dne 4092
intro 4093
intro 4094
intro 4095
gen 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 2176 3465 4101
intro 4102
imp 3317 1940
imp 4104 89
imp 4105 89
imp 1344 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 1735 1834
= 184 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 2059
all 4120
all 4121
+ 827 674
s 4123
* 4124 5
s 4125
= 2084 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 2082
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 89
imp 4122 4140
imp 4141 89
imp 4142 89
imp 1344 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4114 4151
all 4152
imp 2115 4153
all 4154
imp 1348 1971
all 4156
all 4157
imp 4158 1913
imp 4159 89
imp 4160 89
imp 1344 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
+ 1590 0
= 184 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 1971
all 4175
all 4176
s 701
+ 4178 1
+ 547 0
s 4180
* 4181 5
s 4182
= 4179 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 701
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
imp 4196 89
imp 4177 4197
imp 4198 89
imp 4199 89
imp 1344 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4169 4208
all 4209
ind 2115
+ 1735 0
= 184 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 2059
all 4217
all 4218
+ 827 0
s 4220
* 4221 5
s 4222
= 696 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 127
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 4219 4237
imp 4238 89
imp 4239 89
imp 1344 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
= 70 17
imp 1348 2059
all 4250
all 4251
imp 4252 1913
imp 4253 89
imp 4254 89
imp 1344 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 308
spec 1926 127 2304
spec 4264 1 4265
mp 4169 4266 2304
subst 310 1 51 4267 2487
spec 53 5 2304
subst 4249 51 1 4268 4269
subst 2416 59 5 4270 2422
imp 1583 2059
all 4272
all 4273
= 2845 3003
imp 4275 89
all 4276
imp 4277 89
+ 3008 547
= 17 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 4286 89
imp 4274 4287
imp 4288 89
imp 4289 89
imp 1344 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
+ 17 0
+ 127 0
= 1 4300
add0 17
law 4302
refl 4299
law 4304
subst 4301 4299 17 4303 4305
subst 4298 17 4299 4306 2304
subst 4248 5 59 4271 4307
intro 4308
gen 4309
mp 4210 4211 4310
* 1 547
= 5 4312
imp 4313 89
imp 2990 4314
imp 4315 89
imp 4316 89
all 4317
= 184 3529
imp 4319 89
all 4320
imp 4321 89
imp 4322 2965
all 4323
all 4324
s 676
* 4326 5
s 4327
= 696 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 127
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 89
imp 4325 4342
imp 4343 89
imp 4344 89
imp 1344 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 3207 3153
imp 4354 89
imp 4355 89
imp 1344 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
* 1 827
= 5 4365
imp 4366 89
imp 4364 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4353 4372
imp 1838 3204
all 4374
all 4375
imp 4376 1940
imp 4377 89
imp 4378 89
imp 1344 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
* 1 1590
= 5 4388
imp 4389 89
imp 3818 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4387 4395
all 4396
spec 2012 142 2304
spec 4397 5 4398
spec 4373 1 4399
mp 4114 4400 2304
+ 1768 3529
= 184 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 2965
all 4407
all 4408
* 827 142
s 4410
+ 4411 1
+ 1590 676
s 4413
* 4414 5
s 4415
= 4412 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 4410
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
imp 4429 89
imp 4409 4430
imp 4431 89
imp 4432 89
imp 1344 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
+ 2949 3594
= 184 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 3204
all 4447
all 4448
s 4115
* 4450 5
s 4451
= 696 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 127
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
imp 4465 89
imp 4449 4466
imp 4467 89
imp 4468 89
imp 1344 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
* 272 547
* 581 827
= 4479 1
* 127 4312
* 142 1882
= 4482 583
subst 472 5 4312 2304 2590
refl 4481
law 4485
subst 4483 4312 5 4484 4486
* 1 1842
= 1 4482
= 4482 1
* 2002 547
* 5 142
* 4492 1
* 5 583
= 4493 4494
spec 85 127 2713
spec 4495 547 4496
= 4479 4365
* 1 142
= 583 4499
spec 66 127 2304
spec 4500 1 4501
refl 4478
law 4503
subst 4498 272 2002 4502 4504
= 1 4479
* 581 1
* 142 59
= 4507 4508
* 548 1
* 547 59
= 4510 4511
all 4512
spec 86 127 2304
spec 4513 1 4514
spec 4509 547 4515
subst 4506 4478 4481 4516 4504
subst 4490 4478 4491 4505 4517
subst 4490 4491 4488 4497 4518
subst 4489 4481 4488 4519 4486
subst 4480 4491 4488 4497 4505
subst 4480 4488 4481 4520 4521
subst 4480 4481 163 4487 4522
imp 1583 3204
all 4524
all 4525
* 3591 1768
s 4527
+ 4528 1
= 4529 3003
imp 4530 89
all 4531
imp 4532 89
+ 3008 4527
= 17 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 4541 89
imp 4526 4542
imp 4543 89
imp 4544 89
imp 1344 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
s 148
+ 142 183
+ 547 127
s 4556
= 4557 1
+ 17 142
+ 51 4559
+ 547 410
= 1 4561
= 4561 1
+ 51 17
+ 142 4564
+ 51 127
+ 547 4566
= 4567 1
+ 51 148
+ 51 4556
= 4570 252
+ 1 547
= 2528 4572
spec 15 142 2304
spec 4573 17 4574
refl 4569
law 4576
subst 4571 148 4559 4575 4577
+ 547 252
+ 51 2528
= 4579 4580
+ 827 8
+ 827 1
+ 5 4583
= 4582 4584
all 4585
spec 34 142 2304
spec 4586 51 4587
spec 4581 17 4588
subst 4568 4569 4560 4578 4589
= 4561 2528
= 410 1
+ 17 51
+ 1 127
= 128 4594
spec 15 17 2304
spec 4595 51 4596
+ 127 51
= 1 4598
= 4598 1
s 4299
s 4300
= 4602 208
refl 4601
law 4604
subst 4603 4299 17 4303 4605
addS 17 0
law 4607
subst 4600 4601 183 4606 4608
refl 4593
law 4610
subst 4599 4593 183 4609 4611
subst 4592 4593 4564 4597 4612
refl 4555
law 4614
subst 4591 183 4564 4613 4615
subst 4563 4565 4560 4590 4616
subst 4562 4555 4560 4617 4615
+ 4559 51
+ 127 547
+ 4620 51
= 4621 1
+ 51 142
+ 17 4623
+ 127 252
+ 51 128
= 4625 4626
+ 142 8
+ 5 143
= 4628 4629
all 4630
spec 34 17 2304
spec 4631 51 4632
spec 4627 142 4633
+ 142 51
+ 17 4635
+ 547 51
+ 127 4637
= 4638 128
spec 4573 51 4574
refl 4636
law 4641
subst 4639 4635 4623 4640 4642
+ 4620 1
+ 127 2528
= 4644 4645
+ 142 5
+ 4647 1
= 4648 4628
all 4649
spec 23 17 2304
spec 4650 142 4651
spec 4646 51 4652
subst 4622 4636 4624 4643 4653
subst 4622 4624 4560 4634 4654
s 4559
= 1 4621
+ 4559 0
s 4658
+ 4620 0
s 4660
= 4661 208
add0 4559
law 4663
refl 4659
law 4665
subst 4662 4658 4559 4664 4666
addS 4559 0
law 4668
subst 4622 4659 4656 4667 4669
refl 4619
law 4671
subst 4657 4619 4656 4670 4672
= 4557 208
refl 4554
law 4675
subst 4674 148 4559 4575 4676
subst 4558 4656 4619 4673 4677
subst 4558 4619 4560 4655 4678
subst 4558 4560 4555 4618 4679
+ 1768 1590
= 184 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 2965
all 4686
all 4687
+ 1590 547
s 4689
* 4690 5
s 4691
= 3559 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 3557
= 17 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
imp 4705 89
imp 4688 4706
imp 4707 89
imp 4708 89
imp 1344 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
+ 2949 1735
= 184 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 3204
all 4723
all 4724
s 2074
* 4726 5
s 4727
= 696 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 127
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
imp 4741 89
imp 4725 4742
imp 4743 89
imp 4744 89
imp 1344 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
s 4718
= 184 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 3204
all 4759
all 4760
* 127 1768
s 4762
+ 4763 1
s 4726
* 4765 5
s 4766
= 4764 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 4762
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 89
imp 4761 4781
imp 4782 89
imp 4783 89
imp 1344 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4753 4792
imp 1838 3498
all 4794
all 4795
* 127 2949
s 4797
+ 4798 1
= 4799 1847
imp 4800 89
all 4801
imp 4802 89
+ 1852 4797
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 4796 4812
imp 4813 89
imp 4814 89
imp 1344 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 3512 4823
all 4824
spec 1875 547 2304
spec 4825 148 4826
spec 4793 272 4827
= 3829 4728
imp 4829 89
all 4830
imp 4831 89
+ 4733 3827
= 17 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4832 4838
imp 4839 89
imp 4840 89
imp 4725 4841
imp 4842 89
imp 4843 89
imp 1344 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4364 4852
spec 4853 1 2304
mp 2990 4854 2304
mp 4717 4828 4855
subst 4553 4554 4555 4680 4856
subst 4477 4478 163 4523 4857
intro 4858
mp 4313 2304 2304
intro 4860
intro 4861
mp 4315 2304 4862
intro 4863
dne 4864
mp 4313 4859 4865
intro 4866
mp 2990 2304 2304
intro 4868
intro 4869
mp 4315 2304 4870
intro 4871
dne 4872
mp 2990 4867 4873
intro 4874
mp 4316 4875 2304
mp 4441 2304 4876
intro 4877
gen 4878
mp 4318 4401 4879
intro 4880
dne 4881
intro 4882
gen 4883
intro 4884
gen 4885
mp 4155 4311 4886
intro 4887
gen 4888
gen 4889
gen 4890
mp 2120 4103 4891
intro 4892
imp 4322 1971
all 4894
all 4895
= 675 4328
imp 4897 89
all 4898
imp 4899 89
+ 4333 142
= 17 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4900 4906
imp 4907 89
imp 4908 89
imp 4896 4909
imp 4910 89
imp 4911 89
imp 1344 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4896 4342
imp 4921 89
imp 4922 89
imp 1344 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 119
imp 4920 4932
all 4933
all 4934
imp 2041 4935
all 4936
imp 1348 1818
all 4938
all 4939
= 675 1331
imp 4941 89
all 4942
imp 4943 89
+ 1336 142
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 4940 4953
imp 4954 89
imp 4955 89
imp 1344 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4940 1913
imp 4965 89
imp 4966 89
imp 1344 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 119
imp 4964 4976
all 4977
all 4978
ind 2041
imp 4169 308
spec 1926 17 2304
spec 4981 1 4982
mp 4975 4983 2304
subst 310 1 51 4984 2487
spec 4981 5 4982
mp 4964 4986 2304
subst 717 51 1 4985 4987
intro 4988
intro 4989
gen 4990
gen 4991
mp 4979 4980 4992
= 17 4499
imp 4994 89
imp 3164 4995
imp 4996 89
imp 4997 89
all 4998
= 184 3594
imp 5000 89
all 5001
imp 5002 89
imp 5003 2059
all 5004
all 5005
s 1834
* 5007 5
s 5008
= 696 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 127
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5006 5023
imp 5024 89
imp 5025 89
imp 1344 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 3525 2965
all 5035
all 5036
= 696 3531
imp 5038 89
all 5039
imp 5040 89
+ 3536 127
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 5037 5050
imp 5051 89
imp 5052 89
imp 1344 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 4314
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5034 5066
imp 1838 2965
all 5068
all 5069
imp 5070 1940
imp 5071 89
imp 5072 89
imp 1344 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 3232 4367
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5081 5086
all 5087
spec 2012 127 2304
spec 5088 17 5089
spec 5067 5 5090
mp 4920 5091 2304
= 17 4312
imp 5093 89
imp 5061 5094
imp 5095 89
imp 5096 89
all 5097
= 675 5009
imp 5099 89
all 5100
imp 5101 89
+ 5014 142
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 5006 5111
imp 5112 89
imp 5113 89
imp 1344 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
= 184 3673
imp 5123 89
all 5124
imp 5125 89
imp 5126 2965
all 5127
all 5128
s 3529
* 5130 5
s 5131
= 696 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 127
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5129 5146
imp 5147 89
imp 5148 89
imp 1344 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 3918 3634
imp 5158 89
imp 5159 89
imp 1344 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 4367
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5157 5173
spec 4397 127 4398
spec 5174 5 5175
mp 5122 5176 2304
= 127 17
= 142 1
* 17 827
= 5180 1
mp 5093 2304 2304
intro 5182
intro 5183
mp 5095 2304 5184
intro 5185
dne 5186
subst 448 17 4312 5187 2690
= 5180 4365
= 675 3531
imp 5190 89
all 5191
imp 5192 89
+ 3536 142
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 5037 5202
imp 5203 89
imp 5204 89
imp 1344 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
= 2845 3596
imp 5214 89
all 5215
imp 5216 89
+ 3601 547
= 17 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5217 5223
imp 5224 89
imp 5225 89
imp 3918 5226
imp 5227 89
imp 5228 89
imp 1344 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5168 717
imp 5237 5238
imp 3946 3689
imp 5240 89
imp 5241 89
imp 1344 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 3957 119
imp 5250 5251
all 5252
spec 5253 5 2304
spec 5239 1 5254
= 127 1364
imp 5256 89
imp 5213 5257
mp 5213 2304 2304
intro 5259
intro 5260
mp 5258 2304 5261
intro 5262
dne 5263
mp 5213 5255 5264
mp 5061 2304 2304
intro 5266
intro 5267
mp 5095 2304 5268
intro 5269
dne 5270
mp 5061 5265 5271
refl 1364
law 5273
subst 5189 5 1 5272 5274
subst 5181 4312 17 5188 5275
mp 5256 2304 2304
intro 5277
intro 5278
mp 5258 2304 5279
intro 5280
dne 5281
subst 5179 1364 17 5276 5282
mp 5178 2304 5283
intro 5284
gen 5285
mp 5098 5177 5286
intro 5287
dne 5288
mp 37 2304 5289
intro 5290
gen 5291
mp 4999 5092 5292
intro 5293
dne 5294
intro 5295
intro 5296
gen 5297
gen 5298
intro 5299
gen 5300
mp 4937 4993 5301
gen 5302
mp 2043 4893 5303
intro 5304
imp 4999 89
= 127 4312
imp 5307 89
imp 5061 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
* 676 17
s 5314
= 7 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 5
= 127 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
imp 5328 89
all 5329
= 547 1356
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 1354 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
all 5340
spec 1444 5 2304
spec 5341 1 5342
spec 1442 127 5343
= 142 4365
imp 5345 89
imp 5168 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
spec 5349 1 2304
= 142 1337
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 1335 5357
imp 5358 89
= 827 1356
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 1354 5364
imp 5365 89
= 827 2051
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 2050 5371
imp 5372 89
imp 5366 5373
imp 2124 5374
all 5375
all 5376
= 184 2129
imp 5378 89
all 5379
imp 5380 89
+ 2134 17
= 142 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 89
imp 5377 5390
imp 5391 89
imp 5392 89
imp 5359 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
spec 5059 17 2304
* 51 17
s 5400
= 287 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 51
= 127 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
* 1367 142
s 5415
= 1958 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 1956
= 547 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 1792 5429
imp 1955 5430
all 5431
all 5432
imp 5433 5329
imp 5434 89
imp 5435 89
imp 5414 5436
imp 5437 89
spec 5396 5 2304
mp 5414 2304 2304
= 696 3594
imp 5441 89
all 5442
imp 5443 89
= 7 1472
imp 5445 89
all 5446
imp 5447 89
* 1 1472
+ 5449 5
= 827 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
* 1106 547
s 5458
= 2046 5459
imp 5460 89
all 5461
imp 5462 89
* 1 5459
+ 5464 2044
= 827 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5463 5470
imp 5471 89
imp 5457 5472
imp 5444 5473
* 1367 827
s 5475
= 2952 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 2950
= 1590 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
imp 1599 5489
imp 5126 5490
all 5491
spec 5492 5 2304
spec 5474 1 5493
+ 1590 1
= 5495 3529
imp 5496 89
all 5497
imp 5498 89
= 696 1735
imp 5500 89
all 5501
imp 5502 89
+ 1735 1
= 5504 5
imp 5505 89
all 5506
imp 5507 89
imp 5508 2504
imp 5503 5509
spec 2517 827 2518
spec 5510 1834 5511
mp 1955 5512 2304
spec 117 827 2304
mp 5499 5513 5514
mp 4322 5494 5515
mp 1792 5516 2304
intro 5517
intro 5518
gen 5519
gen 5520
mp 5433 2304 5521
mp 5328 5522 2304
intro 5523
mp 5435 5440 5524
intro 5525
mp 5438 5439 5526
intro 5527
mp 5398 5399 5528
intro 5529
mp 5061 2304 5530
* 4326 17
s 5532
= 1884 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 1882
= 127 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
= 675 5533
imp 5547 89
all 5548
imp 5549 89
+ 5538 142
= 127 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
* 5007 127
s 5559
= 2845 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 547
= 142 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
= 7 5560
imp 5574 89
all 5575
imp 5576 89
+ 5565 5
= 142 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 5179
imp 5573 5586
* 5130 142
s 5588
= 184 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 17
= 547 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
= 7 5589
imp 5603 89
all 5604
imp 5605 89
+ 5594 5
= 547 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 119
imp 5602 5615
all 5616
= 184 1472
imp 5618 89
all 5619
imp 5620 89
+ 5449 17
= 827 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5457 119
imp 5629 5630
all 5631
all 5632
= 1590 1542
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 1540 5638
imp 5639 89
= 1590 1663
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 1662 5645
imp 5646 89
imp 5647 119
imp 5640 5648
all 5649
all 5650
all 5651
spec 1676 17 2304
spec 5652 5 5653
spec 5633 674 5654
spec 5617 127 5655
spec 5587 4312 5656
mp 5558 5657 2304
= 2845 676
imp 5659 89
all 5660
imp 5661 89
= 3919 1834
imp 5663 89
all 5664
imp 5665 89
* 1834 127
s 5667
= 7 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 5
= 142 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
= 1805 5560
imp 5682 89
all 5683
imp 5684 89
+ 5565 1803
= 142 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5681 5693
imp 5666 5694
imp 4322 5430
all 5696
spec 5697 142 2304
spec 5695 1 5698
spec 107 674 2304
mp 5662 5699 5700
mp 5328 5701 2304
mp 5546 5658 5702
mp 5307 5531 5703
intro 5704
mp 5310 5352 5705
intro 5706
mp 5351 2304 5707
intro 5708
gen 5709
mp 5330 5344 5710
intro 5711
dne 5712
intro 5713
mp 1939 2304 2304
intro 5715
intro 5716
mp 1941 2304 5717
intro 5718
dne 5719
mp 1939 5714 5720
intro 5721
mp 1841 2304 2304
intro 5723
intro 5724
mp 1941 2304 5725
intro 5726
dne 5727
mp 1841 5722 5728
intro 5729
mp 1942 2304 2304
intro 5731
intro 5732
mp 1944 2304 5733
intro 5734
dne 5735
mp 1942 5730 5736
intro 5737
mp 1344 2304 2304
intro 5739
intro 5740
mp 1944 2304 5741
intro 5742
dne 5743
mp 1344 5738 5744
intro 5745
mp 1945 5746 2304
mp 5313 2304 5747
intro 5748
gen 5749
mp 1947 2304 5750
intro 5751
dne 5752
mp 5306 2304 5753
intro 5754
gen 5755
mp 1950 2304 5756
intro 5757
dne 5758
intro 5759
gen 5760
gen 5761
gen 5762
mp 2013 5305 5763
intro 5764
= 675 5401
imp 5766 89
all 5767
imp 5768 89
+ 5406 142
= 127 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
= 7 5401
imp 5778 89
all 5779
imp 5780 89
+ 5406 5
= 127 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
imp 5789 3263
imp 5777 5790
* 51 127
s 5792
= 184 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 17
= 142 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
= 7 5793
imp 5807 89
all 5808
imp 5809 89
+ 5798 5
= 142 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5818 119
imp 5806 5819
all 5820
= 827 1542
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 1540 5826
imp 5827 89
= 827 1663
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 1662 5833
imp 5834 89
imp 5835 119
imp 5828 5836
all 5837
all 5838
all 5839
spec 1676 5 2304
spec 5840 1 5841
spec 1674 0 5842
spec 5821 17 5843
spec 5791 51 5844
mp 1912 5845 2304
mp 1344 5846 2304
intro 5847
mp 1912 2304 2304
intro 5849
intro 5850
mp 1914 2304 5851
intro 5852
dne 5853
mp 1912 5848 5854
intro 5855
mp 1900 2304 2304
intro 5857
intro 5858
mp 1914 2304 5859
intro 5860
dne 5861
mp 1900 5856 5862
intro 5863
mp 1915 2304 2304
intro 5865
intro 5866
mp 1917 2304 5867
intro 5868
dne 5869
mp 1915 5864 5870
intro 5871
mp 1917 2304 5741
intro 5873
dne 5874
mp 1344 5872 5875
intro 5876
mp 1918 5877 2304
mp 2212 2304 5878
intro 5879
gen 5880
mp 1920 2304 5881
intro 5882
dne 5883
mp 1125 2304 5884
intro 5885
gen 5886
mp 1923 2304 5887
intro 5888
dne 5889
intro 5890
gen 5891
gen 5892
mp 1927 5765 5893
intro 5894
imp 1951 89
all 5896
imp 5897 89
imp 1879 5898
all 5899
imp 1924 89
all 5901
imp 5902 89
ind 1879
spec 5901 51 2304
mp 1398 5905 3460
intro 5906
mp 5903 5904 5907
imp 4931 89
all 5909
imp 5910 89
spec 5909 2417 2304
= 3289 4328
imp 5913 89
all 5914
imp 5915 89
+ 4333 3287
= 17 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 89
imp 4896 5925
imp 5926 89
imp 5927 89
imp 1344 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 2001 5936
spec 3346 5 3347
spec 5937 1 5938
mp 1833 5939 2304
mp 1872 5912 5940
intro 5941
mp 5911 2304 5942
intro 5943
gen 5944
mp 1878 2304 5945
intro 5946
dne 5947
intro 5948
gen 5949
mp 5900 5908 5950
gen 5951
mp 1881 5895 5952
intro 5953
* 142 827
s 5955
+ 5956 1
= 5957 4328
imp 5958 89
all 5959
imp 5960 89
+ 4333 5955
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 4896 5970
imp 5971 89
imp 5972 89
imp 1344 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
* 547 1590
s 5982
+ 5983 1
= 5984 5009
imp 5985 89
all 5986
imp 5987 89
+ 5014 5982
= 17 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5988 5994
imp 5995 89
imp 5996 89
imp 5006 5997
imp 5998 89
imp 5999 89
imp 1344 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
= 7 1469
imp 6009 89
all 6010
imp 6011 89
* 1 1469
+ 6013 5
= 827 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 1363
imp 5003 6022
all 6023
all 6024
imp 6025 89
imp 5996 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 1599 1363
imp 5126 6034
all 6035
all 6036
imp 6037 89
imp 5145 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
= 1768 1737
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 1734 6051
imp 6052 89
imp 6053 1363
imp 1728 6054
all 6055
all 6056
imp 6057 89
imp 1724 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
all 6066
all 6067
spec 1760 5 2304
spec 6068 1 6069
spec 1758 410 6070
spec 6046 846 6071
* 827 1735
s 6073
+ 6074 1
= 6075 5132
imp 6076 89
all 6077
imp 6078 89
+ 5137 6073
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 5129 6088
imp 6089 89
imp 6090 89
imp 1344 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
s 2949
= 184 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 3204
all 6105
all 6106
* 1590 1768
s 6108
+ 6109 1
s 3594
* 6111 5
s 6112
= 6110 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 6108
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
imp 6107 6127
imp 6128 89
imp 6129 89
imp 1344 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
= 127 1337
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 1335 6143
imp 6144 89
= 547 2957
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 2956 6150
imp 6151 89
imp 5337 6152
imp 5126 6153
all 6154
all 6155
= 127 6080
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6079 6161
imp 6162 89
imp 6163 89
imp 6156 6164
imp 6165 89
imp 6166 89
imp 6145 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
spec 6136 5 2304
spec 6170 1 2304
= 287 5793
imp 6175 89
all 6176
imp 6177 89
+ 5798 51
= 142 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
= 252 1834
imp 6187 89
all 6188
imp 6189 89
= 252 3529
imp 6191 89
all 6192
imp 6193 89
* 51 142
s 6195
= 7 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 5
= 547 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 6209 5789
imp 6194 6210
spec 6024 0 2304
spec 6211 51 6212
spec 408 547 2304
mp 6190 6213 6214
mp 6186 6215 2304
mp 1344 2304 6216
= 5 1590
imp 6218 89
* 1367 547
s 6220
= 2046 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 2044
= 827 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
+ 1367 1
= 6235 3594
imp 6236 89
all 6237
imp 6238 89
= 1107 3673
imp 6240 89
all 6241
imp 6242 89
* 1106 827
s 6244
= 7 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 5
= 1590 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
* 1106 142
s 6259
= 7 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 5
= 547 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
imp 6258 6273
imp 6243 6274
* 1 1735
imp 1744 6021
imp 6104 6277
all 6278
spec 6279 6 2304
spec 6275 6276 6280
= 1107 6
imp 6282 89
all 6283
imp 6284 89
imp 2504 6285
spec 190 6 2304
spec 6286 1590 6287
mp 2124 6288 2304
mp 6239 6281 6289
= 696 1768
imp 6291 89
all 6292
imp 6293 89
* 410 827
s 6295
= 7 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 5
= 1590 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
= 2952 6245
imp 6310 89
all 6311
imp 6312 89
+ 6250 2950
= 1590 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6309 6321
imp 6294 6322
* 1367 1590
s 6324
= 3191 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 3189
= 1735 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 1744 6338
imp 3587 6339
all 6340
spec 6341 5 2304
spec 6323 1 6342
mp 2124 6343 2304
all 6279
s 3188
= 184 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 1778
all 6351
all 6352
= 696 3673
imp 6354 89
all 6355
imp 6356 89
imp 1670 6309
imp 6357 6358
imp 6353 6359
s 3482
= 184 6361
imp 6362 89
all 6363
imp 6364 89
* 183 1768
s 6366
= 7 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 5
= 2949 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
imp 6380 1744
imp 6365 6381
all 6382
all 6383
imp 6021 1744
imp 6104 6385
imp 6384 6386
all 6387
* 183 2949
s 6389
= 7 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 5
= 3188 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
imp 6403 1777
imp 1583 6404
all 6405
all 6406
imp 1599 1777
imp 1785 6408
imp 6407 6409
all 6410
all 6411
* 183 3188
s 6413
= 7 6414
imp 6415 89
all 6416
imp 6417 89
* 1 6414
+ 6419 5
= 3482 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6418 6425
imp 6426 89
= 2949 1592
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 1589 6432
imp 6433 89
imp 6427 6434
imp 1583 6435
all 6436
all 6437
= 1735 1689
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 1687 6443
imp 6444 89
imp 6445 6380
imp 1785 6446
imp 6438 6447
all 6448
all 6449
all 6450
* 183 3482
s 6452
= 7 6453
imp 6454 89
all 6455
imp 6456 89
* 1 6453
+ 6458 5
= 3653 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
imp 6466 1599
imp 1583 6467
all 6468
all 6469
imp 1792 6403
imp 1785 6471
imp 6470 6472
all 6473
all 6474
all 6475
all 6476
= 3728 1770
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 1767 6482
imp 6483 89
imp 6484 1599
imp 1583 6485
all 6486
all 6487
= 3482 1592
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 1589 6493
imp 6494 89
imp 1792 6495
imp 1785 6496
imp 6488 6497
all 6498
all 6499
all 6500
all 6501
all 6502
spec 1801 547 2304
spec 6503 142 6504
spec 6477 127 6505
spec 6451 17 6506
spec 6412 3529 6507
spec 6388 5 6508
spec 6360 1 6509
mp 6345 6510 2304
mp 5003 6511 2304
mp 1363 6512 2304
mp 6021 6344 6513
mp 6234 6290 6514
intro 6515
= 25 1735
imp 6517 89
all 6518
imp 6519 89
imp 718 2504
imp 136 6521
spec 225 5 2304
spec 6522 1590 6523
= 696 6
imp 6525 89
all 6526
imp 6527 89
imp 6528 136
spec 323 5 2304
spec 6529 1590 6530
mp 5003 6531 2304
mp 6520 6524 6532
mp 6219 6533 2304
mp 2124 6516 6534
mp 2058 2304 6535
intro 6536
* 17 2949
s 6538
+ 6539 1
s 6
* 6541 142
s 6542
= 6540 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 6538
= 547 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
subst 472 5 1590 2304 2590
s 3673
* 6558 142
s 6559
= 2952 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 2950
= 547 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
* 3594 127
s 6574
= 7 6575
imp 6576 89
all 6577
imp 6578 89
* 1 6575
+ 6580 5
= 142 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6579 6586
imp 6587 89
+ 3529 1
= 6589 6575
imp 6590 89
all 6591
imp 6592 89
+ 6580 1590
= 142 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
+ 3594 1
* 3673 142
s 6603
= 6602 6604
imp 6605 89
all 6606
imp 6607 89
* 1 6604
+ 6609 1735
= 547 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6608 6615
imp 6616 89
= 7 6604
imp 6618 89
all 6619
imp 6620 89
+ 6609 5
= 547 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
= 1590 1
imp 6629 6630
imp 6617 6631
* 6100 547
s 6633
= 184 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 827 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 7 6634
imp 6648 89
all 6649
imp 6650 89
+ 6639 5
= 827 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6651 6657
imp 6658 89
imp 6659 119
imp 6647 6660
all 6661
= 184 6296
imp 6663 89
all 6664
imp 6665 89
+ 6301 17
= 1590 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6666 6672
imp 6673 89
imp 6309 119
imp 6674 6675
all 6676
all 6677
= 1735 1542
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 1540 6683
imp 6684 89
= 1735 1663
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 1662 6690
imp 6691 89
imp 6692 119
imp 6685 6693
all 6694
all 6695
all 6696
spec 1676 127 2304
spec 6697 17 6698
spec 6678 1590 6699
spec 6662 827 6700
spec 6632 1 6701
* 3594 547
s 6703
= 6589 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 1590
= 827 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
= 6602 3594
imp 6718 89
all 6719
imp 6720 89
+ 3673 1
= 6722 3673
imp 6723 89
all 6724
imp 6725 89
* 3673 827
s 6727
= 7 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 5
= 1590 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
imp 6741 6629
imp 6726 6742
spec 6279 1590 2304
spec 6743 827 6744
spec 107 3529 2304
mp 6721 6745 6746
mp 6717 6747 2304
mp 6601 6702 6748
= 184 1505
imp 6750 89
all 6751
imp 6752 89
* 1 1505
+ 6754 17
= 547 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
subst 6762 5 1590 2304 2304
mp 6588 6749 6763
subst 6573 827 1 6764 2304
subst 6556 1590 5 6557 6765
mp 2058 2304 6766
intro 6767
mp 6219 6537 6768
intro 6769
dne 6770
intro 6771
intro 6772
gen 6773
gen 6774
mp 5006 2304 6775
mp 5996 6776 2304
intro 6777
mp 5999 6217 6778
intro 6779
mp 6002 6174 6780
intro 6781
mp 6172 6173 6782
intro 6783
intro 6784
mp 6025 2304 2304
intro 6786
intro 6787
mp 6027 2304 6788
intro 6789
dne 6790
mp 6025 6785 6791
intro 6792
mp 5996 2304 2304
intro 6794
intro 6795
mp 6027 2304 6796
intro 6797
dne 6798
mp 5996 6793 6799
intro 6800
mp 6028 6801 2304
mp 6138 2304 6802
intro 6803
gen 6804
mp 6030 2304 6805
intro 6806
dne 6807
mp 6099 2304 6808
intro 6809
gen 6810
mp 6033 6072 6811
intro 6812
dne 6813
intro 6814
mp 1724 2304 2304
intro 6816
intro 6817
mp 1823 2304 6818
intro 6819
dne 6820
mp 1724 6815 6821
intro 6822
mp 1821 2304 2304
intro 6824
intro 6825
mp 1823 2304 6826
intro 6827
dne 6828
mp 1821 6823 6829
intro 6830
mp 1824 2304 2304
intro 6832
intro 6833
mp 1826 2304 6834
intro 6835
dne 6836
mp 1824 6831 6837
intro 6838
mp 1826 2304 5741
intro 6840
dne 6841
mp 1344 6839 6842
intro 6843
mp 1827 6844 2304
mp 6008 2304 6845
intro 6846
gen 6847
mp 1829 2304 6848
intro 6849
dne 6850
mp 5981 2304 6851
intro 6852
gen 6853
mp 1832 2304 6854
intro 6855
dne 6856
intro 6857
gen 6858
gen 6859
gen 6860
mp 1876 5954 6861
intro 6862
* 410 1590
s 6864
= 7 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 5
= 1735 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
imp 6878 89
all 6879
imp 1777 89
all 6881
imp 6882 89
= 2949 1356
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 1354 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
all 6893
spec 1444 827 2304
spec 6894 547 6895
spec 6883 5 6896
= 184 6865
imp 6898 89
all 6899
imp 6900 89
+ 6870 17
= 1735 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
* 674 1735
s 6910
= 7 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 5
= 1768 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
* 674 827
s 6925
= 184 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 17
= 1590 6932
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
= 1590 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 119
imp 6939 6952
* 676 1590
s 6954
= 184 6955
imp 6956 89
all 6957
imp 6958 89
* 1 6955
+ 6960 17
= 1735 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6959 6966
imp 6967 89
= 7 6955
imp 6969 89
all 6970
imp 6971 89
+ 6960 5
= 1735 6973
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 6972 6978
imp 6979 89
imp 6980 119
imp 6968 6981
all 6982
* 410 1735
s 6984
= 184 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 17
= 1768 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
= 7 6985
imp 6999 89
all 7000
imp 7001 89
+ 6990 5
= 1768 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
imp 7010 119
imp 6998 7011
all 7012
all 7013
= 2949 1542
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 1540 7019
imp 7020 89
= 2949 1663
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 1662 7026
imp 7027 89
imp 7028 119
imp 7021 7029
all 7030
all 7031
all 7032
spec 1676 547 2304
spec 7033 142 7034
spec 7014 17 7035
spec 6983 1 7036
spec 6953 5 7037
= 675 547
imp 7039 89
all 7040
imp 7041 89
imp 6924 6951
imp 7042 7043
imp 1728 6381
all 7045
spec 7046 17 2304
spec 7044 1 7047
mp 2500 7048 2304
mp 6878 7049 2304
mp 5457 7038 7050
mp 5629 7051 2304
subst 6924 1 5 7052 2304
mp 6909 2304 7053
intro 7054
gen 7055
mp 6880 6897 7056
intro 7057
dne 7058
intro 7059
intro 7060
intro 7061
gen 7062
gen 7063
gen 7064
gen 7065
gen 7066
gen 7067
gen 7068
mp 1802 6863 7069
intro 7070
imp 1464 295
imp 256 7072
all 7073
+ 547 17
+ 7075 1
= 7076 5
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 89
imp 256 7084
imp 7085 89
imp 7086 89
all 7087
+ 827 127
+ 7089 1
= 7090 5
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 1414 7095
imp 7096 89
imp 7097 89
imp 256 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
spec 1424 128 2304
spec 7103 5 7104
imp 1777 1363
imp 1955 7106
all 7107
all 7108
imp 7109 89
imp 2025 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 1744 1696
imp 1728 7119
all 7120
all 7121
imp 7122 89
all 7123
= 8 547
imp 7125 89
all 7126
imp 7127 89
imp 7128 295
imp 256 7129
all 7130
= 4583 5
imp 7132 89
all 7133
imp 7134 89
imp 1777 1696
imp 1955 7136
all 7137
all 7138
imp 7139 89
all 7140
imp 7141 89
imp 7135 7142
imp 7131 7143
imp 256 7144
= 5495 5
imp 7146 89
all 7147
imp 7148 89
imp 6380 1696
imp 1583 7150
all 7151
all 7152
imp 7153 89
all 7154
imp 7155 89
imp 7149 7156
imp 1414 7157
imp 256 7158
all 7159
= 3188 1592
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 1589 7165
imp 7166 89
imp 7167 1696
imp 1583 7168
all 7169
all 7170
imp 7171 89
all 7172
imp 7173 89
imp 5508 7174
imp 1414 7175
imp 256 7176
all 7177
all 7178
spec 1709 142 2304
spec 7179 127 7180
spec 7160 17 7181
spec 7145 1 7182
mp 256 7183 2304
mp 7074 7184 2304
= 2528 7075
imp 7186 89
all 7187
imp 7188 89
= 4583 7089
imp 7190 89
all 7191
imp 7192 89
imp 7094 7135
imp 7193 7194
= 5495 17
imp 7196 89
all 7197
imp 7198 89
imp 123 7149
imp 7199 7200
all 7201
spec 140 142 2304
spec 7202 4647 7203
spec 7195 1 7204
= 4647 4647
spec 7187 5 2304
refl 4647
law 7208
mp 7206 7207 7209
intro 7210
mp 7189 7205 7211
mp 7080 7212 2304
mp 2536 7185 7213
= 2845 2129
imp 7215 89
all 7216
imp 7217 89
+ 2134 547
= 17 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7218 7224
imp 7225 89
imp 6380 1363
imp 2124 7227
all 7228
all 7229
imp 7230 89
imp 7226 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
* 676 127
s 7240
= 675 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 142
= 5 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
= 142 6014
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 6012 7259
imp 7260 89
= 127 6014
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 6012 7266
imp 7267 89
imp 7261 7268
imp 1955 7269
all 7270
all 7271
imp 7272 89
imp 7254 7273
imp 7274 89
imp 7275 89
all 7276
imp 7128 303
imp 256 7278
all 7279
= 8 827
imp 7281 89
all 7282
imp 7283 89
imp 7284 498
imp 256 7285
all 7286
* 1834 142
s 7288
= 184 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 17
= 5 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
= 547 1592
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 1589 7307
imp 7308 89
imp 7309 1606
imp 2124 7310
all 7311
all 7312
imp 7313 89
imp 7302 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 1411 7319
imp 7287 7320
imp 453 7321
imp 1411 621
imp 256 7323
all 7324
= 5 5622
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 5621 7330
imp 7331 89
= 827 1737
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 1734 7337
imp 7338 89
= 127 1737
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 1734 7344
imp 7345 89
imp 7339 7346
imp 1583 7347
all 7348
all 7349
imp 7350 89
imp 7332 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 1464 7356
imp 7325 7357
imp 760 7358
all 7359
spec 1622 1 2304
spec 1621 5 7361
spec 7360 127 7362
spec 7322 17 7363
mp 477 7364 2304
mp 7280 7365 2304
= 7090 17
imp 7367 89
all 7368
imp 7369 89
= 128 7089
imp 7371 89
all 7372
imp 7373 89
+ 1590 142
= 143 7375
imp 7376 89
all 7377
imp 7378 89
+ 7375 1
= 7380 5
imp 7381 89
all 7382
imp 7383 89
imp 7384 1681
imp 7379 7385
spec 2539 7075 2540
spec 7386 5 7387
+ 17 547
= 7389 7075
spec 7372 547 2304
spec 4595 547 4596
mp 7390 7391 7392
intro 7393
mp 7374 7388 7394
mp 7370 7395 2304
mp 132 7366 7396
= 3919 3531
imp 7398 89
all 7399
imp 7400 89
+ 3536 827
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 6403 1363
imp 3525 7410
all 7411
all 7412
imp 7413 89
imp 7409 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
spec 7420 1 2304
imp 1777 7268
imp 1955 7424
all 7425
all 7426
imp 7427 89
imp 7254 7428
imp 7429 89
spec 7234 17 2304
mp 7254 2304 2304
= 547 6302
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 6300 7437
imp 7438 89
= 142 6302
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 6300 7444
imp 7445 89
imp 7439 7446
imp 5503 7447
= 547 1737
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 1734 7453
imp 7454 89
imp 7339 7455
imp 3525 7456
all 7457
spec 7458 5 2304
spec 7448 1 7459
mp 1955 7460 2304
* 410 1768
s 7462
= 7 7463
imp 7464 89
all 7465
imp 7466 89
* 1 7463
+ 7468 5
= 2949 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
imp 7476 7439
imp 5503 7477
imp 6403 7339
imp 3525 7479
all 7480
spec 7481 5 2304
spec 7478 1 7482
mp 1955 7483 2304
mp 1777 7484 2304
mp 7261 7461 7485
intro 7486
intro 7487
gen 7488
gen 7489
mp 7427 7432 7490
intro 7491
mp 7430 7431 7492
intro 7493
mp 7236 7423 7494
intro 7495
intro 7496
mp 7272 2304 2304
intro 7498
intro 7499
mp 7274 2304 7500
intro 7501
dne 7502
mp 7272 7497 7503
intro 7504
intro 7432
intro 7506
mp 7274 2304 7507
intro 7508
dne 7509
mp 7254 7505 7510
intro 7511
mp 7275 7512 2304
mp 7422 2304 7513
intro 7514
gen 7515
mp 7277 7397 7516
intro 7517
dne 7518
mp 7239 2304 7519
intro 7520
gen 7521
mp 7124 7214 7522
intro 7523
dne 7524
intro 7525
mp 7080 2304 2304
intro 7527
intro 7528
mp 7082 2304 7529
intro 7530
dne 7531
mp 7080 7526 7532
intro 7533
mp 7074 2304 2304
intro 7535
intro 7536
mp 7082 2304 7537
intro 7538
dne 7539
mp 7074 7534 7540
intro 7541
mp 7083 2304 2304
intro 7543
intro 7544
mp 7085 2304 7545
intro 7546
dne 7547
mp 7083 7542 7548
intro 7549
mp 256 2304 2304
intro 7551
intro 7552
mp 7085 2304 7553
intro 7554
dne 7555
mp 256 7550 7556
intro 7557
mp 7086 7558 2304
mp 7118 2304 7559
intro 7560
gen 7561
mp 7088 7105 7562
intro 7563
dne 7564
gen 7565
gen 7566
gen 7567
gen 7568
mp 1761 7071 7569
intro 7570
imp 1744 7268
imp 764 7572
all 7573
all 7574
imp 7575 89
all 7576
imp 7577 89
imp 1411 7578
all 7579
= 25 17
imp 7581 89
all 7582
imp 7583 89
spec 7579 5 2304
spec 107 5 2304
mp 7584 7585 7586
intro 7587
= 184 674
imp 7589 89
all 7590
imp 7591 89
imp 7592 7572
all 7593
all 7594
imp 7595 89
all 7596
imp 7597 89
imp 432 7598
imp 7579 7599
all 7600
= 2 17
imp 7602 89
all 7603
imp 7604 89
imp 1348 1697
all 7606
all 7607
imp 7608 89
all 7609
imp 7610 89
imp 7605 7611
ind 7579
= 0 1356
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 1354 7618
imp 7619 89
imp 6021 7620
imp 1348 7621
all 7622
all 7623
spec 7609 0 2304
= 696 0
imp 7626 89
all 7627
imp 7628 89
imp 112 2504
imp 7629 7630
spec 2517 0 2518
spec 7631 5 7632
mp 1348 7633 2304
spec 112 5 2304
mp 7605 7634 7635
mp 2495 2496 7636
intro 7637
dne 7638
intro 7639
intro 7640
gen 7641
gen 7642
mp 7624 7625 7643
intro 7644
intro 7645
mp 7612 7613 7646
mp 1411 2304 2304
= 184 676
imp 7649 89
all 7650
imp 7651 89
imp 1777 1606
imp 7652 7653
all 7654
all 7655
imp 7656 89
all 7657
imp 7658 89
imp 6309 89
all 7660
imp 1744 89
all 7662
imp 7663 89
= 1768 1356
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 1354 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
all 7674
spec 1444 547 2304
spec 7675 142 7676
spec 7664 5 7677
imp 6380 7346
imp 1838 7679
all 7680
all 7681
imp 7682 89
all 7683
imp 7684 89
* 674 547
s 7686
= 184 7687
imp 7688 89
all 7689
imp 7690 89
* 1 7687
+ 7692 17
= 5 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7691 7698
imp 7699 89
imp 7455 7346
imp 1728 7701
all 7702
all 7703
imp 7704 89
imp 7700 7705
imp 7706 89
imp 7707 89
all 7708
= 252 547
imp 7710 89
all 7711
imp 7712 89
imp 7128 831
imp 256 7714
all 7715
* 676 827
s 7717
= 184 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 17
= 5 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 827 1770
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 1767 7736
imp 7737 89
= 127 1770
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 1767 7743
imp 7744 89
imp 7738 7745
imp 1955 7746
all 7747
all 7748
imp 7749 89
imp 7731 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7128 7755
imp 7716 7756
imp 7713 7757
= 252 827
imp 7759 89
all 7760
imp 7761 89
= 59 1590
imp 7763 89
all 7764
imp 7765 89
imp 1411 7766
imp 256 7767
all 7768
= 5 6902
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 6901 7774
imp 7775 89
= 1590 6373
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 6371 7781
imp 7782 89
= 127 6373
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 6371 7788
imp 7789 89
imp 7783 7790
imp 1583 7791
all 7792
all 7793
imp 7794 89
imp 7776 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7284 7800
imp 7769 7801
imp 7762 7802
all 7803
= 1735 1592
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 1589 7809
imp 7810 89
imp 7811 1606
imp 1583 7812
all 7813
all 7814
imp 7815 89
imp 1579 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 1411 7821
imp 1572 7822
imp 453 7823
all 7824
all 7825
spec 1622 5 2304
spec 7826 127 7827
spec 7804 17 7828
spec 7758 1 7829
mp 760 7830 2304
= 8 1590
imp 7832 89
all 7833
imp 7834 89
imp 7835 831
imp 256 7836
spec 7837 1 2304
mp 256 7838 2304
= 143 827
imp 7840 89
all 7841
imp 7842 89
= 25 547
imp 7844 89
all 7845
imp 7846 89
imp 2536 123
imp 7847 7848
spec 140 1 2304
spec 139 127 7850
spec 7849 547 7851
mp 1464 7852 2304
mp 7843 7853 2304
mp 7284 7839 7854
intro 7855
intro 7856
gen 7857
mp 1467 7831 7858
= 5495 142
imp 7860 89
all 7861
imp 7862 89
imp 5508 123
imp 6520 7864
spec 139 827 7850
spec 7865 127 7866
* 674 1590
s 7868
= 7 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 5
= 1735 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
= 8 1735
imp 7883 89
all 7884
imp 7885 89
imp 7882 7886
= 8 1768
imp 7888 89
all 7889
imp 7890 89
imp 1777 7891
all 7892
= 8 2949
imp 7894 89
all 7895
imp 7896 89
imp 6890 7897
all 7898
all 7899
spec 1627 827 2304
spec 7900 547 7901
spec 7893 17 7902
spec 7887 1 7903
mp 6309 7904 2304
mp 7835 7867 7905
mp 7863 7906 2304
mp 1464 7859 7907
imp 6403 7745
imp 4322 7909
all 7910
all 7911
imp 7912 89
all 7913
imp 7914 89
spec 7913 1 2304
= 5 547
imp 7917 89
= 696 1590
imp 7919 89
all 7920
imp 7921 89
= 827 7003
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7002 7927
imp 7928 89
= 142 7003
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7002 7934
imp 7935 89
imp 7929 7936
imp 7922 7937
= 547 6373
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 6371 7943
imp 7944 89
imp 7783 7945
imp 2124 7946
all 7947
spec 7948 5 2304
spec 7938 1 7949
mp 1728 7950 2304
* 410 2949
s 7952
= 7 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 5
= 3188 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 7929
imp 7922 7967
imp 6427 7783
imp 2124 7969
all 7970
spec 7971 5 2304
spec 7968 1 7972
mp 1728 7973 2304
mp 6380 7974 2304
mp 7455 7951 7975
intro 7976
= 25 827
imp 7978 89
all 7979
imp 7980 89
spec 6522 547 6523
spec 6529 547 6530
mp 1838 7983 2304
mp 7981 7982 7984
mp 7918 7985 2304
mp 1728 7977 7986
mp 7346 2304 7987
intro 7988
* 6 1735
s 7990
= 184 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 17
= 142 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
subst 472 5 547 2304 2590
* 1834 1768
s 8006
= 7 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 5
= 2949 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
* 3529 1735
s 8021
= 7 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 5
= 142 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
= 675 8007
imp 8036 89
all 8037
imp 8038 89
+ 8012 142
= 2949 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
* 3529 2949
s 8048
= 2845 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 547
= 3188 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
= 7 8049
imp 8063 89
all 8064
imp 8065 89
+ 8054 5
= 3188 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8066 8072
imp 8073 89
imp 8074 5179
imp 8062 8075
* 3594 3188
s 8077
= 184 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 17
= 3482 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
= 7 8078
imp 8092 89
all 8093
imp 8094 89
+ 8083 5
= 3482 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8095 8101
imp 8102 89
imp 8103 119
imp 8091 8104
all 8105
* 410 3482
s 8107
= 184 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 17
= 3653 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
= 7 8108
imp 8122 89
all 8123
imp 8124 89
+ 8113 5
= 3653 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
imp 8133 119
imp 8121 8134
all 8135
all 8136
= 3728 1542
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 1540 8142
imp 8143 89
= 3728 1663
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 1662 8149
imp 8150 89
imp 8151 119
imp 8144 8152
all 8153
all 8154
all 8155
spec 1676 1768 2304
spec 8156 1735 8157
spec 8137 547 8158
spec 8106 127 8159
spec 8076 1 8160
mp 8047 8161 2304
mp 8020 8162 2304
subst 8035 127 1 8163 2304
intro 8164
* 6 2949
s 8166
= 184 8167
imp 8168 89
all 8169
imp 8170 89
* 1 8167
+ 8172 17
= 3188 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8171 8178
imp 8179 89
= 1 827
refl 547
law 8182
subst 8181 547 5 8005 8183
subst 8180 5 547 8184 2304
mp 8020 8165 8185
subst 8004 547 5 8005 8186
mp 7346 2304 8187
intro 8188
mp 7918 7989 8189
intro 8190
dne 8191
intro 8192
intro 8193
gen 8194
gen 8195
mp 7682 7916 8196
intro 8197
intro 8198
mp 7704 2304 2304
intro 8200
intro 8201
mp 7706 2304 8202
intro 8203
dne 8204
mp 7704 8199 8205
intro 8206
mp 7700 2304 2304
intro 8208
intro 8209
mp 7706 2304 8210
intro 8211
dne 8212
mp 7700 8207 8213
intro 8214
mp 7707 8215 2304
mp 7915 2304 8216
intro 8217
gen 8218
mp 7709 7908 8219
intro 8220
dne 8221
mp 7685 2304 8222
intro 8223
gen 8224
mp 7661 7678 8225
intro 8226
dne 8227
mp 7659 2304 8228
intro 8229
gen 8230
mp 7577 7648 8231
intro 8232
dne 8233
intro 8234
= 25 183
imp 8236 89
all 8237
imp 8238 89
imp 201 123
imp 8239 8240
spec 139 208 7850
spec 8241 17 8242
spec 117 1 2304
mp 117 8243 8244
mp 432 8245 2304
mp 1411 8235 8246
intro 8247
intro 8248
gen 8249
mp 7601 7647 8250
mp 7580 7588 8251
intro 8252
intro 8253
intro 8254
gen 8255
gen 8256
gen 8257
gen 8258
mp 1710 7571 8259
intro 8260
+ 1550 5
= 8262 547
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 1662 8267
imp 8268 89
+ 1550 17
= 8270 547
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 1540 8275
imp 8276 89
= 696 7687
imp 8278 89
all 8279
imp 8280 89
* 7687 1
+ 8282 127
= 8283 827
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8281 8288
imp 8289 89
= 7 7687
imp 8291 89
all 8292
imp 8293 89
+ 8282 5
= 8295 827
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 717
imp 8290 8303
* 7718 1
+ 8305 17
= 8306 1590
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 7722 8311
imp 8312 89
= 7 7718
imp 8314 89
all 8315
imp 8316 89
+ 8305 5
= 8318 1590
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 119
imp 8313 8326
all 8327
= 1633 1735
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 1632 8333
imp 8334 89
= 416 1735
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 414 8340
imp 8341 89
imp 8342 119
imp 8335 8343
all 8344
all 8345
spec 1652 142 2304
spec 8346 1349 8347
spec 8328 5 8348
spec 8304 1 8349
+ 7692 5
= 827 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8294 8356
imp 8357 89
imp 8358 8302
* 1585 1
+ 8360 5
= 8361 1590
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 1589 8366
imp 8367 89
imp 1599 8368
all 8369
= 1735 1356
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 1354 8375
imp 8376 89
= 1427 1735
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 1354 8382
imp 8383 89
imp 8377 8384
all 8385
all 8386
spec 1657 142 2304
spec 8387 127 8388
spec 8370 17 8389
spec 8359 5 8390
mp 1549 8391 2304
mp 8277 8350 8392
spec 8359 1 8390
mp 1670 8394 2304
mp 8269 8393 8395
intro 8396
intro 8397
gen 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 1677 8261 8403
intro 8404
mp 1354 2304 2304
intro 8406
intro 8407
mp 1362 2304 8408
intro 8409
dne 8410
mp 1354 2304 8411
mp 1360 2304 2304
intro 8413
intro 8414
mp 1362 2304 8415
intro 8416
dne 8417
spec 8272 1 2304
* 1508 5
+ 8420 17
= 8421 1
= 1 547
refl 142
law 8424
subst 8423 142 1356 2304 8425
= 8421 42
= 1550 1541
spec 66 1350 2304
spec 8428 1 8429
refl 1427
law 8431
subst 8427 1426 1355 8430 8432
subst 8422 1356 142 8426 8433
mp 1428 8419 8434
intro 8435
mp 8274 2304 8436
intro 8437
gen 8438
mp 1359 8418 8439
intro 8440
dne 8441
mp 1431 8412 8442
intro 8443
intro 8444
gen 8445
gen 8446
gen 8447
gen 8448
mp 1658 8405 8449
intro 8450
imp 686 89
all 8452
+ 681 17
= 682 8454
+ 1 142
= 8456 4594
= 142 127
imp 8457 8458
= 4572 13
= 547 5
imp 8460 8461
all 8462
spec 46 127 2304
spec 8463 17 8464
spec 8459 681 8465
+ 5314 142
= 8467 1
= 827 1
* 676 1
+ 8470 127
+ 5314 127
= 8471 8472
imp 1411 717
imp 136 8474
spec 229 5 2304
spec 8475 1 8476
= 696 676
imp 8478 89
all 8479
imp 8480 89
= 675 1834
imp 8482 89
all 8483
imp 8484 89
+ 1975 127
= 8486 827
+ 8470 142
= 8488 827
imp 8489 219
imp 8487 8490
imp 8485 8491
= 2845 3529
imp 8493 89
all 8494
imp 8495 89
+ 2128 142
= 8497 1590
* 1834 1
+ 8499 547
= 8500 1590
imp 8501 219
imp 8498 8502
imp 8496 8503
all 8504
= 3919 3594
imp 8506 89
all 8507
imp 8508 89
+ 3530 547
= 8510 1735
* 3529 1
+ 8512 17
= 8513 1735
imp 8514 219
imp 8511 8515
imp 8509 8516
all 8517
all 8518
= 675 3673
imp 8520 89
all 8521
imp 8522 89
+ 3595 127
= 8524 1768
* 3594 1
+ 8526 17
= 8527 1768
imp 8528 219
imp 8525 8529
imp 8523 8530
all 8531
all 8532
all 8533
= 682 2949
= 685 2949
imp 8536 219
imp 8535 8537
imp 680 8538
all 8539
all 8540
all 8541
all 8542
spec 694 547 2304
spec 8543 142 8544
spec 8534 17 8545
spec 8519 127 8546
spec 8505 1 8547
spec 8492 5 8548
mp 8481 8549 2304
mp 686 8550 2304
mp 683 8551 2304
mp 123 8477 8552
= 2845 1834
imp 8554 89
all 8555
imp 8556 89
= 8467 827
= 8471 827
imp 8559 1411
imp 8558 8560
imp 8557 8561
= 3919 3529
imp 8563 89
all 8564
imp 8565 89
+ 2128 547
= 8567 1590
+ 8499 142
= 8569 1590
imp 8570 219
imp 8568 8571
imp 8566 8572
all 8573
= 6589 3594
imp 8575 89
all 8576
imp 8577 89
+ 3530 827
= 8579 1735
imp 8580 8515
imp 8578 8581
all 8582
all 8583
spec 8534 127 8545
spec 8584 17 8585
spec 8574 5 8586
spec 8562 1 8587
mp 680 8588 2304
mp 683 8589 2304
mp 686 8590 2304
mp 219 8553 8591
subst 472 5 1 8592 2590
subst 310 1 5 8593 2487
refl 8454
law 8595
subst 8473 5 1 8594 8596
= 1 8486
refl 685
law 8599
subst 8598 685 547 2304 8600
subst 8469 685 8454 8597 8601
subst 8468 547 8454 8602 2304
mp 8455 8466 8603
mp 5178 2304 8604
intro 8605
gen 8606
mp 8453 2304 8607
intro 8608
dne 8609
mp 37 2304 8610
intro 8611
gen 8612
mp 1636 2304 8613
intro 8614
dne 8615
intro 8616
mp 1644 2304 2304
intro 8618
intro 8619
mp 1646 2304 8620
intro 8621
dne 8622
mp 1644 8617 8623
intro 8624
mp 414 2304 2304
intro 8626
intro 8627
mp 1646 2304 8628
intro 8629
dne 8630
mp 414 8625 8631
intro 8632
mp 1647 8633 2304
intro 8634
mp 1637 2304 2304
intro 8636
intro 8637
mp 1639 2304 8638
intro 8639
dne 8640
mp 1637 8635 8641
intro 8642
mp 1632 2304 2304
intro 8644
intro 8645
mp 1639 2304 8646
intro 8647
dne 8648
mp 1632 8643 8649
intro 8650
mp 1640 8651 2304
intro 8652
intro 8653
gen 8654
gen 8655
gen 8656
gen 8657
mp 1653 8451 8658
intro 8659
+ 5 1355
= 8661 142
spec 7845 1355 2304
* 5 1508
+ 17 8664
= 8665 1
= 25 42
spec 15 5 2304
spec 8667 1355 8668
subst 8666 1356 142 8426 8669
mp 8662 8663 8670
intro 8671
mp 7847 2304 8672
intro 8673
gen 8674
mp 1359 8418 8675
intro 8676
dne 8677
intro 8678
gen 8679
gen 8680
gen 8681
gen 8682
mp 1628 8660 8683
intro 8684
* 6 547
s 8686
* 8687 1
* 7687 17
s 8689
= 8688 8690
imp 8691 89
all 8692
imp 8693 89
imp 345 8694
all 8695
imp 8696 89
all 8697
imp 219 621
imp 256 8699
all 8700
* 6 827
s 8702
* 8703 1
* 6296 17
s 8705
= 8704 8706
imp 8707 89
all 8708
imp 8709 89
imp 432 8710
all 8711
imp 8712 89
all 8713
imp 8714 89
imp 8701 8715
imp 760 8716
spec 1522 17 2304
spec 8717 5 8718
mp 453 8719 2304
mp 1572 8720 2304
+ 7692 127
= 5 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8281 8727
imp 8728 89
imp 1744 7346
imp 1728 8730
all 8731
all 8732
imp 8733 89
imp 8729 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
s 8420
* 1507 547
+ 8741 17
* 8740 8742
+ 547 8743
= 8744 1542
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 1540 8749
imp 8750 89
* 7718 127
s 8752
* 7717 1590
+ 8754 142
* 8753 8755
+ 1590 8756
= 8757 1592
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 1589 8762
imp 8763 89
imp 1599 8764
imp 1583 8765
all 8766
all 8767
imp 8768 89
imp 8751 8769
imp 8770 89
s 1426
* 1349 142
+ 8773 5
* 8772 8774
+ 142 8775
spec 8737 8776 2304
= 25 1507
imp 8778 89
all 8779
imp 8780 89
imp 136 6528
spec 190 5 2304
spec 8782 1349 8783
= 143 1507
imp 8785 89
all 8786
imp 8787 89
= 25 142
imp 8789 89
all 8790
imp 8791 89
= 128 547
imp 8793 89
all 8794
imp 8795 89
imp 2536 136
imp 8796 8797
all 2527
spec 140 5 2304
spec 8799 127 8800
spec 8798 1349 8801
mp 8792 8802 2304
+ 6195 1
= 8804 1507
imp 8805 89
all 8806
imp 8807 89
= 143 6195
imp 8809 89
all 8810
imp 8811 89
* 51 547
= 2528 8813
imp 8814 89
all 8815
imp 8816 89
+ 8813 1
= 8818 5
imp 8819 89
all 8820
imp 8821 89
imp 8822 2536
imp 8817 8823
= 4583 17
imp 8825 89
all 8826
imp 8827 89
imp 123 7135
imp 8828 8829
all 8830
spec 140 127 2304
spec 8831 5792 8832
spec 8824 1349 8833
= 127 5792
imp 5179 2536
spec 125 127 2304
spec 8836 5792 8837
= 1 6195
spec 56 127 2304
refl 5792
law 8841
subst 8839 5792 127 8840 8842
mp 8835 8838 8843
mp 8812 8834 8844
= 143 142
imp 8846 89
all 8847
imp 8848 89
= 252 410
imp 8850 89
all 8851
imp 8852 89
= 252 674
imp 8854 89
all 8855
imp 8856 89
= 8818 681
imp 8858 89
all 8859
imp 8860 89
imp 2536 8861
imp 8857 8862
= 252 676
imp 8864 89
all 8865
imp 8866 89
+ 5400 1
= 8868 1975
imp 8869 89
all 8870
imp 8871 89
imp 123 8872
imp 8867 8873
all 8874
= 8868 163
imp 8876 89
all 8877
imp 8878 89
imp 123 8879
imp 453 8880
all 8881
all 8882
spec 172 51 2304
spec 8883 183 8884
spec 8875 127 8885
spec 8863 127 8886
spec 408 17 2304
mp 8853 8887 8888
spec 107 127 2304
mp 8849 8889 8890
mp 8808 8845 8891
mp 8788 8803 8892
mp 8781 8784 8893
mp 1540 2304 8894
* 1 8774
+ 8896 142
* 8897 1350
+ 8898 5
= 8776 8899
spec 8746 8897 2304
s 1550
* 8902 8742
+ 547 8903
* 1 8742
+ 8905 547
* 8906 1508
+ 8907 17
= 8904 8908
s 8282
* 7686 827
+ 8911 5
* 8910 8912
+ 827 8913
* 1 8912
+ 8915 827
* 8916 7687
+ 8917 5
= 8914 8918
all 8919
s 8305
* 7717 17
+ 8922 5
* 8921 8923
+ 17 8924
* 1 8923
+ 8926 17
* 8927 7718
+ 8928 5
= 8925 8929
all 8930
all 8931
spec 1535 1349 2304
spec 8932 142 8933
spec 8920 5 8934
spec 8909 1 8935
mp 8900 8901 8936
intro 8937
mp 8748 8895 8938
intro 8939
mp 8751 2304 8940
= 8360 8756
imp 8942 89
all 8943
imp 8944 89
* 6865 1
= 8946 5
imp 8947 89
all 8948
imp 8949 89
+ 1735 5
= 8951 6902
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 6901 8956
imp 8957 89
imp 8950 8958
imp 6909 8959
+ 8911 127
* 8690 8961
= 184 6911
imp 8963 89
all 8964
imp 8965 89
+ 6916 17
= 1768 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
* 6911 1
= 8975 5
imp 8976 89
all 8977
imp 8978 89
+ 1768 5
= 8980 8967
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8966 8985
imp 8986 89
imp 8979 8987
imp 8974 8988
all 8989
= 184 7463
imp 8991 89
all 8992
imp 8993 89
+ 7468 17
= 2949 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8994 9000
imp 9001 89
* 7463 1
= 9003 5
imp 9004 89
all 9005
imp 9006 89
+ 2949 5
= 9008 8995
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 8994 9013
imp 9014 89
imp 9007 9015
imp 9002 9016
all 9017
all 9018
= 3188 1542
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 1540 9024
imp 9025 89
+ 3188 5
= 9027 1542
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 1540 9032
imp 9033 89
imp 1554 9034
imp 9026 9035
all 9036
all 9037
all 9038
spec 1568 827 2304
spec 9039 547 9040
spec 9019 5 9041
spec 8990 1 9042
spec 8960 8962 9043
mp 1599 9044 2304
= 8360 8753
imp 9046 89
all 9047
imp 9048 89
* 1834 1590
s 9050
* 9051 142
s 9052
= 8946 9053
imp 9054 89
all 9055
imp 9056 89
* 9053 5
= 8946 9058
imp 9059 89
all 9060
imp 9061 89
imp 9057 9062
= 8975 17
imp 9064 89
all 9065
imp 9066 89
= 8975 69
imp 9068 89
all 9069
imp 9070 89
imp 9067 9071
all 9072
spec 896 8687 2304
spec 9073 8690 9074
spec 9063 8961 9075
= 7 827
imp 9077 89
all 9078
imp 9079 89
* 6 1590
s 9081
* 9082 1
= 9083 9053
imp 9084 89
all 9085
imp 9086 89
imp 9080 9087
spec 9088 5 2304
mp 1583 9089 2304
mp 9049 9076 9090
mp 8945 9045 9091
intro 9092
intro 9093
gen 9094
gen 9095
mp 8768 8941 9096
intro 9097
mp 8771 8777 9098
intro 9099
mp 8739 2304 9100
intro 9101
gen 9102
mp 8698 8721 9103
intro 9104
dne 9105
intro 9106
intro 9107
intro 9108
gen 9109
gen 9110
gen 9111
gen 9112
mp 1623 8685 9113
intro 9114
mp 1540 2304 2304
intro 9116
intro 9117
mp 1548 2304 9118
intro 9119
dne 9120
mp 1540 2304 9121
mp 1546 2304 2304
intro 9123
intro 9124
mp 1548 2304 9125
intro 9126
dne 9127
+ 827 17
= 9129 8722
imp 9130 89
all 9131
imp 9132 89
= 8282 17
imp 9134 89
all 9135
+ 1590 127
+ 7723 142
= 9137 9138
imp 9139 89
all 9140
imp 9141 89
* 8 7687
+ 9143 127
= 9129 9144
spec 9140 8 2304
* 18 7718
+ 9147 142
= 4594 9148
* 5 7687
+ 9150 127
= 1 1590
refl 827
law 9153
subst 9152 827 9151 2304 9154
* 17 7718
+ 9156 142
+ 9157 1
= 9158 9148
* 7718 5
= 1 9160
refl 8282
law 9162
subst 9161 8282 17 2304 9163
subst 448 17 8282 9164 2690
+ 9157 9160
= 9166 1
* 142 547
* 1 9168
* 5 9168
+ 1364 127
+ 9170 9171
+ 5 9172
+ 4312 9173
+ 9169 9174
+ 1 9175
= 1 9148
= 9148 1
+ 9170 1364
+ 5 9179
+ 4312 9180
+ 9169 9181
+ 1 9182
+ 9183 127
* 547 827
* 5 9185
* 17 9185
+ 9187 5180
+ 17 9188
+ 1882 9189
+ 9186 9190
+ 5 9191
+ 9192 142
= 9193 1
+ 9182 127
+ 1 9195
+ 9191 142
+ 5 9197
= 9198 8
= 9197 1
+ 9181 127
+ 9169 9201
+ 9190 142
+ 9186 9203
+ 9186 1
= 9204 9205
= 9203 1
+ 9180 127
+ 4312 9208
+ 9189 142
+ 1882 9210
+ 1882 1
= 9211 9212
= 9210 1
+ 9179 127
+ 5 9215
+ 9188 142
+ 17 9217
= 9218 25
+ 9188 1
+ 5180 1
+ 9187 9221
= 9220 9222
* 827 1590
* 127 9224
+ 9225 5
+ 9226 1
+ 9225 8
= 9227 9228
all 9229
spec 23 9170 2304
spec 9230 1364 9231
spec 9223 127 9232
refl 9216
law 9234
subst 9219 9215 9172 9233 9235
+ 9189 1
+ 17 9220
= 9237 9238
+ 127 8
= 174 9240
all 9241
spec 23 5 2304
spec 9242 9179 9243
spec 9239 127 9244
subst 9214 9216 9173 9236 9245
refl 9209
law 9247
subst 9213 9208 9173 9246 9248
+ 9190 1
+ 1882 9237
= 9250 9251
* 17 1590
+ 9253 5
+ 9254 1
+ 9253 8
= 9255 9256
all 9257
spec 23 4312 2304
spec 9258 9180 9259
spec 9252 127 9260
subst 9207 9209 9174 9249 9261
refl 9202
law 9263
subst 9206 9201 9174 9262 9264
+ 9191 1
+ 9186 9250
= 9266 9267
* 17 9224
+ 9269 5
+ 9270 1
+ 9269 8
= 9271 9272
all 9273
spec 23 9169 2304
spec 9274 9181 9275
spec 9268 127 9276
subst 9200 9202 9175 9265 9277
refl 9196
law 9279
subst 9199 9195 9175 9278 9280
+ 9192 1
+ 5 9266
= 9282 9283
spec 23 1 2304
spec 22 9182 9285
spec 9284 127 9286
subst 9194 9196 9176 9281 9287
= 9148 8456
= 9147 1
+ 9168 547
+ 51 9291
* 13 9292
+ 5 17
+ 9185 827
+ 51 9295
* 9294 9296
= 9297 1
+ 9169 4312
+ 1 9299
+ 9300 9180
+ 9186 1882
+ 5 9302
+ 9303 9189
= 9304 1
+ 9299 9180
+ 1 9306
+ 9302 9189
+ 5 9308
= 9309 8
+ 9302 1
+ 9186 9212
= 9311 9312
spec 9274 4312 9275
spec 9313 9180 9314
refl 9307
law 9316
subst 9310 9306 9182 9315 9317
+ 9303 1
+ 5 9311
= 9319 9320
spec 22 9299 9285
spec 9321 9180 9322
subst 9305 9307 9183 9318 9323
* 1 9292
* 5 9292
+ 9325 9326
* 5 9296
* 17 9296
+ 9328 9329
= 9330 1
+ 9300 9326
+ 9303 9329
= 9333 9319
= 9329 1
* 5 51
* 5 9291
+ 9336 9337
* 17 51
* 17 9295
+ 9339 9340
= 9341 1
+ 5 9337
+ 17 9340
= 9344 25
+ 9185 1
* 17 9346
+ 9187 70
= 9347 9348
* 127 8
+ 163 272
= 9350 9351
all 9352
spec 74 5 2304
spec 9353 9168 9354
spec 9349 547 9355
refl 9343
law 9357
subst 9345 9337 9179 9356 9358
+ 1 9340
= 9341 9360
refl 9338
law 9362
subst 9361 9336 5 4269 9363
subst 9342 9343 9180 9359 9364
* 17 252
+ 9339 70
= 9366 9367
spec 9353 51 9354
spec 9368 9291 9369
subst 9335 9338 9180 9365 9370
refl 9332
law 9372
subst 9334 9326 9180 9371 9373
+ 1 9329
= 9330 9375
= 9328 1
* 1 9291
+ 52 9378
* 5 9295
+ 9336 9380
= 9381 1
+ 1 9378
+ 5 9380
= 9384 8
* 5 9346
+ 9186 59
= 9386 9387
spec 74 1 2304
spec 73 9168 9389
spec 9388 547 9390
refl 9383
law 9392
subst 9385 9378 9299 9391 9393
+ 1 9380
= 9381 9395
spec 53 1 2304
refl 9379
law 9398
subst 9396 52 1 9397 9399
subst 9382 9383 9300 9394 9400
* 5 252
+ 9336 59
= 9402 9403
spec 73 51 9389
spec 9404 9291 9405
subst 9377 9379 9300 9401 9406
refl 9327
law 9408
subst 9376 9325 9300 9407 9409
subst 9331 9332 9301 9374 9410
* 9294 1
+ 59 70
= 9412 9413
spec 80 1 2304
spec 79 5 9415
spec 9414 9292 9416
subst 9298 9327 9301 9411 9417
subst 9298 9301 9183 9324 9418
* 13 7687
* 9294 7718
= 9421 9412
= 7718 1
+ 9291 51
+ 9295 51
= 9425 1
+ 51 547
+ 9168 9427
+ 9185 252
+ 51 9346
= 9429 9430
+ 9224 8
+ 9224 1
+ 5 9433
= 9432 9434
all 9435
spec 34 9168 2304
spec 9436 51 9437
spec 9431 547 9438
+ 9168 4637
+ 827 51
+ 9185 9441
= 9442 9346
+ 1 827
= 4583 9444
spec 15 547 2304
spec 9445 51 9446
refl 9440
law 9448
subst 9443 4637 9427 9447 9449
+ 9295 1
+ 9185 4583
= 9451 9452
+ 9224 5
+ 9454 1
= 9455 9432
all 9456
spec 23 9168 2304
spec 9457 547 9458
spec 9453 51 9459
subst 9426 9440 9428 9450 9460
subst 9426 9428 9292 9439 9461
s 9291
= 1 9425
+ 9291 0
s 9465
+ 9295 0
s 9467
= 9468 208
add0 9291
law 9470
refl 9466
law 9472
subst 9469 9465 9291 9471 9473
addS 9291 0
law 9475
subst 9426 9466 9463 9474 9476
refl 9424
law 9478
subst 9464 9424 9463 9477 9479
= 7718 208
= 7717 1
* 4623 547
* 9427 827
= 9484 1
+ 547 9168
spec 9445 9168 9446
+ 8813 9168
* 51 827
+ 9489 9185
+ 1 9185
= 9490 9491
spec 56 547 2304
refl 9488
law 9494
subst 9492 8813 547 9493 9495
* 9427 1
+ 55 550
= 9497 9498
+ 51 5
* 9500 1
+ 55 59
= 9501 9502
all 9503
spec 80 51 2304
spec 9504 142 9505
spec 9499 547 9506
subst 9485 9488 9486 9496 9507
subst 9485 9486 9291 9487 9508
= 7717 4365
= 676 1
= 1 4637
= 4637 1
+ 142 0
s 9514
= 4181 208
add0 142
law 9517
refl 9515
law 9519
subst 9516 9514 142 9518 9520
addS 142 0
law 9522
subst 9513 9515 674 9521 9523
refl 4635
law 9525
subst 9512 4635 674 9524 9526
subst 9511 4635 4623 4640 9527
refl 7686
law 9529
subst 9510 674 4623 9528 9530
subst 9482 9483 9291 9509 9531
refl 7687
law 9533
subst 9481 7686 9291 9532 9534
subst 9423 9463 9424 9480 9535
subst 9423 9424 9292 9462 9536
refl 9420
law 9538
subst 9422 7687 9292 9537 9539
= 9147 7723
spec 8667 1 8668
refl 9143
law 9543
subst 9541 8 13 9542 9544
subst 9290 9420 9293 9540 9545
subst 9290 9293 9183 9419 9546
refl 9144
law 9548
subst 9289 9143 9183 9547 9549
subst 9178 9184 9176 9288 9550
subst 9177 9144 9176 9551 9549
+ 9173 9300
+ 5180 142
+ 9187 9554
+ 17 9555
+ 9556 9303
= 9557 1
+ 4312 9172
+ 9169 9559
+ 1 9560
+ 5 9561
+ 1882 9555
+ 9186 9563
+ 5 9564
+ 17 9565
= 9566 1
+ 5 9560
+ 1 9568
+ 17 9564
+ 5 9570
= 9571 8
= 9570 1
+ 5 9559
+ 9169 9574
+ 17 9563
+ 9186 9576
= 9577 9205
+ 17 9212
+ 1882 25
= 9579 9580
+ 5 128
= 9240 9582
all 9583
spec 34 5 2304
spec 9584 4312 9585
spec 9581 9172 9586
refl 9575
law 9588
subst 9578 9574 9174 9587 9589
+ 17 9205
+ 9186 25
= 9591 9592
spec 9584 9169 9585
spec 9593 9559 9594
subst 9573 9575 9175 9590 9595
refl 9569
law 9597
subst 9572 9568 9175 9596 9598
spec 9584 1 9585
spec 32 9560 9600
subst 9567 9569 9176 9599 9601
+ 9172 9300
+ 5 9603
+ 9555 9303
+ 17 9605
= 9606 25
= 9605 1
+ 4312 9171
+ 9169 9609
+ 1 9610
+ 9170 9611
+ 1882 9554
+ 9186 9613
+ 5 9614
+ 9187 9615
= 9616 1
+ 9170 9610
+ 1 9618
+ 9187 9614
+ 5 9620
= 9621 8
= 9620 1
+ 9170 9609
+ 9169 9624
+ 9187 9613
+ 9186 9626
= 9627 9205
+ 9187 9212
+ 9187 1
+ 1882 9630
= 9629 9631
+ 9225 1
+ 5 9633
= 9228 9634
all 9635
spec 34 9170 2304
spec 9636 4312 9637
spec 9632 9171 9638
refl 9625
law 9640
subst 9628 9624 9559 9639 9641
+ 9187 9205
+ 9186 9630
= 9643 9644
spec 9636 9169 9637
spec 9645 9609 9646
subst 9623 9625 9560 9642 9647
refl 9619
law 9649
subst 9622 9618 9560 9648 9650
+ 9187 8
+ 5 9630
= 9652 9653
spec 9636 1 9637
spec 9654 9610 9655
subst 9617 9619 9561 9651 9656
+ 9171 9300
+ 9170 9658
+ 9554 9303
+ 9187 9660
= 9661 9630
= 9660 1
+ 4312 127
+ 9169 9664
+ 1 9665
+ 1364 9666
+ 1882 142
+ 9186 9668
+ 5 9669
+ 5180 9670
= 9671 1
+ 1364 9665
+ 1 9673
+ 5180 9669
+ 5 9675
= 9676 8
= 9675 1
+ 1364 9664
+ 9169 9679
+ 5180 9668
+ 9186 9681
= 9682 9205
+ 5180 9212
+ 1882 9221
= 9684 9685
+ 3318 8
+ 3318 1
+ 5 9688
= 9687 9689
all 9690
spec 34 1364 2304
spec 9691 4312 9692
spec 9686 127 9693
refl 9680
law 9695
subst 9683 9679 9609 9694 9696
+ 5180 9205
+ 9186 9221
= 9698 9699
spec 9691 9169 9692
spec 9700 9664 9701
subst 9678 9680 9610 9697 9702
refl 9674
law 9704
subst 9677 9673 9610 9703 9705
+ 5180 8
+ 5 9221
= 9707 9708
spec 9691 1 9692
spec 9709 9665 9710
subst 9672 9674 9611 9706 9711
+ 127 9300
+ 1364 9713
+ 142 9303
+ 5180 9715
= 9716 9221
= 9715 1
+ 127 9299
+ 1 9719
+ 142 9302
+ 5 9721
= 9722 8
= 9721 1
+ 127 4312
+ 9169 9725
+ 142 1882
+ 9186 9727
= 9728 9205
= 143 8456
spec 15 127 2304
spec 9730 4312 9731
refl 9726
law 9733
subst 9729 9725 9664 9732 9734
+ 142 9205
+ 9186 143
= 9736 9737
+ 547 8
+ 5 2528
= 9739 9740
all 9741
spec 34 127 2304
spec 9742 9169 9743
spec 9738 4312 9744
subst 9724 9726 9665 9735 9745
refl 9720
law 9747
subst 9723 9719 9665 9746 9748
spec 9742 1 9743
spec 4630 9299 9750
subst 9718 9720 9666 9749 9751
refl 9714
law 9753
subst 9717 9713 9666 9752 9754
+ 9554 1
+ 5180 143
= 9756 9757
+ 3318 5
+ 9759 1
= 9760 9687
all 9761
spec 23 1364 2304
spec 9762 127 9763
spec 9758 9300 9764
subst 9663 9714 9667 9755 9765
subst 9663 9667 9611 9712 9766
refl 9659
law 9768
subst 9662 9658 9611 9767 9769
+ 9555 1
+ 9187 9756
= 9771 9772
spec 9230 9171 9231
spec 9773 9300 9774
subst 9608 9659 9612 9770 9775
subst 9608 9612 9561 9657 9776
refl 9604
law 9778
subst 9607 9603 9561 9777 9779
+ 9556 1
+ 17 9771
= 9781 9782
spec 9242 9172 9243
spec 9783 9300 9784
subst 9558 9604 9562 9780 9785
subst 9558 9562 9176 9602 9786
+ 9173 8282
+ 9556 9160
= 9789 9781
= 9160 1
* 9292 1
* 9296 5
= 9793 1
* 9291 1
+ 55 9795
* 9295 5
+ 1330 9797
= 9798 1
+ 1 9795
+ 5 9797
= 9801 8
= 9797 1
* 9168 1
+ 9804 550
* 9185 5
* 827 5
+ 9806 9807
= 9808 1
+ 9169 550
+ 9186 9807
= 9811 9205
* 827 1
= 9813 4365
spec 66 547 2304
spec 9814 1 9815
refl 9810
law 9817
subst 9812 550 4312 9816 9818
+ 1 9807
= 9808 9820
= 9806 1
* 142 4312
* 547 1882
= 9824 1
* 4499 547
* 1364 1
* 5 550
= 9827 9828
spec 85 142 2713
spec 9829 547 9830
* 583 547
* 548 827
= 9833 4365
= 550 4312
spec 66 142 2304
spec 9835 1 9836
refl 9832
law 9838
subst 9834 583 4499 9837 9839
= 1 9833
* 9807 1
* 827 59
= 9842 9843
all 9844
spec 86 142 2304
spec 9845 1 9846
spec 4512 547 9847
subst 9841 9832 9823 9848 9839
subst 9825 9832 9826 9840 9849
subst 9825 9826 9169 9831 9850
* 142 550
* 547 9807
= 9853 550
refl 9852
law 9855
subst 9854 550 4312 9816 9856
* 9185 1
* 547 9813
= 9858 9859
spec 9845 547 9846
spec 9860 1 9861
subst 9822 9852 9823 9857 9862
subst 9822 9823 9169 9851 9863
refl 9805
law 9865
subst 9821 9804 9169 9864 9866
subst 9809 9810 9299 9819 9867
* 9295 1
+ 9858 9813
= 9869 9870
* 9454 1
* 9224 1
+ 9873 59
= 9872 9874
all 9875
spec 80 9168 2304
spec 9876 547 9877
spec 9871 1 9878
subst 9803 9805 9299 9868 9879
refl 9800
law 9881
subst 9802 9795 9299 9880 9882
+ 1 9797
= 9798 9884
refl 9796
law 9886
subst 9885 55 1 3428 9887
subst 9799 9800 9300 9883 9888
* 9296 1
+ 55 9869
= 9890 9891
spec 9504 9291 9505
spec 9892 1 9893
subst 9794 9796 9300 9889 9894
= 9160 64
subst 9896 7687 9292 9537 9163
subst 9791 9792 9300 9895 9897
refl 9788
law 9899
subst 9790 8282 9300 9898 9900
+ 1 9160
= 9166 9902
= 9157 1
= 9157 8456
= 9156 1
= 9156 70
refl 9150
law 9908
subst 9907 7687 9292 9537 9909
subst 9906 9326 9180 9371 9910
refl 9151
law 9912
subst 9905 9150 9180 9911 9913
subst 9904 9208 9173 9246 9914
+ 9151 8282
refl 9916
law 9917
subst 9903 9151 9173 9915 9918
subst 9167 9788 9553 9901 9919
subst 9167 9553 9176 9787 9920
subst 9167 9176 9144 9552 9921
subst 9159 8282 17 9165 9922
subst 9149 9151 827 9155 9923
mp 9145 9146 9924
intro 9925
mp 9142 2304 9926
intro 9927
gen 9928
mp 9136 2304 9929
intro 9930
dne 9931
mp 9133 2304 9932
intro 9933
gen 9934
mp 1545 9128 9935
intro 9936
dne 9937
mp 1559 9122 9938
intro 9939
intro 9940
intro 9941
gen 9942
gen 9943
gen 9944
gen 9945
gen 9946
mp 1569 9115 9947
intro 9948
* 1711 702
+ 127 9950
= 9951 1
* 5 127
* 1 9953
* 1 851
* 17 2646
* 1 9956
+ 17 851
+ 5 9958
+ 9957 9959
+ 9955 9960
+ 9954 9961
+ 64 9962
* 5 702
+ 9964 127
* 9965 674
+ 9966 17
= 1 9967
= 9967 1
+ 9957 9958
+ 9955 9970
+ 9954 9971
+ 64 9972
+ 9973 5
* 5 846
* 5 3429
* 127 2656
* 5 9977
+ 127 3429
+ 9978 9979
+ 9976 9980
+ 9975 9981
+ 2700 9982
+ 9983 17
= 9984 1
+ 9972 5
+ 64 9986
+ 9982 17
+ 2700 9988
+ 2700 1
= 9989 9990
= 9988 1
+ 9971 5
+ 9954 9993
+ 9981 17
+ 9975 9995
+ 9975 1
= 9996 9997
= 9995 1
+ 9970 5
+ 9955 10000
+ 9980 17
+ 9976 10002
+ 9976 1
= 10003 10004
= 10002 1
+ 9958 5
+ 9957 10007
+ 9979 17
+ 9978 10009
+ 9978 1
= 10010 10011
= 10009 1
+ 5 851
+ 17 10014
+ 127 25
+ 17 128
= 10016 10017
spec 4631 5 4632
spec 10018 851 10019
+ 851 5
+ 17 10021
+ 3429 17
+ 127 10023
= 10024 128
+ 3429 1
+ 1 3429
= 10026 10027
spec 15 851 2304
spec 10028 5 10029
refl 10022
law 10031
subst 10025 10021 10014 10030 10032
+ 9979 1
+ 127 10026
= 10034 10035
spec 4650 851 4651
spec 10036 5 10037
subst 10013 10022 10015 10033 10038
subst 10013 10015 9959 10020 10039
refl 10008
law 10041
subst 10012 10007 9959 10040 10042
+ 9980 1
+ 9978 10034
= 10044 10045
* 142 3051
* 17 10047
+ 10048 5
+ 10049 1
+ 10048 8
= 10050 10051
all 10052
spec 23 9957 2304
spec 10053 9958 10054
spec 10046 5 10055
subst 10006 10008 9960 10043 10056
refl 10001
law 10058
subst 10005 10000 9960 10057 10059
+ 9981 1
+ 9976 10044
= 10061 10062
* 17 9168
+ 10064 5
+ 10065 1
+ 10064 8
= 10066 10067
all 10068
spec 23 9955 2304
spec 10069 9970 10070
spec 10063 5 10071
subst 9999 10001 9961 10060 10072
refl 9994
law 10074
subst 9998 9993 9961 10073 10075
+ 9982 1
+ 9975 10061
= 10077 10078
* 17 1842
+ 10080 5
+ 10081 1
+ 10080 8
= 10082 10083
all 10084
spec 23 9954 2304
spec 10085 9971 10086
spec 10079 5 10087
subst 9992 9994 9962 10076 10088
refl 9987
law 10090
subst 9991 9986 9962 10089 10091
+ 9983 1
+ 2700 10077
= 10093 10094
+ 10021 1
+ 851 8
= 10096 10097
all 10098
spec 23 64 2304
spec 10099 9972 10100
spec 10095 5 10101
subst 9985 9987 9963 10092 10102
= 9967 42
= 9966 1
+ 9955 17
+ 64 10106
* 10107 4566
+ 9976 127
+ 2700 10109
* 10110 4623
= 10111 1
+ 64 9954
+ 10113 9971
+ 2700 9975
+ 10115 1
+ 2700 9997
= 10116 10117
spec 10099 9954 10100
spec 10118 9971 10119
* 64 4566
* 10106 4566
+ 10121 10122
* 2700 4623
* 10109 4623
+ 10124 10125
= 10126 1
+ 10113 10122
+ 10115 10125
= 10129 10116
= 10125 1
+ 9955 9957
+ 10132 9958
+ 9976 9978
+ 10134 1
+ 9976 10011
= 10135 10136
spec 10069 9957 10070
spec 10137 9958 10138
* 9955 4566
* 17 4566
+ 10140 10141
* 9976 4623
* 127 4623
+ 10143 10144
= 10145 1
+ 10132 10141
+ 10134 10144
= 10148 10135
= 10144 1
+ 9339 851
* 127 51
+ 10152 3429
= 10153 10027
spec 53 17 2304
refl 10151
law 10156
subst 10154 9339 17 10155 10157
* 127 252
+ 10152 272
= 10159 10160
* 142 8
+ 581 583
= 10162 10163
all 10164
spec 74 17 2304
spec 10165 51 10166
spec 10161 127 10167
subst 10150 10151 9958 10158 10168
refl 10147
law 10170
subst 10149 10141 9958 10169 10171
+ 1 10144
= 10145 10173
= 10143 1
* 9955 51
* 9955 127
+ 10176 10177
* 9976 51
* 9976 142
+ 10179 10180
= 10181 1
+ 9955 10177
+ 9976 10180
= 10184 10004
= 10180 1
* 851 127
* 1 10187
* 3429 142
* 5 10189
= 10190 59
* 3429 1
* 127 583
= 10192 10193
all 4509
spec 86 17 2304
spec 10195 127 10196
spec 10194 127 10197
refl 10188
law 10199
subst 10191 10187 9956 10198 10200
* 9976 1
* 5 10192
= 10202 10203
spec 85 851 2713
spec 10204 127 10205
subst 10186 10188 9957 10201 10206
refl 10183
law 10208
subst 10185 10177 9957 10207 10209
+ 1 10180
= 10181 10211
spec 53 9955 2304
refl 10178
law 10214
subst 10212 10176 9955 10213 10215
subst 10182 10183 10132 10210 10216
* 9976 252
+ 10179 10202
= 10218 10219
* 10064 8
* 10064 5
* 10064 1
+ 10222 10223
= 10221 10224
all 10225
spec 74 9955 2304
spec 10226 51 10227
spec 10220 127 10228
subst 10175 10178 10132 10217 10229
refl 10142
law 10231
subst 10174 10140 10132 10230 10232
subst 10146 10147 10133 10172 10233
* 10109 1
+ 10202 272
= 10235 10236
* 10065 1
+ 10223 59
= 10238 10239
all 10240
spec 80 9955 2304
spec 10241 17 10242
spec 10237 4566 10243
subst 10131 10142 10133 10234 10244
subst 10131 10133 9971 10139 10245
refl 10128
law 10247
subst 10130 10122 9971 10246 10248
+ 1 10125
= 10126 10250
= 10124 1
* 64 51
* 64 127
+ 10253 10254
* 2700 51
* 2700 142
+ 10256 10257
= 10258 1
+ 64 10254
+ 2700 10257
= 10261 9990
spec 2712 127 2714
refl 10260
law 10264
subst 10262 10254 9954 10263 10265
+ 1 10257
= 10258 10267
spec 53 64 2304
refl 10255
law 10270
subst 10268 10253 64 10269 10271
subst 10259 10260 10113 10266 10272
* 2700 252
+ 10256 2710
= 10274 10275
* 851 8
* 851 5
* 851 1
+ 10278 10279
= 10277 10280
all 10281
spec 74 64 2304
spec 10282 51 10283
spec 10276 127 10284
subst 10252 10255 10113 10273 10285
refl 10123
law 10287
subst 10251 10121 10113 10286 10288
subst 10127 10128 10114 10249 10289
* 10110 1
+ 2710 10235
= 10291 10292
* 10021 1
+ 10279 59
= 10294 10295
all 10296
spec 80 64 2304
spec 10297 10106 10298
spec 10293 4566 10299
subst 10112 10123 10114 10290 10300
subst 10112 10114 9973 10120 10301
* 10107 410
* 10110 674
= 10304 10291
= 674 1
spec 9730 51 9731
= 1 4635
= 4635 1
= 9515 208
add0 127
law 10311
refl 4602
law 10313
subst 10310 4300 127 10312 10314
addS 127 0
law 10316
subst 10309 4602 410 10315 10317
refl 4598
law 10319
subst 10308 4598 410 10318 10320
subst 10306 4598 4566 10307 10321
refl 10303
law 10323
subst 10305 410 4566 10322 10324
* 1 674
= 9966 10326
= 9965 1
+ 64 9955
+ 10329 17
+ 2700 9976
+ 10331 1
+ 2700 10004
= 10332 10333
spec 10099 9955 10100
spec 10334 17 10335
= 9965 4594
= 9964 1
* 1 10014
* 5 25
+ 2700 59
= 10340 10341
spec 73 5 9389
spec 10342 851 10343
= 9964 59
= 702 1
= 702 42
spec 4500 17 4501
refl 1525
law 10349
subst 10347 646 851 10348 10350
subst 10346 10021 10014 10030 10351
refl 1528
law 10353
subst 10345 1525 10014 10352 10354
subst 10338 10339 10329 10344 10355
refl 1529
law 10357
subst 10337 1528 10329 10356 10358
subst 10328 10330 10107 10336 10359
refl 1530
law 10361
subst 10327 1529 10107 10360 10362
subst 10105 10303 10108 10325 10363
subst 10105 10108 9973 10302 10364
refl 1531
law 10366
subst 10104 1530 9973 10365 10367
subst 9969 9974 9963 10103 10368
subst 9968 1531 9963 10369 10367
+ 9957 10014
+ 9955 10371
+ 9954 10372
+ 64 10373
+ 17 10374
+ 17 3429
+ 9978 10376
+ 9976 10377
+ 9975 10378
+ 2700 10379
+ 127 10380
= 10381 1
+ 17 10373
+ 64 10383
+ 127 10379
+ 2700 10385
= 10386 9990
= 10385 1
+ 17 10372
+ 9954 10389
+ 127 10378
+ 9975 10391
= 10392 9997
= 10391 1
+ 17 10371
+ 9955 10395
+ 127 10377
+ 9976 10397
= 10398 10004
= 10397 1
+ 9957 10015
+ 127 10376
+ 9978 10402
= 10403 10011
refl 10401
law 10405
subst 10404 10015 9959 10020 10406
+ 127 10011
+ 9978 128
= 10408 10409
spec 4631 9957 4632
spec 10410 10014 10411
subst 10400 10401 9960 10407 10412
refl 10396
law 10414
subst 10399 10395 9960 10413 10415
+ 127 10004
+ 9976 128
= 10417 10418
spec 4631 9955 4632
spec 10419 10371 10420
subst 10394 10396 9961 10416 10421
refl 10390
law 10423
subst 10393 10389 9961 10422 10424
+ 127 9997
+ 9975 128
= 10426 10427
spec 4631 9954 4632
spec 10428 10372 10429
subst 10388 10390 9962 10425 10430
refl 10384
law 10432
subst 10387 10383 9962 10431 10433
+ 127 9990
+ 2700 128
= 10435 10436
spec 4631 64 4632
spec 10437 10373 10438
subst 10382 10384 9963 10434 10439
= 9951 128
= 9950 1
+ 1 2002
+ 51 10443
* 10444 10014
+ 5 4492
+ 51 10446
* 10447 10376
= 10448 1
+ 9954 10132
+ 64 10450
+ 10014 10451
+ 9975 10134
+ 2700 10453
+ 10376 10454
= 10455 1
+ 9957 851
+ 9955 10457
+ 9954 10458
+ 64 10459
+ 5 10460
+ 9978 3429
+ 9976 10462
+ 9975 10463
+ 2700 10464
+ 17 10465
= 10466 1
+ 5 10459
+ 64 10468
+ 17 10464
+ 2700 10470
= 10471 9990
= 10470 1
+ 5 10458
+ 9954 10474
+ 17 10463
+ 9975 10476
= 10477 9997
= 10476 1
+ 5 10457
+ 9955 10480
+ 17 10462
+ 9976 10482
= 10483 10004
+ 17 10011
+ 9978 25
= 10485 10486
spec 9584 9957 9585
spec 10487 851 10488
refl 10481
law 10490
subst 10484 10480 10371 10489 10491
+ 17 10004
+ 9976 25
= 10493 10494
spec 9584 9955 9585
spec 10495 10457 10496
subst 10479 10481 10372 10492 10497
refl 10475
law 10499
subst 10478 10474 10372 10498 10500
+ 17 9997
+ 9975 25
= 10502 10503
spec 9584 9954 9585
spec 10504 10458 10505
subst 10473 10475 10373 10501 10506
refl 10469
law 10508
subst 10472 10468 10373 10507 10509
+ 17 9990
+ 2700 25
= 10511 10512
spec 9584 64 9585
spec 10513 10459 10514
subst 10467 10469 10374 10510 10515
+ 851 10451
+ 5 10517
+ 3429 10454
+ 17 10519
= 10520 25
= 10519 1
+ 851 10450
+ 64 10523
+ 3429 10453
+ 2700 10525
= 10526 9990
= 10525 1
+ 851 10132
+ 9954 10529
+ 3429 10134
+ 9975 10531
= 10532 9997
= 10531 1
+ 851 9957
+ 9955 10535
+ 3429 9978
+ 9976 10537
= 10538 10004
spec 10028 9957 10029
refl 10536
law 10541
subst 10539 10535 10457 10540 10542
+ 3429 10004
+ 9976 10026
= 10544 10545
+ 9168 8
+ 9168 1
+ 5 10548
= 10547 10549
all 10550
spec 34 851 2304
spec 10551 9955 10552
spec 10546 9957 10553
subst 10534 10536 10458 10543 10554
refl 10530
law 10556
subst 10533 10529 10458 10555 10557
+ 3429 9997
+ 9975 10026
= 10559 10560
spec 10551 9954 10552
spec 10561 10132 10562
subst 10528 10530 10459 10558 10563
refl 10524
law 10565
subst 10527 10523 10459 10564 10566
+ 3429 9990
+ 2700 10026
= 10568 10569
spec 10551 64 10552
spec 10570 10450 10571
subst 10522 10524 10460 10567 10572
refl 10518
law 10574
subst 10521 10517 10460 10573 10575
+ 10376 1
+ 17 10026
= 10577 10578
spec 9242 851 9243
spec 10579 10451 10580
subst 10456 10518 10461 10576 10581
subst 10456 10461 10374 10516 10582
* 51 10014
* 10443 10014
+ 10584 10585
* 51 10376
* 10446 10376
+ 10587 10588
= 10589 1
+ 10014 10585
+ 10376 10588
= 10592 10577
= 10588 1
+ 9954 9957
+ 10329 10595
+ 9975 9978
+ 10331 10597
= 10598 1
+ 9955 10595
+ 64 10600
+ 9976 10597
+ 2700 10602
= 10603 9990
+ 9976 9997
+ 9975 10004
= 10605 10606
+ 10064 1
+ 5 10608
= 10067 10609
all 10610
spec 34 9955 2304
spec 10611 9954 10612
spec 10607 9957 10613
refl 10601
law 10615
subst 10604 10600 10450 10614 10616
spec 10334 10595 10335
subst 10599 10601 10451 10617 10618
* 2002 10014
+ 10339 10620
* 5 10376
* 4492 10376
+ 10622 10623
= 10624 1
+ 10329 10620
+ 10331 10623
= 10627 10332
= 10623 1
* 2002 5
* 2002 851
+ 10630 10631
* 4492 17
* 4492 3429
+ 10633 10634
= 10635 1
+ 9954 10631
+ 9975 10634
= 10638 9997
= 10634 1
* 127 851
* 1 10641
* 142 3429
* 5 10643
= 10644 59
= 10643 1
* 646 127
* 701 142
= 10648 4499
refl 10647
law 10650
subst 10649 646 851 10348 10651
= 1 10648
* 701 1
* 142 272
= 10654 10655
spec 4513 17 4514
spec 10656 127 10657
subst 10653 10647 10641 10658 10651
subst 10646 10647 10187 10652 10659
subst 10646 10187 9956 10198 10660
refl 10642
law 10662
subst 10645 10641 9956 10661 10663
spec 4495 851 4496
subst 10640 10642 9957 10664 10665
refl 10637
law 10667
subst 10639 10631 9957 10666 10668
+ 1 10634
= 10635 10670
= 10633 1
* 1 163
* 5 161
= 10674 59
spec 4500 5 4501
refl 10673
law 10677
subst 10675 163 9953 10676 10678
spec 4495 5 4496
subst 10672 10673 9954 10679 10680
refl 10632
law 10682
subst 10671 10630 9954 10681 10683
subst 10636 10637 10595 10669 10684
* 4492 25
+ 10633 4493
= 10686 10687
* 841 8
* 841 5
* 841 1
+ 10690 10691
= 10689 10692
all 10693
spec 74 2002 2304
spec 10694 5 10695
spec 10688 851 10696
subst 10629 10632 10595 10685 10697
refl 10626
law 10699
subst 10628 10620 10595 10698 10700
+ 1 10623
= 10624 10702
refl 10621
law 10704
subst 10703 10339 10329 10344 10705
subst 10625 10626 10596 10701 10706
* 10446 1
+ 59 4493
= 10708 10709
spec 79 2002 9415
spec 10710 10014 10711
subst 10594 10621 10596 10707 10712
subst 10594 10596 10451 10619 10713
refl 10591
law 10715
subst 10593 10585 10451 10714 10716
+ 1 10588
= 10589 10718
= 10587 1
* 51 851
+ 1330 10721
* 51 3429
+ 5400 10723
= 10724 1
+ 5 10721
+ 17 10723
= 10727 25
spec 56 851 2304
refl 10726
law 10730
subst 10728 10721 851 10729 10731
+ 1 10723
= 10724 10733
spec 56 5 2304
refl 10722
law 10736
subst 10734 1330 5 10735 10737
subst 10725 10726 10014 10732 10738
* 51 25
+ 5400 55
= 10740 10741
* 51 8
+ 1330 55
= 10743 10744
all 10745
spec 74 51 2304
spec 10746 5 10747
spec 10742 851 10748
subst 10720 10722 10014 10739 10749
refl 10586
law 10751
subst 10719 10584 10014 10750 10752
subst 10590 10591 10452 10717 10753
* 10447 1
+ 55 10708
= 10755 10756
spec 9504 10443 9505
spec 10757 10014 10758
subst 10449 10586 10452 10754 10759
subst 10449 10452 10374 10583 10760
* 10444 1525
* 10447 702
= 10763 10755
refl 10762
law 10765
subst 10764 1525 10014 10352 10766
* 1 702
= 9950 10768
= 1711 1
+ 10443 51
+ 10446 51
= 10772 1
+ 51 2002
+ 1 10774
+ 5 252
+ 51 8
= 10776 10777
spec 34 1 2304
spec 33 51 10779
spec 10778 2002 10780
+ 2002 51
+ 1 10782
+ 4492 51
+ 5 10784
= 10785 8
+ 4492 1
+ 1 4492
= 10787 10788
spec 15 2002 2304
spec 10789 51 10790
refl 10783
law 10792
subst 10786 10782 10774 10791 10793
+ 10446 1
+ 5 10787
= 10795 10796
spec 22 2002 9285
spec 10797 51 10798
subst 10773 10783 10775 10794 10799
subst 10773 10775 10444 10781 10800
s 10443
= 1 10772
+ 10443 0
s 10804
+ 10446 0
s 10806
= 10807 208
add0 10443
law 10809
refl 10805
law 10811
subst 10808 10804 10443 10810 10812
addS 10443 0
law 10814
subst 10773 10805 10802 10813 10815
refl 10771
law 10817
subst 10803 10771 10802 10816 10818
= 1711 208
= 681 1
* 4566 1
* 4623 5
= 10823 1
+ 55 272
+ 1330 581
= 10826 1
+ 1 272
+ 5 581
= 10829 8
refl 10828
law 10831
subst 10830 272 2002 4502 10832
+ 1 581
= 10826 10834
refl 10825
law 10836
subst 10835 55 1 3428 10837
subst 10827 10828 10443 10833 10838
* 4623 1
+ 55 583
= 10840 10841
spec 9504 127 9505
spec 10842 1 10843
subst 10824 10825 10443 10839 10844
= 681 64
refl 415
law 10847
subst 10846 410 4566 10322 10848
subst 10821 10822 10443 10845 10849
refl 1524
law 10851
subst 10820 415 10443 10850 10852
subst 10770 10802 10771 10819 10853
subst 10770 10771 10444 10801 10854
refl 1526
law 10856
subst 10769 1524 10444 10855 10857
subst 10442 10762 10445 10767 10858
subst 10442 10445 10374 10761 10859
refl 1527
law 10861
subst 10441 1526 10374 10860 10862
subst 9952 10375 9963 10440 10863
subst 9952 9963 1531 10370 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 1536 9949 10869
intro 10870
imp 432 8694
all 10872
imp 10873 89
all 10874
imp 10875 89
imp 219 10876
all 10877
spec 10877 1 2304
spec 107 1 2304
mp 107 10879 10880
intro 10881
imp 414 8694
all 10883
imp 10884 89
all 10885
imp 10886 89
imp 299 10887
imp 10877 10888
all 10889
= 7 0
imp 10891 89
all 10892
imp 10893 89
imp 10894 1514
all 10895
imp 10896 89
all 10897
imp 10898 89
imp 112 10899
ind 10877
* 6 127
s 10902
* 10903 1
* 1350 0
s 10905
= 10904 10906
imp 10907 89
all 10908
imp 10909 89
imp 10894 10910
all 10911
spec 10897 0 2304
spec 196 1 2304
imp 112 201
imp 1348 10915
= 696 17
imp 10917 89
all 10918
imp 10919 89
imp 123 2504
imp 10920 10921
all 10922
spec 140 208 2304
spec 10923 0 10924
spec 10916 1 10925
mp 10894 10926 2304
mp 112 10927 3261
mp 195 10914 10928
intro 10929
dne 10930
intro 10931
gen 10932
mp 10912 10913 10933
intro 10934
intro 10935
mp 10900 10901 10936
spec 8241 5 8242
mp 117 10938 8244
mp 299 10939 2304
mp 219 2304 10940
= 7 674
imp 10942 89
all 10943
imp 10944 89
* 7718 17
s 10946
= 8704 10947
imp 10948 89
all 10949
imp 10950 89
imp 10945 10951
all 10952
imp 10953 89
all 10954
imp 10955 89
* 1472 5
= 10957 8910
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
= 128 127
imp 10964 89
all 10965
imp 10966 89
* 1585 5
= 10968 8921
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 345 10975
imp 8849 10976
imp 7716 10977
imp 7713 10978
imp 7284 7766
imp 256 10980
all 10981
* 1730 5
s 8946
= 10983 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 299 10991
imp 7847 10992
imp 10982 10993
imp 7762 10994
all 10995
= 252 1590
imp 10997 89
all 10998
imp 10999 89
= 59 1735
imp 11001 89
all 11002
imp 11003 89
imp 1464 11004
imp 256 11005
all 11006
* 1763 5
* 6985 1
s 11009
= 11008 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 299 11017
imp 794 11018
imp 11007 11019
imp 11000 11020
all 11021
all 11022
spec 1488 127 2304
spec 11023 17 11024
spec 10996 17 11025
spec 10979 5 11026
mp 760 11027 2304
mp 1467 11028 2304
spec 107 17 2304
mp 10967 11029 11030
mp 1785 11031 2304
= 7 676
imp 11033 89
all 11034
imp 11035 89
* 9051 17
s 11037
= 9083 11038
imp 11039 89
all 11040
imp 11041 89
imp 11036 11042
all 11043
imp 11044 89
all 11045
imp 11046 89
= 7 1834
imp 11048 89
all 11049
imp 11050 89
* 7991 1
* 8022 17
s 11053
= 11052 11054
imp 11055 89
all 11056
imp 11057 89
imp 11051 11058
all 11059
imp 11060 89
all 11061
imp 11062 89
* 142 11038
+ 11064 17
* 9051 11065
s 11066
= 9083 11067
imp 11068 89
all 11069
imp 11070 89
imp 11036 11071
all 11072
* 17 8910
+ 11074 1
spec 11061 11075 2304
* 1763 1
= 11077 5
imp 11078 89
all 11079
imp 11080 89
s 9160
* 8753 11082
* 127 11082
+ 11084 5
* 7718 11085
s 11086
= 1 11067
* 9051 1
s 11089
* 142 11090
+ 11091 1
* 9051 11092
s 11093
* 9053 11090
= 11094 11095
* 8022 1
s 11097
* 5 11098
+ 11099 1
* 8022 11100
s 11101
* 8022 5
s 11103
* 11104 11098
= 11102 11105
all 11106
spec 1499 7718 2304
spec 11107 127 11108
spec 11096 5 11109
refl 11087
law 11111
subst 11088 11087 11083 11110 11112
imp 2375 89
* 9053 11038
= 9083 11115
imp 11116 89
all 11117
imp 11118 89
* 8022 547
s 11120
= 11077 11121
imp 11122 89
all 11123
imp 11124 89
* 11121 5
= 11077 11126
imp 11127 89
all 11128
imp 11129 89
imp 11125 11130
= 9003 17
imp 11132 89
all 11133
imp 11134 89
= 9003 69
imp 11136 89
all 11137
imp 11138 89
imp 11135 11139
all 11140
* 208 827
s 11142
spec 896 11143 2304
spec 11141 8753 11144
spec 11131 11082 11145
= 11052 11121
imp 11147 89
all 11148
imp 11149 89
imp 9080 11150
spec 11151 1 2304
spec 225 1 2304
spec 224 142 11153
spec 323 1 2304
spec 322 142 11155
mp 11036 11156 2304
mp 7128 11154 11157
mp 11114 11158 2304
mp 710 11152 11159
mp 9087 11146 11160
mp 11119 2304 11161
intro 11162
* 8022 127
s 11164
* 11121 11165
= 11052 11166
imp 11167 89
all 11168
imp 11169 89
subst 310 1 142 2304 2487
* 1834 1735
s 11172
* 11173 1
= 11174 5
imp 11175 89
all 11176
imp 11177 89
* 11082 8753
= 1 11115
* 9053 1
* 1 9053
= 11181 11182
spec 66 8753 2304
spec 11183 11082 11184
refl 11083
law 11186
subst 11180 11083 11179 11185 11187
* 6955 1
= 11189 11038
imp 11190 89
all 11191
imp 11192 89
= 11174 11165
imp 11194 89
all 11195
imp 11196 89
* 11165 5
= 11174 11198
imp 11199 89
all 11200
imp 11201 89
imp 11197 11202
* 3529 1768
s 11204
* 11205 1
= 11206 17
imp 11207 89
all 11208
imp 11209 89
= 11206 69
imp 11211 89
all 11212
imp 11213 89
imp 11210 11214
all 11215
spec 896 6926 2304
spec 11216 11082 11217
spec 11203 8753 11218
* 6926 17
= 11220 11082
spec 11191 17 2304
mp 11221 11222 2304
intro 11223
mp 11193 11219 11224
subst 11178 11179 11083 11188 11225
subst 11170 142 1 11171 11226
mp 11119 2304 11227
intro 11228
mp 11114 11163 11229
intro 11230
dne 11231
subst 11081 11083 11087 11113 11232
intro 11233
gen 11234
mp 11073 11076 11235
intro 11236
mp 11063 2304 11237
intro 11238
gen 11239
mp 10960 2304 11240
intro 11241
dne 11242
mp 11047 2304 11243
intro 11244
gen 11245
mp 10963 11032 11246
intro 11247
dne 11248
mp 10956 2304 11249
intro 11250
gen 11251
mp 10875 10941 11252
intro 11253
dne 11254
intro 11255
intro 11256
gen 11257
mp 10890 10937 11258
mp 10878 10882 11259
intro 11260
intro 11261
gen 11262
gen 11263
mp 1523 10871 11264
intro 11265
s 163
* 17 11267
+ 11268 5
* 127 11269
s 11270
= 11271 1
* 5 1167
* 1 11273
+ 2417 2700
+ 11274 11275
+ 51 11276
s 646
* 11278 11267
= 1 11279
= 11279 1
+ 51 2700
+ 51 2417
* 11282 11283
+ 51 851
+ 51 9953
* 11285 11286
= 11287 1
+ 11274 2700
+ 11283 11289
* 5 9956
+ 11291 851
+ 11286 11292
= 11293 1
+ 2417 11289
+ 51 11295
+ 9953 11292
+ 51 11297
= 11298 252
+ 11291 1
+ 9953 11300
+ 9953 1
+ 11291 11302
= 11301 11303
+ 846 8
+ 846 1
+ 5 11306
= 11305 11307
all 11308
spec 34 2417 2304
spec 11309 11274 11310
spec 11304 2700 11311
refl 11296
law 11313
subst 11299 11295 11276 11312 11314
+ 11286 1
+ 51 11302
= 11316 11317
+ 9500 1
= 11319 10777
all 11320
spec 23 51 2304
spec 11321 2417 11322
spec 11318 11289 11323
subst 11294 11296 11277 11315 11324
* 51 11283
* 2700 11283
+ 11326 11327
* 51 11286
* 851 11286
+ 11329 11330
= 11331 1
+ 11283 11327
+ 11286 11330
= 11334 11316
= 11330 1
+ 2700 11274
+ 851 1
+ 1 851
= 11338 11339
spec 15 2700 2304
spec 11340 11274 11341
* 2700 2417
+ 10256 11343
* 851 51
* 851 9953
+ 11345 11346
= 11347 1
+ 2700 11343
+ 851 11346
= 11350 11338
= 11346 1
* 1 1167
* 5 11353
* 5 2646
* 17 11355
= 11356 1
* 64 1167
spec 2712 1167 2714
* 59 1167
* 69 2646
* 1 2646
= 11361 11362
refl 11360
law 11364
subst 11363 59 64 2420 11365
= 1 11361
spec 84 1167 2728
subst 11367 11360 11354 11368 11365
subst 11357 11360 11358 11366 11369
subst 11357 11358 11274 11359 11370
* 17 2417
* 5 11372
* 127 9953
* 17 11374
= 11375 70
= 11374 1
* 2417 17
* 9953 1
* 5 272
= 11379 11380
spec 85 17 2713
spec 11381 17 11382
* 70 17
* 163 127
= 11385 2002
= 272 2002
spec 66 17 2304
spec 11387 1 11388
refl 11384
law 11390
subst 11386 70 2417 11389 11391
= 1 11385
spec 10195 1 10196
spec 2725 17 11394
subst 11393 11384 11372 11395 11391
subst 11377 11384 11378 11392 11396
subst 11377 11378 11353 11383 11397
refl 11373
law 11399
subst 11376 11372 11353 11398 11400
* 17 272
= 10279 11402
spec 2726 17 2727
spec 11403 2417 11404
subst 11352 11373 11354 11401 11405
subst 11352 11354 11274 11371 11406
refl 11349
law 11408
subst 11351 11343 11274 11407 11409
+ 1 11346
= 11347 11411
spec 53 2700 2304
refl 11344
law 11414
subst 11412 10256 2700 11413 11415
subst 11348 11349 11337 11410 11416
* 851 252
+ 11345 10279
= 11418 11419
* 3429 8
* 3429 5
+ 11422 10192
= 11421 11423
all 11424
spec 74 2700 2304
spec 11425 51 11426
spec 11420 2417 11427
subst 11336 11344 11337 11417 11428
subst 11336 11337 11289 11342 11429
refl 11333
law 11431
subst 11335 11327 11289 11430 11432
+ 1 11330
= 11331 11434
= 11329 1
* 51 2417
+ 1066 11437
* 51 9953
+ 1066 11439
= 11440 1
+ 51 11437
+ 51 11439
= 11443 252
spec 56 2417 2304
refl 11442
law 11446
subst 11444 11437 2417 11445 11447
+ 1 11439
= 11440 11449
spec 56 51 2304
refl 11438
law 11452
subst 11450 1066 51 11451 11453
subst 11441 11442 11283 11448 11454
* 51 252
+ 1066 55
= 11456 11457
spec 10746 51 10747
spec 11458 2417 11459
subst 11436 11438 11283 11455 11460
refl 11328
law 11462
subst 11435 11326 11283 11461 11463
subst 11332 11333 11290 11433 11464
* 11285 1
+ 55 10279
= 11466 11467
spec 9504 2700 9505
spec 11468 11283 11469
subst 11288 11328 11290 11465 11470
subst 11288 11290 11277 11325 11471
* 11282 1490
* 11285 11267
= 11474 11466
= 11267 1
+ 2417 51
+ 1 9953
= 11302 11478
spec 15 2417 2304
spec 11479 51 11480
s 2417
+ 9953 51
= 1 11483
= 11483 1
+ 2417 0
s 11486
+ 9953 0
s 11488
= 11489 208
add0 2417
law 11491
refl 11487
law 11493
subst 11490 11486 2417 11492 11494
addS 2417 0
law 11496
subst 11485 11487 11482 11495 11497
refl 11477
law 11499
subst 11484 11477 11482 11498 11500
= 11267 208
refl 1490
law 11503
subst 11502 70 2417 11389 11504
subst 11476 11482 11477 11501 11505
subst 11476 11477 11283 11481 11506
refl 11473
law 11508
subst 11475 1490 11283 11507 11509
* 1 11267
= 11279 11511
= 11278 1
+ 2700 51
spec 11340 51 11341
s 2700
+ 851 51
= 1 11517
= 11517 1
+ 2700 0
s 11520
+ 851 0
s 11522
= 11523 208
add0 2700
law 11525
refl 11521
law 11527
subst 11524 11520 2700 11526 11528
addS 2700 0
law 11530
subst 11519 11521 11516 11529 11531
refl 11514
law 11533
subst 11518 11514 11516 11532 11534
= 11278 208
spec 11387 5 11388
refl 1495
law 11538
subst 11536 69 2700 11537 11539
subst 11513 11516 11514 11535 11540
subst 11513 11514 11282 11515 11541
refl 1496
law 11543
subst 11512 1495 11282 11542 11544
subst 11281 11473 11284 11510 11545
subst 11281 11284 11277 11472 11546
subst 11280 1496 11277 11547 11544
+ 11276 51
+ 9953 851
+ 11291 11550
+ 11551 51
= 11552 1
+ 51 11275
+ 11274 11554
+ 11291 252
+ 51 11300
= 11556 11557
* 17 9977
+ 11559 8
+ 11559 1
+ 5 11561
= 11560 11562
all 11563
spec 34 11274 2304
spec 11564 51 11565
spec 11558 11275 11566
+ 11275 51
+ 11274 11568
+ 11550 51
+ 11291 11570
= 11571 11300
= 11570 1
+ 2417 11282
+ 9953 252
= 11575 11317
spec 11309 51 11310
spec 11576 2700 11577
+ 2417 11514
+ 9953 11517
= 11580 11302
refl 11579
law 11582
subst 11581 11514 11282 11515 11583
+ 11550 1
+ 9953 11338
= 11585 11586
+ 846 5
+ 11588 1
= 11589 11305
all 11590
spec 23 2417 2304
spec 11591 2700 11592
spec 11587 51 11593
subst 11573 11579 11574 11584 11594
subst 11573 11574 11554 11578 11595
refl 11569
law 11597
subst 11572 11568 11554 11596 11598
+ 11551 1
+ 11291 11585
= 11600 11601
+ 11559 5
+ 11603 1
= 11604 11560
all 11605
spec 23 11274 2304
spec 11606 11275 11607
spec 11602 51 11608
subst 11553 11569 11555 11599 11609
subst 11553 11555 11277 11567 11610
s 11276
= 1 11552
+ 11276 0
s 11614
+ 11551 0
s 11616
= 11617 208
add0 11276
law 11619
refl 11615
law 11621
subst 11618 11614 11276 11620 11622
addS 11276 0
law 11624
subst 11553 11615 11612 11623 11625
refl 11549
law 11627
subst 11613 11549 11612 11626 11628
= 11271 208
= 11270 1
+ 2759 5
+ 1 11632
* 17 11633
* 5 851
+ 11635 17
+ 5 11636
* 127 11637
= 11638 1
* 17 11632
+ 70 11640
* 127 11636
+ 163 11642
= 11643 1
+ 2417 11640
+ 9953 11642
= 11646 11302
= 11642 1
* 17 2759
+ 11649 69
* 127 11635
+ 11651 646
= 11652 1
+ 11274 69
+ 11291 646
= 11655 11300
refl 11654
law 11657
subst 11656 69 2700 11537 11658
+ 1 646
= 11652 11660
= 11651 1
* 1 2705
* 5 10641
= 11664 59
= 10641 1
* 2700 17
spec 11403 17 11404
= 10647 2002
refl 2717
law 11670
subst 11669 69 2700 11537 11671
= 1 10647
* 127 70
= 804 11674
spec 10195 5 10196
spec 11675 17 11676
subst 11673 2717 2705 11677 11671
subst 11666 2717 11667 11672 11678
subst 11666 11667 11273 11668 11679
refl 11663
law 11681
subst 11665 2705 11273 11680 11682
* 2417 2700
spec 11381 2700 11382
* 70 2700
* 163 851
= 11687 9955
refl 11686
law 11689
subst 11688 70 2417 11389 11690
= 1 11687
spec 2725 2700 11394
subst 11692 11686 11649 11693 11690
subst 11662 11686 11684 11691 11694
subst 11662 11684 11663 11685 11695
subst 11662 11663 11274 11683 11696
refl 11650
law 11698
subst 11661 11649 11274 11697 11699
subst 11653 11654 11289 11659 11700
+ 11635 1
* 127 11702
+ 11651 272
= 11703 11704
spec 10165 2759 10166
spec 11705 5 11706
subst 11648 11650 11289 11701 11707
refl 11645
law 11709
subst 11647 11640 11289 11708 11710
+ 1 11642
= 11643 11712
refl 11641
law 11714
subst 11713 70 2417 11389 11715
subst 11644 11645 11295 11711 11716
spec 10165 1 10166
spec 9352 11632 11718
subst 11639 11641 11295 11717 11719
subst 11639 11295 11276 11312 11720
= 11270 272
= 11269 1
+ 11632 1
+ 11636 5
= 11725 1
+ 2759 13
+ 11635 8
+ 5 11702
= 11728 11729
* 17 3429
+ 11731 8
+ 11731 1
+ 5 11733
= 11732 11734
all 11735
spec 34 2759 2304
spec 11736 1 11737
spec 11730 5 11738
+ 2759 8
+ 11635 18
= 11741 11702
refl 11740
law 11743
subst 11742 8 13 9542 11744
+ 11636 1
+ 11635 25
= 11746 11747
+ 11731 5
+ 11749 1
= 11750 11732
all 11751
spec 23 2759 2304
spec 11752 5 11753
spec 11748 1 11754
subst 11726 11740 11727 11745 11755
subst 11726 11727 11633 11739 11756
= 11269 13
= 11268 1
* 5 11283
* 17 11286
= 11761 1
+ 5 2759
spec 8667 2759 8668
* 5 2417
+ 9336 11765
* 17 9953
+ 9339 11767
= 11768 1
+ 5 11765
+ 17 11767
= 11771 25
= 11767 1
* 64 17
spec 2712 17 2714
* 59 17
* 69 127
= 11777 2002
refl 11776
law 11779
subst 11778 59 64 2420 11780
= 1 11777
spec 84 17 2728
subst 11782 11776 11765 11783 11780
subst 11773 11776 11774 11781 11784
subst 11773 11774 2759 11775 11785
refl 11770
law 11787
subst 11772 11765 2759 11786 11788
+ 1 11767
= 11768 11790
refl 11766
law 11792
subst 11791 9336 5 4269 11793
subst 11769 11770 11763 11789 11794
spec 9368 2417 9369
subst 11762 11766 11763 11795 11796
subst 11762 11763 11632 11764 11797
= 11268 70
refl 1491
law 11800
subst 11799 1490 11283 11507 11801
subst 11759 11760 11632 11798 11802
refl 1492
law 11804
subst 11758 1491 11632 11803 11805
subst 11723 11724 11633 11757 11806
refl 1493
law 11808
subst 11722 1492 11633 11807 11809
subst 11631 11634 11276 11721 11810
refl 1494
law 11812
subst 11630 1493 11276 11811 11813
subst 11272 11612 11549 11629 11814
subst 11272 11549 11277 11611 11815
subst 11272 11277 1496 11548 11816
gen 11817
gen 11818
gen 11819
mp 1500 11266 11820
intro 11821
* 6296 5
* 6926 1
s 11824
= 11823 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
= 58 547
imp 11833 89
all 11834
spec 7715 208 2304
spec 408 1 2304
mp 408 11836 11837
= 128 142
imp 11839 89
all 11840
imp 11841 89
imp 1681 201
imp 764 11843
spec 10923 17 10924
spec 11844 127 11845
+ 208 5
= 11847 17
spec 430 5 2304
+ 6 17
= 11850 1
+ 51 13
+ 183 5
= 1 11853
= 11853 1
+ 4564 5
= 11856 1
+ 51 18
= 11858 252
refl 10777
law 11860
subst 11859 8 13 9542 11861
+ 4564 1
+ 51 25
= 11863 11864
spec 11321 5 11322
spec 11865 1 11866
subst 11857 10777 11852 11862 11867
= 11853 13
= 183 1
+ 5 51
spec 8667 51 8668
= 1 4593
= 4593 1
+ 5 0
s 11875
= 4601 208
add0 5
law 11878
refl 11876
law 11880
subst 11877 11875 5 11879 11881
addS 5 0
law 11883
subst 11874 11876 6 11882 11884
refl 11871
law 11886
subst 11873 11871 6 11885 11887
subst 11870 11871 9500 11872 11888
refl 7
law 11890
subst 11869 6 9500 11889 11891
subst 11855 11319 11852 11868 11892
subst 11854 7 11852 11893 11891
+ 252 5
spec 11321 1 11322
spec 11320 5 11896
= 11850 42
= 6 1
+ 1 51
spec 15 1 2304
spec 14 51 11901
= 1 11871
= 11871 1
+ 1 0
s 11905
= 11876 208
add0 1
law 11908
refl 11906
law 11910
subst 11907 11905 1 11909 11911
addS 1 0
law 11913
subst 11904 11906 208 11912 11914
refl 11900
law 11916
subst 11903 11900 208 11915 11917
subst 11899 11900 252 11902 11918
refl 11847
law 11920
subst 11898 208 252 11919 11921
subst 11851 11895 11852 11897 11922
subst 11851 11852 7 11894 11923
subst 11851 7 17 2304 11924
mp 11848 11849 11925
intro 11926
mp 432 11846 11927
mp 11842 11928 2304
mp 345 11838 11929
* 7869 5
s 11189
= 11931 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
* 6296 1
* 6295 6295
* 6295 11941
s 11942
= 11940 11943
imp 11944 89
all 11945
= 252 6295
imp 11947 89
all 11948
imp 11949 89
spec 1452 1468 2304
= 252 681
imp 11952 89
all 11953
imp 11954 89
imp 256 11955
imp 8857 11956
spec 1406 183 2304
spec 11957 547 11958
mp 8853 11959 8888
mp 7762 11960 2304
mp 11950 11951 11961
* 676 1735
s 11963
* 11964 5
s 11174
= 11965 11966
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
* 674 17
* 674 7868
* 11974 11975
+ 11976 5
* 7869 11977
= 11978 11932
imp 11979 89
all 11980
imp 11981 89
* 410 6295
* 3002 11983
+ 11984 1
spec 11971 11985 2304
* 6296 11985
* 6926 11984
s 11988
= 11987 11989
spec 11980 11984 2304
= 11978 1
* 6296 11984
+ 11993 11940
* 7869 11976
+ 11995 11931
= 11996 1
+ 11993 11943
* 7868 7868
* 7868 11999
s 12000
+ 11995 12001
= 12002 1
* 1584 11984
s 12004
+ 11993 12005
* 6864 11976
s 12007
+ 11995 12008
= 12009 1
+ 6296 1584
* 12011 11984
s 12012
+ 7869 6864
* 12014 11976
s 12015
* 1 11976
s 12017
= 12016 12018
= 1 6955
= 6955 1
+ 410 183
* 12022 827
s 12023
+ 674 410
* 12025 1590
s 12026
= 12027 1
+ 6295 1584
s 12029
= 1 12014
+ 7869 1
+ 7868 1
s 12033
= 12032 12034
spec 11 6295 2304
spec 12035 1584 12036
refl 12011
law 12038
subst 12031 12011 12030 12037 12039
= 12027 208
* 12025 1
+ 684 415
= 12042 12043
+ 676 5
* 12045 1
+ 8470 59
= 12046 12047
all 12048
spec 80 410 2304
spec 12049 183 12050
spec 12044 827 12051
refl 12024
law 12053
subst 12041 12023 12029 12052 12054
subst 12028 12030 12011 12040 12055
s 4388
= 6955 12057
+ 410 17
s 12059
= 1 12025
addS 410 17
law 12062
refl 12022
law 12064
subst 12061 12022 12060 12063 12065
= 676 208
+ 674 127
= 1 12068
refl 12059
law 12070
subst 12069 12059 142 2304 12071
refl 674
law 12073
subst 12067 142 12059 12072 12074
subst 9511 12060 12022 12066 12075
refl 6926
law 12077
subst 12058 674 12022 12076 12078
subst 12021 12024 12011 12056 12079
subst 12020 6926 12011 12080 12078
refl 12013
law 12082
subst 12019 12011 6926 12081 12083
+ 11993 12004
s 12085
+ 11995 12007
s 12087
= 12088 208
= 1 12015
* 12014 1
* 7869 1
* 6864 1
+ 12092 12093
= 12091 12094
+ 11964 5
* 12096 1
* 11964 1
+ 12098 59
= 12097 12099
all 12100
spec 80 6296 2304
spec 12101 1584 12102
spec 12095 11984 12103
refl 12012
law 12105
subst 12090 12012 12085 12104 12106
refl 12086
law 12108
subst 12089 12085 12012 12107 12109
addS 11993 12004
law 12111
subst 12010 12086 12013 12110 12112
subst 12010 12013 11989 12084 12113
+ 11995 208
= 12002 12115
= 1 12007
= 12007 1
* 183 3002
* 827 11983
* 12119 12120
* 1590 11975
* 1 12122
= 12123 12000
* 410 11974
= 1 12125
= 12125 1
* 183 5
* 410 12128
* 410 17
* 674 12130
= 12131 684
refl 12129
law 12133
subst 12132 12128 827 2304 12134
+ 11635 9953
+ 2700 12136
+ 5 12137
= 1 12131
= 12131 1
+ 5 2700
* 4566 12141
* 4623 9958
= 12143 1
+ 12141 12136
+ 9958 1
+ 17 11338
= 12146 12147
spec 9242 2700 9243
spec 12148 12136 12149
* 51 12141
* 127 12141
+ 12151 12152
* 51 9958
* 142 9958
+ 12154 12155
= 12156 1
+ 12141 12152
+ 9958 12155
= 12159 12146
= 12155 1
+ 9953 11635
+ 1 846
= 11306 12163
spec 15 9953 2304
spec 12164 11635 12165
* 127 2700
+ 163 12167
* 142 851
+ 161 12169
= 12170 1
+ 9953 12167
+ 846 12169
= 12173 11306
= 12169 1
* 5 646
* 17 701
= 12177 70
refl 12176
law 12179
subst 12178 646 851 10348 12180
* 9953 17
* 846 1
* 17 583
= 12183 12184
spec 2726 127 2727
spec 12185 17 12186
* 163 17
* 161 127
= 12189 2002
refl 12188
law 12191
subst 12190 163 9953 10676 12192
= 1 12189
* 161 1
* 142 70
= 12195 12196
spec 4513 5 4514
spec 12197 17 12198
subst 12194 12188 12167 12199 12192
subst 12175 12188 12182 12193 12200
subst 12175 12182 12176 12187 12201
subst 12175 12176 11635 12181 12202
refl 12172
law 12204
subst 12174 12167 11635 12203 12205
+ 1 12169
= 12170 12207
refl 12168
law 12209
subst 12208 163 9953 10676 12210
subst 12171 12172 12162 12206 12211
* 142 25
+ 161 583
= 12213 12214
* 547 8
+ 548 550
= 12216 12217
all 12218
spec 74 127 2304
spec 12219 5 12220
spec 12215 2700 12221
subst 12161 12168 12162 12212 12222
subst 12161 12162 12136 12166 12223
refl 12158
law 12225
subst 12160 12152 12136 12224 12226
+ 1 12155
= 12156 12228
= 12154 1
* 51 2700
+ 1330 12231
+ 5400 10721
= 12233 1
+ 5 12231
+ 17 10721
= 12236 25
spec 56 2700 2304
refl 12235
law 12239
subst 12237 12231 2700 12238 12240
+ 1 10721
= 12233 12242
refl 12232
law 12244
subst 12243 1330 5 10735 12245
subst 12234 12235 12141 12241 12246
spec 10742 2700 10748
subst 12230 12232 12141 12247 12248
refl 12153
law 12250
subst 12229 12151 12141 12249 12251
subst 12157 12158 12145 12227 12252
spec 10842 12141 10843
subst 12144 12153 12145 12253 12254
subst 12144 12145 12138 12150 12255
* 4566 12128
* 4623 12130
= 12258 10840
= 12130 1
* 4564 5
* 4566 17
= 12262 1
+ 1330 69
+ 5400 646
= 12265 1
+ 5 69
+ 17 646
= 12268 25
refl 12267
law 12270
subst 12269 69 2700 11537 12271
= 12265 11660
refl 12264
law 12274
subst 12273 1330 5 10735 12275
subst 12266 12267 12141 12272 12276
= 10822 10825
spec 9504 17 9505
spec 12278 5 12279
subst 12263 12264 12141 12277 12280
= 12130 2417
refl 12128
law 12283
subst 12282 183 4564 4613 12284
subst 12260 12261 12141 12281 12285
refl 12257
law 12287
subst 12259 12128 12141 12286 12288
* 1 12130
= 12131 12290
subst 12291 410 4566 10322 12134
subst 12140 12257 12142 12289 12292
subst 12140 12142 12138 12256 12293
subst 12139 12129 12138 12294 12134
+ 5 9953
* 4564 12296
+ 17 846
* 4566 12298
= 12299 1
+ 2700 11635
+ 12296 12301
+ 851 11731
+ 12298 12303
= 12304 1
+ 9953 12301
+ 5 12306
+ 846 12303
+ 17 12308
= 12309 25
= 12308 1
+ 2700 12162
+ 846 11731
+ 851 12313
= 12314 11338
refl 12312
law 12316
subst 12315 12162 12136 12166 12317
+ 846 11338
+ 851 11306
= 12319 12320
+ 1842 8
+ 1842 1
+ 5 12323
= 12322 12324
all 12325
spec 34 9953 2304
spec 12326 2700 12327
spec 12321 11635 12328
subst 12311 12312 12137 12318 12329
refl 12307
law 12331
subst 12310 12306 12137 12330 12332
+ 12298 1
+ 17 11306
= 12334 12335
spec 9242 9953 9243
spec 12336 12301 12337
subst 12305 12307 12138 12333 12338
* 51 12296
* 17 12296
+ 12340 12341
* 51 12298
* 127 12298
+ 12343 12344
= 12345 1
+ 12296 12341
+ 12298 12344
= 12348 12334
= 12344 1
+ 69 11767
* 127 846
+ 646 12352
= 12353 1
+ 2700 11767
+ 851 12352
= 12356 11338
= 12352 1
* 2700 127
spec 11403 127 11404
* 646 142
= 12361 4499
refl 11777
law 12363
subst 12362 69 2700 11537 12364
= 1 12361
spec 11675 127 11676
subst 12366 11777 11767 12367 12364
subst 12358 11777 12359 12365 12368
subst 12358 12359 11635 12360 12369
refl 12355
law 12371
subst 12357 11767 11635 12370 12372
+ 1 12352
= 12353 12374
refl 12351
law 12376
subst 12375 69 2700 11537 12377
subst 12354 12355 12301 12373 12378
* 127 25
+ 646 272
= 12380 12381
spec 10165 5 10166
spec 12382 9953 12383
subst 12350 12351 12301 12379 12384
refl 12347
law 12386
subst 12349 12341 12301 12385 12387
+ 1 12344
= 12345 12389
= 12343 1
+ 1330 11439
* 51 846
+ 5400 12393
= 12394 1
+ 5 11439
+ 17 12393
= 12397 25
spec 56 9953 2304
refl 12396
law 12400
subst 12398 11439 9953 12399 12401
+ 1 12393
= 12394 12403
refl 12392
law 12405
subst 12404 1330 5 10735 12406
subst 12395 12396 12296 12402 12407
spec 10742 9953 10748
subst 12391 12392 12296 12408 12409
refl 12342
law 12411
subst 12390 12340 12296 12410 12412
subst 12346 12347 12302 12388 12413
spec 12278 12296 12279
subst 12300 12342 12302 12414 12415
subst 12300 12302 12138 12339 12416
* 4564 3002
* 4566 11974
= 12419 10822
= 11974 1
* 4566 5
* 4623 17
= 12423 1
+ 1330 163
+ 5400 161
= 12426 1
+ 5 163
+ 17 161
= 12429 25
refl 12428
law 12431
subst 12430 163 9953 10676 12432
+ 1 161
= 12426 12434
refl 12425
law 12436
subst 12435 1330 5 10735 12437
subst 12427 12428 12296 12433 12438
spec 10842 5 10843
subst 12424 12425 12296 12439 12440
= 11974 2417
refl 3002
law 12443
subst 12442 410 4566 10322 12444
subst 12421 12422 12296 12441 12445
refl 12418
law 12447
subst 12420 3002 12296 12446 12448
* 1 11974
= 12125 12450
refl 12119
law 12452
subst 12451 183 4564 4613 12453
subst 12127 12418 12297 12449 12454
subst 12127 12297 12138 12417 12455
subst 12127 12138 12129 12295 12456
subst 12127 12129 6295 12135 12457
subst 12126 12119 6295 12458 12453
* 7868 1
= 12460 12000
= 1 12122
= 12122 1
* 827 410
* 12464 6295
* 1590 674
* 12466 7868
* 1 7868
= 12467 12468
* 1590 1
= 12470 4388
spec 66 827 2304
spec 12471 410 12472
refl 12465
law 12474
subst 12469 12464 6295 12473 12475
= 1 12467
* 12466 1
* 1590 684
= 12478 12479
* 1735 5
* 12481 1
* 1735 59
= 12482 12483
all 12484
spec 86 827 2304
spec 12485 410 12486
spec 12480 6295 12487
subst 12477 12465 12120 12488 12475
subst 12463 12465 11941 12476 12489
refl 12120
law 12491
subst 12462 12120 11941 12490 12492
refl 11942
law 12494
subst 12461 11941 12120 12493 12495
subst 12124 6295 12119 12459 12496
* 11974 1
* 6864 12498
* 12125 12470
= 12499 12500
* 6910 59
* 1735 1
* 681 12503
= 12502 12504
all 12505
* 5314 59
* 1975 70
= 12507 12508
all 12509
all 12510
spec 1459 183 2304
spec 12511 827 12512
spec 12506 3002 12513
spec 12501 11983 12514
subst 12118 12121 11942 12497 12515
refl 12004
law 12517
subst 12117 12004 11942 12516 12518
refl 11998
law 12520
subst 12116 11942 12004 12519 12521
subst 12003 12006 11989 12114 12522
+ 11995 1
= 11996 12524
refl 11994
law 12526
subst 12525 11940 11943 2304 12527
subst 11997 11998 11989 12523 12528
+ 11976 1
* 7869 12530
+ 11995 12092
= 12531 12532
* 11964 8
+ 11965 12098
= 12534 12535
all 12536
spec 74 6296 2304
spec 12537 11984 12538
spec 12533 1 12539
subst 11992 11994 11989 12529 12540
mp 11990 11991 12541
intro 12542
mp 11982 11986 12543
intro 12544
mp 11973 2304 12545
intro 12546
gen 12547
mp 11946 11962 12548
intro 12549
dne 12550
mp 11939 2304 12551
intro 12552
gen 12553
mp 11835 11930 12554
intro 12555
dne 12556
mp 11832 2304 12557
intro 12558
gen 12559
mp 298 2304 12560
intro 12561
dne 12562
intro 12563
intro 12564
intro 12565
intro 12566
gen 12567
gen 12568
gen 12569
gen 12570
mp 1489 11822 12571
intro 12572
* 701 69
= 12574 1
* 127 83
* 127 69
* 142 12577
= 12578 1
* 127 2711
* 161 163
= 1 12581
spec 12197 70 12198
refl 1455
law 12584
subst 12582 1455 12580 12583 12585
= 12578 583
= 12577 1
* 17 163
= 1 12589
= 12589 1
= 12589 70
refl 2711
law 12593
subst 12592 70 2417 11389 12594
subst 12591 11765 2759 11786 12595
subst 12590 2711 2759 12596 12594
* 17 64
= 12167 1
= 12176 59
refl 2744
law 12601
subst 12600 69 2700 11537 12602
* 2417 5
spec 11381 5 11382
* 70 5
= 12188 2417
refl 12606
law 12608
subst 12607 70 2417 11389 12609
= 1 12188
spec 2725 5 11394
subst 12611 12606 12598 12612 12609
subst 12599 12606 12604 12610 12613
subst 12599 12604 2744 12605 12614
subst 12599 2744 2759 12603 12615
= 12577 272
refl 83
law 12618
subst 12617 59 64 2420 12619
subst 12588 12598 2759 12616 12620
subst 12588 2759 2711 12597 12621
refl 12576
law 12623
subst 12587 83 2711 12622 12624
subst 12579 12580 1455 12586 12625
spec 10656 59 10657
subst 12575 12576 1455 12626 12627
gen 12628
gen 12629
gen 12630
gen 12631
mp 1460 12573 12632
intro 12633
spec 403 1 2304
mp 256 12635 2304
* 183 1
* 17 1167
s 12638
= 12637 12639
imp 12640 89
all 12641
imp 12642 89
s 59
* 6 12644
= 12645 1447
spec 12641 12644 2304
s 64
* 208 12648
* 1 2682
s 12650
= 12649 12651
subst 472 5 208 2304 2590
* 6 5
s 12654
* 6541 12655
= 12656 1
+ 2682 12650
+ 2682 12658
+ 2682 12659
+ 1 12660
+ 1 12661
+ 1 12662
+ 51 12663
+ 51 12664
* 208 208
* 208 12666
s 12667
* 6 1076
s 12669
= 1 12670
= 12670 1
+ 12664 51
+ 992 1446
+ 992 12674
+ 992 12675
+ 5 12676
+ 5 12677
+ 5 12678
+ 51 12679
+ 12680 51
= 12681 1
+ 12663 51
+ 51 12683
+ 12679 51
+ 51 12685
= 12686 252
= 12685 1
+ 51 12662
+ 1 12689
spec 10778 12662 10780
+ 12662 51
+ 1 12692
+ 12678 51
+ 5 12694
= 12695 8
= 12694 1
+ 51 12661
+ 1 12698
spec 10778 12661 10780
+ 12661 51
+ 1 12701
+ 12677 51
+ 5 12703
= 12704 8
= 12703 1
+ 51 12660
+ 1 12707
spec 10778 12660 10780
+ 12660 51
+ 1 12710
+ 12676 51
+ 5 12712
= 12713 8
= 12712 1
+ 51 12659
+ 2682 12716
+ 992 252
+ 51 1082
= 12718 12719
+ 1167 8
+ 5 1168
= 12721 12722
all 12723
spec 34 2682 2304
spec 12724 51 12725
spec 12720 12659 12726
+ 12659 51
+ 2682 12728
+ 12675 51
+ 992 12730
= 12731 1082
= 12730 1
+ 51 12658
+ 2682 12734
spec 12720 12658 12726
+ 12658 51
+ 2682 12737
+ 12674 51
+ 992 12739
= 12740 1082
= 12739 1
+ 51 12650
+ 2682 12743
spec 12720 12650 12726
+ 12650 51
+ 2682 12746
+ 1446 51
+ 992 12748
= 12749 1082
+ 1446 1
+ 1 1446
= 12751 12752
spec 15 12650 2304
spec 12753 51 12754
refl 12747
law 12756
subst 12750 12746 12743 12755 12757
+ 12674 1
+ 992 12751
= 12759 12760
+ 1167 5
+ 12762 1
= 12763 12721
all 12764
spec 23 2682 2304
spec 12765 12650 12766
spec 12761 51 12767
subst 12742 12747 12744 12758 12768
subst 12742 12744 12734 12745 12769
refl 12738
law 12771
subst 12741 12737 12734 12770 12772
+ 12675 1
+ 992 12759
= 12774 12775
spec 12765 12658 12766
spec 12776 51 12777
subst 12733 12738 12735 12773 12778
subst 12733 12735 12716 12736 12779
refl 12729
law 12781
subst 12732 12728 12716 12780 12782
+ 12676 1
+ 992 12774
= 12784 12785
spec 12765 12659 12766
spec 12786 51 12787
subst 12715 12729 12717 12783 12788
subst 12715 12717 12707 12727 12789
refl 12711
law 12791
subst 12714 12710 12707 12790 12792
+ 12677 1
+ 5 12784
= 12794 12795
spec 22 12660 9285
spec 12796 51 12797
subst 12706 12711 12708 12793 12798
subst 12706 12708 12698 12709 12799
refl 12702
law 12801
subst 12705 12701 12698 12800 12802
+ 12678 1
+ 5 12794
= 12804 12805
spec 22 12661 9285
spec 12806 51 12807
subst 12697 12702 12699 12803 12808
subst 12697 12699 12689 12700 12809
refl 12693
law 12811
subst 12696 12692 12689 12810 12812
+ 12679 1
+ 5 12804
= 12814 12815
spec 22 12662 9285
spec 12816 51 12817
subst 12688 12693 12690 12813 12818
subst 12688 12690 12664 12691 12819
refl 12684
law 12821
subst 12687 12683 12664 12820 12822
+ 12680 1
+ 51 12814
= 12824 12825
spec 11321 12663 11322
spec 12826 51 12827
subst 12682 12684 12665 12823 12828
s 12664
= 1 12681
+ 12664 0
s 12832
+ 12680 0
s 12834
= 12835 208
add0 12664
law 12837
refl 12833
law 12839
subst 12836 12832 12664 12838 12840
addS 12664 0
law 12842
subst 12682 12833 12830 12841 12843
refl 12673
law 12845
subst 12831 12673 12830 12844 12846
= 12670 208
= 12669 1
+ 1 2682
+ 1 12850
+ 51 12851
* 252 12852
+ 5 992
+ 5 12854
+ 51 12855
* 9500 12856
= 12857 1
+ 1 12659
+ 12852 12859
+ 5 12675
+ 12856 12861
= 12862 1
+ 12851 12859
+ 51 12864
+ 12855 12861
+ 51 12866
= 12867 252
= 12866 1
+ 12850 12859
+ 1 12870
+ 12854 12861
+ 5 12872
= 12873 8
= 12872 1
+ 2682 12859
+ 1 12876
+ 992 12861
+ 5 12878
= 12879 8
+ 992 8
+ 5 1082
= 12881 12882
spec 12724 1 12725
spec 12883 12659 12884
refl 12877
law 12886
subst 12880 12876 12661 12885 12887
+ 12854 1
= 12889 12882
spec 22 2682 9285
spec 12890 12859 12891
subst 12875 12877 12662 12888 12892
refl 12871
law 12894
subst 12874 12870 12662 12893 12895
+ 12855 1
+ 5 12889
= 12897 12898
spec 22 12850 9285
spec 12899 12859 12900
subst 12869 12871 12663 12896 12901
refl 12865
law 12903
subst 12868 12864 12663 12902 12904
+ 12856 1
+ 51 12897
= 12906 12907
spec 11321 12851 11322
spec 12908 12859 12909
subst 12863 12865 12664 12905 12910
* 51 12852
* 1 12852
+ 12912 12913
* 51 12856
* 5 12856
+ 12915 12916
= 12917 1
+ 12852 12913
+ 12856 12916
= 12920 12906
= 12916 1
* 1 12851
+ 52 12923
* 5 12855
+ 9336 12925
= 12926 1
+ 1 12923
+ 5 12925
= 12929 8
= 12925 1
* 1 12850
+ 2682 12932
* 5 12854
+ 992 12934
= 12935 1082
* 5 8
+ 992 59
= 12937 12938
spec 73 1 9389
spec 12939 2682 12940
refl 12933
law 12942
subst 12936 12932 12658 12941 12943
spec 12939 12850 12940
subst 12931 12933 12659 12944 12945
refl 12928
law 12947
subst 12930 12923 12659 12946 12948
+ 1 12925
= 12926 12950
refl 12924
law 12952
subst 12951 52 1 9397 12953
subst 12927 12928 12859 12949 12954
spec 9404 12851 9405
subst 12922 12924 12859 12955 12956
refl 12919
law 12958
subst 12921 12913 12859 12957 12959
+ 1 12916
= 12917 12961
= 12915 1
* 51 12851
+ 1066 12964
* 51 12855
+ 1066 12966
= 12967 1
+ 51 12964
+ 51 12966
= 12970 252
= 12966 1
* 51 12850
+ 55 12973
* 51 12854
+ 1330 12975
= 12976 1
+ 1 12973
+ 5 12975
= 12979 8
= 12975 1
* 51 2682
+ 55 12982
* 51 992
+ 1330 12984
= 12985 1
+ 1 12982
+ 5 12984
= 12988 8
spec 56 2682 2304
refl 12987
law 12991
subst 12989 12982 2682 12990 12992
+ 1 12984
= 12985 12994
refl 12983
law 12996
subst 12995 55 1 3428 12997
subst 12986 12987 12850 12993 12998
spec 10746 1 10747
spec 10745 2682 13000
subst 12981 12983 12850 12999 13001
refl 12978
law 13003
subst 12980 12973 12850 13002 13004
+ 1 12975
= 12976 13006
refl 12974
law 13008
subst 13007 55 1 3428 13009
subst 12977 12978 12851 13005 13010
spec 10745 12850 13000
subst 12972 12974 12851 13011 13012
refl 12969
law 13014
subst 12971 12964 12851 13013 13015
+ 1 12966
= 12967 13017
refl 12965
law 13019
subst 13018 1066 51 11451 13020
subst 12968 12969 12852 13016 13021
spec 11458 12851 11459
subst 12963 12965 12852 13022 13023
refl 12914
law 13025
subst 12962 12912 12852 13024 13026
subst 12918 12919 12860 12960 13027
spec 9504 1 9505
spec 9503 12852 13029
subst 12858 12914 12860 13028 13030
subst 12858 12860 12664 12911 13031
* 252 12666
* 9500 1076
= 13034 9501
= 1076 1
* 252 252
* 9500 9500
= 13038 1
+ 252 12850
spec 11320 12850 11896
* 1 252
+ 11456 13042
* 51 9500
* 5 9500
+ 13044 13045
= 13046 1
+ 252 13042
+ 9500 13045
= 13049 11319
= 13045 1
+ 52 2682
+ 9336 992
+ 1 992
= 13053 13054
refl 13052
law 13056
subst 13055 52 1 9397 13057
spec 9404 1 9405
subst 13051 13052 12850 13058 13059
refl 13048
law 13061
subst 13050 13042 12850 13060 13062
+ 1 13045
= 13046 13064
= 13044 1
+ 1066 1330
= 13067 1
+ 51 55
+ 51 1330
= 13070 252
refl 13069
law 13072
subst 13071 55 1 3428 13073
+ 1 1330
= 13067 13075
refl 11457
law 13077
subst 13076 1066 51 11451 13078
subst 13068 13069 252 13074 13079
spec 11458 1 11459
subst 13066 11457 252 13080 13081
refl 13043
law 13083
subst 13065 11456 252 13082 13084
subst 13047 13048 13040 13063 13085
spec 9503 252 13029
subst 13039 13043 13040 13086 13087
subst 13039 13040 12852 13041 13088
* 252 208
* 9500 6
= 13091 9501
refl 13090
law 13093
subst 13092 208 252 11919 13094
* 1 6
= 1076 13096
refl 12666
law 13098
subst 13097 208 252 11919 13099
subst 13036 13090 13037 13095 13100
subst 13036 13037 12852 13089 13101
refl 13033
law 13103
subst 13035 12666 12852 13102 13104
* 1 1076
= 12669 13106
refl 12667
law 13108
subst 13107 208 252 11919 13109
subst 12849 13033 12853 13105 13110
subst 12849 12853 12664 13032 13111
refl 12668
law 13113
subst 12848 12667 12664 13112 13114
subst 12672 12830 12673 12847 13115
subst 12672 12673 12665 12829 13116
subst 12671 12668 12665 13117 13114
+ 51 252
+ 51 12850
* 13119 13120
+ 51 9500
+ 51 12854
* 13122 13123
= 13124 1
+ 1 12859
+ 51 13126
+ 13120 13127
+ 5 12861
+ 51 13129
+ 13123 13130
= 13131 1
+ 12850 13127
+ 51 13133
+ 12854 13130
+ 51 13135
= 13136 252
= 13135 1
+ 2682 13127
+ 1 13139
+ 992 13130
+ 5 13141
= 13142 8
= 13141 1
+ 2682 13126
+ 51 13145
+ 992 13129
+ 51 13147
= 13148 252
= 13147 1
spec 12883 12859 12884
subst 13150 12877 12662 12888 13151
refl 13146
law 13153
subst 13149 13145 12662 13152 13154
spec 12720 13126 12726
subst 13144 13146 12689 13155 13156
refl 13140
law 13158
subst 13143 13139 12689 13157 13159
spec 12890 13127 12891
subst 13138 13140 12690 13160 13161
subst 13138 12690 12664 12691 13162
refl 13134
law 13164
subst 13137 13133 12664 13163 13165
+ 13123 1
+ 51 12889
= 13167 13168
spec 11321 12850 11322
spec 13169 13127 13170
subst 13132 13134 12665 13166 13171
* 51 13120
* 252 13120
+ 13173 13174
* 51 13123
* 9500 13123
+ 13176 13177
= 13178 1
+ 13120 13174
+ 13123 13177
= 13181 13167
= 13177 1
+ 1 12658
+ 13120 13184
+ 5 12674
+ 13123 13186
= 13187 1
+ 12850 13184
+ 51 13189
+ 12854 13186
+ 51 13191
= 13192 252
= 13191 1
+ 2682 13184
+ 1 13195
+ 992 13186
+ 5 13197
= 13198 8
spec 12883 12658 12884
refl 13196
law 13201
subst 13199 13195 12859 13200 13202
spec 12890 13184 12891
subst 13194 13196 13126 13203 13204
refl 13190
law 13206
subst 13193 13189 13126 13205 13207
spec 13169 13184 13170
subst 13188 13190 13127 13208 13209
* 1 13120
+ 13173 13211
* 5 13123
+ 13176 13213
= 13214 1
+ 13120 13211
+ 13123 13213
= 13217 13167
= 13213 1
+ 52 12932
+ 9336 12934
= 13221 1
+ 1 12932
+ 5 12934
= 13224 8
refl 13223
law 13226
subst 13225 12932 12658 12941 13227
+ 1 12934
= 13221 13229
refl 13220
law 13231
subst 13230 52 1 9397 13232
subst 13222 13223 13184 13228 13233
spec 9404 12850 9405
subst 13219 13220 13184 13234 13235
refl 13216
law 13237
subst 13218 13211 13184 13236 13238
+ 1 13213
= 13214 13240
= 13176 1
+ 1066 12973
+ 1066 12975
= 13244 1
+ 51 12973
+ 51 12975
= 13247 252
refl 13246
law 13249
subst 13248 12973 12850 13002 13250
= 13244 13006
refl 13243
law 13253
subst 13252 1066 51 11451 13254
subst 13245 13246 13120 13251 13255
spec 11458 12850 11459
subst 13242 13243 13120 13256 13257
refl 13212
law 13259
subst 13241 13173 13120 13258 13260
subst 13215 13216 13185 13239 13261
spec 9503 13120 13029
subst 13183 13212 13185 13262 13263
subst 13183 13185 13127 13210 13264
refl 13180
law 13266
subst 13182 13174 13127 13265 13267
+ 1 13177
= 13178 13269
refl 13175
law 13271
subst 13270 13173 13120 13258 13272
subst 13179 13180 13128 13268 13273
* 13122 1
+ 55 9501
= 13275 13276
spec 9504 252 9505
spec 13277 13120 13278
subst 13125 13175 13128 13274 13279
subst 13125 13128 12665 13172 13280
* 208 1
s 13282
* 13119 13283
* 13122 12655
= 13285 13275
= 12655 1
+ 12850 51
+ 12854 51
= 13289 1
+ 51 2682
+ 1 13291
spec 10778 2682 10780
+ 2682 51
+ 1 13294
+ 992 51
+ 5 13296
= 13297 8
= 1082 13054
spec 15 2682 2304
spec 13299 51 13300
refl 13295
law 13302
subst 13298 13294 13291 13301 13303
spec 12890 51 12891
subst 13290 13295 13292 13304 13305
subst 13290 13292 13120 13293 13306
s 12850
= 1 13289
+ 12850 0
s 13310
+ 12854 0
s 13312
= 13313 208
add0 12850
law 13315
refl 13311
law 13317
subst 13314 13310 12850 13316 13318
addS 12850 0
law 13320
subst 13290 13311 13308 13319 13321
refl 13288
law 13323
subst 13309 13288 13308 13322 13324
= 12655 208
= 12654 1
* 252 1
* 9500 5
= 13329 1
+ 55 2682
+ 1330 992
= 13332 13054
refl 13331
law 13334
subst 13333 55 1 3428 13335
spec 9503 1 13029
subst 13330 13331 12850 13336 13337
= 12654 64
refl 13282
law 13340
subst 13339 208 252 11919 13341
subst 13327 13328 12850 13338 13342
refl 13283
law 13344
subst 13326 13282 12850 13343 13345
subst 13287 13308 13288 13325 13346
subst 13287 13288 13120 13307 13347
refl 13284
law 13349
subst 13286 13283 13120 13348 13350
* 1 12655
= 12656 13352
s 208
= 6541 1
+ 252 51
+ 9500 51
= 13357 1
+ 51 11900
+ 51 11871
= 13360 252
refl 13359
law 13362
subst 13361 11900 252 11902 13363
spec 11320 51 11896
subst 13358 13359 13119 13364 13365
s 252
= 1 13357
+ 252 0
s 13369
+ 9500 0
s 13371
= 13372 208
add0 252
law 13374
refl 13370
law 13376
subst 13373 13369 252 13375 13377
addS 252 0
law 13379
subst 13358 13370 13367 13378 13380
refl 13356
law 13382
subst 13368 13356 13367 13381 13383
= 6541 208
refl 13354
law 13386
subst 13385 208 252 11919 13387
subst 13355 13367 13356 13384 13388
subst 13355 13356 13119 13366 13389
* 13354 13283
refl 13391
law 13392
subst 13353 13354 13119 13390 13393
subst 12657 13284 13121 13351 13394
subst 12657 13121 12665 13281 13395
subst 12657 12665 12668 13118 13396
subst 12652 208 5 12653 13397
mp 12646 12647 13398
intro 13399
mp 12643 2304 13400
intro 13401
gen 13402
mp 211 12636 13403
intro 13404
dne 13405
intro 13406
gen 13407
mp 1453 12634 13408
intro 13409
imp 1434 89
all 13411
= 8262 17
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 1662 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
* 208 5
spec 427 13423 2304
spec 13422 17 13424
imp 1670 89
all 13426
imp 13427 89
spec 13426 1 2304
imp 8269 1670
* 1469 1
+ 13431 5
= 13432 827
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 6012 13437
imp 13438 89
imp 13439 6021
all 13440
= 1427 1590
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 1354 13446
imp 13447 89
= 1590 1356
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 1354 13453
imp 13454 89
imp 13448 13455
all 13456
all 13457
spec 1438 127 2304
spec 13458 17 13459
spec 13441 5 13460
spec 13430 1 13461
mp 1434 13462 2304
mp 1363 13429 13463
intro 13464
mp 13428 2304 13465
intro 13466
gen 13467
mp 13412 13425 13468
intro 13469
dne 13470
gen 13471
gen 13472
gen 13473
mp 1445 13410 13474
intro 13475
mp 1433 2304 8408
intro 13477
dne 13478
mp 1354 2304 13479
mp 1431 2304 2304
intro 13481
intro 13482
mp 1433 2304 13483
intro 13484
dne 13485
spec 1544 1 2304
= 547 1
= 1 8421
subst 13489 1427 142 2304 8432
subst 13488 1427 1356 8433 13490
mp 1357 13487 13491
intro 13492
mp 1546 2304 13493
intro 13494
gen 13495
mp 1430 13486 13496
intro 13497
dne 13498
mp 1360 13480 13499
intro 13500
intro 13501
gen 13502
gen 13503
gen 13504
gen 13505
mp 1439 13476 13506
intro 13507
= 8 410
imp 13509 89
all 13510
imp 13511 89
imp 13512 295
imp 256 13513
all 13514
imp 13515 1415
imp 13516 89
imp 13517 89
imp 256 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 1423 13523
all 13524
imp 390 295
imp 256 13526
all 13527
imp 13528 215
imp 13529 89
imp 13530 89
imp 256 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
ind 1423
= 59 183
imp 13538 89
all 13539
imp 13540 89
imp 390 13541
imp 256 13542
all 13543
imp 117 89
imp 13544 13545
imp 13546 89
imp 13547 89
imp 408 13548
imp 13549 89
spec 13534 208 2304
mp 408 2304 11837
= 252 0
imp 13553 89
all 13554
imp 13555 89
spec 196 0 2304
spec 2581 1 2582
spec 2580 0 13558
mp 256 13559 2304
mp 390 13560 2304
mp 13556 13557 13561
intro 13562
dne 13563
intro 13564
intro 13565
gen 13566
mp 13544 2304 13567
mp 117 13568 8244
intro 13569
mp 13547 13552 13570
intro 13571
mp 13550 13551 13572
intro 13573
mp 13536 13537 13574
= 8 674
imp 13576 89
all 13577
imp 13578 89
imp 13579 295
imp 256 13580
all 13581
imp 1681 89
imp 13582 13583
imp 13584 89
imp 13585 89
imp 256 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
* 5 183
= 252 13592
imp 13593 89
all 13594
imp 13595 89
* 17 410
= 59 13597
imp 13598 89
all 13599
imp 13600 89
imp 13512 13601
imp 256 13602
all 13603
= 128 13592
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13604 13609
imp 13610 89
imp 13611 89
imp 13596 13612
imp 13613 89
spec 13589 13096 2304
= 252 183
imp 13616 89
all 13617
imp 13618 89
spec 1406 1 2304
spec 1405 6 13620
mp 256 13621 2304
spec 408 5 2304
mp 13619 13622 13623
mp 13596 2304 13624
= 1 183
imp 13626 89
= 70 163
imp 13628 89
all 13629
imp 13630 89
imp 2554 13631
spec 896 1 2304
spec 895 5 13633
spec 13632 183 13634
imp 1464 303
imp 256 13636
spec 13637 1 2304
mp 256 13638 2304
spec 322 17 11155
spec 224 183 11153
mp 13512 13641 2304
mp 13627 13642 2304
mp 414 13640 13643
mp 1411 13639 13644
mp 295 13635 13645
mp 13601 2304 13646
intro 13647
= 64 13592
spec 13599 5 2304
= 2417 13597
subst 310 1 183 2304 2487
* 1 410
= 415 13653
spec 66 183 2304
spec 13654 5 13655
subst 13651 183 1 13652 13656
mp 13649 13650 13657
intro 13658
mp 13601 2304 13659
intro 13660
mp 13627 13648 13661
intro 13662
dne 13663
intro 13664
intro 13665
gen 13666
mp 13604 2304 13667
= 8 13592
imp 13669 89
all 13670
imp 13671 89
spec 2527 13096 2541
mp 136 13673 2304
spec 262 1 2304
spec 261 6 13675
mp 13619 13676 13623
mp 13672 13674 13677
mp 13608 13668 13678
intro 13679
mp 13611 13625 13680
intro 13681
mp 13614 13615 13682
intro 13683
intro 13684
mp 136 2304 2304
intro 13686
intro 13687
mp 1416 2304 13688
intro 13689
dne 13690
mp 136 13685 13691
intro 13692
mp 1414 2304 2304
intro 13694
intro 13695
mp 1416 2304 13696
intro 13697
dne 13698
mp 1414 13693 13699
intro 13700
mp 1417 2304 2304
intro 13702
intro 13703
mp 1419 2304 13704
intro 13705
dne 13706
mp 1417 13701 13707
intro 13708
mp 1419 2304 7553
intro 13710
dne 13711
mp 256 13709 13712
intro 13713
mp 1420 13714 2304
mp 13591 2304 13715
intro 13716
gen 13717
mp 1422 2304 13718
intro 13719
dne 13720
intro 13721
gen 13722
mp 13525 13575 13723
gen 13724
mp 1425 13508 13725
intro 13726
+ 1066 1
= 13728 69
imp 13729 89
all 13730
imp 13731 89
= 13728 5
imp 13733 89
all 13734
imp 13735 89
imp 13736 256
imp 1070 13737
spec 2581 1066 2582
spec 13738 59 13739
= 51 1066
imp 2480 256
spec 125 51 2304
spec 13742 1066 13743
= 1 1066
refl 1066
law 13746
subst 13745 1066 51 11451 13747
mp 13741 13744 13748
mp 1070 13740 13749
= 13728 163
imp 13751 89
all 13752
imp 13753 89
imp 256 13754
imp 453 13755
= 8868 581
imp 13757 89
all 13758
imp 13759 89
imp 123 13760
imp 760 13761
all 13762
spec 8883 5 8884
spec 13763 51 13764
spec 13756 1 13765
mp 477 13766 2304
mp 256 13767 2304
mp 13732 13750 13768
intro 13769
intro 13770
gen 13771
gen 13772
mp 1407 13727 13773
intro 13774
= 51 1337
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 1335 13780
imp 13781 89
= 51 1356
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 1354 13787
imp 13788 89
s 4492
+ 13790 1
= 13791 1369
imp 13792 89
all 13793
imp 13794 89
+ 1374 4492
= 51 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
imp 13789 13803
imp 1348 13804
all 13805
all 13806
imp 13782 89
imp 13807 13808
imp 13809 89
imp 13810 89
imp 13782 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
spec 1396 51 2304
s 1066
= 287 13818
imp 13819 89
all 13820
imp 13821 89
* 1 13818
+ 13823 51
= 51 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13822 13829
imp 13830 89
* 183 51
s 13832
= 7 13833
imp 13834 89
all 13835
imp 13836 89
* 1 13833
+ 13838 5
= 51 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
s 9953
+ 13847 1
* 1367 51
s 13849
= 13848 13850
imp 13851 89
all 13852
imp 13853 89
* 1 13850
+ 13855 9953
= 51 13856
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13854 13861
imp 13862 89
imp 13846 13863
imp 1348 13864
all 13865
all 13866
imp 13831 89
imp 13867 13868
imp 13869 89
imp 13870 89
imp 13831 13871
imp 13872 89
spec 13814 51 2304
+ 286 0
= 13875 13818
spec 13820 0 2304
= 13875 1
+ 51 51
= 1 13818
= 13818 1
= 1 13879
= 13879 1
+ 51 0
s 13884
= 13885 208
add0 51
law 13887
refl 13885
law 13889
subst 13886 13884 51 13888 13890
addS 51 0
law 13892
subst 13883 13885 286 13891 13893
refl 13879
law 13895
subst 13882 13879 286 13894 13896
= 13818 208
refl 13818
law 13899
subst 13898 1066 51 11451 13900
subst 13881 286 13879 13897 13901
subst 13880 13818 13879 13902 13900
+ 13879 0
add0 13879
law 13905
= 13875 11905
refl 13875
law 13908
subst 13907 286 13879 13897 13909
subst 13878 13904 13879 13906 13910
subst 13878 13879 13818 13903 13911
mp 13876 13877 13912
intro 13913
mp 13822 2304 13914
* 0 13818
+ 13916 51
= 51 13917
spec 13826 0 2304
= 1 13917
= 13917 1
+ 0 51
spec 3 51 2304
= 13917 11900
= 13916 1
* 0 13879
spec 49 13879 2304
= 13916 48
refl 13916
law 13929
subst 13928 13818 13879 13902 13930
subst 13925 13926 0 13927 13931
refl 13917
law 13933
subst 13924 13916 0 13932 13934
subst 13921 13922 51 13923 13935
subst 13920 13917 51 13936 13934
mp 13918 13919 13937
intro 13938
mp 13828 13915 13939
intro 13940
mp 13831 2304 13941
mp 13867 2304 7643
mp 13831 13943 13941
intro 13944
mp 13870 13942 13945
intro 13946
mp 13873 13874 13947
intro 13948
mp 13816 13817 13949
intro 13950
gen 13951
mp 1399 13775 13952
intro 13953
mp 309 2479 2304
= 993 701
imp 13956 89
all 13957
imp 13958 89
* 547 142
= 993 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 316 13965
spec 13966 1 2304
mp 316 13967 2304
= 2641 13960
imp 13969 89
all 13970
imp 13971 89
imp 2415 280
imp 826 13973
imp 267 2415
imp 2427 13975
all 13976
spec 284 5 2304
spec 13977 17 13978
spec 13974 127 13979
mp 2554 13980 2304
mp 826 13981 2304
* 827 547
= 2647 13983
imp 13984 89
all 13985
imp 13986 89
* 1167 59
= 13988 13960
spec 13985 59 2304
* 2646 69
= 13991 4312
= 1 646
refl 69
law 13994
subst 13993 69 547 2304 13995
subst 8181 547 69 13996 8183
= 13991 804
= 1 163
refl 70
law 14000
subst 13999 70 142 2304 14001
subst 8423 142 70 14002 8425
= 13991 1
* 69 70
* 646 163
= 1 14006
= 14006 1
* 2700 70
* 851 163
= 14010 10279
refl 14009
law 14012
subst 14011 70 2417 11389 14013
= 14006 10673
refl 14005
law 14016
subst 14015 69 2700 11537 14017
subst 14008 14009 11343 14014 14018
subst 14008 11343 11274 11407 14019
subst 14007 14005 11274 14020 14017
* 1167 64
* 2646 2700
= 14023 1
* 17 12598
* 127 12167
= 14026 272
refl 14025
law 14028
subst 14027 12598 2759 12616 14029
* 127 272
= 2647 14031
spec 10195 17 10196
spec 14032 64 14033
subst 14024 14025 11649 14030 14034
subst 14024 11649 11274 11697 14035
= 13991 2647
refl 13988
law 14038
subst 14037 59 64 2420 14039
subst 14004 14022 11274 14036 14040
subst 14004 11274 14005 14021 14041
subst 13998 70 142 14003 14042
subst 13992 69 547 13997 14043
mp 13989 13990 14044
intro 14045
mp 13987 2304 14046
intro 14047
gen 14048
mp 2549 13982 14049
intro 14050
dne 14051
mp 13972 2304 14052
intro 14053
gen 14054
mp 497 2561 14055
intro 14056
dne 14057
mp 13959 13968 14058
intro 14059
mp 295 14060 2604
intro 14061
mp 316 14062 2612
intro 14063
mp 1226 14064 2304
mp 89 2304 14065
intro 14066
gen 14067
mp 1228 13955 14068
intro 14069
dne 14070
intro 14071
dne 14072
intro 14073
intro 14074
gen 14075
mp 869 2304 14076
imp 13959 89
imp 316 14078
spec 14079 1 2304
mp 316 14080 2304
= 272 646
imp 14082 89
all 14083
imp 14084 89
= 2641 5
imp 14086 89
all 14087
imp 14088 89
imp 2415 14089
imp 2645 14090
= 2647 17
imp 14092 89
all 14093
imp 14094 89
imp 267 2669
imp 14095 14096
all 14097
spec 284 2682 2304
spec 14098 17 14099
spec 14091 69 14100
mp 1021 14101 2304
= 69 69
spec 14083 5 2304
mp 14103 14104 13995
intro 14105
mp 14085 14102 14106
mp 1313 14081 14107
intro 14108
intro 14109
gen 14110
mp 1024 2304 14111
= 70 646
imp 14113 89
all 14114
imp 14115 89
= 2641 127
imp 14117 89
all 14118
imp 14119 89
imp 280 14089
imp 14120 14121
spec 14098 5 14099
spec 14122 69 14123
mp 1001 14124 2304
= 2700 69
spec 14114 17 2304
subst 13993 69 2700 11537 13995
mp 14126 14127 14128
intro 14129
mp 14116 14125 14130
mp 1313 14081 14131
intro 14132
intro 14133
gen 14134
mp 1293 14112 14135
intro 14136
mp 1319 14077 14137
intro 14138
intro 14139
mp 1323 2304 14140
imp 2550 89
= 70 581
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 963 14147
imp 14142 14148
imp 962 14149
spec 1302 1 2304
spec 1301 17 14151
spec 14150 5 14152
mp 316 14153 2304
mp 304 14154 2304
mp 336 14155 2304
= 59 992
imp 14157 89
all 14158
imp 14159 89
= 70 1167
imp 14161 89
all 14162
imp 14163 89
imp 14089 267
imp 14164 14165
spec 283 2682 2557
spec 14166 69 14167
= 2682 2682
spec 14158 1 2304
refl 2682
law 14171
mp 14169 14170 14172
intro 14173
mp 14160 14168 14174
mp 1313 14175 2304
mp 904 14156 14176
mp 89 2304 14177
intro 14178
= 993 851
imp 14180 89
all 14181
imp 14182 89
imp 14183 1001
imp 1001 14183
imp 14185 89
imp 14184 14186
= 59 1167
imp 14188 89
all 14189
imp 14190 89
imp 14191 921
all 14192
= 59 3429
imp 14194 89
all 14195
imp 14196 89
imp 14197 303
imp 303 14197
imp 14199 89
imp 14198 14200
imp 14201 89
imp 2360 14202
imp 2364 498
imp 498 2364
imp 14205 89
imp 14204 14206
imp 14207 89
imp 900 14208
all 14209
spec 912 5 2304
spec 14210 17 14211
spec 14203 2682 14212
imp 923 89
imp 923 14214
imp 14215 89
imp 14193 14216
imp 14216 14193
imp 14218 89
imp 14217 14219
= 59 2646
imp 14221 89
all 14222
imp 14223 89
imp 14224 867
all 14225
imp 869 942
imp 14227 89
imp 14226 14228
imp 14228 14226
imp 14230 89
imp 14229 14231
imp 14232 89
spec 951 1 2304
spec 950 1 14234
spec 14233 17 14235
mp 14218 2304 2304
intro 14237
intro 14238
mp 14220 14236 14239
intro 14240
dne 14241
imp 923 304
imp 304 923
imp 14244 89
imp 14243 14245
spec 970 1 2304
spec 969 17 14247
mp 316 14248 2304
mp 14244 2304 2304
intro 14250
intro 14251
mp 14246 14249 14252
intro 14253
dne 14254
mp 291 2304 2304
intro 14256
intro 14257
mp 315 2304 14258
intro 14259
dne 14260
mp 291 2484 14261
mp 2480 14262 2488
intro 14263
imp 621 921
all 14265
imp 14266 1304
imp 831 898
all 14268
imp 621 867
imp 14269 14270
all 14271
spec 1308 17 2304
spec 14272 5 14273
spec 14267 1 14274
mp 1305 14275 2304
mp 303 14276 2304
mp 295 14277 2304
mp 308 14264 14278
intro 14279
mp 304 14255 14280
mp 923 2304 14281
mp 923 14282 14281
intro 14283
mp 14216 14242 14284
mp 14193 14213 14285
mp 14184 2304 2304
intro 14287
intro 14288
mp 14187 14286 14289
intro 14290
dne 14291
subst 14089 69 2700 11537 2304
mp 14183 14292 14293
mp 1001 3355 14294
mp 89 2304 14295
intro 14296
mp 336 14179 14297
intro 14298
dne 14299
mp 89 2304 14300
intro 14301
spec 2215 1 2304
mp 316 14303 2304
imp 1313 1021
imp 1021 1313
imp 14306 89
imp 14305 14307
imp 14191 898
all 14309
imp 939 498
imp 498 939
imp 14312 89
imp 14311 14313
imp 14314 89
imp 923 14315
* 547 17
= 59 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 621
imp 621 14321
imp 14323 89
imp 14322 14324
imp 14325 89
imp 900 14326
all 14327
spec 912 17 2304
spec 14328 5 14329
spec 14316 2682 14330
imp 900 89
imp 900 14332
imp 14333 89
imp 14310 14334
imp 14334 14310
imp 14336 89
imp 14335 14337
spec 14233 5 14235
mp 14336 2304 2304
intro 14340
intro 14341
mp 14338 14339 14342
intro 14343
dne 14344
imp 900 336
imp 336 900
imp 14347 89
imp 14346 14348
spec 969 5 14247
mp 316 14350 2304
mp 14347 2304 2304
intro 14352
intro 14353
mp 14349 14351 14354
intro 14355
dne 14356
mp 336 14357 14280
mp 900 2304 14358
mp 900 14359 14358
intro 14360
mp 14334 14345 14361
mp 14310 14331 14362
mp 14305 2304 2304
intro 14364
intro 14365
mp 14308 14363 14366
intro 14367
dne 14368
mp 1313 14369 2304
mp 1021 14304 14370
mp 89 2304 14371
intro 14372
mp 304 14302 14373
intro 14374
dne 14375
intro 14376
intro 14377
gen 14378
intro 14379
mp 1293 2304 2304
intro 14381
intro 14382
mp 1318 2304 14383
intro 14384
dne 14385
mp 1293 14380 14386
intro 14387
mp 1024 2304 2304
intro 14389
intro 14390
mp 1318 2304 14391
intro 14392
dne 14393
mp 1024 14388 14394
intro 14395
mp 1319 2304 2304
intro 14397
intro 14398
mp 1321 2304 14399
intro 14400
dne 14401
mp 1319 14396 14402
intro 14403
mp 869 2304 2304
intro 14405
intro 14406
mp 1321 2304 14407
intro 14408
dne 14409
mp 869 14404 14410
intro 14411
mp 1322 14412 2304
intro 14413
mp 1324 14141 14414
intro 14415
gen 14416
gen 14417
mp 1329 13954 14418
intro 14419
spec 1304 1 2304
mp 303 14421 2304
mp 295 14422 2304
intro 14423
intro 14424
intro 14425
gen 14426
gen 14427
gen 14428
mp 1309 14420 14429
intro 14430
mp 280 2304 2408
intro 14432
intro 14433
intro 14434
intro 14435
gen 14436
gen 14437
gen 14438
mp 1303 14431 14439
intro 14440
= 1168 17
imp 14442 89
all 14443
imp 14444 89
= 184 1167
imp 14446 89
all 14447
imp 14448 89
= 696 2646
imp 14450 89
all 14451
imp 14452 89
+ 2646 1
= 14454 5
imp 14455 89
all 14456
imp 14457 89
imp 14458 2504
imp 14453 14459
spec 2517 992 2518
spec 14460 5 14461
= 7 2646
imp 14463 89
all 14464
imp 14465 89
+ 5793 1
= 14467 163
imp 14468 89
all 14469
imp 14470 89
imp 136 14471
imp 453 14472
imp 983 14473
+ 5401 1
= 14475 581
imp 14476 89
all 14477
imp 14478 89
imp 123 14479
imp 477 14480
imp 2381 14481
all 14482
= 14475 163
imp 14484 89
all 14485
imp 14486 89
imp 123 14487
imp 477 14488
imp 983 14489
all 14490
all 14491
spec 1152 51 2304
spec 14492 5 14493
spec 14483 5 14494
spec 14474 5 14495
spec 1011 5 2304
mp 962 14497 2304
mp 956 14496 14498
spec 1289 5 2304
mp 962 14500 2304
mp 477 14499 14501
mp 7584 14502 7586
subst 14466 1330 5 10735 14503
mp 14449 14462 14504
= 2641 17
imp 14506 89
all 14507
imp 14508 89
imp 207 14458
imp 2669 14510
spec 270 992 2304
spec 14511 5 14512
imp 295 310
imp 310 295
imp 14515 89
imp 14514 14516
spec 978 1 2304
spec 977 5 14518
mp 316 14519 2304
mp 962 14520 2304
mp 14514 2304 2304
intro 14522
intro 14523
mp 14517 14521 14524
intro 14525
dne 14526
spec 14166 5 14167
mp 14160 14528 14174
mp 1001 14529 2304
mp 295 14527 14530
subst 1021 1 5 14531 2304
mp 14509 14513 14532
mp 956 2304 2304
intro 14534
intro 14535
mp 961 2304 14536
intro 14537
dne 14538
mp 956 2586 14539
mp 477 2572 14540
mp 2567 14541 2591
intro 14542
mp 1013 14533 14543
mp 14445 14505 14544
mp 2495 2496 14545
intro 14546
intro 14547
gen 14548
intro 14549
gen 14550
mp 1295 14441 14551
intro 14552
spec 2578 1 2583
mp 2576 14554 2585
mp 291 14555 14261
intro 14556
gen 14557
mp 1290 14553 14558
intro 14559
= 163 17
imp 754 89
= 161 1
= 161 583
imp 754 206
= 711 127
imp 14566 89
imp 710 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 760 14572
imp 14573 89
imp 14565 14574
imp 14575 89
imp 754 471
= 162 127
imp 14578 89
imp 710 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 760 14584
imp 14585 89
imp 14577 14586
imp 14587 89
= 142 0
imp 14589 447
+ 2082 1
= 14591 142
imp 14592 89
imp 9080 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 7713 14598
imp 14599 89
imp 14590 14600
imp 14601 89
imp 14589 206
+ 548 1
= 14604 142
imp 14605 89
imp 9080 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 7713 14611
imp 14612 89
imp 14603 14613
imp 14614 89
imp 14615 717
imp 14602 14616
= 547 0
imp 14618 471
= 7 1590
imp 14620 89
all 14621
imp 14622 89
* 827 17
+ 14624 1
= 14625 547
imp 14626 89
imp 14623 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 7762 14632
imp 14633 89
imp 14619 14634
imp 14635 89
imp 14618 206
+ 9807 1
= 14638 547
imp 14639 89
imp 14623 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 7762 14645
imp 14646 89
imp 14637 14647
imp 14648 89
imp 14649 119
imp 14636 14650
all 14651
= 647 827
imp 14653 89
imp 345 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 453 14659
imp 14660 89
imp 645 14661
imp 14662 89
= 1255 827
imp 14664 89
imp 345 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 453 14670
imp 14671 89
imp 1254 14672
imp 14673 89
imp 14674 119
imp 14663 14675
all 14676
all 14677
spec 1271 17 2304
spec 14678 127 14679
spec 14652 5 14680
spec 14617 1 14681
mp 14588 14682 2304
+ 272 0
= 14684 17
imp 14685 89
imp 760 14686
imp 14687 89
imp 14589 471
+ 14317 1
= 14690 142
imp 14691 89
imp 9080 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 7713 14697
imp 14698 89
imp 14689 14699
imp 14700 89
imp 14569 14701
imp 14608 14636
all 14703
= 433 547
imp 14705 89
imp 432 14706
imp 14707 89
imp 14708 14663
all 14709
all 14710
spec 662 17 2304
spec 14711 127 14712
spec 14704 1 14713
spec 14702 0 14714
= 0 127
imp 14716 89
= 2 142
imp 14718 89
all 14719
imp 14720 89
spec 3258 127 3259
spec 112 127 2304
mp 14721 14722 14723
subst 206 0 127 2304 3273
mp 754 2304 14725
intro 14726
mp 14717 14724 14727
mp 760 2304 14728
+ 581 0
= 14730 1
= 1 581
subst 14732 272 2002 4502 4078
+ 2002 0
add0 2002
law 14735
= 14730 11905
refl 14684
law 14738
subst 14737 272 2002 4502 14739
subst 14731 14734 2002 14736 14740
subst 14731 2002 272 14733 14741
subst 14731 272 17 2304 14742
mp 14685 14729 14743
intro 14744
mp 14688 14715 14745
mp 14576 14683 14746
refl 163
law 14748
subst 14564 5 1 14747 14749
subst 14563 272 17 2304 14750
mp 14561 2304 14751
intro 14752
* 0 5
* 0 17
= 14755 1
= 14754 1
= 14754 64
refl 127
law 14759
subst 2375 127 0 2304 14760
refl 48
law 14762
subst 14758 0 127 14761 14763
subst 14757 272 17 2304 14764
= 1 14754
spec 49 1 2304
subst 14766 48 0 14767 14763
spec 49 5 2304
subst 14756 0 48 14768 14769
subst 14756 48 17 14765 14770
= 161 2417
subst 14772 127 0 2304 14749
subst 14563 14754 17 14771 14773
mp 14561 2304 14774
intro 14775
mp 14562 14753 14776
intro 14777
dne 14778
mp 14561 2304 14779
intro 14780
gen 14781
mp 275 2304 14782
intro 14783
dne 14784
intro 14785
intro 14786
gen 14787
gen 14788
gen 14789
mp 1288 14560 14790
intro 14791
mp 655 2304 2304
intro 14793
intro 14794
mp 657 2304 14795
intro 14796
dne 14797
= 0 17
imp 14799 89
= 2 127
imp 14801 89
all 14802
imp 14803 89
spec 3258 17 3259
spec 112 17 2304
mp 14804 14805 14806
subst 206 0 17 2304 3273
mp 447 2304 14808
intro 14809
mp 14800 14807 14810
mp 453 14798 14811
= 162 547
imp 14813 89
imp 710 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 760 14819
imp 14820 89
imp 14577 14821
mp 14820 2304 2304
intro 14823
intro 14824
mp 14822 2304 14825
intro 14826
dne 14827
mp 760 14828 14728
imp 5178 202
+ 701 5
= 14831 547
imp 14832 89
imp 1583 14833
imp 14834 89
= 696 827
imp 14836 89
all 14837
imp 14838 89
+ 13960 17
= 14840 827
imp 14841 89
imp 14839 14842
imp 14843 89
= 14591 827
imp 14845 89
imp 9080 14846
imp 14847 89
imp 8458 718
imp 14849 89
imp 14848 14850
imp 14844 14851
= 675 1590
imp 14853 89
all 14854
imp 14855 89
+ 13983 127
= 14857 1590
imp 14858 89
imp 14856 14859
imp 14860 89
= 14638 1590
imp 14862 89
imp 14623 14863
imp 14864 89
imp 3263 89
imp 8461 14866
imp 14867 89
imp 14865 14868
imp 14861 14869
all 14870
* 1590 827
+ 14872 17
= 14873 1735
imp 14874 89
imp 5503 14875
imp 14876 89
= 7 1735
imp 14878 89
all 14879
imp 14880 89
* 1590 5
+ 14882 1
= 14883 1735
imp 14884 89
imp 14881 14885
imp 14886 89
= 827 5
imp 14888 718
imp 14889 89
imp 14887 14890
imp 14877 14891
all 14892
all 14893
+ 3882 17
= 14895 1768
imp 14896 89
imp 6294 14897
imp 14898 89
= 7 1768
imp 14900 89
all 14901
imp 14902 89
+ 12481 1
= 14904 1768
imp 14905 89
imp 14903 14906
imp 14907 89
imp 14908 720
imp 14899 14909
all 14910
all 14911
all 14912
= 702 2949
imp 14914 89
imp 700 14915
imp 14916 89
= 711 2949
imp 14918 89
imp 710 14919
imp 14920 89
imp 14921 720
imp 14917 14922
all 14923
all 14924
all 14925
all 14926
spec 727 547 2304
spec 14927 142 14928
spec 14913 127 14929
spec 14894 5 14930
spec 14871 17 14931
spec 14852 1 14932
mp 14835 14933 2304
mp 14816 14934 2304
mp 5178 2304 2304
intro 14936
intro 14937
mp 14830 14935 14938
intro 14939
dne 14940
intro 14941
mp 14813 2304 2304
intro 14943
intro 14944
mp 14815 2304 14945
intro 14946
dne 14947
mp 14813 14942 14948
intro 14949
mp 710 2304 2304
intro 14951
intro 14952
mp 14815 2304 14953
intro 14954
dne 14955
mp 710 14950 14956
intro 14957
mp 14816 14958 2304
mp 5178 2304 14959
intro 14960
gen 14961
mp 14818 14829 14962
intro 14963
dne 14964
intro 14965
mp 648 2304 2304
intro 14967
intro 14968
mp 650 2304 14969
intro 14970
dne 14971
mp 648 14966 14972
intro 14973
mp 345 2304 2304
intro 14975
intro 14976
mp 650 2304 14977
intro 14978
dne 14979
mp 345 14974 14980
intro 14981
mp 651 14982 2304
mp 37 2304 14983
intro 14984
gen 14985
mp 653 14812 14986
intro 14987
dne 14988
mp 119 2304 14989
intro 14990
mp 1254 2304 2304
intro 14992
intro 14993
mp 1265 2304 14994
intro 14995
dne 14996
mp 447 14997 2304
subst 310 1 0 14998 2487
mp 645 2304 2304
intro 15000
intro 15001
mp 657 2304 15002
intro 15003
dne 15004
mp 447 15005 2304
subst 717 0 1 14999 15006
mp 119 2304 15007
intro 15008
mp 813 14991 15009
intro 15010
dne 15011
intro 15012
intro 15013
gen 15014
gen 15015
gen 15016
gen 15017
mp 1272 14792 15018
intro 15019
imp 2215 89
imp 15021 89
all 15022
imp 15023 89
= 993 547
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 316 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 2645 89
imp 962 15035
imp 15036 89
spec 15032 5 2304
mp 962 2304 2304
mp 2645 15039 2810
intro 15040
mp 15037 15038 15041
intro 15042
mp 15034 2304 15043
intro 15044
gen 15045
mp 294 2304 15046
intro 15047
dne 15048
intro 15049
mp 295 15050 2604
intro 15051
mp 316 15052 2612
intro 15053
mp 1226 15054 2304
mp 15024 2304 15055
intro 15056
gen 15057
mp 1228 13955 15058
intro 15059
dne 15060
intro 15061
intro 15062
gen 15063
gen 15064
mp 1253 15020 15065
intro 15066
spec 1230 1 2304
mp 309 15068 2304
intro 15069
mp 1230 2304 15070
all 1225
imp 316 304
spec 15073 1 2304
mp 316 15074 2304
mp 295 15075 2304
intro 15076
mp 295 15077 2604
intro 15078
mp 316 15079 2612
intro 15080
mp 1226 15081 2304
mp 89 2304 15082
intro 15083
gen 15084
mp 1228 2304 15085
intro 15086
dne 15087
intro 15088
spec 1239 1 2304
mp 316 15090 2304
subst 267 5 51 2304 2304
mp 877 15091 15092
intro 15093
intro 15094
gen 15095
mp 15072 15089 15096
intro 15097
intro 15098
mp 1241 15071 15099
intro 15100
gen 15101
mp 1245 15067 15102
intro 15103
spec 1236 1 2304
mp 877 15105 2304
mp 308 14264 15106
intro 15107
intro 15108
gen 15109
mp 1240 15104 15110
intro 15111
spec 1234 1 2304
spec 1233 51 15113
mp 877 15114 2304
spec 97 1 2304
mp 97 15115 15116
intro 15117
gen 15118
mp 1237 15112 15119
intro 15120
imp 207 136
imp 280 15122
spec 270 5 2304
spec 15123 1 15124
mp 267 15125 2304
mp 207 15126 2304
mp 123 8477 15127
mp 1013 2566 2304
mp 219 15128 15129
mp 119 2304 15130
intro 15131
subst 119 0 5 2591 2304
intro 15133
= 48 17
imp 15135 89
all 15136
imp 15137 89
spec 250 5 2304
subst 303 1 0 2304 2304
mp 15138 15139 15140
mp 471 15134 15141
subst 310 1 5 15142 2487
mp 119 2304 15143
intro 15144
mp 207 15132 15145
intro 15146
dne 15147
mp 119 2304 15148
intro 15149
subst 717 0 1 3265 2304
intro 15151
spec 250 1 2304
subst 295 5 0 2304 2304
mp 249 15153 15154
mp 206 15152 15155
mp 119 2304 15156
intro 15157
mp 1013 15150 15158
intro 15159
dne 15160
intro 15161
intro 15162
gen 15163
gen 15164
mp 1235 15121 15165
intro 15166
imp 299 1230
all 15168
all 15169
= 7 6
imp 15171 89
all 15172
imp 15173 89
= 7 183
imp 15175 89
all 15176
imp 15177 89
imp 15178 1230
spec 15169 208 2304
spec 15179 1 15180
spec 107 208 2304
mp 15174 15181 15182
gen 15183
intro 15184
all 15179
imp 15169 15186
all 15187
imp 10894 1230
all 15189
ind 15169
mp 15190 15191 10933
spec 1058 1 2304
imp 2481 291
imp 256 15194
spec 225 51 2304
spec 15195 1 15196
mp 206 2304 3274
intro 15198
mp 2569 3262 15199
mp 256 15197 15200
subst 308 51 1 2304 3267
mp 308 2304 15202
intro 15203
mp 2481 15201 15204
mp 291 15193 15205
mp 1030 15206 2304
imp 15073 89
imp 15208 89
all 15209
imp 15210 89
imp 432 1230
spec 15212 1 2304
mp 299 15213 2304
mp 309 15214 2490
imp 498 89
imp 316 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
spec 15219 1 2304
spec 2556 17 2558
mp 295 15223 2304
mp 2554 15224 2304
mp 303 2607 15225
intro 15226
mp 15208 15222 15227
intro 15228
intro 15229
mp 295 15230 2604
intro 15231
mp 316 15232 2612
intro 15233
mp 1226 15234 2304
mp 15221 2304 15235
intro 15236
gen 15237
mp 1228 15215 15238
intro 15239
dne 15240
intro 15241
mp 299 2304 2304
intro 15243
intro 15244
mp 1049 2304 15245
intro 15246
dne 15247
mp 299 15242 15248
intro 15249
mp 1049 2304 14258
intro 15251
dne 15252
mp 291 15250 15253
intro 15254
mp 1050 2304 2304
intro 15256
intro 15257
mp 1052 2304 15258
intro 15259
dne 15260
mp 1050 15255 15261
intro 15262
mp 1052 2304 2601
intro 15264
dne 15265
mp 295 15263 15266
intro 15267
mp 1053 15268 2304
mp 15211 2304 15269
intro 15270
gen 15271
mp 1055 15207 15272
intro 15273
dne 15274
mp 1229 2304 15275
intro 15276
imp 92 89
imp 316 15278
imp 15279 89
spec 1227 1 2304
spec 92 1 2304
mp 92 2607 15282
intro 15283
mp 15280 15281 15284
intro 15285
mp 1229 2304 15286
intro 15287
mp 1030 15277 15288
intro 15289
dne 15290
mp 1229 2304 15291
intro 15292
imp 1224 330
imp 15294 89
spec 1227 286 2304
spec 102 286 2304
subst 329 0 1 3265 15297
mp 329 2313 15298
intro 15299
mp 15295 15296 15300
intro 15301
mp 1229 2304 15302
intro 15303
mp 207 15293 15304
intro 15305
dne 15306
intro 15307
intro 15308
imp 345 1230
spec 15310 1 2304
imp 136 201
imp 1785 15312
spec 10923 5 10924
spec 15313 17 15314
mp 299 15315 2304
spec 6529 17 6530
mp 1632 15317 2304
mp 794 15316 15318
mp 432 15311 15319
intro 15320
gen 15321
mp 15169 15309 15322
intro 15323
gen 15324
intro 15325
gen 15326
mp 15188 15192 15327
mp 15170 15185 15328
mp 1231 15167 15329
intro 15330
= 8 51
imp 15332 89
all 15333
imp 15334 89
imp 1217 89
imp 15335 15336
imp 291 15337
all 15338
* 286 286
= 364 15340
imp 15341 89
all 15342
imp 15343 89
= 364 1076
imp 15345 89
all 15346
imp 15347 89
imp 219 15336
imp 291 15349
all 15350
imp 15351 1224
imp 15348 15352
imp 1213 15353
spec 1208 286 2304
spec 15354 51 15355
= 13875 286
spec 1211 0 2304
refl 286
law 15359
subst 1218 286 13879 13897 15360
subst 13878 13879 286 15361 13911
mp 15357 15358 15362
intro 15363
mp 1213 15356 15364
+ 331 51
= 15366 15340
spec 15342 51 2304
= 15366 1
+ 51 13879
+ 51 15370
= 1 15340
= 15340 1
* 13879 13879
= 15374 1
+ 13879 13879
+ 13879 1
= 15377 13119
spec 11321 51 11322
spec 15378 13879 15379
* 51 13879
+ 15381 15381
= 15382 1
+ 13879 15381
= 15384 15377
= 15381 1
+ 1066 1066
= 15387 1
+ 51 1066
= 15389 252
refl 15389
law 15391
subst 15390 1066 51 11451 15392
+ 1 1066
= 15387 15394
refl 15387
law 15396
subst 15395 1066 51 11451 15397
subst 15388 15389 13879 15393 15398
spec 11458 51 11459
subst 15386 15387 13879 15399 15400
refl 15384
law 15402
subst 15385 15381 13879 15401 15403
+ 1 15381
= 15382 15405
refl 15382
law 15407
subst 15406 15381 13879 15401 15408
subst 15383 15384 15376 15404 15409
* 13879 1
+ 55 55
= 15411 15412
spec 9504 51 9505
spec 15413 13879 15414
subst 15375 15382 15376 15410 15415
subst 15375 15376 15371 15380 15416
* 13879 286
= 15418 15411
refl 15418
law 15420
subst 15419 286 13879 13897 15421
* 1 286
= 15340 15423
refl 15340
law 15425
subst 15424 286 13879 13897 15426
subst 15373 15418 15374 15422 15427
subst 15373 15374 15371 15417 15428
subst 15372 15340 15371 15429 15426
+ 15370 51
= 15431 1
+ 13879 51
+ 51 15433
= 15434 252
spec 15378 51 15379
refl 15434
law 15437
subst 15435 15433 15370 15436 15438
+ 15370 1
+ 51 15377
= 15440 15441
spec 11321 13879 11322
spec 15442 51 15443
subst 15432 15434 15371 15439 15444
= 15366 11900
= 331 1
s 13879
= 1 15433
= 15433 1
s 13904
= 15451 208
refl 15451
law 15453
subst 15452 13904 13879 13906 15454
addS 13879 0
law 15456
subst 15450 15451 15448 15455 15457
refl 15433
law 15459
subst 15449 15433 15448 15458 15460
= 331 208
refl 331
law 15463
subst 15462 286 13879 13897 15464
subst 15447 15448 15433 15461 15465
subst 15447 15433 15370 15436 15466
refl 15366
law 15468
subst 15446 331 15370 15467 15469
subst 15369 15431 15371 15445 15470
subst 15369 15371 15340 15430 15471
mp 15367 15368 15472
intro 15473
mp 15344 15365 15474
= 287 51
imp 15476 89
all 15477
imp 15478 89
spec 196 51 2304
imp 123 291
imp 956 15481
all 15482
spec 140 286 2304
spec 15483 1 15484
spec 15482 51 15485
mp 291 15486 2304
mp 15335 15487 2304
mp 15479 15480 15488
intro 15489
intro 15490
intro 15491
gen 15492
mp 15339 15475 15493
mp 1224 15331 15494
intro 15495
= 1082 142
imp 15497 89
all 15498
imp 15499 89
= 675 1076
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15500 15505
imp 15506 89
imp 15507 123
all 15508
imp 15509 304
imp 291 15510
all 15511
imp 15512 89
imp 956 15513
imp 15514 89
imp 962 15515
imp 15515 962
imp 15517 89
imp 15516 15518
spec 1200 5 2304
mp 15517 2304 2304
intro 15521
intro 15522
mp 15519 15520 15523
intro 15524
dne 15525
imp 1411 15216
imp 291 15527
spec 15528 1 2304
mp 291 15529 2304
imp 2504 89
imp 15531 1411
spec 362 5 2304
spec 15532 1 15533
imp 15507 89
all 15535
spec 1123 17 2304
= 675 142
imp 15538 89
all 15539
imp 15540 89
spec 196 127 2304
* 410 410
+ 15543 1
= 15544 142
imp 15545 89
all 15546
imp 15547 89
= 675 15543
imp 15549 89
all 15550
imp 15551 89
* 674 674
= 2845 15553
imp 15554 89
all 15555
imp 15556 89
+ 15553 1
= 15558 5
imp 15559 89
all 15560
imp 15561 89
= 2845 5
imp 15563 89
all 15564
imp 15565 89
imp 15562 15566
imp 15557 15567
= 3919 17
imp 15569 89
all 15570
imp 15571 89
= 3919 5
imp 15573 89
all 15574
imp 15575 89
imp 123 15576
imp 15572 15577
all 15578
* 183 183
spec 140 410 2304
spec 15579 15580 15581
spec 15568 127 15582
mp 15552 15583 2304
= 15544 992
imp 15585 89
all 15586
imp 15587 89
= 15558 1167
imp 15589 89
all 15590
imp 15591 89
= 1168 5
imp 15593 89
all 15594
imp 15595 89
imp 15596 15562
imp 15592 15597
* 676 676
+ 15599 1
= 15600 17
imp 15601 89
all 15602
imp 15603 89
= 15600 5
imp 15605 89
all 15606
imp 15607 89
imp 123 15608
imp 15604 15609
all 15610
spec 140 15580 2304
spec 15611 2682 15612
spec 15598 127 15613
= 15558 69
imp 15615 89
all 15616
imp 15617 89
imp 2514 15618
imp 2510 15619
= 2845 127
imp 15621 89
all 15622
imp 15623 89
+ 5314 1
= 15625 163
imp 15626 89
all 15627
imp 15628 89
imp 123 15629
imp 15624 15630
all 15631
= 3919 127
imp 15633 89
all 15634
imp 15635 89
* 1834 17
+ 15637 1
= 15638 163
imp 15639 89
all 15640
imp 15641 89
imp 123 15642
imp 15636 15643
all 15644
all 15645
spec 172 183 2304
spec 15646 1 15647
spec 15632 183 15648
spec 15620 1 15649
imp 136 2514
imp 1140 15651
= 2845 17
imp 15653 89
all 15654
imp 15655 89
imp 123 15566
imp 15656 15657
all 15658
spec 140 183 2304
spec 15659 5 15660
spec 15652 1 15661
mp 10920 15662 2304
= 1082 547
imp 15664 89
all 15665
imp 15666 89
= 2845 1076
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15667 15672
imp 15673 89
imp 15674 136
spec 15675 1 2304
mp 15507 15676 2304
mp 123 15663 15677
mp 2504 15650 15678
mp 2504 15679 15678
mp 15588 15614 15680
mp 15500 2304 2304
intro 15682
intro 15683
mp 15506 2304 15684
intro 15685
dne 15686
mp 15500 15681 15687
mp 15548 15584 15688
mp 15541 15542 15689
mp 89 2304 15690
intro 15691
gen 15692
mp 15536 15537 15693
intro 15694
dne 15695
intro 15696
mp 360 15534 15697
mp 219 15530 15698
mp 303 15699 2304
intro 15700
intro 15701
intro 15702
gen 15703
mp 15512 14534 15704
intro 15705
mp 15515 15526 15706
intro 15707
intro 15708
intro 15709
gen 15710
gen 15711
mp 1209 15496 15712
intro 15713
mp 291 2304 14261
imp 1183 89
all 15716
spec 1123 5 2304
imp 2504 1030
imp 983 15719
imp 280 15720
spec 1135 5 2304
spec 15721 17 15722
mp 2554 15723 2304
mp 956 15724 2304
= 696 183
imp 15726 89
all 15727
imp 15728 89
imp 201 2504
imp 15729 15730
spec 2517 208 2518
spec 15731 17 15732
spec 8782 1 8783
imp 15507 136
spec 15735 1 2304
mp 1183 15736 2304
mp 123 15734 15737
mp 188 15733 15738
imp 15507 345
spec 1165 17 2304
mp 983 2304 2304
intro 15742
intro 15743
mp 988 2304 15744
intro 15745
dne 15746
mp 983 15741 15747
spec 15740 1 15748
mp 1183 15749 2304
mp 432 15739 15750
mp 1785 15725 15751
mp 989 15752 2304
mp 89 2304 15753
intro 15754
gen 15755
mp 15717 15718 15756
intro 15757
dne 15758
intro 15759
intro 15760
intro 15761
gen 15762
mp 1192 15715 15763
intro 15764
intro 15765
mp 1196 2304 15766
mp 291 15193 2304
mp 1030 15768 2304
imp 15674 123
all 15770
imp 15771 15216
imp 291 15772
spec 15773 1 2304
spec 1046 1 2304
spec 1045 17 15775
= 64 17
spec 301 5 2304
= 2700 1
subst 15779 59 17 2304 2423
mp 15777 15778 15780
intro 15781
mp 303 15776 15782
spec 2570 17 2571
spec 2578 17 2583
mp 2576 15785 2585
mp 983 15786 2304
mp 453 15784 15787
subst 448 17 0 2304 2690
mp 14799 15788 15789
intro 15790
mp 813 15783 15791
mp 206 15792 3274
intro 15793
mp 2569 3262 15794
mp 256 15197 15795
imp 2504 718
spec 204 5 2304
spec 15797 17 15798
mp 1785 15799 2304
subst 4249 51 1 2488 4269
subst 2416 59 5 15801 2422
subst 717 59 17 2304 15802
mp 755 15800 15803
intro 15804
mp 308 15805 15202
intro 15806
mp 2481 15796 15807
mp 291 15774 15808
= 1168 142
imp 15810 89
all 15811
imp 15812 89
= 14454 547
imp 15814 89
all 15815
imp 15816 89
imp 15817 15675
= 1168 827
imp 15819 89
all 15820
imp 15821 89
= 1082 827
imp 15823 89
all 15824
imp 15825 89
= 3919 1076
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15826 15831
imp 15832 89
imp 15833 123
imp 15822 15834
all 15835
spec 1187 127 2304
spec 15836 5 15837
spec 15818 1 15838
all 649
imp 15840 89
= 1168 646
imp 15842 89
all 15843
imp 15844 89
= 14454 701
imp 15846 89
all 15847
imp 15848 89
+ 701 1
= 15850 5
imp 15851 89
all 15852
imp 15853 89
imp 15854 14458
imp 15849 15855
+ 2656 1
= 15857 17
imp 15858 89
all 15859
imp 15860 89
= 15857 5
imp 15862 89
all 15863
imp 15864 89
imp 123 15865
imp 15861 15866
all 15867
spec 140 992 2304
spec 15868 69 15869
spec 15856 127 15870
= 14454 581
imp 15872 89
all 15873
imp 15874 89
imp 136 15875
imp 11842 15876
= 143 547
imp 15878 89
all 15879
imp 15880 89
= 162 548
imp 15882 89
all 15883
imp 15884 89
imp 123 15885
imp 15881 15886
all 15887
= 2528 127
imp 15889 89
all 15890
imp 15891 89
= 14690 163
imp 15893 89
all 15894
imp 15895 89
imp 123 15896
imp 15892 15897
all 15898
all 15899
spec 172 5 2304
spec 15900 17 15901
spec 15888 5 15902
spec 15877 5 15903
imp 132 89
imp 13583 1464
spec 221 17 2304
spec 15906 5 15907
mp 15905 15908 2304
mp 794 15904 15909
mp 7584 15910 7586
mp 15845 15871 15911
= 646 1
imp 15913 15854
spec 125 69 2304
spec 15914 127 15915
mp 990 15916 2304
mp 15841 15912 15917
mp 15813 15839 15918
mp 15507 15919 2304
intro 15920
gen 15921
mp 15509 15809 15922
mp 303 15923 15782
mp 89 2304 15924
intro 15925
all 15735
spec 15773 5 2304
mp 956 15928 2304
= 14454 142
imp 15930 89
all 15931
imp 15932 89
= 15857 547
imp 15934 89
all 15935
imp 15936 89
imp 15674 1681
imp 15937 15938
spec 15836 17 15837
spec 15939 1 15940
= 14454 646
imp 15942 89
all 15943
imp 15944 89
= 15857 701
imp 15946 89
all 15947
imp 15948 89
imp 15854 15865
imp 15949 15950
+ 3051 1
= 15952 17
imp 15953 89
all 15954
imp 15955 89
= 15952 5
imp 15957 89
all 15958
imp 15959 89
imp 123 15960
imp 15956 15961
all 15962
spec 140 1167 2304
spec 15963 69 15964
spec 15951 127 15965
= 15857 581
imp 15967 89
all 15968
imp 15969 89
imp 1681 15970
imp 8849 15971
= 2528 547
imp 15973 89
all 15974
imp 15975 89
= 14690 548
imp 15977 89
all 15978
imp 15979 89
imp 123 15980
imp 15976 15981
all 15982
= 4583 127
imp 15984 89
all 15985
imp 15986 89
= 14625 163
imp 15988 89
all 15989
imp 15990 89
imp 123 15991
imp 15987 15992
all 15993
all 15994
spec 172 17 2304
spec 15995 17 15996
spec 15983 17 15997
spec 15972 5 15998
mp 10967 15999 11030
mp 132 16000 2304
mp 15945 15966 16001
mp 15841 16002 15917
mp 15933 15941 16003
mp 15507 16004 2304
intro 16005
gen 16006
mp 15927 15929 16007
mp 2554 16008 2304
mp 89 2304 16009
intro 16010
mp 215 15926 16011
intro 16012
dne 16013
mp 89 2304 16014
intro 16015
gen 16016
mp 294 2304 16017
intro 16018
dne 16019
intro 16020
mp 299 16021 15248
intro 16022
mp 291 16023 15253
intro 16024
mp 1050 16025 15261
intro 16026
mp 295 16027 15266
intro 16028
mp 1053 16029 2304
mp 89 2304 16030
intro 16031
gen 16032
mp 1055 15769 16033
intro 16034
dne 16035
intro 16036
dne 16037
intro 16038
mp 1192 2304 2304
intro 16040
intro 16041
mp 1194 2304 16042
intro 16043
dne 16044
mp 1192 16039 16045
intro 16046
mp 1194 2304 14258
intro 16048
dne 16049
mp 291 16047 16050
intro 16051
mp 1195 16052 2304
intro 16053
mp 1197 15767 16054
intro 16055
gen 16056
mp 1201 15714 16057
intro 16058
spec 362 1 2304
spec 361 5 16060
= 696 127
imp 16062 89
all 16063
imp 16064 89
spec 196 17 2304
+ 1076 1
= 16067 127
imp 16068 89
all 16069
imp 16070 89
= 675 15580
imp 16072 89
all 16073
imp 16074 89
+ 15580 1
= 16076 5
imp 16077 89
all 16078
imp 16079 89
imp 16080 2514
imp 16075 16081
spec 15659 12666 15660
spec 16082 17 16083
mp 1180 2304 2304
intro 16085
intro 16086
mp 1182 2304 16087
intro 16088
dne 16089
mp 1180 16084 16090
= 16067 1167
imp 16092 89
all 16093
imp 16094 89
= 16076 2646
imp 16096 89
all 16097
imp 16098 89
imp 14458 16080
imp 16099 16100
= 15544 17
imp 16102 89
all 16103
imp 16104 89
= 15544 5
imp 16106 89
all 16107
imp 16108 89
imp 123 16109
imp 16105 16110
all 16111
spec 140 12666 2304
spec 16112 992 16113
spec 16101 17 16114
= 16076 163
imp 16116 89
all 16117
imp 16118 89
imp 201 16119
imp 1785 16120
+ 12130 1
= 16122 581
imp 16123 89
all 16124
imp 16125 89
imp 123 16126
imp 2500 16127
all 16128
+ 11974 1
= 16130 163
imp 16131 89
all 16132
imp 16133 89
imp 123 16134
imp 1140 16135
all 16136
all 16137
spec 172 208 2304
spec 16138 5 16139
spec 16129 208 16140
spec 16121 5 16141
mp 299 16142 2304
mp 299 16143 2304
mp 16095 16115 16144
mp 1172 16145 2304
mp 16071 16091 16146
mp 16065 16066 16147
intro 16148
mp 1048 16061 16149
intro 16150
intro 16151
gen 16152
gen 16153
gen 16154
mp 1188 16059 16155
intro 16156
imp 1183 432
imp 983 16158
spec 1162 5 2304
spec 16159 1 16160
mp 956 16161 2304
mp 1101 16162 2304
intro 16163
gen 16164
intro 16165
gen 16166
mp 1166 16157 16167
intro 16168
imp 1415 432
spec 358 5 2304
spec 16170 1 16171
spec 1158 5 2304
mp 956 16173 2304
mp 14449 14462 16174
= 1168 992
imp 16176 89
all 16177
imp 16178 89
= 14454 1167
imp 16180 89
all 16181
imp 16182 89
imp 15596 14458
imp 16183 16184
spec 15868 2682 15869
spec 16185 5 16186
= 14454 69
imp 16188 89
all 16189
imp 16190 89
imp 136 16191
imp 132 16192
spec 15900 1 15901
spec 170 5 16194
spec 16193 1 16195
mp 123 16196 2304
mp 123 16197 2304
mp 16179 16187 16198
mp 1094 2304 2304
intro 16200
intro 16201
mp 1100 2304 16202
intro 16203
dne 16204
mp 1094 16199 16205
mp 14445 16175 16206
mp 2495 2496 16207
intro 16208
mp 215 16172 16209
intro 16210
intro 16211
gen 16212
gen 16213
mp 1163 16169 16214
intro 16215
+ 1331 1
= 16217 992
imp 16218 89
all 16219
imp 16220 89
= 7 1331
imp 16222 89
all 16223
imp 16224 89
= 184 5401
imp 16226 89
all 16227
imp 16228 89
= 14475 5
imp 16230 89
all 16231
imp 16232 89
imp 16233 201
imp 16229 16234
s 55
spec 10923 16236 10924
spec 16235 2682 16237
= 208 16236
imp 11899 201
spec 125 208 2304
spec 16240 16236 16241
= 1 1331
= 1331 1
= 1331 208
refl 16236
law 16246
subst 16245 55 1 3428 16247
subst 16244 208 11900 11918 16248
subst 16244 11900 252 11902 16249
subst 16243 16236 252 16250 16247
subst 11899 252 16236 16251 11919
mp 16239 16242 16252
mp 16225 16238 16253
= 14475 1167
imp 16255 89
all 16256
imp 16257 89
imp 15596 16233
imp 16258 16259
= 14467 17
imp 16261 89
all 16262
imp 16263 89
= 14467 5
imp 16265 89
all 16266
imp 16267 89
imp 123 16268
imp 16264 16269
all 16270
spec 140 16236 2304
spec 16271 2682 16272
spec 16260 2682 16273
= 14475 69
imp 16275 89
all 16276
imp 16277 89
imp 123 16278
imp 477 16279
imp 956 16280
spec 14492 1 14493
spec 14491 1 16282
spec 16281 1 16283
mp 291 16284 2304
mp 291 14555 2304
mp 256 16285 16286
mp 107 16287 10880
mp 16221 16274 16288
= 992 1
imp 16290 15596
spec 125 2682 2304
spec 16291 2682 16292
mp 14169 16293 14172
mp 1086 16289 16294
mp 16221 16254 16295
intro 16296
gen 16297
mp 1159 16216 16298
intro 16299
= 1142 11974
imp 16301 89
all 16302
imp 16303 89
= 2084 7240
imp 16305 89
all 16306
imp 16307 89
+ 7240 1
= 16309 5
imp 16310 89
all 16311
imp 16312 89
= 2084 5
imp 16314 89
all 16315
imp 16316 89
imp 16313 16317
imp 16308 16318
= 4412 17
imp 16320 89
all 16321
imp 16322 89
= 4412 5
imp 16324 89
all 16325
imp 16326 89
imp 123 16327
imp 16323 16328
all 16329
spec 140 11267 2304
spec 16330 3002 16331
spec 16319 70 16332
+ 161 51
+ 16334 1
= 16335 11974
imp 16336 89
all 16337
imp 16338 89
= 1142 16334
imp 16340 89
all 16341
imp 16342 89
+ 2082 51
= 2084 16344
imp 16345 89
all 16346
imp 16347 89
+ 16344 1
= 16349 5
imp 16350 89
all 16351
imp 16352 89
imp 16353 16317
imp 16348 16354
+ 163 51
spec 16330 16356 16331
spec 16355 3002 16357
= 11267 16356
= 1141 1
imp 16360 16317
spec 125 11267 2304
spec 16361 16356 16362
= 1 16334
= 16334 1
spec 12164 51 12165
= 16334 11900
refl 16356
law 16368
subst 16367 163 9953 10676 16369
subst 16365 11483 11286 16366 16370
subst 16364 16356 11286 16371 16369
+ 846 51
= 1 16373
= 16373 1
+ 846 0
s 16376
= 16377 208
add0 9953
law 16379
refl 11489
law 16381
subst 16378 11488 9953 16380 16382
addS 9953 0
law 16384
subst 16375 11489 13847 16383 16385
refl 11483
law 16387
subst 16374 11483 13847 16386 16388
= 1141 208
refl 11267
law 16391
subst 16390 163 9953 10676 16392
subst 16360 13847 11483 16389 16393
subst 16360 11483 11286 16366 16394
subst 16360 11286 16356 16372 16395
mp 16359 16363 16396
mp 16343 16358 16397
+ 161 17
+ 16399 1
= 16400 11974
imp 16401 89
all 16402
imp 16403 89
= 16335 16399
imp 16405 89
all 16406
imp 16407 89
+ 2082 127
= 16349 16409
imp 16410 89
all 16411
imp 16412 89
+ 16409 1
= 16414 5
imp 16415 89
all 16416
imp 16417 89
imp 16418 16353
imp 16413 16419
+ 4410 51
+ 16421 1
= 16422 17
imp 16423 89
all 16424
imp 16425 89
= 16422 5
imp 16427 89
all 16428
imp 16429 89
imp 123 16430
imp 16426 16431
all 16432
+ 163 5
spec 140 16356 2304
spec 16433 16434 16435
spec 16420 3002 16436
= 162 161
imp 16438 89
all 16439
imp 16440 89
= 14591 2082
imp 16442 89
all 16443
imp 16444 89
+ 2082 5
= 16349 16446
imp 16447 89
all 16448
imp 16449 89
imp 256 16450
imp 16445 16451
+ 4410 1
= 16453 4410
imp 16454 89
all 16455
imp 16456 89
+ 4410 17
+ 16458 1
+ 4410 5
= 16459 16460
imp 16461 89
all 16462
imp 16463 89
imp 123 16464
imp 16457 16465
all 16466
* 1590 547
+ 16468 1
= 16469 127
imp 16470 89
all 16471
imp 16472 89
+ 16468 17
+ 16474 1
= 16475 150
imp 16476 89
all 16477
imp 16478 89
imp 123 16479
imp 16473 16480
all 16481
all 16482
spec 159 163 2304
spec 16483 163 16484
spec 16467 51 16485
spec 16452 5 16486
spec 107 163 2304
mp 16441 16487 16488
mp 477 16489 2304
mp 16408 16437 16490
= 16434 3002
= 16399 1
imp 16493 16418
spec 125 16434 2304
spec 16494 3002 16495
= 1 11974
subst 16497 3002 12296 12446 12444
+ 9953 5
spec 12164 5 12165
= 16399 42
refl 16434
law 16502
subst 16501 163 9953 10676 16503
subst 16493 16499 12296 16500 16504
subst 16493 12296 3002 16498 16505
mp 16492 16496 16506
mp 16404 16491 16507
mp 16339 16398 16508
mp 16304 16333 16509
= 2845 142
imp 16511 89
all 16512
imp 16513 89
= 16309 581
imp 16515 89
all 16516
imp 16517 89
imp 136 16518
imp 16514 16519
= 3919 547
imp 16521 89
all 16522
imp 16523 89
= 15638 548
imp 16525 89
all 16526
imp 16527 89
imp 123 16528
imp 16524 16529
all 16530
= 6589 127
imp 16532 89
all 16533
imp 16534 89
* 3529 17
+ 16536 1
= 16537 163
imp 16538 89
all 16539
imp 16540 89
imp 123 16541
imp 16535 16542
all 16543
all 16544
spec 172 410 2304
spec 16545 17 16546
spec 16531 5 16547
spec 16520 1 16548
mp 1140 16549 2304
mp 123 16550 2304
mp 16134 16510 16551
intro 16552
intro 16553
intro 16554
gen 16555
gen 16556
gen 16557
gen 16558
mp 1153 16300 16559
intro 16560
imp 718 1030
imp 2213 16562
imp 280 16563
spec 1130 5 2304
spec 16564 1 16565
mp 267 16566 2304
= 51 5
spec 2482 5 2483
mp 956 16569 2304
subst 472 5 51 2304 2590
mp 16568 16570 16571
intro 16572
mp 1126 16567 16573
spec 15797 1 15798
mp 201 16575 2304
mp 202 16574 16576
intro 16577
intro 16578
intro 16579
gen 16580
gen 16581
mp 1136 16561 16582
intro 16583
mp 313 2304 2304
intro 16585
intro 16586
mp 315 2304 16587
intro 16588
dne 16589
spec 312 5 16590
mp 267 16591 2304
mp 1126 16592 2304
mp 119 2304 16593
intro 16594
intro 16595
intro 16596
intro 16597
gen 16598
gen 16599
mp 1131 16584 16600
intro 16601
= 1082 183
imp 16603 89
all 16604
imp 16605 89
= 6235 1076
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16606 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 1123 16616
all 16617
= 1082 0
imp 16619 89
all 16620
imp 16621 89
= 252 1076
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16622 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
ind 1123
spec 16630 0 2304
mp 1073 16634 2304
intro 16635
mp 16632 16633 16636
= 1082 674
imp 16638 89
all 16639
imp 16640 89
+ 1845 1
= 16642 1076
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16641 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 1183 16652
spec 1119 5 2304
spec 16653 1 16654
mp 1101 16655 2304
mp 1117 2304 16656
intro 16657
gen 16658
mp 1122 2304 16659
intro 16660
dne 16661
intro 16662
gen 16663
mp 16618 16637 16664
mp 1124 16602 16665
intro 16666
= 16067 183
imp 16668 89
all 16669
imp 16670 89
* 6541 6541
= 6235 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 16671 16677
imp 16678 89
spec 1115 208 2304
* 1367 1367
= 7 16681
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 16080 16686
imp 16687 89
= 8 15580
imp 16689 89
all 16690
imp 16691 89
imp 16692 13036
imp 16080 16693
spec 229 12666 2304
spec 16694 6 16695
= 1107 5
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 16701 13512
spec 362 6 2304
spec 16702 12666 16703
mp 16611 16704 2304
mp 16671 16696 16705
mp 1098 2304 2304
intro 16707
intro 16708
mp 1100 2304 16709
intro 16710
dne 16711
mp 1098 16706 16712
spec 1089 208 2304
subst 16688 12666 6 16713 16714
mp 16679 16680 16715
intro 16716
mp 1117 2304 16717
intro 16718
spec 1115 1 2304
imp 136 15596
imp 1172 16721
= 14454 17
imp 16723 89
all 16724
imp 16725 89
imp 123 14458
imp 16726 16727
all 16728
spec 140 2682 2304
spec 16729 5 16730
spec 16722 6 16731
mp 1094 16732 16205
spec 117 5 2304
mp 8239 16733 16734
mp 16606 2304 16735
mp 16610 16736 2304
intro 16737
mp 16613 16720 16738
intro 16739
mp 1117 2304 16740
intro 16741
mp 16611 16719 16742
intro 16743
dne 16744
intro 16745
gen 16746
gen 16747
mp 1120 16667 16748
intro 16749
spec 107 2682 2304
mp 1086 2304 16751
spec 1080 1 2304
mp 1080 16752 16753
intro 16754
gen 16755
mp 1090 16750 16756
intro 16757
s 2682
+ 1 1
+ 16759 16760
= 16761 12666
spec 1078 16760 2304
+ 5 5
+ 1074 16764
= 16765 1
= 1 1076
subst 16767 12666 12852 13102 13099
+ 13291 16760
+ 51 992
+ 16770 16764
= 16771 1
+ 2682 16760
+ 51 16773
+ 992 16764
+ 51 16775
= 16776 252
= 16775 1
+ 2682 1
+ 1 16779
+ 992 5
+ 5 16781
= 16782 8
spec 13299 1 13300
refl 16780
law 16785
subst 16783 16779 12850 16784 16786
spec 12883 1 12884
subst 16778 16780 12851 16787 16788
refl 16774
law 16790
subst 16777 16773 12851 16789 16791
+ 16770 1
= 16793 12719
spec 11321 2682 11322
spec 16794 16760 16795
subst 16772 16774 12852 16792 16796
+ 1 16764
= 16765 16798
= 1074 1
= 1 13296
= 13296 1
+ 2682 0
s 16803
+ 992 0
s 16805
= 16806 208
add0 2682
law 16808
refl 16804
law 16810
subst 16807 16803 2682 16809 16811
addS 2682 0
law 16813
subst 16802 16804 16759 16812 16814
refl 13294
law 16816
subst 16801 13294 16759 16815 16817
subst 16800 13294 13291 13301 16818
refl 16761
law 16820
subst 16799 16759 13291 16819 16821
subst 16766 16769 12852 16797 16822
subst 16766 12852 12666 16768 16823
mp 16762 16763 16824
intro 16825
gen 16826
mp 1081 16758 16827
intro 16828
+ 1060 0
= 16830 0
spec 1063 0 2304
= 16830 1
+ 0 0
add0 0
law 16835
= 16830 11905
mul0 0
law 16838
refl 16830
law 16840
subst 16837 1060 0 16839 16841
subst 16833 16834 0 16836 16842
mp 16831 16832 16843
intro 16844
mp 1065 2304 16845
= 13884 1066
spec 1068 0 2304
= 13884 1
subst 16849 51 1066 13748 13888
mp 16847 16848 16850
intro 16851
mp 1070 16846 16852
intro 16853
mp 1073 16829 16854
intro 16855
spec 1042 1 2304
mp 291 16857 2304
mp 1030 16858 2304
imp 432 89
imp 291 16860
imp 16861 89
imp 16862 89
imp 303 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
spec 16866 1 2304
spec 1045 5 15775
mp 295 16870 2304
mp 1013 16871 2593
mp 206 16872 3274
intro 16873
mp 2569 3262 16874
mp 256 15197 16875
mp 2481 16876 15204
mp 291 2304 16877
spec 224 5 11153
mp 219 16879 2594
mp 1031 16880 2304
mp 299 16878 16881
intro 16882
mp 1050 2599 16883
intro 16884
mp 1053 16869 16885
intro 16886
intro 16887
mp 1031 2304 2304
intro 16889
intro 16890
mp 1033 2304 16891
intro 16892
dne 16893
mp 1031 16888 16894
intro 16895
mp 309 2304 2304
intro 16897
intro 16898
mp 1033 2304 16899
intro 16900
dne 16901
mp 309 16896 16902
intro 16903
mp 1034 2304 2304
intro 16905
intro 16906
mp 1036 2304 16907
intro 16908
dne 16909
mp 1034 16904 16910
intro 16911
mp 1036 2304 2601
intro 16913
dne 16914
mp 295 16912 16915
intro 16916
mp 1037 16917 2304
mp 16868 2304 16918
intro 16919
gen 16920
mp 1039 16859 16921
intro 16922
dne 16923
intro 16924
intro 16925
gen 16926
mp 1059 16856 16927
intro 16928
mp 206 2304 15155
intro 16930
intro 16931
intro 16932
gen 16933
gen 16934
mp 1047 16929 16935
intro 16936
imp 472 89
imp 16938 89
imp 309 16939
imp 16940 89
imp 16941 89
imp 303 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
spec 16945 1 2304
mp 1031 16897 2304
intro 16949
mp 1034 2599 16950
intro 16951
mp 1037 16948 16952
intro 16953
mp 16947 2304 16954
intro 16955
dne 16956
intro 16957
intro 16958
gen 16959
mp 313 14256 16960
intro 16961
mp 316 2304 16962
intro 16963
dne 16964
intro 16965
intro 16966
gen 16967
mp 1043 16937 16968
intro 16969
= 696 1167
imp 16971 89
all 16972
imp 16973 89
= 675 2646
imp 16975 89
all 16976
imp 16977 89
imp 14458 2514
imp 16978 16979
spec 15659 992 15660
spec 16980 17 16981
mp 16974 16982 2304
spec 16185 17 16186
imp 432 15216
imp 291 16985
spec 16986 1 2304
spec 1011 1 2304
mp 316 16988 2304
mp 291 16987 16989
mp 299 16990 2304
spec 14166 17 14167
mp 14160 16992 14174
mp 1021 16993 2304
mp 303 16991 16994
intro 16995
mp 1048 16061 16996
mp 123 16196 16997
mp 123 16998 16997
mp 16179 16984 16999
imp 207 15596
imp 14089 17001
spec 270 2682 2304
spec 17002 17 17003
mp 1021 17004 2304
mp 813 17005 2304
mp 1176 17000 17006
mp 1172 16983 17007
mp 16065 16066 17008
intro 17009
intro 17010
gen 17011
intro 17012
intro 17013
intro 17014
gen 17015
gen 17016
mp 1029 16970 17017
intro 17018
intro 14261
gen 17020
mp 1012 17019 17021
intro 17022
imp 303 472
imp 472 303
imp 17025 89
imp 17024 17026
spec 977 17 14518
mp 316 17028 2304
mp 989 17029 2304
mp 17024 2304 2304
intro 17031
intro 17032
mp 17027 17030 17033
intro 17034
dne 17035
mp 303 17036 2304
mp 472 2304 17037
intro 17038
mp 304 14255 17039
mp 923 2304 17040
mp 923 17041 17040
intro 17042
mp 14216 14242 17043
mp 14193 14213 17044
mp 14187 17045 14289
intro 17046
dne 17047
subst 13993 69 127 2304 13995
subst 5179 69 2700 11537 17049
subst 14089 127 2700 17050 2304
mp 14183 17048 17051
mp 1001 2304 17052
intro 17053
subst 15028 1 17 2304 2304
spec 606 1 2304
= 142 208
imp 17057 89
all 17058
spec 213 127 2304
spec 2570 127 2571
spec 2578 127 2583
mp 2576 17062 2585
mp 2381 2304 2304
intro 17064
intro 17065
mp 2384 2304 17066
intro 17067
dne 17068
mp 2381 17063 17069
mp 760 17061 17070
mp 14716 17071 14761
intro 17072
mp 14562 17060 17073
= 581 127
* 581 208
* 127 208
= 17076 17077
* 14317 208
* 142 208
= 17079 17080
= 14317 142
imp 17081 17082
* 3557 208
= 17084 236
= 3557 5
imp 17085 17086
all 17087
spec 244 581 2304
spec 17088 127 17089
spec 17083 1 17090
* 14317 1
= 17092 583
* 14317 547
= 17094 1
* 2656 5
* 3051 17
= 17097 1
spec 9835 127 9836
= 1 13960
refl 701
law 17101
subst 17100 701 547 2304 17102
subst 8469 701 3429 17099 17103
subst 17098 547 3429 17104 2304
* 5 2656
= 1 17097
* 142 4492
* 547 841
= 17109 1
* 4492 142
* 17 550
= 10691 17112
spec 2726 142 2727
spec 17113 142 17114
* 581 142
= 17094 4312
spec 9835 5 9836
refl 17116
law 17119
subst 17117 581 4492 17118 17120
= 1 17094
* 547 70
= 17092 17123
spec 9845 5 9846
spec 17124 142 17125
subst 17122 17116 17108 17126 17120
subst 17110 17116 17111 17121 17127
subst 17110 17111 17106 17115 17128
* 142 581
* 547 14317
= 17131 550
refl 17130
law 17133
subst 17132 581 4492 17118 17134
* 3051 1
* 547 550
= 17136 17137
spec 9845 142 9846
spec 17138 5 17139
subst 17098 17130 17108 17135 17140
subst 17098 17108 17106 17129 17141
refl 17096
law 17143
subst 17107 17096 17106 17142 17144
subst 17095 17111 17106 17115 17121
subst 17095 17106 17096 17145 17146
subst 17095 17096 3429 17105 17147
subst 17093 142 208 2304 17148
mp 17078 17091 17149
mp 17075 2304 17150
intro 17151
gen 17152
mp 17059 17074 17153
intro 17154
dne 17155
mp 273 17056 17156
intro 17157
mp 608 2304 17158
mp 89 2304 17159
intro 17160
gen 17161
mp 2650 17055 17162
intro 17163
dne 17164
intro 17165
dne 17166
mp 1001 2304 17167
intro 17168
mp 16938 17054 17169
intro 17170
dne 17171
intro 17172
intro 17173
intro 17174
intro 17175
intro 17176
gen 17177
gen 17178
gen 17179
gen 17180
mp 1010 17023 17181
intro 17182
mp 956 16569 14539
mp 16568 17184 16571
intro 17185
mp 1126 16592 17186
intro 17187
mp 972 2304 17188
spec 92 5 2304
subst 280 5 1 2304 17190
intro 17191
mp 864 17189 17192
intro 17193
intro 17194
intro 17195
gen 17196
gen 17197
mp 979 17183 17198
intro 17199
imp 4249 89
all 17201
imp 17202 89
spec 868 5 2304
mp 17203 17204 17190
mp 267 17205 2304
mp 1125 17186 17206
intro 17207
intro 17208
mp 964 2304 17209
mp 986 2304 2304
intro 17211
intro 17212
mp 988 2304 17213
intro 17214
dne 17215
spec 985 1 17216
mp 303 17217 2304
mp 309 17218 2304
subst 303 1 17 17219 2304
mp 276 2304 17220
intro 17221
dne 17222
intro 17223
intro 17224
gen 17225
intro 17226
mp 965 17210 17227
intro 17228
intro 17229
gen 17230
gen 17231
mp 971 17200 17232
intro 17233
= 583 701
imp 17235 89
all 17236
imp 17237 89
= 59 13960
imp 17239 89
all 17240
imp 17241 89
imp 17242 867
all 17243
all 14270
imp 17244 17245
imp 17238 17246
imp 831 867
all 17248
imp 869 17249
imp 2436 17250
all 17251
spec 919 17 2304
spec 17252 69 17253
spec 17247 1 17254
mp 14085 17255 14106
mp 941 17256 2304
mp 915 2304 17257
= 272 701
imp 17259 89
all 17260
imp 17261 89
imp 17244 915
imp 17262 17263
imp 869 17245
imp 2427 17265
all 17266
spec 919 5 2304
spec 17267 69 17268
spec 17264 1 17269
mp 14116 17270 14130
mp 941 17271 2304
mp 869 17258 17272
intro 17273
intro 17274
mp 945 2304 17275
imp 939 303
imp 303 939
imp 17278 89
imp 17277 17279
imp 831 308
imp 295 17281
all 17282
imp 17242 498
imp 498 17242
imp 17285 89
imp 17284 17286
imp 17287 89
imp 17283 17288
imp 7766 308
imp 295 17290
all 17291
= 59 14624
imp 17293 89
all 17294
imp 17295 89
imp 17296 295
imp 295 17296
imp 17298 89
imp 17297 17299
imp 17300 89
imp 17292 17301
all 17302
spec 931 127 2304
spec 17303 17 17304
spec 17289 1 17305
imp 303 2358
all 17307
imp 915 869
imp 2554 17309
spec 919 1 2304
spec 918 5 17311
spec 17310 127 17312
mp 295 17313 2304
imp 621 898
all 17315
imp 17249 17283
spec 934 127 2304
spec 17317 5 17318
mp 17316 17319 2304
mp 17308 17314 17320
mp 2360 17306 17321
mp 17277 2304 2304
intro 17323
intro 17324
mp 17280 17322 17325
intro 17326
dne 17327
mp 939 17328 2304
mp 303 14421 17329
mp 295 17330 2304
intro 17331
intro 17332
gen 17333
intro 17334
mp 943 2304 14407
intro 17336
dne 17337
mp 869 17335 17338
intro 17339
mp 915 2304 2304
intro 17341
intro 17342
mp 943 2304 17343
intro 17344
dne 17345
mp 915 17340 17346
intro 17347
mp 944 17348 2304
intro 17349
mp 946 17276 17350
intro 17351
gen 17352
gen 17353
gen 17354
mp 952 17234 17355
intro 17356
gen 14425
intro 17358
gen 17359
gen 17360
mp 935 17357 17361
intro 17362
imp 855 295
imp 295 855
imp 17365 89
imp 17364 17366
spec 14203 1 14212
mp 923 17368 2304
mp 17364 2304 2304
intro 17370
intro 17371
mp 17367 17369 17372
intro 17373
dne 17374
subst 267 69 2700 11537 2304
mp 855 17375 17376
intro 17377
mp 924 2304 17378
spec 13632 17 13634
mp 295 17380 2304
subst 267 2700 69 14128 17381
intro 17382
mp 925 17379 17383
intro 17384
intro 17385
gen 17386
gen 17387
gen 17388
mp 932 17363 17389
intro 17390
= 70 547
imp 17392 89
all 17393
imp 17394 89
imp 3521 267
imp 17395 17396
spec 283 127 2557
spec 17397 17 17398
mp 498 17399 2304
mp 608 17400 2304
mp 303 14421 17401
mp 295 17402 2304
intro 17403
intro 17404
gen 17405
intro 17406
intro 17407
gen 17408
gen 17409
gen 17410
mp 920 17391 17411
intro 17412
= 59 163
imp 17414 89
all 17415
imp 17416 89
imp 303 877
imp 295 17418
all 17419
imp 17420 89
imp 873 17421
imp 17422 89
imp 17423 89
imp 97 17424
imp 17425 89
= 55 127
imp 17427 89
all 17428
imp 17429 89
imp 498 877
imp 303 17431
all 17432
imp 17433 89
imp 17430 17434
imp 17435 89
imp 17436 89
imp 873 17437
imp 17438 89
* 142 51
= 59 17440
imp 17441 89
all 17442
imp 17443 89
imp 939 17444
imp 2364 17445
imp 17439 17446
= 55 142
imp 17448 89
all 17449
imp 17450 89
imp 621 877
imp 498 17452
all 17453
imp 17454 89
imp 17451 17455
imp 17456 89
imp 17457 89
imp 17430 17458
imp 17459 89
= 59 9339
imp 17461 89
all 17462
imp 17463 89
imp 850 17464
imp 855 17465
imp 17460 17466
all 17467
imp 831 498
imp 621 17469
all 17470
imp 17471 89
imp 822 17472
imp 17473 89
imp 17474 89
imp 826 17475
imp 17476 89
imp 845 855
imp 850 17478
imp 17477 17479
all 17480
all 17481
spec 862 1 2304
spec 861 5 17483
spec 17482 51 17484
spec 17468 17 17485
spec 17447 1 17486
spec 888 1 2304
spec 887 5 17488
mp 900 17489 2304
mp 17426 17487 17490
= 2417 70
spec 17415 17 2304
subst 13999 70 2417 11389 14001
mp 17492 17493 17494
intro 17495
mp 17417 17491 17496
mp 904 17497 2304
subst 267 9339 17 10155 17498
intro 17499
mp 905 2304 17500
imp 2550 14146
spec 895 17 13633
spec 17502 5 17503
mp 303 17504 2304
intro 17505
mp 906 17501 17506
intro 17507
intro 17508
gen 17509
gen 17510
gen 17511
mp 913 17413 17512
intro 17513
= 583 646
imp 17515 89
all 17516
imp 17517 89
* 127 64
= 17519 69
spec 17516 64 2304
* 142 2700
= 17522 1
* 272 5
* 581 17
= 17525 2417
refl 17524
law 17527
subst 17526 272 17 2304 17528
= 1 17525
spec 4509 5 4515
subst 17530 17524 17519 17531 17528
subst 17523 17524 69 17529 17532
mp 17520 17521 17533
intro 17534
mp 17518 2304 17535
intro 17536
gen 17537
mp 275 2304 17538
intro 17539
dne 17540
intro 17541
gen 17542
gen 17543
gen 17544
mp 897 17514 17545
intro 17546
spec 97 5 2304
mp 873 2304 17548
mp 97 2304 15116
spec 865 1 2304
spec 864 51 17551
mp 308 17552 14423
intro 17553
intro 17554
gen 17555
mp 880 17550 17556
intro 17557
mp 883 17549 17558
intro 17559
intro 17560
gen 17561
gen 17562
mp 889 17547 17563
intro 17564
gen 17192
gen 17566
mp 866 17565 17567
intro 17568
= 59 3287
imp 17570 89
all 17571
imp 17572 89
= 59 1842
imp 17574 89
all 17575
imp 17576 89
* 142 1590
= 59 17578
imp 17579 89
all 17580
imp 17581 89
= 59 5955
imp 17583 89
all 17584
imp 17585 89
imp 17586 295
imp 17582 17587
all 17588
imp 17589 89
imp 17577 17590
imp 17591 89
imp 17592 89
imp 17573 17593
imp 17594 89
imp 17595 89
all 17596
* 547 1735
= 59 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 499
all 17603
imp 17604 89
imp 295 17605
imp 17606 89
imp 17607 89
imp 17582 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
spec 802 4492 2304
spec 17613 9953 17614
= 70 3429
imp 17616 89
all 17617
imp 17618 89
= 272 1842
imp 17620 89
all 17621
imp 17622 89
= 272 3287
imp 17624 89
all 17625
imp 17626 89
mp 17592 2304 2304
intro 17628
intro 17629
mp 17594 2304 17630
intro 17631
dne 17632
mp 17589 2304 2304
intro 17634
intro 17635
mp 17591 17633 17636
intro 17637
dne 17638
spec 17588 17 17639
= 841 841
spec 17625 547 2304
refl 841
law 17643
mp 17641 17642 17644
intro 17645
mp 17627 17640 17646
= 846 846
spec 17621 142 2304
refl 846
law 17650
mp 17648 17649 17651
intro 17652
mp 17623 17647 17653
= 272 9168
imp 17655 89
all 17656
imp 17657 89
= 70 9168
imp 17659 89
all 17660
imp 17661 89
imp 280 2415
imp 608 17663
imp 267 3521
imp 2436 17665
all 17666
spec 284 17 2304
spec 17667 5 17668
spec 17664 3429 17669
= 272 5955
imp 17671 89
all 17672
imp 17673 89
= 272 17578
imp 17675 89
all 17676
imp 17677 89
= 59 5982
imp 17679 89
all 17680
imp 17681 89
imp 17682 303
imp 17602 17683
= 70 5955
imp 17685 89
all 17686
imp 17687 89
all 17684
imp 17689 89
imp 17688 17690
= 70 17578
imp 17692 89
all 17693
imp 17694 89
imp 17691 89
imp 17696 89
imp 17695 17697
mp 17696 2304 2304
intro 17699
intro 17700
mp 17698 2304 17701
intro 17702
dne 17703
mp 17689 2304 2304
intro 17705
intro 17706
mp 17691 17704 17707
intro 17708
dne 17709
spec 17684 17 17710
mp 17678 17711 2304
mp 17674 17712 2304
mp 276 17670 17713
= 59 9185
imp 17715 89
all 17716
imp 17717 89
= 17092 548
imp 17719 89
all 17720
imp 17721 89
imp 267 17722
* 14624 1
= 17724 9807
imp 17725 89
all 17726
imp 17727 89
imp 267 17728
all 17729
spec 811 127 2304
spec 17730 1 17731
spec 17723 142 17732
imp 7766 831
imp 11004 17734
= 550 827
imp 17736 89
all 17737
imp 17738 89
all 17735
imp 17740 89
imp 17739 17741
= 550 1590
imp 17743 89
all 17744
imp 17745 89
imp 17742 89
imp 17747 89
imp 17746 17748
mp 17747 2304 2304
intro 17750
intro 17751
mp 17749 2304 17752
intro 17753
dne 17754
mp 17740 2304 2304
intro 17756
intro 17757
mp 17742 17755 17758
intro 17759
dne 17760
spec 17735 1 17761
= 4507 17578
imp 17763 89
all 17764
imp 17765 89
imp 14589 89
imp 17722 267
imp 17767 17768
imp 14618 89
imp 17728 267
imp 17770 17771
all 17772
spec 817 127 2304
spec 17773 1 17774
spec 17769 827 17775
mp 14562 17776 2304
subst 14732 272 5 2304 4078
mp 17695 2304 2304
intro 17779
intro 17780
mp 17698 2304 17781
intro 17782
dne 17783
subst 17602 5 272 17778 17784
mp 17766 17777 17785
mp 7766 17762 17786
= 4507 5955
imp 17788 89
all 17789
imp 17790 89
spec 17769 547 17775
mp 14562 17792 2304
mp 17688 2304 2304
intro 17794
intro 17795
mp 17691 17704 17796
intro 17797
dne 17798
subst 17682 5 272 17778 17799
mp 17791 17793 17800
mp 831 17787 17801
mp 621 17733 17802
subst 17718 272 5 2304 17803
mp 17662 17714 17804
mp 17658 2304 17805
intro 17806
gen 17807
mp 279 17654 17808
intro 17809
dne 17810
mp 17619 2304 17811
intro 17812
gen 17813
mp 17597 17615 17814
intro 17815
dne 17816
mp 855 2304 17817
intro 17818
= 1 851
= 2002 0
spec 49 17 2304
subst 17821 0 5 2591 17822
refl 2700
law 17824
subst 17820 2700 0 17823 17825
spec 102 1 2304
subst 267 0 2700 17826 17827
mp 855 2304 17828
intro 17829
mp 1013 17819 17830
intro 17831
dne 17832
intro 17833
intro 17834
intro 17835
gen 17836
gen 17837
gen 17838
gen 17839
gen 17840
mp 863 17569 17841
intro 17842
spec 274 1 2304
mp 14562 17060 2304
* 163 208
= 17846 235
* 161 208
= 17848 17077
= 161 127
imp 17849 17850
* 2082 208
= 17852 236
= 2082 5
imp 17853 17854
all 17855
spec 244 163 2304
spec 17856 17 17857
spec 17851 1 17858
= 12195 272
* 161 547
= 17861 1
* 701 5
* 13960 17
= 17864 1
spec 9835 17 9836
subst 17865 161 846 17866 2304
= 1 17864
* 9168 17
= 17869 1
* 127 4492
* 142 841
= 17872 1
* 9953 142
spec 12185 142 12186
* 163 142
= 17861 4312
refl 17876
law 17878
subst 17877 163 9953 10676 17879
= 1 17861
spec 12197 142 12198
subst 17881 17876 17871 17882 17879
subst 17873 17876 17874 17880 17883
subst 17873 17874 9976 17875 17884
* 127 581
* 142 14317
= 17887 583
refl 17886
law 17889
subst 17888 581 4492 17118 17890
= 9804 9852
spec 4513 142 4514
spec 17892 5 17893
subst 17870 17886 17871 17891 17894
subst 17870 17871 9976 17885 17895
= 17864 2417
refl 17863
law 17898
subst 17897 701 3429 17099 17899
subst 17865 11422 9976 17896 17900
subst 17868 17863 9976 17901 17899
subst 17862 17874 9976 17875 17880
subst 17862 9976 17863 17902 17903
subst 17862 17863 846 17867 17904
subst 17860 142 208 2304 17905
mp 17847 17859 17906
mp 14561 2304 17907
intro 17908
gen 17909
mp 17059 17845 17910
intro 17911
dne 17912
mp 264 17844 17913
intro 17914
mp 276 2304 17915
intro 17916
gen 17917
mp 807 2304 17918
intro 17919
dne 17920
intro 17921
intro 17922
gen 17923
gen 17924
gen 17925
mp 818 17843 17926
intro 17927
= 10654 161
imp 17929 89
all 17930
imp 17931 89
spec 17930 1 2304
= 17863 1
* 142 163
= 17935 583
refl 11674
law 17937
subst 17936 70 5 2304 17938
= 1 17935
= 17935 1
* 127 2417
* 142 9953
= 17943 1
* 1 646
* 5 701
= 17946 59
refl 17945
law 17948
subst 17947 646 851 10348 17949
* 2002 17
spec 4495 17 4496
* 272 17
* 581 127
= 17954 2002
refl 17953
law 17956
subst 17955 272 2002 4502 17957
= 1 17954
spec 4509 17 4515
subst 17959 17953 17942 17960 17957
subst 17944 17953 17951 17958 17961
subst 17944 17951 17945 17952 17962
subst 17944 17945 9955 17950 17963
subst 17936 70 2417 11389 17938
subst 17941 17942 9955 17964 17965
subst 17940 11674 9955 17966 17938
= 11422 1
* 17 2002
= 17871 1
* 2417 127
spec 11381 127 11382
* 70 127
= 17876 4499
refl 17973
law 17975
subst 17974 70 2417 11389 17976
= 1 17876
spec 2725 127 11394
subst 17978 17973 17969 17979 17976
subst 17970 17973 17971 17977 17980
subst 17970 17971 9955 17972 17981
= 17886 272
refl 11402
law 17984
subst 17983 272 2002 4502 17985
spec 10194 1 10197
subst 17968 11402 17969 17986 17987
subst 17968 17969 9955 17982 17988
= 17863 64
refl 804
law 17991
subst 17990 646 851 10348 17992
subst 17934 10279 9955 17989 17993
subst 17934 9955 11674 17967 17994
subst 17934 11674 163 17939 17995
mp 805 17933 17996
intro 17997
mp 17932 2304 17998
intro 17999
gen 18000
mp 266 2304 18001
intro 18002
dne 18003
intro 18004
gen 18005
gen 18006
gen 18007
mp 812 17928 18008
intro 18009
imp 621 499
all 18011
imp 18012 89
imp 295 18013
imp 18014 89
imp 18015 89
imp 498 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 10967 18021
imp 8792 797
all 18023
spec 800 5 2304
spec 18024 5 18025
spec 18022 1 18026
mp 7584 18027 7586
gen 18028
gen 18029
mp 803 18010 18030
intro 18031
= 25 410
imp 18033 89
all 18034
imp 18035 89
imp 18036 797
all 18037
all 18038
imp 800 18039
all 18040
= 25 0
imp 18042 89
all 18043
imp 18044 89
imp 18045 797
all 18046
all 18047
ind 800
imp 303 393
all 18050
imp 18051 89
imp 92 18052
imp 18053 89
imp 18054 89
imp 295 18055
imp 18056 89
spec 795 1 2304
imp 303 303
imp 295 18059
all 18060
imp 18061 89
imp 17203 18062
imp 18063 89
imp 18064 89
imp 267 18065
imp 18066 89
spec 391 5 2304
mp 18045 18068 2304
subst 472 5 0 18069 2590
spec 401 1 2304
subst 18067 0 5 18070 18071
mp 18057 18058 18072
intro 18073
intro 18074
gen 18075
gen 18076
mp 18048 18049 18077
imp 447 310
= 454 17
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 432 18084
imp 18085 89
imp 453 18086
imp 18087 89
imp 18079 18088
imp 18089 89
imp 18090 89
all 18091
spec 493 1 2304
spec 492 5 18093
imp 784 89
all 18095
imp 18096 89
imp 638 89
all 18098
imp 7847 797
imp 7981 797
all 18101
spec 18102 1 2304
spec 18100 17 18103
spec 322 127 11155
= 128 674
imp 18106 89
all 18107
imp 18108 89
spec 11844 410 11845
mp 18087 2304 2304
intro 18111
intro 18112
mp 18089 2304 18113
intro 18114
dne 18115
mp 453 18116 14811
mp 432 2304 2304
intro 18118
intro 18119
mp 18085 18117 18120
intro 18121
dne 18122
mp 432 18110 18123
mp 18109 18124 2304
mp 10945 18105 18125
mp 1464 18104 18126
imp 831 622
all 18128
imp 18129 89
imp 498 18130
imp 18131 89
imp 18132 89
imp 621 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
spec 18136 1 2304
= 17 127
imp 14589 18140
+ 550 127
= 18142 142
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 700 18147
imp 18148 89
imp 7713 18149
imp 18150 89
imp 18141 18151
imp 18152 89
imp 831 295
imp 498 18154
all 18155
imp 18156 89
imp 621 18157
imp 18158 89
imp 18159 89
imp 303 18160
imp 18161 89
imp 18162 18135
imp 18153 18163
= 5 142
imp 14618 18165
+ 9813 17
= 18167 547
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 1728 18172
imp 18173 89
imp 7762 18174
imp 18175 89
imp 18166 18176
imp 18177 89
imp 7766 295
imp 303 18179
all 18180
imp 18181 89
imp 831 18182
imp 18183 89
imp 18184 89
imp 295 18185
imp 18186 89
imp 7766 18154
all 18188
imp 18189 89
imp 621 18190
imp 18191 89
imp 18192 89
imp 831 18193
imp 18194 89
imp 18187 18195
imp 18178 18196
all 18197
= 827 0
imp 18199 755
+ 12470 17
= 18201 127
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 1955 18206
imp 18207 89
imp 11000 18208
imp 18209 89
imp 18200 18210
imp 18211 89
imp 11004 295
imp 303 18213
all 18214
imp 18215 89
imp 7766 18216
imp 18217 89
imp 18218 89
imp 295 18219
imp 18220 89
imp 11004 508
all 18222
imp 18223 89
imp 303 18224
imp 18225 89
imp 18226 89
imp 7766 18227
imp 18228 89
imp 18221 18229
imp 18212 18230
all 18231
all 18232
spec 789 127 2304
spec 18233 17 18234
spec 18198 5 18235
spec 18164 1 18236
mp 776 18237 2304
mp 638 18238 2304
mp 784 18139 18239
intro 18240
mp 18138 2304 18241
intro 18242
gen 18243
mp 18099 18127 18244
intro 18245
dne 18246
mp 18097 2304 18247
intro 18248
gen 18249
mp 18092 18094 18250
intro 18251
dne 18252
mp 797 2304 18253
intro 18254
subst 18067 0 5 2591 18071
mp 18057 18058 18256
intro 18257
mp 797 2304 18258
intro 18259
mp 1013 18255 18260
intro 18261
dne 18262
intro 18263
gen 18264
gen 18265
intro 18266
gen 18267
mp 18041 18078 18268
mp 801 18032 18269
intro 18270
imp 621 18154
all 18272
imp 18273 89
imp 621 18274
imp 18275 89
imp 18276 89
imp 498 18277
imp 18278 89
imp 18279 18135
imp 831 499
all 18281
imp 18282 89
imp 295 18283
imp 18284 89
imp 18285 89
imp 621 18286
imp 18287 89
imp 303 18154
all 18289
imp 18290 89
imp 621 18291
imp 18292 89
imp 18293 89
imp 295 18294
imp 18295 89
imp 18288 18296
all 18297
spec 519 17 2304
spec 18298 127 18299
spec 18280 1 18300
+ 142 550
= 559 18302
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
+ 142 9807
+ 547 9813
= 18310 18311
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18162 18279
imp 18318 18319
+ 547 14882
+ 127 12470
= 18321 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 621 18179
all 18330
imp 18331 89
imp 831 18332
imp 18333 89
imp 18334 89
imp 498 18335
imp 18336 89
imp 18337 18187
imp 18329 18338
all 18339
+ 142 12481
+ 127 12503
= 18341 18342
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 498 18213
all 18350
imp 18351 89
imp 7766 18352
imp 18353 89
imp 18354 89
imp 303 18355
imp 18356 89
imp 18357 18221
imp 18349 18358
all 18359
all 18360
spec 643 127 2304
spec 18361 5 18362
spec 18340 17 18363
spec 18320 1 18364
imp 14589 448
+ 550 5
= 18367 142
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
imp 710 18372
imp 18373 89
imp 7713 18374
imp 18375 89
imp 18366 18376
imp 18377 89
+ 17 9807
= 18379 18311
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18378 18386
imp 471 2375
= 478 547
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 299 18393
imp 18394 89
imp 477 18395
imp 18396 89
imp 18388 18397
imp 18398 89
+ 827 272
= 535 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18399 18407
all 18408
spec 752 17 2304
spec 18409 127 18410
spec 18387 5 18411
mp 776 18412 2304
mp 18309 18365 18413
mp 638 18414 2304
mp 630 18301 18415
intro 18416
intro 18417
gen 18418
gen 18419
gen 18420
gen 18421
mp 790 18271 18422
intro 18423
imp 1266 89
all 18425
imp 14708 89
all 18427
imp 18428 89
imp 477 18429
imp 18430 89
imp 664 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
spec 672 17 2304
spec 18436 5 18437
+ 547 583
= 582 18439
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
spec 18444 1 2304
+ 5 70
* 17 0
+ 127 18449
= 18448 18450
spec 744 0 2304
= 535 1
+ 163 17
= 18454 1
* 127 0
+ 142 18456
= 1 18457
= 18457 1
= 18457 143
mul0 17
law 18461
refl 18450
law 18463
subst 18460 18449 0 18462 18464
subst 18459 4300 127 10312 18465
subst 18458 18450 127 18466 18464
= 5 127
imp 447 18468
+ 272 17
= 18470 142
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
imp 1785 18475
imp 18476 89
imp 453 18477
imp 18478 89
imp 18469 18479
imp 18480 89
imp 14822 89
imp 754 2375
+ 583 5
= 18484 547
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 345 18489
imp 18490 89
imp 760 18491
imp 18492 89
imp 18483 18493
imp 18494 89
imp 18495 1256
imp 18482 18496
= 14690 827
imp 18498 89
imp 9080 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 7713 18504
imp 18505 89
imp 14689 18506
imp 18507 89
imp 14589 8423
= 18367 827
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 710 18514
imp 18515 89
imp 7713 18516
imp 18517 89
imp 18509 18518
imp 18519 89
imp 18520 712
imp 18508 18521
all 18522
= 647 1590
imp 18524 89
imp 345 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 453 18530
imp 18531 89
imp 645 18532
imp 18533 89
imp 447 8181
= 454 1590
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 432 18540
imp 18541 89
imp 453 18542
imp 18543 89
imp 18535 18544
imp 18545 89
= 433 827
imp 18546 18547
imp 18534 18548
all 18549
all 18550
spec 740 127 2304
spec 18551 17 18552
spec 18523 1 18553
spec 18497 5 18554
mp 1266 18555 2304
mp 18481 18556 2304
subst 18455 127 18450 18467 18557
+ 2417 5
= 1 18454
= 18454 42
refl 478
law 18562
subst 18561 70 2417 11389 18563
subst 18560 478 18559 18564 18563
+ 5 2417
spec 8667 2417 8668
= 535 25
refl 18448
law 18569
subst 18568 70 2417 11389 18570
subst 18453 18566 18559 18567 18571
subst 18453 18559 478 18565 18572
subst 18453 478 18450 18558 18573
mp 18451 18452 18574
intro 18575
mp 746 18447 18576
intro 18577
mp 18446 2304 18578
intro 18579
gen 18580
mp 18426 18438 18581
intro 18582
dne 18583
intro 18584
gen 18585
gen 18586
gen 18587
mp 753 18424 18588
intro 18589
imp 754 447
= 15850 547
imp 18592 89
imp 710 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 760 18598
imp 18599 89
imp 18591 18600
imp 18601 89
imp 18495 651
imp 18602 18603
imp 760 18604
imp 18520 715
imp 18508 18606
imp 7713 18607
all 18608
imp 18547 89
imp 432 18610
imp 18611 89
imp 18546 18612
imp 18534 18613
imp 453 18614
all 18615
all 18616
spec 734 127 2304
spec 18617 17 18618
spec 18609 5 18619
spec 18605 1 18620
mp 453 18621 14811
mp 658 18622 2304
mp 465 18623 2304
mp 434 2304 2304
intro 18625
intro 18626
mp 436 18624 18627
intro 18628
dne 18629
mp 434 2304 18630
intro 18631
= 1525 1
mp 449 2304 2304
intro 18634
intro 18635
mp 464 2304 18636
intro 18637
dne 18638
mp 447 18639 2304
spec 3 1 2304
= 1525 13
= 646 2417
subst 18643 17 0 2304 13995
subst 15913 14754 0 14769 18644
refl 433
law 18646
subst 18642 69 0 18645 18647
subst 18633 2 1 18641 18648
subst 18633 1 127 18640 18649
mp 434 2304 18650
intro 18651
mp 813 18632 18652
intro 18653
dne 18654
intro 18655
intro 18656
gen 18657
gen 18658
gen 18659
gen 18660
mp 741 18590 18661
intro 18662
mp 453 14798 2304
= 1525 142
imp 18665 89
imp 764 18666
imp 18667 89
= 765 547
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 764 18673
imp 18674 89
imp 700 18670
imp 18676 89
+ 13960 1
= 18678 827
imp 18679 89
imp 9080 18680
imp 18681 89
imp 755 89
imp 3263 18683
= 14604 827
imp 18685 89
imp 9080 18686
imp 18687 89
= 142 5
imp 18689 718
imp 18690 89
imp 18688 18691
imp 14844 18692
spec 14871 1 14931
spec 18693 17 18694
mp 14835 18695 2304
mp 18677 18696 2304
mp 755 2304 2304
intro 18698
intro 18699
mp 18684 18697 18700
intro 18701
dne 18702
subst 18682 5 17 18703 2304
intro 18704
mp 700 2304 2304
mp 18669 18706 2304
intro 18707
mp 18677 18705 18708
mp 706 2304 18709
intro 18710
gen 18711
mp 18671 2304 18712
intro 18713
dne 18714
intro 18715
mp 18672 2304 2304
intro 18717
intro 18718
mp 18674 2304 18719
intro 18720
dne 18721
mp 18672 18716 18722
intro 18723
mp 764 2304 2304
intro 18725
intro 18726
mp 18674 2304 18727
intro 18728
dne 18729
mp 764 18724 18730
intro 18731
imp 754 18165
imp 760 18675
imp 18734 89
imp 18733 18735
mp 18734 2304 2304
intro 18737
intro 18738
mp 18736 2304 18739
intro 18740
dne 18741
mp 760 18742 2304
mp 18675 18732 18743
intro 18744
mp 648 18745 14972
intro 18746
mp 345 18747 14980
intro 18748
mp 651 18749 2304
mp 18668 2304 18750
intro 18751
gen 18752
mp 653 18664 18753
intro 18754
dne 18755
intro 18756
intro 18757
intro 18758
gen 18759
gen 18760
gen 18761
gen 18762
mp 735 18663 18763
intro 18764
= 547 208
imp 18766 89
all 18767
spec 403 142 2304
imp 2514 256
imp 8857 18770
spec 2581 183 2582
spec 18771 142 18772
imp 112 408
spec 190 0 2304
spec 18774 17 18775
mp 14804 18776 14806
mp 8853 18773 18777
intro 18706
intro 18779
mp 705 2304 18780
intro 18781
dne 18782
mp 700 18778 18783
mp 7713 18769 18784
= 142 17
imp 716 89
imp 18786 18787
imp 18788 89
= 675 6
imp 18790 89
all 18791
imp 18792 89
* 208 142
+ 18794 127
= 18795 827
imp 18796 89
imp 18793 18797
imp 18798 89
* 208 17
+ 18800 5
= 18801 827
imp 18802 89
imp 188 18803
imp 18804 89
imp 7284 13488
imp 7135 18806
spec 229 142 2304
spec 18807 17 18808
+ 10902 17
= 18810 1590
+ 58 142
= 18812 1590
imp 18813 1464
imp 18811 18814
imp 15729 18815
= 675 410
imp 18817 89
all 18818
imp 18819 89
+ 12128 127
= 18821 1735
+ 12637 547
= 18823 1735
imp 18824 219
imp 18822 18825
imp 18820 18826
all 18827
= 2845 674
imp 18829 89
all 18830
imp 18831 89
+ 3002 142
= 18833 1768
= 1633 1768
imp 18835 219
imp 18834 18836
imp 18832 18837
all 18838
all 18839
= 682 3188
= 685 3188
imp 18842 219
imp 18841 18843
imp 680 18844
all 18845
all 18846
all 18847
all 18848
spec 694 827 2304
spec 18849 1 18850
spec 8542 5 18851
spec 18840 127 18852
spec 18828 17 18853
spec 18816 142 18854
mp 188 18855 2304
mp 18802 18856 2304
mp 18796 18857 2304
mp 15892 18809 18858
= 2845 183
imp 18860 89
all 18861
imp 18862 89
+ 8686 142
= 18864 1590
+ 58 17
= 18866 1590
imp 18867 7284
imp 18865 18868
imp 18863 18869
= 3919 410
imp 18871 89
all 18872
imp 18873 89
+ 12128 547
= 18875 1735
+ 12637 127
= 18877 1735
imp 18878 219
imp 18876 18879
imp 18874 18880
all 18881
= 6589 674
imp 18883 89
all 18884
imp 18885 89
+ 3002 827
= 18887 1768
imp 18888 18836
imp 18886 18889
all 18890
all 18891
spec 8542 127 18851
spec 18892 5 18893
spec 18882 142 18894
spec 18870 17 18895
mp 18793 18896 2304
mp 18796 18897 2304
mp 18802 18898 2304
mp 8796 18859 18899
mp 18786 2304 18900
+ 18794 5
= 18795 18902
= 8456 42
imp 18904 18786
spec 8463 5 8464
spec 18905 18794 18906
= 18864 1
= 18810 18866
subst 8423 142 17 18900 8425
refl 18801
law 18911
subst 18909 17 142 18910 18912
= 1 18810
subst 18914 18801 827 2304 18912
subst 6630 18801 18902 18913 18915
subst 18908 827 18902 18916 2304
mp 18903 18907 18917
mp 716 18901 18918
intro 18919
intro 18920
mp 18802 2304 2304
intro 18922
intro 18923
mp 18804 2304 18924
intro 18925
dne 18926
mp 18802 18921 18927
intro 18928
mp 188 2304 2304
intro 18930
intro 18931
mp 18804 2304 18932
intro 18933
dne 18934
mp 188 18929 18935
intro 18936
+ 2002 17
= 18938 1590
imp 18939 89
imp 2504 18940
imp 18941 89
subst 18942 547 208 2304 2304
mp 18805 18937 18943
intro 18944
mp 18796 2304 2304
intro 18946
intro 18947
mp 18798 2304 18948
intro 18949
dne 18950
mp 18796 18945 18951
intro 18952
mp 18793 2304 2304
intro 18954
intro 18955
mp 18798 2304 18956
intro 18957
dne 18958
mp 18793 18953 18959
intro 18960
+ 4312 142
= 18962 1590
imp 18963 89
imp 15566 18964
imp 18965 89
subst 18966 547 208 2304 2304
mp 18799 18961 18967
mp 18789 2304 18968
intro 18969
gen 18970
mp 18768 18785 18971
intro 18972
dne 18973
intro 18974
intro 18975
gen 18976
gen 18977
gen 18978
gen 18979
gen 18980
gen 18981
mp 728 18765 18982
intro 18983
s 8467
+ 18985 1
= 18986 8467
imp 18987 89
all 18988
imp 18989 89
spec 196 682 2304
+ 8486 1
= 18992 8467
imp 18993 89
all 18994
imp 18995 89
= 18986 8486
imp 18997 89
all 18998
imp 18999 89
+ 5667 547
s 19001
+ 19002 1
+ 15637 142
= 19003 19004
imp 19005 89
all 19006
imp 19007 89
+ 19004 1
= 19009 5
imp 19010 89
all 19011
imp 19012 89
= 19003 5
imp 19014 89
all 19015
imp 19016 89
imp 19013 19017
imp 19008 19018
* 3529 142
+ 19020 827
s 19021
+ 19022 1
= 19023 17
imp 19024 89
all 19025
imp 19026 89
= 19023 5
imp 19028 89
all 19029
imp 19030 89
imp 123 19031
imp 19027 19032
all 19033
s 682
spec 140 19035 2304
spec 19034 685 19036
spec 19019 682 19037
+ 5314 676
+ 19039 1
= 19040 8486
imp 19041 89
all 19042
imp 19043 89
= 18986 19039
imp 19045 89
all 19046
imp 19047 89
+ 5667 1834
= 19003 19049
imp 19050 89
all 19051
imp 19052 89
+ 19049 1
= 19054 5
imp 19055 89
all 19056
imp 19057 89
imp 19058 19017
imp 19053 19059
+ 681 674
spec 19034 19061 19036
spec 19060 685 19062
+ 5314 674
+ 19064 1
= 19065 19039
imp 19066 89
all 19067
imp 19068 89
= 18986 19064
imp 19070 89
all 19071
imp 19072 89
+ 5667 676
= 19003 19074
imp 19075 89
all 19076
imp 19077 89
+ 19074 1
= 19079 5
imp 19080 89
all 19081
imp 19082 89
imp 19083 19017
imp 19078 19084
+ 681 410
spec 19034 19086 19036
spec 19085 19061 19087
= 19035 19086
= 18985 1
imp 19090 19017
spec 125 19035 2304
spec 19091 19086 19092
= 1 19064
addS 681 127
law 19095
refl 19086
law 19097
subst 19094 19086 19035 19096 19098
mp 19089 19093 19099
mp 19073 19088 19100
= 15625 5314
imp 19102 89
all 19103
imp 19104 89
+ 5667 1
= 19106 5667
imp 19107 89
all 19108
imp 19109 89
+ 5667 5
= 19079 19111
imp 19112 89
all 19113
imp 19114 89
imp 15566 19115
imp 19110 19116
+ 19020 1
= 19118 19020
imp 19119 89
all 19120
imp 19121 89
+ 19020 17
+ 19123 1
+ 19020 5
= 19124 19125
imp 19126 89
all 19127
imp 19128 89
imp 123 19129
imp 19122 19130
all 19131
+ 6703 1
= 19133 127
imp 19134 89
all 19135
imp 19136 89
+ 6703 17
+ 19138 1
= 19139 150
imp 19140 89
all 19141
imp 19142 89
imp 123 19143
imp 19137 19144
all 19145
all 19146
spec 159 681 2304
spec 19147 681 19148
spec 19132 410 19149
spec 19117 674 19150
spec 107 681 2304
mp 19105 19151 19152
mp 680 19153 2304
mp 19069 19101 19154
mp 19048 19063 19155
+ 1975 1
= 19157 8486
imp 19158 89
all 19159
imp 19160 89
= 19040 1975
imp 19162 89
all 19163
imp 19164 89
= 19054 15637
imp 19166 89
all 19167
imp 19168 89
= 15638 5
imp 19170 89
all 19171
imp 19172 89
imp 19173 19058
imp 19169 19174
+ 19020 3529
+ 19176 1
= 19177 17
imp 19178 89
all 19179
imp 19180 89
= 19177 5
imp 19182 89
all 19183
imp 19184 89
imp 123 19185
imp 19181 19186
all 19187
spec 140 19061 2304
spec 19188 684 19189
spec 19175 685 19190
* 676 183
+ 19192 1
= 19193 1975
imp 19194 89
all 19195
imp 19196 89
= 19040 19192
imp 19198 89
all 19199
imp 19200 89
* 1834 410
= 19054 19202
imp 19203 89
all 19204
imp 19205 89
+ 19202 1
= 19207 5
imp 19208 89
all 19209
imp 19210 89
imp 19211 19058
imp 19206 19212
* 674 6
spec 19188 19214 19189
spec 19213 684 19215
= 19061 19214
= 19039 1
imp 19218 19058
spec 125 19061 2304
spec 19219 19214 19220
= 1 19192
mulS 674 5
law 19223
refl 19214
law 19225
subst 19222 19214 19061 19224 19226
mp 19217 19221 19227
mp 19201 19216 19228
= 19207 2128
imp 19230 89
all 19231
imp 19232 89
imp 2504 19233
imp 5666 19234
= 6589 3529
imp 19236 89
all 19237
imp 19238 89
= 16537 3530
imp 19240 89
all 19241
imp 19242 89
imp 123 19243
imp 19239 19244
all 19245
= 6602 127
imp 19247 89
all 19248
imp 19249 89
* 3594 17
+ 19251 1
= 19252 163
imp 19253 89
all 19254
imp 19255 89
imp 123 19256
imp 19250 19257
all 19258
all 19259
spec 172 674 2304
spec 19260 674 19261
spec 19246 6 19262
spec 19235 1 19263
mp 5662 19264 5700
mp 201 19265 2304
mp 19197 19229 19266
mp 19165 19191 19267
= 685 685
spec 19159 17 2304
mp 19269 19270 8600
intro 19271
mp 19161 19268 19272
mp 19044 19156 19273
mp 19000 19038 19274
= 685 682
= 8486 1
imp 19277 19013
spec 125 685 2304
spec 19278 682 19279
= 1 8467
refl 682
law 19282
subst 19281 682 547 2304 19283
subst 19277 547 682 19284 2304
mp 19276 19280 19285
mp 18996 19275 19286
mp 18990 18991 19287
intro 19288
spec 358 1 2304
spec 357 5 19290
mp 2230 19291 2304
mp 201 19289 19292
intro 19293
dne 19294
intro 19295
intro 19296
intro 19297
gen 19298
gen 19299
gen 19300
gen 19301
gen 19302
gen 19303
mp 695 18984 19304
intro 19305
= 433 142
imp 19307 89
imp 432 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 256 19316
spec 445 5 2304
spec 19317 1 19318
mp 256 19319 15200
imp 18426 89
imp 715 89
all 19322
imp 19323 89
imp 760 19324
imp 19325 89
imp 14565 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
spec 19329 5 2304
imp 651 18602
imp 715 18508
all 19334
imp 18612 18534
all 19336
all 19337
spec 662 127 2304
spec 19338 17 19339
spec 19335 5 19340
spec 19333 1 19341
mp 437 19342 2304
mp 658 19332 19343
intro 19344
mp 19331 2304 19345
intro 19346
gen 19347
mp 439 2304 19348
intro 19349
dne 19350
mp 19321 2304 19351
intro 19352
gen 19353
mp 442 19320 19354
intro 19355
dne 19356
mp 671 2304 19357
intro 19358
= 0 0
imp 206 19360
* 5 0
+ 19362 1
= 19363 17
imp 19364 89
imp 299 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 256 19370
imp 19371 89
imp 19361 19372
imp 19373 89
spec 669 0 2304
intro 3273
mp 19361 2304 19376
spec 2570 1 2571
mp 256 19378 2304
mp 2568 19379 3265
intro 19380
dne 19381
intro 19382
mp 19371 19377 19383
intro 19384
mp 19374 19375 19385
intro 19386
mp 671 2304 19387
intro 19388
mp 207 19359 19389
intro 19390
dne 19391
gen 19392
gen 19393
mp 673 19306 19394
intro 19395
imp 201 256
imp 13619 19397
spec 2581 208 2582
spec 19398 17 19399
spec 18774 1 18775
mp 112 19401 3261
mp 408 19400 19402
mp 436 2304 18120
intro 19404
dne 19405
mp 432 19403 19406
mp 453 15784 19407
mp 14799 19408 15789
intro 19409
dne 19410
intro 19411
mp 645 2304 19412
spec 652 1 2304
mp 437 19414 2304
intro 19415
intro 19416
mp 655 19413 19417
intro 19418
intro 19419
gen 19420
gen 19421
gen 19422
gen 19423
mp 663 19396 19424
intro 19425
+ 127 69
+ 0 70
= 19427 19428
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
spec 545 1 2304
spec 544 5 19436
+ 142 69
= 19438 19428
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
+ 142 70
= 19427 19446
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
all 19451
imp 19452 89
+ 142 163
+ 547 272
= 19454 19455
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
+ 547 163
+ 17 272
= 19463 19464
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
= 19454 19464
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19471 19478
imp 19462 19479
+ 547 581
= 19481 593
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
= 19481 584
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 591 19495
imp 19488 19496
all 19497
spec 579 1 2304
spec 578 5 19499
spec 19498 17 19500
spec 19480 0 19501
+ 127 70
= 19438 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
= 535 19455
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19471 19517
spec 603 1 2304
spec 602 17 19519
spec 19518 5 19520
+ 547 9807
+ 17 9813
= 19522 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 19471
imp 17395 19531
= 272 827
imp 19533 89
all 19534
imp 19535 89
+ 127 14882
+ 17 12470
= 19537 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 19545 591
imp 19536 19546
all 19547
spec 613 1 2304
spec 612 127 19549
spec 19548 17 19550
spec 19532 5 19551
mp 627 2304 2304
intro 19553
intro 19554
mp 629 2304 19555
intro 19556
dne 19557
mp 498 2304 2304
intro 19559
intro 19560
mp 626 19558 19561
intro 19562
dne 19563
mp 498 19552 19564
mp 558 19565 2304
mp 19510 19521 19566
mp 19453 19502 19567
spec 616 1 2304
spec 615 17 19569
mp 303 2304 2304
intro 19571
intro 19572
mp 629 2304 19573
intro 19574
dne 19575
mp 303 19570 19576
mp 19445 19568 19577
mp 19435 19437 19578
mp 295 2304 19579
mp 498 2304 19564
imp 831 303
imp 621 19582
all 19583
imp 19584 89
imp 17395 19585
imp 19586 89
imp 19587 89
imp 2550 19588
mp 19587 2304 2304
intro 19590
intro 19591
mp 19589 2304 19592
intro 19593
dne 19594
mp 19584 2304 2304
intro 19596
intro 19597
mp 19586 19595 19598
intro 19599
dne 19600
spec 19583 1 19601
+ 547 69
= 19603 19428
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
spec 544 127 19436
= 19603 19446
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
+ 827 163
= 19619 19455
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
= 19619 19464
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19471 19633
imp 19626 19634
+ 1590 581
= 19636 593
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
= 19636 584
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 591 19650
imp 19643 19651
all 19652
spec 578 127 19499
spec 19653 17 19654
spec 19635 0 19655
+ 547 70
= 19438 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
spec 19518 127 19520
= 70 827
imp 19666 89
all 19667
imp 19668 89
= 18321 19538
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 19471
imp 19669 19677
= 272 1590
imp 19679 89
all 19680
imp 19681 89
+ 127 12481
+ 17 12503
= 19683 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 591
imp 19682 19692
all 19693
spec 612 142 19549
spec 19694 17 19695
spec 19678 127 19696
mp 621 19697 2304
+ 142 9813
= 19522 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
+ 827 14882
= 19707 19538
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
+ 17 14882
+ 827 12470
= 19715 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19714 19723
+ 17 12481
= 19725 18342
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19691 19732
all 19733
spec 603 142 2304
spec 19734 127 19735
spec 19724 17 19736
mp 19706 19737 2304
mp 18318 19698 19738
mp 19664 19665 19739
mp 19618 19656 19740
mp 303 19570 2304
mp 19445 19741 19742
mp 19610 19611 19743
mp 498 19602 19744
mp 621 19745 2304
intro 19746
intro 19747
gen 19748
mp 632 19581 19749
intro 19750
mp 635 19580 19751
intro 19752
intro 19753
intro 19754
gen 19755
gen 19756
gen 19757
gen 19758
mp 644 19426 19759
intro 19760
+ 0 583
= 582 19762
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
+ 17 18456
= 19770 536
imp 19771 89
all 19772
imp 19773 89
spec 19767 0 2304
+ 5 18449
= 19776 19428
spec 19772 1 2304
= 19770 1
= 163 1
+ 0 163
= 1 19781
= 19781 1
+ 0 2417
spec 3 2417 2304
= 19781 2
refl 19428
law 19787
subst 19786 70 2417 11389 19788
subst 19783 19784 2417 19785 19789
subst 19782 19428 2417 19790 19788
subst 19780 2417 19428 19791 11389
subst 13999 70 5 2304 14001
subst 717 70 19428 19792 19793
= 19770 25
refl 19776
law 19796
subst 19795 18449 0 18462 19797
subst 19779 11875 5 11879 19798
subst 19779 5 19428 19794 19799
mp 19777 19778 19800
intro 19801
mp 19774 19775 19802
intro 19803
mp 19769 2304 19804
intro 19805
gen 19806
mp 266 2304 19807
intro 19808
dne 19809
intro 19810
gen 19811
gen 19812
mp 617 19761 19813
intro 19814
+ 127 9813
= 18310 19816
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
+ 142 12470
= 18321 19824
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
+ 827 12481
+ 547 12503
= 19832 19833
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
* 1590 646
+ 547 19841
= 19842 19824
imp 19843 89
all 19844
imp 19845 89
spec 19838 69 2304
* 827 69
+ 142 19848
* 827 70
+ 127 19850
= 19849 19851
spec 19844 70 2304
= 19842 1
* 14624 5
+ 142 19855
* 3827 17
+ 547 19857
= 19858 1
+ 547 14624
= 19860 1
= 18310 1
+ 127 17724
* 3827 5
+ 142 19864
= 19865 1
* 1 5180
+ 19867 127
* 1590 163
+ 142 19869
= 1 19870
= 19870 1
+ 127 19867
spec 9730 19867 9731
= 19870 143
= 19869 1
* 827 2417
* 1590 9953
= 19878 1
* 1 14624
* 5 3827
= 19881 59
spec 12471 17 12472
refl 19880
law 19884
subst 19882 14624 5180 19883 19885
* 4365 17
* 1803 1
* 5 12470
= 19888 19889
spec 85 827 2713
spec 19890 17 19891
* 9813 17
* 14882 127
= 19894 2002
spec 12471 1 12472
refl 19893
law 19897
subst 19895 9813 4365 19896 19898
= 1 19894
* 14882 1
* 1590 59
= 19901 19902
spec 12485 1 12486
spec 19903 17 19904
subst 19900 19893 19877 19905 19898
subst 19879 19893 19887 19899 19906
subst 19879 19887 19880 19892 19907
subst 19879 19880 19867 19886 19908
= 19869 12470
refl 19850
law 19911
subst 19910 70 2417 11389 19912
subst 19876 19877 19867 19909 19913
refl 19851
law 19915
subst 19875 19850 19867 19914 19916
subst 19872 19873 19868 19874 19917
subst 19871 19851 19868 19918 19916
= 19865 143
= 19864 1
* 5180 1
* 3318 5
= 19923 1
* 17 4365
* 127 1803
= 19926 1
* 2417 827
spec 11381 827 11382
* 70 827
* 163 1590
= 19931 4388
refl 19930
law 19933
subst 19932 70 2417 11389 19934
= 1 19931
spec 2725 827 11394
subst 19936 19930 19925 19937 19934
subst 19927 19930 19928 19935 19938
subst 19927 19928 19867 19929 19939
* 17 9813
* 127 14882
= 19942 272
refl 19941
law 19944
subst 19943 9813 4365 19896 19945
* 3318 1
* 127 12470
= 19947 19948
spec 10195 827 10196
spec 19949 1 19950
subst 19924 19941 19925 19946 19951
subst 19924 19925 19867 19940 19952
= 19864 64
refl 17724
law 19955
subst 19954 14624 5180 19883 19956
subst 19921 19922 19867 19953 19957
refl 19863
law 19959
subst 19920 17724 19867 19958 19960
subst 19866 19873 19868 19874 19961
subst 19866 19868 19851 19919 19962
+ 142 64
= 18310 19964
= 1 3827
refl 14624
law 19967
subst 19966 14624 547 2304 19968
refl 551
law 19970
subst 19965 547 14624 19969 19971
subst 19862 19863 19851 19963 19972
subst 19861 551 19851 19973 2304
+ 547 2417
= 19858 19975
refl 19856
law 19977
subst 19976 14624 547 2304 19978
subst 19859 549 19851 19974 19979
* 5 5180
+ 19981 142
= 1 19858
+ 142 19981
spec 4573 19981 4574
= 19858 2528
= 19857 1
* 5180 5
* 3318 17
= 19989 1
* 17 1882
* 127 9253
= 19992 1
* 2700 827
spec 11403 827 11404
* 69 827
* 646 1590
= 19997 4388
refl 19996
law 19999
subst 19998 69 2700 11537 20000
= 1 19997
spec 11675 827 11676
subst 20002 19996 19991 20003 20000
subst 19993 19996 19994 20001 20004
subst 19993 19994 19981 19995 20005
* 17 9807
* 1590 17
* 127 20008
= 20009 272
spec 12471 5 12472
refl 20007
law 20012
subst 20010 9807 1882 20011 20013
spec 19949 5 19950
subst 19990 20007 19991 20014 20015
subst 19990 19991 19981 20006 20016
= 19857 2417
refl 19855
law 20019
subst 20018 14624 5180 19883 20020
subst 19987 19988 19981 20017 20021
subst 19986 19855 19981 20022 19978
subst 19859 19984 19982 19985 20023
subst 19983 19856 19982 20024 19978
= 19842 2528
= 19841 1
* 827 2700
* 1590 851
= 20029 1
* 5 14624
* 17 3827
= 20032 70
refl 20031
law 20034
subst 20033 14624 5180 19883 20035
* 1882 17
* 9253 1
* 17 12470
= 20038 20039
spec 2726 827 2727
spec 20040 17 20041
* 9807 17
* 20008 127
= 20044 2002
refl 20043
law 20046
subst 20045 9807 1882 20011 20047
= 1 20044
* 20008 1
* 1590 70
= 20050 20051
spec 12485 5 12486
spec 20052 17 20053
subst 20049 20043 20028 20054 20047
subst 20030 20043 20037 20048 20055
subst 20030 20037 20031 20042 20056
subst 20030 20031 19981 20036 20057
= 19841 12470
refl 19848
law 20060
subst 20059 69 2700 11537 20061
subst 20027 20028 19981 20058 20062
refl 19849
law 20064
subst 20026 19848 19981 20063 20065
subst 19854 19984 19982 19985 20066
subst 19854 19982 19856 20025 20067
subst 19854 19856 19851 19980 20068
mp 19852 19853 20069
intro 20070
mp 19846 19847 20071
intro 20072
mp 19840 2304 20073
intro 20074
gen 20075
mp 554 2304 20076
intro 20077
dne 20078
mp 19831 2304 20079
intro 20080
gen 20081
mp 557 2304 20082
intro 20083
dne 20084
mp 19823 2304 20085
intro 20086
gen 20087
mp 607 2304 20088
intro 20089
dne 20090
intro 20091
intro 20092
gen 20093
gen 20094
gen 20095
gen 20096
mp 614 19815 20097
intro 20098
spec 18316 1 2304
= 584 582
spec 18304 5 2304
+ 142 14317
= 1 20103
refl 582
law 20105
subst 20104 582 584 2304 20106
mp 20101 20102 20107
intro 20108
mp 18306 20100 20109
intro 20110
mp 18318 2304 20111
intro 20112
gen 20113
mp 587 2304 20114
intro 20115
dne 20116
mp 18309 2304 20117
intro 20118
gen 20119
mp 590 2304 20120
intro 20121
dne 20122
intro 20123
gen 20124
gen 20125
gen 20126
mp 604 20099 20127
intro 20128
= 19522 19816
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
= 19707 19824
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
+ 1590 12481
= 20144 19833
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
* 1768 5
+ 1735 20152
* 1768 1
+ 827 20154
= 20153 20155
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
* 1735 148
+ 1590 20163
= 20164 19833
imp 20165 89
all 20166
imp 20167 89
spec 20160 150 2304
* 1590 150
+ 827 20170
* 1590 25
+ 142 20172
= 20171 20173
spec 20166 25 2304
= 20164 1
+ 827 3827
+ 20177 14882
* 1735 142
+ 1590 20179
* 1735 17
+ 20180 20181
= 20182 1
+ 547 20008
+ 20184 14882
+ 827 3882
+ 20186 20181
= 20187 1
+ 18321 20008
+ 827 20181
+ 20190 3882
= 20191 1
+ 19824 20008
+ 547 12481
+ 20194 3882
= 20195 1
+ 9253 142
+ 4388 20197
* 1735 150
+ 547 20199
= 1 20200
= 20200 1
+ 4388 9253
+ 142 20203
* 127 1735
+ 1956 20205
+ 547 20206
= 20207 1
+ 142 9253
+ 4388 20209
+ 547 20205
+ 1956 20211
+ 1956 1
= 20212 20213
spec 4573 9253 4574
refl 20210
law 20216
subst 20214 20209 20197 20215 20217
+ 547 20213
+ 1956 2528
= 20219 20220
spec 4586 4388 4587
spec 20221 9253 20222
subst 20208 20210 20198 20218 20223
= 20200 2528
= 20199 1
* 1590 42
+ 5 127
* 1735 20228
= 20229 1
+ 12470 20008
+ 12481 3882
= 20232 1
+ 4388 20008
+ 1956 3882
= 20235 20213
= 12503 6276
spec 66 1590 2304
spec 20237 17 20238
refl 20234
law 20240
subst 20236 20008 9253 20239 20241
+ 1 3882
= 20232 20243
spec 20237 1 20238
refl 20231
law 20246
subst 20244 12470 4388 20245 20247
subst 20233 20234 20203 20242 20248
* 1735 8
+ 12481 12503
= 20250 20251
* 1768 8
+ 20152 20154
= 20253 20254
all 20255
spec 74 1590 2304
spec 20256 1 20257
spec 20252 17 20258
subst 20230 20231 20203 20249 20259
= 20199 12503
spec 4595 1 4596
refl 20172
law 20263
subst 20261 25 42 20262 20264
subst 20226 20227 20203 20260 20265
refl 20173
law 20267
subst 20225 20172 20203 20266 20268
subst 20202 20204 20198 20224 20269
subst 20201 20173 20198 20270 20268
+ 4388 142
+ 20272 9253
+ 1956 547
+ 20274 20205
= 20275 1
+ 20274 1
= 20277 20220
* 17 1768
+ 20279 5
+ 20280 1
+ 20279 8
= 20281 20282
all 20283
spec 23 4388 2304
spec 20284 142 20285
spec 20278 9253 20286
subst 20276 20210 20198 20218 20287
+ 20272 20008
+ 20274 3882
= 20290 20277
refl 20289
law 20292
subst 20291 20008 9253 20239 20293
= 20195 20243
= 20194 1
+ 142 4388
spec 4573 4388 4574
= 20194 2528
refl 19824
law 20300
subst 20299 12470 4388 20245 20301
subst 20296 20297 20272 20298 20302
refl 20193
law 20304
subst 20295 19824 20272 20303 20305
subst 20196 20289 20273 20294 20306
subst 20196 20273 20198 20288 20307
subst 20196 20198 20173 20271 20308
= 20191 20243
refl 20189
law 20311
subst 20310 18321 19824 2304 20312
subst 20192 20193 20173 20309 20313
+ 9253 547
+ 1803 20315
= 1 20191
+ 1803 547
+ 20318 9253
* 17 1735
+ 20320 827
+ 20321 20205
= 20322 1
+ 547 9253
+ 1803 20324
+ 827 20205
+ 20320 20326
+ 20320 1
= 20327 20328
spec 9445 9253 9446
refl 20325
law 20331
subst 20329 20324 20315 20330 20332
+ 20321 1
+ 20320 4583
= 20334 20335
+ 4762 5
+ 20337 1
+ 4762 8
= 20338 20339
all 20340
spec 23 1803 2304
spec 20341 547 20342
spec 20336 9253 20343
subst 20323 20325 20316 20333 20344
+ 20318 20008
+ 20321 3882
= 20347 20334
refl 20346
law 20349
subst 20348 20008 9253 20239 20350
= 20190 1
+ 547 1803
spec 9445 1803 9446
= 20190 4583
spec 20237 5 20238
refl 18321
law 20357
subst 20355 14882 1803 20356 20358
subst 20352 20353 20318 20354 20359
subst 20310 18321 20318 20360 20312
subst 20192 20346 20319 20351 20361
subst 20192 20319 20316 20345 20362
subst 20317 20189 20316 20363 20312
+ 20315 1803
+ 20205 827
+ 20366 20320
= 20367 1
+ 9253 20318
+ 20205 20328
+ 20205 1
+ 20320 20371
= 20370 20372
* 142 1768
+ 20374 8
+ 20374 1
+ 5 20376
= 20375 20377
all 20378
spec 34 9253 2304
spec 20379 1803 20380
spec 20373 547 20381
+ 9253 20353
+ 827 20320
+ 20205 20384
= 20385 20371
refl 20383
law 20387
subst 20386 20353 20318 20354 20388
+ 20366 1
+ 20205 4583
= 20390 20391
+ 20374 5
+ 20393 1
= 20394 20375
all 20395
spec 23 9253 2304
spec 20396 547 20397
spec 20392 1803 20398
subst 20368 20383 20369 20389 20399
subst 20368 20369 20316 20382 20400
+ 20315 14882
+ 20366 20181
= 20403 20390
refl 20402
law 20405
subst 20404 14882 1803 20356 20406
+ 1 20181
= 20187 20408
= 20186 1
= 20186 4583
refl 20184
law 20412
subst 20411 20008 9253 20239 20413
subst 20410 20324 20315 20330 20414
refl 20185
law 20416
subst 20409 20184 20315 20415 20417
subst 20188 20402 20365 20407 20418
subst 20188 20365 20316 20401 20419
subst 20188 20316 20189 20364 20420
subst 20188 20189 20173 20314 20421
= 20182 20408
refl 20178
law 20424
subst 20423 20177 20184 2304 20425
subst 20183 20185 20173 20422 20426
+ 3318 827
+ 1803 20428
= 1 20182
+ 20428 1803
* 142 1735
+ 20432 1590
+ 20433 20320
= 20434 1
+ 1803 827
+ 3318 20436
+ 20432 20328
+ 20432 1
+ 20320 20439
= 20438 20440
* 547 1768
+ 20442 8
+ 20442 1
+ 5 20444
= 20443 20445
all 20446
spec 34 3318 2304
spec 20447 1803 20448
spec 20441 827 20449
+ 827 1803
+ 3318 20451
+ 1590 20320
+ 20432 20453
= 20454 20439
+ 1 1590
= 5495 20456
spec 15 827 2304
spec 20457 1803 20458
refl 20452
law 20460
subst 20455 20451 20436 20459 20461
+ 20433 1
+ 20432 5495
= 20463 20464
+ 20442 5
+ 20466 1
= 20467 20443
all 20468
spec 23 3318 2304
spec 20469 827 20470
spec 20465 1803 20471
subst 20435 20452 20437 20462 20472
subst 20435 20437 20429 20450 20473
+ 20428 14882
+ 20433 20181
= 20476 20463
refl 20475
law 20478
subst 20477 14882 1803 20356 20479
= 20180 1
+ 827 3318
spec 20457 3318 20458
= 20180 5495
spec 20237 127 20238
refl 20177
law 20486
subst 20484 3827 3318 20485 20487
subst 20481 20482 20428 20483 20488
subst 20423 20177 20428 20489 20425
subst 20183 20475 20431 20480 20490
subst 20183 20431 20429 20474 20491
subst 20430 20178 20429 20492 20425
+ 1803 3318
+ 827 20494
+ 20320 20432
+ 1590 20496
= 20497 1
+ 1803 20482
+ 1590 20432
+ 20320 20500
= 20501 20328
refl 20499
law 20503
subst 20502 20482 20428 20483 20504
+ 1590 20328
+ 20320 5495
= 20506 20507
+ 1735 8
+ 5 5504
= 20509 20510
all 20511
spec 34 827 2304
spec 20512 1803 20513
spec 20508 3318 20514
subst 20498 20499 20429 20505 20515
= 20164 5495
= 20163 1
* 1590 20228
* 1735 4559
= 20520 1
+ 14882 3827
+ 20181 20179
= 20523 1
+ 1803 3827
+ 20320 20179
= 20526 20328
refl 20525
law 20528
subst 20527 3827 3318 20485 20529
+ 1 20179
= 20523 20531
refl 20522
law 20533
subst 20532 14882 1803 20356 20534
subst 20524 20525 20494 20530 20535
* 1735 25
+ 20181 12503
= 20537 20538
spec 20256 5 20257
spec 20539 127 20540
subst 20521 20522 20494 20536 20541
= 20163 12503
spec 9730 5 9731
refl 20170
law 20545
subst 20543 150 20228 20544 20546
subst 20518 20519 20494 20542 20547
refl 20171
law 20549
subst 20517 20170 20494 20548 20550
subst 20176 20495 20429 20516 20551
subst 20176 20429 20178 20493 20552
subst 20176 20178 20173 20427 20553
mp 20174 20175 20554
intro 20555
mp 20168 20169 20556
intro 20557
mp 20162 2304 20558
intro 20559
gen 20560
mp 19827 2304 20561
intro 20562
dne 20563
mp 20151 2304 20564
intro 20565
gen 20566
mp 19830 2304 20567
intro 20568
dne 20569
mp 20143 2304 20570
intro 20571
gen 20572
mp 554 2304 20573
intro 20574
dne 20575
mp 20136 2304 20576
intro 20577
gen 20578
mp 557 2304 20579
intro 20580
dne 20581
intro 20582
intro 20583
gen 20584
gen 20585
gen 20586
gen 20587
mp 580 20129 20588
intro 20589
+ 127 161
= 583 20591
imp 20592 89
all 20593
imp 20594 89
= 583 161
imp 20596 89
all 20597
imp 20598 89
= 550 4647
imp 20600 89
all 20601
imp 20602 89
= 550 142
imp 20604 89
all 20605
imp 20606 89
imp 20603 20607
imp 3521 20608
= 9813 5
imp 20610 89
all 20611
imp 20612 89
= 9813 18
imp 20614 89
all 20615
imp 20616 89
= 9813 17
imp 20618 89
all 20619
imp 20620 89
imp 20617 20621
imp 20613 20622
all 20623
spec 533 127 2304
spec 20624 17 20625
spec 20609 163 20626
= 163 163
spec 20597 5 2304
mp 20628 20629 14749
intro 20630
mp 20599 20627 20631
= 272 535
spec 20593 1 2304
= 1 20591
refl 535
law 20636
subst 20635 535 536 2304 20637
+ 0 581
= 1 20639
= 20639 1
+ 0 2002
spec 3 2002 2304
= 20639 2
refl 536
law 20645
subst 20644 272 2002 4502 20646
subst 20641 20642 2002 20643 20647
subst 20640 536 2002 20648 20646
subst 3646 2002 536 20649 4502
subst 3646 536 535 20638 20650
mp 20633 20634 20651
intro 20652
mp 20595 20632 20653
mp 608 2304 20654
intro 20655
gen 20656
mp 539 2304 20657
intro 20658
dne 20659
mp 276 2304 20660
intro 20661
gen 20662
mp 542 2304 20663
intro 20664
dne 20665
intro 20666
gen 20667
gen 20668
mp 546 20590 20669
intro 20670
= 272 9294
imp 20672 89
all 20673
imp 20674 89
= 583 18
imp 20676 89
all 20677
imp 20678 89
imp 20679 2415
imp 2427 20680
= 550 18
imp 20682 89
all 20683
imp 20684 89
imp 20685 3521
imp 2436 20686
all 20687
spec 528 17 2304
spec 20688 1 20689
spec 20681 5 20690
mp 280 20691 2304
subst 2415 8 13 9542 2304
mp 20675 20692 20693
intro 20694
intro 20695
gen 20696
gen 20697
gen 20698
mp 534 20671 20699
intro 20700
+ 127 17
= 583 20702
imp 20703 89
all 20704
= 550 127
imp 20706 89
all 20707
imp 20708 89
+ 142 127
+ 20710 1
= 20711 142
imp 20712 89
all 20713
imp 20714 89
spec 102 142 2304
subst 20613 0 17 15789 20716
intro 20717
= 128 0
imp 20719 89
all 20720
imp 20721 89
spec 391 17 2304
+ 127 142
+ 20724 1
+ 0 142
= 20725 20726
imp 20727 89
all 20728
imp 20729 89
+ 0 5
= 4648 20731
imp 20732 89
all 20733
imp 20734 89
= 143 0
imp 20736 89
all 20737
imp 20738 89
imp 20735 20739
+ 1555 1
= 20741 18
imp 20742 89
all 20743
imp 20744 89
imp 20745 2532
all 20746
spec 181 17 2304
spec 20747 0 20748
spec 20740 127 20749
= 20711 20726
imp 20751 89
all 20752
imp 20753 89
= 20725 20710
imp 20755 89
all 20756
imp 20757 89
+ 142 547
+ 20759 1
+ 547 142
= 20760 20761
imp 20762 89
all 20763
imp 20764 89
+ 20761 1
= 20766 5
imp 20767 89
all 20768
imp 20769 89
= 20760 5
imp 20771 89
all 20772
imp 20773 89
imp 20770 20774
imp 20765 20775
+ 0 127
+ 547 827
+ 20778 1
= 20779 17
imp 20780 89
all 20781
imp 20782 89
= 20779 5
imp 20784 89
all 20785
imp 20786 89
imp 123 20787
imp 20783 20788
all 20789
+ 17 127
spec 140 20791 2304
spec 20790 20702 20792
spec 20776 20777 20793
= 20791 20702
= 20724 1
imp 20796 20774
spec 125 20791 2304
spec 20797 20702 20798
= 1 20710
spec 9730 17 9731
refl 20702
law 20802
subst 20800 20702 20791 20801 20803
mp 20795 20799 20804
mp 20758 20794 20805
= 143 20726
imp 20807 89
all 20808
imp 20809 89
= 20766 547
imp 20811 89
all 20812
imp 20813 89
imp 2536 20770
imp 20814 20815
+ 827 547
+ 20817 1
= 20818 17
imp 20819 89
all 20820
imp 20821 89
= 20818 5
imp 20823 89
all 20824
imp 20825 89
imp 123 20826
imp 20822 20827
all 20828
spec 140 20702 2304
spec 20829 127 20830
spec 20816 20777 20831
mp 20715 20832 2304
= 127 20777
spec 8836 20777 8837
= 1 20726
spec 3 127 2304
refl 20777
law 20838
subst 20836 20777 127 20837 20839
mp 20834 20835 20840
mp 20810 20833 20841
mp 20754 20806 20842
mp 20730 20750 20843
mp 20722 20723 20844
mp 447 20718 20845
intro 20846
all 14606
imp 20848 89
= 20711 548
imp 20850 89
all 20851
imp 20852 89
= 20766 14624
imp 20854 89
all 20855
imp 20856 89
= 14625 5
imp 20858 89
all 20859
imp 20860 89
imp 20861 20770
imp 20857 20862
spec 20829 583 20830
spec 20863 127 20864
= 20702 583
= 20710 1
imp 20867 20770
spec 125 20702 2304
spec 20868 583 20869
= 1 548
refl 583
law 20872
subst 20871 583 20702 2304 20873
mp 20866 20870 20874
mp 20853 20865 20875
all 14692
imp 20877 89
= 14604 14317
imp 20879 89
all 20880
imp 20881 89
= 14625 3557
imp 20883 89
all 20884
imp 20885 89
+ 3557 1
= 20887 5
imp 20888 89
all 20889
imp 20890 89
imp 20891 20861
imp 20886 20892
+ 3827 1
= 20894 17
imp 20895 89
all 20896
imp 20897 89
= 20894 5
imp 20899 89
all 20900
imp 20901 89
imp 123 20902
imp 20898 20903
all 20904
spec 140 583 2304
spec 20905 581 20906
spec 20893 127 20907
= 4583 827
imp 20909 89
all 20910
imp 20911 89
= 14625 9807
imp 20913 89
all 20914
imp 20915 89
imp 123 20916
imp 20912 20917
= 5495 1590
imp 20919 89
all 20920
imp 20921 89
+ 20008 1
= 20923 14882
imp 20924 89
all 20925
imp 20926 89
imp 123 20927
imp 20922 20928
all 20929
= 5504 127
imp 20931 89
all 20932
imp 20933 89
+ 20181 1
= 20935 163
imp 20936 89
all 20937
imp 20938 89
imp 123 20939
imp 20934 20940
all 20941
all 20942
spec 172 142 2304
spec 20943 142 20944
spec 20930 1 20945
spec 20918 5 20946
spec 107 142 2304
mp 15976 20947 20948
imp 1415 1411
spec 221 5 2304
spec 20950 1 20951
mp 215 20952 2304
mp 219 20949 20953
mp 20882 20908 20954
= 14317 1
imp 20956 20891
spec 125 581 2304
spec 20957 127 20958
mp 17075 20959 2304
mp 20878 20955 20960
mp 20849 20876 20961
mp 20715 20847 20962
mp 20709 2304 20963
intro 20964
= 9813 142
imp 20966 89
all 20967
imp 20968 89
spec 20967 1 2304
= 18302 20710
= 9820 8456
= 9807 142
imp 20972 20973
+ 1 20008
= 20975 13
= 20008 5
imp 20976 20977
all 20978
spec 46 550 2304
spec 20979 127 20980
spec 20974 142 20981
= 19522 1
+ 14317 550
+ 3557 9807
= 20985 1
* 547 25
* 827 150
= 20988 1
= 20988 9813
refl 20987
law 20991
subst 20990 25 5 2304 20992
subst 20989 548 20710 2304 20993
= 1 20988
* 827 128
+ 3557 9813
= 20996 20997
* 1590 8
+ 14882 12470
= 20999 21000
all 21001
spec 74 547 2304
spec 21002 17 21003
spec 20998 1 21004
subst 20995 20987 20984 21005 20992
subst 20986 20987 20710 20994 21006
= 19522 9820
= 1 3557
refl 14317
law 21010
subst 21009 14317 142 2304 21011
refl 18302
law 21013
subst 21008 142 14317 21012 21014
subst 20983 20984 20710 21007 21015
mp 20971 20982 21016
mp 20706 20970 21017
intro 21018
mp 20969 2304 21019
intro 21020
gen 21021
mp 122 2304 21022
intro 21023
dne 21024
mp 20709 2304 21025
intro 21026
mp 215 20965 21027
intro 21028
dne 21029
mp 20709 2304 21030
intro 21031
gen 21032
mp 20705 2304 21033
intro 21034
dne 21035
mp 2427 2304 21036
intro 21037
gen 21038
mp 275 2304 21039
intro 21040
dne 21041
intro 21042
intro 21043
gen 21044
gen 21045
gen 21046
mp 529 20701 21047
intro 21048
mp 504 2304 2304
intro 21050
intro 21051
mp 506 2304 21052
intro 21053
dne 21054
mp 503 21055 2601
intro 21056
dne 21057
mp 295 2304 21058
mp 506 2304 19573
intro 21060
dne 21061
mp 303 2304 21062
imp 498 303
imp 621 21064
all 21065
imp 21066 89
imp 2554 21067
imp 21068 89
imp 21069 89
imp 2550 21070
mp 21069 2304 2304
intro 21072
intro 21073
mp 21071 2304 21074
intro 21075
dne 21076
mp 21066 2304 2304
intro 21078
intro 21079
mp 21068 21077 21080
intro 21081
dne 21082
spec 21065 1 21083
mp 498 21084 2304
mp 303 21085 2304
intro 21086
intro 21087
gen 21088
mp 510 21063 21089
intro 21090
mp 513 21059 21091
intro 21092
intro 21093
gen 21094
gen 21095
gen 21096
mp 520 21049 21097
intro 21098
imp 465 89
all 21100
imp 21101 89
imp 18495 89
all 21103
imp 21104 89
spec 21103 1 2304
imp 651 18495
imp 715 18520
all 21108
imp 18612 18546
all 21110
all 21111
spec 469 127 2304
spec 21112 17 21113
spec 21109 5 21114
spec 21107 1 21115
mp 437 21116 2304
mp 465 21106 21117
intro 21118
mp 21105 2304 21119
intro 21120
gen 21121
mp 439 2304 21122
intro 21123
dne 21124
mp 21102 2304 21125
intro 21126
gen 21127
mp 442 19320 21128
intro 21129
dne 21130
mp 492 2304 21131
intro 21132
= 5 5
imp 206 21134
+ 59 17
= 21136 17
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
imp 201 21141
imp 21142 89
imp 256 21143
imp 21144 89
imp 21135 21145
imp 21146 89
spec 490 5 2304
intro 2590
mp 21135 2304 21149
mp 21144 21150 19383
intro 21151
mp 21147 21148 21152
intro 21153
mp 492 2304 21154
intro 21155
mp 207 21133 21156
intro 21157
dne 21158
gen 21159
gen 21160
mp 494 21099 21161
intro 21162
mp 449 2304 19412
mp 432 2304 19406
spec 456 5 2304
mp 436 2304 18627
intro 21167
dne 21168
mp 434 21166 21169
intro 21170
mp 458 21165 21171
intro 21172
intro 21173
mp 462 21164 21174
intro 21175
intro 21176
gen 21177
gen 21178
gen 21179
gen 21180
mp 470 21163 21181
intro 21182
imp 1262 89
all 21184
imp 21185 89
imp 18429 89
all 21187
imp 21188 89
+ 12637 5
= 21190 142
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
imp 15178 21195
imp 21196 89
imp 21197 89
all 21198
spec 427 1 2304
spec 426 17 21200
+ 3002 1
= 21202 547
imp 21203 89
imp 10945 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
+ 681 1
= 21213 827
imp 21214 89
imp 11036 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
spec 21221 1 2304
imp 1632 21192
imp 21225 89
spec 21207 5 2304
mp 21191 8644 2304
intro 21228
mp 21226 21227 21229
intro 21230
mp 21209 21224 21231
intro 21232
mp 21223 2304 21233
intro 21234
gen 21235
mp 21193 2304 21236
intro 21237
dne 21238
intro 21239
mp 21194 2304 2304
intro 21241
intro 21242
mp 21196 2304 21243
intro 21244
dne 21245
mp 21194 21240 21246
intro 21247
mp 15178 2304 2304
intro 21249
intro 21250
mp 21196 2304 21251
intro 21252
dne 21253
mp 15178 21248 21254
intro 21255
mp 21197 21256 2304
mp 21212 2304 21257
intro 21258
gen 21259
mp 21199 21201 21260
intro 21261
dne 21262
subst 21189 208 5 12653 21263
mp 21186 2304 21264
intro 21265
gen 21266
mp 211 12636 21267
intro 21268
dne 21269
intro 21270
gen 21271
gen 21272
mp 446 21183 21273
intro 21274
= 416 183
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 414 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 426 21285
all 21286
= 21190 0
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
imp 15178 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
ind 426
+ 58 0
= 21299 0
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 408 21304
imp 21305 89
spec 21295 0 2304
* 208 0
+ 21308 0
= 21309 0
spec 21301 0 2304
* 6 0
+ 21312 0
= 21313 1
mul0 208
law 21315
add0 21308
law 21317
subst 21314 21308 0 21316 21318
mp 21310 21311 21319
intro 21320
mp 21303 13552 21321
intro 21322
mp 21306 21307 21323
intro 21324
mp 21297 21298 21325
+ 684 5
= 21327 410
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
imp 10945 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
mp 420 2304 2304
intro 21338
intro 21339
mp 422 2304 21340
intro 21341
dne 21342
+ 8470 5
= 21344 674
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 11036 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
= 6 410
imp 21355 89
= 6235 674
imp 21357 89
all 21358
imp 21359 89
+ 684 183
= 21361 410
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 21360 21366
imp 21367 89
spec 21352 6 2304
imp 11870 89
imp 21370 16700
imp 2504 21371
spec 225 6 2304
spec 21372 410 21373
mp 7592 21374 2304
mp 21356 21375 2304
mp 21360 2304 21376
+ 415 6
= 21378 183
spec 21363 1 2304
+ 681 183
= 21381 1
s 416
s 8454
= 21384 208
refl 21383
law 21386
subst 21385 416 17 2304 21387
addS 415 5
law 21389
subst 21382 21383 183 21388 21390
mp 21379 21380 21391
intro 21392
mp 21365 21377 21393
intro 21394
mp 21368 21369 21395
intro 21396
mp 21354 2304 21397
intro 21398
+ 684 0
= 21400 410
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 8857 21405
imp 21406 89
spec 21352 0 2304
spec 408 127 2304
mp 8857 2304 21409
* 410 208
+ 21411 0
= 21412 183
spec 21402 208 2304
+ 19214 0
= 21415 1
+ 415 410
= 19061 1
+ 64 1
+ 64 183
= 21419 21420
= 1 674
refl 6
law 21423
subst 13626 6 410 2304 21424
refl 410
law 21426
subst 21422 410 6 21425 21427
+ 58 6
refl 21429
law 21430
subst 21421 6 410 21428 21431
subst 21418 21378 183 21391 21432
mulS 410 1
law 21434
add0 21411
law 21436
subst 21416 21411 21417 21435 21437
subst 21416 21417 183 21433 21438
mp 21413 21414 21439
intro 21440
mp 21404 21410 21441
intro 21442
mp 21407 21408 21443
intro 21444
mp 21354 2304 21445
intro 21446
mp 21356 21399 21447
intro 21448
dne 21449
mp 21354 2304 21450
intro 21451
gen 21452
mp 419 21343 21453
intro 21454
dne 21455
intro 21456
mp 422 2304 8628
intro 21458
dne 21459
mp 414 21457 21460
mp 21337 2304 21461
intro 21462
gen 21463
mp 425 2304 21464
intro 21465
dne 21466
intro 21467
gen 21468
mp 21287 21326 21469
gen 21470
mp 428 21275 21471
intro 21472
gen 19402
mp 409 21473 21474
intro 21475
spec 213 1 2304
mp 207 21477 19381
intro 21478
gen 21479
mp 404 21476 21480
intro 21481
mp 102 2304 17827
mp 92 2304 15282
intro 2304
intro 21485
gen 21486
mp 395 21484 21487
intro 21488
mp 398 21483 21489
intro 21490
gen 21491
mp 402 21482 21492
intro 21493
spec 229 1 2304
spec 228 0 21495
mp 390 21496 2304
mp 112 21497 3261
intro 21498
gen 21499
mp 392 21494 21500
intro 21501
= 325 127
imp 21503 89
all 21504
imp 21505 89
= 364 17
imp 21507 89
all 21508
imp 21509 89
spec 16986 286 2304
spec 107 286 2304
mp 1213 21511 21512
mp 21510 21513 2304
= 325 17
imp 21515 89
all 21516
imp 21517 89
imp 267 329
imp 21518 21519
all 21520
spec 284 286 2304
spec 21521 1 21522
spec 21520 17 21523
= 17 369
imp 21525 89
all 21526
* 286 208
= 21528 5
spec 21516 208 2304
* 286 6
= 21531 1
spec 8475 183 8476
= 184 1106
imp 21534 89
all 21535
imp 21536 89
spec 6529 183 6530
+ 127 286
= 21539 1
+ 51 4564
= 1 1106
= 1106 1
+ 4564 51
+ 4566 51
= 21545 1
+ 51 4593
+ 51 4598
= 21548 252
refl 21547
law 21550
subst 21549 4593 4564 4597 21551
+ 4566 1
= 21553 4626
spec 11321 17 11322
spec 21554 51 21555
subst 21546 21547 21541 21552 21556
s 4564
= 1 21545
+ 4564 0
s 21560
+ 4566 0
s 21562
= 21563 208
add0 4564
law 21565
refl 21561
law 21567
subst 21564 21560 4564 21566 21568
addS 4564 0
law 21570
subst 21546 21561 21558 21569 21571
refl 21544
law 21573
subst 21559 21544 21558 21572 21574
= 1106 208
refl 1367
law 21577
subst 21576 183 4564 4613 21578
subst 21543 21558 21544 21575 21579
subst 21543 21544 21541 21557 21580
subst 21542 1367 21541 21581 21578
+ 17 13879
+ 127 13879
= 21584 1
spec 4627 51 4633
subst 21585 21547 21541 21552 21586
= 21539 128
refl 374
law 21589
subst 21588 286 13879 13897 21590
subst 21540 21583 21541 21587 21591
subst 21540 21541 1367 21582 21592
subst 2504 374 1367 21593 2304
mp 21537 21538 21594
mp 18036 21533 21595
imp 37 89
imp 14866 2514
imp 1681 21598
spec 225 17 2304
spec 21599 5 21600
imp 1785 89
spec 15532 17 15533
mp 21602 21603 2304
mp 132 21601 21604
subst 448 17 5 2304 2690
mp 755 2304 21606
intro 21607
mp 21597 21605 21608
mp 10920 21596 21609
subst 472 5 183 21610 2590
= 1 410
refl 183
law 21613
subst 21612 183 4564 4613 21614
subst 4600 4564 183 21615 4597
subst 4600 183 5 21611 21616
= 21531 11900
subst 448 17 369 2304 2690
+ 51 16760
+ 51 21620
+ 369 51
+ 2184 51
+ 21623 51
= 1 21624
= 21624 1
+ 21620 51
+ 51 16764
+ 21628 51
= 21629 1
+ 16760 51
+ 51 21631
+ 16764 51
+ 51 21633
= 21634 252
= 21633 1
+ 1 252
spec 10778 1 10780
+ 1 11900
+ 5 11871
= 21640 8
refl 21639
law 21642
subst 21641 11900 252 11902 21643
+ 16764 1
+ 5 8
= 21645 21646
spec 22 1 9285
spec 21647 51 21648
subst 21636 21639 21637 21644 21649
subst 21636 21637 21620 21638 21650
refl 21632
law 21652
subst 21635 21631 21620 21651 21653
+ 21628 1
+ 51 21645
= 21655 21656
spec 11321 16760 11322
spec 21657 51 21658
subst 21630 21632 21621 21654 21659
= 21624 11900
= 21623 1
= 21623 11900
= 2184 1
* 13879 5
= 21665 1
+ 1330 1330
= 21667 1
+ 1 55
+ 5 1330
= 21670 8
refl 21669
law 21672
subst 21671 55 1 3428 21673
= 21667 13075
refl 15412
law 21676
subst 21675 55 1 3428 21677
subst 21668 21669 16760 21674 21678
spec 15413 1 15414
subst 21666 15412 16760 21679 21680
= 2184 64
refl 325
law 21683
subst 21682 286 13879 13897 21684
subst 21664 15411 16760 21681 21685
refl 369
law 21687
subst 21663 325 16760 21686 21688
subst 21662 21631 21620 21651 21689
refl 21622
law 21691
subst 21661 369 21620 21690 21692
subst 21626 21627 21621 21660 21693
subst 21625 21622 21621 21694 21692
* 13879 252
* 13879 9500
= 21697 1
+ 252 252
+ 9500 9500
= 21700 1
+ 51 21637
+ 5 9500
+ 51 21703
= 21704 252
refl 21702
law 21706
subst 21705 21637 21620 21638 21707
spec 11320 252 11896
subst 21701 21702 21621 21708 21709
+ 11456 11456
+ 13044 13044
= 21712 1
+ 252 11456
+ 9500 13044
= 21715 11319
refl 21714
law 21717
subst 21716 11456 252 13082 21718
+ 1 13044
= 21712 21720
refl 21711
law 21722
subst 21721 11456 252 13082 21723
subst 21713 21714 21699 21719 21724
spec 15413 252 15414
subst 21698 21711 21699 21725 21726
subst 21698 21699 21621 21710 21727
* 13879 208
* 13879 6
= 21730 15411
refl 21729
law 21732
subst 21731 208 252 11919 21733
= 21531 13096
refl 21528
law 21736
subst 21735 286 13879 13897 21737
subst 21532 21729 21696 21734 21738
subst 21532 21696 21621 21728 21739
subst 21532 21621 21622 21695 21740
subst 21618 369 17 21619 21741
subst 21532 4593 5 21617 21742
mp 21529 21530 21743
intro 21744
mp 21518 2304 21745
intro 21746
gen 21747
mp 21527 2304 21748
intro 21749
dne 21750
mp 329 21524 21751
mp 303 21752 2304
mp 21506 21514 21753
mp 89 2304 21754
intro 21755
subst 498 1 5 2304 2304
mp 2554 2304 21757
mp 89 2304 21758
intro 21759
mp 1031 21756 21760
intro 21761
dne 21762
mp 89 2304 21763
intro 21764
mp 291 16987 2304
mp 299 21766 2304
mp 303 21767 2304
mp 89 2304 21768
intro 21769
mp 1048 21765 21770
intro 21771
dne 21772
intro 21773
intro 21774
intro 21775
gen 21776
intro 21777
intro 21778
intro 21779
intro 21780
gen 21781
gen 21782
mp 387 21502 21783
intro 21784
mp 201 2304 19292
intro 21786
dne 21787
intro 21788
gen 21789
gen 21790
mp 363 21785 21791
intro 21792
mp 219 16879 20953
imp 717 136
spec 125 5 2304
spec 21795 1 21796
subst 310 1 5 2304 2487
mp 119 21797 21798
mp 123 2304 21799
intro 21800
mp 1031 21794 21801
intro 21802
gen 21803
gen 21804
mp 359 21793 21805
intro 21806
imp 710 15216
imp 291 21808
spec 21809 1 2304
mp 291 21810 2304
mp 345 21811 2304
mp 303 21812 15225
intro 21813
intro 21814
intro 21815
gen 21816
intro 21817
intro 21818
gen 21819
gen 21820
gen 21821
mp 356 21807 21822
intro 21823
= 8 286
imp 21825 89
all 21826
imp 21827 89
spec 228 286 21495
spec 322 286 11155
mp 335 21830 2304
mp 21828 21829 21831
mp 291 21832 2304
subst 303 1 286 21833 2304
mp 21518 2304 21834
intro 21835
intro 21836
intro 21837
gen 21838
intro 21839
gen 21840
mp 341 21824 21841
intro 21842
+ 4593 1
= 21844 11871
imp 21845 89
all 21846
imp 21847 89
= 4648 18
imp 21849 89
all 21850
imp 21851 89
imp 21852 2525
all 21853
spec 181 5 2304
spec 21854 1 21855
spec 179 51 21856
= 184 11871
imp 21858 89
all 21859
imp 21860 89
= 21844 183
imp 21862 89
all 21863
imp 21864 89
+ 4598 1
= 21866 410
imp 21867 89
all 21868
imp 21869 89
= 21866 5
imp 21871 89
all 21872
imp 21873 89
imp 2504 21874
imp 21870 21875
+ 4635 1
= 21877 17
imp 21878 89
all 21879
imp 21880 89
= 21877 5
imp 21882 89
all 21883
imp 21884 89
imp 123 21885
imp 21881 21886
all 21887
spec 140 11871 2304
spec 21888 6 21889
spec 21876 11900 21890
= 11871 6
imp 11874 21874
spec 125 11871 2304
spec 21893 6 21894
subst 13626 6 9500 11889 21424
subst 11874 9500 6 21896 11872
mp 21892 21895 21897
mp 21865 21891 21898
= 7 11871
imp 21900 89
all 21901
imp 21902 89
spec 15731 11900 15732
mp 188 21904 2304
= 208 11900
spec 16240 11900 16241
subst 11903 11900 252 11902 11917
subst 11899 252 11900 21908 11919
mp 21906 21907 21909
mp 21903 21905 21910
mp 21861 21899 21911
mp 21848 21857 21912
intro 21913
gen 21914
gen 21915
mp 324 21843 21916
intro 21917
mp 471 2593 15141
intro 21919
mp 206 21920 3274
intro 21921
mp 2569 3262 21922
mp 256 15197 21923
mp 2481 21924 15204
mp 291 16987 21925
mp 299 21926 16881
mp 303 21927 15225
intro 21928
dne 21929
intro 21930
intro 21931
gen 21932
mp 313 14256 21933
intro 21934
intro 21935
intro 21936
intro 21937
gen 21938
gen 21939
mp 321 21918 21940
intro 21941
= 4508 17
spec 20707 59 2304
* 547 69
= 21945 1
* 14317 5
= 21947 1
= 21947 64
refl 4507
law 21950
subst 21949 581 127 2304 21951
subst 21948 272 17 2304 21952
= 1 21947
spec 17124 1 17125
subst 21954 4507 4508 21955 21951
subst 21946 4507 17 21953 21956
mp 21943 21944 21957
intro 21958
mp 20709 2304 21959
intro 21960
gen 21961
mp 275 2304 21962
intro 21963
dne 21964
mp 2427 2304 21965
intro 21966
gen 21967
mp 275 2304 21968
intro 21969
dne 21970
intro 21971
intro 21972
gen 21973
gen 21974
gen 21975
mp 285 21942 21976
intro 21977
all 1274
imp 21979 89
= 128 163
imp 21981 89
all 21982
imp 21983 89
= 143 161
imp 21985 89
all 21986
imp 21987 89
= 162 5
imp 21989 89
all 21990
imp 21991 89
imp 21992 1681
imp 21988 21993
spec 2539 70 2540
spec 21994 5 21995
= 143 581
imp 21997 89
all 21998
imp 21999 89
imp 256 22000
spec 262 17 2304
spec 22001 1 22002
mp 256 22003 15200
mp 21984 21996 22004
imp 19780 21992
spec 125 70 2304
spec 22006 5 22007
mp 264 22008 2304
mp 21980 22005 22009
intro 22010
= 163 272
subst 22012 1 0 2304 14001
subst 19780 18449 0 18462 22013
subst 717 70 0 22014 19793
mp 471 2304 22015
intro 22016
mp 207 22011 22017
mp 132 2304 22018
intro 22019
gen 22020
mp 266 2304 22021
intro 22022
dne 22023
intro 22024
intro 22025
gen 22026
gen 22027
mp 271 21978 22028
intro 22029
+ 9339 1
= 22031 69
imp 22032 89
all 22033
imp 22034 89
= 25 9339
imp 22036 89
all 22037
imp 22038 89
= 128 10152
imp 22040 89
all 22041
imp 22042 89
+ 10152 1
= 22044 5
imp 22045 89
all 22046
imp 22047 89
imp 22048 136
imp 22043 22049
spec 8799 9336 8800
spec 22050 59 22051
= 5 9336
spec 21795 9336 21796
= 1 9339
refl 9336
law 22056
subst 22055 9336 5 4269 22057
mp 22053 22054 22058
mp 22039 22052 22059
= 22044 163
imp 22061 89
all 22062
imp 22063 89
imp 256 22064
imp 10967 22065
= 162 581
imp 22067 89
all 22068
imp 22069 89
imp 123 22070
imp 8849 22071
all 22072
spec 15900 5 15901
spec 22073 51 22074
spec 22066 1 22075
mp 7584 22076 7586
mp 256 22077 2304
mp 22035 22060 22078
intro 22079
gen 22080
gen 22081
mp 263 22030 22082
intro 22083
subst 14766 48 5 2304 14763
subst 717 48 0 14767 22085
mp 471 2304 22086
intro 22087
gen 22088
mp 248 2304 22089
intro 22090
dne 22091
intro 22092
gen 22093
mp 251 22084 22094
intro 22095
= 236 235
= 235 17077
imp 22098 18140
imp 11842 22099
= 17077 236
imp 22101 716
imp 2525 22102
all 22103
spec 241 5 2304
spec 22104 17 22105
spec 22100 1 22106
mp 794 22107 15909
* 127 6
= 1 22109
refl 235
law 22111
subst 22110 235 236 2304 22112
mp 22097 22108 22113
subst 472 5 17 22114 2590
mp 37 2304 22115
intro 22116
= 17077 235
imp 22118 5178
imp 147 22119
= 17080 236
imp 22121 18689
imp 2532 22122
all 22123
spec 241 17 2304
spec 22124 5 22125
spec 22120 1 22126
mp 132 22127 2304
mp 237 22128 2304
mp 37 2304 22129
intro 22130
mp 15905 22117 22131
intro 22132
dne 22133
intro 22134
gen 22135
gen 22136
gen 22137
mp 245 22096 22138
intro 22139
= 13096 0
= 142 143
= 1 9514
refl 4300
law 22144
subst 22143 4300 127 10312 22145
subst 22142 0 1 3265 22146
subst 5179 128 17 2304 22147
intro 22148
= 21419 0
= 9990 0
imp 22151 206
spec 233 64 2304
spec 22152 1 22153
+ 2700 5
= 22155 1
= 1 13592
mulS 1 5
law 22158
refl 13096
law 22160
subst 22157 13096 21419 22159 22161
subst 22156 13096 0 2304 22162
mp 22150 22154 22163
mp 206 22149 22164
intro 22165
+ 22109 13096
+ 22109 0
= 22167 22168
+ 1 13592
= 22170 11905
= 13592 0
imp 22171 22172
+ 1 13597
= 22174 13
= 13597 5
imp 22175 22176
all 22177
spec 46 13096 2304
spec 22178 0 22179
spec 22173 22109 22180
* 142 183
+ 22182 13592
= 22183 1
* 128 6
* 4647 183
= 22186 1
* 17 6
* 127 183
= 22189 1
+ 22182 0
= 1 22191
add0 22109
law 22193
refl 22168
law 22195
subst 22192 22168 22109 22194 22196
= 1 22182
refl 22109
law 22199
subst 22198 22109 22188 2304 22200
subst 22190 22109 22168 22197 22201
* 1 183
= 22186 22203
refl 22185
law 22205
subst 22204 128 17 2304 22206
subst 22187 22188 22168 22202 22207
+ 9953 127
+ 64 22209
+ 1 22210
= 1 22186
* 4594 9500
+ 5 142
* 22214 4564
= 22215 1
+ 1 64
+ 22217 22209
+ 12141 1
+ 5 9990
= 22219 22220
spec 22 64 9285
spec 22221 22209 22222
* 1 9500
* 127 9500
+ 22224 22225
* 5 4564
* 142 4564
+ 22227 22228
= 22229 1
+ 22217 22225
+ 12141 22228
= 22232 22219
= 22228 1
+ 127 9953
spec 9730 9953 9731
+ 10152 163
+ 17440 161
= 22238 1
+ 127 163
+ 142 161
= 22241 143
refl 22240
law 22243
subst 22242 163 9953 10676 22244
= 22238 12434
spec 53 127 2304
refl 22237
law 22248
subst 22246 10152 127 22247 22249
subst 22239 22240 22235 22245 22250
* 142 252
+ 17440 583
= 22252 22253
spec 12219 51 12220
spec 22254 5 22255
subst 22234 22237 22235 22251 22256
subst 22234 22235 22209 22236 22257
refl 22231
law 22259
subst 22233 22225 22209 22258 22260
+ 1 22228
= 22229 22262
= 22227 1
+ 52 64
+ 9336 2700
+ 1 2700
= 22266 22267
refl 22265
law 22269
subst 22268 52 1 9397 22270
spec 9404 5 9405
subst 22264 22265 22217 22271 22272
refl 22226
law 22274
subst 22263 22224 22217 22273 22275
subst 22230 22231 22218 22261 22276
* 22214 1
+ 59 583
= 22278 22279
spec 79 127 9415
spec 22280 9500 22281
subst 22216 22226 22218 22277 22282
subst 22216 22218 22211 22223 22283
* 4594 6
* 22214 183
= 22286 22278
refl 22285
law 22288
subst 22287 6 9500 11889 22289
spec 9730 1 9731
subst 22204 128 4594 22291 22206
subst 22187 22285 22213 22290 22292
subst 22187 22213 22211 22284 22293
subst 22212 22185 22211 22294 22206
+ 22209 22217
+ 846 142
+ 22297 12141
= 22298 1
+ 64 127
+ 1 22300
+ 9953 22301
+ 2700 142
+ 5 22303
+ 846 22304
= 22305 1
+ 9953 22300
+ 1 22307
+ 846 22303
+ 5 22309
= 22310 8
+ 846 9990
+ 2700 11306
= 22312 22313
spec 12326 64 12327
spec 22314 127 22315
refl 22308
law 22317
subst 22311 22307 22210 22316 22318
spec 12326 1 12327
spec 11308 22300 22320
subst 22306 22308 22211 22319 22321
+ 127 22217
+ 9953 22323
+ 142 12141
+ 846 22325
= 22326 11306
= 22325 1
+ 127 64
+ 1 22329
+ 142 2700
+ 5 22331
= 22332 8
spec 9730 64 9731
refl 22330
law 22335
subst 22333 22329 22300 22334 22336
spec 4630 64 9750
subst 22328 22330 22301 22337 22338
refl 22324
law 22340
subst 22327 22323 22301 22339 22341
+ 22297 1
+ 846 143
= 22343 22344
+ 1842 5
+ 22346 1
= 22347 12322
all 22348
spec 23 9953 2304
spec 22349 127 22350
spec 22345 22217 22351
subst 22299 22324 22302 22342 22352
subst 22299 22302 22211 22322 22353
+ 22209 13096
+ 22297 13592
= 22356 22343
= 13592 1
= 13592 59
subst 22359 6 9500 11889 22161
subst 22358 22224 22217 22273 22360
refl 22355
law 22362
subst 22357 13096 22217 22361 22363
= 22183 22170
= 22182 1
= 22182 583
subst 22367 6 9500 11889 22200
subst 22366 22225 22209 22258 22368
refl 22167
law 22370
subst 22365 22109 22209 22369 22371
subst 22184 22355 22296 22364 22372
subst 22184 22296 22211 22354 22373
subst 22184 22211 22185 22295 22374
subst 22184 22185 22168 22208 22375
mp 22169 22181 22376
mp 22141 22166 22377
mp 5178 2304 22378
intro 22379
gen 22380
mp 131 2304 22381
intro 22382
dne 22383
intro 22384
intro 22385
gen 22386
gen 22387
gen 22388
mp 242 22140 22389
intro 22390
+ 5 208
= 22392 0
= 208 0
imp 22393 22394
imp 232 22395
all 22396
= 11905 0
imp 22398 19360
ind 232
mp 22399 22400 19376
= 9 0
nz 8
law 22403
s 18
= 22405 1
+ 17 6
= 1 22407
addS 5 1
law 22409
refl 22392
law 22411
subst 22408 22392 9 22410 22412
subst 22406 22392 0 2304 22413
mp 22402 22404 22414
intro 22415
dne 22416
intro 22417
intro 22418
gen 22419
mp 22397 22401 22420
gen 22421
mp 234 22391 22422
intro 22423
spec 2517 1 2518
spec 10922 5 22425
spec 6522 1 6523
mp 123 22427 2304
mp 202 22428 2304
mp 201 22426 22429
mp 219 22430 2304
mp 2495 2496 22431
intro 22432
dne 22433
intro 22434
intro 22435
gen 22436
gen 22437
mp 230 22424 22438
intro 22439
mp 207 21477 2304
spec 1138 1 2304
+ 674 5
= 22443 1
= 1 148
refl 150
law 22446
subst 22445 150 17 2304 22447
subst 448 17 150 22448 2690
= 22443 143
+ 51 4594
+ 127 208
+ 142 6
= 1 22453
= 22453 1
+ 142 9500
= 22456 1
+ 51 4647
= 22458 252
refl 4626
law 22460
subst 22459 128 4594 22291 22461
+ 142 252
+ 51 143
= 22463 22464
spec 9742 51 9743
spec 22465 1 22466
subst 22457 4626 22451 22462 22467
= 22453 143
refl 22452
law 22470
subst 22469 208 252 11919 22471
subst 22455 4625 22451 22468 22472
subst 22454 22452 22451 22473 22471
+ 4623 5
= 22475 1
+ 4623 1
= 22477 22464
spec 11321 127 11322
spec 22478 1 22479
subst 22476 4626 22451 22462 22480
= 22443 13
refl 696
law 22483
subst 22482 410 4566 10322 22484
subst 22444 21553 22451 22481 22485
subst 22444 22451 22452 22474 22486
subst 22450 208 5 12653 22487
subst 22444 150 17 22449 22488
mp 10917 22442 22489
intro 22490
mp 1140 2304 22491
intro 22492
gen 22493
mp 211 22441 22494
intro 22495
dne 22496
mp 10920 2304 22497
intro 22498
= 127 128
subst 22500 0 1 3265 4306
subst 3263 25 5 2304 22501
mp 37 2304 22502
intro 22503
dne 22504
mp 10920 2304 22505
intro 22506
mp 207 22499 22507
intro 22508
dne 22509
mp 10920 2304 22510
intro 22511
gen 22512
mp 122 2304 22513
intro 22514
dne 22515
intro 22516
intro 22517
gen 22518
gen 22519
mp 226 22440 22520
intro 22521
= 8 183
imp 22523 89
all 22524
imp 22525 89
imp 360 22526
all 22527
imp 221 22528
all 22529
imp 112 89
imp 22531 390
all 22532
ind 221
mp 112 2304 3261
intro 22535
dne 22536
intro 22537
gen 22538
mp 22533 22534 22539
spec 190 1 2304
spec 189 17 22541
spec 15906 1 2304
imp 1681 18793
spec 190 17 2304
spec 22544 1 22545
mp 136 22546 2304
subst 2514 208 5 12653 22547
mp 10920 2304 22548
intro 22549
mp 1415 22543 22550
mp 1411 22542 22551
subst 13579 208 5 12653 22552
mp 18036 2304 22553
intro 22554
gen 22555
mp 211 22441 22556
intro 22557
dne 22558
mp 22526 2304 22559
intro 22560
spec 112 6 2304
subst 13512 0 1 3265 22562
mp 22526 2304 22563
intro 22564
mp 207 22561 22565
intro 22566
dne 22567
intro 22568
gen 22569
intro 22570
gen 22571
mp 22530 22540 22572
mp 222 22522 22573
intro 22574
imp 22394 89
= 6 208
imp 22577 89
all 22578
imp 22579 89
imp 22576 22580
imp 213 22581
all 22582
imp 19360 89
= 0 208
imp 22585 89
all 22586
imp 22587 89
imp 22584 22588
ind 213
mp 19360 2304 3273
intro 22591
dne 22592
intro 22593
mp 22589 22590 22594
= 208 208
spec 22578 1 2304
refl 208
law 22598
mp 22596 22597 22599
intro 22600
intro 22601
intro 22602
gen 22603
mp 22583 22595 22604
mp 214 22575 22605
intro 22606
mp 201 22426 2304
spec 125 1 2304
spec 124 5 22609
subst 472 5 1 2304 2590
mp 310 22610 22611
mp 219 22608 22612
mp 2495 2496 22613
intro 22614
intro 22615
gen 22616
gen 22617
mp 205 22607 22618
intro 22619
nz 1
law 22621
= 22392 11875
+ 1 6
= 22624 11905
= 6 0
imp 22625 22626
+ 1 183
= 22628 13
= 183 5
imp 22629 22630
all 22631
spec 46 208 2304
spec 22632 0 22633
spec 22627 5 22634
= 22407 1
= 1 4299
refl 11875
law 22638
subst 22637 11875 5 11879 22639
subst 11855 5 11875 22640 2304
+ 17 9500
= 22642 1
+ 17 252
= 22644 11864
spec 9584 51 9585
spec 22645 1 22646
subst 22643 10777 11852 11862 22647
= 22407 25
subst 22649 208 252 11919 22412
subst 22636 10776 11852 22648 22650
subst 22636 11852 7 11894 22651
subst 22636 7 11875 22641 22652
mp 22623 22635 22653
mp 22394 22622 22654
mp 89 2304 22655
intro 22656
gen 22657
mp 194 2304 22658
intro 22659
dne 22660
intro 22661
gen 22662
mp 197 22620 22663
intro 22664
spec 15727 1 2304
+ 410 5
= 22667 208
= 1 150
refl 25
law 22670
subst 22669 25 5 2304 22671
subst 472 5 25 22672 2590
= 22667 1
+ 51 42
s 25
s 150
= 1 22677
= 22677 1
+ 42 51
+ 20228 51
= 22681 1
+ 1 4564
spec 10778 17 10780
+ 1 4593
+ 5 4598
= 22686 8
refl 22685
law 22688
subst 22687 4593 4564 4597 22689
+ 20228 1
= 22691 9582
spec 22 17 9285
spec 22692 51 22693
subst 22682 22685 22683 22690 22694
subst 22682 22683 22675 22684 22695
s 42
= 1 22681
+ 42 0
s 22699
+ 20228 0
s 22701
= 22702 208
add0 42
law 22704
refl 22700
law 22706
subst 22703 22699 42 22705 22707
addS 42 0
law 22709
subst 22682 22700 22697 22708 22710
refl 22680
law 22712
subst 22698 22680 22697 22711 22713
= 22677 208
refl 22676
law 22716
subst 22715 25 42 20262 22717
subst 22679 22697 22680 22714 22718
subst 22679 22680 22675 22696 22719
subst 22678 22676 22675 22720 22717
+ 4566 5
= 22722 1
+ 51 150
= 22724 252
refl 11864
law 22726
subst 22725 25 42 20262 22727
spec 21554 1 21555
subst 22723 11864 22675 22728 22729
= 22667 13
refl 184
law 22732
subst 22731 183 4564 4613 22733
subst 22674 11863 22675 22730 22734
subst 22674 22675 22676 22721 22735
subst 22668 25 5 22673 22736
mp 185 22666 22737
intro 22738
mp 15729 2304 22739
intro 22740
gen 22741
mp 122 2304 22742
intro 22743
dne 22744
intro 22745
gen 22746
gen 22747
mp 191 22665 22748
intro 22749
spec 145 1 2304
+ 128 5
= 22752 18
= 4648 128
= 4647 127
imp 22754 22755
= 7076 8
= 7075 5
imp 22757 22758
all 22759
spec 40 128 2304
spec 22760 17 22761
spec 22756 5 22762
+ 4647 17
= 22764 1
+ 1 20228
+ 148 5
= 1 22767
= 22767 1
+ 4559 5
= 22770 1
+ 5 4594
spec 32 127 9600
+ 17 4647
= 22774 25
refl 9582
law 22776
subst 22775 128 4594 22291 22777
+ 4559 1
+ 17 143
= 22779 22780
spec 9242 127 9243
spec 22781 1 22782
subst 22771 9582 22772 22778 22783
subst 22771 22772 22766 22773 22784
= 22767 13
refl 174
law 22787
subst 22786 150 20228 20544 22788
subst 22769 22691 22766 22785 22789
subst 22768 174 22766 22790 22788
+ 4594 5
+ 22214 17
= 22793 1
+ 1 150
+ 5 148
= 22796 8
refl 22795
law 22798
subst 22797 150 20228 20544 22799
+ 22214 1
= 22801 4629
spec 22 127 9285
spec 22802 5 22803
subst 22794 22795 22766 22800 22804
= 22764 42
refl 22752
law 22807
subst 22806 128 4594 22291 22808
subst 22765 22792 22766 22805 22809
subst 22765 22766 174 22791 22810
subst 22765 174 18 2304 22811
mp 22753 22763 22812
mp 129 22751 22813
intro 22814
mp 147 2304 22815
intro 22816
gen 22817
mp 177 2304 22818
intro 22819
dne 22820
intro 22821
gen 22822
gen 22823
gen 22824
mp 182 22750 22825
intro 22826
= 14591 161
imp 22828 89
all 22829
imp 22830 89
= 16453 2082
imp 22832 89
all 22833
imp 22834 89
+ 9953 583
+ 2082 22836
= 22837 161
spec 22833 22836 2304
+ 846 64
+ 4410 22840
= 22841 2002
= 1 9129
refl 1555
law 22844
subst 22843 1555 142 2304 22845
subst 8423 142 1555 22846 8425
* 9129 5
+ 846 22848
+ 4410 22849
* 9129 1
= 22850 22851
= 1 4647
refl 128
law 22854
subst 22853 128 17 2304 22855
subst 448 17 128 22856 2690
= 22850 1
+ 9953 1842
+ 4312 22859
+ 64 22860
* 1555 128
* 9129 4647
= 1 22863
= 22863 1
+ 5 547
* 22866 4594
+ 17 827
* 22868 22214
= 22869 1
+ 64 9953
+ 4312 1842
+ 22871 22872
+ 2700 846
+ 1882 5955
+ 22874 22875
= 22876 1
+ 9953 22872
+ 64 22878
+ 846 22875
+ 2700 22880
= 22881 9990
+ 846 9212
+ 1882 11306
= 22883 22884
spec 12326 4312 12327
spec 22885 1842 22886
refl 22879
law 22888
subst 22882 22878 22860 22887 22889
+ 22874 1
= 22891 22313
spec 10099 9953 10100
spec 22892 22872 22893
subst 22877 22879 22861 22890 22894
* 5 4594
* 547 4594
+ 22896 22897
* 17 22214
* 827 22214
+ 22899 22900
= 22901 1
+ 22871 22897
+ 22874 22900
= 22904 22891
= 22900 1
+ 550 2082
+ 9807 4410
= 22908 1
+ 4312 2082
+ 1882 4410
= 22911 9212
spec 9814 127 9815
refl 22910
law 22914
subst 22912 2082 1842 22913 22915
+ 1 4410
= 22908 22917
refl 22907
law 22919
subst 22918 550 4312 9816 22920
subst 22909 22910 22872 22916 22921
* 827 8
+ 9807 9813
= 22923 22924
spec 21002 1 21003
spec 22925 127 22926
subst 22906 22907 22872 22922 22927
refl 22903
law 22929
subst 22905 22897 22872 22928 22930
+ 1 22900
= 22901 22932
= 22899 1
+ 59 9953
+ 69 846
= 22936 12163
refl 22935
law 22938
subst 22937 59 64 2420 22939
spec 9353 1 9354
spec 72 127 22941
subst 22934 22935 22871 22940 22942
refl 22898
law 22944
subst 22933 22896 22871 22943 22945
subst 22902 22903 22873 22931 22946
* 22868 1
+ 70 9813
= 22948 22949
* 150 1
+ 272 59
= 22951 22952
all 22953
spec 80 5 2304
spec 22954 547 22955
spec 22950 4594 22956
subst 22870 22898 22873 22947 22957
subst 22870 22873 22861 22895 22958
* 22866 128
* 22868 4647
= 22961 22948
refl 22960
law 22963
subst 22962 128 4594 22291 22964
* 1 4647
= 22863 22966
spec 9445 5 9446
refl 22862
law 22969
subst 22967 1555 22866 22968 22970
subst 22865 22960 22867 22965 22971
subst 22865 22867 22861 22959 22972
subst 22864 22862 22861 22973 22970
+ 4312 9953
+ 64 22975
+ 1842 22976
+ 1882 846
+ 2700 22978
+ 5955 22979
= 22980 1
+ 1842 22975
+ 64 22982
+ 5955 22978
+ 2700 22984
= 22985 9990
= 22984 1
+ 1842 9953
+ 4312 22988
+ 5955 846
+ 1882 22990
= 22991 9212
+ 5955 1
+ 1 5955
= 22993 22994
spec 15 1842 2304
spec 22995 9953 22996
refl 22989
law 22998
subst 22992 22988 22859 22997 22999
+ 5955 9212
+ 1882 22993
= 23001 23002
+ 5982 8
+ 5982 1
+ 5 23005
= 23004 23006
all 23007
spec 34 1842 2304
spec 23008 4312 23009
spec 23003 9953 23010
subst 22987 22989 22860 23000 23011
refl 22983
law 23013
subst 22986 22982 22860 23012 23014
+ 5955 9990
+ 2700 22993
= 23016 23017
spec 23008 64 23009
spec 23018 22975 23019
subst 22981 22983 22861 23015 23020
* 1555 1
+ 9953 23022
+ 1842 23023
+ 5955 22849
= 23025 22993
= 22849 1
+ 64 4312
+ 9953 23028
+ 2700 1882
+ 846 23030
= 23031 1
+ 9953 4312
+ 64 23033
+ 846 1882
+ 2700 23035
= 23036 9990
spec 12164 4312 12165
refl 23034
law 23039
subst 23037 23033 22975 23038 23040
spec 22314 4312 22315
subst 23032 23034 22976 23041 23042
= 22849 11306
= 22848 1
* 22866 1
* 22868 5
= 23047 1
+ 59 550
+ 69 9807
= 23050 1
+ 64 550
+ 2700 9807
= 23053 9990
refl 23052
law 23055
subst 23054 550 4312 9816 23056
= 23050 9820
refl 23049
law 23059
subst 23058 59 64 2420 23060
subst 23051 23052 23028 23057 23061
spec 22950 1 22956
subst 23048 23049 23028 23062 23063
= 22848 64
refl 23022
law 23066
subst 23065 1555 22866 22968 23067
subst 23045 23046 23028 23064 23068
refl 23023
law 23070
subst 23044 23022 23028 23069 23071
subst 23027 23029 22976 23043 23072
refl 23024
law 23074
subst 23026 23023 22976 23073 23075
+ 1 22849
= 22850 23077
+ 2082 23023
refl 23079
law 23080
subst 23078 2082 1842 22913 23081
subst 22858 23024 22977 23076 23082
subst 22858 22977 22861 23021 23083
subst 22858 22861 22862 22974 23084
subst 22852 128 17 22857 23085
subst 22842 1555 142 22847 23086
mp 22838 22839 23087
intro 23088
mp 22835 2304 23089
intro 23090
gen 23091
mp 131 2304 23092
intro 23093
dne 23094
mp 22831 2304 23095
intro 23096
gen 23097
mp 146 2304 23098
intro 23099
dne 23100
intro 23101
intro 23102
gen 23103
gen 23104
gen 23105
gen 23106
mp 173 22827 23107
intro 23108
+ 4556 1
= 23110 148
imp 23111 89
all 23112
imp 23113 89
+ 2085 1
= 23115 4556
imp 23116 89
all 23117
imp 23118 89
+ 4556 8
= 23120 148
spec 23117 8 2304
+ 2085 18
= 23123 4594
+ 9129 1
= 23123 23125
= 23123 1
+ 5 4620
+ 1 23128
+ 1555 128
+ 9129 4647
= 1 23131
= 23131 1
+ 22866 4594
+ 22868 22214
= 23135 1
+ 1 4620
+ 5 23137
spec 32 4620 9600
+ 547 4594
+ 5 23140
+ 827 22214
+ 17 23142
= 23143 25
= 23142 1
+ 1 4556
+ 5 2085
= 23147 8
spec 9445 127 9446
refl 23146
law 23150
subst 23148 4556 4620 23149 23151
+ 1590 8
+ 5 5495
= 23153 23154
all 23155
spec 34 547 2304
spec 23156 1 23157
spec 4585 127 23158
subst 23145 23146 23137 23152 23159
refl 23141
law 23161
subst 23144 23140 23137 23160 23162
+ 22868 1
+ 17 4583
= 23164 23165
spec 9242 547 9243
spec 23166 4594 23167
subst 23136 23141 23138 23163 23168
subst 23136 23138 23129 23139 23169
+ 22866 128
+ 22868 4647
= 23172 23164
refl 23171
law 23174
subst 23173 128 4594 22291 23175
+ 1 4647
= 23131 23177
refl 23130
law 23179
subst 23178 1555 22866 22968 23180
subst 23133 23171 23134 23176 23181
subst 23133 23134 23129 23170 23182
subst 23132 23130 23129 23183 23180
+ 4620 13
+ 142 827
+ 23186 9294
= 23187 1
+ 1 22866
+ 127 23189
+ 5 22868
+ 142 23191
= 23192 1
+ 127 22866
+ 1 23194
+ 142 22868
+ 5 23196
= 23197 8
+ 142 25
= 23199 22780
spec 9742 5 9743
spec 23200 547 23201
refl 23195
law 23203
subst 23198 23194 23128 23202 23204
spec 4630 22866 9750
subst 23193 23195 23129 23205 23206
+ 547 13
+ 127 23208
+ 827 9294
+ 142 23210
= 23211 143
= 23210 1
+ 1 1555
+ 5 9129
= 23215 8
refl 23214
law 23217
subst 23216 1555 22866 22968 23218
spec 4585 5 23158
subst 23213 23214 23189 23219 23220
refl 23209
law 23222
subst 23212 23208 23189 23221 23223
+ 23186 1
+ 142 4583
= 23225 23226
= 20741 9739
all 23228
spec 23 127 2304
spec 23229 547 23230
spec 23227 13 23231
subst 23188 23209 23190 23224 23232
subst 23188 23190 23129 23207 23233
+ 4620 8
+ 23186 18
= 23236 23225
refl 23235
law 23238
subst 23237 8 13 9542 23239
+ 1 18
= 23123 23241
refl 23120
law 23243
subst 23242 4556 4620 23149 23244
subst 23127 23235 23185 23240 23245
subst 23127 23185 23129 23234 23246
subst 23127 23129 23130 23184 23247
subst 23126 128 17 22857 23248
subst 23124 1555 142 22847 23249
mp 23121 23122 23250
intro 23251
mp 23119 2304 23252
intro 23253
gen 23254
mp 131 2304 23255
intro 23256
dne 23257
mp 23114 2304 23258
intro 23259
gen 23260
mp 146 2304 23261
intro 23262
dne 23263
intro 23264
intro 23265
gen 23266
gen 23267
gen 23268
gen 23269
mp 160 23109 23270
intro 23271
= 4628 17
spec 15890 8 2304
+ 547 18
= 23275 1
= 23275 13
= 1 7075
subst 23278 4647 127 2304 7209
subst 2375 127 4647 23279 14760
+ 1 22214
+ 7075 5
= 1 23282
= 23282 1
+ 7389 5
= 23285 1
+ 5 8456
spec 32 142 9600
+ 17 1555
= 23289 25
spec 4573 1 4574
refl 4629
law 23292
subst 23290 143 8456 23291 23293
+ 7389 1
+ 17 2528
= 23295 23296
spec 9242 142 9243
spec 23297 1 23298
subst 23286 4629 23287 23294 23299
subst 23286 23287 23281 23288 23300
= 23282 13
spec 4573 5 4574
refl 4648
law 23304
subst 23302 4647 22214 23303 23305
subst 23284 22801 23281 23301 23306
subst 23283 4648 23281 23307 23305
+ 142 13
+ 547 9294
= 23310 1
+ 5 7075
= 23312 8
refl 23177
law 23314
subst 23313 4647 22214 23303 23315
spec 4586 1 4587
spec 9741 5 23317
subst 23311 23177 23281 23316 23318
= 23275 2528
refl 4628
law 23321
subst 23320 8 13 9542 23322
subst 23276 23309 23281 23319 23323
subst 23276 23281 4648 23308 23324
subst 23277 4647 127 23280 23325
subst 23276 128 17 22857 23326
mp 23273 23274 23327
intro 23328
mp 15892 2304 23329
intro 23330
gen 23331
mp 131 2304 23332
intro 23333
dne 23334
mp 2525 2304 23335
intro 23336
gen 23337
mp 131 2304 23338
intro 23339
dne 23340
intro 23341
intro 23342
gen 23343
gen 23344
gen 23345
mp 141 23272 23346
intro 23347
= 11875 1
spec 121 0 2304
= 4299 1
subst 23351 5 1 2304 11879
mp 23349 23350 23352
intro 23353
intro 23354
gen 23355
gen 23356
mp 126 23348 23357
intro 23358
= 11900 208
spec 115 51 2304
= 1 6
subst 23362 208 252 11919 22599
subst 11904 252 208 23363 11902
mp 23360 23361 23364
intro 23365
gen 23366
mp 118 23359 23367
intro 23368
spec 110 1 2304
mp 3 23370 18641
intro 23371
gen 23372
mp 113 23369 23373
intro 23374
= 11905 1
spec 105 0 2304
mp 23376 23377 11909
intro 23378
gen 23379
mp 108 23375 23380
intro 23381
* 1 0
= 23383 0
spec 100 0 2304
mul0 1
law 23386
mp 23384 23385 23387
intro 23388
gen 23389
mp 103 23382 23390
intro 23391
spec 95 1 2304
mp 56 23393 3428
intro 23394
gen 23395
mp 98 23392 23396
intro 23397
spec 90 51 2304
mp 53 23399 9397
intro 23400
gen 23401
mp 93 23398 23402
intro 23403
* 69 208
* 17 236
= 23405 23406
imp 84 23407
all 23408
* 59 0
* 5 23383
= 23410 23411
ind 84
* 69 0
= 23414 1
= 18449 70
= 1 19362
refl 23383
law 23418
subst 23417 23383 0 23387 23419
refl 19362
law 23421
subst 23416 0 23383 23420 23422
= 1 18449
mul0 5
law 23425
subst 23424 19362 0 23426 23422
subst 2568 19362 23411 23423 23427
mul0 59
law 23429
subst 23415 0 23411 23428 23430
mp 23412 23413 23431
* 646 6
= 23433 1
+ 82 69
* 646 5
+ 23436 646
= 23437 1
+ 83 69
+ 12577 646
= 23440 1
+ 59 5
* 17 23442
+ 69 17
* 127 23444
= 23445 272
= 1 22188
mulS 5 1
law 23448
refl 236
law 23450
subst 23447 236 23442 23449 23451
refl 23443
law 23453
subst 23446 23442 236 23452 23454
= 1 23445
* 127 433
+ 12577 272
= 23457 23458
spec 10165 59 10166
spec 23459 5 23460
subst 23456 23443 23439 23461 23454
subst 23441 23443 23406 23455 23462
= 23437 11660
refl 23435
law 23465
subst 23464 82 83 2304 23466
subst 23438 23439 23406 23463 23467
mulS 69 1
law 23469
subst 23434 23435 23406 23468 23470
intro 23471
gen 23472
mp 23409 23432 23473
gen 23474
gen 23475
mp 87 23404 23476
intro 23477
* 20702 5
= 23479 1
* 1 18
* 5 20702
= 23482 1
+ 2417 64
+ 9953 2700
= 23485 1
+ 70 64
+ 163 2700
= 23488 1255
spec 66 1 2304
spec 65 5 23490
refl 23487
law 23492
subst 23489 64 59 23491 23493
= 23485 22267
spec 65 17 23490
refl 23484
law 23497
subst 23495 2417 70 23496 23498
subst 23486 23487 77 23494 23499
* 5 128
+ 9953 59
= 23501 23502
spec 73 17 9389
spec 23503 5 23504
subst 23483 23484 77 23500 23505
* 20702 1
* 1 20702
= 23507 23508
spec 66 18 2304
spec 23509 1 23510
subst 23480 23481 77 23506 23511
gen 23512
gen 23513
gen 23514
mp 81 23478 23515
intro 23516
* 17 22392
+ 69 235
= 23518 23519
imp 72 23520
all 23521
* 5 11905
+ 59 19362
= 23523 23524
ind 72
* 17 11875
= 23527 1
= 69 1
+ 59 0
+ 69 0
= 23531 433
refl 23530
law 23533
subst 23532 0 19362 23427 23534
= 1 23531
add0 59
law 23537
subst 23536 23530 59 23538 23534
subst 23529 23530 23524 23535 23539
= 23527 70
refl 23523
law 23542
subst 23541 11905 1 11909 23543
subst 23528 59 23524 23540 23544
mp 23525 23526 23545
* 127 22407
= 23547 1
* 17 9
* 127 22405
= 23550 1
+ 68 17
* 127 18
+ 23553 127
= 23554 1
+ 71 17
+ 646 163
+ 23557 127
= 23558 1
+ 70 17
+ 69 23560
+ 163 127
+ 646 23562
= 23563 647
mulS 17 1
law 23565
subst 22110 235 23560 23566 22112
refl 23561
law 23568
subst 23564 23560 235 23567 23569
+ 23557 1
+ 646 1255
= 23571 23572
+ 14831 1
+ 701 8
= 23574 23575
all 23576
spec 23 69 2304
spec 23577 70 23578
spec 23573 17 23579
subst 23559 23561 23519 23570 23580
= 23554 4594
refl 23552
law 23583
subst 23582 68 71 2304 23584
subst 23555 23556 23519 23581 23585
mulS 17 8
law 23587
subst 23551 23552 23519 23586 23588
= 23547 272
refl 23518
law 23591
subst 23590 22392 9 22410 23592
subst 23548 23549 23519 23589 23593
intro 23594
gen 23595
mp 23522 23546 23596
gen 23597
gen 23598
mp 75 23517 23599
intro 23600
= 236 13423
imp 65 23602
all 23603
= 23383 48
ind 65
= 19362 1
subst 23607 0 48 14768 23387
mp 23605 23606 23608
= 22188 1
= 23444 1
+ 64 5
* 6 17
= 1 23613
spec 62 1 2304
spec 61 5 23615
refl 13423
law 23617
subst 23614 13423 23612 23616 23618
= 23444 42
refl 23442
law 23621
subst 23620 59 64 2304 23622
subst 23611 23612 13423 23619 23623
subst 23610 23442 13423 23624 23449
intro 23625
gen 23626
mp 23604 23609 23627
gen 23628
mp 67 23601 23629
intro 23630
* 6 208
+ 236 208
= 23632 23633
imp 61 23634
all 23635
+ 23383 0
= 21308 23637
ind 61
= 21312 1
+ 19362 0
= 1 23641
add0 23383
law 23643
refl 23637
law 23645
subst 23642 23637 23383 23644 23646
subst 2568 23383 23637 23647 23420
subst 23640 0 23637 23648 21316
mp 23638 23639 23649
* 183 6
= 23651 1
+ 12128 183
= 23653 1
+ 60 6
+ 69 5
+ 23656 183
= 23657 1
+ 60 5
s 23659
+ 23656 17
s 23661
= 23662 1
+ 23442 1
s 23664
+ 23444 5
s 23666
= 23667 1
+ 23442 208
+ 23444 6
= 23670 22624
refl 23669
law 23672
subst 23671 23442 236 23452 23673
= 1 23670
addS 23442 1
law 23676
subst 23675 23669 23665 23677 23673
subst 23668 23669 23633 23674 23678
= 23662 208
+ 23656 1
+ 433 5
= 23681 23682
+ 1525 1
+ 647 5
= 23684 23685
all 23686
spec 29 59 2304
spec 23687 1 23688
spec 23683 5 23689
refl 23660
law 23691
subst 23680 23659 23664 23690 23692
subst 23663 23665 23633 23679 23693
addS 60 5
law 23695
subst 23658 23660 23633 23694 23696
= 23653 22628
subst 23698 58 60 2304 21431
subst 23654 23655 23633 23697 23699
mulS 6 1
law 23701
subst 23652 21429 23633 23700 23702
intro 23703
gen 23704
mp 23636 23650 23705
gen 23706
mp 63 23631 23707
intro 23708
* 51 208
= 23710 208
imp 56 23711
all 23712
* 51 0
= 23714 0
ind 56
mul0 51
law 23717
mp 23715 23716 23718
* 51 6
= 23720 1
+ 55 51
+ 1330 51
= 23723 1
+ 55 0
s 23725
+ 1330 0
s 23727
= 23728 1
subst 16245 55 1 2304 16247
= 23728 208
add0 55
law 23732
refl 23726
law 23734
subst 23731 23725 55 23733 23735
subst 23729 16236 208 23730 23736
addS 55 0
law 23738
subst 23724 23726 208 23737 23739
mulS 51 1
law 23741
subst 23721 23722 208 23740 23742
intro 23743
gen 23744
mp 23713 23719 23745
mp 57 23709 23746
intro 23747
= 9336 1
+ 23383 1
+ 19362 5
= 23751 1
= 23751 13
refl 23750
law 23754
subst 23753 23383 0 23387 23755
subst 23752 2 1 18641 23756
mulS 1 0
law 23758
subst 23749 23750 1 23757 23759
gen 23760
mp 54 23748 23761
intro 23762
* 0 208
= 23764 0
imp 49 23765
all 23766
= 1060 0
ind 49
mp 23768 23769 16839
* 0 6
= 23771 1
+ 48 0
+ 14754 0
= 23774 1
add0 48
law 23776
subst 23775 48 0 2304 23777
mulS 0 1
law 23779
subst 23772 23773 0 23778 23780
intro 23781
gen 23782
mp 23767 23770 23783
mp 50 23763 23784
intro 23785
= 128 25
imp 23787 5178
= 143 8
imp 23789 18689
all 23790
spec 40 17 2304
spec 23791 5 23792
spec 23788 1 23793
= 150 1
= 20228 1
spec 14 5 11901
subst 23796 13 8 23797 2304
subst 23795 42 8 23798 20262
mp 36 23794 23799
intro 23800
gen 23801
gen 23802
gen 23803
mp 47 23786 23804
intro 23805
+ 17 208
= 23807 22392
imp 23808 37
imp 38 23809
all 23810
= 11875 11905
imp 23812 119
ind 38
subst 23351 11905 1 11909 2304
subst 717 11875 1 23815 22640
intro 23816
mp 23813 23814 23817
= 22676 9
inj 25 8
law 23820
+ 127 6
= 23822 1
subst 23823 22392 9 22410 2304
= 1 23822
addS 17 1
law 23826
refl 23807
law 23828
subst 23825 23807 22676 23827 23829
subst 22679 23807 9 23824 23830
mp 23819 23821 23831
mp 36 2304 23832
intro 23833
intro 23834
gen 23835
mp 23811 23818 23836
gen 23837
gen 23838
mp 41 23806 23839
intro 23840
+ 127 18
= 23842 1
+ 20702 5
= 23844 1
+ 9294 1
+ 20791 1
= 23847 10017
spec 9242 17 9243
spec 23848 1 23849
= 23844 13
spec 4595 5 4596
refl 19
law 23853
subst 23851 18 9294 23852 23854
subst 23845 23846 31 23850 23855
= 1 23844
+ 20702 1
= 23858 10016
spec 4650 5 4651
spec 23859 1 23860
subst 23857 19 20 23861 23854
subst 23843 19 31 23856 23862
gen 23863
gen 23864
gen 23865
mp 35 23841 23866
intro 23867
+ 17 13
+ 150 17
= 1 23870
spec 4650 1 4651
spec 9241 5 23872
refl 26
law 23874
subst 23871 26 23869 23873 23875
= 23842 128
refl 20
law 23878
subst 23877 8 13 9542 23879
subst 23843 23869 26 23876 23880
subst 23845 20 26 23881 23861
gen 23882
gen 23883
gen 23884
mp 30 23868 23885
intro 23886
+ 18 208
+ 17 22392
= 23888 23889
imp 21 23890
all 23891
+ 8 0
+ 5 11905
= 23893 23894
ind 21
+ 18 0
= 23897 1
= 18 25
= 1 11875
refl 11905
law 23901
subst 23900 11905 1 11909 23902
refl 8
law 23904
subst 23899 1 11905 23903 23905
add0 8
law 23907
subst 23898 8 23894 23906 23908
mp 23895 23896 23909
+ 20702 6
= 23911 1
s 19
s 23844
= 23914 1
s 20
s 23842
= 23917 1
+ 17 9
+ 127 22405
= 23920 128
refl 23919
law 23922
subst 23921 9 22392 22413 23923
= 1 23920
addS 17 8
law 23926
subst 23925 23919 23916 23927 23923
subst 23918 23919 23889 23924 23928
= 23914 208
refl 23913
law 23931
subst 23930 19 20 2304 23932
subst 23915 23916 23889 23929 23933
addS 18 1
law 23935
subst 23912 23913 23889 23934 23936
intro 23937
gen 23938
mp 23892 23910 23939
gen 23940
gen 23941
mp 24 23887 23942
intro 23943
= 22392 11847
imp 14 23945
all 23946
= 11905 2
ind 14
= 1 20731
refl 2
law 23951
subst 23950 2 1 18641 23952
subst 23349 1 2 23953 11909
mp 23948 23949 23954
s 13
= 1 11850
spec 11 1 2304
spec 10 5 23958
subst 23957 11847 23956 23959 11921
= 22405 208
refl 9
law 23962
subst 23961 8 13 2304 23963
subst 22406 23956 11847 23960 23964
subst 22636 9 11847 23965 22410
intro 23966
gen 23967
mp 23947 23955 23968
gen 23969
mp 16 23944 23970
intro 23971
+ 6 208
s 22392
= 23973 23974
imp 10 23975
all 23976
+ 208 0
= 23978 11906
ind 10
+ 6 0
= 23981 1
subst 22577 1 11905 23903 22599
add0 208
law 23984
subst 23982 208 11906 23983 23985
mp 23979 23980 23986
+ 183 6
= 23988 1
s 7
s 11853
= 23991 1
s 9
s 22405
= 23994 208
refl 23993
law 23996
subst 23995 9 22392 22413 23997
= 23991 208
refl 23990
law 24000
subst 23999 7 9 2304 24001
subst 23992 23993 23974 23998 24002
addS 6 1
law 24004
subst 23989 23990 23974 24003 24005
intro 24006
gen 24007
mp 23977 23987 24008
gen 24009
mp 12 23972 24010
intro 24011
+ 0 208
= 24013 208
imp 3 24014
all 24015
= 16834 0
ind 3
mp 24017 24018 16836
+ 0 6
= 24020 1
s 2
s 20731
= 24023 208
refl 24022
law 24025
subst 24024 2 1 2304 24026
addS 0 1
law 24028
subst 24021 24022 208 24027 24029
intro 24030
gen 24031
mp 24016 24019 24032
mp 4 24012 24033"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 11
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 11 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 3 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False)))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0)))) ∧ (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0))) → (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 + n3) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∃ n3 : Nat, ((n1 + n3) = n2))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))))))))))))))) :=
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
