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
* 82 1
+ 86 82
s 87
v n5
* 88 89
s 90
= 85 91
imp 92 10
all 93
imp 94 10
* 2 91
+ 96 83
= 26 97
imp 98 10
all 99
imp 100 10
imp 101 10
imp 95 102
imp 103 10
+ 83 2
= 105 6
imp 106 10
all 107
imp 108 10
+ 6 2
= 110 4
imp 111 10
all 112
imp 113 10
* 82 5
+ 115 6
s 116
* 117 26
s 118
= 105 119
imp 120 10
all 121
imp 122 10
* 2 119
+ 124 82
= 33 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 123 130
imp 131 10
imp 114 132
imp 109 133
all 134
= 32 89
imp 136 10
all 137
imp 138 10
* 31 5
+ 140 82
s 141
* 142 26
s 143
= 105 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 82
= 33 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 139 157
all 158
s 89
+ 160 2
v n9
= 161 162
imp 163 10
all 164
imp 165 10
+ 4 2
= 167 40
imp 168 10
all 169
imp 170 10
= 0 24
s 40
* 89 173
+ 174 4
s 175
v n10
* 176 177
s 178
= 25 179
imp 180 10
all 181
imp 182 10
v n11
* 2 179
+ 185 14
= 184 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 183 191
imp 192 10
+ 174 0
s 194
* 195 177
s 196
= 32 197
imp 198 10
all 199
imp 200 10
* 2 197
+ 202 6
= 184 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 201 208
imp 209 10
* 33 89
* 26 4
+ 211 212
* 213 14
+ 214 6
s 215
+ 216 2
* 160 173
+ 218 4
s 219
* 220 177
s 221
= 217 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 215
= 184 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 210 235
imp 193 236
imp 172 237
imp 171 238
imp 166 239
all 240
all 241
all 242
all 243
all 244
= 110 89
imp 246 10
all 247
imp 248 10
+ 14 2
= 250 26
imp 251 10
all 252
imp 253 10
= 3 14
imp 255 10
all 256
imp 257 10
s 26
* 0 259
+ 260 14
s 261
* 262 40
s 263
= 32 264
imp 265 10
all 266
imp 267 10
* 2 264
+ 269 6
= 162 270
imp 271 10
all 272
imp 273 10
imp 274 10
imp 268 275
imp 276 10
= 2 82
imp 277 278
imp 258 279
imp 254 280
all 281
all 282
imp 249 283
all 284
imp 245 285
imp 159 286
imp 135 287
imp 104 288
all 289
all 290
all 291
all 292
all 293
all 294
* 14 160
+ 296 14
s 297
* 298 33
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 40 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 2 83
imp 313 314
all 315
imp 114 316
imp 249 317
all 318
imp 245 319
imp 159 320
imp 135 321
imp 104 322
all 323
all 324
all 325
all 326
all 327
all 328
* 82 24
+ 330 82
s 331
* 332 0
s 333
= 85 334
imp 335 10
all 336
imp 337 10
* 2 334
+ 339 83
= 4 340
imp 341 10
all 342
imp 343 10
imp 344 10
imp 338 345
imp 346 10
= 32 334
imp 348 10
all 349
imp 350 10
+ 339 6
= 4 352
imp 353 10
all 354
imp 355 10
imp 356 10
imp 351 357
imp 358 10
imp 359 314
imp 347 360
all 361
all 362
all 363
all 364
* 117 89
s 366
= 105 367
imp 368 10
all 369
imp 370 10
* 2 367
+ 372 82
= 26 373
imp 374 10
all 375
imp 376 10
imp 377 10
imp 371 378
imp 379 10
imp 114 380
imp 109 381
all 382
= 105 14
imp 384 10
all 385
imp 386 10
= 250 0
imp 388 10
all 389
imp 390 10
+ 86 14
s 392
* 393 4
s 394
= 32 395
imp 396 10
all 397
imp 398 10
* 2 395
+ 400 6
= 89 401
imp 402 10
all 403
imp 404 10
imp 405 10
imp 399 406
imp 407 10
imp 408 278
imp 391 409
imp 387 410
imp 383 411
all 412
all 413
all 414
all 415
all 416
= 25 4
imp 418 10
all 419
imp 420 10
* 24 1
+ 422 82
s 423
* 424 89
s 425
= 32 426
imp 427 10
all 428
imp 429 10
* 2 426
+ 431 6
= 26 432
imp 433 10
all 434
imp 435 10
imp 436 10
imp 430 437
imp 438 10
imp 439 278
imp 421 440
imp 159 441
all 442
all 443
all 444
all 445
all 446
all 447
v n15
= 161 449
imp 450 10
all 451
imp 452 10
v n14
= 167 454
imp 455 10
all 456
imp 457 10
s 454
* 89 459
+ 460 4
s 461
v n16
* 462 463
s 464
= 25 465
imp 466 10
all 467
imp 468 10
v n17
* 2 465
+ 471 14
= 470 472
imp 473 10
all 474
imp 475 10
imp 476 10
imp 469 477
imp 478 10
+ 460 0
s 480
* 481 463
s 482
= 32 483
imp 484 10
all 485
imp 486 10
* 2 483
+ 488 6
= 470 489
imp 490 10
all 491
imp 492 10
imp 493 10
imp 487 494
imp 495 10
v n13
* 497 89
v n12
* 499 4
+ 498 500
* 501 14
+ 502 6
s 503
+ 504 2
* 160 459
+ 506 4
s 507
* 508 463
s 509
= 505 510
imp 511 10
all 512
imp 513 10
* 2 510
+ 515 503
= 470 516
imp 517 10
all 518
imp 519 10
imp 520 10
imp 514 521
imp 522 10
imp 496 523
imp 479 524
imp 172 525
imp 458 526
imp 453 527
all 528
all 529
all 530
all 531
all 532
+ 259 2
= 534 177
imp 535 10
all 536
imp 537 10
+ 89 2
= 539 162
imp 540 10
all 541
imp 542 10
= 4 1
s 162
* 26 545
+ 546 89
s 547
* 548 184
s 549
= 3 550
imp 551 10
all 552
imp 553 10
* 2 550
+ 555 0
= 499 556
imp 557 10
all 558
imp 559 10
imp 560 10
imp 554 561
imp 562 10
+ 546 4
s 564
* 565 184
s 566
= 25 567
imp 568 10
all 569
imp 570 10
* 2 567
+ 572 14
= 499 573
imp 574 10
all 575
imp 576 10
imp 577 10
imp 571 578
imp 579 10
* 259 545
+ 581 89
s 582
* 583 184
s 584
= 32 585
imp 586 10
all 587
imp 588 10
* 2 585
+ 590 6
= 499 591
imp 592 10
all 593
imp 594 10
imp 595 10
imp 589 596
imp 597 10
= 2 215
imp 598 599
imp 580 600
imp 563 601
imp 544 602
imp 543 603
imp 538 604
imp 533 605
all 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
all 617
imp 618 10
imp 448 619
imp 620 10
imp 621 10
imp 417 622
imp 623 10
imp 624 10
imp 365 625
imp 626 10
imp 627 10
imp 329 628
imp 629 10
imp 630 10
imp 295 631
imp 632 10
imp 633 10
imp 81 634
imp 635 10"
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
s 51
+ 717 1
* 0 283
+ 719 0
s 720
* 721 364
s 722
= 718 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 51
= 512 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
* 0 561
+ 737 5
s 738
* 739 512
s 740
= 216 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 0
= 519 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 363 754
imp 229 755
all 756
= 7 364
imp 758 89
all 759
imp 760 89
* 6 561
+ 762 0
s 763
* 764 512
s 765
= 216 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 0
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 761 779
all 780
+ 563 1
v n9
= 782 783
imp 784 89
all 785
imp 786 89
= 128 690
imp 788 89
all 789
imp 790 89
= 112 168
s 690
* 364 793
+ 794 127
s 795
v n10
* 796 797
s 798
= 169 799
imp 800 89
all 801
imp 802 89
v n11
* 1 799
+ 805 17
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
+ 794 112
s 814
* 815 797
s 816
= 7 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 5
= 804 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 519 364
* 512 127
+ 831 832
* 833 17
+ 834 5
s 835
+ 836 1
* 563 793
+ 838 127
s 839
* 840 797
s 841
= 837 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 835
= 804 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 830 855
imp 813 856
imp 792 857
imp 791 858
imp 787 859
all 860
all 861
all 862
all 863
all 864
= 8 364
imp 866 89
all 867
imp 868 89
= 25 512
imp 870 89
all 871
imp 872 89
= 665 17
imp 874 89
all 875
imp 876 89
s 512
* 112 878
+ 879 17
s 880
* 881 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 5
= 783 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 896 191
imp 877 897
imp 873 898
all 899
all 900
imp 869 901
all 902
imp 865 903
imp 781 904
imp 757 905
imp 736 906
all 907
all 908
all 909
all 910
all 911
all 912
* 17 563
+ 914 17
s 915
* 916 519
s 917
= 7 918
imp 919 89
all 920
imp 921 89
* 1 918
+ 923 5
= 690 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 922 929
imp 930 89
= 1 51
imp 931 932
all 933
imp 363 934
imp 869 935
all 936
imp 865 937
imp 781 938
imp 757 939
imp 736 940
all 941
all 942
all 943
all 944
all 945
all 946
* 0 168
+ 948 0
s 949
* 950 112
s 951
= 718 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 51
= 127 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
= 7 952
imp 966 89
all 967
imp 968 89
+ 957 5
= 127 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 977 932
imp 965 978
all 979
all 980
all 981
all 982
* 739 364
s 984
= 216 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 0
= 512 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 363 998
imp 229 999
all 1000
+ 719 17
s 1002
* 1003 127
s 1004
= 7 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 5
= 364 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 191
imp 375 1019
imp 225 1020
imp 1001 1021
all 1022
all 1023
all 1024
all 1025
all 1026
= 169 127
imp 1028 89
all 1029
imp 1030 89
* 168 283
+ 1032 0
s 1033
* 1034 364
s 1035
= 7 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 5
= 512 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 191
imp 1031 1050
imp 781 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
v n15
= 782 1059
imp 1060 89
all 1061
imp 1062 89
v n14
= 128 1064
imp 1065 89
all 1066
imp 1067 89
s 1064
* 364 1069
+ 1070 127
s 1071
v n16
* 1072 1073
s 1074
= 169 1075
imp 1076 89
all 1077
imp 1078 89
v n17
* 1 1075
+ 1081 17
= 1080 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1079 1087
imp 1088 89
+ 1070 112
s 1090
* 1091 1073
s 1092
= 7 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 5
= 1080 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
v n13
* 1107 364
v n12
* 1109 127
+ 1108 1110
* 1111 17
+ 1112 5
s 1113
+ 1114 1
* 563 1069
+ 1116 127
s 1117
* 1118 1073
s 1119
= 1115 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 1113
= 1080 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1106 1133
imp 1089 1134
imp 792 1135
imp 1068 1136
imp 1063 1137
all 1138
all 1139
all 1140
all 1141
all 1142
+ 878 1
= 1144 797
imp 1145 89
all 1146
imp 1147 89
+ 364 1
= 1149 783
imp 1150 89
all 1151
imp 1152 89
= 127 283
s 783
* 512 1155
+ 1156 364
s 1157
* 1158 804
s 1159
= 665 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 112
= 1109 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
+ 1156 127
s 1174
* 1175 804
s 1176
= 169 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 17
= 1109 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 878 1155
+ 1191 364
s 1192
* 1193 804
s 1194
= 7 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 5
= 1109 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
= 1 835
imp 1208 1209
imp 1190 1210
imp 1173 1211
imp 1154 1212
imp 1153 1213
imp 1148 1214
imp 1143 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
imp 1228 89
imp 1058 1229
imp 1230 89
imp 1231 89
imp 1027 1232
imp 1233 89
imp 1234 89
imp 983 1235
imp 1236 89
imp 1237 89
imp 947 1238
imp 1239 89
imp 1240 89
imp 913 1241
imp 1242 89
hyp
mp 716 1244 1244
mp 913 1244 1244
mp 947 1244 1244
mp 983 1244 1244
mp 1027 1244 1244
mp 1058 1244 1244
mp 1228 1250 1244
intro 1251
mp 1231 1249 1252
intro 1253
mp 1234 1248 1254
intro 1255
mp 1237 1247 1256
intro 1257
mp 1240 1246 1258
intro 1259
mp 1243 1245 1260
intro 1261
intro 1262
* 690 512
+ 1264 831
* 1265 112
+ 1266 17
s 1267
+ 1268 1
= 1269 1195
imp 1270 89
all 1271
imp 1272 89
+ 1200 1267
= 1109 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
s 519
s 797
* 1282 1283
+ 1284 512
s 1285
* 1286 1109
s 1287
= 169 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 17
= 1107 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
= 7 1288
imp 1302 89
all 1303
imp 1304 89
+ 1293 5
= 1107 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 104
imp 1301 1314
s 804
* 793 1316
+ 1317 519
s 1318
* 1319 1107
s 1320
= 169 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 17
= 1064 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
= 7 1321
imp 1335 89
all 1336
imp 1337 89
+ 1326 5
= 1064 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 104
imp 1334 1347
all 1348
* 283 1064
s 1350
= 169 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 17
= 1059 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
= 7 1351
imp 1365 89
all 1366
imp 1367 89
+ 1356 5
= 1059 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1376 104
imp 1364 1377
all 1378
all 1379
= 1073 462
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 460 1385
imp 1386 89
= 1073 617
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 616 1392
imp 1393 89
imp 1394 104
imp 1387 1395
all 1396
all 1397
all 1398
spec 630 804 1244
spec 1399 797 1400
spec 1380 839 1401
spec 1349 1 1402
spec 1315 835 1403
mp 1208 1404 1244
+ 1282 1
= 1406 804
imp 1407 89
all 1408
imp 1409 89
+ 512 1
= 1411 797
imp 1412 89
all 1413
imp 1414 89
= 364 561
* 519 1283
+ 1417 512
s 1418
* 1419 1109
s 1420
= 562 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 127
= 1107 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
+ 1417 364
s 1435
* 1436 1109
s 1437
= 7 1438
imp 1439 89
all 1440
imp 1441 89
* 1 1438
+ 1443 5
= 1107 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1442 1449
imp 1450 89
* 783 519
+ 1452 1264
* 1453 127
+ 1454 5
s 1455
+ 1456 1
= 1457 1288
imp 1458 89
all 1459
imp 1460 89
+ 1293 1455
= 1107 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1451 1469
imp 1434 1470
imp 1416 1471
imp 1415 1472
imp 1410 1473
+ 793 1
= 1475 1109
imp 1476 89
all 1477
imp 1478 89
+ 519 1
= 1480 804
imp 1481 89
all 1482
imp 1483 89
= 512 563
* 690 1316
+ 1486 519
s 1487
* 1488 1107
s 1489
= 169 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 17
= 1064 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
+ 1486 512
s 1504
* 1505 1107
s 1506
= 7 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 5
= 1064 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
* 797 690
+ 1521 1452
* 1522 17
+ 1523 5
s 1524
+ 1525 1
= 1526 1321
imp 1527 89
all 1528
imp 1529 89
+ 1326 1524
= 1064 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1530 1536
imp 1537 89
imp 1520 1538
imp 1503 1539
imp 1485 1540
imp 1484 1541
imp 1479 1542
all 1543
+ 1155 1
= 1545 1107
imp 1546 89
all 1547
imp 1548 89
+ 690 1
= 1550 1109
imp 1551 89
all 1552
imp 1553 89
= 519 168
s 1109
* 783 1556
+ 1557 690
s 1558
* 1559 1064
s 1560
= 169 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 17
= 1059 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
+ 1557 112
s 1575
* 1576 1064
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 1059 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
* 804 783
+ 1592 1521
* 1593 17
+ 1594 5
s 1595
+ 1596 1
* 1155 1556
+ 1598 690
s 1599
* 1600 1064
s 1601
= 1597 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 1595
= 1059 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1591 1615
imp 1574 1616
imp 1555 1617
imp 1554 1618
imp 1549 1619
all 1620
all 1621
+ 1283 1
= 1623 1064
imp 1624 89
all 1625
imp 1626 89
= 128 1107
imp 1628 89
all 1629
imp 1630 89
s 1107
* 797 1632
+ 1633 127
s 1634
* 1635 1059
s 1636
= 169 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 17
= 1073 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
+ 1633 112
s 1651
* 1652 1059
s 1653
= 7 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 5
= 1073 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
* 1109 797
* 804 127
+ 1668 1669
* 1670 17
+ 1671 5
s 1672
+ 1673 1
* 1283 1632
+ 1675 127
s 1676
* 1677 1059
s 1678
= 1674 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 1672
= 1073 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1667 1692
imp 1650 1693
imp 792 1694
imp 1631 1695
imp 1627 1696
all 1697
all 1698
all 1699
spec 1142 364 1244
spec 1700 127 1701
spec 1622 112 1702
spec 1544 17 1703
spec 1474 5 1704
mp 1148 1705 1244
mp 1153 1706 1244
mp 1154 1707 1244
mp 1173 1708 1244
mp 1190 1709 1244
mp 1281 1405 1710
intro 1711
intro 1712
intro 1713
intro 1714
intro 1715
intro 1716
intro 1717
gen 1718
gen 1719
gen 1720
gen 1721
gen 1722
gen 1723
gen 1724
gen 1725
gen 1726
gen 1727
gen 1728
gen 1729
mp 1228 1263 1730
intro 1731
= 216 1036
imp 1733 89
all 1734
imp 1735 89
+ 1041 0
= 512 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1736 1742
imp 1743 89
* 283 561
+ 1745 0
s 1746
* 1747 512
s 1748
= 169 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 17
= 519 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
= 7 1749
imp 1763 89
all 1764
imp 1765 89
+ 1754 5
= 519 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1774 104
imp 1762 1775
* 561 563
+ 1777 0
s 1778
* 1779 519
s 1780
= 169 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 17
= 690 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
= 7 1781
imp 1795 89
all 1796
imp 1797 89
+ 1786 5
= 690 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1806 104
imp 1794 1807
all 1808
* 283 690
s 1810
= 169 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 17
= 783 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
= 7 1811
imp 1825 89
all 1826
imp 1827 89
+ 1816 5
= 783 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 104
imp 1824 1837
all 1838
all 1839
* 6 168
+ 1841 0
= 797 462
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 460 1847
imp 1848 89
= 797 617
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 616 1854
imp 1855 89
imp 1856 104
imp 1849 1857
all 1858
all 1859
all 1860
spec 630 364 1244
spec 1861 127 1862
spec 1840 1842 1863
spec 1809 1 1864
spec 1776 0 1865
mp 1049 1866 1244
spec 780 5 1244
mp 1031 1868 1244
mp 1744 1867 1869
intro 1870
intro 1871
intro 1872
gen 1873
gen 1874
gen 1875
gen 1876
gen 1877
gen 1878
mp 1058 1732 1879
intro 1880
= 216 1005
imp 1882 89
all 1883
imp 1884 89
+ 1010 0
= 364 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
+ 737 112
s 1894
* 1895 364
s 1896
= 169 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 17
= 512 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
= 7 1897
imp 1911 89
all 1912
imp 1913 89
+ 1902 5
= 512 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1914 1920
imp 1921 89
imp 1922 104
imp 1910 1923
* 0 563
+ 1925 127
s 1926
* 1927 512
s 1928
= 169 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 17
= 519 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
= 7 1929
imp 1943 89
all 1944
imp 1945 89
+ 1934 5
= 519 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 104
imp 1942 1955
all 1956
* 283 519
s 1958
= 169 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 17
= 690 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
= 7 1959
imp 1973 89
all 1974
imp 1975 89
+ 1964 5
= 690 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 104
imp 1972 1985
all 1986
all 1987
+ 948 5
= 783 462
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 460 1994
imp 1995 89
= 783 617
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 616 2001
imp 2002 89
imp 2003 104
imp 1996 2004
all 2005
all 2006
all 2007
spec 630 127 1244
spec 2008 112 2009
spec 1988 1989 2010
spec 1957 1 2011
spec 1924 0 2012
mp 1018 2013 1244
spec 1000 5 1244
mp 225 2015 1244
mp 375 2016 1244
mp 1893 2014 2017
intro 2018
intro 2019
intro 2020
intro 2021
gen 2022
gen 2023
gen 2024
gen 2025
gen 2026
mp 1027 1881 2027
intro 2028
* 721 127
s 2030
= 169 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 17
= 364 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
= 7 2031
imp 2045 89
all 2046
imp 2047 89
+ 2036 5
= 364 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 2056 104
imp 2044 2057
+ 737 0
s 2059
* 2060 364
s 2061
= 169 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 17
= 512 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
= 7 2062
imp 2076 89
all 2077
imp 2078 89
+ 2067 5
= 512 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 104
imp 2075 2088
all 2089
* 283 512
s 2091
= 169 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 17
= 519 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
= 7 2092
imp 2106 89
all 2107
imp 2108 89
+ 2097 5
= 519 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 104
imp 2105 2118
all 2119
all 2120
* 0 6
+ 2122 0
= 690 462
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 460 2128
imp 2129 89
= 690 617
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 616 2135
imp 2136 89
imp 2137 104
imp 2130 2138
all 2139
all 2140
all 2141
spec 630 112 1244
spec 2142 17 2143
spec 2121 2123 2144
spec 2090 1 2145
spec 2058 51 2146
mp 977 2147 1244
mp 965 2148 1244
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
gen 2154
mp 983 2029 2155
intro 2156
= 7 127
imp 2158 89
all 2159
imp 2160 89
* 168 563
+ 2162 168
s 2163
* 2164 519
s 2165
= 7 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 5
= 690 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 932
all 2180
imp 2161 2181
imp 761 2182
imp 936 2183
all 2184
= 2 127
imp 2186 89
all 2187
imp 2188 89
= 2 112
imp 2190 89
all 2191
imp 2192 89
* 2060 512
s 2194
= 7 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 5
= 519 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 932
all 2209
imp 2193 2210
imp 2189 2211
ind 936
= 718 2195
imp 2214 89
all 2215
imp 2216 89
+ 2200 51
= 519 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
+ 1925 0
s 2226
* 2227 519
s 2228
= 169 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 17
= 690 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 2229
imp 2243 89
all 2244
imp 2245 89
+ 2234 5
= 690 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 104
imp 2242 2255
* 0 878
+ 2257 0
s 2258
* 2259 690
s 2260
= 169 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 17
= 783 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
= 7 2261
imp 2275 89
all 2276
imp 2277 89
+ 2266 5
= 783 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 104
imp 2274 2287
all 2288
* 283 783
s 2290
= 169 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 17
= 797 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
= 7 2291
imp 2305 89
all 2306
imp 2307 89
+ 2296 5
= 797 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 104
imp 2304 2317
all 2318
all 2319
= 804 462
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 460 2325
imp 2326 89
= 804 617
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 616 2332
imp 2333 89
imp 2334 104
imp 2327 2335
all 2336
all 2337
all 2338
spec 630 512 1244
spec 2339 364 2340
spec 2320 720 2341
spec 2289 1 2342
spec 2256 51 2343
mp 2208 2344 1244
mp 2225 2345 1244
intro 2346
gen 2347
intro 2348
intro 2349
mp 2212 2213 2350
+ 879 283
s 2352
* 2353 690
s 2354
= 7 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 5
= 783 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
all 2369
* 168 783
s 2371
= 7 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 5
= 797 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
* 5 561
+ 2389 6
= 804 318
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 307 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
all 2400
spec 335 519 1244
spec 2401 512 2402
spec 2388 2390 2403
= 5 51
* 127 1282
+ 2406 127
s 2407
* 2408 783
s 2409
= 7 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 5
= 797 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
all 2424
* 168 797
s 2426
= 7 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 5
= 804 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
= 1109 318
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 307 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
all 2453
spec 335 690 1244
spec 2454 519 2455
spec 2443 915 2456
= 17 51
= 112 1
* 364 112
* 127 283
+ 2460 2461
* 2462 5
+ 2463 1
* 364 561
+ 832 2465
* 2466 1
+ 2467 5
= 2468 51
= 1 17
+ 2406 561
s 2471
* 2472 783
s 2473
= 169 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 17
= 797 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 562 561
imp 2488 89
all 2489
imp 2490 89
= 562 519
imp 2492 89
all 2493
imp 2494 89
= 782 690
imp 2496 89
all 2497
imp 2498 89
= 782 563
imp 2500 89
all 2501
imp 2502 89
+ 794 563
s 2504
* 2505 797
s 2506
= 7 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 5
= 804 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 191
imp 2503 2521
imp 2499 2522
= 25 783
imp 2524 89
all 2525
imp 2526 89
= 1144 17
imp 2528 89
all 2529
imp 2530 89
+ 1156 17
s 2532
* 2533 804
s 2534
= 7 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 5
= 1109 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
imp 2548 191
imp 2531 2549
imp 2527 2550
all 2551
= 8 783
imp 2553 89
all 2554
imp 2555 89
= 25 797
imp 2557 89
all 2558
imp 2559 89
* 112 1283
+ 2561 17
s 2562
* 2563 1109
s 2564
= 7 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 5
= 1107 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 191
imp 877 2579
imp 2560 2580
all 2581
all 2582
imp 2556 2583
= 782 1107
imp 2585 89
all 2586
imp 2587 89
= 128 1109
imp 2589 89
all 2590
imp 2591 89
* 364 1556
+ 2593 127
s 2594
* 2595 1064
s 2596
= 169 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 17
= 1059 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
+ 2593 112
s 2611
* 2612 1064
s 2613
= 7 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 5
= 1059 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
* 804 364
* 797 127
+ 2628 2629
* 2630 17
+ 2631 5
s 2632
+ 2633 1
* 563 1556
+ 2635 127
s 2636
* 2637 1064
s 2638
= 2634 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 2632
= 1059 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2627 2652
imp 2610 2653
imp 792 2654
imp 2592 2655
imp 2588 2656
all 2657
all 2658
all 2659
all 2660
all 2661
= 7 783
imp 2663 89
all 2664
imp 2665 89
* 6 793
+ 2667 0
s 2668
* 2669 797
s 2670
= 216 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 0
= 804 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2666 2684
all 2685
= 8 690
imp 2687 89
all 2688
imp 2689 89
* 0 793
+ 2691 5
s 2692
* 2693 797
s 2694
= 216 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 0
= 804 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2690 2708
imp 229 2709
all 2710
* 0 1282
+ 2712 0
s 2713
* 2714 783
s 2715
= 718 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 51
= 797 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
+ 2691 0
s 2730
* 2731 797
s 2732
= 718 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 51
= 804 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
* 0 1155
+ 2747 5
s 2748
* 2749 804
s 2750
= 216 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 0
= 1109 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
imp 2556 2764
imp 229 2765
all 2766
= 7 797
imp 2768 89
all 2769
imp 2770 89
* 6 1155
+ 2772 0
s 2773
* 2774 804
s 2775
= 216 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 0
= 1109 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2771 2789
all 2790
= 782 1064
imp 2792 89
all 2793
imp 2794 89
* 364 1632
+ 2796 127
s 2797
* 2798 1059
s 2799
= 169 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 17
= 1073 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
+ 2796 112
s 2814
* 2815 1059
s 2816
= 7 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 5
= 1073 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
* 1109 364
+ 2831 832
* 2832 17
+ 2833 5
s 2834
+ 2835 1
* 563 1632
+ 2837 127
s 2838
* 2839 1059
s 2840
= 2836 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 2834
= 1073 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
imp 2830 2854
imp 2813 2855
imp 792 2856
imp 1631 2857
imp 2795 2858
all 2859
all 2860
all 2861
all 2862
all 2863
= 8 797
imp 2865 89
all 2866
imp 2867 89
= 25 804
imp 2869 89
all 2870
imp 2871 89
* 112 1316
+ 2873 17
s 2874
* 2875 1107
s 2876
= 7 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 5
= 1064 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
imp 2890 191
imp 877 2891
imp 2872 2892
all 2893
all 2894
imp 2868 2895
all 2896
imp 2864 2897
imp 2791 2898
imp 2767 2899
imp 2746 2900
+ 2747 0
s 2902
* 2903 804
s 2904
= 718 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 51
= 1109 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
* 0 1283
+ 2919 5
s 2920
* 2921 1109
s 2922
= 216 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 0
= 1107 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2868 2936
imp 229 2937
all 2938
= 7 804
imp 2940 89
all 2941
imp 2942 89
* 6 1283
+ 2944 0
s 2945
* 2946 1109
s 2947
= 216 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 0
= 1107 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2943 2961
all 2962
= 837 1120
imp 2964 89
all 2965
imp 2966 89
+ 1125 835
= 1080 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 1106 2975
imp 1089 2976
imp 792 2977
imp 1068 2978
imp 1063 2979
all 2980
all 2981
all 2982
all 2983
all 2984
= 8 804
imp 2986 89
all 2987
imp 2988 89
= 25 1109
imp 2990 89
all 2991
imp 2992 89
* 112 1556
+ 2994 17
s 2995
* 2996 1064
s 2997
= 7 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 5
= 1059 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
imp 3011 191
imp 877 3012
imp 2993 3013
all 3014
all 3015
imp 2989 3016
all 3017
imp 2985 3018
imp 2963 3019
imp 2939 3020
imp 2918 3021
all 3022
* 721 1109
s 3024
= 718 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 51
= 1107 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
* 739 1107
s 3039
= 216 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 0
= 1064 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 363 3053
imp 229 3054
all 3055
= 7 1109
imp 3057 89
all 3058
imp 3059 89
* 764 1107
s 3061
= 216 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 0
= 1064 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3060 3075
all 3076
= 782 1073
imp 3078 89
all 3079
imp 3080 89
* 796 1080
s 3082
= 169 3083
imp 3084 89
all 3085
imp 3086 89
v n18
* 1 3083
+ 3089 17
= 3088 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3087 3095
imp 3096 89
* 815 1080
s 3098
= 7 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 5
= 3088 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
* 840 1080
s 3113
= 837 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 835
= 3088 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 3112 3127
imp 3097 3128
imp 792 3129
imp 791 3130
imp 3081 3131
all 3132
all 3133
all 3134
all 3135
all 3136
= 8 1109
imp 3138 89
all 3139
imp 3140 89
* 881 1059
s 3142
= 7 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 5
= 1073 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 191
imp 877 3157
imp 873 3158
all 3159
all 3160
imp 3141 3161
all 3162
imp 3137 3163
imp 3077 3164
imp 3056 3165
imp 3038 3166
all 3167
all 3168
* 721 1107
s 3170
= 718 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 51
= 1064 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
* 739 1064
s 3185
= 216 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 0
= 1059 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
imp 363 3199
imp 229 3200
all 3201
* 764 1064
s 3203
= 216 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 0
= 1059 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 761 3217
all 3218
* 796 3088
s 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
v n19
* 1 3221
+ 3227 17
= 3226 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3225 3233
imp 3234 89
* 815 3088
s 3236
= 7 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 5
= 3226 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
* 840 3088
s 3251
= 837 3252
imp 3253 89
all 3254
imp 3255 89
* 1 3252
+ 3257 835
= 3226 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3256 3263
imp 3264 89
imp 3250 3265
imp 3235 3266
imp 792 3267
imp 791 3268
imp 787 3269
all 3270
all 3271
all 3272
all 3273
all 3274
* 881 1073
s 3276
= 7 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 5
= 1080 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 191
imp 877 3291
imp 873 3292
all 3293
all 3294
imp 869 3295
all 3296
imp 3275 3297
imp 3219 3298
imp 3202 3299
imp 3184 3300
all 3301
all 3302
all 3303
= 1059 729
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 727 3309
imp 3310 89
= 1073 747
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 745 3316
imp 3317 89
imp 363 3318
imp 229 3319
all 3320
= 1073 772
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 770 3326
imp 3327 89
imp 761 3328
all 3329
v n20
= 3331 806
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 803 3336
imp 3337 89
= 3331 823
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 821 3343
imp 3344 89
= 3331 848
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 846 3350
imp 3351 89
imp 3345 3352
imp 3338 3353
imp 792 3354
imp 791 3355
imp 787 3356
all 3357
all 3358
all 3359
all 3360
all 3361
= 3088 889
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 887 3367
imp 3368 89
imp 3369 191
imp 877 3370
imp 873 3371
all 3372
all 3373
imp 869 3374
all 3375
imp 3362 3376
imp 3330 3377
imp 3321 3378
imp 3311 3379
all 3380
all 3381
all 3382
all 3383
spec 912 783 1244
spec 3384 690 3385
spec 3304 519 3386
spec 3169 512 3387
spec 3023 364 3388
spec 2901 127 3389
mp 2729 3390 1244
mp 2711 3391 1244
mp 2686 3392 1244
mp 2662 3393 1244
spec 2584 112 3394
= 562 690
imp 3396 89
all 3397
imp 3398 89
= 128 561
imp 3400 89
all 3401
imp 3402 89
= 1149 563
imp 3404 89
all 3405
imp 3406 89
= 782 5
imp 3408 89
all 3409
imp 3410 89
= 1149 5
imp 3412 89
all 3413
imp 3414 89
imp 3411 3415
imp 3407 3416
= 1411 17
imp 3418 89
all 3419
imp 3420 89
= 1411 5
imp 3422 89
all 3423
imp 3424 89
imp 108 3425
imp 3421 3426
all 3427
spec 125 112 1244
spec 3428 283 3429
spec 3417 519 3430
spec 102 112 1244
mp 3403 3431 3432
mp 3399 3433 1244
mp 791 3395 3434
spec 2552 283 3435
spec 2523 5 3436
mp 2495 3437 1244
spec 92 283 1244
mp 2491 3438 3439
mp 2487 3440 1244
refl 5
law 3442
subst 2470 5 0 3441 3443
* 2466 0
+ 3445 1
= 3446 51
= 1 5
+ 794 364
s 3449
* 3450 797
s 3451
= 7 3452
imp 3453 89
all 3454
imp 3455 89
* 1 3452
+ 3457 5
= 804 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3456 3463
imp 3464 89
imp 3465 932
= 128 519
imp 3467 89
all 3468
imp 3469 89
mp 791 1244 3434
spec 3417 512 3430
mp 3403 3472 3432
mp 2495 3473 1244
mp 3470 3471 3474
spec 3466 1 3475
mp 2423 3476 1244
refl 1
law 3478
subst 3448 1 51 3477 3479
+ 3445 51
= 3481 1
+ 0 51
spec 3 51 1244
+ 1 51
= 3481 3485
* 2462 0
= 3445 1
* 112 127
* 112 364
+ 3490 127
+ 3489 3491
* 3492 0
mul0 3492
law 3494
* 1 0
= 3445 3496
= 2466 1
+ 3489 127
+ 3490 3499
* 127 512
* 127 364
+ 3502 1
+ 3501 3503
+ 3501 1
+ 3502 3505
= 3504 3506
* 364 519
+ 3508 8
+ 3508 1
+ 5 3510
= 3509 3511
all 3512
spec 34 3490 1244
spec 3513 3489 3514
spec 3507 127 3515
+ 3490 2461
+ 3501 2465
= 3518 3505
= 2465 1
+ 51 112
* 127 3521
+ 51 127
* 364 3523
= 3524 1
+ 127 3489
+ 1 364
= 1149 3527
spec 15 127 1244
spec 3528 3489 3529
* 127 51
* 127 112
+ 3531 3532
* 364 51
* 364 127
+ 3534 3535
= 3536 1
+ 127 3532
+ 364 3535
= 3539 1149
* 364 1
* 1 364
= 3541 3542
spec 66 127 1244
spec 3543 112 3544
refl 3538
law 3546
subst 3540 3532 3489 3545 3547
+ 1 3535
= 3536 3549
spec 53 127 1244
refl 3533
law 3552
subst 3550 3531 127 3551 3553
subst 3537 3538 3526 3548 3554
* 364 216
+ 3534 3541
= 3556 3557
* 512 8
* 512 5
* 512 1
+ 3560 3561
= 3559 3562
all 3563
spec 74 127 1244
spec 3564 51 3565
spec 3558 112 3566
subst 3525 3533 3526 3555 3567
subst 3525 3526 3499 3530 3568
= 2465 3541
= 561 1
+ 112 51
+ 1 127
= 128 3573
spec 15 112 1244
spec 3574 51 3575
+ 127 51
= 1 3577
= 3577 1
+ 112 0
s 3580
+ 127 0
s 3582
= 3583 193
add0 112
law 3585
refl 3581
law 3587
subst 3584 3580 112 3586 3588
addS 112 0
law 3590
subst 3579 3581 283 3589 3591
refl 3572
law 3593
subst 3578 3572 283 3592 3594
subst 3571 3572 3521 3576 3595
refl 2461
law 3597
subst 3570 283 3521 3596 3598
subst 3520 3522 3499 3569 3599
refl 3517
law 3601
subst 3519 2461 3499 3600 3602
+ 1 2465
= 2466 3604
* 1 512
= 3561 3606
spec 66 364 1244
spec 3607 112 3608
refl 2462
law 3610
subst 3605 2460 3490 3609 3611
subst 3498 3517 3500 3603 3612
subst 3498 3500 3492 3516 3613
refl 3487
law 3615
subst 3497 2462 3492 3614 3616
subst 3488 3493 0 3495 3617
+ 3487 51
refl 3619
law 3620
subst 3486 3487 0 3618 3621
subst 3482 3483 51 3484 3622
subst 3447 51 1 3480 3623
subst 2469 0 5 3444 3624
* 2466 17
+ 3626 5
s 3627
+ 3628 1
* 561 1282
+ 3630 561
s 3631
* 3632 783
s 3633
= 3629 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 3627
= 797 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
= 665 3634
imp 3648 89
all 3649
imp 3650 89
+ 3639 112
= 797 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
+ 838 563
s 3660
* 3661 797
s 3662
= 562 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 127
= 804 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
= 7 3663
imp 3677 89
all 3678
imp 3679 89
+ 3668 5
= 804 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 2459
imp 3676 3689
+ 1191 878
s 3691
* 3692 804
s 3693
= 169 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 17
= 1109 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 7 3694
imp 3708 89
all 3709
imp 3710 89
+ 3699 5
= 1109 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 104
imp 3707 3720
all 3721
* 283 1109
s 3723
= 169 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 17
= 1107 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
= 7 3724
imp 3738 89
all 3739
imp 3740 89
+ 3729 5
= 1107 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 3749 104
imp 3737 3750
all 3751
all 3752
* 283 878
+ 3754 283
= 1064 462
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 460 3760
imp 3761 89
= 1064 617
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 616 3767
imp 3768 89
imp 3769 104
imp 3762 3770
all 3771
all 3772
all 3773
spec 630 783 1244
spec 3774 690 3775
spec 3753 3755 3776
spec 3722 17 3777
spec 3690 2464 3778
mp 3659 3779 1244
= 283 283
= 561 561
= 665 2507
imp 3783 89
all 3784
imp 3785 89
+ 2512 112
= 804 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
* 512 563
+ 831 3795
* 3796 112
+ 3797 5
s 3798
+ 3799 1
= 3800 3663
imp 3801 89
all 3802
imp 3803 89
+ 3668 3798
= 804 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3465 3812
imp 3794 3813
imp 3782 3814
imp 2499 3815
imp 787 3816
= 1144 783
imp 3818 89
all 3819
imp 3820 89
= 563 563
+ 1156 878
s 3823
* 3824 804
s 3825
= 169 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 17
= 1109 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
+ 1156 512
s 3840
* 3841 804
s 3842
= 7 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 5
= 1109 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
* 519 878
+ 1264 3857
* 3858 17
+ 3859 5
s 3860
+ 3861 1
= 3862 3694
imp 3863 89
all 3864
imp 3865 89
+ 3699 3860
= 1109 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3856 3874
imp 3839 3875
imp 3822 3876
imp 3821 3877
imp 1148 3878
all 3879
= 1406 797
imp 3881 89
all 3882
imp 3883 89
= 878 168
+ 1417 1282
s 3886
* 3887 1109
s 3888
= 169 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 17
= 1107 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
+ 1417 112
s 3903
* 3904 1109
s 3905
= 7 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 5
= 1107 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
* 690 1282
+ 1452 3920
* 3921 17
+ 3922 5
s 3923
+ 3924 1
+ 1284 1282
s 3926
* 3927 1109
s 3928
= 3925 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 3923
= 1107 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3919 3942
imp 3902 3943
imp 3885 3944
imp 3884 3945
imp 1410 3946
all 3947
all 3948
= 128 804
imp 3950 89
all 3951
imp 3952 89
+ 1486 127
s 3954
* 3955 1107
s 3956
= 169 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 17
= 1064 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
+ 1486 112
s 3971
* 3972 1107
s 3973
= 7 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 5
= 1064 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
* 783 127
+ 1521 3988
* 3989 17
+ 3990 5
s 3991
+ 3992 1
+ 1317 127
s 3994
* 3995 1107
s 3996
= 3993 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 3991
= 1064 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
imp 3987 4010
imp 3970 4011
imp 792 4012
imp 3953 4013
imp 1479 4014
all 4015
all 4016
all 4017
spec 2661 112 1244
spec 4018 283 4019
spec 3949 112 4020
spec 3880 5 4021
spec 3817 1 4022
mp 3399 4023 1244
mp 2495 4024 1244
refl 283
law 4026
mp 3781 4025 4027
mp 2487 4028 1244
mp 2423 4029 1244
mp 3647 3780 4030
subst 2459 2464 51 3625 4031
mp 2458 1244 4032
intro 4033
gen 4034
mp 2425 2457 4035
intro 4036
dne 4037
mp 2405 1244 4038
intro 4039
gen 4040
mp 2370 2404 4041
intro 4042
dne 4043
intro 4044
gen 4045
intro 4046
intro 4047
intro 4048
gen 4049
mp 2185 2351 4050
intro 4051
intro 4052
intro 4053
intro 4054
gen 4055
gen 4056
gen 4057
gen 4058
gen 4059
gen 4060
mp 947 2157 4061
intro 4062
s 283
+ 4064 1
= 4065 17
imp 4066 89
all 4067
imp 4068 89
+ 3754 17
s 4070
* 4071 690
s 4072
= 7 4073
imp 4074 89
all 4075
imp 4076 89
* 1 4073
+ 4078 5
= 783 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4077 4084
imp 4085 89
imp 4086 191
imp 4069 4087
imp 873 4088
all 4089
all 4090
imp 761 4091
imp 902 4092
all 4093
= 25 364
imp 4095 89
all 4096
imp 4097 89
+ 1925 17
s 4099
* 4100 519
s 4101
= 7 4102
imp 4103 89
all 4104
imp 4105 89
* 1 4102
+ 4107 5
= 690 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4106 4113
imp 4114 89
imp 4115 191
imp 225 4116
imp 4098 4117
all 4118
all 4119
imp 2189 4120
ind 902
= 216 4102
imp 4123 89
all 4124
imp 4125 89
+ 4107 0
= 690 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
+ 2257 112
s 4135
* 4136 690
s 4137
= 169 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 17
= 783 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
= 7 4138
imp 4152 89
all 4153
imp 4154 89
+ 4143 5
= 783 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 104
imp 4151 4164
+ 2712 127
s 4166
* 4167 783
s 4168
= 169 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 17
= 797 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
= 7 4169
imp 4183 89
all 4184
imp 4185 89
+ 4174 5
= 797 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
imp 4194 104
imp 4182 4195
all 4196
* 283 797
s 4198
= 169 4199
imp 4200 89
all 4201
imp 4202 89
* 1 4199
+ 4204 17
= 804 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4203 4210
imp 4211 89
= 7 4199
imp 4213 89
all 4214
imp 4215 89
+ 4204 5
= 804 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 104
imp 4212 4225
all 4226
all 4227
= 1109 462
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 460 4233
imp 4234 89
= 1109 617
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 616 4240
imp 4241 89
imp 4242 104
imp 4235 4243
all 4244
all 4245
all 4246
spec 630 519 1244
spec 4247 512 4248
spec 4228 738 4249
spec 4197 1 4250
spec 4165 0 4251
mp 4115 4252 1244
= 8 512
imp 4254 89
all 4255
imp 4256 89
+ 2257 5
s 4258
* 4259 690
s 4260
= 216 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 0
= 783 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4257 4274
imp 229 4275
spec 4276 5 1244
mp 225 4277 1244
mp 4098 4278 1244
mp 4134 4253 4279
intro 4280
intro 4281
intro 4282
gen 4283
gen 4284
intro 4285
mp 4121 4122 4286
= 17 193
imp 4288 89
all 4289
= 5 0
imp 4291 89
spec 198 5 1244
= 0 5
= 0 1
imp 4295 89
imp 229 4296
spec 189 0 1244
spec 4297 5 4298
= 216 4064
imp 4300 89
all 4301
imp 4302 89
s 561
= 216 4304
imp 4305 89
all 4306
imp 4307 89
+ 4304 1
= 4309 5
imp 4310 89
all 4311
imp 4312 89
imp 4313 229
imp 4308 4314
imp 108 229
imp 225 4316
all 4317
s 168
spec 125 51 1244
spec 4318 4319 4320
spec 4315 5 4321
= 2 283
imp 4323 89
all 4324
imp 4325 89
imp 97 220
spec 175 0 1244
spec 4327 168 4328
spec 97 168 1244
mp 4326 4329 4330
mp 4303 4322 4331
mp 4069 4332 1244
mp 225 4299 4333
subst 2470 5 0 1244 3443
mp 4294 4334 4335
intro 4336
mp 4292 4293 4337
= 7 799
imp 4339 89
all 4340
imp 4341 89
+ 805 5
= 804 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
all 4351
* 168 804
s 4353
= 7 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 5
= 1109 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
= 1107 318
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 307 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
all 4380
spec 335 783 1244
spec 4381 690 4382
spec 4370 880 4383
= 17 0
+ 1156 112
s 4386
* 4387 804
s 4388
= 7 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 5
= 1109 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 89
all 4403
* 168 1109
s 4405
= 7 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 5
= 1107 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
+ 2406 5
= 1064 318
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 307 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
all 4433
spec 335 797 1244
spec 4434 783 4435
spec 4422 4423 4436
= 112 0
= 127 1
* 833 5
+ 4440 1
* 1265 1
+ 4442 5
= 4443 0
= 169 1160
imp 4445 89
all 4446
imp 4447 89
+ 1165 17
= 1109 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
= 1144 364
imp 4457 89
all 4458
imp 4459 89
= 1406 512
imp 4461 89
all 4462
imp 4463 89
= 7 1421
imp 4465 89
all 4466
imp 4467 89
+ 1426 5
= 1107 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 191
imp 4464 4477
imp 1415 4478
= 1475 17
imp 4480 89
all 4481
imp 4482 89
+ 1486 17
s 4484
* 4485 1107
s 4486
= 7 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 5
= 1064 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 191
imp 4483 4501
imp 2872 4502
all 4503
= 1411 878
imp 4505 89
all 4506
imp 4507 89
= 1480 1282
imp 4509 89
all 4510
imp 4511 89
= 1406 5
imp 4513 89
all 4514
imp 4515 89
= 1480 5
imp 4517 89
all 4518
imp 4519 89
imp 4516 4520
imp 4512 4521
= 1550 17
imp 4523 89
all 4524
imp 4525 89
= 1550 5
imp 4527 89
all 4528
imp 4529 89
imp 108 4530
imp 4526 4531
all 4532
spec 125 364 1244
spec 4533 563 4534
spec 4522 783 4535
spec 102 364 1244
mp 4508 4536 4537
mp 1148 4538 1244
mp 1415 1244 4539
spec 4504 127 4540
spec 4479 5 4541
mp 1153 4542 1244
s 878
+ 4544 1
= 4545 364
imp 4546 89
all 4547
imp 4548 89
= 1144 4544
imp 4550 89
all 4551
imp 4552 89
s 1282
= 1406 4554
imp 4555 89
all 4556
imp 4557 89
+ 4554 1
= 4559 5
imp 4560 89
all 4561
imp 4562 89
imp 4563 4516
imp 4558 4564
= 1475 5
imp 4566 89
all 4567
imp 4568 89
imp 108 4569
imp 4483 4570
all 4571
s 563
spec 125 563 1244
spec 4572 4573 4574
spec 4565 127 4575
= 1406 6
imp 4577 89
all 4578
imp 4579 89
imp 4520 4580
spec 175 364 1244
spec 4581 563 4582
mp 4508 4583 4537
mp 4553 4576 4584
mp 4549 4585 1244
mp 4460 4543 4586
mp 4456 4587 1244
subst 2470 5 0 4588 3443
* 1265 0
+ 4590 1
= 4591 0
= 1144 112
imp 4593 89
all 4594
imp 4595 89
= 113 783
imp 4597 89
all 4598
imp 4599 89
= 128 797
imp 4601 89
all 4602
imp 4603 89
= 1406 127
imp 4605 89
all 4606
imp 4607 89
+ 1417 127
s 4609
* 4610 1109
s 4611
= 7 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 5
= 1107 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 191
imp 4608 4626
imp 4604 4627
spec 4504 17 4540
spec 4628 1 4629
= 665 783
imp 4631 89
all 4632
imp 4633 89
= 113 283
imp 4635 89
all 4636
imp 4637 89
= 562 5
imp 4639 89
all 4640
imp 4641 89
imp 4642 635
imp 3403 4643
= 1149 17
imp 4645 89
all 4646
imp 4647 89
imp 108 3415
imp 4648 4649
all 4650
spec 125 17 1244
spec 4651 168 4652
spec 4644 690 4653
spec 102 17 1244
mp 4638 4654 4655
subst 2868 127 168 1244 1244
mp 4634 4656 4657
mp 4600 4630 4658
= 4545 283
imp 4660 89
all 4661
imp 4662 89
= 4559 6
imp 4664 89
all 4665
imp 4666 89
imp 4667 4516
spec 252 563 1244
spec 4668 17 4669
subst 4563 127 168 1244 1244
mp 4663 4670 4671
mp 4596 4659 4672
mp 4402 4673 1244
subst 3448 1 0 4674 3479
+ 4590 0
= 4676 1
+ 0 0
add0 0
law 4679
+ 1 0
= 4676 4681
* 833 0
= 4590 1
+ 3501 3508
* 4685 0
mul0 4685
law 4687
= 4590 3496
= 1265 1
+ 3508 3501
* 512 690
+ 4692 1
+ 1 4692
= 4693 4694
spec 15 3508 1244
spec 4695 3501 4696
+ 3508 832
+ 4692 831
= 4699 4693
* 519 1
* 1 519
= 4701 4702
spec 66 512 1244
spec 4703 127 4704
refl 4698
law 4706
subst 4700 832 3501 4705 4707
+ 1 831
= 1265 4709
* 690 1
* 1 690
= 4711 4712
spec 66 519 1244
spec 4713 364 4714
refl 833
law 4716
subst 4710 831 3508 4715 4717
subst 4690 4698 4691 4708 4718
subst 4690 4691 4685 4697 4719
refl 4683
law 4721
subst 4689 833 4685 4720 4722
subst 4684 4686 0 4688 4723
+ 4683 0
refl 4725
law 4726
subst 4682 4683 0 4724 4727
subst 4677 4678 0 4680 4728
subst 4592 0 1 4675 4729
subst 4444 0 5 4589 4730
* 1265 17
+ 4732 5
s 4733
+ 4734 1
= 4735 1195
imp 4736 89
all 4737
imp 4738 89
+ 1200 4733
= 1109 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
= 562 1195
imp 4748 89
all 4749
imp 4750 89
+ 1200 127
= 1109 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
= 782 1288
imp 4760 89
all 4761
imp 4762 89
+ 1293 364
= 1107 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4763 4769
imp 4770 89
imp 1313 4439
imp 4771 4772
spec 1349 112 1402
spec 4773 4441 4774
mp 4759 4775 1244
= 127 168
= 364 283
= 665 1421
imp 4779 89
all 4780
imp 4781 89
+ 1426 112
= 1107 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
* 1453 112
+ 4791 5
s 4792
+ 4793 1
= 4794 1288
imp 4795 89
all 4796
imp 4797 89
+ 1293 4792
= 1107 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4625 4806
imp 4790 4807
imp 4778 4808
imp 1415 4809
imp 1410 4810
= 512 561
+ 1486 364
s 4813
* 4814 1107
s 4815
= 7 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 5
= 1064 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
imp 4829 1538
imp 1503 4830
imp 4812 4831
imp 1484 4832
imp 1479 4833
all 4834
spec 1622 17 1702
spec 4835 5 4836
spec 4811 1 4837
mp 1148 4838 1244
mp 1153 4839 1244
mp 4777 4840 1244
mp 4456 4841 1244
mp 4402 4842 1244
mp 4747 4776 4843
subst 4439 4441 0 4731 4844
mp 4438 1244 4845
intro 4846
gen 4847
mp 4404 4437 4848
intro 4849
dne 4850
mp 4385 1244 4851
intro 4852
gen 4853
mp 4352 4384 4854
intro 4855
dne 4856
mp 4291 1244 4857
intro 4858
gen 4859
mp 4290 4338 4860
intro 4861
dne 4862
intro 4863
intro 4864
intro 4865
gen 4866
gen 4867
intro 4868
intro 4869
gen 4870
mp 4094 4287 4871
intro 4872
intro 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
gen 4880
gen 4881
mp 913 4063 4882
intro 4883
imp 363 268
imp 229 4885
all 4886
+ 364 17
+ 4888 1
= 4889 5
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 229 4897
imp 4898 89
imp 4899 89
all 4900
+ 512 112
+ 4902 1
= 4903 5
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 271 4908
imp 4909 89
imp 4910 89
imp 229 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
spec 281 113 1244
spec 4916 5 4917
* 563 5
s 4919
= 562 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 127
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
= 169 519
imp 4934 89
all 4935
imp 4936 89
* 168 690
s 4938
= 7 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 5
= 783 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
imp 4952 325
imp 4937 4953
all 4954
all 4955
imp 4956 89
imp 4933 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 699 650
imp 683 4966
all 4967
all 4968
imp 4969 89
all 4970
imp 869 268
imp 229 4972
all 4973
imp 4952 650
imp 4937 4975
all 4976
all 4977
imp 4978 89
all 4979
imp 4980 89
imp 3425 4981
imp 4974 4982
imp 229 4983
imp 2385 650
imp 511 4985
all 4986
all 4987
imp 4988 89
all 4989
imp 4990 89
imp 4520 4991
imp 271 4992
imp 229 4993
all 4994
= 804 521
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 518 5000
imp 5001 89
imp 5002 650
imp 511 5003
all 5004
all 5005
imp 5006 89
all 5007
imp 5008 89
imp 4530 5009
imp 271 5010
imp 229 5011
all 5012
all 5013
spec 663 127 1244
spec 5014 112 5015
spec 4995 17 5016
spec 4984 1 5017
mp 229 5018 1244
mp 4887 5019 1244
= 1149 4888
imp 5021 89
all 5022
imp 5023 89
= 1411 4902
imp 5025 89
all 5026
imp 5027 89
imp 4907 3425
imp 5028 5029
= 1480 17
imp 5031 89
all 5032
imp 5033 89
imp 108 4520
imp 5034 5035
all 5036
+ 127 5
spec 125 127 1244
spec 5037 5038 5039
spec 5030 1 5040
= 5038 5038
spec 5022 5 1244
refl 5038
law 5044
mp 5042 5043 5045
intro 5046
mp 5024 5041 5047
mp 4893 5048 1244
mp 3415 5020 5049
* 878 5
s 5051
= 782 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 364
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
= 169 690
imp 5066 89
all 5067
imp 5068 89
imp 2385 325
imp 5069 5070
all 5071
all 5072
imp 5073 89
imp 5065 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
* 563 112
s 5083
= 562 5084
imp 5085 89
all 5086
imp 5087 89
* 1 5084
+ 5089 127
= 5 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
= 7 381
imp 5098 89
all 5099
imp 5100 89
* 1 381
+ 5102 5
= 127 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5101 5108
imp 5109 89
= 112 5103
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5101 5115
imp 5116 89
imp 5110 5117
imp 4937 5118
all 5119
all 5120
imp 5121 89
imp 5097 5122
imp 5123 89
imp 5124 89
all 5125
imp 869 416
imp 229 5127
all 5128
imp 4257 497
imp 229 5130
all 5131
* 878 127
s 5133
= 169 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 17
= 5 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
= 364 521
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 518 5152
imp 5153 89
imp 5154 535
imp 5069 5155
all 5156
all 5157
imp 5158 89
imp 5147 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 264 5164
imp 5132 5165
imp 493 5166
imp 264 368
imp 229 5168
all 5169
= 169 384
imp 5171 89
all 5172
imp 5173 89
* 1 384
+ 5175 17
= 5 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
= 512 692
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 689 5188
imp 5189 89
= 112 692
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 689 5195
imp 5196 89
imp 5190 5197
imp 511 5198
all 5199
all 5200
imp 5201 89
imp 5183 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 363 5207
imp 5170 5208
imp 359 5209
all 5210
spec 551 1 1244
spec 550 5 5212
spec 5211 112 5213
spec 5167 17 5214
mp 225 5215 1244
mp 5129 5216 1244
= 4903 17
imp 5218 89
all 5219
imp 5220 89
= 113 4902
imp 5222 89
all 5223
imp 5224 89
+ 519 127
= 128 5226
imp 5227 89
all 5228
imp 5229 89
+ 5226 1
= 5231 5
imp 5232 89
all 5233
imp 5234 89
imp 5235 635
imp 5230 5236
spec 4651 4888 4652
spec 5237 5 5238
+ 17 364
= 5240 4888
spec 5223 364 1244
+ 1 112
= 113 5243
spec 15 17 1244
spec 5244 364 5245
mp 5241 5242 5246
intro 5247
mp 5225 5239 5248
mp 5221 5249 1244
mp 117 5217 5250
* 1282 5
s 5252
= 1144 5253
imp 5254 89
all 5255
imp 5256 89
* 1 5253
+ 5258 512
= 17 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
= 169 783
imp 5267 89
all 5268
imp 5269 89
imp 2440 325
imp 5270 5271
all 5272
all 5273
imp 5274 89
imp 5266 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
spec 5281 1 1244
imp 4952 5117
imp 4937 5285
all 5286
all 5287
imp 5288 89
imp 5097 5289
imp 5290 89
spec 5077 17 1244
mp 5097 1244 1244
= 665 690
imp 5294 89
all 5295
imp 5296 89
= 364 2110
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 2109 5302
imp 5303 89
= 127 2110
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 2109 5309
imp 5310 89
imp 5304 5311
imp 5297 5312
= 364 692
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 689 5318
imp 5319 89
imp 5190 5320
imp 5270 5321
all 5322
spec 5323 5 1244
spec 5313 1 5324
mp 4937 5325 1244
imp 2316 5304
imp 5297 5327
imp 2440 5190
imp 5270 5329
all 5330
spec 5331 5 1244
spec 5328 1 5332
mp 4937 5333 1244
mp 4952 5334 1244
mp 5110 5326 5335
intro 5336
intro 5337
gen 5338
gen 5339
mp 5288 5293 5340
intro 5341
mp 5291 5292 5342
intro 5343
mp 5079 5284 5344
intro 5345
intro 5346
mp 5121 1244 1244
intro 5348
intro 5349
mp 5123 1244 5350
intro 5351
dne 5352
mp 5121 5347 5353
intro 5354
intro 5293
intro 5356
mp 5123 1244 5357
intro 5358
dne 5359
mp 5097 5355 5360
intro 5361
mp 5124 5362 1244
mp 5283 1244 5363
intro 5364
gen 5365
mp 5126 5251 5366
intro 5367
dne 5368
mp 5082 1244 5369
intro 5370
gen 5371
mp 4971 5050 5372
intro 5373
dne 5374
intro 5375
mp 4893 1244 1244
intro 5377
intro 5378
mp 4895 1244 5379
intro 5380
dne 5381
mp 4893 5376 5382
intro 5383
mp 4887 1244 1244
intro 5385
intro 5386
mp 4895 1244 5387
intro 5388
dne 5389
mp 4887 5384 5390
intro 5391
mp 4896 1244 1244
intro 5393
intro 5394
mp 4898 1244 5395
intro 5396
dne 5397
mp 4896 5392 5398
intro 5399
mp 229 1244 1244
intro 5401
intro 5402
mp 4898 1244 5403
intro 5404
dne 5405
mp 229 5400 5406
intro 5407
mp 4899 5408 1244
mp 4965 1244 5409
intro 5410
gen 5411
mp 4901 4918 5412
intro 5413
dne 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 716 4884 5419
intro 5420
imp 699 5117
imp 1031 5422
all 5423
all 5424
imp 5425 89
all 5426
imp 5427 89
imp 264 5428
all 5429
= 25 17
imp 5431 89
all 5432
imp 5433 89
spec 5429 5 1244
spec 92 5 1244
mp 5434 5435 5436
intro 5437
= 169 561
imp 5439 89
all 5440
imp 5441 89
imp 5442 5422
all 5443
all 5444
imp 5445 89
all 5446
imp 5447 89
imp 423 5448
imp 5429 5449
all 5450
= 2 17
imp 5452 89
all 5453
imp 5454 89
= 169 0
imp 5456 89
all 5457
imp 5458 89
imp 5459 651
all 5460
all 5461
imp 5462 89
all 5463
imp 5464 89
imp 5455 5465
ind 5429
= 512 5103
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5101 5472
imp 5473 89
= 0 318
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 307 5479
imp 5480 89
imp 5474 5481
imp 5459 5482
all 5483
all 5484
spec 5463 0 1244
= 169 17
imp 5487 89
all 5488
imp 5489 89
spec 181 5 1244
= 665 0
imp 5492 89
all 5493
imp 5494 89
= 665 5
imp 5496 89
all 5497
imp 5498 89
imp 97 5499
imp 5495 5500
= 562 17
imp 5502 89
all 5503
imp 5504 89
imp 108 4642
imp 5505 5506
all 5507
spec 125 6 1244
spec 5508 0 5509
spec 5501 5 5510
mp 5459 5511 1244
spec 97 5 1244
mp 5455 5512 5513
mp 5490 5491 5514
intro 5515
dne 5516
intro 5517
intro 5518
gen 5519
gen 5520
mp 5485 5486 5521
intro 5522
intro 5523
mp 5466 5467 5524
mp 264 1244 1244
= 169 563
imp 5527 89
all 5528
imp 5529 89
imp 4952 535
imp 5530 5531
all 5532
all 5533
imp 5534 89
all 5535
imp 5536 89
imp 2117 89
all 5538
imp 699 89
all 5540
imp 5541 89
= 783 318
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 307 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
all 5552
spec 335 364 1244
spec 5553 127 5554
spec 5542 5 5555
= 169 878
imp 5557 89
all 5558
imp 5559 89
imp 2385 5197
imp 5560 5561
all 5562
all 5563
imp 5564 89
all 5565
imp 5566 89
* 561 364
s 5568
= 169 5569
imp 5570 89
all 5571
imp 5572 89
* 1 5569
+ 5574 17
= 5 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5573 5580
imp 5581 89
imp 5320 5197
imp 683 5583
all 5584
all 5585
imp 5586 89
imp 5582 5587
imp 5588 89
imp 5589 89
all 5590
= 216 364
imp 5592 89
all 5593
imp 5594 89
= 59 512
imp 5596 89
all 5597
imp 5598 89
imp 869 5599
imp 229 5600
all 5601
* 563 512
s 5603
= 169 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 17
= 5 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
= 512 4945
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 4943 5622
imp 5623 89
= 112 4945
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 4943 5629
imp 5630 89
imp 5624 5631
imp 4937 5632
all 5633
all 5634
imp 5635 89
imp 5617 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 869 5641
imp 5602 5642
imp 5595 5643
= 216 512
imp 5645 89
all 5646
imp 5647 89
= 59 519
imp 5649 89
all 5650
imp 5651 89
imp 264 5652
imp 229 5653
all 5654
= 5 1965
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 1963 5660
imp 5661 89
= 519 2378
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 2376 5667
imp 5668 89
= 112 2378
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 2376 5674
imp 5675 89
imp 5669 5676
imp 511 5677
all 5678
all 5679
imp 5680 89
imp 5662 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 4257 5686
imp 5655 5687
imp 5648 5688
all 5689
= 690 521
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 518 5695
imp 5696 89
imp 5697 535
imp 511 5698
all 5699
all 5700
imp 5701 89
imp 507 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 264 5707
imp 500 5708
imp 493 5709
all 5710
all 5711
spec 551 5 1244
spec 5712 112 5713
spec 5690 17 5714
spec 5644 1 5715
mp 359 5716 1244
= 8 519
imp 5718 89
all 5719
imp 5720 89
imp 5721 5599
imp 229 5722
spec 5723 1 1244
mp 229 5724 1244
= 128 512
imp 5726 89
all 5727
imp 5728 89
imp 3415 108
imp 4098 5730
spec 125 1 1244
spec 124 112 5732
spec 5731 364 5733
mp 363 5734 1244
mp 5729 5735 1244
mp 4257 5725 5736
intro 5737
intro 5738
gen 5739
mp 371 5717 5740
= 1480 127
imp 5742 89
all 5743
imp 5744 89
= 25 690
imp 5746 89
all 5747
imp 5748 89
imp 4530 108
imp 5749 5750
spec 124 512 5732
spec 5751 112 5752
* 561 519
s 5754
= 7 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 5
= 690 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5768 2690
imp 4952 2556
all 5770
= 797 318
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 307 5776
imp 5777 89
imp 5778 2868
all 5779
all 5780
spec 556 512 1244
spec 5781 364 5782
spec 5771 17 5783
spec 5769 1 5784
mp 2117 5785 1244
mp 5721 5753 5786
mp 5745 5787 1244
mp 363 5741 5788
= 169 1282
imp 5790 89
all 5791
imp 5792 89
imp 2440 5631
imp 5793 5794
all 5795
all 5796
imp 5797 89
all 5798
imp 5799 89
spec 5798 1 1244
= 5 364
imp 5802 89
= 665 519
imp 5804 89
all 5805
imp 5806 89
= 512 1829
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 1828 5812
imp 5813 89
= 127 1829
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 1828 5819
imp 5820 89
imp 5814 5821
imp 5807 5822
= 364 2378
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 2376 5828
imp 5829 89
imp 5669 5830
imp 5069 5831
all 5832
spec 5833 5 1244
spec 5823 1 5834
mp 683 5835 1244
imp 4224 5814
imp 5807 5837
imp 4367 5669
imp 5069 5839
all 5840
spec 5841 5 1244
spec 5838 1 5842
mp 683 5843 1244
mp 2385 5844 1244
mp 5320 5836 5845
intro 5846
= 17 1
imp 5848 89
imp 5849 5499
imp 121 5850
spec 210 5 1244
spec 5851 364 5852
= 665 6
imp 5854 89
all 5855
imp 5856 89
imp 5857 121
spec 252 5 1244
spec 5858 364 5859
mp 5560 5860 1244
mp 873 5853 5861
mp 5803 5862 1244
mp 683 5847 5863
mp 5197 1244 5864
intro 5865
* 6 690
s 5867
= 169 5868
imp 5869 89
all 5870
imp 5871 89
* 1 5868
+ 5873 17
= 127 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
subst 2470 5 364 1244 3443
* 878 783
s 5883
= 7 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 5
= 797 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
* 1282 690
s 5898
= 7 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 5
= 127 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
= 562 5884
imp 5913 89
all 5914
imp 5915 89
+ 5889 127
= 797 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
* 1282 797
s 5925
= 782 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 364
= 804 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 7 5926
imp 5940 89
all 5941
imp 5942 89
+ 5931 5
= 804 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 4439
imp 5939 5952
* 793 804
s 5954
= 169 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 17
= 1109 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
= 7 5955
imp 5969 89
all 5970
imp 5971 89
+ 5960 5
= 1109 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 104
imp 5968 5981
all 5982
spec 3753 364 3776
spec 5983 112 5984
spec 5953 1 5985
mp 5924 5986 1244
mp 5897 5987 1244
subst 5912 112 1 5988 1244
intro 5989
* 6 797
s 5991
= 169 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 17
= 804 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
= 1 512
refl 364
law 6007
subst 6006 364 5 5882 6008
subst 6005 5 364 6009 1244
mp 5897 5990 6010
subst 5881 364 5 5882 6011
mp 5197 1244 6012
intro 6013
mp 5803 5866 6014
intro 6015
dne 6016
intro 6017
intro 6018
gen 6019
gen 6020
mp 5564 5801 6021
intro 6022
intro 6023
mp 5586 1244 1244
intro 6025
intro 6026
mp 5588 1244 6027
intro 6028
dne 6029
mp 5586 6024 6030
intro 6031
mp 5582 1244 1244
intro 6033
intro 6034
mp 5588 1244 6035
intro 6036
dne 6037
mp 5582 6032 6038
intro 6039
mp 5589 6040 1244
mp 5800 1244 6041
intro 6042
gen 6043
mp 5591 5789 6044
intro 6045
dne 6046
mp 5567 1244 6047
intro 6048
gen 6049
mp 5539 5556 6050
intro 6051
dne 6052
mp 5537 1244 6053
intro 6054
gen 6055
mp 5427 5526 6056
intro 6057
dne 6058
intro 6059
= 25 168
imp 6061 89
all 6062
imp 6063 89
imp 186 108
imp 6064 6065
spec 124 193 5732
spec 6066 17 6067
spec 102 1 1244
mp 102 6068 6069
mp 423 6070 1244
mp 264 6060 6071
intro 6072
intro 6073
gen 6074
mp 5451 5525 6075
mp 5430 5438 6076
intro 6077
intro 6078
intro 6079
gen 6080
gen 6081
gen 6082
gen 6083
mp 664 5421 6084
intro 6085
+ 470 5
= 6087 364
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 616 6092
imp 6093 89
+ 470 17
= 6095 364
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 460 6100
imp 6101 89
= 665 5569
imp 6103 89
all 6104
imp 6105 89
* 5569 1
+ 6107 112
= 6108 512
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 7 5569
imp 6116 89
all 6117
imp 6118 89
+ 6107 5
= 6120 512
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 5848
imp 6115 6128
* 5604 1
+ 6130 17
= 6131 519
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 5608 6136
imp 6137 89
= 7 5604
imp 6139 89
all 6140
imp 6141 89
+ 6130 5
= 6143 519
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 104
imp 6138 6151
all 6152
= 587 690
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 586 6158
imp 6159 89
= 289 690
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 287 6165
imp 6166 89
imp 6167 104
imp 6160 6168
all 6169
all 6170
spec 606 127 1244
spec 6171 302 6172
spec 6153 5 6173
spec 6129 1 6174
+ 5574 5
= 512 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6119 6181
imp 6182 89
imp 6183 6127
* 514 1
+ 6185 5
= 6186 519
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 518 6191
imp 6192 89
imp 528 6193
all 6194
= 690 318
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 307 6200
imp 6201 89
= 309 690
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 307 6207
imp 6208 89
imp 6202 6209
all 6210
all 6211
spec 611 127 1244
spec 6212 112 6213
spec 6195 17 6214
spec 6184 5 6215
mp 469 6216 1244
mp 6102 6175 6217
spec 6184 1 6215
mp 624 6219 1244
mp 6094 6218 6220
intro 6221
intro 6222
gen 6223
gen 6224
gen 6225
gen 6226
gen 6227
mp 631 6086 6228
intro 6229
mp 307 1244 1244
intro 6231
intro 6232
mp 324 1244 6233
intro 6234
dne 6235
mp 307 1244 6236
mp 322 1244 1244
intro 6238
intro 6239
mp 324 1244 6240
intro 6241
dne 6242
spec 6097 1 1244
* 428 5
+ 6245 17
= 6246 1
= 1 364
refl 127
law 6249
subst 6248 127 318 1244 6250
= 6246 42
= 470 461
spec 66 303 1244
spec 6253 1 6254
refl 309
law 6256
subst 6252 308 317 6255 6257
subst 6247 318 127 6251 6258
mp 310 6244 6259
intro 6260
mp 6099 1244 6261
intro 6262
gen 6263
mp 321 6243 6264
intro 6265
dne 6266
mp 313 6237 6267
intro 6268
intro 6269
gen 6270
gen 6271
gen 6272
gen 6273
mp 612 6230 6274
intro 6275
imp 573 89
all 6277
= 112 17
+ 568 17
= 569 6280
= 3573 5243
= 127 112
imp 6282 6283
= 3527 13
= 364 5
imp 6285 6286
all 6287
spec 46 112 1244
spec 6288 17 6289
spec 6284 568 6290
* 563 17
+ 6292 127
= 6293 1
= 512 1
* 563 1
+ 6296 112
+ 6292 112
= 6297 6298
imp 264 5848
imp 121 6300
spec 214 5 1244
spec 6301 1 6302
= 665 563
imp 6304 89
all 6305
imp 6306 89
= 562 878
imp 6308 89
all 6309
imp 6310 89
+ 4919 112
= 6312 512
+ 6296 127
= 6314 512
imp 6315 204
imp 6313 6316
imp 6311 6317
= 782 1282
imp 6319 89
all 6320
imp 6321 89
+ 5051 127
= 6323 519
* 878 1
+ 6325 364
= 6326 519
imp 6327 204
imp 6324 6328
imp 6322 6329
all 6330
= 1144 793
imp 6332 89
all 6333
imp 6334 89
+ 5252 364
= 6336 690
* 1282 1
+ 6338 17
= 6339 690
imp 6340 204
imp 6337 6341
imp 6335 6342
all 6343
all 6344
= 562 1155
imp 6346 89
all 6347
imp 6348 89
* 793 5
+ 6350 112
= 6351 783
* 793 1
+ 6353 17
= 6354 783
imp 6355 204
imp 6352 6356
imp 6349 6357
all 6358
all 6359
all 6360
= 569 797
= 572 797
imp 6363 204
imp 6362 6364
imp 567 6365
all 6366
all 6367
all 6368
all 6369
spec 581 364 1244
spec 6370 127 6371
spec 6361 17 6372
spec 6345 112 6373
spec 6331 1 6374
spec 6318 5 6375
mp 6307 6376 1244
mp 573 6377 1244
mp 570 6378 1244
mp 108 6303 6379
= 782 878
imp 6381 89
all 6382
imp 6383 89
= 6293 512
= 6297 512
imp 6386 264
imp 6385 6387
imp 6384 6388
= 1144 1282
imp 6390 89
all 6391
imp 6392 89
+ 5051 364
= 6394 519
+ 6325 127
= 6396 519
imp 6397 204
imp 6395 6398
imp 6393 6399
all 6400
= 1406 793
imp 6402 89
all 6403
imp 6404 89
+ 5252 512
= 6406 690
imp 6407 6341
imp 6405 6408
all 6409
all 6410
spec 6361 112 6372
spec 6411 17 6412
spec 6401 5 6413
spec 6389 1 6414
mp 567 6415 1244
mp 570 6416 1244
mp 573 6417 1244
mp 204 6380 6418
subst 2470 5 1 6419 3443
subst 3448 1 5 6420 3479
refl 6280
law 6422
subst 6299 5 1 6421 6423
= 1 6312
refl 572
law 6426
subst 6425 572 364 1244 6427
subst 6295 572 6280 6424 6428
subst 6294 364 6280 6429 1244
mp 6281 6291 6430
mp 6279 1244 6431
intro 6432
gen 6433
mp 6278 1244 6434
intro 6435
dne 6436
mp 37 1244 6437
intro 6438
gen 6439
mp 590 1244 6440
intro 6441
dne 6442
intro 6443
mp 598 1244 1244
intro 6445
intro 6446
mp 600 1244 6447
intro 6448
dne 6449
mp 598 6444 6450
intro 6451
mp 287 1244 1244
intro 6453
intro 6454
mp 600 1244 6455
intro 6456
dne 6457
mp 287 6452 6458
intro 6459
mp 601 6460 1244
intro 6461
mp 591 1244 1244
intro 6463
intro 6464
mp 593 1244 6465
intro 6466
dne 6467
mp 591 6462 6468
intro 6469
mp 586 1244 1244
intro 6471
intro 6472
mp 593 1244 6473
intro 6474
dne 6475
mp 586 6470 6476
intro 6477
mp 594 6478 1244
intro 6479
intro 6480
gen 6481
gen 6482
gen 6483
gen 6484
mp 607 6276 6485
intro 6486
s 6293
+ 6488 1
= 6489 6293
imp 6490 89
all 6491
imp 6492 89
spec 181 569 1244
+ 6312 1
= 6495 6293
imp 6496 89
all 6497
imp 6498 89
= 6489 6312
imp 6500 89
all 6501
imp 6502 89
* 878 112
+ 6504 364
s 6505
+ 6506 1
* 878 17
+ 6508 127
= 6507 6509
imp 6510 89
all 6511
imp 6512 89
+ 6509 1
= 6514 5
imp 6515 89
all 6516
imp 6517 89
= 6507 5
imp 6519 89
all 6520
imp 6521 89
imp 6518 6522
imp 6513 6523
* 1282 127
+ 6525 512
s 6526
+ 6527 1
= 6528 17
imp 6529 89
all 6530
imp 6531 89
= 6528 5
imp 6533 89
all 6534
imp 6535 89
imp 108 6536
imp 6532 6537
all 6538
s 569
spec 125 6540 1244
spec 6539 572 6541
spec 6524 569 6542
+ 6292 563
+ 6544 1
= 6545 6312
imp 6546 89
all 6547
imp 6548 89
= 6489 6544
imp 6550 89
all 6551
imp 6552 89
+ 6504 878
= 6507 6554
imp 6555 89
all 6556
imp 6557 89
+ 6554 1
= 6559 5
imp 6560 89
all 6561
imp 6562 89
imp 6563 6522
imp 6558 6564
+ 568 561
spec 6539 6566 6541
spec 6565 572 6567
+ 6292 561
+ 6569 1
= 6570 6544
imp 6571 89
all 6572
imp 6573 89
= 6489 6569
imp 6575 89
all 6576
imp 6577 89
+ 6504 563
= 6507 6579
imp 6580 89
all 6581
imp 6582 89
+ 6579 1
= 6584 5
imp 6585 89
all 6586
imp 6587 89
imp 6588 6522
imp 6583 6589
+ 568 283
spec 6539 6591 6541
spec 6590 6566 6592
= 6540 6591
= 6488 1
imp 6595 6522
spec 110 6540 1244
spec 6596 6591 6597
= 1 6569
addS 568 112
law 6600
refl 6591
law 6602
subst 6599 6591 6540 6601 6603
mp 6594 6598 6604
mp 6578 6593 6605
+ 6292 1
= 6607 6292
imp 6608 89
all 6609
imp 6610 89
+ 6504 1
= 6612 6504
imp 6613 89
all 6614
imp 6615 89
+ 6504 5
= 6584 6617
imp 6618 89
all 6619
imp 6620 89
imp 3411 6621
imp 6616 6622
+ 6525 1
= 6624 6525
imp 6625 89
all 6626
imp 6627 89
+ 6525 17
+ 6629 1
+ 6525 5
= 6630 6631
imp 6632 89
all 6633
imp 6634 89
imp 108 6635
imp 6628 6636
all 6637
* 793 364
+ 6639 1
= 6640 112
imp 6641 89
all 6642
imp 6643 89
+ 6639 17
+ 6645 1
= 6646 135
imp 6647 89
all 6648
imp 6649 89
imp 108 6650
imp 6644 6651
all 6652
all 6653
spec 144 568 1244
spec 6654 568 6655
spec 6638 283 6656
spec 6623 561 6657
spec 92 568 1244
mp 6611 6658 6659
mp 567 6660 1244
mp 6574 6606 6661
mp 6553 6568 6662
+ 4919 1
= 6664 6312
imp 6665 89
all 6666
imp 6667 89
= 6545 4919
imp 6669 89
all 6670
imp 6671 89
= 6559 6508
imp 6673 89
all 6674
imp 6675 89
+ 6508 1
= 6677 5
imp 6678 89
all 6679
imp 6680 89
imp 6681 6563
imp 6676 6682
+ 6525 1282
+ 6684 1
= 6685 17
imp 6686 89
all 6687
imp 6688 89
= 6685 5
imp 6690 89
all 6691
imp 6692 89
imp 108 6693
imp 6689 6694
all 6695
spec 125 6566 1244
spec 6696 571 6697
spec 6683 572 6698
* 563 168
+ 6700 1
= 6701 4919
imp 6702 89
all 6703
imp 6704 89
= 6545 6700
imp 6706 89
all 6707
imp 6708 89
* 878 283
= 6559 6710
imp 6711 89
all 6712
imp 6713 89
+ 6710 1
= 6715 5
imp 6716 89
all 6717
imp 6718 89
imp 6719 6563
imp 6714 6720
* 561 6
spec 6696 6722 6697
spec 6721 571 6723
= 6566 6722
= 6544 1
imp 6726 6563
spec 110 6566 1244
spec 6727 6722 6728
= 1 6700
mulS 561 5
law 6731
refl 6722
law 6733
subst 6730 6722 6566 6732 6734
mp 6725 6729 6735
mp 6709 6724 6736
= 1144 878
imp 6738 89
all 6739
imp 6740 89
= 6715 5051
imp 6742 89
all 6743
imp 6744 89
imp 5499 6745
imp 6741 6746
= 1406 1282
imp 6748 89
all 6749
imp 6750 89
* 1282 17
+ 6752 1
= 6753 5252
imp 6754 89
all 6755
imp 6756 89
imp 108 6757
imp 6751 6758
all 6759
= 1475 112
imp 6761 89
all 6762
imp 6763 89
* 793 17
+ 6765 1
= 6766 148
imp 6767 89
all 6768
imp 6769 89
imp 108 6770
imp 6764 6771
all 6772
all 6773
spec 157 561 1244
spec 6774 561 6775
spec 6760 6 6776
spec 6747 1 6777
spec 92 561 1244
mp 2503 6778 6779
mp 186 6780 1244
mp 6705 6737 6781
mp 6672 6699 6782
= 572 572
spec 6666 17 1244
mp 6784 6785 6427
intro 6786
mp 6668 6783 6787
mp 6549 6663 6788
mp 6503 6543 6789
= 572 569
= 6312 1
imp 6792 6518
spec 110 572 1244
spec 6793 569 6794
= 1 6293
refl 569
law 6797
subst 6796 569 364 1244 6798
subst 6792 364 569 6799 1244
mp 6791 6795 6800
mp 6499 6790 6801
mp 6493 6494 6802
intro 6803
imp 204 89
spec 559 1 1244
spec 558 5 6806
mp 6805 6807 1244
mp 186 6804 6808
intro 6809
dne 6810
intro 6811
intro 6812
intro 6813
gen 6814
gen 6815
gen 6816
gen 6817
gen 6818
gen 6819
mp 582 6487 6820
intro 6821
imp 3448 89
spec 210 1 1244
spec 209 5 6824
imp 272 264
spec 206 5 1244
spec 6826 1 6827
mp 200 6828 1244
mp 204 6825 6829
imp 5848 121
spec 110 5 1244
spec 6831 1 6832
subst 3448 1 5 1244 3479
mp 104 6833 6834
mp 108 1244 6835
intro 6836
mp 6823 6830 6837
intro 6838
gen 6839
gen 6840
mp 560 6822 6841
intro 6842
+ 5 317
= 6844 127
spec 4096 317 1244
* 5 428
+ 17 6847
= 6848 1
= 25 42
spec 15 5 1244
spec 6850 317 6851
subst 6849 318 127 6251 6852
mp 6845 6846 6853
intro 6854
mp 4098 1244 6855
intro 6856
gen 6857
mp 321 6243 6858
intro 6859
dne 6860
intro 6861
gen 6862
gen 6863
gen 6864
gen 6865
mp 557 6843 6866
intro 6867
* 6 364
s 6869
* 6870 1
* 5569 17
s 6872
= 6871 6873
imp 6874 89
all 6875
imp 6876 89
imp 2161 6877
all 6878
imp 6879 89
all 6880
imp 204 368
imp 229 6882
all 6883
* 6 512
s 6885
* 6886 1
* 2092 17
s 6888
= 6887 6889
imp 6890 89
all 6891
imp 6892 89
imp 423 6893
all 6894
imp 6895 89
all 6896
imp 6897 89
imp 6884 6898
imp 359 6899
spec 442 17 1244
spec 6900 5 6901
mp 493 6902 1244
mp 500 6903 1244
+ 5574 112
= 5 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6106 6910
imp 6911 89
imp 699 5197
imp 683 6913
all 6914
all 6915
imp 6916 89
imp 6912 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
s 6245
* 427 364
+ 6924 17
* 6923 6925
+ 364 6926
= 6927 462
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 460 6932
imp 6933 89
* 5604 112
s 6935
* 5603 519
+ 6937 127
* 6936 6938
+ 519 6939
= 6940 521
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 518 6945
imp 6946 89
imp 528 6947
imp 511 6948
all 6949
all 6950
imp 6951 89
imp 6934 6952
imp 6953 89
s 308
* 302 127
+ 6956 5
* 6955 6957
+ 127 6958
spec 6920 6959 1244
= 25 427
imp 6961 89
all 6962
imp 6963 89
imp 121 5857
spec 175 5 1244
spec 6965 302 6966
= 128 427
imp 6968 89
all 6969
imp 6970 89
= 25 127
imp 6972 89
all 6973
imp 6974 89
= 113 364
imp 6976 89
all 6977
imp 6978 89
imp 3415 121
imp 6979 6980
= 128 17
imp 6982 89
all 6983
imp 6984 89
imp 108 635
imp 6985 6986
all 6987
spec 125 5 1244
spec 6988 112 6989
spec 6981 302 6990
mp 6975 6991 1244
* 51 127
+ 6993 1
= 6994 427
imp 6995 89
all 6996
imp 6997 89
= 128 6993
imp 6999 89
all 7000
imp 7001 89
* 51 364
= 1149 7003
imp 7004 89
all 7005
imp 7006 89
+ 7003 1
= 7008 5
imp 7009 89
all 7010
imp 7011 89
imp 7012 3415
imp 7007 7013
* 51 112
spec 3428 7015 3429
spec 7014 302 7016
= 112 7015
imp 4439 3415
spec 110 112 1244
spec 7019 7015 7020
= 1 6993
spec 56 112 1244
refl 7015
law 7024
subst 7022 7015 112 7023 7025
mp 7018 7021 7026
mp 7002 7017 7027
= 128 127
imp 7029 89
all 7030
imp 7031 89
= 216 283
imp 7033 89
all 7034
imp 7035 89
= 216 561
imp 7037 89
all 7038
imp 7039 89
= 7008 568
imp 7041 89
all 7042
imp 7043 89
imp 3415 7044
imp 7040 7045
= 216 563
imp 7047 89
all 7048
imp 7049 89
* 51 17
+ 7051 1
= 7052 4919
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 7050 7057
all 7058
= 7052 148
imp 7060 89
all 7061
imp 7062 89
imp 108 7063
imp 493 7064
all 7065
all 7066
spec 157 51 1244
spec 7067 168 7068
spec 7059 112 7069
spec 7046 112 7070
spec 220 17 1244
mp 7036 7071 7072
spec 92 112 1244
mp 7032 7073 7074
mp 6998 7028 7075
mp 6971 6992 7076
mp 6964 6967 7077
mp 460 1244 7078
* 1 6957
+ 7080 127
* 7081 303
+ 7082 5
= 6959 7083
spec 6929 7081 1244
s 470
* 7086 6925
+ 364 7087
* 1 6925
+ 7089 364
* 7090 428
+ 7091 17
= 7088 7092
s 6107
* 5568 512
+ 7095 5
* 7094 7096
+ 512 7097
* 1 7096
+ 7099 512
* 7100 5569
+ 7101 5
= 7098 7102
all 7103
s 6130
* 5603 17
+ 7106 5
* 7105 7107
+ 17 7108
* 1 7107
+ 7110 17
* 7111 5604
+ 7112 5
= 7109 7113
all 7114
all 7115
spec 455 302 1244
spec 7116 127 7117
spec 7104 5 7118
spec 7093 1 7119
mp 7084 7085 7120
intro 7121
mp 6931 7079 7122
intro 7123
mp 6934 1244 7124
= 6185 6939
imp 7126 89
all 7127
imp 7128 89
* 1959 1
= 7130 5
imp 7131 89
all 7132
imp 7133 89
+ 690 5
= 7135 1965
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 1963 7140
imp 7141 89
imp 7134 7142
imp 1972 7143
+ 7095 112
* 6873 7145
* 561 690
s 7147
= 169 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 17
= 783 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
* 7148 1
= 7162 5
imp 7163 89
all 7164
imp 7165 89
+ 783 5
= 7167 7154
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7152 7172
imp 7173 89
imp 7166 7174
imp 7161 7175
all 7176
* 2291 1
= 7178 5
imp 7179 89
all 7180
imp 7181 89
+ 797 5
= 7183 2297
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 2295 7188
imp 7189 89
imp 7182 7190
imp 2304 7191
all 7192
all 7193
+ 804 5
= 7195 462
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 460 7200
imp 7201 89
imp 474 7202
imp 2327 7203
all 7204
all 7205
all 7206
spec 488 512 1244
spec 7207 364 7208
spec 7194 5 7209
spec 7177 1 7210
spec 7144 7146 7211
mp 528 7212 1244
= 6185 6936
imp 7214 89
all 7215
imp 7216 89
* 878 519
s 7218
* 7219 127
s 7220
= 7130 7221
imp 7222 89
all 7223
imp 7224 89
* 7221 5
= 7130 7226
imp 7227 89
all 7228
imp 7229 89
imp 7225 7230
= 7162 17
imp 7232 89
all 7233
imp 7234 89
= 7162 69
imp 7236 89
all 7237
imp 7238 89
imp 7235 7239
all 7240
spec 249 6870 1244
spec 7241 6873 7242
spec 7231 7145 7243
= 7 512
imp 7245 89
all 7246
imp 7247 89
* 6 519
s 7249
* 7250 1
= 7251 7221
imp 7252 89
all 7253
imp 7254 89
imp 7248 7255
spec 7256 5 1244
mp 511 7257 1244
mp 7217 7244 7258
mp 7129 7213 7259
intro 7260
intro 7261
gen 7262
gen 7263
mp 6951 7125 7264
intro 7265
mp 6954 6960 7266
intro 7267
mp 6922 1244 7268
intro 7269
gen 7270
mp 6881 6904 7271
intro 7272
dne 7273
intro 7274
intro 7275
intro 7276
gen 7277
gen 7278
gen 7279
gen 7280
mp 552 6868 7281
intro 7282
mp 460 1244 1244
intro 7284
intro 7285
mp 468 1244 7286
intro 7287
dne 7288
mp 460 1244 7289
mp 466 1244 1244
intro 7291
intro 7292
mp 468 1244 7293
intro 7294
dne 7295
+ 512 17
= 7297 6905
imp 7298 89
all 7299
imp 7300 89
= 6107 17
imp 7302 89
all 7303
+ 519 112
+ 5609 127
= 7305 7306
imp 7307 89
all 7308
imp 7309 89
* 8 5569
+ 7311 112
= 7297 7312
spec 7308 8 1244
* 18 5604
+ 7315 127
= 5243 7316
* 5 5569
+ 7318 112
= 1 519
refl 512
law 7321
subst 7320 512 7319 1244 7322
* 17 5604
+ 7324 127
+ 7325 1
= 7326 7316
= 1 112
* 5604 5
= 1 7329
refl 6107
law 7331
subst 7330 6107 17 1244 7332
refl 17
law 7334
subst 7328 17 6107 7333 7335
+ 7325 7329
= 7337 1
* 1 3502
* 5 3502
* 5 364
+ 7341 112
+ 7340 7342
+ 5 7343
+ 3542 7344
+ 7339 7345
+ 1 7346
= 1 7316
= 7316 1
+ 7340 7341
+ 5 7350
+ 3542 7351
+ 7339 7352
+ 1 7353
+ 7354 112
* 364 512
* 5 7356
* 5 512
* 17 7356
* 17 512
+ 7359 7360
+ 17 7361
+ 7358 7362
+ 7357 7363
+ 5 7364
+ 7365 127
= 7366 1
+ 7353 112
+ 1 7368
+ 7364 127
+ 5 7370
= 7371 8
= 7370 1
+ 7352 112
+ 7339 7374
+ 7363 127
+ 7357 7376
+ 7357 1
= 7377 7378
= 7376 1
+ 7351 112
+ 3542 7381
+ 7362 127
+ 7358 7383
+ 7358 1
= 7384 7385
= 7383 1
+ 7350 112
+ 5 7388
+ 7361 127
+ 17 7390
= 7391 25
+ 7361 1
+ 7360 1
+ 7359 7394
= 7393 7395
* 512 519
* 112 7397
+ 7398 5
+ 7399 1
+ 7398 8
= 7400 7401
all 7402
spec 23 7340 1244
spec 7403 7341 7404
spec 7396 112 7405
refl 7389
law 7407
subst 7392 7388 7343 7406 7408
+ 7362 1
+ 17 7393
= 7410 7411
+ 112 8
= 159 7413
all 7414
spec 23 5 1244
spec 7415 7350 7416
spec 7412 112 7417
subst 7387 7389 7344 7409 7418
refl 7382
law 7420
subst 7386 7381 7344 7419 7421
+ 7363 1
+ 7358 7410
= 7423 7424
* 17 519
+ 7426 5
+ 7427 1
+ 7426 8
= 7428 7429
all 7430
spec 23 3542 1244
spec 7431 7351 7432
spec 7425 112 7433
subst 7380 7382 7345 7422 7434
refl 7375
law 7436
subst 7379 7374 7345 7435 7437
+ 7364 1
+ 7357 7423
= 7439 7440
* 17 7397
+ 7442 5
+ 7443 1
+ 7442 8
= 7444 7445
all 7446
spec 23 7339 1244
spec 7447 7352 7448
spec 7441 112 7449
subst 7373 7375 7346 7438 7450
refl 7369
law 7452
subst 7372 7368 7346 7451 7453
+ 7365 1
+ 5 7439
= 7455 7456
spec 23 1 1244
spec 22 7353 7458
spec 7457 112 7459
subst 7367 7369 7347 7454 7460
= 7316 3573
= 7315 1
+ 3502 364
+ 51 7464
* 13 7465
+ 5 17
+ 7356 512
+ 51 7468
* 7467 7469
= 7470 1
+ 7339 3542
+ 1 7472
+ 7473 7351
+ 7357 7358
+ 5 7475
+ 7476 7362
= 7477 1
+ 7472 7351
+ 1 7479
+ 7475 7362
+ 5 7481
= 7482 8
+ 7475 1
+ 7357 7385
= 7484 7485
spec 7447 3542 7448
spec 7486 7351 7487
refl 7480
law 7489
subst 7483 7479 7353 7488 7490
+ 7476 1
+ 5 7484
= 7492 7493
spec 22 7472 7458
spec 7494 7351 7495
subst 7478 7480 7354 7491 7496
* 1 7465
* 5 7465
+ 7498 7499
* 5 7469
* 17 7469
+ 7501 7502
= 7503 1
+ 7473 7499
+ 7476 7502
= 7506 7492
= 7502 1
* 5 51
* 5 7464
+ 7509 7510
* 17 51
* 17 7468
+ 7512 7513
= 7514 1
+ 5 7510
+ 17 7513
= 7517 25
+ 7356 1
* 17 7519
+ 7359 70
= 7520 7521
* 112 8
+ 148 238
= 7523 7524
all 7525
spec 74 5 1244
spec 7526 3502 7527
spec 7522 364 7528
refl 7516
law 7530
subst 7518 7510 7350 7529 7531
+ 1 7513
= 7514 7533
spec 53 5 1244
refl 7511
law 7536
subst 7534 7509 5 7535 7537
subst 7515 7516 7351 7532 7538
* 17 216
+ 7512 70
= 7540 7541
spec 7526 51 7527
spec 7542 7464 7543
subst 7508 7511 7351 7539 7544
refl 7505
law 7546
subst 7507 7499 7351 7545 7547
+ 1 7502
= 7503 7549
= 7501 1
* 1 7464
+ 52 7552
* 5 7468
+ 7509 7554
= 7555 1
+ 1 7552
+ 5 7554
= 7558 8
* 5 7519
+ 7357 59
= 7560 7561
spec 74 1 1244
spec 73 3502 7563
spec 7562 364 7564
refl 7557
law 7566
subst 7559 7552 7472 7565 7567
+ 1 7554
= 7555 7569
spec 53 1 1244
refl 7553
law 7572
subst 7570 52 1 7571 7573
subst 7556 7557 7473 7568 7574
* 5 216
+ 7509 59
= 7576 7577
spec 73 51 7563
spec 7578 7464 7579
subst 7551 7553 7473 7575 7580
refl 7500
law 7582
subst 7550 7498 7473 7581 7583
subst 7504 7505 7474 7548 7584
* 7467 1
+ 59 70
= 7586 7587
spec 80 1 1244
spec 79 5 7589
spec 7588 7465 7590
subst 7471 7500 7474 7585 7591
subst 7471 7474 7354 7497 7592
* 13 5569
* 7467 5604
= 7595 7586
= 5604 1
+ 7464 51
+ 7468 51
= 7599 1
+ 51 364
+ 3502 7601
+ 7356 216
+ 51 7519
= 7603 7604
+ 7397 8
+ 7397 1
+ 5 7607
= 7606 7608
all 7609
spec 34 3502 1244
spec 7610 51 7611
spec 7605 364 7612
+ 364 51
+ 3502 7614
+ 512 51
+ 7356 7616
= 7617 7519
+ 1 512
= 1411 7619
spec 15 364 1244
spec 7620 51 7621
refl 7615
law 7623
subst 7618 7614 7601 7622 7624
+ 7468 1
+ 7356 1411
= 7626 7627
+ 7397 5
+ 7629 1
= 7630 7606
all 7631
spec 23 3502 1244
spec 7632 364 7633
spec 7628 51 7634
subst 7600 7615 7602 7625 7635
subst 7600 7602 7465 7613 7636
s 7464
= 1 7599
+ 7464 0
s 7640
+ 7468 0
s 7642
= 7643 193
add0 7464
law 7645
refl 7641
law 7647
subst 7644 7640 7464 7646 7648
addS 7464 0
law 7650
subst 7600 7641 7638 7649 7651
refl 7598
law 7653
subst 7639 7598 7638 7652 7654
= 5604 193
= 5603 1
* 3523 364
* 7601 512
= 7659 1
+ 364 3502
spec 7620 3502 7621
+ 7003 3502
* 51 512
+ 7664 7356
+ 1 7356
= 7665 7666
spec 56 364 1244
refl 7663
law 7669
subst 7667 7003 364 7668 7670
* 7601 1
+ 55 3541
= 7672 7673
+ 51 5
* 7675 1
+ 55 59
= 7676 7677
all 7678
spec 80 51 1244
spec 7679 127 7680
spec 7674 364 7681
subst 7660 7663 7661 7671 7682
subst 7660 7661 7464 7662 7683
= 5603 3606
= 563 1
spec 3528 51 3529
= 1 7614
= 7614 1
+ 364 0
s 7690
= 7691 193
add0 127
law 7693
refl 3583
law 7695
subst 7692 3582 127 7694 7696
addS 127 0
law 7698
subst 7689 3583 561 7697 7699
refl 3577
law 7701
subst 7688 3577 561 7700 7702
subst 7686 3577 3523 7687 7703
refl 5568
law 7705
subst 7685 561 3523 7704 7706
subst 7657 7658 7464 7684 7707
refl 5569
law 7709
subst 7656 5568 7464 7708 7710
subst 7597 7638 7598 7655 7711
subst 7597 7598 7465 7637 7712
refl 7594
law 7714
subst 7596 5569 7465 7713 7715
= 7315 5609
spec 6850 1 6851
refl 7311
law 7719
subst 7717 8 13 7718 7720
subst 7463 7594 7466 7716 7721
subst 7463 7466 7354 7593 7722
refl 7312
law 7724
subst 7462 7311 7354 7723 7725
subst 7349 7355 7347 7461 7726
subst 7348 7312 7347 7727 7725
+ 7344 7473
+ 7360 127
+ 7359 7730
+ 17 7731
+ 7732 7476
= 7733 1
+ 3542 7343
+ 7339 7735
+ 1 7736
+ 5 7737
+ 7358 7731
+ 7357 7739
+ 5 7740
+ 17 7741
= 7742 1
+ 5 7736
+ 1 7744
+ 17 7740
+ 5 7746
= 7747 8
= 7746 1
+ 5 7735
+ 7339 7750
+ 17 7739
+ 7357 7752
= 7753 7378
+ 17 7385
+ 7358 25
= 7755 7756
+ 5 113
= 7413 7758
all 7759
spec 34 5 1244
spec 7760 3542 7761
spec 7757 7343 7762
refl 7751
law 7764
subst 7754 7750 7345 7763 7765
+ 17 7378
+ 7357 25
= 7767 7768
spec 7760 7339 7761
spec 7769 7735 7770
subst 7749 7751 7346 7766 7771
refl 7745
law 7773
subst 7748 7744 7346 7772 7774
spec 7760 1 7761
spec 32 7736 7776
subst 7743 7745 7347 7775 7777
+ 7343 7473
+ 5 7779
+ 7731 7476
+ 17 7781
= 7782 25
= 7781 1
+ 3542 7342
+ 7339 7785
+ 1 7786
+ 7340 7787
+ 7358 7730
+ 7357 7789
+ 5 7790
+ 7359 7791
= 7792 1
+ 7340 7786
+ 1 7794
+ 7359 7790
+ 5 7796
= 7797 8
= 7796 1
+ 7340 7785
+ 7339 7800
+ 7359 7789
+ 7357 7802
= 7803 7378
+ 7359 7385
+ 7359 1
+ 7358 7806
= 7805 7807
+ 7398 1
+ 5 7809
= 7401 7810
all 7811
spec 34 7340 1244
spec 7812 3542 7813
spec 7808 7342 7814
refl 7801
law 7816
subst 7804 7800 7735 7815 7817
+ 7359 7378
+ 7357 7806
= 7819 7820
spec 7812 7339 7813
spec 7821 7785 7822
subst 7799 7801 7736 7818 7823
refl 7795
law 7825
subst 7798 7794 7736 7824 7826
+ 7359 8
+ 5 7806
= 7828 7829
spec 7812 1 7813
spec 7830 7786 7831
subst 7793 7795 7737 7827 7832
+ 7342 7473
+ 7340 7834
+ 7730 7476
+ 7359 7836
= 7837 7806
= 7836 1
+ 3542 112
+ 7339 7840
+ 1 7841
+ 7341 7842
+ 7358 127
+ 7357 7844
+ 5 7845
+ 7360 7846
= 7847 1
+ 7341 7841
+ 1 7849
+ 7360 7845
+ 5 7851
= 7852 8
= 7851 1
+ 7341 7840
+ 7339 7855
+ 7360 7844
+ 7357 7857
= 7858 7378
+ 7360 7385
+ 7358 7394
= 7860 7861
* 112 519
+ 7863 8
+ 7863 1
+ 5 7865
= 7864 7866
all 7867
spec 34 7341 1244
spec 7868 3542 7869
spec 7862 112 7870
refl 7856
law 7872
subst 7859 7855 7785 7871 7873
+ 7360 7378
+ 7357 7394
= 7875 7876
spec 7868 7339 7869
spec 7877 7840 7878
subst 7854 7856 7786 7874 7879
refl 7850
law 7881
subst 7853 7849 7786 7880 7882
+ 7360 8
+ 5 7394
= 7884 7885
spec 7868 1 7869
spec 7886 7841 7887
subst 7848 7850 7787 7883 7888
+ 112 7473
+ 7341 7890
+ 127 7476
+ 7360 7892
= 7893 7394
= 7892 1
+ 112 7472
+ 1 7896
+ 127 7475
+ 5 7898
= 7899 8
= 7898 1
+ 112 3542
+ 7339 7902
+ 127 7358
+ 7357 7904
= 7905 7378
spec 3574 3542 3575
refl 7903
law 7908
subst 7906 7902 7840 7907 7909
+ 127 7378
+ 7357 128
= 7911 7912
+ 364 8
+ 5 1149
= 7914 7915
all 7916
spec 34 112 1244
spec 7917 7339 7918
spec 7913 3542 7919
subst 7901 7903 7841 7910 7920
refl 7897
law 7922
subst 7900 7896 7841 7921 7923
+ 127 8
+ 5 128
= 7925 7926
spec 7917 1 7918
spec 7927 7472 7928
subst 7895 7897 7842 7924 7929
refl 7891
law 7931
subst 7894 7890 7842 7930 7932
+ 7730 1
+ 7360 128
= 7934 7935
+ 7863 5
+ 7937 1
= 7938 7864
all 7939
spec 23 7341 1244
spec 7940 112 7941
spec 7936 7473 7942
subst 7839 7891 7843 7933 7943
subst 7839 7843 7787 7889 7944
refl 7835
law 7946
subst 7838 7834 7787 7945 7947
+ 7731 1
+ 7359 7934
= 7949 7950
spec 7403 7342 7404
spec 7951 7473 7952
subst 7784 7835 7788 7948 7953
subst 7784 7788 7737 7833 7954
refl 7780
law 7956
subst 7783 7779 7737 7955 7957
+ 7732 1
+ 17 7949
= 7959 7960
spec 7415 7343 7416
spec 7961 7473 7962
subst 7734 7780 7738 7958 7963
subst 7734 7738 7347 7778 7964
+ 7344 6107
+ 7732 7329
= 7967 7959
= 7329 1
* 7465 1
* 7469 5
= 7971 1
* 7464 1
+ 55 7973
* 51 5
* 7468 5
+ 7975 7976
= 7977 1
+ 1 7973
+ 5 7976
= 7980 8
= 7976 1
* 3502 1
+ 7983 3541
* 7356 5
+ 7985 3560
= 7986 1
+ 7339 3541
+ 7357 3560
= 7989 7378
spec 3607 1 3608
refl 7988
law 7992
subst 7990 3541 3542 7991 7993
+ 1 3560
= 7986 7995
= 7985 1
* 127 3542
* 364 7358
= 7999 1
* 1 127
* 8001 364
* 7341 1
* 5 3541
= 8003 8004
spec 86 1 1244
spec 85 127 8006
spec 8005 364 8007
* 127 1
* 8009 364
* 364 5
* 8011 512
= 8012 3606
spec 3543 1 3544
refl 8010
law 8015
subst 8013 8009 8001 8014 8016
= 1 8012
* 8011 1
* 364 59
= 8019 8020
* 3560 1
* 512 59
= 8022 8023
all 8024
spec 86 127 1244
spec 8025 1 8026
spec 8021 364 8027
subst 8018 8010 7998 8028 8016
subst 8000 8010 8002 8017 8029
subst 8000 8002 7339 8008 8030
* 127 3541
* 364 3560
= 8033 3541
refl 8032
law 8035
subst 8034 3541 3542 7991 8036
* 7356 1
* 364 3561
= 8038 8039
spec 8025 364 8026
spec 8040 1 8041
subst 7997 8032 7998 8037 8042
subst 7997 7998 7339 8031 8043
refl 7984
law 8045
subst 7996 7983 7339 8044 8046
subst 7987 7988 7472 7994 8047
* 7468 1
+ 8038 3561
= 8049 8050
* 7629 1
* 7397 1
+ 8053 59
= 8052 8054
all 8055
spec 80 3502 1244
spec 8056 364 8057
spec 8051 1 8058
subst 7982 7984 7472 8048 8059
refl 7979
law 8061
subst 7981 7973 7472 8060 8062
+ 1 7976
= 7977 8064
spec 56 1 1244
refl 7974
law 8067
subst 8065 55 1 8066 8068
subst 7978 7979 7473 8063 8069
* 7469 1
+ 55 8049
= 8071 8072
spec 7679 7464 7680
spec 8073 1 8074
subst 7972 7974 7473 8070 8075
= 7329 64
subst 8077 5569 7465 7713 7332
subst 7969 7970 7473 8076 8078
refl 7966
law 8080
subst 7968 6107 7473 8079 8081
+ 1 7329
= 7337 8083
= 7325 1
= 7325 3573
= 7324 1
= 7324 70
refl 7318
law 8089
subst 8088 5569 7465 7713 8090
subst 8087 7499 7351 7545 8091
refl 7319
law 8093
subst 8086 7318 7351 8092 8094
subst 8085 7381 7344 7419 8095
+ 7319 6107
refl 8097
law 8098
subst 8084 7319 7344 8096 8099
subst 7338 7966 7729 8082 8100
subst 7338 7729 7347 7965 8101
subst 7338 7347 7312 7728 8102
subst 7327 6107 17 7336 8103
subst 7317 7319 512 7323 8104
mp 7313 7314 8105
intro 8106
mp 7310 1244 8107
intro 8108
gen 8109
mp 7304 1244 8110
intro 8111
dne 8112
mp 7301 1244 8113
intro 8114
gen 8115
mp 465 7296 8116
intro 8117
dne 8118
mp 479 7290 8119
intro 8120
intro 8121
intro 8122
gen 8123
gen 8124
gen 8125
gen 8126
gen 8127
mp 489 7283 8128
intro 8129
+ 3532 17
* 666 8131
+ 112 8132
= 8133 1
* 5 112
* 1 8135
* 17 112
* 1 8137
* 112 112
* 17 8139
* 1 8140
+ 17 8137
+ 5 8142
+ 8141 8143
+ 8138 8144
+ 8136 8145
+ 64 8146
* 5 8131
+ 8148 112
* 8149 561
+ 8150 17
= 1 8151
= 8151 1
+ 8141 8142
+ 8138 8154
+ 8136 8155
+ 64 8156
+ 8157 5
* 5 17
* 17 127
* 5 8160
* 5 3489
* 127 127
* 112 8163
* 5 8164
+ 112 3489
+ 8165 8166
+ 8162 8167
+ 8161 8168
+ 8159 8169
+ 8170 17
= 8171 1
+ 8156 5
+ 64 8173
+ 8169 17
+ 8159 8175
+ 8159 1
= 8176 8177
= 8175 1
+ 8155 5
+ 8136 8180
+ 8168 17
+ 8161 8182
+ 8161 1
= 8183 8184
= 8182 1
+ 8154 5
+ 8138 8187
+ 8167 17
+ 8162 8189
+ 8162 1
= 8190 8191
= 8189 1
+ 8142 5
+ 8141 8194
+ 8166 17
+ 8165 8196
+ 8165 1
= 8197 8198
= 8196 1
+ 5 8137
+ 17 8201
+ 112 25
+ 17 113
= 8203 8204
all 7927
spec 34 17 1244
spec 8206 5 8207
spec 8205 8137 8208
+ 8137 5
+ 17 8210
+ 3489 17
+ 112 8212
= 8213 113
+ 3489 1
+ 1 3489
= 8215 8216
spec 15 8137 1244
spec 8217 5 8218
refl 8211
law 8220
subst 8214 8210 8201 8219 8221
+ 8166 1
+ 112 8215
= 8223 8224
+ 5038 1
= 8226 7925
all 8227
spec 23 17 1244
spec 8228 8137 8229
spec 8225 5 8230
subst 8200 8211 8202 8222 8231
subst 8200 8202 8143 8209 8232
refl 8195
law 8234
subst 8199 8194 8143 8233 8235
+ 8167 1
+ 8165 8223
= 8237 8238
* 364 364
* 127 8240
* 17 8241
+ 8242 5
+ 8243 1
+ 8242 8
= 8244 8245
all 8246
spec 23 8141 1244
spec 8247 8142 8248
spec 8239 5 8249
subst 8193 8195 8144 8236 8250
refl 8188
law 8252
subst 8192 8187 8144 8251 8253
+ 8168 1
+ 8162 8237
= 8255 8256
* 17 3502
+ 8258 5
+ 8259 1
+ 8258 8
= 8260 8261
all 8262
spec 23 8138 1244
spec 8263 8154 8264
spec 8257 5 8265
subst 8186 8188 8145 8254 8266
refl 8181
law 8268
subst 8185 8180 8145 8267 8269
+ 8169 1
+ 8161 8255
= 8271 8272
* 17 3490
+ 8274 5
+ 8275 1
+ 8274 8
= 8276 8277
all 8278
spec 23 8136 1244
spec 8279 8155 8280
spec 8273 5 8281
subst 8179 8181 8146 8270 8282
refl 8174
law 8284
subst 8178 8173 8146 8283 8285
+ 8170 1
+ 8159 8271
= 8287 8288
+ 8210 1
+ 8137 8
= 8290 8291
all 8292
spec 23 64 1244
spec 8293 8156 8294
spec 8289 5 8295
subst 8172 8174 8147 8286 8296
= 8151 42
= 8150 1
+ 8138 17
+ 64 8300
* 8301 3521
+ 8162 112
+ 8159 8303
* 8304 3523
= 8305 1
+ 64 8136
+ 8307 8155
+ 8159 8161
+ 8309 1
+ 8159 8184
= 8310 8311
spec 8293 8136 8294
spec 8312 8155 8313
* 64 3521
* 8300 3521
+ 8315 8316
* 8159 3523
* 8303 3523
+ 8318 8319
= 8320 1
+ 8307 8316
+ 8309 8319
= 8323 8310
= 8319 1
+ 8138 8141
+ 8326 8142
+ 8162 8165
+ 8328 1
+ 8162 8198
= 8329 8330
spec 8263 8141 8264
spec 8331 8142 8332
* 8138 3521
* 17 3521
+ 8334 8335
* 8162 3523
* 112 3523
+ 8337 8338
= 8339 1
+ 8326 8335
+ 8328 8338
= 8342 8329
= 8338 1
+ 7512 8137
* 112 51
+ 8346 3489
= 8347 8216
spec 53 17 1244
refl 8345
law 8350
subst 8348 7512 17 8349 8351
* 112 216
+ 8346 238
= 8353 8354
* 127 8
* 127 5
+ 8357 8009
= 8356 8358
all 8359
spec 74 17 1244
spec 8360 51 8361
spec 8355 112 8362
subst 8344 8345 8142 8352 8363
refl 8341
law 8365
subst 8343 8335 8142 8364 8366
+ 1 8338
= 8339 8368
= 8337 1
* 8138 51
* 8138 112
+ 8371 8372
* 8162 51
* 8162 127
+ 8374 8375
= 8376 1
+ 8138 8372
+ 8162 8375
= 8379 8191
= 8375 1
* 8137 112
* 1 8382
* 3489 127
* 5 8384
= 8385 59
* 3489 1
* 112 8009
= 8387 8388
* 8357 1
* 127 59
= 8390 8391
all 8392
spec 86 17 1244
spec 8393 112 8394
spec 8389 112 8395
refl 8383
law 8397
subst 8386 8382 8140 8396 8398
* 8162 1
* 5 8387
= 8400 8401
spec 85 8137 8006
spec 8402 112 8403
subst 8381 8383 8141 8399 8404
refl 8378
law 8406
subst 8380 8372 8141 8405 8407
+ 1 8375
= 8376 8409
spec 53 8138 1244
refl 8373
law 8412
subst 8410 8371 8138 8411 8413
subst 8377 8378 8326 8408 8414
* 8162 216
+ 8374 8400
= 8416 8417
* 8258 8
* 8258 5
* 8258 1
+ 8420 8421
= 8419 8422
all 8423
spec 74 8138 1244
spec 8424 51 8425
spec 8418 112 8426
subst 8370 8373 8326 8415 8427
refl 8336
law 8429
subst 8369 8334 8326 8428 8430
subst 8340 8341 8327 8367 8431
* 8303 1
+ 8400 238
= 8433 8434
* 8259 1
+ 8421 59
= 8436 8437
all 8438
spec 80 8138 1244
spec 8439 17 8440
spec 8435 3521 8441
subst 8325 8336 8327 8432 8442
subst 8325 8327 8155 8333 8443
refl 8322
law 8445
subst 8324 8316 8155 8444 8446
+ 1 8319
= 8320 8448
= 8318 1
* 64 51
* 64 112
+ 8451 8452
* 8159 51
* 8159 127
+ 8454 8455
= 8456 1
+ 64 8452
+ 8159 8455
= 8459 8177
* 8159 1
* 5 70
= 8461 8462
spec 85 5 8006
spec 8463 112 8464
refl 8458
law 8466
subst 8460 8452 8136 8465 8467
+ 1 8455
= 8456 8469
spec 53 64 1244
refl 8453
law 8472
subst 8470 8451 64 8471 8473
subst 8457 8458 8307 8468 8474
* 8159 216
+ 8454 8461
= 8476 8477
* 8137 8
* 8137 5
* 8137 1
+ 8480 8481
= 8479 8482
all 8483
spec 74 64 1244
spec 8484 51 8485
spec 8478 112 8486
subst 8450 8453 8307 8475 8487
refl 8317
law 8489
subst 8449 8315 8307 8488 8490
subst 8321 8322 8308 8447 8491
* 8304 1
+ 8461 8433
= 8493 8494
* 8210 1
+ 8481 59
= 8496 8497
all 8498
spec 80 64 1244
spec 8499 8300 8500
spec 8495 3521 8501
subst 8306 8317 8308 8492 8502
subst 8306 8308 8157 8314 8503
* 8301 283
* 8304 561
= 8506 8493
refl 8505
law 8508
subst 8507 283 3521 3596 8509
* 1 561
= 8150 8511
= 8149 1
+ 64 8138
+ 8514 17
+ 8159 8162
+ 8516 1
+ 8159 8191
= 8517 8518
spec 8293 8138 8294
spec 8519 17 8520
= 8149 5243
= 8148 1
* 1 8201
* 5 25
+ 8159 59
= 8525 8526
spec 73 5 7563
spec 8527 8137 8528
= 8148 59
= 8131 1
= 8131 42
= 8009 8001
spec 66 112 1244
spec 8533 17 8534
refl 445
law 8536
subst 8532 348 8137 8535 8537
subst 8531 8210 8201 8219 8538
refl 448
law 8540
subst 8530 445 8201 8539 8541
subst 8523 8524 8514 8529 8542
refl 449
law 8544
subst 8522 448 8514 8543 8545
subst 8513 8515 8301 8521 8546
refl 450
law 8548
subst 8512 449 8301 8547 8549
subst 8299 8505 8302 8510 8550
subst 8299 8302 8157 8504 8551
refl 451
law 8553
subst 8298 450 8157 8552 8554
subst 8153 8158 8147 8297 8555
subst 8152 451 8147 8556 8554
+ 8141 8201
+ 8138 8558
+ 8136 8559
+ 64 8560
+ 17 8561
+ 17 3489
+ 8165 8563
+ 8162 8564
+ 8161 8565
+ 8159 8566
+ 112 8567
= 8568 1
+ 17 8560
+ 64 8570
+ 112 8566
+ 8159 8572
= 8573 8177
= 8572 1
+ 17 8559
+ 8136 8576
+ 112 8565
+ 8161 8578
= 8579 8184
= 8578 1
+ 17 8558
+ 8138 8582
+ 112 8564
+ 8162 8584
= 8585 8191
= 8584 1
+ 8141 8202
+ 112 8563
+ 8165 8589
= 8590 8198
refl 8588
law 8592
subst 8591 8202 8143 8209 8593
+ 112 8198
+ 8165 113
= 8595 8596
spec 8206 8141 8207
spec 8597 8201 8598
subst 8587 8588 8144 8594 8599
refl 8583
law 8601
subst 8586 8582 8144 8600 8602
+ 112 8191
+ 8162 113
= 8604 8605
spec 8206 8138 8207
spec 8606 8558 8607
subst 8581 8583 8145 8603 8608
refl 8577
law 8610
subst 8580 8576 8145 8609 8611
+ 112 8184
+ 8161 113
= 8613 8614
spec 8206 8136 8207
spec 8615 8559 8616
subst 8575 8577 8146 8612 8617
refl 8571
law 8619
subst 8574 8570 8146 8618 8620
+ 112 8177
+ 8159 113
= 8622 8623
spec 8206 64 8207
spec 8624 8560 8625
subst 8569 8571 8147 8621 8626
= 8133 113
= 8132 1
* 1 112
+ 1 8630
+ 51 8631
* 8632 8201
* 5 127
+ 5 8634
+ 51 8635
* 8636 8563
= 8637 1
+ 8136 8326
+ 64 8639
+ 8201 8640
+ 8161 8328
+ 8159 8642
+ 8563 8643
= 8644 1
+ 8141 8137
+ 8138 8646
+ 8136 8647
+ 64 8648
+ 5 8649
+ 8165 3489
+ 8162 8651
+ 8161 8652
+ 8159 8653
+ 17 8654
= 8655 1
+ 5 8648
+ 64 8657
+ 17 8653
+ 8159 8659
= 8660 8177
= 8659 1
+ 5 8647
+ 8136 8663
+ 17 8652
+ 8161 8665
= 8666 8184
= 8665 1
+ 5 8646
+ 8138 8669
+ 17 8651
+ 8162 8671
= 8672 8191
+ 17 8198
+ 8165 25
= 8674 8675
spec 7760 8141 7761
spec 8676 8137 8677
refl 8670
law 8679
subst 8673 8669 8558 8678 8680
+ 17 8191
+ 8162 25
= 8682 8683
spec 7760 8138 7761
spec 8684 8646 8685
subst 8668 8670 8559 8681 8686
refl 8664
law 8688
subst 8667 8663 8559 8687 8689
+ 17 8184
+ 8161 25
= 8691 8692
spec 7760 8136 7761
spec 8693 8647 8694
subst 8662 8664 8560 8690 8695
refl 8658
law 8697
subst 8661 8657 8560 8696 8698
+ 17 8177
+ 8159 25
= 8700 8701
spec 7760 64 7761
spec 8702 8648 8703
subst 8656 8658 8561 8699 8704
+ 8137 8640
+ 5 8706
+ 3489 8643
+ 17 8708
= 8709 25
= 8708 1
+ 8137 8639
+ 64 8712
+ 3489 8642
+ 8159 8714
= 8715 8177
= 8714 1
+ 8137 8326
+ 8136 8718
+ 3489 8328
+ 8161 8720
= 8721 8184
= 8720 1
+ 8137 8141
+ 8138 8724
+ 3489 8165
+ 8162 8726
= 8727 8191
spec 8217 8141 8218
refl 8725
law 8730
subst 8728 8724 8646 8729 8731
+ 3489 8191
+ 8162 8215
= 8733 8734
+ 3502 8
+ 5 3503
= 8736 8737
all 8738
spec 34 8137 1244
spec 8739 8138 8740
spec 8735 8141 8741
subst 8723 8725 8647 8732 8742
refl 8719
law 8744
subst 8722 8718 8647 8743 8745
+ 3489 8184
+ 8161 8215
= 8747 8748
spec 8739 8136 8740
spec 8749 8326 8750
subst 8717 8719 8648 8746 8751
refl 8713
law 8753
subst 8716 8712 8648 8752 8754
+ 3489 8177
+ 8159 8215
= 8756 8757
spec 8739 64 8740
spec 8758 8639 8759
subst 8711 8713 8649 8755 8760
refl 8707
law 8762
subst 8710 8706 8649 8761 8763
+ 8563 1
+ 17 8215
= 8765 8766
spec 7415 8137 7416
spec 8767 8640 8768
subst 8645 8707 8650 8764 8769
subst 8645 8650 8561 8705 8770
* 51 8201
* 8631 8201
+ 8772 8773
* 51 8563
* 8635 8563
+ 8775 8776
= 8777 1
+ 8201 8773
+ 8563 8776
= 8780 8765
= 8776 1
+ 8136 8141
+ 8514 8783
+ 8161 8165
+ 8516 8785
= 8786 1
+ 8138 8783
+ 64 8788
+ 8162 8785
+ 8159 8790
= 8791 8177
+ 8162 8184
+ 8161 8191
= 8793 8794
+ 8258 1
+ 5 8796
= 8261 8797
all 8798
spec 34 8138 1244
spec 8799 8136 8800
spec 8795 8141 8801
refl 8789
law 8803
subst 8792 8788 8639 8802 8804
spec 8519 8783 8520
subst 8787 8789 8640 8805 8806
* 8630 8201
+ 8524 8808
* 5 8563
* 8634 8563
+ 8810 8811
= 8812 1
+ 8514 8808
+ 8516 8811
= 8815 8517
= 8811 1
* 8630 5
* 8630 8137
+ 8818 8819
* 8634 17
* 8634 3489
+ 8821 8822
= 8823 1
+ 8136 8819
+ 8161 8822
= 8826 8184
= 8822 1
* 112 8137
* 1 8829
* 127 3489
* 5 8831
= 8832 59
= 8831 1
* 348 112
* 3532 127
= 8836 8001
refl 8835
law 8838
subst 8837 348 8137 8535 8839
= 1 8836
* 3532 1
* 127 238
= 8842 8843
all 8021
spec 86 112 1244
spec 8845 17 8846
spec 8844 112 8847
subst 8841 8835 8829 8848 8839
subst 8834 8835 8382 8840 8849
subst 8834 8382 8140 8396 8850
refl 8830
law 8852
subst 8833 8829 8140 8851 8853
* 8634 1
* 5 8009
= 8855 8856
spec 85 112 8006
spec 8857 8137 8858
subst 8828 8830 8141 8854 8859
refl 8825
law 8861
subst 8827 8819 8141 8860 8862
+ 1 8822
= 8823 8864
= 8821 1
* 1 148
* 5 146
= 8868 59
spec 8533 5 8534
refl 8867
law 8871
subst 8869 148 8135 8870 8872
spec 8857 5 8858
subst 8866 8867 8136 8873 8874
refl 8820
law 8876
subst 8865 8818 8136 8875 8877
subst 8824 8825 8783 8863 8878
* 8634 25
+ 8821 8855
= 8880 8881
* 17 364
* 8883 8
* 8883 5
* 8883 1
+ 8885 8886
= 8884 8887
all 8888
spec 74 8630 1244
spec 8889 5 8890
spec 8882 8137 8891
subst 8817 8820 8783 8879 8892
refl 8814
law 8894
subst 8816 8808 8783 8893 8895
+ 1 8811
= 8812 8897
refl 8809
law 8899
subst 8898 8524 8514 8529 8900
subst 8813 8814 8784 8896 8901
* 8635 1
+ 59 8855
= 8903 8904
spec 79 8630 7589
spec 8905 8201 8906
subst 8782 8809 8784 8902 8907
subst 8782 8784 8640 8807 8908
refl 8779
law 8910
subst 8781 8773 8640 8909 8911
+ 1 8776
= 8777 8913
= 8775 1
* 51 8137
+ 7975 8916
* 51 3489
+ 7051 8918
= 8919 1
+ 5 8916
+ 17 8918
= 8922 25
spec 56 8137 1244
refl 8921
law 8925
subst 8923 8916 8137 8924 8926
+ 1 8918
= 8919 8928
spec 56 5 1244
refl 8917
law 8931
subst 8929 7975 5 8930 8932
subst 8920 8921 8201 8927 8933
* 51 25
+ 7051 55
= 8935 8936
* 51 8
+ 7975 55
= 8938 8939
all 8940
spec 74 51 1244
spec 8941 5 8942
spec 8937 8137 8943
subst 8915 8917 8201 8934 8944
refl 8774
law 8946
subst 8914 8772 8201 8945 8947
subst 8778 8779 8641 8912 8948
* 8636 1
+ 55 8903
= 8950 8951
spec 7679 8631 7680
spec 8952 8201 8953
subst 8638 8774 8641 8949 8954
subst 8638 8641 8561 8771 8955
* 8632 445
* 8636 8131
= 8958 8950
refl 8957
law 8960
subst 8959 445 8201 8539 8961
* 1 8131
= 8132 8963
= 666 1
+ 8631 51
+ 8635 51
= 8967 1
+ 51 8630
+ 1 8969
+ 5 216
+ 51 8
= 8971 8972
spec 34 1 1244
spec 33 51 8974
spec 8973 8630 8975
+ 8630 51
+ 1 8977
+ 8634 51
+ 5 8979
= 8980 8
+ 8634 1
+ 1 8634
= 8982 8983
spec 15 8630 1244
spec 8984 51 8985
refl 8978
law 8987
subst 8981 8977 8969 8986 8988
+ 8635 1
+ 5 8982
= 8990 8991
spec 22 8630 7458
spec 8992 51 8993
subst 8968 8978 8970 8989 8994
subst 8968 8970 8632 8976 8995
s 8631
= 1 8967
+ 8631 0
s 8999
+ 8635 0
s 9001
= 9002 193
add0 8631
law 9004
refl 9000
law 9006
subst 9003 8999 8631 9005 9007
addS 8631 0
law 9009
subst 8968 9000 8997 9008 9010
refl 8966
law 9012
subst 8998 8966 8997 9011 9013
= 666 193
= 568 1
* 3521 1
* 3523 5
= 9018 1
+ 55 238
+ 7975 8357
= 9021 1
+ 1 238
+ 5 8357
= 9024 8
spec 8533 1 8534
refl 9023
law 9027
subst 9025 238 8630 9026 9028
+ 1 8357
= 9021 9030
refl 9020
law 9032
subst 9031 55 1 8066 9033
subst 9022 9023 8631 9029 9034
* 3523 1
+ 55 8009
= 9036 9037
spec 7679 112 7680
spec 9038 1 9039
subst 9019 9020 8631 9035 9040
= 568 64
refl 288
law 9043
subst 9042 283 3521 3596 9044
subst 9016 9017 8631 9041 9045
refl 444
law 9047
subst 9015 288 8631 9046 9048
subst 8965 8997 8966 9014 9049
subst 8965 8966 8632 8996 9050
refl 446
law 9052
subst 8964 444 8632 9051 9053
subst 8629 8957 8633 8962 9054
subst 8629 8633 8561 8956 9055
refl 447
law 9057
subst 8628 446 8561 9056 9058
subst 8134 8562 8147 8627 9059
subst 8134 8147 451 8557 9060
gen 9061
gen 9062
gen 9063
gen 9064
mp 456 8130 9065
intro 9066
imp 423 6877
all 9068
imp 9069 89
all 9070
imp 9071 89
imp 204 9072
all 9073
spec 9073 1 1244
spec 92 1 1244
mp 92 9075 9076
intro 9077
imp 287 6877
all 9079
imp 9080 89
all 9081
imp 9082 89
imp 379 9083
imp 9073 9084
all 9085
= 7 0
imp 9087 89
all 9088
imp 9089 89
imp 9090 434
all 9091
imp 9092 89
all 9093
imp 9094 89
imp 97 9095
ind 9073
* 6 112
s 9098
* 9099 1
* 303 0
s 9101
= 9100 9102
imp 9103 89
all 9104
imp 9105 89
imp 9090 9106
all 9107
spec 9093 0 1244
spec 181 1 1244
imp 97 186
imp 5459 9111
imp 108 5499
imp 877 9113
all 9114
spec 125 193 1244
spec 9115 0 9116
spec 9112 1 9117
mp 9090 9118 1244
spec 97 1 1244
mp 97 9119 9120
mp 180 9110 9121
intro 9122
dne 9123
intro 9124
gen 9125
mp 9108 9109 9126
intro 9127
intro 9128
mp 9096 9097 9129
spec 6066 5 6067
mp 102 9131 6069
mp 379 9132 1244
mp 204 1244 9133
= 7 561
imp 9135 89
all 9136
imp 9137 89
* 5604 17
s 9139
= 6887 9140
imp 9141 89
all 9142
imp 9143 89
imp 9138 9144
all 9145
imp 9146 89
all 9147
imp 9148 89
* 384 5
= 9150 7094
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
= 169 112
imp 9157 89
all 9158
imp 9159 89
= 113 112
imp 9161 89
all 9162
imp 9163 89
* 514 5
= 9165 7105
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 2161 9172
imp 7032 9173
imp 5602 9174
imp 5595 9175
imp 4257 5652
imp 229 9177
all 9178
* 685 5
s 7130
= 9180 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 379 9188
imp 4098 9189
imp 9179 9190
imp 5648 9191
all 9192
= 216 519
imp 9194 89
all 9195
imp 9196 89
= 59 690
imp 9198 89
all 9199
imp 9200 89
imp 363 9201
imp 229 9202
all 9203
* 4939 5
* 1811 1
s 9206
= 9205 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 379 9214
imp 375 9215
imp 9204 9216
imp 9197 9217
all 9218
all 9219
spec 400 112 1244
spec 9220 17 9221
spec 9193 17 9222
spec 9176 5 9223
mp 359 9224 1244
mp 371 9225 1244
spec 92 17 1244
mp 9164 9226 9227
mp 9160 9228 1244
= 7 563
imp 9230 89
all 9231
imp 9232 89
* 7219 17
s 9234
= 7251 9235
imp 9236 89
all 9237
imp 9238 89
imp 9233 9239
all 9240
imp 9241 89
all 9242
imp 9243 89
= 7 878
imp 9245 89
all 9246
imp 9247 89
* 5868 1
* 5899 17
s 9250
= 9249 9251
imp 9252 89
all 9253
imp 9254 89
imp 9248 9255
all 9256
imp 9257 89
all 9258
imp 9259 89
* 127 9235
+ 9261 17
* 7219 9262
s 9263
= 7251 9264
imp 9265 89
all 9266
imp 9267 89
imp 9233 9268
all 9269
* 17 7094
+ 9271 1
spec 9258 9272 1244
* 4939 1
= 9274 5
imp 9275 89
all 9276
imp 9277 89
s 7329
* 6936 9279
* 112 9279
+ 9281 5
* 5604 9282
s 9283
= 1 9264
* 7219 1
s 9286
* 127 9287
+ 9288 1
* 7219 9289
s 9290
* 7221 9287
= 9291 9292
* 5899 1
s 9294
* 5 9295
+ 9296 1
* 5899 9297
s 9298
* 5899 5
s 9300
* 9301 9295
= 9299 9302
all 9303
spec 411 5604 1244
spec 9304 112 9305
spec 9293 5 9306
refl 9284
law 9308
subst 9285 9284 9280 9307 9309
= 1 127
imp 9311 89
* 7221 9235
= 7251 9313
imp 9314 89
all 9315
imp 9316 89
* 5899 364
s 9318
= 9274 9319
imp 9320 89
all 9321
imp 9322 89
* 9319 5
= 9274 9324
imp 9325 89
all 9326
imp 9327 89
imp 9323 9328
= 7178 17
imp 9330 89
all 9331
imp 9332 89
= 7178 69
imp 9334 89
all 9335
imp 9336 89
imp 9333 9337
all 9338
* 193 512
s 9340
spec 249 9341 1244
spec 9339 6936 9342
spec 9329 9279 9343
= 9249 9319
imp 9345 89
all 9346
imp 9347 89
imp 7248 9348
spec 9349 1 1244
spec 209 127 6824
spec 252 1 1244
spec 251 127 9352
mp 9233 9353 1244
mp 869 9351 9354
mp 9312 9355 1244
mp 761 9350 9356
mp 7255 9344 9357
mp 9317 1244 9358
intro 9359
* 5899 112
s 9361
* 9319 9362
= 9249 9363
imp 9364 89
all 9365
imp 9366 89
subst 3448 1 127 1244 3479
* 878 690
s 9369
* 9370 1
= 9371 5
imp 9372 89
all 9373
imp 9374 89
* 9279 6936
= 1 9313
* 7221 1
* 1 7221
= 9378 9379
spec 66 6936 1244
spec 9380 9279 9381
refl 9280
law 9383
subst 9377 9280 9376 9382 9384
* 563 519
s 9386
* 9387 1
= 9388 9235
imp 9389 89
all 9390
imp 9391 89
= 9371 9362
imp 9393 89
all 9394
imp 9395 89
* 9362 5
= 9371 9397
imp 9398 89
all 9399
imp 9400 89
imp 9396 9401
* 1282 783
s 9403
* 9404 1
= 9405 17
imp 9406 89
all 9407
imp 9408 89
= 9405 69
imp 9410 89
all 9411
imp 9412 89
imp 9409 9413
all 9414
* 561 512
s 9416
spec 249 9417 1244
spec 9415 9279 9418
spec 9402 6936 9419
* 9417 17
= 9421 9279
spec 9390 17 1244
mp 9422 9423 1244
intro 9424
mp 9392 9420 9425
subst 9375 9376 9280 9385 9426
subst 9367 127 1 9368 9427
mp 9317 1244 9428
intro 9429
mp 9312 9360 9430
intro 9431
dne 9432
subst 9278 9280 9284 9310 9433
intro 9434
gen 9435
mp 9270 9273 9436
intro 9437
mp 9260 1244 9438
intro 9439
gen 9440
mp 9153 1244 9441
intro 9442
dne 9443
mp 9244 1244 9444
intro 9445
gen 9446
mp 9156 9229 9447
intro 9448
dne 9449
mp 9149 1244 9450
intro 9451
gen 9452
mp 9071 9134 9453
intro 9454
dne 9455
intro 9456
intro 9457
gen 9458
mp 9086 9130 9459
mp 9074 9078 9460
intro 9461
intro 9462
gen 9463
gen 9464
mp 443 9067 9465
intro 9466
s 148
* 17 9468
+ 9469 5
* 112 9470
s 9471
= 9472 1
* 17 17
* 5 9474
* 1 9475
* 1 17
+ 9477 8159
+ 9476 9478
+ 51 9479
s 348
* 9481 9468
= 1 9482
= 9482 1
+ 51 8159
+ 51 9477
* 9485 9486
+ 51 8137
+ 51 8135
* 9488 9489
= 9490 1
+ 9476 8159
+ 9486 9492
* 5 8140
+ 9494 8137
+ 9489 9495
= 9496 1
+ 9477 9492
+ 51 9498
+ 8135 9495
+ 51 9500
= 9501 216
+ 9494 1
+ 8135 9503
+ 8135 1
+ 9494 9505
= 9504 9506
+ 8160 8
+ 8160 1
+ 5 9509
= 9508 9510
all 9511
spec 34 9477 1244
spec 9512 9476 9513
spec 9507 8159 9514
refl 9499
law 9516
subst 9502 9498 9479 9515 9517
+ 9489 1
+ 51 9505
= 9519 9520
+ 7675 1
= 9522 8972
all 9523
spec 23 51 1244
spec 9524 9477 9525
spec 9521 9492 9526
subst 9497 9499 9480 9518 9527
* 51 9486
* 8159 9486
+ 9529 9530
* 51 9489
* 8137 9489
+ 9532 9533
= 9534 1
+ 9486 9530
+ 9489 9533
= 9537 9519
= 9533 1
+ 8159 9476
+ 8137 1
+ 1 8137
= 9541 9542
spec 15 8159 1244
spec 9543 9476 9544
* 8159 9477
+ 8454 9546
* 8137 51
* 8137 8135
+ 9548 9549
= 9550 1
+ 8159 9546
+ 8137 9549
= 9553 9541
= 9549 1
* 1 9474
* 5 9556
* 5 8139
* 17 9558
= 9559 1
* 64 9474
spec 8463 9474 8464
* 59 9474
* 69 8139
* 1 8139
= 9564 9565
= 70 9477
spec 66 5 1244
spec 9567 1 9568
refl 9563
law 9570
subst 9566 59 64 9569 9571
= 1 9564
* 148 1
* 112 59
= 9574 9575
all 9576
spec 86 5 1244
spec 9577 1 9578
spec 84 9474 9579
subst 9573 9563 9557 9580 9571
subst 9560 9563 9561 9572 9581
subst 9560 9561 9476 9562 9582
* 17 9477
* 5 9584
* 112 8135
* 17 9586
= 9587 70
= 9586 1
* 9477 17
* 8135 1
* 5 238
= 9591 9592
spec 85 17 8006
spec 9593 17 9594
* 70 17
* 148 112
= 9597 8630
= 238 8630
spec 66 17 1244
spec 9599 1 9600
refl 9596
law 9602
subst 9598 70 9477 9601 9603
= 1 9597
spec 8393 1 8394
spec 9576 17 9606
subst 9605 9596 9584 9607 9603
subst 9589 9596 9590 9604 9608
subst 9589 9590 9556 9595 9609
refl 9585
law 9611
subst 9588 9584 9556 9610 9612
* 17 238
= 8481 9614
spec 9577 17 9578
spec 9615 9477 9616
subst 9555 9585 9557 9613 9617
subst 9555 9557 9476 9583 9618
refl 9552
law 9620
subst 9554 9546 9476 9619 9621
+ 1 9549
= 9550 9623
spec 53 8159 1244
refl 9547
law 9626
subst 9624 8454 8159 9625 9627
subst 9551 9552 9540 9622 9628
* 8137 216
+ 9548 8481
= 9630 9631
* 3489 8
* 3489 5
+ 9634 8387
= 9633 9635
all 9636
spec 74 8159 1244
spec 9637 51 9638
spec 9632 9477 9639
subst 9539 9547 9540 9629 9640
subst 9539 9540 9492 9545 9641
refl 9536
law 9643
subst 9538 9530 9492 9642 9644
+ 1 9533
= 9534 9646
= 9532 1
* 51 51
* 51 9477
+ 9649 9650
* 51 8135
+ 9649 9652
= 9653 1
+ 51 9650
+ 51 9652
= 9656 216
spec 56 9477 1244
refl 9655
law 9659
subst 9657 9650 9477 9658 9660
+ 1 9652
= 9653 9662
spec 56 51 1244
refl 9651
law 9665
subst 9663 9649 51 9664 9666
subst 9654 9655 9486 9661 9667
* 51 216
+ 9649 55
= 9669 9670
spec 8941 51 8942
spec 9671 9477 9672
subst 9648 9651 9486 9668 9673
refl 9531
law 9675
subst 9647 9529 9486 9674 9676
subst 9535 9536 9493 9645 9677
* 9488 1
+ 55 8481
= 9679 9680
spec 7679 8159 7680
spec 9681 9486 9682
subst 9491 9531 9493 9678 9683
subst 9491 9493 9480 9528 9684
* 9485 402
* 9488 9468
= 9687 9679
= 9468 1
+ 9477 51
+ 1 8135
= 9505 9691
spec 15 9477 1244
spec 9692 51 9693
s 9477
+ 8135 51
= 1 9696
= 9696 1
+ 9477 0
s 9699
+ 8135 0
s 9701
= 9702 193
add0 9477
law 9704
refl 9700
law 9706
subst 9703 9699 9477 9705 9707
addS 9477 0
law 9709
subst 9698 9700 9695 9708 9710
refl 9690
law 9712
subst 9697 9690 9695 9711 9713
= 9468 193
refl 402
law 9716
subst 9715 70 9477 9601 9717
subst 9689 9695 9690 9714 9718
subst 9689 9690 9486 9694 9719
refl 9686
law 9721
subst 9688 402 9486 9720 9722
* 1 9468
= 9482 9724
= 9481 1
+ 8159 51
spec 9543 51 9544
s 8159
+ 8137 51
= 1 9730
= 9730 1
+ 8159 0
s 9733
+ 8137 0
s 9735
= 9736 193
add0 8159
law 9738
refl 9734
law 9740
subst 9737 9733 8159 9739 9741
addS 8159 0
law 9743
subst 9732 9734 9729 9742 9744
refl 9727
law 9746
subst 9731 9727 9729 9745 9747
= 9481 193
spec 9599 5 9600
refl 407
law 9751
subst 9749 69 8159 9750 9752
subst 9726 9729 9727 9748 9753
subst 9726 9727 9485 9728 9754
refl 408
law 9756
subst 9725 407 9485 9755 9757
subst 9484 9686 9487 9723 9758
subst 9484 9487 9480 9685 9759
subst 9483 408 9480 9760 9757
+ 9479 51
+ 8135 8137
+ 9494 9763
+ 9764 51
= 9765 1
+ 51 9478
+ 9476 9767
+ 9494 216
+ 51 9503
= 9769 9770
* 17 8164
+ 9772 8
+ 9772 1
+ 5 9774
= 9773 9775
all 9776
spec 34 9476 1244
spec 9777 51 9778
spec 9771 9478 9779
+ 9478 51
+ 9476 9781
+ 9763 51
+ 9494 9783
= 9784 9503
= 9783 1
+ 9477 9485
+ 8135 216
= 9788 9520
spec 9512 51 9513
spec 9789 8159 9790
+ 9477 9727
+ 8135 9730
= 9793 9505
refl 9792
law 9795
subst 9794 9727 9485 9728 9796
+ 9763 1
+ 8135 9541
= 9798 9799
+ 8160 5
+ 9801 1
= 9802 9508
all 9803
spec 23 9477 1244
spec 9804 8159 9805
spec 9800 51 9806
subst 9786 9792 9787 9797 9807
subst 9786 9787 9767 9791 9808
refl 9782
law 9810
subst 9785 9781 9767 9809 9811
+ 9764 1
+ 9494 9798
= 9813 9814
+ 9772 5
+ 9816 1
= 9817 9773
all 9818
spec 23 9476 1244
spec 9819 9478 9820
spec 9815 51 9821
subst 9766 9782 9768 9812 9822
subst 9766 9768 9480 9780 9823
s 9479
= 1 9765
+ 9479 0
s 9827
+ 9764 0
s 9829
= 9830 193
add0 9479
law 9832
refl 9828
law 9834
subst 9831 9827 9479 9833 9835
addS 9479 0
law 9837
subst 9766 9828 9825 9836 9838
refl 9762
law 9840
subst 9826 9762 9825 9839 9841
= 9472 193
= 9471 1
* 1 8159
+ 9845 5
+ 1 9846
* 17 9847
* 5 8137
+ 9849 17
+ 5 9850
* 112 9851
= 9852 1
* 17 9846
+ 70 9854
* 112 9850
+ 148 9856
= 9857 1
+ 9477 9854
+ 8135 9856
= 9860 9505
= 9856 1
* 17 9845
+ 9863 69
* 112 9849
+ 9865 348
= 9866 1
+ 9476 69
+ 9494 348
= 9869 9503
refl 9868
law 9871
subst 9870 69 8159 9750 9872
+ 1 348
= 9866 9874
= 9865 1
* 17 8159
* 1 9877
* 5 8829
= 9879 59
= 8829 1
* 8159 17
spec 9615 17 9616
* 69 17
= 8835 8630
refl 9884
law 9886
subst 9885 69 8159 9750 9887
= 1 8835
* 348 1
* 112 70
= 9890 9891
spec 8393 5 8394
spec 9892 17 9893
subst 9889 9884 9877 9894 9887
subst 9881 9884 9882 9888 9895
subst 9881 9882 9475 9883 9896
refl 9878
law 9898
subst 9880 9877 9475 9897 9899
* 9477 8159
spec 9593 8159 9594
* 70 8159
* 148 8137
= 9904 8138
refl 9903
law 9906
subst 9905 70 9477 9601 9907
= 1 9904
spec 9576 8159 9606
subst 9909 9903 9863 9910 9907
subst 9876 9903 9901 9908 9911
subst 9876 9901 9878 9902 9912
subst 9876 9878 9476 9900 9913
refl 9864
law 9915
subst 9875 9863 9476 9914 9916
subst 9867 9868 9492 9873 9917
+ 9849 1
* 112 9919
+ 9865 238
= 9920 9921
spec 8360 9845 8361
spec 9922 5 9923
subst 9862 9864 9492 9918 9924
refl 9859
law 9926
subst 9861 9854 9492 9925 9927
+ 1 9856
= 9857 9929
refl 9855
law 9931
subst 9930 70 9477 9601 9932
subst 9858 9859 9498 9928 9933
spec 8360 1 8361
spec 7525 9846 9935
subst 9853 9855 9498 9934 9936
subst 9853 9498 9479 9515 9937
= 9471 238
= 9470 1
+ 9846 1
+ 9850 5
= 9942 1
+ 9845 13
+ 9849 8
+ 5 9919
= 9945 9946
* 17 3489
+ 9948 8
+ 9948 1
+ 5 9950
= 9949 9951
all 9952
spec 34 9845 1244
spec 9953 1 9954
spec 9947 5 9955
+ 9845 8
+ 9849 18
= 9958 9919
refl 9957
law 9960
subst 9959 8 13 7718 9961
+ 9850 1
+ 9849 25
= 9963 9964
+ 9948 5
+ 9966 1
= 9967 9949
all 9968
spec 23 9845 1244
spec 9969 5 9970
spec 9965 1 9971
subst 9943 9957 9944 9962 9972
subst 9943 9944 9847 9956 9973
= 9470 13
= 9469 1
* 5 9486
* 17 9489
= 9978 1
+ 5 9845
spec 6850 9845 6851
* 5 9477
+ 7509 9982
* 17 8135
+ 7512 9984
= 9985 1
+ 5 9982
+ 17 9984
= 9988 25
= 9984 1
* 64 17
spec 8463 17 8464
* 59 17
* 69 112
= 9994 8630
refl 9993
law 9996
subst 9995 59 64 9569 9997
= 1 9994
spec 84 17 9579
subst 9999 9993 9982 10000 9997
subst 9990 9993 9991 9998 10001
subst 9990 9991 9845 9992 10002
refl 9987
law 10004
subst 9989 9982 9845 10003 10005
+ 1 9984
= 9985 10007
refl 9983
law 10009
subst 10008 7509 5 7535 10010
subst 9986 9987 9980 10006 10011
spec 7542 9477 7543
subst 9979 9983 9980 10012 10013
subst 9979 9980 9846 9981 10014
= 9469 70
refl 403
law 10017
subst 10016 402 9486 9720 10018
subst 9976 9977 9846 10015 10019
refl 404
law 10021
subst 9975 403 9846 10020 10022
subst 9940 9941 9847 9974 10023
refl 405
law 10025
subst 9939 404 9847 10024 10026
subst 9844 9848 9479 9938 10027
refl 406
law 10029
subst 9843 405 9479 10028 10030
subst 9473 9825 9762 9842 10031
subst 9473 9762 9480 9824 10032
subst 9473 9480 408 9761 10033
gen 10034
gen 10035
gen 10036
mp 412 9467 10037
intro 10038
* 2092 5
* 9417 1
s 10041
= 10040 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
= 58 364
imp 10050 89
all 10051
spec 5601 193 1244
spec 220 1 1244
mp 220 10053 10054
= 113 127
imp 10056 89
all 10057
imp 10058 89
imp 635 186
imp 1031 10060
spec 9115 17 9116
spec 10061 112 10062
+ 193 5
= 10064 17
spec 421 5 1244
+ 6 17
= 10067 1
+ 51 13
+ 168 5
= 1 10070
= 10070 1
+ 51 17
+ 10073 5
= 10074 1
+ 51 18
= 10076 216
refl 8972
law 10078
subst 10077 8 13 7718 10079
+ 10073 1
+ 51 25
= 10081 10082
spec 9524 5 9525
spec 10083 1 10084
subst 10075 8972 10069 10080 10085
= 10070 13
= 168 1
+ 5 51
spec 6850 51 6851
+ 17 51
= 1 10091
= 10091 1
+ 5 0
s 10094
+ 17 0
s 10096
= 10097 193
add0 5
law 10099
refl 10095
law 10101
subst 10098 10094 5 10100 10102
addS 5 0
law 10104
subst 10093 10095 6 10103 10105
refl 10089
law 10107
subst 10092 10089 6 10106 10108
subst 10088 10089 7675 10090 10109
refl 7
law 10111
subst 10087 6 7675 10110 10112
subst 10072 9522 10069 10086 10113
subst 10071 7 10069 10114 10112
+ 216 5
spec 9524 1 9525
spec 9523 5 10117
= 10067 42
= 6 1
spec 15 1 1244
spec 14 51 10121
= 1 10089
= 10089 1
s 4681
= 10095 193
add0 1
law 10127
refl 10125
law 10129
subst 10126 4681 1 10128 10130
addS 1 0
law 10132
subst 10124 10125 193 10131 10133
refl 3485
law 10135
subst 10123 3485 193 10134 10136
subst 10120 3485 216 10122 10137
refl 10064
law 10139
subst 10119 193 216 10138 10140
subst 10068 10116 10069 10118 10141
subst 10068 10069 7 10115 10142
subst 10068 7 17 1244 10143
mp 10065 10066 10144
intro 10145
mp 423 10063 10146
mp 10059 10147 1244
mp 2161 10055 10148
* 5755 5
s 9388
= 10150 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
* 2092 1
* 2091 2091
* 2091 10160
s 10161
= 10159 10162
imp 10163 89
all 10164
= 216 2091
imp 10166 89
all 10167
imp 10168 89
spec 346 380 1244
= 216 568
imp 10171 89
all 10172
imp 10173 89
imp 229 10174
imp 7040 10175
spec 236 168 1244
spec 10176 364 10177
mp 7036 10178 7072
mp 5648 10179 1244
mp 10169 10170 10180
* 563 690
s 10182
* 10183 5
s 9371
= 10184 10185
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
* 561 17
* 561 5754
* 10193 10194
+ 10195 5
* 5755 10196
= 10197 10151
imp 10198 89
all 10199
imp 10200 89
* 283 5
* 283 2091
* 10202 10203
+ 10204 1
spec 10190 10205 1244
* 2092 10205
* 9417 10204
s 10208
= 10207 10209
spec 10199 10204 1244
= 10197 1
* 2092 10204
+ 10213 10159
* 5755 10195
+ 10215 10150
= 10216 1
+ 10213 10162
* 5754 5754
* 5754 10219
s 10220
+ 10215 10221
= 10222 1
* 513 10204
s 10224
+ 10213 10225
* 1958 10195
s 10227
+ 10215 10228
= 10229 1
+ 2092 513
* 10231 10204
s 10232
+ 5755 1958
* 10234 10195
s 10235
* 1 10195
s 10237
= 10236 10238
= 1 9387
= 9387 1
+ 283 168
* 10242 512
s 10243
+ 561 283
* 10245 519
s 10246
= 10247 1
+ 2091 513
s 10249
= 1 10234
+ 5755 1
+ 5754 1
s 10253
= 10252 10254
spec 11 2091 1244
spec 10255 513 10256
refl 10231
law 10258
subst 10251 10231 10250 10257 10259
= 10247 193
* 10245 1
+ 571 288
= 10262 10263
+ 563 5
* 10265 1
+ 6296 59
= 10266 10267
all 10268
spec 80 283 1244
spec 10269 168 10270
spec 10264 512 10271
refl 10244
law 10273
subst 10261 10243 10249 10272 10274
subst 10248 10250 10231 10260 10275
s 4702
= 9387 10277
+ 283 17
s 10279
= 1 10245
addS 283 17
law 10282
refl 10242
law 10284
subst 10281 10242 10280 10283 10285
= 563 193
+ 561 112
= 1 10288
refl 10279
law 10290
subst 10289 10279 127 1244 10291
refl 561
law 10293
subst 10287 127 10279 10292 10294
subst 7686 10280 10242 10286 10295
refl 9417
law 10297
subst 10278 561 10242 10296 10298
subst 10241 10244 10231 10276 10299
subst 10240 9417 10231 10300 10298
refl 10233
law 10302
subst 10239 10231 9417 10301 10303
+ 10213 10224
s 10305
+ 10215 10227
s 10307
= 10308 193
= 1 10235
* 10234 1
* 5755 1
* 1958 1
+ 10312 10313
= 10311 10314
+ 10183 5
* 10316 1
* 10183 1
+ 10318 59
= 10317 10319
all 10320
spec 80 2092 1244
spec 10321 513 10322
spec 10315 10204 10323
refl 10232
law 10325
subst 10310 10232 10305 10324 10326
refl 10306
law 10328
subst 10309 10305 10232 10327 10329
addS 10213 10224
law 10331
subst 10230 10306 10233 10330 10332
subst 10230 10233 10209 10304 10333
+ 10215 193
= 10222 10335
= 1 10227
= 10227 1
* 168 10202
* 512 10203
* 10339 10340
* 519 10194
* 1 10342
= 10343 10220
* 283 10193
= 1 10345
= 10345 1
* 168 5
* 283 10348
* 283 17
* 561 10350
= 10351 571
refl 10349
law 10353
subst 10352 10348 512 1244 10354
+ 9849 8135
+ 8159 10356
+ 5 10357
= 1 10351
= 10351 1
+ 5 8159
* 3521 10361
* 3523 8142
= 10363 1
+ 10361 10356
+ 8142 1
+ 17 9541
= 10366 10367
spec 7415 8159 7416
spec 10368 10356 10369
* 51 10361
* 112 10361
+ 10371 10372
* 51 8142
* 127 8142
+ 10374 10375
= 10376 1
+ 10361 10372
+ 8142 10375
= 10379 10366
= 10375 1
+ 8135 9849
+ 1 8160
= 9509 10383
spec 15 8135 1244
spec 10384 9849 10385
* 112 8159
+ 148 10387
* 127 8137
+ 146 10389
= 10390 1
+ 8135 10387
+ 8160 10389
= 10393 9509
= 10389 1
* 5 348
* 17 3532
= 10397 70
refl 10396
law 10399
subst 10398 348 8137 8535 10400
* 8135 17
* 8160 1
* 17 8009
= 10403 10404
spec 9577 112 9578
spec 10405 17 10406
* 148 17
* 146 112
= 10409 8630
refl 10408
law 10411
subst 10410 148 8135 8870 10412
= 1 10409
* 146 1
* 127 70
= 10415 10416
spec 8845 5 8846
spec 10417 17 10418
subst 10414 10408 10387 10419 10412
subst 10395 10408 10402 10413 10420
subst 10395 10402 10396 10407 10421
subst 10395 10396 9849 10401 10422
refl 10392
law 10424
subst 10394 10387 9849 10423 10425
+ 1 10389
= 10390 10427
refl 10388
law 10429
subst 10428 148 8135 8870 10430
subst 10391 10392 10382 10426 10431
* 127 25
+ 146 8009
= 10433 10434
* 364 8
+ 8011 3541
= 10436 10437
all 10438
spec 74 112 1244
spec 10439 5 10440
spec 10435 8159 10441
subst 10381 10388 10382 10432 10442
subst 10381 10382 10356 10386 10443
refl 10378
law 10445
subst 10380 10372 10356 10444 10446
+ 1 10375
= 10376 10448
= 10374 1
* 51 8159
+ 7975 10451
+ 7051 8916
= 10453 1
+ 5 10451
+ 17 8916
= 10456 25
spec 56 8159 1244
refl 10455
law 10459
subst 10457 10451 8159 10458 10460
+ 1 8916
= 10453 10462
refl 10452
law 10464
subst 10463 7975 5 8930 10465
subst 10454 10455 10361 10461 10466
spec 8937 8159 8943
subst 10450 10452 10361 10467 10468
refl 10373
law 10470
subst 10449 10371 10361 10469 10471
subst 10377 10378 10365 10447 10472
spec 9038 10361 9039
subst 10364 10373 10365 10473 10474
subst 10364 10365 10358 10370 10475
* 3521 10348
* 3523 10350
= 10478 9036
= 10350 1
* 10073 5
* 3521 17
= 10482 1
+ 7975 69
+ 7051 348
= 10485 1
+ 5 69
+ 17 348
= 10488 25
refl 10487
law 10490
subst 10489 69 8159 9750 10491
= 10485 9874
refl 10484
law 10494
subst 10493 7975 5 8930 10495
subst 10486 10487 10361 10492 10496
= 9017 9020
spec 7679 17 7680
spec 10498 5 10499
subst 10483 10484 10361 10497 10500
= 10350 9477
= 283 1
spec 5244 51 5245
= 1 3572
= 3572 1
= 3581 193
add0 17
law 10508
refl 10097
law 10510
subst 10507 10096 17 10509 10511
addS 17 0
law 10513
subst 10506 10097 168 10512 10514
refl 10091
law 10516
subst 10505 10091 168 10515 10517
subst 10503 10091 10073 10504 10518
refl 10348
law 10520
subst 10502 168 10073 10519 10521
subst 10480 10481 10361 10501 10522
refl 10477
law 10524
subst 10479 10348 10361 10523 10525
* 1 10350
= 10351 10527
subst 10528 283 3521 3596 10354
subst 10360 10477 10362 10526 10529
subst 10360 10362 10358 10476 10530
subst 10359 10349 10358 10531 10354
+ 5 8135
* 10073 10533
+ 17 8160
* 3521 10535
= 10536 1
+ 8159 9849
+ 10533 10538
+ 8137 9948
+ 10535 10540
= 10541 1
+ 8135 10538
+ 5 10543
+ 8160 10540
+ 17 10545
= 10546 25
= 10545 1
+ 8159 10382
+ 8160 9948
+ 8137 10550
= 10551 9541
refl 10549
law 10553
subst 10552 10382 10356 10386 10554
+ 8160 9541
+ 8137 9509
= 10556 10557
+ 3490 8
+ 3490 1
+ 5 10560
= 10559 10561
all 10562
spec 34 8135 1244
spec 10563 8159 10564
spec 10558 9849 10565
subst 10548 10549 10357 10555 10566
refl 10544
law 10568
subst 10547 10543 10357 10567 10569
+ 10535 1
+ 17 9509
= 10571 10572
spec 7415 8135 7416
spec 10573 10538 10574
subst 10542 10544 10358 10570 10575
* 51 10533
* 17 10533
+ 10577 10578
* 51 10535
* 112 10535
+ 10580 10581
= 10582 1
+ 10533 10578
+ 10535 10581
= 10585 10571
= 10581 1
+ 69 9984
* 112 8160
+ 348 10589
= 10590 1
+ 8159 9984
+ 8137 10589
= 10593 9541
= 10589 1
* 8159 112
spec 9615 112 9616
* 348 127
= 10598 8001
refl 9994
law 10600
subst 10599 69 8159 9750 10601
= 1 10598
spec 9892 112 9893
subst 10603 9994 9984 10604 10601
subst 10595 9994 10596 10602 10605
subst 10595 10596 9849 10597 10606
refl 10592
law 10608
subst 10594 9984 9849 10607 10609
+ 1 10589
= 10590 10611
refl 10588
law 10613
subst 10612 69 8159 9750 10614
subst 10591 10592 10538 10610 10615
* 112 25
+ 348 238
= 10617 10618
spec 8360 5 8361
spec 10619 8135 10620
subst 10587 10588 10538 10616 10621
refl 10584
law 10623
subst 10586 10578 10538 10622 10624
+ 1 10581
= 10582 10626
= 10580 1
+ 7975 9652
* 51 8160
+ 7051 10630
= 10631 1
+ 5 9652
+ 17 10630
= 10634 25
spec 56 8135 1244
refl 10633
law 10637
subst 10635 9652 8135 10636 10638
+ 1 10630
= 10631 10640
refl 10629
law 10642
subst 10641 7975 5 8930 10643
subst 10632 10633 10533 10639 10644
spec 8937 8135 8943
subst 10628 10629 10533 10645 10646
refl 10579
law 10648
subst 10627 10577 10533 10647 10649
subst 10583 10584 10539 10625 10650
spec 10498 10533 10499
subst 10537 10579 10539 10651 10652
subst 10537 10539 10358 10576 10653
* 10073 10202
* 3521 10193
= 10656 9017
= 10193 1
* 3521 5
* 3523 17
= 10660 1
+ 7975 148
+ 7051 146
= 10663 1
+ 5 148
+ 17 146
= 10666 25
refl 10665
law 10668
subst 10667 148 8135 8870 10669
+ 1 146
= 10663 10671
refl 10662
law 10673
subst 10672 7975 5 8930 10674
subst 10664 10665 10533 10670 10675
spec 9038 5 9039
subst 10661 10662 10533 10676 10677
= 10193 9477
refl 10202
law 10680
subst 10679 283 3521 3596 10681
subst 10658 10659 10533 10678 10682
refl 10655
law 10684
subst 10657 10202 10533 10683 10685
* 1 10193
= 10345 10687
refl 10339
law 10689
subst 10688 168 10073 10519 10690
subst 10347 10655 10534 10686 10691
subst 10347 10534 10358 10654 10692
subst 10347 10358 10349 10532 10693
subst 10347 10349 2091 10355 10694
subst 10346 10339 2091 10695 10690
* 5754 1
= 10697 10220
= 1 10342
= 10342 1
* 512 283
* 10701 2091
* 519 561
* 10703 5754
* 1 5754
= 10704 10705
spec 4703 283 4704
refl 10702
law 10708
subst 10706 10701 2091 10707 10709
= 1 10704
* 10703 1
* 519 571
= 10712 10713
* 690 5
* 10715 1
* 690 59
= 10716 10717
all 10718
spec 86 512 1244
spec 10719 283 10720
spec 10714 2091 10721
subst 10711 10702 10340 10722 10709
subst 10700 10702 10160 10710 10723
refl 10340
law 10725
subst 10699 10340 10160 10724 10726
refl 10161
law 10728
subst 10698 10160 10340 10727 10729
subst 10344 2091 10339 10696 10730
* 10193 1
* 1958 10732
* 10345 4701
= 10733 10734
* 7147 59
* 568 4711
= 10736 10737
all 10738
* 6292 59
* 4919 70
= 10740 10741
all 10742
all 10743
spec 354 168 1244
spec 10744 512 10745
spec 10739 10202 10746
spec 10735 10203 10747
subst 10338 10341 10161 10731 10748
refl 10224
law 10750
subst 10337 10224 10161 10749 10751
refl 10218
law 10753
subst 10336 10161 10224 10752 10754
subst 10223 10226 10209 10334 10755
+ 10215 1
= 10216 10757
refl 10214
law 10759
subst 10758 10159 10162 1244 10760
subst 10217 10218 10209 10756 10761
+ 10195 1
* 5755 10763
+ 10215 10312
= 10764 10765
* 10183 8
+ 10184 10318
= 10767 10768
all 10769
spec 74 2092 1244
spec 10770 10204 10771
spec 10766 1 10772
subst 10212 10214 10209 10762 10773
mp 10210 10211 10774
intro 10775
mp 10201 10206 10776
intro 10777
mp 10192 1244 10778
intro 10779
gen 10780
mp 10165 10181 10781
intro 10782
dne 10783
mp 10158 1244 10784
intro 10785
gen 10786
mp 10052 10149 10787
intro 10788
dne 10789
mp 10049 1244 10790
intro 10791
gen 10792
mp 378 1244 10793
intro 10794
dne 10795
intro 10796
intro 10797
intro 10798
intro 10799
gen 10800
gen 10801
gen 10802
gen 10803
mp 401 10039 10804
intro 10805
* 3532 69
= 10807 1
* 112 83
* 112 69
* 127 10810
= 10811 1
* 112 8462
* 146 148
= 1 10814
spec 10417 70 10418
refl 350
law 10817
subst 10815 350 10813 10816 10818
= 10811 8009
= 10810 1
* 17 148
= 1 10822
= 10822 1
= 10822 70
refl 8462
law 10826
subst 10825 70 9477 9601 10827
subst 10824 9982 9845 10003 10828
subst 10823 8462 9845 10829 10827
* 17 64
= 10387 1
* 1 69
= 10396 59
refl 10833
law 10835
subst 10834 69 8159 9750 10836
* 9477 5
spec 9593 5 9594
* 70 5
= 10408 9477
refl 10840
law 10842
subst 10841 70 9477 9601 10843
= 1 10408
spec 9576 5 9606
subst 10845 10840 10831 10846 10843
subst 10832 10840 10838 10844 10847
subst 10832 10838 10833 10839 10848
subst 10832 10833 9845 10837 10849
= 10810 238
refl 83
law 10852
subst 10851 59 64 9569 10853
subst 10821 10831 9845 10850 10854
subst 10821 9845 8462 10830 10855
refl 10809
law 10857
subst 10820 83 8462 10856 10858
subst 10812 10813 350 10819 10859
spec 8844 59 8847
subst 10808 10809 350 10860 10861
gen 10862
gen 10863
gen 10864
gen 10865
mp 355 10806 10866
intro 10867
spec 337 1 1244
mp 229 10869 1244
* 168 1
* 17 9474
s 10872
= 10871 10873
imp 10874 89
all 10875
imp 10876 89
s 59
* 6 10878
= 10879 341
spec 10875 10878 1244
s 64
* 193 10882
* 1 1
* 1 10884
s 10885
= 10883 10886
subst 2470 5 193 1244 3443
s 6
* 6 5
s 10890
* 10889 10891
= 10892 1
+ 10884 10885
+ 10884 10894
+ 10884 10895
+ 1 10896
+ 1 10897
+ 1 10898
+ 51 10899
+ 51 10900
* 193 193
* 193 10902
s 10903
* 6 6
* 6 10905
s 10906
= 1 10907
= 10907 1
+ 10900 51
+ 339 340
+ 339 10911
+ 339 10912
+ 5 10913
+ 5 10914
+ 5 10915
+ 51 10916
+ 10917 51
= 10918 1
+ 10899 51
+ 51 10920
+ 10916 51
+ 51 10922
= 10923 216
= 10922 1
+ 51 10898
+ 1 10926
spec 8973 10898 8975
+ 10898 51
+ 1 10929
+ 10915 51
+ 5 10931
= 10932 8
= 10931 1
+ 51 10897
+ 1 10935
spec 8973 10897 8975
+ 10897 51
+ 1 10938
+ 10914 51
+ 5 10940
= 10941 8
= 10940 1
+ 51 10896
+ 1 10944
spec 8973 10896 8975
+ 10896 51
+ 1 10947
+ 10913 51
+ 5 10949
= 10950 8
= 10949 1
+ 51 10895
+ 10884 10953
+ 339 216
+ 339 1
+ 51 10956
= 10955 10957
+ 9474 8
+ 9474 1
+ 5 10960
= 10959 10961
all 10962
spec 34 10884 1244
spec 10963 51 10964
spec 10958 10895 10965
+ 10895 51
+ 10884 10967
+ 10912 51
+ 339 10969
= 10970 10956
= 10969 1
+ 51 10894
+ 10884 10973
spec 10958 10894 10965
+ 10894 51
+ 10884 10976
+ 10911 51
+ 339 10978
= 10979 10956
= 10978 1
+ 51 10885
+ 10884 10982
spec 10958 10885 10965
+ 10885 51
+ 10884 10985
+ 340 51
+ 339 10987
= 10988 10956
+ 340 1
+ 1 340
= 10990 10991
spec 15 10885 1244
spec 10992 51 10993
refl 10986
law 10995
subst 10989 10985 10982 10994 10996
+ 10911 1
+ 339 10990
= 10998 10999
+ 9474 5
+ 11001 1
= 11002 10959
all 11003
spec 23 10884 1244
spec 11004 10885 11005
spec 11000 51 11006
subst 10981 10986 10983 10997 11007
subst 10981 10983 10973 10984 11008
refl 10977
law 11010
subst 10980 10976 10973 11009 11011
+ 10912 1
+ 339 10998
= 11013 11014
spec 11004 10894 11005
spec 11015 51 11016
subst 10972 10977 10974 11012 11017
subst 10972 10974 10953 10975 11018
refl 10968
law 11020
subst 10971 10967 10953 11019 11021
+ 10913 1
+ 339 11013
= 11023 11024
spec 11004 10895 11005
spec 11025 51 11026
subst 10952 10968 10954 11022 11027
subst 10952 10954 10944 10966 11028
refl 10948
law 11030
subst 10951 10947 10944 11029 11031
+ 10914 1
+ 5 11023
= 11033 11034
spec 22 10896 7458
spec 11035 51 11036
subst 10943 10948 10945 11032 11037
subst 10943 10945 10935 10946 11038
refl 10939
law 11040
subst 10942 10938 10935 11039 11041
+ 10915 1
+ 5 11033
= 11043 11044
spec 22 10897 7458
spec 11045 51 11046
subst 10934 10939 10936 11042 11047
subst 10934 10936 10926 10937 11048
refl 10930
law 11050
subst 10933 10929 10926 11049 11051
+ 10916 1
+ 5 11043
= 11053 11054
spec 22 10898 7458
spec 11055 51 11056
subst 10925 10930 10927 11052 11057
subst 10925 10927 10900 10928 11058
refl 10921
law 11060
subst 10924 10920 10900 11059 11061
+ 10917 1
+ 51 11053
= 11063 11064
spec 9524 10899 9525
spec 11065 51 11066
subst 10919 10921 10901 11062 11067
s 10900
= 1 10918
+ 10900 0
s 11071
+ 10917 0
s 11073
= 11074 193
add0 10900
law 11076
refl 11072
law 11078
subst 11075 11071 10900 11077 11079
addS 10900 0
law 11081
subst 10919 11072 11069 11080 11082
refl 10910
law 11084
subst 11070 10910 11069 11083 11085
= 10907 193
= 10906 1
+ 1 10884
+ 1 11089
+ 51 11090
* 216 11091
+ 5 339
+ 5 11093
+ 51 11094
* 7675 11095
= 11096 1
+ 1 10895
+ 11091 11098
+ 5 10912
+ 11095 11100
= 11101 1
+ 11090 11098
+ 51 11103
+ 11094 11100
+ 51 11105
= 11106 216
= 11105 1
+ 11089 11098
+ 1 11109
+ 11093 11100
+ 5 11111
= 11112 8
= 11111 1
+ 10884 11098
+ 1 11115
+ 339 11100
+ 5 11117
= 11118 8
+ 339 8
+ 5 10956
= 11120 11121
spec 10963 1 10964
spec 11122 10895 11123
refl 11116
law 11125
subst 11119 11115 10897 11124 11126
+ 11093 1
= 11128 11121
spec 22 10884 7458
spec 11129 11098 11130
subst 11114 11116 10898 11127 11131
refl 11110
law 11133
subst 11113 11109 10898 11132 11134
+ 11094 1
+ 5 11128
= 11136 11137
spec 22 11089 7458
spec 11138 11098 11139
subst 11108 11110 10899 11135 11140
refl 11104
law 11142
subst 11107 11103 10899 11141 11143
+ 11095 1
+ 51 11136
= 11145 11146
spec 9524 11090 9525
spec 11147 11098 11148
subst 11102 11104 10900 11144 11149
* 51 11091
* 1 11091
+ 11151 11152
* 51 11095
* 5 11095
+ 11154 11155
= 11156 1
+ 11091 11152
+ 11095 11155
= 11159 11145
= 11155 1
* 1 11090
+ 52 11162
* 5 11094
+ 7509 11164
= 11165 1
+ 1 11162
+ 5 11164
= 11168 8
= 11164 1
* 1 11089
+ 10884 11171
* 5 11093
+ 339 11173
= 11174 10956
* 5 8
+ 339 59
= 11176 11177
spec 73 1 7563
spec 11178 10884 11179
refl 11172
law 11181
subst 11175 11171 10894 11180 11182
spec 11178 11089 11179
subst 11170 11172 10895 11183 11184
refl 11167
law 11186
subst 11169 11162 10895 11185 11187
+ 1 11164
= 11165 11189
refl 11163
law 11191
subst 11190 52 1 7571 11192
subst 11166 11167 11098 11188 11193
spec 7578 11090 7579
subst 11161 11163 11098 11194 11195
refl 11158
law 11197
subst 11160 11152 11098 11196 11198
+ 1 11155
= 11156 11200
= 11154 1
* 51 11090
+ 9649 11203
* 51 11094
+ 9649 11205
= 11206 1
+ 51 11203
+ 51 11205
= 11209 216
= 11205 1
* 51 11089
+ 55 11212
* 51 11093
+ 7975 11214
= 11215 1
+ 1 11212
+ 5 11214
= 11218 8
= 11214 1
* 51 10884
+ 55 11221
* 51 339
+ 7975 11223
= 11224 1
+ 1 11221
+ 5 11223
= 11227 8
spec 56 10884 1244
refl 11226
law 11230
subst 11228 11221 10884 11229 11231
+ 1 11223
= 11224 11233
refl 11222
law 11235
subst 11234 55 1 8066 11236
subst 11225 11226 11089 11232 11237
spec 8941 1 8942
spec 8940 10884 11239
subst 11220 11222 11089 11238 11240
refl 11217
law 11242
subst 11219 11212 11089 11241 11243
+ 1 11214
= 11215 11245
refl 11213
law 11247
subst 11246 55 1 8066 11248
subst 11216 11217 11090 11244 11249
spec 8940 11089 11239
subst 11211 11213 11090 11250 11251
refl 11208
law 11253
subst 11210 11203 11090 11252 11254
+ 1 11205
= 11206 11256
refl 11204
law 11258
subst 11257 9649 51 9664 11259
subst 11207 11208 11091 11255 11260
spec 9671 11090 9672
subst 11202 11204 11091 11261 11262
refl 11153
law 11264
subst 11201 11151 11091 11263 11265
subst 11157 11158 11099 11199 11266
spec 7679 1 7680
spec 7678 11091 11268
subst 11097 11153 11099 11267 11269
subst 11097 11099 10900 11150 11270
* 216 10902
* 7675 10905
= 11273 7676
= 10905 1
* 216 216
* 7675 7675
= 11277 1
+ 216 11089
spec 9523 11089 10117
* 1 216
+ 9669 11281
* 51 7675
* 5 7675
+ 11283 11284
= 11285 1
+ 216 11281
+ 7675 11284
= 11288 9522
= 11284 1
+ 52 10884
+ 7509 339
+ 1 339
= 11292 11293
refl 11291
law 11295
subst 11294 52 1 7571 11296
spec 7578 1 7579
subst 11290 11291 11089 11297 11298
refl 11287
law 11300
subst 11289 11281 11089 11299 11301
+ 1 11284
= 11285 11303
= 11283 1
+ 9649 7975
= 11306 1
+ 51 55
+ 51 7975
= 11309 216
refl 11308
law 11311
subst 11310 55 1 8066 11312
+ 1 7975
= 11306 11314
refl 9670
law 11316
subst 11315 9649 51 9664 11317
subst 11307 11308 216 11313 11318
spec 9671 1 9672
subst 11305 9670 216 11319 11320
refl 11282
law 11322
subst 11304 9669 216 11321 11323
subst 11286 11287 11279 11302 11324
spec 7678 216 11268
subst 11278 11282 11279 11325 11326
subst 11278 11279 11091 11280 11327
* 216 193
* 7675 6
= 11330 7676
refl 11329
law 11332
subst 11331 193 216 10138 11333
* 1 6
= 10905 11335
refl 10902
law 11337
subst 11336 193 216 10138 11338
subst 11275 11329 11276 11334 11339
subst 11275 11276 11091 11328 11340
refl 11272
law 11342
subst 11274 10902 11091 11341 11343
* 1 10905
= 10906 11345
refl 10903
law 11347
subst 11346 193 216 10138 11348
subst 11088 11272 11092 11344 11349
subst 11088 11092 10900 11271 11350
refl 10904
law 11352
subst 11087 10903 10900 11351 11353
subst 10909 11069 10910 11086 11354
subst 10909 10910 10901 11068 11355
subst 10908 10904 10901 11356 11353
+ 51 216
+ 51 11089
* 11358 11359
+ 51 7675
+ 51 11093
* 11361 11362
= 11363 1
+ 1 11098
+ 51 11365
+ 11359 11366
+ 5 11100
+ 51 11368
+ 11362 11369
= 11370 1
+ 11089 11366
+ 51 11372
+ 11093 11369
+ 51 11374
= 11375 216
= 11374 1
+ 10884 11366
+ 1 11378
+ 339 11369
+ 5 11380
= 11381 8
= 11380 1
+ 10884 11365
+ 51 11384
+ 339 11368
+ 51 11386
= 11387 216
= 11386 1
spec 11122 11098 11123
subst 11389 11116 10898 11127 11390
refl 11385
law 11392
subst 11388 11384 10898 11391 11393
spec 10958 11365 10965
subst 11383 11385 10926 11394 11395
refl 11379
law 11397
subst 11382 11378 10926 11396 11398
spec 11129 11366 11130
subst 11377 11379 10927 11399 11400
subst 11377 10927 10900 10928 11401
refl 11373
law 11403
subst 11376 11372 10900 11402 11404
+ 11362 1
+ 51 11128
= 11406 11407
spec 9524 11089 9525
spec 11408 11366 11409
subst 11371 11373 10901 11405 11410
* 51 11359
* 216 11359
+ 11412 11413
* 51 11362
* 7675 11362
+ 11415 11416
= 11417 1
+ 11359 11413
+ 11362 11416
= 11420 11406
= 11416 1
+ 1 10894
+ 11359 11423
+ 5 10911
+ 11362 11425
= 11426 1
+ 11089 11423
+ 51 11428
+ 11093 11425
+ 51 11430
= 11431 216
= 11430 1
+ 10884 11423
+ 1 11434
+ 339 11425
+ 5 11436
= 11437 8
spec 11122 10894 11123
refl 11435
law 11440
subst 11438 11434 11098 11439 11441
spec 11129 11423 11130
subst 11433 11435 11365 11442 11443
refl 11429
law 11445
subst 11432 11428 11365 11444 11446
spec 11408 11423 11409
subst 11427 11429 11366 11447 11448
* 1 11359
+ 11412 11450
* 5 11362
+ 11415 11452
= 11453 1
+ 11359 11450
+ 11362 11452
= 11456 11406
= 11452 1
+ 52 11171
+ 7509 11173
= 11460 1
+ 1 11171
+ 5 11173
= 11463 8
refl 11462
law 11465
subst 11464 11171 10894 11180 11466
+ 1 11173
= 11460 11468
refl 11459
law 11470
subst 11469 52 1 7571 11471
subst 11461 11462 11423 11467 11472
spec 7578 11089 7579
subst 11458 11459 11423 11473 11474
refl 11455
law 11476
subst 11457 11450 11423 11475 11477
+ 1 11452
= 11453 11479
= 11415 1
+ 9649 11212
+ 9649 11214
= 11483 1
+ 51 11212
+ 51 11214
= 11486 216
refl 11485
law 11488
subst 11487 11212 11089 11241 11489
= 11483 11245
refl 11482
law 11492
subst 11491 9649 51 9664 11493
subst 11484 11485 11359 11490 11494
spec 9671 11089 9672
subst 11481 11482 11359 11495 11496
refl 11451
law 11498
subst 11480 11412 11359 11497 11499
subst 11454 11455 11424 11478 11500
spec 7678 11359 11268
subst 11422 11451 11424 11501 11502
subst 11422 11424 11366 11449 11503
refl 11419
law 11505
subst 11421 11413 11366 11504 11506
+ 1 11416
= 11417 11508
refl 11414
law 11510
subst 11509 11412 11359 11497 11511
subst 11418 11419 11367 11507 11512
* 11361 1
+ 55 7676
= 11514 11515
spec 7679 216 7680
spec 11516 11359 11517
subst 11364 11414 11367 11513 11518
subst 11364 11367 10901 11411 11519
* 193 1
s 11521
* 11358 11522
* 11361 10891
= 11524 11514
= 10891 1
+ 11089 51
+ 11093 51
= 11528 1
+ 51 10884
+ 1 11530
spec 8973 10884 8975
+ 10884 51
+ 1 11533
+ 339 51
+ 5 11535
= 11536 8
= 10956 11293
spec 15 10884 1244
spec 11538 51 11539
refl 11534
law 11541
subst 11537 11533 11530 11540 11542
spec 11129 51 11130
subst 11529 11534 11531 11543 11544
subst 11529 11531 11359 11532 11545
s 11089
= 1 11528
+ 11089 0
s 11549
+ 11093 0
s 11551
= 11552 193
add0 11089
law 11554
refl 11550
law 11556
subst 11553 11549 11089 11555 11557
addS 11089 0
law 11559
subst 11529 11550 11547 11558 11560
refl 11527
law 11562
subst 11548 11527 11547 11561 11563
= 10891 193
= 10890 1
* 216 1
* 7675 5
= 11568 1
+ 55 10884
+ 7975 339
= 11571 11293
refl 11570
law 11573
subst 11572 55 1 8066 11574
spec 7678 1 11268
subst 11569 11570 11089 11575 11576
= 10890 64
refl 11521
law 11579
subst 11578 193 216 10138 11580
subst 11566 11567 11089 11577 11581
refl 11522
law 11583
subst 11565 11521 11089 11582 11584
subst 11526 11547 11527 11564 11585
subst 11526 11527 11359 11546 11586
refl 11523
law 11588
subst 11525 11522 11359 11587 11589
* 1 10891
= 10892 11591
s 193
= 10889 1
+ 216 51
+ 7675 51
= 11596 1
+ 51 3485
+ 51 10089
= 11599 216
refl 11598
law 11601
subst 11600 3485 216 10122 11602
spec 9523 51 10117
subst 11597 11598 11358 11603 11604
s 216
= 1 11596
+ 216 0
s 11608
+ 7675 0
s 11610
= 11611 193
add0 216
law 11613
refl 11609
law 11615
subst 11612 11608 216 11614 11616
addS 216 0
law 11618
subst 11597 11609 11606 11617 11619
refl 11595
law 11621
subst 11607 11595 11606 11620 11622
= 10889 193
refl 11593
law 11625
subst 11624 193 216 10138 11626
subst 11594 11606 11595 11623 11627
subst 11594 11595 11358 11605 11628
* 11593 11522
refl 11630
law 11631
subst 11592 11593 11358 11629 11632
subst 10893 11523 11360 11590 11633
subst 10893 11360 10901 11520 11634
subst 10893 10901 10904 11357 11635
subst 10887 193 5 10888 11636
mp 10880 10881 11637
intro 11638
mp 10877 1244 11639
intro 11640
gen 11641
mp 196 10870 11642
intro 11643
dne 11644
intro 11645
gen 11646
mp 347 10868 11647
intro 11648
spec 198 1 1244
spec 4297 1 4298
mp 229 11651 1244
subst 3448 1 0 1244 3479
mp 4295 11652 11653
intro 11654
mp 192 11650 11655
intro 11656
gen 11657
mp 338 11649 11658
intro 11659
imp 316 89
all 11661
= 6087 17
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 616 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
* 193 5
spec 300 11673 1244
spec 11672 17 11674
imp 624 89
all 11676
imp 11677 89
spec 11676 1 1244
imp 6094 624
* 381 1
+ 11681 5
= 11682 512
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 5101 11687
imp 11688 89
imp 11689 5474
all 11690
= 309 519
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 307 11696
imp 11697 89
= 519 318
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 307 11703
imp 11704 89
imp 11698 11705
all 11706
all 11707
spec 329 112 1244
spec 11708 17 11709
spec 11691 5 11710
spec 11680 1 11711
mp 316 11712 1244
mp 325 11679 11713
intro 11714
mp 11678 1244 11715
intro 11716
gen 11717
mp 11662 11675 11718
intro 11719
dne 11720
gen 11721
gen 11722
gen 11723
mp 336 11660 11724
intro 11725
mp 315 1244 6233
intro 11727
dne 11728
mp 307 1244 11729
mp 313 1244 1244
intro 11731
intro 11732
mp 315 1244 11733
intro 11734
dne 11735
spec 464 1 1244
= 364 1
= 1 6246
subst 11739 309 127 1244 6257
subst 11738 309 318 6258 11740
mp 319 11737 11741
intro 11742
mp 466 1244 11743
intro 11744
gen 11745
mp 312 11736 11746
intro 11747
dne 11748
mp 322 11730 11749
intro 11750
intro 11751
gen 11752
gen 11753
gen 11754
gen 11755
mp 330 11726 11756
intro 11757
= 289 168
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 287 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 299 11768
all 11769
= 7 168
imp 11771 89
all 11772
imp 11773 89
+ 10871 5
= 11775 0
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11774 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
ind 299
+ 58 0
= 11787 0
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 220 11792
imp 11793 89
spec 11783 0 1244
mp 220 1244 10054
* 193 0
+ 11797 0
= 11798 0
spec 11789 0 1244
* 6 0
+ 11801 0
= 11802 1
mul0 193
law 11804
add0 11797
law 11806
subst 11803 11797 0 11805 11807
mp 11799 11800 11808
intro 11809
mp 11791 11796 11810
intro 11811
mp 11794 11795 11812
intro 11813
mp 11785 11786 11814
+ 571 5
= 11816 283
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 9138 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
mp 293 1244 1244
intro 11827
intro 11828
mp 295 1244 11829
intro 11830
dne 11831
+ 6296 5
= 11833 561
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 9233 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
= 6 283
imp 11844 89
+ 4319 1
= 11846 561
imp 11847 89
all 11848
imp 11849 89
+ 571 168
= 11851 283
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
imp 11850 11856
imp 11857 89
spec 11841 6 1244
imp 10088 89
= 4065 5
imp 11861 89
all 11862
imp 11863 89
imp 11860 11864
imp 5499 11865
spec 210 6 1244
spec 11866 283 11867
mp 5442 11868 1244
mp 11845 11869 1244
mp 11850 1244 11870
+ 288 6
= 11872 168
spec 11853 1 1244
+ 568 168
= 11875 1
s 289
s 6280
= 11878 193
refl 11877
law 11880
subst 11879 289 17 1244 11881
addS 288 5
law 11883
subst 11876 11877 168 11882 11884
mp 11873 11874 11885
intro 11886
mp 11855 11871 11887
intro 11888
mp 11858 11859 11889
intro 11890
mp 11843 1244 11891
intro 11892
+ 571 0
= 11894 283
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 7040 11899
imp 11900 89
spec 11841 0 1244
spec 220 112 1244
mp 7040 1244 11903
* 283 193
+ 11905 0
= 11906 168
spec 11896 193 1244
+ 6722 0
= 11909 1
+ 288 283
= 6566 1
+ 64 1
+ 64 168
= 11913 11914
= 1 561
= 1 168
refl 6
law 11918
subst 11917 6 283 1244 11919
subst 11916 283 6 11920 4027
+ 58 6
refl 11922
law 11923
subst 11915 6 283 11921 11924
subst 11912 11872 168 11885 11925
mulS 283 1
law 11927
add0 11905
law 11929
subst 11910 11905 11911 11928 11930
subst 11910 11911 168 11926 11931
mp 11907 11908 11932
intro 11933
mp 11898 11904 11934
intro 11935
mp 11901 11902 11936
intro 11937
mp 11843 1244 11938
intro 11939
mp 11845 11893 11940
intro 11941
dne 11942
mp 11843 1244 11943
intro 11944
gen 11945
mp 292 11832 11946
intro 11947
dne 11948
intro 11949
mp 295 1244 6455
intro 11951
dne 11952
mp 287 11950 11953
mp 11826 1244 11954
intro 11955
gen 11956
mp 298 1244 11957
intro 11958
dne 11959
intro 11960
gen 11961
mp 11770 11815 11962
gen 11963
mp 301 11758 11964
intro 11965
= 8 283
imp 11967 89
all 11968
imp 11969 89
imp 11970 268
imp 229 11971
all 11972
imp 11973 272
imp 11974 89
imp 11975 89
imp 229 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 280 11981
all 11982
= 8 0
imp 11984 89
all 11985
imp 11986 89
imp 11987 268
imp 229 11988
all 11989
imp 11990 200
imp 11991 89
imp 11992 89
imp 229 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
ind 280
= 59 168
imp 12000 89
all 12001
imp 12002 89
imp 11987 12003
imp 229 12004
all 12005
imp 102 89
imp 12006 12007
imp 12008 89
imp 12009 89
imp 220 12010
imp 12011 89
spec 11996 193 1244
= 216 0
imp 12014 89
all 12015
imp 12016 89
spec 181 0 1244
spec 4318 1 4320
spec 4317 0 12019
mp 229 12020 1244
mp 11987 12021 1244
mp 12017 12018 12022
intro 12023
dne 12024
intro 12025
intro 12026
gen 12027
mp 12006 1244 12028
mp 102 12029 6069
intro 12030
mp 12009 11796 12031
intro 12032
mp 12012 12013 12033
intro 12034
mp 11998 11999 12035
= 8 561
imp 12037 89
all 12038
imp 12039 89
imp 12040 268
imp 229 12041
all 12042
imp 635 89
imp 12043 12044
imp 12045 89
imp 12046 89
imp 229 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
* 5 168
= 216 12053
imp 12054 89
all 12055
imp 12056 89
* 17 283
= 59 12058
imp 12059 89
all 12060
imp 12061 89
imp 11970 12062
imp 229 12063
all 12064
= 113 12053
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12065 12070
imp 12071 89
imp 12072 89
imp 12057 12073
imp 12074 89
spec 12050 11335 1244
= 216 168
imp 12077 89
all 12078
imp 12079 89
spec 236 1 1244
spec 235 6 12081
mp 229 12082 1244
spec 220 5 1244
mp 12080 12083 12084
mp 12057 1244 12085
imp 11917 89
= 70 112
imp 12088 89
all 12089
imp 12090 89
= 70 148
imp 12092 89
all 12093
imp 12094 89
imp 12091 12095
spec 249 1 1244
spec 248 5 12097
spec 12096 168 12098
imp 363 416
imp 229 12100
spec 12101 1 1244
mp 229 12102 1244
spec 251 17 9352
spec 209 168 6824
mp 11970 12105 1244
mp 12087 12106 1244
mp 287 12104 12107
mp 264 12103 12108
mp 268 12099 12109
mp 12062 1244 12110
intro 12111
= 64 12053
spec 12060 5 1244
= 9477 12058
subst 3448 1 168 1244 3479
* 1 283
= 288 12117
spec 66 168 1244
spec 12118 5 12119
subst 12115 168 1 12116 12120
mp 12113 12114 12121
intro 12122
mp 12062 1244 12123
intro 12124
mp 12087 12112 12125
intro 12126
dne 12127
intro 12128
intro 12129
gen 12130
mp 12065 1244 12131
= 8 12053
imp 12133 89
all 12134
imp 12135 89
spec 4651 1 4652
spec 6987 11335 12137
mp 121 12138 1244
spec 259 1 1244
spec 258 6 12140
mp 12080 12141 12084
mp 12136 12139 12142
mp 12069 12132 12143
intro 12144
mp 12072 12086 12145
intro 12146
mp 12075 12076 12147
intro 12148
intro 12149
mp 121 1244 1244
intro 12151
intro 12152
mp 273 1244 12153
intro 12154
dne 12155
mp 121 12150 12156
intro 12157
mp 271 1244 1244
intro 12159
intro 12160
mp 273 1244 12161
intro 12162
dne 12163
mp 271 12158 12164
intro 12165
mp 274 1244 1244
intro 12167
intro 12168
mp 276 1244 12169
intro 12170
dne 12171
mp 274 12166 12172
intro 12173
mp 276 1244 5403
intro 12175
dne 12176
mp 229 12174 12177
intro 12178
mp 277 12179 1244
mp 12052 1244 12180
intro 12181
gen 12182
mp 279 1244 12183
intro 12184
dne 12185
intro 12186
gen 12187
mp 11983 12036 12188
gen 12189
mp 282 11966 12190
intro 12191
+ 7512 1
= 12193 69
imp 12194 89
all 12195
imp 12196 89
= 25 7512
imp 12198 89
all 12199
imp 12200 89
= 113 8346
imp 12202 89
all 12203
imp 12204 89
+ 8346 1
= 12206 5
imp 12207 89
all 12208
imp 12209 89
imp 12210 121
imp 12205 12211
spec 6988 7509 6989
spec 12212 59 12213
= 5 7509
spec 6831 7509 6832
= 1 7512
refl 7509
law 12218
subst 12217 7509 5 7535 12219
mp 12215 12216 12220
mp 12201 12214 12221
= 12206 148
imp 12223 89
all 12224
imp 12225 89
imp 229 12226
imp 9164 12227
= 147 8357
imp 12229 89
all 12230
imp 12231 89
imp 108 12232
imp 7032 12233
all 12234
= 1149 112
imp 12236 89
all 12237
imp 12238 89
* 364 17
+ 12240 1
= 12241 148
imp 12242 89
all 12243
imp 12244 89
imp 108 12245
imp 12239 12246
all 12247
all 12248
spec 157 5 1244
spec 12249 5 12250
spec 12235 51 12251
spec 12228 1 12252
mp 5434 12253 5436
mp 229 12254 1244
mp 12197 12222 12255
intro 12256
gen 12257
gen 12258
mp 260 12192 12259
intro 12260
+ 10091 1
= 12262 10089
imp 12263 89
all 12264
imp 12265 89
= 8226 18
imp 12267 89
all 12268
imp 12269 89
imp 12270 6985
all 12271
spec 166 5 1244
spec 12272 1 12273
spec 164 51 12274
= 169 10089
imp 12276 89
all 12277
imp 12278 89
= 12262 168
imp 12280 89
all 12281
imp 12282 89
+ 3572 1
= 12284 283
imp 12285 89
all 12286
imp 12287 89
= 12284 5
imp 12289 89
all 12290
imp 12291 89
imp 5499 12292
imp 12288 12293
+ 3577 1
= 12295 17
imp 12296 89
all 12297
imp 12298 89
= 12295 5
imp 12300 89
all 12301
imp 12302 89
imp 108 12303
imp 12299 12304
all 12305
spec 125 10089 1244
spec 12306 6 12307
spec 12294 3485 12308
= 10089 6
imp 10093 12292
spec 110 10089 1244
spec 12311 6 12312
subst 11917 6 7675 10110 11919
subst 10093 7675 6 12314 10090
mp 12310 12313 12315
mp 12283 12309 12316
= 7 10089
imp 12318 89
all 12319
imp 12320 89
= 665 168
imp 12322 89
all 12323
imp 12324 89
imp 186 5499
imp 12325 12326
spec 5508 193 5509
spec 12327 3485 12328
mp 173 12329 1244
= 193 3485
imp 10120 186
spec 110 193 1244
spec 12332 3485 12333
subst 10123 3485 216 10122 10136
subst 10120 216 3485 12335 10138
mp 12331 12334 12336
mp 12321 12330 12337
mp 12279 12317 12338
mp 12266 12275 12339
intro 12340
gen 12341
gen 12342
mp 253 12261 12343
intro 12344
= 8009 348
imp 12346 89
all 12347
imp 12348 89
* 112 64
= 12350 69
spec 12347 64 1244
* 127 8159
= 12353 1
* 238 5
* 8357 17
= 12356 9477
refl 12355
law 12358
subst 12357 238 17 1244 12359
= 1 12356
spec 8845 1 8846
spec 8392 5 12362
subst 12361 12355 12350 12363 12359
subst 12354 12355 69 12360 12364
mp 12351 12352 12365
intro 12366
mp 12349 1244 12367
intro 12368
gen 12369
mp 241 1244 12370
intro 12371
dne 12372
intro 12373
gen 12374
gen 12375
gen 12376
mp 250 12345 12377
intro 12378
+ 9649 1
= 12380 69
imp 12381 89
all 12382
imp 12383 89
= 216 9649
imp 12385 89
all 12386
imp 12387 89
= 12380 5
imp 12389 89
all 12390
imp 12391 89
imp 12392 229
imp 12388 12393
spec 4318 9649 4320
spec 12394 59 12395
= 51 9649
= 51 1
imp 12398 229
spec 110 51 1244
spec 12399 9649 12400
= 1 9649
refl 9649
law 12403
subst 12402 9649 51 9664 12404
mp 12397 12401 12405
mp 12388 12396 12406
= 12380 148
imp 12408 89
all 12409
imp 12410 89
imp 229 12411
imp 493 12412
= 7052 8357
imp 12414 89
all 12415
imp 12416 89
imp 108 12417
imp 359 12418
all 12419
spec 7067 5 7068
spec 12420 51 12421
spec 12413 1 12422
mp 225 12423 1244
mp 229 12424 1244
mp 12384 12407 12425
intro 12426
intro 12427
gen 12428
gen 12429
mp 237 12379 12430
intro 12431
spec 4327 1 4328
mp 97 12433 9120
gen 12434
mp 221 12432 12435
intro 12436
spec 5508 1 5509
spec 9114 5 12438
spec 5851 1 5852
mp 108 12440 1244
mp 187 12441 1244
mp 186 12439 12442
mp 204 12443 1244
mp 5490 5491 12444
intro 12445
dne 12446
intro 12447
intro 12448
gen 12449
gen 12450
mp 215 12437 12451
intro 12452
mp 192 11650 1244
= 562 112
imp 12455 89
all 12456
imp 12457 89
spec 12456 1 1244
+ 561 5
= 12460 1
= 1 133
refl 135
law 12463
subst 12462 135 17 1244 12464
subst 7328 17 135 12465 7335
= 12460 128
+ 51 5243
+ 112 193
+ 127 6
= 1 12470
= 12470 1
+ 112 216
+ 127 7675
= 12474 1
+ 51 113
+ 51 5038
= 12477 216
spec 3574 1 3575
refl 12476
law 12480
subst 12478 113 5243 12479 12481
+ 127 216
+ 51 128
= 12483 12484
spec 7917 51 7918
spec 12485 1 12486
subst 12475 12476 12468 12482 12487
= 12470 128
refl 12469
law 12490
subst 12489 193 216 10138 12491
subst 12472 12473 12468 12488 12492
subst 12471 12469 12468 12493 12491
+ 3521 1
+ 3523 5
= 12496 1
+ 3523 1
= 12498 12484
spec 9524 112 9525
spec 12499 1 12500
subst 12497 12476 12468 12482 12501
= 12460 13
refl 665
law 12504
subst 12503 283 3521 3596 12505
subst 12461 12495 12468 12502 12506
subst 12461 12468 12469 12494 12507
subst 12467 193 5 10888 12508
subst 12461 135 17 12466 12509
mp 874 12459 12510
intro 12511
mp 12458 1244 12512
intro 12513
gen 12514
mp 196 12454 12515
intro 12516
dne 12517
mp 877 1244 12518
intro 12519
= 112 113
= 1 3580
refl 10096
law 12523
subst 12522 10096 17 10509 12524
subst 12521 0 1 11653 12525
subst 2459 25 5 1244 12526
mp 37 1244 12527
intro 12528
dne 12529
mp 877 1244 12530
intro 12531
mp 192 12520 12532
intro 12533
dne 12534
mp 877 1244 12535
intro 12536
gen 12537
mp 107 1244 12538
intro 12539
dne 12540
intro 12541
intro 12542
gen 12543
gen 12544
mp 211 12453 12545
intro 12546
imp 186 89
= 8 168
imp 12549 89
all 12550
imp 12551 89
imp 12548 12552
all 12553
imp 206 12554
all 12555
imp 97 89
imp 12557 11987
all 12558
ind 206
mp 97 1244 9120
intro 12561
dne 12562
intro 12563
gen 12564
mp 12559 12560 12565
= 25 283
imp 12567 89
all 12568
imp 12569 89
spec 175 1 1244
spec 174 17 12571
imp 12044 363
spec 12573 1 1244
= 562 6
imp 12575 89
all 12576
imp 12577 89
imp 635 12578
spec 175 17 1244
spec 12579 1 12580
mp 121 12581 1244
subst 4642 193 5 10888 12582
mp 877 1244 12583
intro 12584
mp 272 12574 12585
mp 264 12572 12586
subst 12040 193 5 10888 12587
mp 12570 1244 12588
intro 12589
gen 12590
mp 196 12454 12591
intro 12592
dne 12593
mp 12552 1244 12594
intro 12595
spec 97 6 1244
subst 11970 0 1 11653 12597
mp 12552 1244 12598
intro 12599
mp 192 12596 12600
intro 12601
dne 12602
intro 12603
gen 12604
intro 12605
gen 12606
mp 12556 12566 12607
mp 207 12547 12608
intro 12609
= 193 0
imp 12611 89
= 6 193
imp 12613 89
all 12614
imp 12615 89
imp 12612 12616
imp 198 12617
all 12618
= 0 0
imp 12620 89
= 0 193
imp 12622 89
all 12623
imp 12624 89
imp 12621 12625
ind 198
refl 0
law 12628
mp 12620 1244 12629
intro 12630
dne 12631
intro 12632
mp 12626 12627 12633
= 193 193
spec 12614 1 1244
refl 193
law 12637
mp 12635 12636 12638
intro 12639
intro 12640
intro 12641
gen 12642
mp 12619 12634 12643
mp 199 12610 12644
intro 12645
mp 186 12439 1244
spec 110 1 1244
spec 109 5 12648
subst 2470 5 1 1244 3443
mp 3448 12649 12650
mp 204 12647 12651
mp 5490 5491 12652
intro 12653
intro 12654
gen 12655
gen 12656
mp 190 12646 12657
intro 12658
nz 1
law 12660
+ 5 193
= 12662 10094
+ 1 6
= 12664 4681
= 6 0
imp 12665 12666
+ 1 168
= 12668 13
= 168 5
imp 12669 12670
all 12671
spec 46 193 1244
spec 12672 0 12673
spec 12667 5 12674
+ 17 6
= 12676 1
= 1 10096
refl 10094
law 12679
subst 12678 10094 5 10100 12680
subst 10072 5 10094 12681 1244
+ 17 7675
= 12683 1
+ 17 216
= 12685 10082
spec 7760 51 7761
spec 12686 1 12687
subst 12684 8972 10069 10080 12688
= 12676 25
refl 12662
law 12691
subst 12690 193 216 10138 12692
subst 12677 8971 10069 12689 12693
subst 12677 10069 7 10115 12694
subst 12677 7 10094 12682 12695
mp 12663 12675 12696
mp 12611 12661 12697
mp 89 1244 12698
intro 12699
gen 12700
mp 179 1244 12701
intro 12702
dne 12703
intro 12704
gen 12705
mp 182 12659 12706
intro 12707
spec 12323 1 1244
+ 283 5
= 12710 193
= 1 135
refl 25
law 12713
subst 12712 25 5 1244 12714
subst 2470 5 25 12715 3443
= 12710 1
+ 51 42
s 25
s 135
= 1 12720
= 12720 1
+ 42 51
+ 5 112
+ 12724 51
= 12725 1
+ 1 10073
spec 8973 17 8975
+ 1 10091
+ 5 3572
= 12730 8
refl 12729
law 12732
subst 12731 10091 10073 10504 12733
+ 12724 1
= 12735 7758
spec 22 17 7458
spec 12736 51 12737
subst 12726 12729 12727 12734 12738
subst 12726 12727 12718 12728 12739
s 42
= 1 12725
+ 42 0
s 12743
+ 12724 0
s 12745
= 12746 193
add0 42
law 12748
refl 12744
law 12750
subst 12747 12743 42 12749 12751
addS 42 0
law 12753
subst 12726 12744 12741 12752 12754
refl 12723
law 12756
subst 12742 12723 12741 12755 12757
= 12720 193
spec 5244 1 5245
refl 12719
law 12761
subst 12759 25 42 12760 12762
subst 12722 12741 12723 12758 12763
subst 12722 12723 12718 12740 12764
subst 12721 12719 12718 12765 12762
+ 3521 5
= 12767 1
+ 51 135
= 12769 216
refl 10082
law 12771
subst 12770 25 42 12760 12772
= 12495 12476
spec 9524 17 9525
spec 12774 1 12775
subst 12768 10082 12718 12773 12776
= 12710 13
refl 169
law 12779
subst 12778 168 10073 10519 12780
subst 12717 10081 12718 12777 12781
subst 12717 12718 12719 12766 12782
subst 12711 25 5 12716 12783
mp 170 12709 12784
intro 12785
mp 12325 1244 12786
intro 12787
gen 12788
mp 107 1244 12789
intro 12790
dne 12791
intro 12792
gen 12793
gen 12794
mp 176 12708 12795
intro 12796
spec 130 1 1244
+ 113 5
= 12799 18
= 8226 113
= 5038 112
imp 12801 12802
= 4889 8
= 4888 5
imp 12804 12805
all 12806
spec 40 113 1244
spec 12807 17 12808
spec 12803 5 12809
+ 5038 17
= 12811 1
+ 1 12724
+ 133 5
= 1 12814
= 12814 1
+ 17 127
+ 12817 5
= 12818 1
+ 5 5243
spec 32 112 7776
+ 17 5038
= 12822 25
refl 7758
law 12824
subst 12823 113 5243 12479 12825
+ 12817 1
+ 17 128
= 12827 12828
spec 7415 112 7416
spec 12829 1 12830
subst 12819 7758 12820 12826 12831
subst 12819 12820 12813 12821 12832
= 12814 13
spec 3574 5 3575
refl 159
law 12836
subst 12834 135 12724 12835 12837
subst 12816 12735 12813 12833 12838
subst 12815 159 12813 12839 12837
+ 5243 5
+ 5 127
+ 12842 17
= 12843 1
+ 1 135
+ 5 133
= 12846 8
refl 12845
law 12848
subst 12847 135 12724 12835 12849
+ 12842 1
= 12851 7926
spec 22 112 7458
spec 12852 5 12853
subst 12844 12845 12813 12850 12854
= 12811 42
refl 12799
law 12857
subst 12856 113 5243 12479 12858
subst 12812 12841 12813 12855 12859
subst 12812 12813 159 12840 12860
subst 12812 159 18 1244 12861
mp 12800 12810 12862
mp 114 12798 12863
intro 12864
mp 132 1244 12865
intro 12866
gen 12867
mp 162 1244 12868
intro 12869
dne 12870
intro 12871
gen 12872
gen 12873
gen 12874
mp 167 12797 12875
intro 12876
+ 2460 1
= 12878 146
imp 12879 89
all 12880
imp 12881 89
+ 832 1
= 12883 2460
imp 12884 89
all 12885
imp 12886 89
+ 8135 8009
+ 2460 12888
= 12889 146
spec 12885 12888 1244
+ 8160 64
+ 832 12892
= 12893 8630
= 1 7297
refl 475
law 12896
subst 12895 475 127 1244 12897
subst 6248 127 475 12898 6250
* 7297 5
+ 8160 12900
+ 832 12901
* 7297 1
= 12902 12903
= 1 5038
refl 113
law 12906
subst 12905 113 17 1244 12907
subst 7328 17 113 12908 7335
= 12902 1
+ 8135 3490
+ 3542 12911
+ 64 12912
* 475 113
* 7297 5038
= 1 12915
= 12915 1
+ 5 364
* 12918 5243
+ 17 512
* 12920 12842
= 12921 1
+ 64 8135
+ 3542 3490
+ 12923 12924
+ 8159 8160
+ 7358 3501
+ 12926 12927
= 12928 1
+ 8135 12924
+ 64 12930
+ 8160 12927
+ 8159 12932
= 12933 8177
+ 8160 7385
+ 7358 9509
= 12935 12936
spec 10563 3542 10564
spec 12937 3490 12938
refl 12931
law 12940
subst 12934 12930 12912 12939 12941
+ 12926 1
+ 8159 9509
= 12943 12944
spec 8293 8135 8294
spec 12945 12924 12946
subst 12929 12931 12913 12942 12947
* 5 5243
* 364 5243
+ 12949 12950
* 17 12842
* 512 12842
+ 12952 12953
= 12954 1
+ 12923 12950
+ 12926 12953
= 12957 12943
= 12953 1
+ 3541 2460
+ 3560 832
= 12961 1
+ 3542 2460
+ 7358 832
= 12964 7385
refl 12963
law 12966
subst 12965 2460 3490 3609 12967
+ 1 832
= 12961 12969
refl 12960
law 12971
subst 12970 3541 3542 7991 12972
subst 12962 12963 12924 12968 12973
* 519 8
* 519 5
+ 12976 4701
= 12975 12977
all 12978
spec 74 364 1244
spec 12979 1 12980
spec 3563 112 12981
subst 12959 12960 12924 12974 12982
refl 12956
law 12984
subst 12958 12950 12924 12983 12985
+ 1 12953
= 12954 12987
= 12952 1
+ 59 8135
+ 69 8160
= 12991 10383
refl 12990
law 12993
subst 12992 59 64 9569 12994
spec 7526 1 7527
spec 72 112 12996
subst 12989 12990 12923 12995 12997
refl 12951
law 12999
subst 12988 12949 12923 12998 13000
subst 12955 12956 12925 12986 13001
* 12920 1
+ 70 3561
= 13003 13004
* 135 1
+ 238 59
= 13006 13007
all 13008
spec 80 5 1244
spec 13009 364 13010
spec 13005 5243 13011
subst 12922 12951 12925 13002 13012
subst 12922 12925 12913 12948 13013
* 12918 113
* 12920 5038
= 13016 13003
refl 13015
law 13018
subst 13017 113 5243 12479 13019
* 1 5038
= 12915 13021
spec 7620 5 7621
refl 12914
law 13024
subst 13022 475 12918 13023 13025
subst 12917 13015 12919 13020 13026
subst 12917 12919 12913 13014 13027
subst 12916 12914 12913 13028 13025
+ 3542 8135
+ 64 13030
+ 3490 13031
+ 7358 8160
+ 8159 13033
+ 3501 13034
= 13035 1
+ 3490 13030
+ 64 13037
+ 3501 13033
+ 8159 13039
= 13040 8177
= 13039 1
+ 3490 8135
+ 3542 13043
+ 3501 8160
+ 7358 13045
= 13046 7385
+ 1 3501
= 3505 13048
spec 15 3490 1244
spec 13049 8135 13050
refl 13044
law 13052
subst 13047 13043 12911 13051 13053
+ 3501 7385
+ 7358 3505
= 13055 13056
spec 3513 3542 3514
spec 13057 8135 13058
subst 13042 13044 12912 13054 13059
refl 13038
law 13061
subst 13041 13037 12912 13060 13062
+ 3501 8177
+ 8159 3505
= 13064 13065
spec 3513 64 3514
spec 13066 13030 13067
subst 13036 13038 12913 13063 13068
* 475 1
+ 8135 13070
+ 3490 13071
+ 3501 12901
= 13073 3505
= 12901 1
+ 64 3542
+ 8135 13076
+ 8159 7358
+ 8160 13078
= 13079 1
+ 8135 3542
+ 64 13081
+ 8160 7358
+ 8159 13083
= 13084 8177
spec 10384 3542 10385
refl 13082
law 13087
subst 13085 13081 13030 13086 13088
+ 8160 8177
= 13090 12944
spec 10563 64 10564
spec 13091 3542 13092
subst 13080 13082 13031 13089 13093
= 12901 9509
= 12900 1
* 12918 1
* 12920 5
= 13098 1
+ 59 3541
+ 69 3560
= 13101 1
+ 64 3541
+ 8159 3560
= 13104 8177
refl 13103
law 13106
subst 13105 3541 3542 7991 13107
= 13101 7995
refl 13100
law 13110
subst 13109 59 64 9569 13111
subst 13102 13103 13076 13108 13112
spec 13005 1 13011
subst 13099 13100 13076 13113 13114
= 12900 64
refl 13070
law 13117
subst 13116 475 12918 13023 13118
subst 13096 13097 13076 13115 13119
refl 13071
law 13121
subst 13095 13070 13076 13120 13122
subst 13075 13077 13031 13094 13123
refl 13072
law 13125
subst 13074 13071 13031 13124 13126
+ 1 12901
= 12902 13128
+ 2460 13071
refl 13130
law 13131
subst 13129 2460 3490 3609 13132
subst 12910 13072 13032 13127 13133
subst 12910 13032 12913 13069 13134
subst 12910 12913 12914 13029 13135
subst 12904 113 17 12909 13136
subst 12894 475 127 12899 13137
mp 12890 12891 13138
intro 13139
mp 12887 1244 13140
intro 13141
gen 13142
mp 116 1244 13143
intro 13144
dne 13145
mp 12882 1244 13146
intro 13147
gen 13148
mp 131 1244 13149
intro 13150
dne 13151
intro 13152
intro 13153
gen 13154
gen 13155
gen 13156
gen 13157
mp 158 12877 13158
intro 13159
+ 364 112
+ 13161 1
= 13162 133
imp 13163 89
all 13164
imp 13165 89
+ 512 127
+ 13167 1
= 13168 13161
imp 13169 89
all 13170
imp 13171 89
+ 13161 8
= 13173 133
spec 13170 8 1244
+ 13167 18
= 13176 5243
+ 7297 1
= 13176 13178
= 13176 1
+ 112 364
+ 5 13181
+ 1 13182
+ 475 113
+ 7297 5038
= 1 13185
= 13185 1
+ 12918 5243
+ 12920 12842
= 13189 1
+ 1 13181
+ 5 13191
spec 32 13181 7776
+ 364 5243
+ 5 13194
+ 512 12842
+ 17 13196
= 13197 25
= 13196 1
+ 1 13161
+ 5 13167
= 13201 8
spec 7620 112 7621
refl 13200
law 13204
subst 13202 13161 13181 13203 13205
+ 512 8
+ 5 1411
= 13207 13208
+ 519 8
+ 5 1480
= 13210 13211
all 13212
spec 34 364 1244
spec 13213 1 13214
spec 13209 112 13215
subst 13199 13200 13191 13206 13216
refl 13195
law 13218
subst 13198 13194 13191 13217 13219
+ 12920 1
+ 17 1411
= 13221 13222
spec 7415 364 7416
spec 13223 5243 13224
subst 13190 13195 13192 13220 13225
subst 13190 13192 13183 13193 13226
+ 12918 113
+ 12920 5038
= 13229 13221
refl 13228
law 13231
subst 13230 113 5243 12479 13232
+ 1 5038
= 13185 13234
refl 13184
law 13236
subst 13235 475 12918 13023 13237
subst 13187 13228 13188 13233 13238
subst 13187 13188 13183 13227 13239
subst 13186 13184 13183 13240 13237
+ 13181 13
+ 127 512
+ 13243 7467
= 13244 1
+ 1 12918
+ 112 13246
+ 5 12920
+ 127 13248
= 13249 1
+ 112 12918
+ 1 13251
+ 127 12920
+ 5 13253
= 13254 8
+ 127 25
= 13256 12828
spec 7917 5 7918
spec 13257 364 13258
refl 13252
law 13260
subst 13255 13251 13182 13259 13261
spec 7927 12918 7928
subst 13250 13252 13183 13262 13263
+ 364 13
+ 112 13265
+ 512 7467
+ 127 13267
= 13268 128
= 13267 1
+ 1 475
+ 5 7297
= 13272 8
refl 13271
law 13274
subst 13273 475 12918 13023 13275
spec 13209 5 13215
subst 13270 13271 13246 13276 13277
refl 13266
law 13279
subst 13269 13265 13246 13278 13280
+ 13243 1
+ 127 1411
= 13282 13283
+ 475 1
= 13285 7914
all 13286
spec 23 112 1244
spec 13287 364 13288
spec 13284 13 13289
subst 13245 13266 13247 13281 13290
subst 13245 13247 13183 13264 13291
+ 13181 8
+ 13243 18
= 13294 13282
refl 13293
law 13296
subst 13295 8 13 7718 13297
+ 1 18
= 13176 13299
refl 13173
law 13301
subst 13300 13161 13181 13203 13302
subst 13180 13293 13242 13298 13303
subst 13180 13242 13183 13292 13304
subst 13180 13183 13184 13241 13305
subst 13179 113 17 12909 13306
subst 13177 475 127 12899 13307
mp 13174 13175 13308
intro 13309
mp 13172 1244 13310
intro 13311
gen 13312
mp 116 1244 13313
intro 13314
dne 13315
mp 13166 1244 13316
intro 13317
gen 13318
mp 131 1244 13319
intro 13320
dne 13321
intro 13322
intro 13323
gen 13324
gen 13325
gen 13326
gen 13327
mp 145 13160 13328
intro 13329
= 7925 17
spec 12237 8 1244
+ 364 18
= 13333 1
= 13333 13
= 1 4888
subst 13336 5038 112 1244 5045
refl 112
law 13338
subst 9311 112 5038 13337 13339
+ 1 12842
+ 4888 5
= 1 13342
= 13342 1
+ 5240 5
= 13345 1
+ 5 3573
spec 32 127 7776
+ 17 475
= 13349 25
spec 3528 1 3529
refl 7926
law 13352
subst 13350 128 3573 13351 13353
+ 5240 1
+ 17 1149
= 13355 13356
spec 7415 127 7416
spec 13357 1 13358
subst 13346 7926 13347 13354 13359
subst 13346 13347 13341 13348 13360
= 13342 13
spec 3528 5 3529
refl 8226
law 13364
subst 13362 5038 12842 13363 13365
subst 13344 12851 13341 13361 13366
subst 13343 8226 13341 13367 13365
+ 127 13
+ 364 7467
= 13370 1
+ 5 4888
= 13372 8
refl 13234
law 13374
subst 13373 5038 12842 13363 13375
all 13209
spec 34 127 1244
spec 13377 1 13378
spec 7916 5 13379
subst 13371 13234 13341 13376 13380
= 13333 1149
refl 7925
law 13383
subst 13382 8 13 7718 13384
subst 13334 13369 13341 13381 13385
subst 13334 13341 8226 13368 13386
subst 13335 5038 112 13340 13387
subst 13334 113 17 12909 13388
mp 13331 13332 13389
intro 13390
mp 12239 1244 13391
intro 13392
gen 13393
mp 116 1244 13394
intro 13395
dne 13396
mp 6985 1244 13397
intro 13398
gen 13399
mp 116 1244 13400
intro 13401
dne 13402
intro 13403
intro 13404
gen 13405
gen 13406
gen 13407
mp 126 13330 13408
intro 13409
= 10094 1
spec 106 0 1244
= 10096 1
subst 13413 5 1 1244 10100
mp 13411 13412 13414
intro 13415
intro 13416
gen 13417
gen 13418
mp 111 13410 13419
intro 13420
= 3485 193
spec 100 51 1244
= 1 6
subst 13424 193 216 10138 12638
subst 10124 216 193 13425 10122
mp 13422 13423 13426
intro 13427
gen 13428
mp 103 13421 13429
intro 13430
spec 95 1 1244
spec 3 1 1244
mp 3 13432 13433
intro 13434
gen 13435
mp 98 13431 13436
intro 13437
= 4681 1
spec 90 0 1244
mp 13439 13440 10128
intro 13441
gen 13442
mp 93 13438 13443
intro 13444
* 69 193
* 5 193
* 17 13447
= 13446 13448
imp 84 13449
all 13450
* 59 0
* 5 3496
= 13452 13453
ind 84
* 69 0
= 13456 1
* 5 0
* 17 0
= 13459 70
= 1 13458
mul0 1
law 13462
refl 3496
law 13464
subst 13461 3496 0 13463 13465
refl 13458
law 13467
subst 13460 0 3496 13466 13468
= 1 13459
mul0 5
law 13471
subst 13470 13458 0 13472 13468
subst 4295 13458 13453 13469 13473
mul0 59
law 13475
subst 13457 0 13453 13474 13476
mp 13454 13455 13477
* 348 6
= 13479 1
+ 82 69
* 348 5
+ 13482 348
= 13483 1
+ 83 69
+ 10810 348
= 13486 1
+ 59 5
* 17 13488
+ 69 17
* 112 13490
= 13491 238
* 17 6
= 1 13493
mulS 5 1
law 13495
refl 13447
law 13497
subst 13494 13447 13488 13496 13498
refl 13489
law 13500
subst 13492 13488 13447 13499 13501
= 1 13491
+ 69 1
* 112 13504
+ 10810 238
= 13505 13506
spec 8360 59 8361
spec 13507 5 13508
subst 13503 13489 13485 13509 13501
subst 13487 13489 13448 13502 13510
= 13483 9874
refl 13481
law 13513
subst 13512 82 83 1244 13514
subst 13484 13485 13448 13511 13515
mulS 69 1
law 13517
subst 13480 13481 13448 13516 13518
intro 13519
gen 13520
mp 13451 13478 13521
gen 13522
gen 13523
mp 87 13445 13524
intro 13525
+ 112 17
* 13527 5
= 13528 1
* 1 18
* 5 13527
= 13531 1
+ 9477 64
+ 8135 8159
= 13534 1
+ 70 64
+ 148 8159
+ 148 1
= 13537 13538
spec 66 1 1244
spec 65 5 13540
refl 13536
law 13542
subst 13539 64 59 13541 13543
+ 1 8159
= 13534 13545
spec 65 17 13540
refl 13533
law 13548
subst 13546 9477 70 13547 13549
subst 13535 13536 77 13544 13550
* 5 113
+ 8135 59
= 13552 13553
spec 73 17 7563
spec 13554 5 13555
subst 13532 13533 77 13551 13556
* 13527 1
* 1 13527
= 13558 13559
spec 66 18 1244
spec 13560 1 13561
subst 13529 13530 77 13557 13562
gen 13563
gen 13564
gen 13565
mp 81 13526 13566
intro 13567
* 17 12662
* 17 193
+ 69 13570
= 13569 13571
imp 72 13572
all 13573
* 5 4681
+ 59 13458
= 13575 13576
ind 72
* 17 10094
= 13579 1
= 69 1
+ 59 0
+ 69 0
= 13583 13504
refl 13582
law 13585
subst 13584 0 13458 13473 13586
= 1 13583
add0 59
law 13589
subst 13588 13582 59 13590 13586
subst 13581 13582 13576 13587 13591
= 13579 70
refl 13575
law 13594
subst 13593 4681 1 10128 13595
subst 13580 59 13576 13592 13596
mp 13577 13578 13597
* 112 12676
= 13599 1
* 17 9
s 18
* 112 13602
= 13603 1
+ 68 17
* 112 18
+ 13606 112
= 13607 1
+ 71 17
+ 348 148
+ 13610 112
= 13611 1
+ 70 17
+ 69 13613
+ 148 112
+ 348 13615
+ 348 1
= 13616 13617
* 112 6
= 1 13619
mulS 17 1
law 13621
refl 13570
law 13623
subst 13620 13570 13613 13622 13624
refl 13614
law 13626
subst 13618 13613 13570 13625 13627
+ 13610 1
+ 348 13538
= 13629 13630
+ 3532 5
+ 13632 1
+ 3532 8
= 13633 13634
all 13635
spec 23 69 1244
spec 13636 70 13637
spec 13631 17 13638
subst 13612 13614 13571 13628 13639
= 13607 5243
refl 13605
law 13642
subst 13641 68 71 1244 13643
subst 13608 13609 13571 13640 13644
mulS 17 8
law 13646
subst 13604 13605 13571 13645 13647
= 13599 238
addS 5 1
law 13650
refl 13569
law 13652
subst 13649 12662 9 13651 13653
subst 13600 13601 13571 13648 13654
intro 13655
gen 13656
mp 13574 13598 13657
gen 13658
gen 13659
mp 75 13568 13660
intro 13661
= 13447 11673
imp 65 13663
all 13664
= 3496 48
ind 65
= 13458 1
* 0 5
= 1 13669
spec 49 1 1244
refl 48
law 13672
subst 13670 48 0 13671 13673
subst 13668 0 48 13674 13463
mp 13666 13667 13675
= 13493 1
= 13490 1
+ 64 5
* 6 17
= 1 13680
spec 62 1 1244
spec 61 5 13682
refl 11673
law 13684
subst 13681 11673 13679 13683 13685
= 13490 42
refl 13488
law 13688
subst 13687 59 64 1244 13689
subst 13678 13679 11673 13686 13690
subst 13677 13488 11673 13691 13496
intro 13692
gen 13693
mp 13665 13676 13694
gen 13695
mp 67 13662 13696
intro 13697
* 6 193
+ 13447 193
= 13699 13700
imp 61 13701
all 13702
+ 3496 0
= 11797 13704
ind 61
= 11801 1
+ 13458 0
= 1 13708
add0 3496
law 13710
refl 13704
law 13712
subst 13709 13704 3496 13711 13713
subst 4295 3496 13704 13714 13466
subst 13707 0 13704 13715 11805
mp 13705 13706 13716
* 168 6
= 13718 1
+ 10348 168
= 13720 1
+ 60 6
+ 69 5
+ 13723 168
= 13724 1
+ 60 5
s 13726
+ 13723 17
s 13728
= 13729 1
+ 13488 1
s 13731
+ 13490 5
s 13733
= 13734 1
+ 13488 193
+ 13490 6
= 13737 12664
refl 13736
law 13739
subst 13738 13488 13447 13499 13740
= 1 13737
addS 13488 1
law 13743
subst 13742 13736 13732 13744 13740
subst 13735 13736 13700 13741 13745
= 13729 193
+ 13723 1
+ 13504 5
= 13748 13749
+ 445 1
+ 13617 5
= 13751 13752
all 13753
spec 29 59 1244
spec 13754 1 13755
spec 13750 5 13756
refl 13727
law 13758
subst 13747 13726 13731 13757 13759
subst 13730 13732 13700 13746 13760
addS 60 5
law 13762
subst 13725 13727 13700 13761 13763
= 13720 12668
subst 13765 58 60 1244 11924
subst 13721 13722 13700 13764 13766
mulS 6 1
law 13768
subst 13719 11922 13700 13767 13769
intro 13770
gen 13771
mp 13703 13717 13772
gen 13773
mp 63 13698 13774
intro 13775
* 51 193
= 13777 193
imp 56 13778
all 13779
* 51 0
= 13781 0
ind 56
mul0 51
law 13784
mp 13782 13783 13785
* 51 6
= 13787 1
+ 55 51
+ 7975 51
= 13790 1
+ 55 0
s 13792
+ 7975 0
s 13794
= 13795 1
s 55
s 7975
= 13798 193
refl 13797
law 13800
subst 13799 55 1 1244 13801
= 13795 193
add0 55
law 13804
refl 13793
law 13806
subst 13803 13792 55 13805 13807
subst 13796 13797 193 13802 13808
addS 55 0
law 13810
subst 13791 13793 193 13809 13811
mulS 51 1
law 13813
subst 13788 13789 193 13812 13814
intro 13815
gen 13816
mp 13780 13786 13817
mp 57 13776 13818
intro 13819
= 7509 1
+ 3496 1
+ 13458 5
= 13823 1
= 13823 13
refl 13822
law 13826
subst 13825 3496 0 13463 13827
subst 13824 2 1 13433 13828
mulS 1 0
law 13830
subst 13821 13822 1 13829 13831
gen 13832
mp 54 13820 13833
intro 13834
* 0 193
= 13836 0
imp 49 13837
all 13838
* 0 0
= 13840 0
ind 49
mul0 0
law 13843
mp 13841 13842 13844
= 2122 1
+ 48 0
+ 13669 0
= 13848 1
add0 48
law 13850
subst 13849 48 0 1244 13851
mulS 0 1
law 13853
subst 13846 13847 0 13852 13854
intro 13855
gen 13856
mp 13839 13845 13857
mp 50 13835 13858
intro 13859
= 113 25
imp 13861 6279
= 128 8
= 127 5
imp 13863 13864
all 13865
spec 40 17 1244
spec 13866 5 13867
spec 13862 1 13868
= 135 1
= 12724 1
spec 14 5 10121
subst 13871 13 8 13872 1244
subst 13870 42 8 13873 12760
mp 36 13869 13874
intro 13875
gen 13876
gen 13877
gen 13878
mp 47 13860 13879
intro 13880
+ 17 193
= 13882 12662
imp 13883 37
imp 38 13884
all 13885
= 10094 4681
imp 13887 104
ind 38
subst 13413 4681 1 10128 1244
subst 5848 10094 1 13890 12681
intro 13891
mp 13888 13889 13892
= 12719 9
inj 25 8
law 13895
+ 112 6
= 13897 1
subst 13898 12662 9 13651 1244
= 1 13897
addS 17 1
law 13901
refl 13882
law 13903
subst 13900 13882 12719 13902 13904
subst 12722 13882 9 13899 13905
mp 13894 13896 13906
mp 36 1244 13907
intro 13908
intro 13909
gen 13910
mp 13886 13893 13911
gen 13912
gen 13913
mp 41 13881 13914
intro 13915
+ 112 18
= 13917 1
+ 13527 5
= 13919 1
+ 7467 1
+ 17 112
+ 13922 1
= 13923 8204
spec 7415 17 7416
spec 13924 1 13925
= 13919 13
spec 5244 5 5245
refl 19
law 13929
subst 13927 18 7467 13928 13930
subst 13920 13921 31 13926 13931
= 1 13919
+ 13527 1
= 13934 8203
spec 8228 5 8229
spec 13935 1 13936
subst 13933 19 20 13937 13930
subst 13918 19 31 13932 13938
gen 13939
gen 13940
gen 13941
mp 35 13916 13942
intro 13943
+ 17 13
+ 135 17
= 1 13946
spec 8228 1 8229
spec 7414 5 13948
refl 26
law 13950
subst 13947 26 13945 13949 13951
= 13917 113
refl 20
law 13954
subst 13953 8 13 7718 13955
subst 13918 13945 26 13952 13956
subst 13920 20 26 13957 13937
gen 13958
gen 13959
gen 13960
mp 30 13944 13961
intro 13962
+ 18 193
+ 17 12662
= 13964 13965
imp 21 13966
all 13967
+ 8 0
+ 5 4681
= 13969 13970
ind 21
+ 18 0
= 13973 1
= 18 25
= 1 10094
refl 4681
law 13977
subst 13976 4681 1 10128 13978
refl 8
law 13980
subst 13975 1 4681 13979 13981
add0 8
law 13983
subst 13974 8 13970 13982 13984
mp 13971 13972 13985
+ 13527 6
= 13987 1
s 19
s 13919
= 13990 1
s 20
s 13917
= 13993 1
+ 17 9
+ 112 13602
= 13996 113
= 1 12676
subst 13998 12662 9 13651 12692
refl 13995
law 14000
subst 13997 9 12662 13999 14001
= 1 13996
addS 17 8
law 14004
subst 14003 13995 13992 14005 14001
subst 13994 13995 13965 14002 14006
= 13990 193
refl 13989
law 14009
subst 14008 19 20 1244 14010
subst 13991 13992 13965 14007 14011
addS 18 1
law 14013
subst 13988 13989 13965 14012 14014
intro 14015
gen 14016
mp 13968 13986 14017
gen 14018
gen 14019
mp 24 13963 14020
intro 14021
= 12662 10064
imp 14 14023
all 14024
= 4681 2
ind 14
+ 0 5
= 1 14028
refl 2
law 14030
subst 14029 2 1 13433 14031
subst 13411 1 2 14032 10128
mp 14026 14027 14033
= 13602 1
s 13
= 1 10067
spec 11 1 1244
spec 10 5 14038
subst 14037 10064 14036 14039 10140
= 13602 193
refl 9
law 14042
subst 14041 8 13 1244 14043
subst 14035 14036 10064 14040 14044
subst 12677 9 10064 14045 13651
intro 14046
gen 14047
mp 14025 14034 14048
gen 14049
mp 16 14022 14050
intro 14051
+ 6 193
s 12662
= 14053 14054
imp 10 14055
all 14056
+ 193 0
= 14058 10125
ind 10
+ 6 0
= 14061 1
subst 12613 1 4681 13979 12638
add0 193
law 14064
subst 14062 193 10125 14063 14065
mp 14059 14060 14066
+ 168 6
= 14068 1
s 7
s 10070
= 14071 1
s 9
s 13602
= 14074 193
refl 14073
law 14076
subst 14075 9 12662 13999 14077
= 14071 193
refl 14070
law 14080
subst 14079 7 9 1244 14081
subst 14072 14073 14054 14078 14082
addS 6 1
law 14084
subst 14069 14070 14054 14083 14085
intro 14086
gen 14087
mp 14057 14067 14088
gen 14089
mp 12 14052 14090
intro 14091
+ 0 193
= 14093 193
imp 3 14094
all 14095
= 4678 0
ind 3
mp 14097 14098 4680
+ 0 6
= 14100 1
s 2
s 14028
= 14103 193
refl 14102
law 14105
subst 14104 2 1 1244 14106
addS 0 1
law 14108
subst 14101 14102 193 14107 14109
intro 14110
gen 14111
mp 14096 14099 14112
mp 4 14092 14113"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n7 + n11) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))) → False)) → False) → False)) → False))))))))))) → (∀ n6 : Nat, (((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n7) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = 0)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n7 + n11) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))) → False)) → False) → False)) → False))))))))))) → (∀ n6 : Nat, (((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n5)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n5)) * n1))) + 0)) → False)) → False) → False)) → False)))) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n3)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n3)) * n1))) + n4)) → False)) → False) → False)) → False) → (n4 = 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (((Nat.succ n4) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (((Nat.succ n4) * (Nat.succ n3)) + 0)) * n1))) + n5)) → False)) → False) → False)) → False) → (n5 = 0)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n2) → False)) → False) → (((∀ n17 : Nat, (((n13 + n17) = n3) → False)) → False) → ((n13 = (Nat.succ n14)) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n13)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n14)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n14)) * n1))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((((n4 * n12) + (n5 * n13)) * n15) + n16)) + n17) = (Nat.succ ((Nat.succ (((Nat.succ n12) * (Nat.succ n3)) + n13)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (((Nat.succ n12) * (Nat.succ n3)) + n13)) * n1))) + ((((n4 * n12) + (n5 * n13)) * n15) + n16))) → False)) → False) → False)) → False))))))))))) → (((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, (((n7 + n12) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + n11)) → False)) → False) → False)) → False) → (n11 = ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0))))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n2)) → ((∃ n11 : Nat, ((n7 + n11) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))) → (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 + n7) = n2)) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, ((n7 + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n7)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n8)))) → (n8 = 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0))))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n2)) → ((∃ n11 : Nat, ((n7 + n11) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))) → (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 + n7) = n2)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n6)) * n1))) + n7)))) → (n7 = (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + 0)) * n1))) + n3)))) → (n3 = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → ((∃ n6 : Nat, ((n5 + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n5)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n5)) * n1))) + 0))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n3)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n2)) + n3)) * n1))) + n4)))) → (n4 = 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (((Nat.succ n4) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (((Nat.succ n4) * (Nat.succ n3)) + 0)) * n1))) + n5)))) → (n5 = 0)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n2)) → ((∃ n17 : Nat, ((n13 + n17) = n3)) → ((n13 = (Nat.succ n14)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n13)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n13)) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n14)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ ((n12 * (Nat.succ n3)) + n14)) * n1))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((((n4 * n12) + (n5 * n13)) * n15) + n16)) + n17) = (Nat.succ ((Nat.succ (((Nat.succ n12) * (Nat.succ n3)) + n13)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (((Nat.succ n12) * (Nat.succ n3)) + n13)) * n1))) + ((((n4 * n12) + (n5 * n13)) * n15) + n16))))))))))))))) → ((∃ n12 : Nat, (((Nat.succ n6) + n12) = n2)) → ((∃ n12 : Nat, ((n7 + n12) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + n11)))) → (n11 = ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))))))))))))))) :=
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
