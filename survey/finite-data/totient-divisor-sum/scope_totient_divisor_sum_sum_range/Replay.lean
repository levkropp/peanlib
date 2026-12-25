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
s 25
+ 189 2
* 83 4
s 191
= 190 192
imp 193 6
all 194
imp 195 6
* 2 192
+ 197 25
= 0 198
imp 199 6
all 200
imp 201 6
imp 202 6
imp 196 203
imp 204 6
v n6
= 3 206
imp 207 6
all 208
imp 209 6
v n7
* 1 211
s 212
= 34 213
imp 214 6
all 215
imp 216 6
v n8
* 2 213
+ 219 4
= 218 220
imp 221 6
all 222
imp 223 6
imp 224 6
imp 217 225
imp 226 6
* 1 25
s 228
= 34 229
imp 230 6
all 231
imp 232 6
* 2 229
+ 234 4
= 80 235
imp 236 6
all 237
imp 238 6
imp 239 6
imp 233 240
imp 241 6
imp 227 242
imp 210 243
all 244
all 245
imp 246 6
imp 205 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
all 255
all 256
all 257
all 258
= 34 0
imp 260 6
all 261
imp 262 6
= 16 25
imp 264 6
all 265
imp 266 6
= 2 18
imp 170 268
imp 267 269
all 270
s 148
+ 272 2
= 273 89
imp 274 6
all 275
imp 276 6
= 134 89
imp 278 6
all 279
imp 280 6
= 134 148
imp 282 6
all 283
imp 284 6
* 80 25
= 16 286
imp 287 6
all 288
imp 289 6
* 80 0
= 16 291
imp 292 6
all 293
imp 294 6
imp 91 6
all 296
imp 297 6
imp 295 298
imp 290 299
all 300
imp 301 6
imp 285 302
imp 303 6
imp 304 6
imp 281 305
imp 306 6
imp 307 6
imp 277 308
imp 309 6
imp 271 310
imp 263 311
imp 143 312
all 313
all 314
all 315
= 34 89
imp 317 6
all 318
imp 319 6
= 134 4
imp 321 6
all 322
imp 323 6
imp 170 298
imp 290 325
all 326
imp 327 6
imp 324 328
imp 329 6
imp 330 6
imp 281 331
imp 332 6
imp 298 269
all 334
imp 335 6
imp 38 336
imp 337 6
imp 338 6
imp 321 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 333 344
imp 320 345
imp 143 346
all 347
all 348
all 349
imp 267 170
imp 298 351
all 352
imp 353 6
imp 170 354
imp 355 6
imp 356 6
imp 267 357
imp 358 6
imp 359 267
all 360
all 361
all 362
s 89
+ 364 2
= 365 148
imp 366 6
all 367
imp 368 6
imp 9 369
imp 143 370
all 371
all 372
all 373
v n11
* 18 375
s 376
= 19 377
imp 378 6
all 379
imp 380 6
v n12
* 2 377
+ 383 13
= 382 384
imp 385 6
all 386
imp 387 6
imp 388 6
imp 381 389
imp 390 6
v n9
* 18 392
s 393
= 19 394
imp 395 6
all 396
imp 397 6
v n10
* 2 394
+ 400 13
= 399 401
imp 402 6
all 403
imp 404 6
imp 405 6
imp 398 406
imp 407 6
* 83 375
s 409
= 3 410
imp 411 6
all 412
imp 413 6
* 2 410
+ 415 0
= 382 416
imp 417 6
all 418
imp 419 6
imp 420 6
imp 414 421
imp 422 6
* 83 392
s 424
= 34 425
imp 426 6
all 427
imp 428 6
* 2 425
+ 430 4
= 399 431
imp 432 6
all 433
imp 434 6
imp 435 6
imp 429 436
imp 437 6
= 190 80
imp 439 6
all 440
imp 441 6
= 190 211
imp 443 6
all 444
imp 445 6
v n14
* 189 447
s 448
= 3 449
imp 450 6
all 451
imp 452 6
v n15
* 2 449
+ 455 0
= 454 456
imp 457 6
all 458
imp 459 6
imp 460 6
imp 453 461
imp 462 6
* 189 399
s 464
= 34 465
imp 466 6
all 467
imp 468 6
* 2 465
+ 470 4
= 375 471
imp 472 6
all 473
imp 474 6
imp 475 6
imp 469 476
imp 477 6
+ 0 4
s 479
+ 480 2
s 189
* 482 447
s 483
= 481 484
imp 485 6
all 486
imp 487 6
* 2 484
+ 489 479
= 454 490
imp 491 6
all 492
imp 493 6
imp 494 6
imp 488 495
imp 496 6
imp 478 497
imp 463 498
imp 446 499
all 500
all 501
all 502
* 189 382
s 504
= 3 505
imp 506 6
all 507
imp 508 6
v n13
* 2 505
+ 511 0
= 510 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 509 517
imp 518 6
* 189 218
s 520
= 34 521
imp 522 6
all 523
imp 524 6
* 2 521
+ 526 4
= 392 527
imp 528 6
all 529
imp 530 6
imp 531 6
imp 525 532
imp 533 6
* 482 382
s 535
= 481 536
imp 537 6
all 538
imp 539 6
* 2 536
+ 541 479
= 510 542
imp 543 6
all 544
imp 545 6
imp 546 6
imp 540 547
imp 548 6
imp 534 549
imp 519 550
imp 446 551
all 552
all 553
all 554
= 3 465
imp 556 6
all 557
imp 558 6
+ 470 0
= 375 560
imp 561 6
all 562
imp 563 6
imp 564 6
imp 559 565
imp 566 6
v n5
= 0 568
= 2 33
imp 569 570
imp 569 6
= 2 4
imp 572 573
imp 574 6
imp 571 575
imp 576 6
imp 534 577
imp 567 578
imp 446 579
all 580
all 581
all 582
imp 583 570
imp 555 584
imp 503 585
imp 442 586
imp 438 587
imp 423 588
imp 408 589
imp 391 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
* 18 25
s 604
= 19 605
imp 606 6
all 607
imp 608 6
* 2 605
+ 610 13
= 80 611
imp 612 6
all 613
imp 614 6
imp 615 6
imp 609 616
imp 617 6
= 190 568
imp 619 6
all 620
imp 621 6
* 189 206
s 623
= 3 624
imp 625 6
all 626
imp 627 6
* 2 624
+ 629 0
= 211 630
imp 631 6
all 632
imp 633 6
imp 634 6
imp 628 635
imp 636 6
* 482 206
s 638
= 34 639
imp 640 6
all 641
imp 642 6
* 2 639
+ 644 4
= 211 645
imp 646 6
all 647
imp 648 6
imp 649 6
imp 643 650
imp 651 6
* 18 211
s 653
= 19 654
imp 655 6
all 656
imp 657 6
* 2 654
+ 659 13
= 218 660
imp 661 6
all 662
imp 663 6
imp 664 6
imp 658 665
imp 666 6
s 382
+ 668 2
* 1 392
s 670
= 669 671
imp 672 6
all 673
imp 674 6
* 2 671
+ 676 382
= 399 677
imp 678 6
all 679
imp 680 6
imp 681 6
imp 675 682
imp 683 6
s 375
+ 685 2
= 686 213
imp 687 6
all 688
imp 689 6
+ 219 375
= 218 691
imp 692 6
all 693
imp 694 6
imp 695 6
imp 690 696
imp 697 6
imp 622 551
all 699
all 700
all 701
= 34 624
imp 703 6
all 704
imp 705 6
+ 629 4
= 211 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 706 712
imp 713 6
* 482 399
s 715
= 481 716
imp 717 6
all 718
imp 719 6
* 2 716
+ 721 479
= 375 722
imp 723 6
all 724
imp 725 6
imp 726 6
imp 720 727
imp 728 6
imp 714 729
imp 567 730
imp 622 731
all 732
all 733
all 734
= 3 521
imp 736 6
all 737
imp 738 6
+ 526 0
= 392 740
imp 741 6
all 742
imp 743 6
imp 744 6
imp 739 745
imp 746 6
= 0 25
imp 748 570
imp 748 6
imp 750 573
imp 751 6
imp 749 752
imp 753 6
imp 714 754
imp 747 755
imp 622 756
all 757
all 758
all 759
imp 760 6
imp 735 761
imp 762 6
imp 763 6
imp 702 764
imp 765 6
imp 766 6
imp 263 767
imp 768 6
imp 769 6
imp 698 770
imp 771 6
imp 772 6
imp 684 773
imp 774 6
imp 775 6
imp 667 776
imp 777 6
imp 778 6
imp 408 779
imp 780 6
imp 781 6
all 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 6
all 791
imp 792 6
imp 793 6
all 794
imp 795 6
imp 796 6
all 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
imp 805 6
all 806
imp 807 6
imp 808 6
all 809
imp 810 6
imp 652 811
imp 637 812
imp 622 813
all 814
all 815
all 816
imp 817 573
imp 242 818
imp 618 819
all 820
all 821
all 822
all 823
imp 824 6
imp 603 825
imp 826 6
imp 827 6
imp 374 828
imp 829 6
imp 830 6
imp 363 831
imp 832 6
imp 833 6
imp 350 834
imp 835 6
imp 836 6
imp 316 837
imp 838 6
imp 839 6
imp 259 840
imp 841 6
imp 842 6
imp 188 843
imp 844 6
imp 845 6
imp 183 846
imp 847 6
imp 848 6
imp 177 849
imp 850 6
imp 851 6
imp 167 852
imp 853 6
imp 854 6
imp 133 855
imp 856 6
imp 857 6
imp 106 858
imp 859 6
imp 860 6
imp 100 861
imp 862 6
imp 863 6
imp 79 864
imp 865 6
imp 866 6
imp 69 867
imp 868 6
imp 869 6
imp 12 870
imp 871 6"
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
imp 201 201
all 246
all 247
+ 51 1
= 249 5
imp 250 89
all 251
imp 252 89
= 25 69
imp 254 89
all 255
imp 256 89
imp 253 257
all 258
all 259
= 70 5
imp 261 89
all 262
imp 263 89
imp 207 123
imp 264 265
all 266
all 267
= 7 127
imp 269 89
all 270
imp 271 89
+ 69 1
= 273 127
imp 274 89
imp 272 275
imp 276 89
= 17 0
= 5 0
imp 278 279
= 249 127
imp 281 89
all 282
imp 283 89
= 7 142
imp 285 89
all 286
imp 287 89
* 127 17
+ 289 1
= 290 142
imp 291 89
imp 288 292
imp 293 89
imp 294 89
all 295
imp 296 89
imp 284 297
imp 298 89
imp 280 299
imp 300 89
imp 277 301
all 302
all 303
all 304
all 305
imp 278 89
= 59 17
= 249 17
imp 309 89
all 310
imp 311 89
= 25 127
imp 313 89
all 314
imp 315 89
imp 279 206
imp 277 89
all 318
imp 319 89
imp 312 320
imp 321 89
imp 317 322
imp 323 89
imp 253 89
imp 324 325
imp 326 89
imp 327 89
imp 316 328
imp 329 89
imp 330 89
imp 312 331
imp 332 89
imp 308 333
imp 307 334
all 335
all 336
all 337
imp 279 89
imp 219 339
imp 253 340
all 341
all 342
= 7 17
imp 344 89
all 345
imp 346 89
imp 215 347
all 348
all 349
s 142
+ 351 1
= 352 127
imp 353 89
all 354
imp 355 89
s 161
+ 357 1
= 358 163
imp 359 89
all 360
imp 361 89
imp 123 362
imp 312 363
imp 356 364
all 365
all 366
all 367
all 368
= 142 0
imp 370 89
= 352 17
imp 372 89
all 373
imp 374 89
= 289 142
= 59 142
imp 377 272
imp 376 378
imp 375 379
imp 371 380
all 381
all 382
all 383
all 384
all 385
= 64 17
imp 308 387
all 388
all 389
all 390
= 51 0
imp 392 392
= 249 51
imp 394 89
all 395
imp 396 89
= 7 51
imp 398 89
all 399
imp 400 89
* 51 51
+ 402 1
= 403 51
imp 404 89
imp 401 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 397 410
imp 411 89
imp 393 412
imp 413 89
= 402 51
imp 415 89
imp 414 416
imp 417 89
imp 253 212
all 419
v n5
s 421
= 352 422
imp 423 89
all 424
imp 425 89
* 351 5
+ 427 127
= 428 421
* 351 1
+ 430 17
= 431 421
imp 432 219
imp 429 433
imp 426 434
all 435
all 436
all 437
all 438
all 439
all 440
s 127
+ 442 1
= 443 421
imp 444 89
all 445
imp 446 89
* 142 127
+ 448 17
= 449 421
imp 450 89
imp 447 451
imp 452 89
= 7 421
imp 454 89
all 455
imp 456 89
* 142 5
+ 458 1
= 459 421
imp 460 89
imp 457 461
imp 462 89
= 127 5
= 17 1
imp 465 89
imp 464 466
imp 467 89
imp 463 468
imp 453 469
all 470
all 471
all 472
all 473
all 474
all 475
imp 278 206
+ 163 1
= 478 142
imp 479 89
imp 288 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 284 485
imp 486 89
imp 477 487
imp 488 89
imp 489 119
imp 301 490
all 491
all 492
all 493
all 494
* 127 1
= 496 17
imp 497 89
all 498
imp 499 89
= 478 17
imp 501 89
imp 288 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 284 507
imp 508 89
imp 477 509
imp 510 89
imp 511 261
imp 500 512
all 513
all 514
all 515
= 48 5
imp 517 89
all 518
imp 519 89
imp 520 206
all 521
imp 308 89
all 523
imp 524 89
imp 219 89
imp 253 526
imp 527 89
imp 525 528
imp 339 529
all 530
all 531
= 249 6
imp 533 89
all 534
imp 535 89
all 536
= 249 69
imp 538 89
all 539
imp 540 89
imp 253 541
imp 312 542
all 543
all 544
= 496 69
imp 546 89
all 547
imp 548 89
imp 500 549
all 550
all 551
all 552
imp 188 123
all 554
all 555
= 8 127
imp 557 89
all 558
imp 559 89
imp 560 525
imp 253 561
all 562
imp 136 89
imp 563 564
imp 565 89
imp 566 89
imp 253 567
imp 568 89
imp 569 89
all 570
imp 571 89
all 572
all 573
= 7 442
imp 575 89
all 576
imp 577 89
* 442 1
+ 579 5
= 580 17
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
imp 587 89
all 588
imp 589 89
all 590
all 591
* 183 127
s 593
= 7 594
imp 595 89
all 596
imp 597 89
* 594 1
+ 599 5
= 600 142
imp 601 89
all 602
imp 603 89
imp 604 89
imp 598 605
imp 606 89
* 1 594
+ 608 5
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 598 614
imp 615 89
imp 607 616
all 617
all 618
all 619
all 620
imp 616 89
all 622
imp 623 89
all 624
all 625
all 626
* 5 5
* 5 628
s 629
= 58 630
imp 631 89
all 632
imp 633 89
imp 253 634
all 635
* 289 59
* 163 70
= 637 638
all 639
all 640
all 641
all 642
= 249 142
imp 644 89
all 645
imp 646 89
= 8 142
imp 648 89
all 649
imp 650 89
= 59 421
imp 652 89
all 653
imp 654 89
imp 651 655
imp 253 656
all 657
* 183 421
s 659
* 660 5
* 442 421
s 662
* 663 1
s 664
= 661 665
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 347 672
imp 316 673
imp 658 674
imp 647 675
all 676
all 677
all 678
all 679
s 70
* 5 681
+ 682 1
* 17 683
s 684
s 69
* 686 681
= 685 687
all 688
all 689
all 690
= 59 127
imp 692 89
all 693
imp 694 89
imp 219 695
imp 253 696
all 697
* 6 142
s 699
* 700 1
* 442 142
s 702
* 703 17
s 704
= 701 705
imp 706 89
all 707
imp 708 89
imp 272 709
all 710
imp 711 89
all 712
imp 713 89
imp 698 714
imp 312 715
all 716
all 717
s 579
+ 289 5
* 719 720
+ 17 721
* 1 720
+ 723 17
* 724 442
+ 725 5
= 722 726
all 727
all 728
all 729
all 730
= 184 703
imp 732 89
all 733
imp 734 89
* 1 703
+ 736 17
= 421 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
* 703 1
= 745 5
imp 746 89
all 747
imp 748 89
+ 421 5
= 750 737
imp 751 89
all 752
imp 753 89
imp 754 89
imp 735 755
imp 756 89
imp 749 757
imp 744 758
all 759
all 760
all 761
all 762
all 763
imp 377 89
all 765
imp 766 89
imp 560 767
imp 253 768
all 769
= 5 737
imp 771 89
all 772
imp 773 89
imp 774 89
imp 735 775
imp 776 89
= 184 421
imp 778 89
all 779
imp 780 89
v n6
* 183 782
s 783
= 7 784
imp 785 89
all 786
imp 787 89
v n7
* 1 784
+ 790 5
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 788 796
imp 797 89
= 127 791
imp 799 89
all 800
imp 801 89
imp 802 89
imp 788 803
imp 804 89
imp 798 805
imp 781 806
all 807
all 808
imp 809 89
imp 777 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 560 815
imp 770 816
imp 284 817
all 818
all 819
all 820
all 821
imp 616 651
all 823
all 824
all 825
all 826
= 184 442
imp 828 89
all 829
imp 830 89
+ 579 17
= 832 142
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
= 580 142
imp 840 89
all 841
imp 842 89
imp 843 89
imp 578 844
imp 845 89
imp 846 119
imp 839 847
all 848
all 849
all 850
all 851
imp 616 607
all 853
all 854
all 855
all 856
= 7 703
imp 858 89
all 859
imp 860 89
+ 736 5
= 421 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 861 867
imp 868 89
imp 869 119
imp 744 870
all 871
all 872
all 873
all 874
all 875
= 143 5
imp 877 89
all 878
imp 879 89
* 183 142
s 881
= 7 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 5
= 127 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
imp 798 895
imp 781 896
all 897
all 898
imp 899 89
all 900
imp 901 89
imp 880 902
imp 563 903
imp 253 904
all 905
all 906
all 907
all 908
s 427
= 443 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 127
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
= 184 782
imp 924 89
all 925
imp 926 89
* 183 789
s 928
= 7 929
imp 930 89
all 931
imp 932 89
v n8
* 1 929
+ 935 5
= 934 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 933 941
imp 942 89
imp 943 616
imp 927 944
all 945
all 946
imp 947 89
imp 923 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
all 956
all 957
all 958
all 959
* 289 1
= 961 163
imp 962 89
all 963
imp 964 89
imp 264 965
all 966
all 967
all 968
imp 231 89
all 970
imp 971 89
imp 972 206
all 973
imp 525 525
imp 102 975
all 976
imp 977 89
imp 92 978
imp 979 89
imp 980 89
imp 102 981
imp 982 89
all 983
imp 320 89
all 985
imp 986 89
imp 253 987
all 988
all 989
= 1 127
imp 278 991
+ 496 5
= 993 142
imp 994 89
all 995
imp 996 89
imp 997 89
imp 272 998
imp 999 89
imp 284 1000
imp 1001 89
imp 992 1002
imp 1003 89
imp 277 1004
all 1005
all 1006
all 1007
all 1008
= 1 17
imp 279 1010
+ 70 5
= 1012 127
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 347 1017
imp 1018 89
imp 312 1019
imp 1020 89
imp 1011 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
all 1026
all 1027
imp 695 525
imp 767 1029
all 1030
imp 1031 89
imp 525 1032
imp 1033 89
imp 1034 89
imp 695 1035
imp 1036 89
imp 767 525
imp 695 1038
all 1039
imp 1040 89
imp 695 1041
imp 1042 89
imp 1043 89
imp 525 1044
imp 1045 89
imp 1037 1046
all 1047
all 1048
all 1049
= 496 18
imp 1051 89
all 1052
imp 1053 89
= 496 5
imp 1055 89
all 1056
imp 1057 89
imp 1054 1058
imp 500 1059
all 1060
all 1061
all 1062
imp 1054 500
imp 1058 1064
all 1065
all 1066
all 1067
+ 17 163
+ 0 496
= 1069 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 264
all 1078
all 1079
* 421 5
+ 142 1081
* 421 1
+ 127 1083
= 1082 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
+ 127 1081
+ 17 1083
= 1092 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
= 1082 1093
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1100 1107
imp 1091 1108
all 1109
all 1110
all 1111
all 1112
+ 127 458
* 142 1
+ 17 1115
= 1114 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
+ 17 458
+ 127 1115
= 1124 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1123 1132
all 1133
all 1134
all 1135
= 1115 127
imp 1137 89
all 1138
imp 1139 89
imp 1123 1100
imp 1140 1141
all 1142
all 1143
all 1144
all 1145
imp 264 1077
all 1147
all 1148
imp 655 525
imp 767 1150
all 1151
imp 1152 89
imp 767 1153
imp 1154 89
imp 1155 89
imp 695 1156
imp 1157 89
imp 695 1150
all 1159
imp 1160 89
imp 767 1161
imp 1162 89
imp 1163 89
imp 525 1164
imp 1165 89
imp 1158 1166
imp 1091 1167
all 1168
all 1169
all 1170
all 1171
imp 324 89
all 1173
imp 1174 89
all 1175
all 1176
imp 1004 277
imp 301 1178
imp 284 1179
all 1180
all 1181
all 1182
all 1183
imp 1004 274
imp 301 1185
all 1186
all 1187
all 1188
all 1189
+ 142 496
= 1069 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1023 1198
all 1199
all 1200
all 1201
= 127 0
= 5 17
imp 1203 1204
= 184 142
imp 1206 89
all 1207
imp 1208 89
+ 1115 17
= 1210 127
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 647 1217
imp 1218 89
imp 1205 1219
imp 1220 89
imp 655 1038
all 1222
imp 1223 89
imp 695 1224
imp 1225 89
imp 1226 89
imp 767 1227
imp 1228 89
imp 1166 1229
imp 1221 1230
all 1231
all 1232
all 1233
all 1234
imp 1037 89
all 1236
imp 1237 89
imp 316 1238
all 1239
all 1240
all 1241
all 1238
all 1243
imp 264 1058
imp 500 1245
all 1246
all 1247
all 1248
imp 965 264
imp 307 1250
all 1251
all 1252
all 1253
= 496 421
imp 1255 89
all 1256
imp 1257 89
= 496 142
imp 1259 89
all 1260
imp 1261 89
= 59 782
imp 1263 89
all 1264
imp 1265 89
imp 655 767
imp 1266 1267
all 1268
imp 1269 89
imp 1262 1270
imp 1271 89
imp 1272 89
imp 1258 1273
imp 1274 89
* 17 421
= 59 1276
imp 1277 89
all 1278
imp 1279 89
* 17 142
= 59 1281
imp 1282 89
all 1283
imp 1284 89
* 17 127
= 59 1286
imp 1287 89
all 1288
imp 1289 89
imp 1285 1290
imp 1280 1291
imp 1275 1292
all 1293
all 1294
all 1295
all 1296
all 1297
= 70 142
imp 1299 89
all 1300
imp 1301 89
= 70 127
imp 1303 89
all 1304
imp 1305 89
imp 767 695
imp 655 1307
all 1308
imp 1309 89
imp 1306 1310
imp 1311 89
imp 1312 89
imp 1302 1313
imp 1314 89
* 5 17
* 1316 1
* 5 142
= 1317 1318
imp 1319 89
all 1320
imp 1321 89
* 5 127
= 1317 1323
imp 1324 89
all 1325
imp 1326 89
all 1292
imp 1328 89
imp 1327 1329
imp 1330 89
imp 1331 89
imp 1322 1332
imp 1333 89
imp 1315 1334
all 1335
all 1336
all 1337
all 1338
imp 119 264
all 1340
all 1341
= 1 51
imp 525 1343
imp 695 1344
all 1345
= 55 17
imp 1347 89
all 1348
imp 1349 89
= 59 51
imp 1351 89
all 1352
imp 1353 89
imp 525 1354
imp 695 1355
all 1356
imp 1357 89
imp 97 1358
imp 1359 89
imp 1360 89
imp 1350 1361
imp 1362 89
imp 1346 1363
all 1364
all 1365
s 163
+ 1367 1
= 1368 289
imp 1369 89
all 1370
imp 1371 89
= 496 289
imp 1373 89
all 1374
imp 1375 89
= 496 163
imp 1377 89
all 1378
imp 1379 89
= 59 448
imp 1381 89
all 1382
imp 1383 89
= 59 161
imp 1385 89
all 1386
imp 1387 89
imp 1388 767
imp 1384 1389
all 1390
imp 1391 89
imp 1380 1392
imp 1393 89
imp 1394 89
imp 1376 1395
imp 1396 89
imp 1397 89
imp 1372 1398
imp 1399 89
imp 1346 1400
imp 347 1401
imp 284 1402
all 1403
all 1404
all 1405
= 1368 69
imp 1407 89
all 1408
imp 1409 89
= 443 17
imp 1411 89
all 1412
imp 1413 89
imp 1410 1414
all 1415
all 1416
all 1417
imp 525 119
imp 264 1419
all 1420
all 1421
imp 1354 1343
all 1423
imp 695 1343
imp 767 1425
all 1426
imp 1427 1343
imp 1343 1427
imp 1429 89
imp 1428 1430
imp 1431 89
imp 1037 1432
all 1433
all 1434
all 1435
imp 1229 119
imp 1315 1437
all 1438
all 1439
all 1440
all 1441
= 7 289
imp 1443 89
all 1444
imp 1445 89
imp 525 767
imp 1384 1447
all 1448
imp 1449 89
imp 1058 1450
imp 1451 89
imp 1452 89
imp 1376 1453
imp 1454 89
imp 767 1344
all 1456
imp 1457 89
imp 272 1458
imp 1459 89
imp 1460 89
imp 1055 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1455 1466
imp 1446 1467
imp 284 1468
all 1469
all 1470
all 1471
imp 1037 695
all 1473
all 1474
all 1475
s 289
+ 1477 1
= 1478 163
imp 1479 89
all 1480
imp 1481 89
imp 201 1482
imp 284 1483
all 1484
all 1485
all 1486
v n11
* 51 1488
s 1489
= 249 1490
imp 1491 89
all 1492
imp 1493 89
v n12
* 1 1490
+ 1496 0
= 1495 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1494 1502
imp 1503 89
v n9
* 51 1505
s 1506
= 249 1507
imp 1508 89
all 1509
imp 1510 89
v n10
* 1 1507
+ 1513 0
= 1512 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1511 1519
imp 1520 89
* 351 1488
s 1522
= 184 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 17
= 1495 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
* 351 1505
s 1537
= 7 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 5
= 1512 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
= 443 142
imp 1552 89
all 1553
imp 1554 89
= 443 789
imp 1556 89
all 1557
imp 1558 89
v n14
* 442 1560
s 1561
= 184 1562
imp 1563 89
all 1564
imp 1565 89
v n15
* 1 1562
+ 1568 17
= 1567 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1566 1574
imp 1575 89
* 442 1512
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 1488 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
s 18
+ 1592 1
s 442
* 1594 1560
s 1595
= 1593 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 18
= 1567 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1591 1609
imp 1576 1610
imp 1559 1611
all 1612
all 1613
all 1614
* 442 1495
s 1616
= 184 1617
imp 1618 89
all 1619
imp 1620 89
v n13
* 1 1617
+ 1623 17
= 1622 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1621 1629
imp 1630 89
* 442 934
s 1632
= 7 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 5
= 1505 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
* 1594 1495
s 1647
= 1593 1648
imp 1649 89
all 1650
imp 1651 89
* 1 1648
+ 1653 18
= 1622 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1646 1661
imp 1631 1662
imp 1559 1663
all 1664
all 1665
all 1666
= 184 1578
imp 1668 89
all 1669
imp 1670 89
+ 1583 17
= 1488 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
= 17 421
= 1 6
imp 1680 1681
imp 1680 89
= 1 5
imp 1683 1684
imp 1685 89
imp 1682 1686
imp 1687 89
imp 1646 1688
imp 1679 1689
imp 1559 1690
all 1691
all 1692
all 1693
imp 1694 1681
imp 1667 1695
imp 1615 1696
imp 1555 1697
imp 1551 1698
imp 1536 1699
imp 1521 1700
imp 1504 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
all 1713
* 51 127
s 1715
= 249 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 0
= 142 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
* 442 782
s 1730
= 184 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 17
= 789 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
* 1594 782
s 1745
= 7 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 5
= 789 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
* 51 789
s 1760
= 249 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 0
= 934 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
s 1495
+ 1775 1
* 183 1505
s 1777
= 1776 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 1495
= 1512 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
s 1488
+ 1792 1
= 1793 929
imp 1794 89
all 1795
imp 1796 89
+ 935 1488
= 934 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 447 1663
all 1806
all 1807
all 1808
= 7 1731
imp 1810 89
all 1811
imp 1812 89
+ 1736 5
= 789 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
* 1594 1512
s 1822
= 1593 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 18
= 1488 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1821 1836
imp 1679 1837
imp 447 1838
all 1839
all 1840
all 1841
= 184 1633
imp 1843 89
all 1844
imp 1845 89
+ 1638 17
= 1505 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
= 17 127
imp 1855 1681
imp 1855 89
imp 1857 1684
imp 1858 89
imp 1856 1859
imp 1860 89
imp 1821 1861
imp 1854 1862
imp 447 1863
all 1864
all 1865
all 1866
imp 1867 89
imp 1842 1868
imp 1869 89
imp 1870 89
imp 1809 1871
imp 1872 89
imp 1873 89
imp 347 1874
imp 1875 89
imp 1876 89
imp 1805 1877
imp 1878 89
imp 1879 89
imp 1791 1880
imp 1881 89
imp 1882 89
imp 1774 1883
imp 1884 89
imp 1885 89
imp 1521 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1759 1918
imp 1744 1919
imp 447 1920
all 1921
all 1922
all 1923
imp 1924 1684
imp 616 1925
imp 1729 1926
all 1927
all 1928
all 1929
all 1930
imp 1931 89
imp 1714 1932
imp 1933 89
imp 1934 89
imp 1487 1935
imp 1936 89
imp 1937 89
imp 1476 1938
imp 1939 89
imp 1940 89
imp 1472 1941
imp 1942 89
imp 1943 89
imp 1406 1944
imp 1945 89
imp 1946 89
imp 960 1947
imp 1948 89
imp 1949 89
imp 93 1950
imp 1951 89
imp 1952 89
imp 98 1953
imp 1954 89
imp 1955 89
imp 532 1956
imp 1957 89
imp 1958 89
imp 516 1959
imp 1960 89
imp 1961 89
imp 418 1962
imp 1963 89
imp 1964 89
imp 391 1965
imp 1966 89
imp 1967 89
imp 386 1968
imp 1969 89
imp 1970 89
imp 343 1971
imp 1972 89
imp 1973 89
imp 338 1974
imp 1975 89
hyp
mp 248 1977 1977
mp 338 1977 1977
mp 343 1977 1977
mp 386 1977 1977
mp 391 1977 1977
mp 418 1977 1977
mp 516 1977 1977
mp 532 1977 1977
mp 98 1977 1977
mp 93 1977 1977
mp 960 1977 1977
mp 1406 1977 1977
mp 1472 1977 1977
mp 1476 1977 1977
mp 1487 1977 1977
mp 1714 1977 1977
mp 1931 1993 1977
intro 1994
mp 1934 1992 1995
intro 1996
mp 1937 1991 1997
intro 1998
mp 1940 1990 1999
intro 2000
mp 1943 1989 2001
intro 2002
mp 1946 1988 2003
intro 2004
mp 1949 1987 2005
intro 2006
mp 1952 1986 2007
intro 2008
mp 1955 1985 2009
intro 2010
mp 1958 1984 2011
intro 2012
mp 1961 1983 2013
intro 2014
mp 1964 1982 2015
intro 2016
mp 1967 1981 2017
intro 2018
mp 1970 1980 2019
intro 2020
mp 1973 1979 2021
intro 2022
mp 1976 1978 2023
intro 2024
intro 2025
= 7 660
imp 2027 89
all 2028
imp 2029 89
* 1 660
+ 2031 5
= 782 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 1684
all 2040
imp 560 2041
all 2042
imp 869 1010
= 25 17
imp 2045 89
all 2046
imp 2047 89
spec 2042 5 1977
spec 107 5 1977
mp 2048 2049 2050
spec 2044 1 2051
mp 616 2052 1977
intro 2053
s 183
* 2055 421
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 782 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 1681
all 2071
imp 272 2072
imp 2042 2073
all 2074
= 2 17
imp 2076 89
all 2077
imp 2078 89
* 51 142
s 2080
= 7 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 5
= 421 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 206
all 2095
imp 2079 2096
ind 2042
= 249 2081
imp 2099 89
all 2100
imp 2101 89
+ 2086 0
= 421 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2109 89
* 51 421
s 2111
= 184 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 17
= 782 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
= 7 2112
imp 2126 89
all 2127
imp 2128 89
+ 2117 5
= 782 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 119
imp 2125 2138
* 51 782
s 2140
= 184 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 17
= 789 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
= 7 2141
imp 2155 89
all 2156
imp 2157 89
+ 2146 5
= 789 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 119
imp 2154 2167
all 2168
* 442 789
s 2170
= 184 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 17
= 934 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
= 7 2171
imp 2185 89
all 2186
imp 2187 89
+ 2176 5
= 934 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 119
imp 2184 2197
all 2198
all 2199
= 1505 737
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 735 2205
imp 2206 89
= 1505 862
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 861 2212
imp 2213 89
imp 2214 119
imp 2207 2215
all 2216
all 2217
all 2218
spec 875 142 1977
spec 2219 127 2220
spec 2200 0 2221
spec 2169 1 2222
spec 2139 0 2223
mp 2094 2224 1977
mp 2110 2225 1977
intro 2226
gen 2227
intro 2228
mp 2097 2098 2229
imp 1821 89
all 2231
imp 943 89
all 2233
imp 2234 89
= 1505 609
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 598 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
all 2245
spec 626 421 1977
spec 2246 142 2247
spec 2235 5 2248
= 5 183
= 1793 1778
imp 2251 89
all 2252
imp 2253 89
+ 1783 1488
= 1512 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
= 1776 929
imp 2263 89
all 2264
imp 2265 89
+ 935 1495
= 934 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 1877
imp 2275 89
imp 2276 89
imp 2262 2277
imp 2278 89
imp 2279 89
imp 1774 2280
imp 2281 89
imp 2282 89
imp 1521 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
= 184 1746
imp 2315 89
all 2316
imp 2317 89
+ 1751 17
= 789 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
= 352 782
imp 2327 89
all 2328
imp 2329 89
* 351 789
s 2331
= 184 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 17
= 934 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
s 351
* 2346 789
s 2347
= 7 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 5
= 934 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 1918
imp 2345 2362
imp 2330 2363
+ 422 1
= 2365 789
imp 2366 89
all 2367
imp 2368 89
* 422 934
s 2370
= 184 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 17
= 1505 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
s 422
* 2385 934
s 2386
= 7 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 5
= 1505 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 1918
imp 2384 2401
imp 2369 2402
all 2403
= 443 934
imp 2405 89
all 2406
imp 2407 89
* 442 1505
s 2409
= 184 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 17
= 1512 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
* 1594 1505
s 2424
= 7 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 5
= 1512 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 1918
imp 2423 2439
imp 2408 2440
all 2441
all 2442
spec 2443 17 1977
spec 2404 1 2444
spec 2364 5 2445
mp 447 2446 1977
mp 1821 2447 1977
mp 2326 2448 1977
= 17 442
= 127 351
= 142 422
s 782
= 421 2453
s 789
= 782 2455
s 934
= 789 2457
s 1505
= 934 2459
s 1512
= 1505 2461
= 1512 1792
= 1488 1775
= 1495 1
s 1622
= 208 2466
= 1 1488
v n16
* 2466 2469
s 2470
= 1793 2471
imp 2472 89
all 2473
imp 2474 89
v n17
* 1 2471
+ 2477 1488
= 2476 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2475 2483
imp 2484 89
s 1560
* 2486 2476
s 2487
= 7 2488
imp 2489 89
all 2490
imp 2491 89
v n18
* 1 2488
+ 2494 5
= 2493 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2492 2500
imp 2501 89
= 1 1622
imp 2502 2503
+ 1622 1
= 2505 1567
imp 2506 89
all 2507
imp 2508 89
+ 2466 1
= 2510 1567
imp 2511 89
all 2512
imp 2513 89
= 2505 2466
imp 2515 89
all 2516
imp 2517 89
+ 1560 1
= 2519 2486
imp 2520 89
all 2521
imp 2522 89
+ 2486 1
= 2524 5
imp 2525 89
all 2526
imp 2527 89
= 2519 5
imp 2529 89
all 2530
imp 2531 89
imp 2528 2532
imp 2523 2533
+ 1567 1
= 2535 17
imp 2536 89
all 2537
imp 2538 89
= 2535 5
imp 2540 89
all 2541
imp 2542 89
imp 123 2543
imp 2539 2544
all 2545
spec 140 1495 1977
spec 2546 1775 2547
spec 2534 1560 2548
spec 117 1495 1977
mp 2518 2549 2550
mp 2514 2551 1977
mp 2509 1977 2552
spec 2504 1512 2553
mp 2485 2554 1977
refl 1512
law 2556
subst 2468 1512 1495 2555 2557
refl 1775
law 2559
subst 2467 1495 1512 2558 2560
* 51 1512
s 2562
= 249 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 0
= 1488 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
* 51 934
s 2577
= 249 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 0
= 1505 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
= 1776 1578
imp 2592 89
all 2593
imp 2594 89
+ 1583 1495
= 1488 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
= 184 127
imp 2604 89
all 2605
imp 2606 89
= 443 782
imp 2608 89
all 2609
imp 2610 89
* 442 1622
s 2612
= 184 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 17
= 1560 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
= 7 2410
imp 2627 89
all 2628
imp 2629 89
+ 2415 5
= 1512 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
* 1594 1622
s 2639
= 1593 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 18
= 1560 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2638 2653
imp 2626 2654
imp 2611 2655
all 2656
all 2657
all 2658
* 442 1488
s 2660
= 184 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 17
= 1495 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
* 1594 1488
s 2675
= 1593 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 18
= 1495 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 2196 2689
imp 2674 2690
imp 2611 2691
all 2692
all 2693
all 2694
= 17 142
imp 2696 1681
imp 2696 89
imp 2698 1684
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2196 2702
imp 2423 2703
imp 2611 2704
all 2705
all 2706
all 2707
= 1 1792
imp 2708 2709
imp 2695 2710
imp 2659 2711
imp 2607 2712
imp 1646 2713
imp 2603 2714
imp 2591 2715
imp 2576 2716
* 51 1495
s 2718
= 249 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 0
= 1622 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
* 422 1495
s 2733
= 184 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 17
= 1622 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
* 422 1512
s 2748
= 7 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 5
= 1488 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
* 442 1567
s 2763
= 184 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 17
= 2469 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
= 7 2661
imp 2778 89
all 2779
imp 2780 89
+ 2666 5
= 1495 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
* 1594 1567
s 2790
= 1593 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 18
= 2469 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2789 2804
imp 2777 2805
imp 2408 2806
all 2807
all 2808
all 2809
imp 2408 2655
all 2811
all 2812
all 2813
imp 2638 1688
imp 2674 2815
imp 2408 2816
all 2817
all 2818
all 2819
imp 2820 1681
imp 2814 2821
imp 2810 2822
imp 447 2823
imp 2762 2824
imp 2747 2825
imp 2576 2826
imp 2732 2827
all 2828
all 2829
* 51 1622
s 2831
= 249 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 0
= 1560 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
* 351 1622
s 2846
= 184 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 17
= 1560 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
= 7 1523
imp 2861 89
all 2862
imp 2863 89
+ 1528 5
= 1495 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
* 442 2469
s 2873
= 184 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 17
= 2476 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
= 7 1617
imp 2888 89
all 2889
imp 2890 89
+ 1623 5
= 1622 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2891 2897
imp 2898 89
* 1594 2469
s 2900
= 1593 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 18
= 2476 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2899 2914
imp 2887 2915
imp 1559 2916
all 2917
all 2918
all 2919
imp 1591 1688
imp 1631 2921
imp 1559 2922
all 2923
all 2924
all 2925
imp 2926 1681
imp 1615 2927
imp 2920 2928
imp 1555 2929
imp 2872 2930
imp 2860 2931
imp 1504 2932
imp 2845 2933
all 2934
all 2935
all 2936
* 51 1560
s 2938
= 249 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 0
= 1567 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
* 351 1560
s 2953
= 184 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 17
= 1567 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
* 351 1495
s 2968
= 7 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 5
= 1622 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
* 442 2476
s 2983
= 184 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 17
= 2493 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
= 7 2613
imp 2998 89
all 2999
imp 3000 89
+ 2618 5
= 1560 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
* 1594 2476
s 3010
= 1593 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 18
= 2493 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3009 3024
imp 2997 3025
imp 1559 3026
all 3027
all 3028
all 3029
= 1495 1639
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 1637 3035
imp 3036 89
imp 3037 2804
imp 2777 3038
imp 1559 3039
all 3040
all 3041
all 3042
imp 3037 1688
imp 2626 3044
imp 1559 3045
all 3046
all 3047
all 3048
imp 3049 1681
imp 3043 3050
imp 3030 3051
imp 1555 3052
imp 2982 3053
imp 2967 3054
imp 2732 3055
imp 2952 3056
all 3057
all 3058
all 3059
all 3060
* 51 1567
s 3062
= 249 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 0
= 2469 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
* 351 1567
s 3077
= 184 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 17
= 2469 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
= 7 2847
imp 3092 89
all 3093
imp 3094 89
+ 2852 5
= 1560 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
* 442 2493
s 3104
= 184 3105
imp 3106 89
all 3107
imp 3108 89
v n19
* 1 3105
+ 3111 17
= 3110 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3109 3117
imp 3118 89
= 7 1562
imp 3120 89
all 3121
imp 3122 89
+ 1568 5
= 1567 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3123 3129
imp 3130 89
* 1594 2493
s 3132
= 1593 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 18
= 3110 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3131 3146
imp 3119 3147
imp 1559 3148
all 3149
all 3150
all 3151
imp 1646 2914
imp 2887 3153
imp 1559 3154
all 3155
all 3156
all 3157
imp 1576 1689
imp 1559 3159
all 3160
all 3161
all 3162
imp 3163 1681
imp 3158 3164
imp 3152 3165
imp 1555 3166
imp 3103 3167
imp 3091 3168
imp 2845 3169
imp 3076 3170
all 3171
all 3172
all 3173
all 3174
all 3175
* 51 2469
s 3177
= 249 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 0
= 2476 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
* 351 2469
s 3192
= 184 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 17
= 2476 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
= 7 2954
imp 3207 89
all 3208
imp 3209 89
+ 2959 5
= 1567 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
* 442 3110
s 3219
= 184 3220
imp 3221 89
all 3222
imp 3223 89
v n20
* 1 3220
+ 3226 17
= 3225 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3224 3232
imp 3233 89
= 2469 1584
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 1582 3239
imp 3240 89
* 1594 3110
s 3242
= 1593 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 18
= 3225 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3241 3256
imp 3234 3257
imp 1559 3258
all 3259
all 3260
all 3261
imp 1646 3024
imp 2997 3263
imp 1559 3264
all 3265
all 3266
all 3267
= 2469 1672
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 1671 3273
imp 3274 89
imp 3275 1689
imp 1559 3276
all 3277
all 3278
all 3279
imp 3280 1681
imp 3268 3281
imp 3262 3282
imp 1555 3283
imp 3218 3284
imp 3206 3285
imp 2952 3286
imp 3191 3287
all 3288
all 3289
all 3290
all 3291
all 3292
all 3293
* 51 2476
s 3295
= 249 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 0
= 2493 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
* 351 2476
s 3310
= 184 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 17
= 2493 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
= 7 3078
imp 3325 89
all 3326
imp 3327 89
+ 3083 5
= 2469 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
* 442 3225
s 3337
= 184 3338
imp 3339 89
all 3340
imp 3341 89
v n21
* 1 3338
+ 3344 17
= 3343 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3342 3350
imp 3351 89
* 1594 3225
s 3353
= 1593 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 18
= 3343 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
imp 1591 3367
imp 3352 3368
imp 1559 3369
all 3370
all 3371
all 3372
imp 1646 3146
imp 3119 3374
imp 1559 3375
all 3376
all 3377
all 3378
imp 3379 1695
imp 3373 3380
imp 1555 3381
imp 3336 3382
imp 3324 3383
imp 3076 3384
imp 3309 3385
all 3386
all 3387
all 3388
all 3389
all 3390
all 3391
all 3392
* 51 2493
s 3394
= 249 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 0
= 3110 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
= 2476 1514
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 1511 3413
imp 3414 89
* 351 2493
s 3416
= 184 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 17
= 3110 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
= 2476 1544
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 1542 3435
imp 3436 89
* 442 3343
s 3438
= 184 3439
imp 3440 89
all 3441
imp 3442 89
v n22
* 1 3439
+ 3445 17
= 3444 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3443 3451
imp 3452 89
* 1594 3343
s 3454
= 1593 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 18
= 3444 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 1591 3468
imp 3453 3469
imp 1559 3470
all 3471
all 3472
all 3473
= 3225 1624
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 1621 3479
imp 3480 89
= 3225 1654
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 1652 3486
imp 3487 89
imp 1646 3488
imp 3481 3489
imp 1559 3490
all 3491
all 3492
all 3493
imp 3494 1695
imp 3474 3495
imp 1555 3496
imp 3437 3497
imp 3430 3498
imp 3415 3499
imp 3408 3500
all 3501
all 3502
all 3503
all 3504
all 3505
all 3506
all 3507
all 3508
* 51 3110
s 3510
= 249 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 0
= 3225 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
* 351 3110
s 3525
= 184 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 17
= 3225 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
* 442 3444
s 3540
= 184 3541
imp 3542 89
all 3543
imp 3544 89
v n23
* 1 3541
+ 3547 17
= 3546 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3545 3553
imp 3554 89
* 1594 3444
s 3556
= 1593 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 18
= 3546 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 1591 3570
imp 3555 3571
imp 1559 3572
all 3573
all 3574
all 3575
imp 3576 1696
imp 1555 3577
imp 1551 3578
imp 3539 3579
imp 1521 3580
imp 3524 3581
all 3582
all 3583
all 3584
all 3585
all 3586
all 3587
all 3588
all 3589
all 3590
= 3343 1497
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 1494 3596
imp 3597 89
= 3343 1529
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 1527 3603
imp 3604 89
v n24
= 3606 1569
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 1566 3611
imp 3612 89
= 3606 1602
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 1600 3618
imp 3619 89
imp 1591 3620
imp 3613 3621
imp 1559 3622
all 3623
all 3624
all 3625
imp 3626 1696
imp 1555 3627
imp 1551 3628
imp 3605 3629
imp 1521 3630
imp 3598 3631
all 3632
all 3633
all 3634
all 3635
all 3636
all 3637
all 3638
all 3639
all 3640
all 3641
spec 1713 1505 1977
spec 3642 934 3643
spec 3591 789 3644
spec 3509 782 3645
spec 3393 421 3646
spec 3294 142 3647
spec 3176 127 3648
spec 3061 17 3649
spec 2937 5 3650
spec 2830 1 3651
spec 1703 1512 3652
spec 2717 1488 3653
mp 1521 3654 1977
mp 1774 3655 1977
mp 2262 3656 1977
mp 2274 3657 1977
mp 347 3658 1977
mp 1809 3659 1977
mp 1842 3660 1977
mp 1867 3661 1977
subst 2465 2461 1775 2561 3662
intro 3663
mp 1867 1977 1977
intro 3665
intro 3666
mp 1869 1977 3667
intro 3668
dne 3669
mp 1867 3664 3670
intro 3671
mp 1842 1977 1977
intro 3673
intro 3674
mp 1869 1977 3675
intro 3676
dne 3677
mp 1842 3672 3678
intro 3679
mp 1870 1977 1977
intro 3681
intro 3682
mp 1872 1977 3683
intro 3684
dne 3685
mp 1870 3680 3686
intro 3687
mp 1809 1977 1977
intro 3689
intro 3690
mp 1872 1977 3691
intro 3692
dne 3693
mp 1809 3688 3694
intro 3695
mp 1873 1977 1977
intro 3697
intro 3698
mp 1875 1977 3699
intro 3700
dne 3701
mp 1873 3696 3702
intro 3703
mp 347 1977 1977
intro 3705
intro 3706
mp 1875 1977 3707
intro 3708
dne 3709
mp 347 3704 3710
intro 3711
mp 1876 1977 1977
intro 3713
intro 3714
mp 2275 1977 3715
intro 3716
dne 3717
mp 1876 3712 3718
intro 3719
mp 2274 1977 1977
intro 3721
intro 3722
mp 2275 1977 3723
intro 3724
dne 3725
mp 2274 3720 3726
intro 3727
mp 2276 1977 1977
intro 3729
intro 3730
mp 2278 1977 3731
intro 3732
dne 3733
mp 2276 3728 3734
intro 3735
mp 2262 1977 1977
intro 3737
intro 3738
mp 2278 1977 3739
intro 3740
dne 3741
mp 2262 3736 3742
intro 3743
mp 2279 1977 1977
intro 3745
intro 3746
mp 2281 1977 3747
intro 3748
dne 3749
mp 2279 3744 3750
intro 3751
mp 1774 1977 1977
intro 3753
intro 3754
mp 2281 1977 3755
intro 3756
dne 3757
mp 1774 3752 3758
intro 3759
mp 2282 1977 1977
intro 3761
intro 3762
mp 2284 1977 3763
intro 3764
dne 3765
mp 2282 3760 3766
intro 3767
mp 1521 1977 1977
intro 3769
intro 3770
mp 2284 1977 3771
intro 3772
dne 3773
mp 1521 3768 3774
intro 3775
mp 2285 3776 1977
mp 2464 1977 3777
intro 3778
gen 3779
mp 2287 1977 3780
intro 3781
dne 3782
mp 2463 1977 3783
intro 3784
gen 3785
mp 2290 1977 3786
intro 3787
dne 3788
mp 2462 1977 3789
intro 3790
gen 3791
mp 2293 1977 3792
intro 3793
dne 3794
mp 2460 1977 3795
intro 3796
gen 3797
mp 2296 1977 3798
intro 3799
dne 3800
mp 2458 1977 3801
intro 3802
gen 3803
mp 2299 1977 3804
intro 3805
dne 3806
mp 2456 1977 3807
intro 3808
gen 3809
mp 2302 1977 3810
intro 3811
dne 3812
mp 2454 1977 3813
intro 3814
gen 3815
mp 2305 1977 3816
intro 3817
dne 3818
mp 2452 1977 3819
intro 3820
gen 3821
mp 2308 1977 3822
intro 3823
dne 3824
mp 2451 1977 3825
intro 3826
gen 3827
mp 2311 1977 3828
intro 3829
dne 3830
mp 2450 1977 3831
intro 3832
gen 3833
mp 2314 2449 3834
intro 3835
dne 3836
mp 2250 1977 3837
intro 3838
gen 3839
mp 2232 2249 3840
intro 3841
dne 3842
intro 3843
gen 3844
intro 3845
intro 3846
gen 3847
mp 2075 2230 3848
mp 2043 2054 3849
intro 3850
intro 3851
intro 3852
gen 3853
gen 3854
gen 3855
gen 3856
mp 1931 2026 3857
intro 3858
= 8 421
imp 3860 89
all 3861
imp 3862 89
= 128 782
imp 3864 89
all 3865
imp 3866 89
imp 3867 1684
+ 2453 1
= 3869 127
imp 3870 89
all 3871
imp 3872 89
imp 3873 1681
imp 3874 89
imp 3868 3875
imp 3876 89
imp 2899 3877
imp 1576 3878
all 3879
all 3880
imp 3863 3881
all 3882
imp 147 1684
imp 1555 1681
imp 3885 89
imp 3884 3886
= 443 2734
imp 3888 89
all 3889
imp 3890 89
+ 2739 127
= 1622 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3891 3897
imp 3898 89
+ 421 1
= 3900 142
imp 3901 89
all 3902
imp 3903 89
imp 3904 1010
= 352 421
imp 3906 89
all 3907
imp 3908 89
= 1 183
imp 3909 3910
imp 3911 89
imp 3905 3912
imp 3913 89
imp 2762 3914
imp 3899 3915
* 2453 1622
s 3917
= 184 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 17
= 1560 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
* 2453 1488
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 1495 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
+ 782 1
= 3947 421
imp 3948 89
all 3949
imp 3950 89
imp 3951 1684
= 2365 782
imp 3953 89
all 3954
imp 3955 89
imp 3956 1681
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3946 3960
imp 3931 3961
all 3962
= 143 142
imp 3964 89
all 3965
imp 3966 89
spec 3882 127 1977
spec 107 127 1977
mp 3967 3968 3969
spec 3963 5 3970
spec 3916 1 3971
mp 1536 3972 1977
mp 1551 3973 1977
mp 3885 1977 1977
intro 3975
intro 3976
mp 3887 3974 3977
intro 3978
dne 3979
mp 1555 3980 1977
intro 3981
= 184 1596
imp 3983 89
all 3984
imp 3985 89
+ 1601 17
= 1567 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
= 7 1648
imp 3995 89
all 3996
imp 3997 89
+ 1653 5
= 1622 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 2611 1684
= 3869 442
imp 4008 89
all 4009
imp 4010 89
imp 4011 1681
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4006 4015
imp 3994 4016
all 4017
all 4018
imp 457 4019
imp 3882 4020
all 4021
= 2 142
imp 4023 89
all 4024
imp 4025 89
= 184 2832
imp 4027 89
all 4028
imp 4029 89
+ 2837 17
= 1560 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
= 7 1490
imp 4039 89
all 4040
imp 4041 89
+ 1496 5
= 1495 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
= 2 421
imp 4051 89
all 4052
imp 4053 89
imp 4054 1684
= 2365 0
imp 4056 89
all 4057
imp 4058 89
imp 4059 1681
imp 4060 89
imp 4055 4061
imp 4062 89
imp 4050 4063
imp 4038 4064
all 4065
all 4066
imp 4026 4067
ind 3882
= 443 2939
imp 4070 89
all 4071
imp 4072 89
+ 2944 127
= 1567 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
= 7 2939
imp 4082 89
all 4083
imp 4084 89
+ 2944 5
= 1567 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 465
imp 4081 4094
= 184 3063
imp 4096 89
all 4097
imp 4098 89
+ 3068 17
= 2469 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
= 7 3063
imp 4108 89
all 4109
imp 4110 89
+ 3068 5
= 2469 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 119
imp 4107 4120
all 4121
= 7 2874
imp 4123 89
all 4124
imp 4125 89
+ 2879 5
= 2476 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 119
imp 2887 4135
all 4136
all 4137
= 2493 737
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 735 4143
imp 4144 89
= 2493 862
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 861 4150
imp 4151 89
imp 4152 119
imp 4145 4153
all 4154
all 4155
all 4156
spec 875 1622 1977
spec 4157 1495 4158
spec 4138 0 4159
spec 4122 5 4160
spec 4095 0 4161
mp 4038 4162 1977
mp 2845 4163 1977
refl 5
law 4165
subst 1010 5 0 4164 4166
= 184 2719
imp 4168 89
all 4169
imp 4170 89
+ 2724 17
= 1622 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
= 7 2719
imp 4180 89
all 4181
imp 4182 89
+ 2724 5
= 1622 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 119
imp 4179 4192
= 7 2832
imp 4194 89
all 4195
imp 4196 89
+ 2837 5
= 1560 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 4205 119
imp 4038 4206
all 4207
imp 3131 119
imp 1576 4209
all 4210
all 4211
= 2469 737
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 735 4217
imp 4218 89
= 2469 862
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 861 4224
imp 4225 89
imp 4226 119
imp 4219 4227
all 4228
all 4229
all 4230
spec 875 1488 1977
spec 4231 1512 4232
spec 4212 0 4233
spec 4208 1 4234
spec 4193 0 4235
mp 4050 4236 1977
mp 1504 4237 1977
subst 119 0 5 4167 4238
intro 4239
mp 4055 1977 4240
= 2365 421
imp 4242 89
all 4243
imp 4244 89
spec 196 142 1977
= 3869 0
imp 4247 89
all 4248
imp 4249 89
= 3869 5
imp 4251 89
all 4252
imp 4253 89
imp 112 4254
imp 4250 4255
+ 2455 1
= 4257 17
imp 4258 89
all 4259
imp 4260 89
= 4257 5
imp 4262 89
all 4263
imp 4264 89
imp 123 4265
imp 4261 4266
all 4267
spec 140 351 1977
spec 4268 0 4269
spec 4256 142 4270
mp 4059 4271 1977
spec 112 142 1977
mp 4054 4272 4273
mp 4245 4246 4274
intro 4275
dne 4276
intro 4277
mp 4060 4241 4278
intro 4279
intro 4280
intro 4281
gen 4282
gen 4283
intro 4284
mp 4068 4069 4285
imp 3336 89
all 4287
* 183 2469
s 4289
= 7 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 5
= 2476 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
= 2493 609
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 598 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
all 4316
spec 626 1560 1977
spec 4317 1622 4318
spec 4306 17 4319
= 352 789
imp 4321 89
all 4322
imp 4323 89
imp 4324 1204
= 4257 351
imp 4326 89
all 4327
imp 4328 89
imp 4329 2250
imp 4330 89
imp 4325 4331
imp 4332 89
* 422 1560
s 4334
= 7 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 5
= 1567 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 89
all 4349
* 183 1567
s 4351
= 7 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 5
= 2469 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
= 2476 609
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 598 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
all 4378
spec 626 1622 1977
spec 4379 1495 4380
spec 4368 127 4381
= 2365 934
imp 4383 89
all 4384
imp 4385 89
imp 4386 1855
+ 2457 1
= 4388 422
imp 4389 89
all 4390
imp 4391 89
imp 4392 2450
imp 4393 89
imp 4387 4394
imp 4395 89
= 7 3918
imp 4397 89
all 4398
imp 4399 89
+ 3923 5
= 1560 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 89
all 4409
* 183 1560
s 4411
= 7 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 5
= 1567 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
= 2469 609
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 598 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
all 4438
spec 626 1495 1977
spec 4439 1488 4440
spec 4428 142 4441
= 3869 1505
imp 4443 89
all 4444
imp 4445 89
= 127 142
imp 4446 4447
+ 2459 1
= 4449 2453
imp 4450 89
all 4451
imp 4452 89
imp 4453 2451
imp 4454 89
imp 4448 4455
imp 4456 89
* 2455 1495
s 4458
= 7 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 5
= 1622 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 89
all 4473
* 183 1622
s 4475
= 7 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 5
= 1560 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
= 1567 609
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 598 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
all 4502
spec 626 1488 1977
spec 4503 1512 4504
spec 4492 421 4505
= 4257 1512
imp 4507 89
all 4508
imp 4509 89
= 142 421
imp 4510 4511
+ 2461 1
= 4513 2455
imp 4514 89
all 4515
imp 4516 89
imp 4517 2452
imp 4518 89
imp 4512 4519
imp 4520 89
= 421 1
= 1 782
s 148
+ 4524 1
s 2455
* 4526 2493
s 4527
= 4525 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 148
= 3110 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
= 3869 4528
imp 4542 89
all 4543
imp 4544 89
+ 4533 782
= 3110 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
s 2457
* 4554 3110
s 4555
= 4257 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 789
= 3225 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
= 7 4556
imp 4570 89
all 4571
imp 4572 89
+ 4561 5
= 3225 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
= 782 1
imp 4581 4582
imp 4569 4583
s 2459
* 4585 3225
s 4586
= 184 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 17
= 3343 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
= 7 4587
imp 4601 89
all 4602
imp 4603 89
+ 4592 5
= 3343 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 119
imp 4600 4613
all 4614
= 7 3439
imp 4616 89
all 4617
imp 4618 89
+ 3445 5
= 3444 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 119
imp 3453 4628
all 4629
all 4630
= 3546 737
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 735 4636
imp 4637 89
= 3546 862
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 861 4643
imp 4644 89
imp 4645 119
imp 4638 4646
all 4647
all 4648
all 4649
spec 875 2493 1977
spec 4650 2476 4651
spec 4631 2453 4652
spec 4615 421 4653
spec 4584 150 4654
mp 4553 4655 1977
* 2455 1560
s 4657
= 184 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 17
= 1567 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
* 2455 2493
s 4672
= 352 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 142
= 3110 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
= 4257 1488
imp 4687 89
all 4688
imp 4689 89
= 4388 1495
imp 4691 89
all 4692
imp 4693 89
* 2457 3110
s 4695
= 2365 4696
imp 4697 89
all 4698
imp 4699 89
* 1 4696
+ 4701 421
= 3225 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4700 4707
imp 4708 89
* 2457 1567
s 4710
= 7 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 5
= 2469 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
s 750
+ 4725 1
= 4726 4556
imp 4727 89
all 4728
imp 4729 89
+ 4561 750
= 3225 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4724 4738
imp 4709 4739
imp 4694 4740
= 4449 1622
imp 4742 89
all 4743
imp 4744 89
* 2459 3225
s 4746
= 184 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 17
= 3343 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
* 2459 2469
s 4761
= 7 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 5
= 2476 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
= 1593 4587
imp 4776 89
all 4777
imp 4778 89
+ 4592 18
= 3343 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4775 4787
imp 4760 4788
imp 4745 4789
all 4790
= 443 1560
imp 4792 89
all 4793
imp 4794 89
= 7 2984
imp 4796 89
all 4797
imp 4798 89
+ 2989 5
= 2493 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4799 4805
imp 4806 89
imp 4807 3468
imp 3453 4808
imp 4795 4809
all 4810
all 4811
spec 4812 782 1977
spec 4791 127 4813
spec 4741 5 4814
mp 4690 4815 1977
mp 4686 4816 1977
mp 4671 4817 1977
mp 4541 4656 4818
refl 421
law 4820
subst 4523 421 150 4819 4821
= 1 148
= 1 421
s 150
+ 4825 1
* 4526 2469
s 4827
= 4826 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 150
= 2476 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
= 2365 4828
imp 4842 89
all 4843
imp 4844 89
+ 4833 421
= 2476 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
* 4554 2476
s 4854
= 3869 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 782
= 2493 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
= 7 4855
imp 4869 89
all 4870
imp 4871 89
+ 4860 5
= 2493 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 4522
imp 4868 4881
* 4585 2493
s 4883
= 184 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 17
= 3110 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
= 7 4884
imp 4898 89
all 4899
imp 4900 89
+ 4889 5
= 3110 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
imp 4909 119
imp 4897 4910
all 4911
= 7 3220
imp 4913 89
all 4914
imp 4915 89
+ 3226 5
= 3225 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 119
imp 3234 4925
all 4926
all 4927
= 3343 737
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 735 4933
imp 4934 89
= 3343 862
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 861 4940
imp 4941 89
imp 4942 119
imp 4935 4943
all 4944
all 4945
all 4946
spec 875 2469 1977
spec 4947 1567 4948
spec 4928 2453 4949
spec 4912 142 4950
spec 4882 25 4951
mp 4853 4952 1977
* 2455 2469
s 4954
= 443 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 127
= 2476 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
* 2457 2476
s 4969
= 352 4970
imp 4971 89
all 4972
imp 4973 89
* 1 4970
+ 4975 142
= 2493 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
* 2457 1622
s 4984
= 7 4985
imp 4986 89
all 4987
imp 4988 89
* 1 4985
+ 4990 5
= 1560 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4989 4996
imp 4997 89
+ 142 5
s 4999
+ 5000 1
= 5001 4855
imp 5002 89
all 5003
imp 5004 89
+ 4860 4999
= 2493 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 4998 5013
imp 4983 5014
imp 4694 5015
* 2459 2493
s 5017
= 184 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 17
= 3110 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
* 2459 1560
s 5032
= 7 5033
imp 5034 89
all 5035
imp 5036 89
* 1 5033
+ 5038 5
= 1567 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
= 1593 4884
imp 5047 89
all 5048
imp 5049 89
+ 4889 18
= 3110 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5046 5058
imp 5031 5059
imp 4745 5060
all 5061
= 7 2764
imp 5063 89
all 5064
imp 5065 89
+ 2769 5
= 2469 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5066 5072
imp 5073 89
imp 5074 3256
imp 3234 5075
imp 4795 5076
all 5077
all 5078
spec 5079 782 1977
spec 5062 17 5080
spec 5016 1 5081
mp 4690 5082 1977
mp 4968 5083 1977
mp 4472 5084 1977
mp 4841 4953 5085
refl 142
law 5087
subst 4824 142 25 5086 5088
= 13 148
+ 789 1
= 5091 1512
imp 5092 89
all 5093
imp 5094 89
imp 5095 1855
= 4513 789
imp 5097 89
all 5098
imp 5099 89
imp 5100 2450
imp 5101 89
imp 5096 5102
= 7 4970
imp 5104 89
all 5105
imp 5106 89
+ 4975 5
= 2493 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
+ 934 1
= 5116 1488
imp 5117 89
all 5118
imp 5119 89
= 1 142
imp 5120 5121
= 1793 934
imp 5123 89
all 5124
imp 5125 89
= 1 351
imp 5126 5127
imp 5128 89
imp 5122 5129
imp 5130 89
imp 5115 5131
imp 4709 5132
= 7 5018
imp 5134 89
all 5135
imp 5136 89
+ 5023 5
= 3110 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
+ 1505 1
= 5146 1495
imp 5147 89
all 5148
imp 5149 89
imp 5150 1684
= 1776 1505
imp 5152 89
all 5153
imp 5154 89
imp 5155 1681
imp 5156 89
imp 5151 5157
imp 5158 89
imp 5145 5159
imp 4760 5160
all 5161
= 5091 1488
imp 5163 89
all 5164
imp 5165 89
= 5091 2455
imp 5167 89
all 5168
imp 5169 89
= 5116 2457
imp 5171 89
all 5172
imp 5173 89
= 4388 5
imp 5175 89
all 5176
imp 5177 89
= 5116 5
imp 5179 89
all 5180
imp 5181 89
imp 5178 5182
imp 5174 5183
= 5146 17
imp 5185 89
all 5186
imp 5187 89
= 5146 5
imp 5189 89
all 5190
imp 5191 89
imp 123 5192
imp 5188 5193
all 5194
spec 140 782 1977
spec 5195 2453 5196
spec 5184 1512 5197
spec 117 782 1977
mp 5170 5198 5199
mp 4690 5200 1977
mp 5166 1977 5201
spec 5162 127 5202
spec 5133 17 5203
mp 4686 5204 1977
mp 4968 5205 1977
mp 5096 1977 1977
intro 5207
intro 5208
mp 5103 5206 5209
intro 5210
dne 5211
spec 5184 1505 5197
mp 5170 5213 5199
mp 4510 5214 1977
mp 5095 5212 5215
refl 17
law 5217
subst 991 17 127 5216 5218
= 143 148
= 782 1505
imp 5221 89
imp 5221 1681
imp 5222 1684
imp 5224 89
imp 5223 5225
= 443 4711
imp 5227 89
all 5228
imp 5229 89
+ 4716 127
= 2469 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5230 5236
imp 5237 89
= 789 1512
imp 5239 3910
imp 5239 89
imp 5241 1010
imp 5242 89
imp 5240 5243
imp 5244 89
imp 4998 5245
imp 5238 5246
imp 4694 5247
= 184 4762
imp 5249 89
all 5250
imp 5251 89
+ 4767 17
= 2476 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
= 934 1488
imp 5261 1681
imp 5261 89
imp 5263 1684
imp 5264 89
imp 5262 5265
imp 5266 89
imp 5046 5267
imp 5260 5268
imp 4745 5269
all 5270
= 17 1495
imp 5272 1681
imp 5272 89
imp 5274 1684
imp 5275 89
imp 5273 5276
imp 5277 89
imp 5074 5278
imp 2997 5279
imp 4795 5280
all 5281
all 5282
spec 5283 782 1977
spec 5271 5 5284
spec 5248 1 5285
mp 4690 5286 1977
mp 4671 5287 1977
mp 4472 5288 1977
mp 5224 1977 1977
intro 5290
intro 5291
mp 5226 5289 5292
intro 5293
dne 5294
= 4257 789
imp 5296 89
all 5297
imp 5298 89
spec 196 782 1977
= 1 789
refl 782
law 5302
subst 5301 782 1505 1977 5303
subst 5178 1505 782 5304 1977
mp 5299 5300 5305
intro 5306
mp 5222 5295 5307
refl 1
law 5309
subst 1684 1 5 5308 5310
refl 150
law 5312
subst 5220 5 1 5311 5313
subst 5090 127 17 5219 5314
subst 4823 25 142 5089 5315
subst 4522 150 421 4822 5316
intro 5317
mp 4512 1977 5318
= 421 208
= 1 4524
= 13 4524
mp 5101 1977 1977
intro 5323
intro 5324
mp 5103 5206 5325
intro 5326
dne 5327
= 1505 782
imp 5329 89
+ 1512 1
= 5331 789
imp 5332 89
all 5333
imp 5334 89
+ 1488 1
= 5336 5
imp 5337 89
all 5338
imp 5339 89
= 1512 1
imp 5341 89
= 1793 5
imp 5343 89
all 5344
imp 5345 89
imp 5342 5346
imp 5340 5347
spec 225 1505 1977
spec 5348 782 5349
= 1793 6
imp 5351 89
all 5352
imp 5353 89
imp 5354 5340
spec 555 1505 1977
spec 5355 782 5356
mp 4517 5357 1977
mp 5335 5350 5358
= 1 1512
refl 1505
law 5361
subst 5360 1505 782 1977 5362
mp 5221 1977 5363
intro 5364
mp 5330 5359 5365
mp 5100 5328 5366
subst 991 17 442 5367 5218
= 352 4524
mp 5222 5295 1977
subst 1684 1 5 5370 5310
+ 351 17
= 5372 1
+ 5 127
+ 51 5374
= 4524 1
+ 5374 51
+ 17 142
+ 5378 51
= 5379 1
+ 51 127
+ 5 5381
+ 17 249
+ 51 25
= 5383 5384
+ 127 8
+ 5 128
= 5386 5387
all 5388
spec 34 5 1977
spec 5389 51 5390
spec 5385 127 5391
+ 127 51
+ 5 5393
+ 142 51
+ 17 5395
= 5396 25
+ 1 142
= 143 5398
spec 15 127 1977
spec 5399 51 5400
refl 5394
law 5402
subst 5397 5393 5381 5401 5403
+ 5378 1
+ 17 143
= 5405 5406
= 174 5386
all 5408
spec 23 5 1977
spec 5409 127 5410
spec 5407 51 5411
subst 5380 5394 5382 5404 5412
subst 5380 5382 5375 5392 5413
s 5374
= 1 5379
+ 5374 0
s 5417
+ 5378 0
s 5419
= 5420 208
add0 5374
law 5422
refl 5418
law 5424
subst 5421 5417 5374 5423 5425
addS 5374 0
law 5427
subst 5380 5418 5415 5426 5428
refl 5377
law 5430
subst 5416 5377 5415 5429 5431
= 4524 208
spec 5399 5 5400
refl 4825
law 5435
subst 5433 150 5374 5434 5436
subst 5376 5415 5377 5432 5437
subst 5376 5377 5375 5414 5438
subst 5321 4825 5375 5439 5436
+ 5381 5
+ 51 142
+ 5442 17
= 5443 1
+ 51 150
+ 51 148
= 5446 249
refl 5445
law 5448
subst 5447 150 5374 5434 5449
+ 5442 1
+ 51 143
= 5451 5452
+ 51 5
+ 5454 1
+ 51 8
= 5455 5456
all 5457
spec 23 51 1977
spec 5458 127 5459
spec 5453 5 5460
subst 5444 5445 5375 5450 5461
= 5372 42
= 351 1
= 1 5395
= 5395 1
+ 127 0
s 5467
+ 142 0
s 5469
= 5470 208
add0 127
law 5472
refl 5468
law 5474
subst 5471 5467 127 5473 5475
addS 127 0
law 5477
subst 5466 5468 442 5476 5478
refl 5393
law 5480
subst 5465 5393 442 5479 5481
subst 5464 5393 5381 5401 5482
+ 442 5
refl 5484
law 5485
subst 5463 442 5381 5483 5486
subst 5373 5441 5375 5462 5487
subst 5373 5375 4825 5440 5488
subst 5369 5 1 5371 5489
subst 5322 442 17 5368 5490
subst 5321 25 142 5089 5491
subst 5320 150 421 4822 5492
mp 2452 1977 5493
intro 5494
spec 107 782 1977
subst 5182 782 1505 1977 5496
mp 5095 5212 5497
subst 991 17 127 5498 5218
= 143 4524
mp 5223 1977 1977
intro 5501
intro 5502
mp 5226 5289 5503
intro 5504
dne 5505
mp 5221 5506 1977
subst 1684 1 6 5507 5310
+ 142 183
= 5509 1
+ 127 5454
+ 51 17
+ 142 5512
= 5513 1
+ 142 249
= 5515 5452
+ 421 8
+ 5 3900
= 5517 5518
all 5519
spec 34 127 1977
spec 5520 51 5521
spec 5516 5 5522
subst 5514 5445 5375 5450 5523
= 5509 143
= 183 1
+ 5 51
= 25 42
spec 15 5 1977
spec 5528 51 5529
+ 17 51
= 1 5531
= 5531 1
+ 5 0
s 5534
+ 17 0
s 5536
= 5537 208
add0 5
law 5539
refl 5535
law 5541
subst 5538 5534 5 5540 5542
addS 5 0
law 5544
subst 5533 5535 6 5543 5545
refl 5527
law 5547
subst 5532 5527 6 5546 5548
subst 5526 5527 5454 5530 5549
+ 127 6
refl 5551
law 5552
subst 5525 6 5454 5550 5553
subst 5510 5511 5375 5524 5554
subst 5510 5375 4825 5440 5555
subst 5500 6 1 5508 5556
subst 5322 127 17 5499 5557
subst 5321 25 142 5089 5558
subst 5320 150 421 4822 5559
mp 2452 1977 5560
intro 5561
mp 5222 5495 5562
intro 5563
dne 5564
intro 5565
mp 4518 5319 5566
intro 5567
mp 4521 1977 5568
intro 5569
gen 5570
mp 4474 4506 5571
intro 5572
dne 5573
mp 4457 1977 5574
intro 5575
gen 5576
mp 4410 4442 5577
intro 5578
dne 5579
mp 4396 1977 5580
intro 5581
gen 5582
mp 4350 4382 5583
intro 5584
dne 5585
mp 4333 1977 5586
intro 5587
gen 5588
mp 4288 4320 5589
intro 5590
dne 5591
intro 5592
intro 5593
gen 5594
gen 5595
intro 5596
intro 5597
gen 5598
mp 4022 4286 5599
mp 3883 3982 5600
intro 5601
intro 5602
intro 5603
intro 5604
intro 5605
intro 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
gen 5612
gen 5613
gen 5614
gen 5615
gen 5616
gen 5617
gen 5618
gen 5619
gen 5620
mp 1714 3859 5621
intro 5622
s 448
+ 5624 1
= 5625 5
imp 5626 89
all 5627
imp 5628 89
* 1 17
= 1 163
* 1 127
= 496 5632
spec 66 17 1977
spec 5633 1 5634
refl 70
law 5636
subst 5631 70 5630 5635 5637
= 7 1281
imp 5639 89
all 5640
imp 5641 89
= 1 289
spec 5633 5 5634
refl 69
law 5645
subst 5643 69 1316 5644 5646
= 128 127
imp 5648 89
all 5649
imp 5650 89
* 127 142
s 5652
+ 5653 1
= 5654 69
imp 5655 89
all 5656
imp 5657 89
imp 880 5658
imp 647 5659
imp 1414 5660
= 2365 127
imp 5662 89
all 5663
imp 5664 89
* 421 17
s 5666
+ 5667 1
= 5668 163
imp 5669 89
all 5670
imp 5671 89
imp 123 5672
imp 312 5673
imp 5665 5674
all 5675
all 5676
spec 368 5 1977
spec 5677 1 5678
spec 366 17 5679
spec 5661 17 5680
mp 201 5681 1977
mp 284 5682 1977
spec 107 17 1977
mp 5651 5683 5684
subst 5642 1316 69 5647 5685
subst 5629 5630 70 5638 5686
intro 5687
intro 5688
gen 5689
gen 5690
gen 5691
mp 1487 5623 5692
intro 5693
mp 695 1977 1977
intro 5695
intro 5696
mp 1036 1977 5697
intro 5698
dne 5699
intro 5700
gen 5701
gen 5702
gen 5703
mp 1476 5694 5704
intro 5705
mp 1452 1977 1977
intro 5707
intro 5708
mp 1454 1977 5709
intro 5710
dne 5711
mp 1058 1977 1977
intro 5713
intro 5714
mp 1451 5712 5715
intro 5716
dne 5717
= 1115 17
imp 655 1344
all 5720
imp 5721 89
imp 288 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 655 1029
all 5731
imp 5732 89
imp 525 5733
imp 5734 89
imp 5735 89
imp 767 5736
imp 5737 89
imp 5738 89
all 5739
imp 1266 1029
all 5741
imp 5742 89
imp 525 5743
imp 5744 89
imp 5745 89
imp 655 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
spec 1243 17 1977
spec 5751 1 5752
= 1083 127
imp 1266 1344
all 5755
imp 5756 89
imp 457 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
= 458 17
imp 655 1425
all 5767
imp 5768 89
imp 1209 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
spec 5763 5 1977
mp 5766 1977 1977
s 1276
+ 5777 1
* 142 421
= 5778 5779
imp 5780 89
all 5781
imp 5782 89
= 1368 1081
imp 5784 89
all 5785
imp 5786 89
imp 5787 447
s 458
+ 5789 1
= 5790 69
imp 5791 89
all 5792
imp 5793 89
imp 5794 375
all 5795
spec 1417 5 1977
spec 5796 127 5797
spec 5788 142 5798
* 127 782
s 5800
+ 5801 1
= 5802 5
imp 5803 89
all 5804
imp 5805 89
* 1 421
= 1083 5807
spec 66 142 1977
spec 5808 127 5809
* 782 421
= 7 5811
imp 5812 89
all 5813
imp 5814 89
spec 5808 5 5809
= 1 5666
refl 458
law 5818
subst 5817 458 17 1977 5819
subst 5815 17 458 5820 1977
subst 5815 458 1318 5816 5821
subst 5806 448 5652 5810 5822
mp 5783 5799 5823
mp 1209 1977 5824
imp 5768 1343
imp 1343 5768
imp 5827 89
imp 5826 5828
imp 1266 1038
all 5830
imp 5831 89
imp 695 5832
imp 5833 89
imp 5834 89
imp 655 5835
imp 5836 89
imp 767 1343
imp 1266 5838
all 5839
imp 5840 1343
imp 1343 5840
imp 5842 89
imp 5841 5843
imp 5844 89
imp 5837 5845
= 59 789
imp 5847 89
all 5848
imp 5849 89
imp 5850 1029
all 5851
imp 5852 89
imp 525 5853
imp 5854 89
imp 5855 89
imp 1266 5856
imp 5857 89
imp 5850 1425
all 5859
imp 5860 1343
imp 1343 5860
imp 5862 89
imp 5861 5863
imp 5864 89
imp 5858 5865
all 5866
spec 1435 127 1977
spec 5867 5 5868
spec 5846 1 5869
mp 5738 5870 1977
mp 5827 1977 1977
intro 5872
intro 5873
mp 5829 5871 5874
intro 5875
dne 5876
imp 5320 89
all 5878
spec 213 142 1977
= 0 142
= 249 421
imp 5882 89
all 5883
imp 5884 89
= 0 1
imp 5886 89
imp 253 5887
spec 204 0 1977
spec 5888 142 5889
mp 5885 5890 1977
subst 4824 142 0 1977 5088
mp 5881 5891 5892
intro 5893
mp 371 5880 5894
= 5 51
* 51 208
= 236 5897
= 235 5897
= 17 51
imp 5899 5900
* 127 208
= 5902 236
imp 5903 464
all 5904
spec 244 5 1977
spec 5905 51 5906
spec 5901 1 5907
= 70 55
* 17 782
= 5910 1
* 782 17
= 5912 1
= 1 2140
spec 56 421 1977
refl 2111
law 5916
subst 5914 2111 421 5915 5917
* 782 1
= 5919 5811
imp 5920 89
all 5921
imp 5922 89
= 5919 142
imp 5924 89
all 5925
imp 5926 89
* 789 782
= 59 5928
imp 5929 89
all 5930
imp 5931 89
imp 655 5850
imp 5932 5933
all 5934
imp 5935 89
imp 5927 5936
imp 5937 89
imp 5938 89
imp 5923 5939
imp 5940 89
* 5912 1
= 5942 5811
imp 5943 89
all 5944
imp 5945 89
= 5942 142
imp 5947 89
all 5948
imp 5949 89
* 789 127
= 59 5951
imp 5952 89
all 5953
imp 5954 89
imp 655 5955
imp 5932 5956
all 5957
imp 5958 89
imp 5950 5959
imp 5960 89
imp 5961 89
imp 5946 5962
imp 5963 89
* 5951 1
= 5965 5928
imp 5966 89
all 5967
imp 5968 89
= 5965 421
imp 5970 89
all 5971
imp 5972 89
* 934 789
= 59 5974
imp 5975 89
all 5976
imp 5977 89
* 934 142
= 59 5979
imp 5980 89
all 5981
imp 5982 89
imp 1266 5983
imp 5978 5984
all 5985
imp 5986 89
imp 5973 5987
imp 5988 89
imp 5989 89
imp 5969 5990
imp 5991 89
imp 1266 525
imp 5978 5993
all 5994
imp 5995 89
imp 655 5996
imp 5997 89
imp 5998 89
imp 5932 5999
imp 6000 89
imp 6001 5913
imp 5992 6002
= 70 5974
imp 6004 89
all 6005
imp 6006 89
= 70 782
imp 6008 89
all 6009
imp 6010 89
* 1505 934
= 59 6012
imp 6013 89
all 6014
imp 6015 89
imp 5850 695
imp 6016 6017
all 6018
imp 6019 89
imp 6011 6020
imp 6021 89
imp 6022 89
imp 6007 6023
imp 6024 89
imp 5850 525
imp 6016 6026
all 6027
imp 6028 89
imp 1266 6029
imp 6030 89
imp 6031 89
imp 5978 6032
imp 6033 89
imp 6034 119
imp 6025 6035
all 6036
= 70 6012
imp 6038 89
all 6039
imp 6040 89
* 1512 1505
= 59 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 1307
all 6047
imp 6048 89
imp 1306 6049
imp 6050 89
imp 6051 89
imp 6041 6052
imp 6053 89
imp 6046 1038
all 6055
imp 6056 89
imp 695 6057
imp 6058 89
imp 6059 89
imp 6016 6060
imp 6061 89
imp 6062 119
imp 6054 6063
all 6064
all 6065
* 421 142
spec 1441 6067 1977
spec 6066 127 6068
spec 6037 1081 6069
spec 6003 421 6070
= 5965 5
imp 6072 89
all 6073
imp 6074 89
imp 525 5983
imp 5978 6076
all 6077
imp 6078 89
imp 6075 6079
imp 6080 89
imp 6081 89
imp 5969 6082
imp 6083 89
= 70 421
imp 6085 89
all 6086
imp 6087 89
imp 1266 1307
all 6089
imp 6090 89
imp 1306 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
= 496 782
imp 6097 89
all 6098
imp 6099 89
imp 5850 1267
all 6101
imp 6102 89
imp 1262 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
* 1323 1
* 5 782
= 6109 6110
imp 6111 89
all 6112
imp 6113 89
= 6109 1318
imp 6115 89
all 6116
imp 6117 89
* 17 789
= 59 6119
imp 6120 89
all 6121
imp 6122 89
imp 1280 1285
imp 6123 6124
all 6125
imp 6126 89
imp 6118 6127
imp 6128 89
imp 6129 89
imp 6114 6130
imp 6131 89
imp 6108 6132
= 70 789
imp 6134 89
all 6135
imp 6136 89
= 59 934
imp 6138 89
all 6139
imp 6140 89
imp 1266 695
imp 6141 6142
all 6143
imp 6144 89
imp 6088 6145
imp 6146 89
imp 6147 89
imp 6137 6148
imp 6149 89
* 5 789
= 1317 6151
imp 6152 89
all 6153
imp 6154 89
* 5 421
= 1317 6156
imp 6157 89
all 6158
imp 6159 89
* 17 934
= 59 6161
imp 6162 89
all 6163
imp 6164 89
= 59 5910
imp 6166 89
all 6167
imp 6168 89
imp 6169 1290
imp 6165 6170
all 6171
imp 6172 89
imp 6160 6173
imp 6174 89
imp 6175 89
imp 6155 6176
imp 6177 89
imp 6150 6178
all 6179
= 70 934
imp 6181 89
all 6182
imp 6183 89
= 59 1505
imp 6185 89
all 6186
imp 6187 89
imp 6188 1307
all 6189
imp 6190 89
imp 1306 6191
imp 6192 89
imp 6193 89
imp 6184 6194
imp 6195 89
* 5 934
= 1317 6197
imp 6198 89
all 6199
imp 6200 89
* 17 1505
= 59 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 1291
all 6207
imp 6208 89
imp 1327 6209
imp 6210 89
imp 6211 89
imp 6201 6212
imp 6213 89
imp 6196 6214
all 6215
all 6216
spec 1338 142 1977
spec 6217 17 6218
spec 6180 5 6219
spec 6133 421 6220
mp 6096 6221 1977
subst 6084 5666 127 1977 6222
mp 5964 6071 6223
mp 5941 6224 1977
subst 5913 421 2111 5918 6225
= 1 5912
* 1 782
= 5919 6228
spec 66 421 1977
spec 6229 5 6230
refl 1081
law 6232
subst 6227 1081 6156 6231 6233
subst 5911 1081 2111 6226 6234
subst 5909 421 208 1977 6235
mp 5898 5908 6236
mp 5896 1977 6237
intro 6238
gen 6239
mp 5879 5895 6240
intro 6241
dne 6242
mp 1343 5877 6243
mp 5768 5825 6244
intro 6245
mp 5771 5776 6246
intro 6247
mp 5774 5775 6248
intro 6249
mp 5765 1977 6250
intro 6251
gen 6252
mp 5740 5753 6253
intro 6254
dne 6255
mp 5730 1977 6256
intro 6257
gen 6258
mp 1057 5718 6259
intro 6260
dne 6261
intro 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 1472 5706 6268
intro 6269
imp 695 465
imp 1058 6271
spec 1421 5 1977
spec 6272 1 6273
mp 1226 1977 1977
intro 6275
intro 6276
mp 1228 1977 6277
intro 6278
dne 6279
mp 1223 1977 1977
intro 6281
intro 6282
mp 1225 6280 6283
intro 6284
dne 6285
spec 1222 5 6286
mp 1302 1977 1977
intro 6288
intro 6289
mp 1314 1977 6290
intro 6291
dne 6292
mp 1302 6287 6293
mp 1312 1977 1977
intro 6295
intro 6296
mp 1314 1977 6297
intro 6298
dne 6299
mp 1306 1977 1977
intro 6301
intro 6302
mp 1311 6300 6303
intro 6304
dne 6305
mp 1306 6294 6306
mp 264 6274 6307
mp 1309 1977 1977
intro 6309
intro 6310
mp 1311 6300 6311
intro 6312
dne 6313
spec 1308 1 6314
mp 767 1977 1977
intro 6316
intro 6317
mp 1228 1977 6318
intro 6319
dne 6320
mp 767 6315 6321
mp 1225 6280 5697
intro 6323
dne 6324
mp 695 6322 6325
mp 525 6308 6326
intro 6327
intro 6328
gen 6329
gen 6330
gen 6331
gen 6332
mp 1442 6270 6333
intro 6334
spec 1426 1 1977
mp 695 6336 5700
mp 1034 1977 1977
intro 6338
intro 6339
mp 1036 1977 6340
intro 6341
dne 6342
mp 525 1977 1977
intro 6344
intro 6345
mp 1033 6343 6346
intro 6347
dne 6348
mp 525 6337 6349
intro 6350
mp 1428 1977 6351
spec 1423 1 1977
mp 767 6315 1977
mp 695 6354 1977
subst 264 5 51 1977 6355
mp 1354 6353 6356
intro 6357
intro 6358
gen 6359
intro 6360
mp 1429 6352 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
mp 1436 6335 6367
intro 6368
spec 1421 1 1977
spec 1420 51 6370
mp 1354 6371 1977
spec 97 1 1977
mp 97 6372 6373
intro 6374
gen 6375
mp 1424 6369 6376
intro 6377
imp 560 465
imp 136 6379
spec 229 5 1977
spec 6380 1 6381
imp 207 136
imp 1058 6383
spec 267 5 1977
spec 6384 1 6385
mp 264 6386 1977
mp 207 6387 1977
mp 123 6382 6388
spec 267 1 1977
spec 266 5 6390
mp 525 6391 1977
mp 339 6392 1977
mp 219 6389 6393
mp 119 1977 6394
intro 6395
subst 1010 5 0 1977 4166
subst 119 0 5 6397 1977
intro 6398
= 48 17
imp 6400 89
all 6401
imp 6402 89
spec 521 5 1977
subst 695 1 0 1977 1977
mp 6403 6404 6405
mp 279 6399 6406
subst 1684 1 5 6407 5310
mp 119 1977 6408
intro 6409
mp 207 6396 6410
intro 6411
dne 6412
mp 119 1977 6413
intro 6414
subst 1684 1 0 1977 5310
subst 465 0 1 6416 1977
intro 6417
spec 521 1 1977
subst 525 5 0 1977 1977
mp 520 6419 6420
mp 206 6418 6421
mp 119 1977 6422
intro 6423
mp 339 6415 6424
intro 6425
dne 6426
intro 6427
intro 6428
gen 6429
gen 6430
mp 1422 6378 6431
intro 6432
imp 316 89
imp 564 272
spec 349 5 1977
spec 6435 17 6436
= 1368 163
imp 6438 89
all 6439
imp 6440 89
spec 196 70 1977
= 273 163
imp 6443 89
all 6444
imp 6445 89
= 358 289
imp 6447 89
all 6448
imp 6449 89
= 290 5
imp 6451 89
all 6452
imp 6453 89
= 358 5
imp 6455 89
all 6456
imp 6457 89
imp 6454 6458
imp 6450 6459
* 421 127
s 6461
+ 6462 1
= 6463 17
imp 6464 89
all 6465
imp 6466 89
= 6463 5
imp 6468 89
all 6469
imp 6470 89
imp 123 6471
imp 6467 6472
all 6473
spec 140 681 1977
spec 6474 59 6475
spec 6460 70 6476
mp 1410 6477 1977
= 128 142
imp 6479 89
all 6480
imp 6481 89
= 290 458
imp 6483 89
all 6484
imp 6485 89
imp 123 6486
imp 6482 6487
= 143 421
imp 6489 89
all 6490
imp 6491 89
= 162 1081
imp 6493 89
all 6494
imp 6495 89
imp 123 6496
imp 6492 6497
all 6498
= 3900 127
imp 6500 89
all 6501
imp 6502 89
+ 5666 1
= 6504 163
imp 6505 89
all 6506
imp 6507 89
imp 123 6508
imp 6503 6509
all 6510
all 6511
spec 172 5 1977
spec 6512 17 6513
spec 6499 1 6514
spec 6488 1 6515
mp 316 6516 1977
spec 107 1 1977
mp 107 6517 6518
mp 6446 6478 6519
mp 6441 6442 6520
intro 6521
mp 6434 6437 6522
intro 6523
gen 6524
gen 6525
gen 6526
mp 1418 6433 6527
intro 6528
= 7 5652
imp 6530 89
all 6531
imp 6532 89
s 1281
+ 6534 1
= 6535 163
imp 6536 89
all 6537
imp 6538 89
imp 880 6539
imp 647 6540
imp 2607 6541
= 1478 458
imp 6543 89
all 6544
imp 6545 89
imp 123 6546
imp 312 6547
imp 1555 6548
all 6549
spec 368 1 1977
spec 367 5 6551
spec 6550 17 6552
spec 6542 17 6553
mp 347 6554 1977
mp 284 6555 1977
mp 5651 6556 5684
subst 6533 5630 70 5638 6557
subst 6458 1316 69 5647 6558
mp 1372 1977 6559
= 59 6067
imp 6561 89
all 6562
imp 6563 89
= 59 6461
imp 6565 89
all 6566
imp 6567 89
imp 6568 525
imp 6564 6569
all 6570
imp 6571 89
imp 1388 6572
imp 6573 89
imp 6574 89
imp 1384 6575
imp 6576 89
* 17 51
spec 53 17 1977
= 55 127
imp 6580 89
all 6581
imp 6582 89
imp 695 1354
imp 767 6584
all 6585
imp 6586 89
imp 1350 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
* 5 51
* 6593 1
= 6594 1323
imp 6595 89
all 6596
imp 6597 89
= 6594 1316
imp 6599 89
all 6600
imp 6601 89
= 59 6578
imp 6603 89
all 6604
imp 6605 89
imp 1290 6606
imp 1285 6607
all 6608
imp 6609 89
imp 6602 6610
imp 6611 89
imp 6612 89
imp 6598 6613
imp 6614 89
imp 6592 6615
imp 6169 1291
all 6617
imp 6618 89
imp 1327 6619
imp 6620 89
imp 6621 89
imp 6160 6622
imp 6623 89
imp 6096 6624
all 6625
all 6626
spec 1338 5 1977
spec 6627 1 6628
spec 1336 51 6629
spec 6616 17 6630
imp 767 1355
all 6632
imp 6633 89
imp 97 6634
imp 6635 89
imp 6636 89
imp 6583 6637
imp 6638 89
imp 1457 6639
spec 1365 5 1977
spec 6640 1 6641
mp 1346 6642 1977
mp 1363 6631 6643
subst 6577 6578 17 6579 6644
mp 1397 6560 6645
intro 6646
intro 6647
intro 6648
intro 6649
gen 6650
gen 6651
gen 6652
mp 1406 6529 6653
intro 6654
spec 97 5 1977
mp 1350 1977 6656
mp 97 1977 6373
spec 1341 1 1977
spec 1340 51 6659
mp 695 6336 1977
mp 525 6661 1977
mp 1343 6660 6662
intro 6663
intro 6664
gen 6665
mp 1357 6658 6666
intro 6667
mp 1360 6657 6668
intro 6669
intro 6670
gen 6671
gen 6672
mp 1366 6655 6673
intro 6674
spec 92 5 1977
subst 1058 5 1 1977 6676
intro 6677
gen 6678
gen 6679
mp 1342 6675 6680
intro 6681
* 1286 1
= 6683 69
imp 6684 89
all 6685
imp 6686 89
imp 1058 6687
spec 968 1 1977
spec 967 5 6689
spec 6688 127 6690
mp 1302 6691 6293
mp 1322 1977 6692
spec 6688 17 6690
mp 1306 6694 6306
mp 1327 1977 6695
= 1115 782
imp 6697 89
all 6698
imp 6699 89
= 1115 421
imp 6701 89
all 6702
imp 6703 89
imp 1266 655
imp 5850 6705
all 6706
imp 6707 89
imp 6704 6708
imp 6709 89
imp 6710 89
imp 6700 6711
imp 6712 89
= 59 5800
imp 6714 89
all 6715
imp 6716 89
* 127 421
= 59 6718
imp 6719 89
all 6720
imp 6721 89
= 59 5652
imp 6723 89
all 6724
imp 6725 89
imp 6722 6726
imp 6717 6727
imp 6713 6728
= 1083 789
imp 6730 89
all 6731
imp 6732 89
= 1083 782
imp 6734 89
all 6735
imp 6736 89
imp 5850 1266
imp 6141 6738
all 6739
imp 6740 89
imp 6737 6741
imp 6742 89
imp 6743 89
imp 6733 6744
imp 6745 89
imp 6169 1280
imp 6123 6747
imp 6746 6748
all 6749
= 496 934
imp 6751 89
all 6752
imp 6753 89
= 496 789
imp 6755 89
all 6756
imp 6757 89
imp 6141 767
imp 6188 6759
all 6760
imp 6761 89
imp 6758 6762
imp 6763 89
imp 6764 89
imp 6754 6765
imp 6766 89
imp 6123 1290
imp 6165 6768
imp 6767 6769
all 6770
all 6771
= 496 1505
imp 6773 89
all 6774
imp 6775 89
= 59 1512
imp 6777 89
all 6778
imp 6779 89
imp 6780 1267
all 6781
imp 6782 89
imp 1262 6783
imp 6784 89
imp 6785 89
imp 6776 6786
imp 6787 89
imp 6788 6207
all 6789
all 6790
all 6791
spec 1297 142 1977
spec 6792 127 6793
spec 6772 17 6794
spec 6750 5 6795
spec 6729 1 6796
mp 1275 6797 1977
mp 1280 6798 1977
mp 1285 6799 1977
intro 6800
intro 6801
gen 6802
mp 1328 6696 6803
intro 6804
mp 1331 6693 6805
intro 6806
intro 6807
gen 6808
gen 6809
gen 6810
gen 6811
mp 1339 6682 6812
intro 6813
* 142 789
= 59 6815
imp 6816 89
all 6817
imp 6818 89
* 142 782
= 59 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 525
imp 6819 6825
all 6826
imp 6827 89
imp 6722 6828
imp 6829 89
imp 6830 89
imp 6717 6831
imp 6832 89
imp 6833 89
all 6834
* 421 934
= 59 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 1029
all 6841
imp 6842 89
imp 525 6843
imp 6844 89
imp 6845 89
imp 6819 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
spec 1243 1318 1977
spec 6851 1323 6852
= 70 5652
imp 6854 89
all 6855
imp 6856 89
= 496 6718
imp 6858 89
all 6859
imp 6860 89
= 496 5800
imp 6862 89
all 6863
imp 6864 89
mp 6830 1977 1977
intro 6866
intro 6867
mp 6832 1977 6868
intro 6869
dne 6870
mp 6827 1977 1977
intro 6872
intro 6873
mp 6829 6871 6874
intro 6875
dne 6876
spec 6826 17 6877
= 1276 1276
spec 6863 421 1977
refl 1276
law 6881
mp 6879 6880 6882
intro 6883
mp 6865 6878 6884
= 1281 1281
spec 6859 142 1977
refl 1281
law 6888
mp 6886 6887 6889
intro 6890
mp 6861 6885 6891
= 496 5779
imp 6893 89
all 6894
imp 6895 89
= 70 5779
imp 6897 89
all 6898
imp 6899 89
= 1115 5
imp 6901 89
all 6902
imp 6903 89
imp 1058 6904
imp 1140 6905
= 1083 17
imp 6907 89
all 6908
imp 6909 89
= 1083 5
imp 6911 89
all 6912
imp 6913 89
imp 264 6914
imp 6910 6915
all 6916
spec 1248 17 1977
spec 6917 5 6918
spec 6906 5652 6919
= 496 6820
imp 6921 89
all 6922
imp 6923 89
= 496 6815
imp 6925 89
all 6926
imp 6927 89
* 421 789
= 59 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 695
imp 6840 6934
= 70 6820
imp 6936 89
all 6937
imp 6938 89
all 6935
imp 6940 89
imp 6939 6941
= 70 6815
imp 6943 89
all 6944
imp 6945 89
imp 6942 89
imp 6947 89
imp 6946 6948
mp 6947 1977 1977
intro 6950
intro 6951
mp 6949 1977 6952
intro 6953
dne 6954
mp 6940 1977 1977
intro 6956
intro 6957
mp 6942 6955 6958
intro 6959
dne 6960
spec 6935 17 6961
mp 6928 6962 1977
mp 6924 6963 1977
mp 500 6920 6964
* 421 782
= 59 6966
imp 6967 89
all 6968
imp 6969 89
* 5666 1
= 6971 1081
imp 6972 89
all 6973
imp 6974 89
imp 264 6975
* 782 5
= 5942 6977
imp 6978 89
all 6979
imp 6980 89
imp 264 6981
all 6982
spec 968 127 1977
spec 6983 1 6984
spec 6976 142 6985
mp 6743 1977 1977
intro 6987
intro 6988
mp 6745 1977 6989
intro 6990
dne 6991
mp 6740 1977 1977
intro 6993
intro 6994
mp 6742 6992 6995
intro 6996
dne 6997
spec 6739 1 6998
* 458 1
= 7000 6815
imp 7001 89
all 7002
imp 7003 89
imp 1203 89
imp 6975 264
imp 371 7006
= 421 0
imp 7008 89
imp 6981 264
imp 7009 7010
all 7011
spec 1253 127 1977
spec 7012 1 7013
spec 7007 782 7014
mp 7005 7015 1977
= 1 458
refl 496
law 7018
subst 7017 496 5 1977 7019
mp 6946 1977 1977
intro 7021
intro 7022
mp 6949 1977 7023
intro 7024
dne 7025
subst 6840 5 496 7020 7026
mp 7004 7016 7027
mp 5850 6999 7028
= 7000 6820
imp 7030 89
all 7031
imp 7032 89
spec 7007 421 7014
mp 7005 7034 1977
mp 6939 1977 1977
intro 7036
intro 7037
mp 6942 6955 7038
intro 7039
dne 7040
subst 6933 5 496 7020 7041
mp 7033 7035 7042
mp 1266 7029 7043
mp 655 6986 7044
subst 6970 496 5 1977 7045
mp 6900 6965 7046
mp 6896 1977 7047
intro 7048
gen 7049
mp 1057 6892 7050
intro 7051
dne 7052
mp 6857 1977 7053
intro 7054
gen 7055
mp 6835 6853 7056
intro 7057
dne 7058
mp 1290 1977 7059
intro 7060
= 1 1286
= 5632 0
spec 49 17 1977
subst 7063 0 5 6397 7064
refl 1316
law 7066
subst 7062 1316 0 7065 7067
spec 102 1 1977
subst 264 0 1316 7068 7069
mp 1290 1977 7070
intro 7071
mp 339 7061 7072
intro 7073
dne 7074
intro 7075
intro 7076
intro 7077
gen 7078
gen 7079
gen 7080
gen 7081
gen 7082
mp 1298 6814 7083
intro 7084
spec 498 1 1977
= 142 208
imp 7087 89
all 7088
spec 213 127 1977
mp 7005 7090 1977
= 163 17
* 163 208
= 7093 235
* 161 208
= 7095 5902
= 161 127
imp 7096 7097
* 6461 208
= 7099 236
= 6461 5
imp 7100 7101
all 7102
spec 244 163 1977
spec 7103 17 7104
spec 7098 1 7105
* 161 1
= 7107 496
* 161 421
= 7109 1
* 448 5
* 6067 17
= 7112 1
spec 5808 17 5809
subst 7113 161 1281 7114 1977
* 5 5652
= 1 7112
* 5652 5
* 5779 17
= 7119 1
* 127 1318
* 142 1276
= 7122 1
* 1323 142
* 1281 1
* 17 1115
= 7125 7126
* 163 1
* 127 59
= 7128 7129
all 7130
spec 86 5 1977
spec 7131 127 7132
spec 7127 142 7133
* 163 142
= 7109 5807
* 1 142
= 1115 7137
spec 66 127 1977
spec 7138 5 7139
refl 7135
law 7141
subst 7136 163 1323 7140 7142
= 1 7109
* 142 70
= 7107 7145
* 1081 1
* 421 59
= 7147 7148
all 7149
spec 86 127 1977
spec 7150 5 7151
spec 7146 142 7152
subst 7144 7135 7121 7153 7142
subst 7123 7135 7124 7143 7154
subst 7123 7124 7116 7134 7155
* 127 458
* 142 5666
= 7158 1115
refl 7157
law 7160
subst 7159 458 1318 5816 7161
* 5779 1
* 142 1083
= 7163 7164
spec 7150 142 7151
spec 7165 5 7166
subst 7120 7157 7121 7162 7167
subst 7120 7121 7116 7156 7168
= 7112 5630
refl 7111
law 7171
subst 7170 448 5652 5810 7172
subst 7113 7118 7116 7169 7173
subst 7117 7111 7116 7174 7172
subst 7110 7124 7116 7134 7143
subst 7110 7116 7111 7175 7176
subst 7110 7111 1281 7115 7177
subst 7108 142 208 1977 7178
mp 7094 7106 7179
mp 7092 1977 7180
intro 7181
gen 7182
mp 7089 7091 7183
intro 7184
dne 7185
mp 261 7086 7186
intro 7187
mp 500 1977 7188
intro 7189
gen 7190
mp 964 1977 7191
intro 7192
dne 7193
intro 7194
intro 7195
gen 7196
gen 7197
gen 7198
mp 1254 7085 7199
intro 7200
imp 5719 89
all 7202
imp 7203 89
imp 5754 89
all 7205
imp 7206 89
* 142 59
= 7208 17
spec 7205 59 1977
* 421 69
= 7211 1
* 5666 5
= 7213 1
= 7213 64
refl 7000
law 7216
subst 7215 458 127 1977 7217
subst 7214 496 17 1977 7218
= 1 7213
* 421 70
= 6971 7221
* 6977 1
* 782 59
= 7223 7224
all 7225
spec 86 142 1977
spec 7226 5 7227
spec 7222 1 7228
subst 7220 7000 7208 7229 7217
subst 7212 7000 17 7219 7230
mp 7209 7210 7231
intro 7232
mp 7207 1977 7233
intro 7234
gen 7235
mp 499 1977 7236
intro 7237
dne 7238
mp 7204 1977 7239
intro 7240
gen 7241
mp 499 1977 7242
intro 7243
dne 7244
intro 7245
intro 7246
gen 7247
gen 7248
gen 7249
mp 1249 7201 7250
intro 7251
imp 5740 89
imp 5651 7253
= 25 142
imp 7255 89
all 7256
imp 7257 89
imp 7258 1238
all 7259
spec 1241 5 1977
spec 7260 5 7261
spec 7254 1 7262
mp 2048 7263 2050
gen 7264
gen 7265
mp 1244 7252 7266
intro 7267
= 25 442
imp 7269 89
all 7270
imp 7271 89
imp 7272 1238
all 7273
all 7274
imp 1241 7275
all 7276
= 25 0
imp 7278 89
all 7279
imp 7280 89
imp 7281 1238
all 7282
all 7283
ind 1241
imp 695 975
all 7286
imp 7287 89
imp 92 7288
imp 7289 89
imp 7290 89
imp 525 7291
imp 7292 89
spec 1236 1 1977
= 70 17
imp 7295 89
all 7296
imp 7297 89
imp 695 695
imp 525 7299
all 7300
imp 7301 89
imp 7298 7302
imp 7303 89
imp 7304 89
imp 264 7305
imp 7306 89
spec 973 5 1977
mp 7281 7308 1977
subst 1010 5 0 7309 4166
spec 983 1 1977
subst 7307 0 5 7310 7311
mp 7293 7294 7312
intro 7313
intro 7314
gen 7315
gen 7316
mp 7284 7285 7317
imp 278 1684
= 993 17
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 272 7324
imp 7325 89
imp 284 7326
imp 7327 89
imp 7319 7328
imp 7329 89
imp 7330 89
all 7331
spec 1027 1 1977
spec 1026 5 7333
imp 1229 89
all 7335
imp 7336 89
imp 1166 89
all 7338
= 25 421
imp 7340 89
all 7341
imp 7342 89
imp 7343 1238
= 25 782
imp 7345 89
all 7346
imp 7347 89
imp 7348 1238
all 7349
spec 7350 1 1977
spec 7344 17 7351
= 7 351
imp 7353 89
all 7354
imp 7355 89
spec 555 1 1977
spec 554 127 7357
= 128 351
imp 7359 89
all 7360
imp 7361 89
imp 880 201
imp 1209 7363
= 443 5
imp 7365 89
all 7366
imp 7367 89
imp 123 7368
imp 1414 7369
all 7370
spec 140 208 1977
spec 7371 17 7372
spec 7364 442 7373
mp 7327 1977 1977
intro 7375
intro 7376
mp 7329 1977 7377
intro 7378
dne 7379
= 0 17
imp 7381 89
= 2 127
imp 7383 89
all 7384
imp 7385 89
imp 5887 253
imp 112 7387
spec 225 0 1977
spec 7388 17 7389
spec 112 17 1977
mp 7386 7390 7391
refl 0
law 7393
subst 206 0 17 1977 7394
mp 278 1977 7395
intro 7396
mp 7382 7392 7397
mp 284 7380 7398
mp 272 1977 1977
intro 7400
intro 7401
mp 7325 7399 7402
intro 7403
dne 7404
mp 272 7374 7405
mp 7362 7406 1977
mp 7356 7358 7407
mp 651 7352 7408
imp 1266 1150
all 7410
imp 7411 89
imp 767 7412
imp 7413 89
imp 7414 89
imp 655 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
spec 7418 1 1977
imp 370 1855
+ 1083 127
= 7423 142
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 447 7428
imp 7429 89
imp 5885 7430
imp 7431 89
imp 7422 7432
imp 7433 89
imp 767 5993
all 7435
imp 7436 89
imp 655 7437
imp 7438 89
imp 7439 89
imp 695 7440
imp 7441 89
imp 7442 7417
imp 7434 7443
= 5 142
imp 7008 7445
= 249 782
imp 7447 89
all 7448
imp 7449 89
+ 5919 17
= 7451 421
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 927 7456
imp 7457 89
imp 7450 7458
imp 7459 89
imp 7446 7460
imp 7461 89
imp 695 6026
all 7463
imp 7464 89
imp 1266 7465
imp 7466 89
imp 7467 89
imp 525 7468
imp 7469 89
imp 5850 5993
all 7471
imp 7472 89
imp 655 7473
imp 7474 89
imp 7475 89
imp 1266 7476
imp 7477 89
imp 7470 7478
imp 7462 7479
all 7480
= 782 0
imp 7482 1204
= 249 789
imp 7484 89
all 7485
imp 7486 89
= 184 789
imp 7488 89
all 7489
imp 7490 89
* 789 1
+ 7492 17
= 7493 127
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
imp 7487 7500
imp 7501 89
imp 7483 7502
imp 7503 89
imp 6141 525
imp 695 7505
all 7506
imp 7507 89
imp 5850 7508
imp 7509 89
imp 7510 89
imp 525 7511
imp 7512 89
imp 6141 1038
all 7514
imp 7515 89
imp 695 7516
imp 7517 89
imp 7518 89
imp 5850 7519
imp 7520 89
imp 7513 7521
imp 7504 7522
all 7523
all 7524
spec 1234 127 1977
spec 7525 17 7526
spec 7481 5 7527
spec 7444 1 7528
mp 1221 7529 1977
mp 1166 7530 1977
mp 1229 7421 7531
intro 7532
mp 7420 1977 7533
intro 7534
gen 7535
mp 7339 7409 7536
intro 7537
dne 7538
mp 7337 1977 7539
intro 7540
gen 7541
mp 7332 7334 7542
intro 7543
dne 7544
mp 1238 1977 7545
intro 7546
subst 7307 0 5 6397 7311
mp 7293 7294 7548
intro 7549
mp 1238 1977 7550
intro 7551
mp 339 7547 7552
intro 7553
dne 7554
intro 7555
gen 7556
gen 7557
intro 7558
gen 7559
mp 7277 7318 7560
mp 1242 7268 7561
intro 7562
imp 655 5993
all 7564
imp 7565 89
imp 655 7566
imp 7567 89
imp 7568 89
imp 767 7569
imp 7570 89
imp 7571 7417
imp 695 5993
all 7573
imp 7574 89
imp 655 7575
imp 7576 89
imp 7577 89
imp 525 7578
imp 7579 89
imp 5748 7580
all 7581
spec 1049 17 1977
spec 7582 127 7583
spec 7572 1 7584
+ 142 1083
= 1092 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
+ 142 6977
+ 421 5919
= 7594 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7442 7571
imp 7602 7603
* 789 5
+ 421 7605
+ 127 7492
= 7606 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 655 6026
all 7615
imp 7616 89
imp 1266 7617
imp 7618 89
imp 7619 89
imp 767 7620
imp 7621 89
imp 7622 7470
imp 7614 7623
all 7624
* 934 5
+ 142 7626
* 934 1
+ 127 7628
= 7627 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 767 7505
all 7637
imp 7638 89
imp 5850 7639
imp 7640 89
imp 7641 89
imp 695 7642
imp 7643 89
imp 7644 7513
imp 7636 7645
all 7646
all 7647
spec 1171 127 1977
spec 7648 5 7649
spec 7625 17 7650
spec 7604 1 7651
imp 370 991
+ 1083 5
= 7654 142
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 457 7659
imp 7660 89
imp 5885 7661
imp 7662 89
imp 7653 7663
imp 7664 89
+ 17 6977
= 7666 7595
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7665 7673
imp 279 5121
= 1012 421
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 347 7680
imp 7681 89
imp 312 7682
imp 7683 89
imp 7675 7684
imp 7685 89
+ 782 496
= 1069 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7686 7694
all 7695
spec 1201 17 1977
spec 7696 127 7697
spec 7674 5 7698
mp 1221 7699 1977
mp 7593 7652 7700
mp 1166 7701 1977
mp 1158 7585 7702
intro 7703
intro 7704
gen 7705
gen 7706
gen 7707
gen 7708
mp 1235 7563 7709
intro 7710
imp 489 89
all 7712
= 273 421
imp 7714 89
imp 272 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 312 7720
imp 7721 89
imp 317 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
spec 1176 17 1977
spec 7727 5 7728
+ 421 1115
= 1114 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
spec 7735 1 1977
+ 5 70
* 17 0
+ 127 7740
= 7739 7741
spec 1193 0 1977
= 1069 1
+ 163 17
= 7745 1
* 127 0
+ 142 7747
= 1 7748
= 7748 1
= 7748 143
mul0 17
law 7752
refl 7741
law 7754
subst 7751 7740 0 7753 7755
subst 7750 5467 127 5473 7756
subst 7749 7741 127 7757 7755
= 5 127
imp 278 7759
+ 496 17
= 7761 142
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 2607 7766
imp 7767 89
imp 284 7768
imp 7769 89
imp 7760 7770
imp 7771 89
imp 1203 279
= 162 421
imp 7774 89
imp 457 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 647 7780
imp 7781 89
imp 7773 7782
imp 7783 89
imp 1203 5121
+ 1115 5
= 7786 421
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 288 7791
imp 7792 89
imp 647 7793
imp 7794 89
imp 7785 7795
imp 7796 89
imp 7797 479
imp 7784 7798
imp 370 279
= 7 782
imp 7801 89
all 7802
imp 7803 89
= 6504 782
imp 7805 89
imp 7804 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 5885 7811
imp 7812 89
imp 7800 7813
imp 7814 89
imp 370 4824
= 7654 782
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 457 7821
imp 7822 89
imp 5885 7823
imp 7824 89
imp 7816 7825
imp 7826 89
imp 7827 460
imp 7815 7828
all 7829
= 290 789
imp 7831 89
imp 288 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 284 7837
imp 7838 89
imp 280 7839
imp 7840 89
imp 278 4523
= 993 789
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 272 7847
imp 7848 89
imp 284 7849
imp 7850 89
imp 7842 7851
imp 7852 89
= 273 782
imp 7853 7854
imp 7841 7855
all 7856
all 7857
spec 1189 127 1977
spec 7858 17 7859
spec 7830 1 7860
spec 7799 5 7861
mp 489 7862 1977
mp 7772 7863 1977
subst 7746 127 7741 7758 7864
+ 5630 5
= 1 7745
= 7745 42
refl 1012
law 7869
subst 7868 70 5630 5635 7870
subst 7867 1012 7866 7871 7870
+ 5 5630
spec 5528 5630 5529
= 1069 25
refl 7739
law 7876
subst 7875 70 5630 5635 7877
subst 7744 7873 7866 7874 7878
subst 7744 7866 1012 7872 7879
subst 7744 1012 7741 7865 7880
mp 7742 7743 7881
intro 7882
mp 1195 7738 7883
intro 7884
mp 7737 1977 7885
intro 7886
gen 7887
mp 7713 7729 7888
intro 7889
dne 7890
intro 7891
gen 7892
gen 7893
gen 7894
mp 1202 7711 7895
intro 7896
imp 1203 278
+ 448 1
= 7899 421
imp 7900 89
imp 457 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 647 7906
imp 7907 89
imp 7898 7908
imp 7909 89
imp 7797 294
imp 7910 7911
imp 647 7912
imp 7827 463
imp 7815 7914
imp 5885 7915
all 7916
imp 7854 89
imp 272 7918
imp 7919 89
imp 7853 7920
imp 7841 7921
imp 284 7922
all 7923
all 7924
spec 1183 127 1977
spec 7925 17 7926
spec 7917 5 7927
spec 7913 1 7928
mp 284 7929 7398
mp 301 7930 1977
mp 1004 7931 1977
mp 274 1977 1977
intro 7933
intro 7934
mp 276 7932 7935
intro 7936
dne 7937
mp 274 1977 7938
intro 7939
= 720 1
mp 992 1977 1977
intro 7942
intro 7943
mp 1003 1977 7944
intro 7945
dne 7946
mp 278 7947 1977
spec 3 1 1977
= 720 13
= 289 1
* 0 5
spec 49 5 1977
= 289 5630
subst 7954 17 0 1977 5646
subst 7951 7952 0 7953 7955
refl 273
law 7957
subst 7950 69 0 7956 7958
subst 7941 2 1 7949 7959
subst 7941 1 127 7948 7960
mp 274 1977 7961
intro 7962
mp 307 7940 7963
intro 7964
dne 7965
intro 7966
intro 7967
gen 7968
gen 7969
gen 7970
gen 7971
mp 1190 7897 7972
intro 7973
mp 298 1977 1977
intro 7975
intro 7976
mp 300 1977 7977
intro 7978
dne 7979
mp 284 7980 1977
= 720 142
imp 7982 89
imp 1209 7983
imp 7984 89
= 1210 421
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 1209 7990
imp 7991 89
imp 447 7987
imp 7993 89
+ 6067 1
= 7995 782
imp 7996 89
imp 7804 7997
imp 7998 89
= 127 1
imp 1204 89
imp 8000 8001
+ 448 5
= 8003 421
imp 8004 89
imp 781 8005
imp 8006 89
+ 6067 17
= 8008 782
imp 8009 89
imp 2611 8010
imp 8011 89
+ 1081 1
= 8013 782
imp 8014 89
imp 7804 8015
imp 8016 89
= 142 5
imp 8018 466
imp 8019 89
imp 8017 8020
imp 8012 8021
+ 5811 127
= 8023 789
imp 8024 89
imp 4324 8025
imp 8026 89
= 7 789
imp 8028 89
all 8029
imp 8030 89
+ 6977 1
= 8032 789
imp 8033 89
imp 8031 8034
imp 8035 89
= 421 5
imp 8000 89
imp 8037 8038
imp 8039 89
imp 8036 8040
imp 8027 8041
all 8042
+ 5928 17
= 8044 934
imp 8045 89
imp 2408 8046
imp 8047 89
= 7 934
imp 8049 89
all 8050
imp 8051 89
+ 7605 1
= 8053 934
imp 8054 89
imp 8052 8055
imp 8056 89
= 782 5
imp 8058 466
imp 8059 89
imp 8057 8060
imp 8048 8061
all 8062
all 8063
= 443 1505
imp 8065 89
all 8066
imp 8067 89
* 934 127
+ 8069 17
= 8070 1505
imp 8071 89
imp 8068 8072
imp 8073 89
= 7 1505
imp 8075 89
all 8076
imp 8077 89
+ 7626 1
= 8079 1505
imp 8080 89
imp 8078 8081
imp 8082 89
imp 8083 468
imp 8074 8084
all 8085
all 8086
all 8087
= 449 1512
imp 8089 89
imp 447 8090
imp 8091 89
= 459 1512
imp 8093 89
imp 457 8094
imp 8095 89
imp 8096 468
imp 8092 8097
all 8098
all 8099
all 8100
all 8101
spec 475 421 1977
spec 8102 142 8103
spec 8088 127 8104
spec 8064 5 8105
spec 8043 1 8106
spec 8022 17 8107
mp 8007 8108 1977
mp 7994 8109 1977
mp 1204 1977 1977
intro 8111
intro 8112
mp 8002 8110 8113
intro 8114
dne 8115
subst 7999 5 17 8116 1977
intro 8117
mp 447 1977 1977
mp 7986 8119 1977
intro 8120
mp 7994 8118 8121
mp 453 1977 8122
intro 8123
gen 8124
mp 7988 1977 8125
intro 8126
dne 8127
intro 8128
mp 7989 1977 1977
intro 8130
intro 8131
mp 7991 1977 8132
intro 8133
dne 8134
mp 7989 8129 8135
intro 8136
mp 1209 1977 1977
intro 8138
intro 8139
mp 7991 1977 8140
intro 8141
dne 8142
mp 1209 8137 8143
intro 8144
imp 1203 7445
imp 647 7992
imp 8147 89
imp 8146 8148
mp 8147 1977 1977
intro 8150
intro 8151
mp 8149 1977 8152
intro 8153
dne 8154
mp 647 8155 1977
mp 7992 8145 8156
intro 8157
mp 291 1977 1977
intro 8159
intro 8160
mp 293 1977 8161
intro 8162
dne 8163
mp 291 8158 8164
intro 8165
mp 288 1977 1977
intro 8167
intro 8168
mp 293 1977 8169
intro 8170
dne 8171
mp 288 8166 8172
intro 8173
mp 294 8174 1977
mp 7985 1977 8175
intro 8176
gen 8177
mp 296 7981 8178
intro 8179
dne 8180
intro 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
mp 1184 7974 8188
intro 8189
= 273 142
imp 8191 89
imp 272 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 253 8200
spec 989 5 1977
spec 8201 1 8202
spec 7388 1 7389
spec 112 1 1977
mp 112 8204 8205
subst 206 0 1 1977 7394
mp 206 1977 8207
intro 8208
mp 5887 8206 8209
mp 253 8203 8210
imp 7713 89
imp 1203 206
imp 463 89
all 8214
imp 8215 89
imp 647 8216
imp 8217 89
imp 8213 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
spec 8221 5 1977
imp 294 7910
imp 463 7815
all 8226
imp 7920 7841
all 8228
all 8229
spec 305 127 1977
spec 8230 17 8231
spec 8227 5 8232
spec 8225 1 8233
mp 277 8234 1977
mp 301 8224 8235
intro 8236
mp 8223 1977 8237
intro 8238
gen 8239
mp 319 1977 8240
intro 8241
dne 8242
mp 8212 1977 8243
intro 8244
gen 8245
mp 986 8211 8246
intro 8247
dne 8248
mp 1175 1977 8249
intro 8250
= 0 0
imp 206 8252
* 5 0
+ 8254 1
= 8255 17
imp 8256 89
imp 347 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 253 8262
imp 8263 89
imp 8253 8264
imp 8265 89
spec 1173 0 1977
intro 7394
mp 8253 1977 8268
spec 5888 1 5889
mp 253 8270 1977
mp 5886 8271 6416
intro 8272
dne 8273
intro 8274
mp 8263 8269 8275
intro 8276
mp 8266 8267 8277
intro 8278
mp 1175 1977 8279
intro 8280
mp 207 8251 8281
intro 8282
dne 8283
gen 8284
gen 8285
mp 1177 8190 8286
intro 8287
+ 127 69
+ 0 70
= 8289 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
spec 1079 1 1977
spec 1078 5 8298
+ 142 69
= 8300 8290
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
+ 142 70
= 8289 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
+ 142 163
+ 421 496
= 8316 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
+ 421 163
+ 17 496
= 8325 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
= 8316 8326
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8333 8340
imp 8324 8341
+ 421 458
= 8343 1125
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 8343 1116
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 1123 8357
imp 8350 8358
all 8359
spec 1112 1 1977
spec 1111 5 8361
spec 8360 17 8362
spec 8342 0 8363
+ 127 70
= 8300 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
= 1069 8317
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8333 8379
spec 1135 1 1977
spec 1134 17 8381
spec 8380 5 8382
+ 421 6977
+ 17 5919
= 8384 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 8333
imp 6088 8393
+ 127 7605
+ 17 7492
= 8395 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 1123
imp 6100 8404
all 8405
spec 1145 1 1977
spec 1144 127 8407
spec 8406 17 8408
spec 8394 5 8409
mp 1155 1977 1977
intro 8411
intro 8412
mp 1157 1977 8413
intro 8414
dne 8415
mp 1154 8416 6318
intro 8417
dne 8418
mp 767 8410 8419
mp 1091 8420 1977
mp 8372 8383 8421
mp 8315 8364 8422
spec 1148 1 1977
spec 1147 17 8424
mp 1157 1977 5697
intro 8426
dne 8427
mp 695 8425 8428
mp 8307 8423 8429
mp 8297 8299 8430
mp 525 1977 8431
mp 767 1977 8419
imp 655 6142
all 8434
imp 8435 89
imp 6088 8436
imp 8437 89
imp 8438 89
imp 1302 8439
mp 8438 1977 1977
intro 8441
intro 8442
mp 8440 1977 8443
intro 8444
dne 8445
mp 8435 1977 1977
intro 8447
intro 8448
mp 8437 8446 8449
intro 8450
dne 8451
spec 8434 1 8452
+ 421 69
= 8454 8290
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
spec 1078 127 8298
= 8454 8308
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
+ 782 163
= 8470 8317
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
= 8470 8326
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8333 8484
imp 8477 8485
+ 789 458
= 8487 1125
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
= 8487 1116
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 1123 8501
imp 8494 8502
all 8503
spec 1111 127 8361
spec 8504 17 8505
spec 8486 0 8506
+ 421 70
= 8300 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
spec 8380 127 8382
= 7606 8396
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8523 8333
imp 6011 8524
+ 127 7626
+ 17 7628
= 8526 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 1123
imp 6758 8535
all 8536
spec 1144 142 8407
spec 8537 17 8538
spec 8525 127 8539
mp 655 8540 1977
+ 142 5919
= 8384 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
+ 782 7605
= 8550 8396
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
+ 17 7605
+ 782 7492
= 8558 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8557 8566
+ 17 7626
= 8568 7629
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8534 8575
all 8576
spec 1135 142 1977
spec 8577 127 8578
spec 8567 17 8579
mp 8549 8580 1977
mp 7602 8541 8581
mp 8515 8516 8582
mp 8469 8507 8583
mp 695 8425 1977
mp 8307 8584 8585
mp 8461 8462 8586
mp 767 8453 8587
mp 655 8588 1977
intro 8589
intro 8590
gen 8591
mp 1160 8433 8592
intro 8593
mp 1163 8432 8594
intro 8595
intro 8596
intro 8597
gen 8598
gen 8599
gen 8600
gen 8601
mp 1172 8288 8602
intro 8603
+ 0 1115
= 1114 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
+ 17 7747
= 8613 1070
imp 8614 89
all 8615
imp 8616 89
spec 8610 0 1977
+ 5 7740
= 8619 8290
spec 8615 1 1977
= 8613 1
= 163 1
+ 0 163
= 1 8624
= 8624 1
+ 0 5630
spec 3 5630 1977
= 8624 2
refl 8290
law 8630
subst 8629 70 5630 5635 8631
subst 8626 8627 5630 8628 8632
subst 8625 8290 5630 8633 8631
subst 8623 5630 8290 8634 5635
subst 5631 70 5 1977 5637
subst 465 70 8290 8635 8636
= 8613 25
refl 8619
law 8639
subst 8638 7740 0 7753 8640
subst 8622 5534 5 5540 8641
subst 8622 5 8290 8637 8642
mp 8620 8621 8643
intro 8644
mp 8617 8618 8645
intro 8646
mp 8612 1977 8647
intro 8648
gen 8649
mp 263 1977 8650
intro 8651
dne 8652
intro 8653
gen 8654
gen 8655
mp 1149 8604 8656
intro 8657
+ 127 5919
= 7594 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
+ 142 7492
= 7606 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
+ 782 7626
+ 421 7628
= 8675 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
* 789 289
+ 421 8684
= 8685 8667
imp 8686 89
all 8687
imp 8688 89
spec 8681 69 1977
* 782 69
+ 142 8691
* 782 70
+ 127 8693
= 8692 8694
spec 8687 70 1977
= 8685 1
* 5912 5
+ 142 8698
* 5951 17
+ 421 8700
= 8701 1
+ 421 5912
= 8703 1
= 7594 1
+ 127 5942
* 5951 5
+ 142 8707
= 8708 1
* 1 5910
+ 8710 127
* 789 163
+ 142 8712
= 1 8713
= 8713 1
+ 127 8710
spec 5399 8710 5400
= 8713 143
= 8712 1
* 782 5630
* 789 1323
= 8721 1
* 1 5912
* 5 5951
= 8724 59
* 1 789
= 7492 8726
spec 66 782 1977
spec 8727 17 8728
refl 8723
law 8730
subst 8725 5912 5910 8729 8731
* 6228 17
* 6151 1
* 5 7492
= 8734 8735
spec 86 1 1977
spec 85 782 8737
spec 8736 17 8738
* 5919 17
* 7605 127
= 8741 5632
spec 8727 1 8728
refl 8740
law 8744
subst 8742 5919 6228 8743 8745
= 1 8741
* 7605 1
* 789 59
= 8748 8749
* 7626 1
* 934 59
= 8751 8752
all 8753
spec 86 782 1977
spec 8754 1 8755
spec 8750 17 8756
subst 8747 8740 8720 8757 8745
subst 8722 8740 8733 8746 8758
subst 8722 8733 8723 8739 8759
subst 8722 8723 8710 8732 8760
= 8712 7492
refl 8693
law 8763
subst 8762 70 5630 5635 8764
subst 8719 8720 8710 8761 8765
refl 8694
law 8767
subst 8718 8693 8710 8766 8768
subst 8715 8716 8711 8717 8769
subst 8714 8694 8711 8770 8768
= 8708 143
= 8707 1
* 5910 1
* 127 789
* 8775 5
= 8776 1
* 17 6228
* 127 6151
= 8779 1
* 5630 782
* 5 496
= 6109 8782
spec 85 17 8737
spec 8783 782 8784
* 70 782
* 163 789
= 8787 8726
refl 8786
law 8789
subst 8788 70 5630 5635 8790
= 1 8787
= 7000 7208
all 8793
spec 86 17 1977
spec 8794 1 8795
spec 7130 782 8796
subst 8792 8786 8778 8797 8790
subst 8780 8786 8781 8791 8798
subst 8780 8781 8710 8785 8799
* 17 5919
* 127 7605
= 8802 496
refl 8801
law 8804
subst 8803 5919 6228 8743 8805
* 8775 1
* 127 7492
= 8807 8808
spec 8794 782 8795
spec 8809 1 8810
subst 8777 8801 8778 8806 8811
subst 8777 8778 8710 8800 8812
= 8707 64
refl 5942
law 8815
subst 8814 5912 5910 8729 8816
subst 8773 8774 8710 8813 8817
refl 8706
law 8819
subst 8772 5942 8710 8818 8820
subst 8709 8716 8711 8717 8821
subst 8709 8711 8694 8771 8822
+ 142 64
= 7594 8824
= 1 5951
refl 5912
law 8827
subst 8826 5912 421 1977 8828
refl 1084
law 8830
subst 8825 421 5912 8829 8831
subst 8705 8706 8694 8823 8832
subst 8704 1084 8694 8833 1977
+ 421 5630
= 8701 8835
refl 8699
law 8837
subst 8836 5912 421 1977 8838
subst 8702 1082 8694 8834 8839
* 5 5910
+ 8841 142
= 1 8701
+ 142 8841
+ 1 421
= 3900 8845
spec 15 142 1977
spec 8846 8841 8847
= 8701 3900
= 8700 1
* 5910 5
* 8775 17
= 8852 1
* 17 6110
* 127 6119
= 8855 1
* 1316 782
* 17 496
= 6683 8858
spec 7131 17 7132
spec 8859 782 8860
* 69 782
* 289 789
= 8863 8726
refl 8862
law 8865
subst 8864 69 1316 5644 8866
= 1 8863
* 127 70
= 961 8869
spec 8794 5 8795
spec 8870 782 8871
subst 8868 8862 8854 8872 8866
subst 8856 8862 8857 8867 8873
subst 8856 8857 8841 8861 8874
* 17 6977
* 789 17
* 127 8877
= 8878 496
spec 8727 5 8728
refl 8876
law 8881
subst 8879 6977 6110 8880 8882
spec 8809 5 8810
subst 8853 8876 8854 8883 8884
subst 8853 8854 8841 8875 8885
= 8700 5630
refl 8698
law 8888
subst 8887 5912 5910 8729 8889
subst 8850 8851 8841 8886 8890
subst 8849 8698 8841 8891 8838
subst 8702 8844 8842 8848 8892
subst 8843 8699 8842 8893 8838
= 8685 3900
= 8684 1
* 782 1316
* 789 1286
= 8898 1
* 5 5912
* 17 5951
= 8901 70
refl 8900
law 8903
subst 8902 5912 5910 8729 8904
* 6110 17
* 6119 1
* 17 7492
= 8907 8908
spec 7131 782 7132
spec 8909 17 8910
* 6977 17
* 8877 127
= 8913 5632
refl 8912
law 8915
subst 8914 6977 6110 8880 8916
= 1 8913
* 8877 1
* 789 70
= 8919 8920
spec 8754 5 8755
spec 8921 17 8922
subst 8918 8912 8897 8923 8916
subst 8899 8912 8906 8917 8924
subst 8899 8906 8900 8911 8925
subst 8899 8900 8841 8905 8926
= 8684 7492
refl 8691
law 8929
subst 8928 69 1316 5644 8930
subst 8896 8897 8841 8927 8931
refl 8692
law 8933
subst 8895 8691 8841 8932 8934
subst 8697 8844 8842 8848 8935
subst 8697 8842 8699 8894 8936
subst 8697 8699 8694 8840 8937
mp 8695 8696 8938
intro 8939
mp 8689 8690 8940
intro 8941
mp 8683 1977 8942
intro 8943
gen 8944
mp 1087 1977 8945
intro 8946
dne 8947
mp 8674 1977 8948
intro 8949
gen 8950
mp 1090 1977 8951
intro 8952
dne 8953
mp 8666 1977 8954
intro 8955
gen 8956
mp 1139 1977 8957
intro 8958
dne 8959
intro 8960
intro 8961
gen 8962
gen 8963
gen 8964
gen 8965
mp 1146 8658 8966
intro 8967
spec 7600 1 1977
= 1116 1114
spec 7588 5 1977
+ 142 5666
= 1 8972
refl 1114
law 8974
subst 8973 1114 1116 1977 8975
mp 8970 8971 8976
intro 8977
mp 7590 8969 8978
intro 8979
mp 7602 1977 8980
intro 8981
gen 8982
mp 1119 1977 8983
intro 8984
dne 8985
mp 7593 1977 8986
intro 8987
gen 8988
mp 1122 1977 8989
intro 8990
dne 8991
intro 8992
gen 8993
gen 8994
gen 8995
mp 1136 8968 8996
intro 8997
= 8384 8659
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
= 8550 8667
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
+ 789 7626
= 9013 8676
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
* 1505 5
+ 934 9021
* 1505 1
+ 782 9023
= 9022 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
* 934 148
+ 789 9032
= 9033 8676
imp 9034 89
all 9035
imp 9036 89
spec 9029 150 1977
* 789 150
+ 782 9039
* 789 25
+ 142 9041
= 9040 9042
spec 9035 25 1977
= 9033 1
+ 782 5951
+ 9046 7605
+ 789 5979
* 934 17
+ 9048 9049
= 9050 1
+ 421 8877
+ 9052 7605
+ 782 8069
+ 9054 9049
= 9055 1
+ 7606 8877
+ 782 9049
+ 9058 8069
= 9059 1
+ 8667 8877
+ 421 7626
+ 9062 8069
= 9063 1
+ 6119 142
+ 8726 9065
* 934 150
+ 421 9067
= 1 9068
= 9068 1
+ 8726 6119
+ 142 9071
* 127 934
+ 6197 9073
+ 421 9074
= 9075 1
+ 142 6119
+ 8726 9077
+ 421 9073
+ 6197 9079
+ 6197 1
= 9080 9081
spec 8846 6119 8847
refl 9078
law 9084
subst 9082 9077 9065 9083 9085
+ 421 9081
+ 6197 3900
= 9087 9088
+ 782 8
+ 5 3947
= 9090 9091
all 9092
spec 34 142 1977
spec 9093 8726 9094
spec 9089 6119 9095
subst 9076 9078 9066 9086 9096
= 9068 3900
= 9067 1
* 789 42
* 934 5374
= 9101 1
+ 7492 8877
+ 7626 8069
= 9104 1
+ 8726 8877
+ 6197 8069
= 9107 9081
* 1 934
= 7628 9109
spec 66 789 1977
spec 9110 17 9111
refl 9106
law 9113
subst 9108 8877 6119 9112 9114
+ 1 8069
= 9104 9116
spec 9110 1 9111
refl 9103
law 9119
subst 9117 7492 8726 9118 9120
subst 9105 9106 9071 9115 9121
* 934 8
+ 7626 7628
= 9123 9124
* 1505 8
+ 9021 9023
= 9126 9127
all 9128
spec 74 789 1977
spec 9129 1 9130
spec 9125 17 9131
subst 9102 9103 9071 9122 9132
= 9067 7628
+ 1 127
= 128 9135
spec 15 17 1977
spec 9136 1 9137
refl 9041
law 9139
subst 9134 25 42 9138 9140
subst 9099 9100 9071 9133 9141
refl 9042
law 9143
subst 9098 9041 9071 9142 9144
subst 9070 9072 9066 9097 9145
subst 9069 9042 9066 9146 9144
+ 8726 142
+ 9148 6119
+ 6197 421
+ 9150 9073
= 9151 1
+ 9150 1
= 9153 9088
+ 6202 5
+ 9155 1
+ 6202 8
= 9156 9157
all 9158
spec 23 8726 1977
spec 9159 142 9160
spec 9154 6119 9161
subst 9152 9078 9066 9086 9162
+ 9148 8877
+ 9150 8069
= 9165 9153
refl 9164
law 9167
subst 9166 8877 6119 9112 9168
= 9063 9116
= 9062 1
+ 142 8726
spec 8846 8726 8847
= 9062 3900
refl 8667
law 9175
subst 9174 7492 8726 9118 9176
subst 9171 9172 9148 9173 9177
refl 9061
law 9179
subst 9170 8667 9148 9178 9180
subst 9064 9164 9149 9169 9181
subst 9064 9149 9066 9163 9182
subst 9064 9066 9042 9147 9183
= 9059 9116
refl 9057
law 9186
subst 9185 7606 8667 1977 9187
subst 9060 9061 9042 9184 9188
+ 6119 421
+ 6151 9190
= 1 9059
+ 6151 421
+ 9193 6119
+ 6161 782
+ 9195 9073
= 9196 1
+ 421 6119
+ 6151 9198
+ 782 9073
+ 6161 9200
+ 6161 1
= 9201 9202
+ 1 782
= 3947 9204
spec 15 421 1977
spec 9205 6119 9206
refl 9199
law 9208
subst 9203 9198 9190 9207 9209
+ 9195 1
+ 6161 3947
= 9211 9212
* 127 1505
+ 9214 5
+ 9215 1
+ 9214 8
= 9216 9217
all 9218
spec 23 6151 1977
spec 9219 421 9220
spec 9213 6119 9221
subst 9197 9199 9191 9210 9222
+ 9193 8877
+ 9195 8069
= 9225 9211
refl 9224
law 9227
subst 9226 8877 6119 9112 9228
= 9058 1
+ 421 6151
spec 9205 6151 9206
= 9058 3947
spec 9110 5 9111
refl 7606
law 9235
subst 9233 7605 6151 9234 9236
subst 9230 9231 9193 9232 9237
subst 9185 7606 9193 9238 9187
subst 9060 9224 9194 9229 9239
subst 9060 9194 9191 9223 9240
subst 9192 9057 9191 9241 9187
+ 9190 6151
+ 9073 782
+ 9244 6161
= 9245 1
+ 6119 9193
+ 9073 9202
+ 9073 1
+ 6161 9249
= 9248 9250
* 142 1505
+ 9252 8
+ 9252 1
+ 5 9254
= 9253 9255
all 9256
spec 34 6119 1977
spec 9257 6151 9258
spec 9251 421 9259
+ 6119 9231
+ 782 6161
+ 9073 9262
= 9263 9249
refl 9261
law 9265
subst 9264 9231 9193 9232 9266
+ 9244 1
+ 9073 3947
= 9268 9269
+ 9252 5
+ 9271 1
= 9272 9253
all 9273
spec 23 6119 1977
spec 9274 421 9275
spec 9270 6151 9276
subst 9246 9261 9247 9267 9277
subst 9246 9247 9191 9260 9278
+ 9190 7605
+ 9244 9049
= 9281 9268
refl 9280
law 9283
subst 9282 7605 6151 9234 9284
+ 1 9049
= 9055 9286
= 9054 1
= 9054 3947
refl 9052
law 9290
subst 9289 8877 6119 9112 9291
subst 9288 9198 9190 9207 9292
refl 9053
law 9294
subst 9287 9052 9190 9293 9295
subst 9056 9280 9243 9285 9296
subst 9056 9243 9191 9279 9297
subst 9056 9191 9057 9242 9298
subst 9056 9057 9042 9189 9299
= 9050 9286
refl 9047
law 9302
subst 9301 9046 9052 1977 9303
subst 9051 9053 9042 9300 9304
+ 8775 782
+ 6151 9306
= 1 9050
+ 9306 6151
* 142 934
+ 9310 789
+ 9311 6161
= 9312 1
+ 6151 782
+ 8775 9314
+ 9310 9202
+ 9310 1
+ 6161 9317
= 9316 9318
* 421 1505
+ 9320 8
+ 9320 1
+ 5 9322
= 9321 9323
all 9324
spec 34 8775 1977
spec 9325 6151 9326
spec 9319 782 9327
+ 782 6151
+ 8775 9329
+ 789 6161
+ 9310 9331
= 9332 9317
+ 1 789
= 5091 9334
spec 15 782 1977
spec 9335 6151 9336
refl 9330
law 9338
subst 9333 9329 9314 9337 9339
+ 9311 1
+ 9310 5091
= 9341 9342
+ 9320 5
+ 9344 1
= 9345 9321
all 9346
spec 23 8775 1977
spec 9347 782 9348
spec 9343 6151 9349
subst 9313 9330 9315 9340 9350
subst 9313 9315 9307 9328 9351
+ 9306 7605
+ 9311 9049
= 9354 9341
refl 9353
law 9356
subst 9355 7605 6151 9234 9357
= 9048 1
+ 782 8775
spec 9335 8775 9336
= 9048 5091
spec 9110 127 9111
refl 9046
law 9364
subst 9362 5951 8775 9363 9365
subst 9359 9360 9306 9361 9366
subst 9301 9046 9306 9367 9303
subst 9051 9353 9309 9358 9368
subst 9051 9309 9307 9352 9369
subst 9308 9047 9307 9370 9303
+ 6151 8775
+ 782 9372
+ 6161 9310
+ 789 9374
= 9375 1
+ 6151 9360
+ 789 9310
+ 6161 9378
= 9379 9202
refl 9377
law 9381
subst 9380 9360 9306 9361 9382
+ 789 9202
+ 6161 5091
= 9384 9385
+ 934 8
+ 5 5116
= 9387 9388
all 9389
spec 34 782 1977
spec 9390 6151 9391
spec 9386 8775 9392
subst 9376 9377 9307 9383 9393
= 9033 5091
= 9032 1
* 789 5374
* 934 5378
= 9398 1
+ 7605 5951
+ 9049 5979
= 9401 1
+ 6151 5951
+ 6161 5979
= 9404 9202
refl 9403
law 9406
subst 9405 5951 8775 9363 9407
+ 1 5979
= 9401 9409
refl 9400
law 9411
subst 9410 7605 6151 9234 9412
subst 9402 9403 9372 9408 9413
* 934 25
+ 9049 7628
= 9415 9416
spec 9129 5 9130
spec 9417 127 9418
subst 9399 9400 9372 9414 9419
= 9032 7628
refl 9039
law 9422
subst 9421 150 5374 5434 9423
subst 9396 9397 9372 9420 9424
refl 9040
law 9426
subst 9395 9039 9372 9425 9427
subst 9045 9373 9307 9394 9428
subst 9045 9307 9047 9371 9429
subst 9045 9047 9042 9305 9430
mp 9043 9044 9431
intro 9432
mp 9037 9038 9433
intro 9434
mp 9031 1977 9435
intro 9436
gen 9437
mp 8670 1977 9438
intro 9439
dne 9440
mp 9020 1977 9441
intro 9442
gen 9443
mp 8673 1977 9444
intro 9445
dne 9446
mp 9012 1977 9447
intro 9448
gen 9449
mp 1087 1977 9450
intro 9451
dne 9452
mp 9005 1977 9453
intro 9454
gen 9455
mp 1090 1977 9456
intro 9457
dne 9458
intro 9459
intro 9460
gen 9461
gen 9462
gen 9463
gen 9464
mp 1113 8998 9465
intro 9466
+ 127 161
= 1115 9468
imp 9469 89
all 9470
imp 9471 89
= 1115 161
imp 9473 89
all 9474
imp 9475 89
= 1083 4999
imp 9477 89
all 9478
imp 9479 89
= 1083 142
imp 9481 89
all 9482
imp 9483 89
imp 9480 9484
imp 6914 9485
= 5919 5
imp 9487 89
all 9488
imp 9489 89
= 5919 18
imp 9491 89
all 9492
imp 9493 89
= 5919 17
imp 9495 89
all 9496
imp 9497 89
imp 9494 9498
imp 9490 9499
all 9500
spec 1067 127 1977
spec 9501 17 9502
spec 9486 163 9503
= 163 163
spec 9474 5 1977
refl 163
law 9507
mp 9505 9506 9508
intro 9509
mp 9476 9504 9510
= 496 1069
spec 9470 1 1977
= 458 1
= 1 9468
refl 1069
law 9516
subst 9515 1069 1070 1977 9517
+ 0 458
= 1 9519
= 9519 1
+ 0 5632
spec 3 5632 1977
= 9519 2
spec 7138 1 7139
refl 1070
law 9526
subst 9524 496 5632 9525 9527
subst 9521 9522 5632 9523 9528
subst 9520 1070 5632 9529 9527
subst 9514 5632 1070 9530 9525
subst 9514 1070 1069 9518 9531
mp 9512 9513 9532
intro 9533
mp 9472 9511 9534
mp 1140 1977 9535
intro 9536
gen 9537
mp 1073 1977 9538
intro 9539
dne 9540
mp 500 1977 9541
intro 9542
gen 9543
mp 1076 1977 9544
intro 9545
dne 9546
intro 9547
gen 9548
gen 9549
mp 1080 9467 9550
intro 9551
+ 5 17
= 496 9553
imp 9554 89
all 9555
imp 9556 89
= 1115 18
imp 9558 89
all 9559
imp 9560 89
imp 9561 6904
imp 7204 9562
= 1083 18
imp 9564 89
all 9565
imp 9566 89
imp 9567 6914
imp 6910 9568
all 9569
spec 1062 17 1977
spec 9570 1 9571
spec 9563 5 9572
mp 1058 9573 1977
spec 5528 1 5529
subst 6904 8 13 9575 1977
mp 9557 9574 9576
intro 9577
intro 9578
gen 9579
gen 9580
gen 9581
mp 1068 9552 9582
intro 9583
+ 127 17
= 1115 9585
imp 9586 89
all 9587
+ 142 127
+ 9589 1
= 9590 142
imp 9591 89
all 9592
imp 9593 89
subst 991 17 0 1977 5218
spec 102 142 1977
subst 9490 0 17 9595 9596
intro 9597
= 128 0
imp 9599 89
all 9600
imp 9601 89
spec 973 17 1977
+ 127 142
+ 9604 1
+ 0 142
= 9605 9606
imp 9607 89
all 9608
imp 9609 89
+ 4999 1
+ 0 5
= 9611 9612
imp 9613 89
all 9614
imp 9615 89
= 143 0
imp 9617 89
all 9618
imp 9619 89
imp 9616 9620
+ 750 1
= 9622 18
imp 9623 89
all 9624
imp 9625 89
= 3900 17
imp 9627 89
all 9628
imp 9629 89
imp 9626 9630
all 9631
spec 181 17 1977
spec 9632 0 9633
spec 9621 127 9634
= 9590 9606
imp 9636 89
all 9637
imp 9638 89
= 9605 9589
imp 9640 89
all 9641
imp 9642 89
+ 142 421
+ 9644 1
+ 421 142
= 9645 9646
imp 9647 89
all 9648
imp 9649 89
+ 9646 1
= 9651 5
imp 9652 89
all 9653
imp 9654 89
= 9645 5
imp 9656 89
all 9657
imp 9658 89
imp 9655 9659
imp 9650 9660
+ 0 127
+ 421 782
+ 9663 1
= 9664 17
imp 9665 89
all 9666
imp 9667 89
= 9664 5
imp 9669 89
all 9670
imp 9671 89
imp 123 9672
imp 9668 9673
all 9674
+ 17 127
spec 140 9676 1977
spec 9675 9585 9677
spec 9661 9662 9678
= 9676 9585
= 9604 1
imp 9681 9659
spec 125 9676 1977
spec 9682 9585 9683
= 1 9589
spec 5399 17 5400
refl 9585
law 9687
subst 9685 9585 9676 9686 9688
mp 9680 9684 9689
mp 9643 9679 9690
= 143 9606
imp 9692 89
all 9693
imp 9694 89
= 9651 421
imp 9696 89
all 9697
imp 9698 89
= 3900 5
imp 9700 89
all 9701
imp 9702 89
imp 9703 9655
imp 9699 9704
+ 782 421
+ 9706 1
= 9707 17
imp 9708 89
all 9709
imp 9710 89
= 9707 5
imp 9712 89
all 9713
imp 9714 89
imp 123 9715
imp 9711 9716
all 9717
spec 140 9585 1977
spec 9718 127 9719
spec 9705 9662 9720
mp 9594 9721 1977
= 127 9662
= 142 1
imp 9724 9703
spec 125 127 1977
spec 9725 9662 9726
= 1 9606
spec 3 127 1977
refl 9662
law 9730
subst 9728 9662 127 9729 9731
mp 9723 9727 9732
mp 9695 9722 9733
mp 9639 9691 9734
mp 9610 9635 9735
mp 9602 9603 9736
mp 278 9598 9737
intro 9738
= 8013 142
imp 9740 89
all 9741
imp 9742 89
= 9590 1081
imp 9744 89
all 9745
imp 9746 89
= 9651 5912
imp 9748 89
all 9749
imp 9750 89
+ 5912 1
= 9752 5
imp 9753 89
all 9754
imp 9755 89
imp 9756 9655
imp 9751 9757
spec 9718 1115 9719
spec 9758 127 9759
= 9585 1115
= 9589 1
imp 9762 9655
spec 125 9585 1977
spec 9763 1115 9764
= 1 1081
refl 1115
law 9767
subst 9766 1115 9585 1977 9768
mp 9761 9765 9769
mp 9747 9760 9770
= 6504 142
imp 9772 89
all 9773
imp 9774 89
= 8013 5666
imp 9776 89
all 9777
imp 9778 89
* 782 127
= 9752 9780
imp 9781 89
all 9782
imp 9783 89
+ 9780 1
= 9785 5
imp 9786 89
all 9787
imp 9788 89
imp 9789 9756
imp 9784 9790
+ 5951 1
= 9792 17
imp 9793 89
all 9794
imp 9795 89
= 9792 5
imp 9797 89
all 9798
imp 9799 89
imp 123 9800
imp 9796 9801
all 9802
spec 140 1115 1977
spec 9803 458 9804
spec 9791 127 9805
= 3900 421
imp 9807 89
all 9808
imp 9809 89
= 3947 782
imp 9811 89
all 9812
imp 9813 89
= 9752 6977
imp 9815 89
all 9816
imp 9817 89
imp 123 9818
imp 9814 9819
= 5091 789
imp 9821 89
all 9822
imp 9823 89
+ 8877 1
= 9825 7605
imp 9826 89
all 9827
imp 9828 89
imp 123 9829
imp 9824 9830
all 9831
= 5116 127
imp 9833 89
all 9834
imp 9835 89
+ 9049 1
= 9837 163
imp 9838 89
all 9839
imp 9840 89
imp 123 9841
imp 9836 9842
all 9843
all 9844
spec 172 142 1977
spec 9845 142 9846
spec 9832 1 9847
spec 9820 5 9848
spec 107 142 1977
mp 9810 9849 9850
imp 564 560
spec 221 5 1977
spec 9852 1 9853
mp 215 9854 1977
mp 219 9851 9855
mp 9779 9806 9856
= 458 127
= 5666 1
imp 9859 9789
spec 125 458 1977
spec 9860 127 9861
mp 9858 9862 1977
mp 9775 9857 9863
mp 9743 9771 9864
mp 9594 9739 9865
mp 7207 1977 9866
intro 9867
spec 5925 1 1977
= 7586 9589
+ 1 6977
= 9871 5398
= 6977 142
imp 9872 9873
+ 1 8877
= 9875 13
= 8877 5
imp 9876 9877
all 9878
spec 46 1083 1977
spec 9879 127 9880
spec 9874 142 9881
= 8384 1
+ 5666 1083
+ 9780 6977
= 9885 1
* 421 25
* 782 150
= 9888 1
= 9888 5919
refl 9887
law 9891
subst 9890 25 5 1977 9892
subst 9889 1081 9589 1977 9893
= 1 9888
* 782 128
+ 9780 5919
= 9896 9897
* 789 8
+ 7605 7492
= 9899 9900
all 9901
spec 74 421 1977
spec 9902 17 9903
spec 9898 1 9904
subst 9895 9887 9884 9905 9892
subst 9886 9887 9589 9894 9906
= 8384 9871
= 1 9780
refl 5666
law 9910
subst 9909 5666 142 1977 9911
refl 7586
law 9913
subst 9908 142 5666 9912 9914
subst 9883 9884 9589 9907 9915
mp 9870 9882 9916
mp 5754 9869 9917
intro 9918
mp 5927 1977 9919
intro 9920
gen 9921
mp 122 1977 9922
intro 9923
dne 9924
mp 7207 1977 9925
intro 9926
mp 215 9868 9927
intro 9928
dne 9929
mp 7207 1977 9930
intro 9931
gen 9932
mp 9588 1977 9933
intro 9934
dne 9935
mp 7204 1977 9936
intro 9937
gen 9938
mp 499 1977 9939
intro 9940
dne 9941
intro 9942
intro 9943
gen 9944
gen 9945
gen 9946
mp 1063 9584 9947
intro 9948
mp 525 1977 6349
mp 695 1977 5700
intro 6355
intro 9952
gen 9953
mp 1040 9951 9954
intro 9955
mp 1043 9950 9956
intro 9957
intro 9958
gen 9959
gen 9960
gen 9961
mp 1050 9949 9962
intro 9963
imp 1004 89
all 9965
imp 9966 89
imp 7797 89
all 9968
imp 9969 89
spec 9968 1 1977
imp 294 7797
imp 463 7827
all 9973
imp 7920 7853
all 9975
all 9976
spec 1008 127 1977
spec 9977 17 9978
spec 9974 5 9979
spec 9972 1 9980
mp 277 9981 1977
mp 1004 9971 9982
intro 9983
mp 9970 1977 9984
intro 9985
gen 9986
mp 319 1977 9987
intro 9988
dne 9989
mp 9967 1977 9990
intro 9991
gen 9992
mp 986 8211 9993
intro 9994
dne 9995
mp 1026 1977 9996
intro 9997
= 5 5
imp 206 9999
+ 59 17
= 10001 17
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 201 10006
imp 10007 89
imp 253 10008
imp 10009 89
imp 10000 10010
imp 10011 89
spec 1024 5 1977
intro 4166
mp 10000 1977 10014
mp 10009 10015 8275
intro 10016
mp 10012 10013 10017
intro 10018
mp 1026 1977 10019
intro 10020
mp 207 9998 10021
intro 10022
dne 10023
gen 10024
gen 10025
mp 1028 9964 10026
intro 10027
spec 5888 17 5889
= 249 183
imp 10030 89
all 10031
imp 10032 89
imp 201 253
imp 10033 10034
imp 123 253
imp 312 10036
all 10037
spec 140 51 1977
spec 10038 208 10039
spec 10035 17 10040
imp 112 536
spec 190 0 1977
spec 10042 1 10043
mp 112 10044 8205
mp 536 10041 10045
mp 276 1977 7402
intro 10047
dne 10048
mp 272 10046 10049
mp 284 10029 10050
mp 7381 10051 9595
intro 10052
dne 10053
intro 10054
mp 992 1977 10055
mp 272 1977 10049
spec 995 5 1977
mp 276 1977 7935
intro 10059
dne 10060
mp 274 10058 10061
intro 10062
mp 997 10057 10063
intro 10064
intro 10065
mp 1001 10056 10066
intro 10067
intro 10068
gen 10069
gen 10070
gen 10071
gen 10072
mp 1009 10028 10073
intro 10074
spec 419 1 1977
mp 253 10076 1977
imp 485 89
all 10078
imp 10079 89
imp 7720 89
all 10081
imp 10082 89
subst 1010 5 208 1977 4166
= 7 183
imp 10085 89
all 10086
imp 10087 89
* 183 1
+ 10089 5
= 10090 142
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
imp 10097 89
all 10098
spec 591 1 1977
spec 590 17 10100
* 442 5
+ 10102 1
= 10103 421
imp 10104 89
imp 7356 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
= 7 422
imp 10114 89
all 10115
imp 10116 89
+ 427 1
= 10118 782
imp 10119 89
imp 10117 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
spec 10126 1 1977
imp 831 10092
imp 10130 89
spec 10108 5 1977
mp 831 1977 1977
mp 10091 10133 1977
intro 10134
mp 10131 10132 10135
intro 10136
mp 10110 10129 10137
intro 10138
mp 10128 1977 10139
intro 10140
gen 10141
mp 10093 1977 10142
intro 10143
dne 10144
intro 10145
mp 10094 1977 1977
intro 10147
intro 10148
mp 10096 1977 10149
intro 10150
dne 10151
mp 10094 10146 10152
intro 10153
mp 10088 1977 1977
intro 10155
intro 10156
mp 10096 1977 10157
intro 10158
dne 10159
mp 10088 10154 10160
intro 10161
mp 10097 10162 1977
mp 10113 1977 10163
intro 10164
gen 10165
mp 10099 10101 10166
intro 10167
dne 10168
subst 10083 208 5 10084 10169
mp 10080 1977 10170
intro 10171
gen 10172
mp 211 10077 10173
intro 10174
dne 10175
intro 10176
gen 10177
gen 10178
mp 990 10075 10179
intro 10180
mp 102 1977 7069
spec 92 1 1977
mp 92 1977 10183
intro 1977
intro 10185
gen 10186
mp 977 10184 10187
intro 10188
mp 980 10182 10189
intro 10190
gen 10191
mp 984 10181 10192
intro 10193
spec 229 1 1977
spec 228 0 10195
mp 972 10196 1977
mp 112 10197 8205
intro 10198
gen 10199
mp 974 10194 10200
intro 10201
* 448 1
= 10203 161
imp 10204 89
all 10205
imp 10206 89
spec 10205 1 1977
= 7111 1
* 142 163
= 10210 1115
refl 8869
law 10212
subst 10211 70 5 1977 10213
* 1 1286
= 1 10210
= 10210 1
* 127 5630
* 142 1323
= 10219 1
* 1 289
* 5 448
= 10222 59
spec 7138 17 7139
refl 10221
law 10225
subst 10223 289 1286 10224 10226
* 5632 17
* 1318 1
* 5 1115
= 10229 10230
spec 85 127 8737
spec 10231 17 10232
* 496 17
* 458 127
= 10235 5632
refl 10234
law 10237
subst 10236 496 5632 9525 10238
= 1 10235
spec 7150 1 7151
spec 8793 17 10241
subst 10240 10234 10218 10242 10238
subst 10220 10234 10228 10239 10243
subst 10220 10228 10221 10233 10244
subst 10220 10221 10215 10227 10245
subst 10211 70 5630 5635 10213
subst 10217 10218 10215 10246 10247
subst 10216 8869 10215 10248 10213
= 7118 1
* 17 5632
= 7121 1
* 5630 127
spec 8783 127 8784
* 70 127
= 7135 7137
refl 10255
law 10257
subst 10256 70 5630 5635 10258
= 1 7135
spec 7130 127 8796
subst 10260 10255 10251 10261 10258
subst 10252 10255 10253 10259 10262
subst 10252 10253 10215 10254 10263
= 7157 496
refl 8858
law 10266
subst 10265 496 5632 9525 10267
* 5652 1
* 127 1115
= 10269 10270
spec 8794 127 8795
spec 10271 1 10272
subst 10250 8858 10251 10268 10273
subst 10250 10251 10215 10264 10274
= 7111 64
refl 961
law 10277
subst 10276 289 1286 10224 10278
subst 10209 6683 10215 10275 10279
subst 10209 10215 8869 10249 10280
subst 10209 8869 163 10214 10281
mp 962 10208 10282
intro 10283
mp 10207 1977 10284
intro 10285
gen 10286
mp 263 1977 10287
intro 10288
dne 10289
intro 10290
gen 10291
gen 10292
gen 10293
mp 969 10202 10294
intro 10295
imp 651 525
imp 253 10297
all 10298
+ 421 17
+ 10300 1
= 10301 5
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10299 10306
imp 10307 89
imp 10308 89
imp 253 10309
imp 10310 89
imp 10311 89
all 10312
+ 782 127
+ 10314 1
= 10315 5
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 563 10320
imp 10321 89
imp 10322 89
imp 253 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
spec 573 128 1977
spec 10328 5 10329
* 422 5
s 10331
= 352 10332
imp 10333 89
all 10334
imp 10335 89
* 1 10332
+ 10337 142
= 17 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10336 10343
imp 10344 89
* 183 934
s 10346
= 7 10347
imp 10348 89
all 10349
imp 10350 89
* 1 10347
+ 10352 5
= 1505 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10351 10358
imp 10359 89
imp 10360 616
imp 7491 10361
all 10362
all 10363
imp 10364 89
imp 10345 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 943 895
imp 927 10374
all 10375
all 10376
imp 10377 89
all 10378
imp 3863 525
imp 253 10380
all 10381
= 3947 5
imp 10383 89
all 10384
imp 10385 89
imp 10360 895
imp 7491 10387
all 10388
all 10389
imp 10390 89
all 10391
imp 10392 89
imp 10386 10393
imp 10382 10394
imp 253 10395
= 5091 5
imp 10397 89
all 10398
imp 10399 89
= 7 1778
imp 10401 89
all 10402
imp 10403 89
+ 1783 5
= 1512 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
imp 10412 895
imp 781 10413
all 10414
all 10415
imp 10416 89
all 10417
imp 10418 89
imp 10400 10419
imp 563 10420
imp 253 10421
all 10422
= 1488 791
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 788 10428
imp 10429 89
imp 10430 895
imp 781 10431
all 10432
all 10433
imp 10434 89
all 10435
imp 10436 89
imp 5182 10437
imp 563 10438
imp 253 10439
all 10440
all 10441
spec 908 142 1977
spec 10442 127 10443
spec 10423 17 10444
spec 10396 1 10445
mp 253 10446 1977
mp 10299 10447 1977
= 3900 10300
imp 10449 89
all 10450
imp 10451 89
= 3947 10314
imp 10453 89
all 10454
imp 10455 89
imp 10319 10386
imp 10456 10457
= 5091 17
imp 10459 89
all 10460
imp 10461 89
imp 123 10400
imp 10462 10463
all 10464
spec 140 142 1977
spec 10465 4999 10466
spec 10458 1 10467
= 4999 4999
spec 10450 5 1977
refl 4999
law 10471
mp 10469 10470 10472
intro 10473
mp 10452 10468 10474
mp 10305 10475 1977
mp 9703 10448 10476
* 2453 5
s 10478
= 2365 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 421
= 17 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
= 184 934
imp 10493 89
all 10494
imp 10495 89
imp 10412 616
imp 10496 10497
all 10498
all 10499
imp 10500 89
imp 10492 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
* 422 127
s 10510
= 352 10511
imp 10512 89
all 10513
imp 10514 89
* 1 10511
+ 10516 142
= 5 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 10515 10522
imp 10523 89
= 142 2032
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 2030 10529
imp 10530 89
= 127 2032
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 2030 10536
imp 10537 89
imp 10531 10538
imp 7491 10539
all 10540
all 10541
imp 10542 89
imp 10524 10543
imp 10544 89
imp 10545 89
all 10546
imp 3863 695
imp 253 10548
all 10549
= 8 782
imp 10551 89
all 10552
imp 10553 89
imp 10554 767
imp 253 10555
all 10556
* 2453 142
s 10558
= 184 10559
imp 10560 89
all 10561
imp 10562 89
* 1 10559
+ 10564 17
= 5 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10563 10570
imp 10571 89
= 421 791
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 788 10577
imp 10578 89
imp 10579 805
imp 10496 10580
all 10581
all 10582
imp 10583 89
imp 10572 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 560 10589
imp 10557 10590
imp 284 10591
imp 560 655
imp 253 10593
all 10594
= 184 663
imp 10596 89
all 10597
imp 10598 89
* 1 663
+ 10600 17
= 5 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
= 782 936
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 933 10613
imp 10614 89
= 127 936
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 933 10620
imp 10621 89
imp 10615 10622
imp 781 10623
all 10624
all 10625
imp 10626 89
imp 10608 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 651 10632
imp 10595 10633
imp 647 10634
all 10635
spec 821 1 1977
spec 820 5 10637
spec 10636 127 10638
spec 10592 17 10639
mp 312 10640 1977
mp 10550 10641 1977
= 10315 17
imp 10643 89
all 10644
imp 10645 89
= 128 10314
imp 10647 89
all 10648
imp 10649 89
+ 789 142
= 143 10651
imp 10652 89
all 10653
imp 10654 89
+ 10651 1
= 10656 5
imp 10657 89
all 10658
imp 10659 89
imp 10660 880
imp 10655 10661
imp 123 9703
imp 9630 10663
all 10664
spec 140 17 1977
spec 10665 10300 10666
spec 10662 5 10667
+ 17 421
= 10669 10300
spec 10648 421 1977
spec 9136 421 9137
mp 10670 10671 10672
intro 10673
mp 10650 10668 10674
mp 10646 10675 1977
mp 132 10642 10676
* 2455 5
s 10678
= 3869 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 782
= 17 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
= 184 1505
imp 10693 89
all 10694
imp 10695 89
* 183 1512
s 10697
= 7 10698
imp 10699 89
all 10700
imp 10701 89
* 1 10698
+ 10703 5
= 1488 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10702 10709
imp 10710 89
imp 10711 616
imp 10696 10712
all 10713
all 10714
imp 10715 89
imp 10692 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
spec 10722 1 1977
imp 10360 10538
imp 7491 10726
all 10727
all 10728
imp 10729 89
imp 10524 10730
imp 10731 89
spec 10504 17 1977
mp 10524 1977 1977
= 421 1814
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 1813 10739
imp 10740 89
= 142 1814
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 1813 10746
imp 10747 89
imp 10741 10748
imp 2408 10749
= 421 936
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 933 10755
imp 10756 89
imp 10615 10757
imp 10696 10758
all 10759
spec 10760 5 1977
spec 10750 1 10761
mp 7491 10762 1977
imp 2638 10741
imp 2408 10764
imp 10711 10615
imp 10696 10766
all 10767
spec 10768 5 1977
spec 10765 1 10769
mp 7491 10770 1977
mp 10360 10771 1977
mp 10531 10763 10772
intro 10773
intro 10774
gen 10775
gen 10776
mp 10729 10734 10777
intro 10778
mp 10732 10733 10779
intro 10780
mp 10506 10725 10781
intro 10782
intro 10783
mp 10542 1977 1977
intro 10785
intro 10786
mp 10544 1977 10787
intro 10788
dne 10789
mp 10542 10784 10790
intro 10791
intro 10734
intro 10793
mp 10544 1977 10794
intro 10795
dne 10796
mp 10524 10792 10797
intro 10798
mp 10545 10799 1977
mp 10724 1977 10800
intro 10801
gen 10802
mp 10547 10677 10803
intro 10804
dne 10805
mp 10509 1977 10806
intro 10807
gen 10808
mp 10379 10477 10809
intro 10810
dne 10811
intro 10812
mp 10305 1977 1977
intro 10814
intro 10815
mp 10307 1977 10816
intro 10817
dne 10818
mp 10305 10813 10819
intro 10820
mp 10299 1977 1977
intro 10822
intro 10823
mp 10307 1977 10824
intro 10825
dne 10826
mp 10299 10821 10827
intro 10828
mp 10308 1977 1977
intro 10830
intro 10831
mp 10310 1977 10832
intro 10833
dne 10834
mp 10308 10829 10835
intro 10836
mp 253 1977 1977
intro 10838
intro 10839
mp 10310 1977 10840
intro 10841
dne 10842
mp 253 10837 10843
intro 10844
mp 10311 10845 1977
mp 10373 1977 10846
intro 10847
gen 10848
mp 10313 10330 10849
intro 10850
dne 10851
gen 10852
gen 10853
gen 10854
gen 10855
mp 960 10296 10856
intro 10857
imp 943 10538
imp 1209 10859
all 10860
all 10861
imp 10862 89
all 10863
imp 10864 89
imp 560 10865
all 10866
spec 10866 5 1977
mp 2048 10868 2050
intro 10869
= 184 351
imp 10871 89
all 10872
imp 10873 89
imp 10874 10859
all 10875
all 10876
imp 10877 89
all 10878
imp 10879 89
imp 272 10880
imp 10866 10881
all 10882
= 184 0
imp 10884 89
all 10885
imp 10886 89
imp 10887 896
all 10888
all 10889
imp 10890 89
all 10891
imp 10892 89
imp 2079 10893
ind 10866
= 0 609
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 598 10900
imp 10901 89
imp 2039 10902
imp 10887 10903
all 10904
all 10905
spec 10891 0 1977
= 184 17
imp 10908 89
all 10909
imp 10910 89
spec 196 5 1977
= 443 0
imp 10913 89
all 10914
imp 10915 89
imp 112 7368
imp 10916 10917
= 352 5
imp 10919 89
all 10920
imp 10921 89
imp 123 10922
imp 375 10923
all 10924
spec 140 6 1977
spec 10925 0 10926
spec 10918 5 10927
mp 10887 10928 1977
spec 112 5 1977
mp 2079 10929 10930
mp 10911 10912 10931
intro 10932
dne 10933
intro 10934
intro 10935
gen 10936
gen 10937
mp 10906 10907 10938
intro 10939
intro 10940
mp 10894 10895 10941
mp 560 1977 1977
= 184 422
imp 10944 89
all 10945
imp 10946 89
imp 10360 805
imp 10947 10948
all 10949
all 10950
imp 10951 89
all 10952
imp 10953 89
= 184 2453
imp 10955 89
all 10956
imp 10957 89
imp 10412 10622
imp 10958 10959
all 10960
all 10961
imp 10962 89
all 10963
imp 10964 89
* 351 421
s 10966
= 184 10967
imp 10968 89
all 10969
imp 10970 89
* 1 10967
+ 10972 17
= 5 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10971 10978
imp 10979 89
imp 10757 10622
imp 927 10981
all 10982
all 10983
imp 10984 89
imp 10980 10985
imp 10986 89
imp 10987 89
all 10988
imp 3863 1266
imp 253 10990
all 10991
* 422 782
s 10993
= 184 10994
imp 10995 89
all 10996
imp 10997 89
* 1 10994
+ 10999 17
= 5 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 10998 11005
imp 11006 89
= 782 10353
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 10351 11012
imp 11013 89
= 127 10353
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 10351 11019
imp 11020 89
imp 11014 11021
imp 7491 11022
all 11023
all 11024
imp 11025 89
imp 11007 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 3863 11031
imp 10992 11032
imp 5885 11033
imp 560 5850
imp 253 11035
all 11036
= 5 2177
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 2175 11042
imp 11043 89
= 789 10405
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 10404 11049
imp 11050 89
= 127 10405
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 10404 11056
imp 11057 89
imp 11051 11058
imp 781 11059
all 11060
all 11061
imp 11062 89
imp 11044 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 10554 11068
imp 11037 11069
imp 7450 11070
all 11071
= 934 791
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 788 11077
imp 11078 89
imp 11079 805
imp 781 11080
all 11081
all 11082
imp 11083 89
imp 777 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 560 11089
imp 770 11090
imp 284 11091
all 11092
all 11093
spec 821 5 1977
spec 11094 127 11095
spec 11072 17 11096
spec 11034 1 11097
mp 647 11098 1977
= 8 789
imp 11100 89
all 11101
imp 11102 89
imp 11103 1266
imp 253 11104
spec 11105 1 1977
mp 253 11106 1977
= 143 782
imp 11108 89
all 11109
imp 11110 89
imp 9703 123
imp 7343 11112
spec 140 1 1977
spec 139 127 11114
spec 11113 421 11115
mp 651 11116 1977
mp 11111 11117 1977
mp 10554 11107 11118
intro 11119
intro 11120
gen 11121
mp 658 11099 11122
= 5091 142
imp 11124 89
all 11125
imp 11126 89
= 25 934
imp 11128 89
all 11129
imp 11130 89
imp 5182 123
imp 11131 11132
spec 139 782 11114
spec 11133 127 11134
= 7 2332
imp 11136 89
all 11137
imp 11138 89
+ 2337 5
= 934 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11139 11145
imp 11146 89
= 8 934
imp 11148 89
all 11149
imp 11150 89
imp 11147 11151
= 8 1505
imp 11153 89
all 11154
imp 11155 89
imp 10360 11156
all 11157
= 1512 609
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 598 11163
imp 11164 89
= 8 1512
imp 11166 89
all 11167
imp 11168 89
imp 11165 11169
all 11170
all 11171
spec 826 782 1977
spec 11172 421 11173
spec 11158 17 11174
spec 11152 1 11175
mp 1821 11176 1977
mp 11103 11135 11177
mp 11127 11178 1977
mp 651 11123 11179
= 184 2455
imp 11181 89
all 11182
imp 11183 89
imp 10711 11021
imp 11184 11185
all 11186
all 11187
imp 11188 89
all 11189
imp 11190 89
spec 11189 1 1977
= 5 421
imp 11193 89
= 782 1639
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 1637 11199
imp 11200 89
= 142 1639
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 1637 11206
imp 11207 89
imp 11201 11208
imp 1559 11209
= 421 10405
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 10404 11215
imp 11216 89
imp 11051 11217
imp 10496 11218
all 11219
spec 11220 5 1977
spec 11210 1 11221
mp 927 11222 1977
imp 1591 11201
imp 1559 11224
* 183 1488
s 11226
= 7 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 5
= 1495 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
imp 11240 11051
imp 10496 11241
all 11242
spec 11243 5 1977
spec 11225 1 11244
mp 927 11245 1977
mp 10412 11246 1977
mp 10757 11223 11247
intro 11248
imp 466 7368
imp 136 11250
spec 225 5 1977
spec 11251 421 11252
= 443 6
imp 11254 89
all 11255
imp 11256 89
imp 11257 136
spec 555 5 1977
spec 11258 421 11259
mp 10958 11260 1977
mp 7348 11253 11261
mp 11194 11262 1977
mp 927 11249 11263
mp 10622 1977 11264
intro 11265
* 6 934
s 11267
= 184 11268
imp 11269 89
all 11270
imp 11271 89
* 1 11268
+ 11273 17
= 142 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11272 11279
imp 11280 89
subst 1010 5 421 1977 4166
* 2453 1505
s 11283
= 7 11284
imp 11285 89
all 11286
imp 11287 89
* 1 11284
+ 11289 5
= 1512 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
* 2455 934
s 11298
= 7 11299
imp 11300 89
all 11301
imp 11302 89
* 1 11299
+ 11304 5
= 142 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11303 11310
imp 11311 89
= 352 11284
imp 11313 89
all 11314
imp 11315 89
+ 11289 142
= 1512 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
* 2455 1512
s 11325
= 2365 11326
imp 11327 89
all 11328
imp 11329 89
* 1 11326
+ 11331 421
= 1488 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 11330 11337
imp 11338 89
= 7 11326
imp 11340 89
all 11341
imp 11342 89
+ 11331 5
= 1488 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11343 11349
imp 11350 89
imp 11351 9724
imp 11339 11352
* 2457 1488
s 11354
= 184 11355
imp 11356 89
all 11357
imp 11358 89
* 1 11355
+ 11360 17
= 1495 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11359 11366
imp 11367 89
= 7 11355
imp 11369 89
all 11370
imp 11371 89
+ 11360 5
= 1495 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11372 11378
imp 11379 89
imp 11380 119
imp 11368 11381
all 11382
imp 2899 119
imp 1631 11384
all 11385
all 11386
= 1560 737
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 735 11392
imp 11393 89
= 1560 862
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 861 11399
imp 11400 89
imp 11401 119
imp 11394 11402
all 11403
all 11404
all 11405
spec 875 1505 1977
spec 11406 934 11407
spec 11387 421 11408
spec 11383 127 11409
spec 11353 1 11410
mp 11324 11411 1977
mp 11297 11412 1977
subst 11312 127 1 11413 1977
intro 11414
* 6 1512
s 11416
= 184 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 17
= 1488 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
subst 4523 421 5 11282 4821
subst 11430 5 421 11431 1977
mp 11297 11415 11432
subst 11281 421 5 11282 11433
mp 10622 1977 11434
intro 11435
mp 11194 11266 11436
intro 11437
dne 11438
intro 11439
intro 11440
gen 11441
gen 11442
mp 10962 11192 11443
intro 11444
intro 11445
mp 10984 1977 1977
intro 11447
intro 11448
mp 10986 1977 11449
intro 11450
dne 11451
mp 10984 11446 11452
intro 11453
mp 10980 1977 1977
intro 11455
intro 11456
mp 10986 1977 11457
intro 11458
dne 11459
mp 10980 11454 11460
intro 11461
mp 10987 11462 1977
mp 11191 1977 11463
intro 11464
gen 11465
mp 10989 11180 11466
intro 11467
dne 11468
mp 10965 1977 11469
intro 11470
gen 11471
mp 2232 2249 11472
intro 11473
dne 11474
mp 10954 1977 11475
intro 11476
gen 11477
mp 10864 10943 11478
intro 11479
dne 11480
intro 11481
= 25 183
imp 11483 89
all 11484
imp 11485 89
imp 201 123
imp 11486 11487
spec 139 208 11114
spec 11488 17 11489
spec 117 1 1977
mp 117 11490 11491
mp 272 11492 1977
mp 560 11482 11493
intro 11494
intro 11495
gen 11496
mp 10883 10942 11497
mp 10867 10870 11498
intro 11499
intro 11500
intro 11501
gen 11502
gen 11503
gen 11504
gen 11505
mp 909 10858 11506
intro 11507
+ 745 5
= 11509 421
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 861 11514
imp 11515 89
+ 745 17
= 11517 421
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 735 11522
imp 11523 89
= 443 10967
imp 11525 89
all 11526
imp 11527 89
* 10967 1
+ 11529 127
= 11530 782
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
= 7 10967
imp 11538 89
all 11539
imp 11540 89
+ 11529 5
= 11542 782
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11541 11547
imp 11548 89
imp 11549 465
imp 11537 11550
* 10994 1
+ 11552 17
= 11553 789
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 10998 11558
imp 11559 89
= 7 10994
imp 11561 89
all 11562
imp 11563 89
+ 11552 5
= 11565 789
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 119
imp 11560 11573
all 11574
= 832 934
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 831 11580
imp 11581 89
= 580 934
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 578 11587
imp 11588 89
imp 11589 119
imp 11582 11590
all 11591
all 11592
spec 851 142 1977
spec 11593 593 11594
spec 11575 5 11595
spec 11551 1 11596
+ 10972 5
= 782 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11541 11603
imp 11604 89
imp 11605 11549
* 784 1
+ 11607 5
= 11608 789
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 788 11613
imp 11614 89
imp 798 11615
all 11616
= 934 609
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 598 11622
imp 11623 89
= 600 934
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 598 11629
imp 11630 89
imp 11624 11631
all 11632
all 11633
spec 856 142 1977
spec 11634 127 11635
spec 11617 17 11636
spec 11606 5 11637
mp 744 11638 1977
mp 11524 11597 11639
spec 11606 1 11637
mp 869 11641 1977
mp 11516 11640 11642
intro 11643
intro 11644
gen 11645
gen 11646
gen 11647
gen 11648
gen 11649
mp 876 11508 11650
intro 11651
mp 598 1977 1977
intro 11653
intro 11654
mp 615 1977 11655
intro 11656
dne 11657
mp 598 1977 11658
mp 613 1977 1977
intro 11660
intro 11661
mp 615 1977 11662
intro 11663
dne 11664
spec 11519 1 1977
* 703 5
+ 11667 17
= 11668 1
subst 4824 142 609 1977 5088
= 11668 42
= 745 736
spec 66 594 1977
spec 11672 1 11673
refl 600
law 11675
subst 11671 599 608 11674 11676
subst 11669 609 142 11670 11677
mp 601 11666 11678
intro 11679
mp 11521 1977 11680
intro 11681
gen 11682
mp 612 11665 11683
intro 11684
dne 11685
mp 604 11659 11686
intro 11687
intro 11688
gen 11689
gen 11690
gen 11691
gen 11692
mp 857 11652 11693
intro 11694
imp 432 89
all 11696
= 127 17
+ 427 17
= 428 11699
= 5398 9135
= 142 127
imp 11701 11702
= 8845 13
imp 11704 8037
all 11705
spec 46 127 1977
spec 11706 17 11707
spec 11703 427 11708
* 422 17
+ 11710 142
= 11711 1
* 422 1
+ 11713 127
+ 11710 127
= 11714 11715
= 443 422
imp 11717 89
all 11718
imp 11719 89
= 352 2453
imp 11721 89
all 11722
imp 11723 89
+ 10331 127
= 11725 782
+ 11713 142
= 11727 782
imp 11728 219
imp 11726 11729
imp 11724 11730
= 2365 2455
imp 11732 89
all 11733
imp 11734 89
+ 10478 142
= 11736 789
* 2453 1
+ 11738 421
= 11739 789
imp 11740 219
imp 11737 11741
imp 11735 11742
all 11743
= 3869 2457
imp 11745 89
all 11746
imp 11747 89
+ 10678 421
= 11749 934
* 2455 1
+ 11751 17
= 11752 934
imp 11753 219
imp 11750 11754
imp 11748 11755
all 11756
all 11757
= 352 2459
imp 11759 89
all 11760
imp 11761 89
* 2457 5
+ 11763 127
= 11764 1505
* 2457 1
+ 11766 17
= 11767 1505
imp 11768 219
imp 11765 11769
imp 11762 11770
all 11771
all 11772
all 11773
= 428 1512
= 431 1512
imp 11776 219
imp 11775 11777
imp 426 11778
all 11779
all 11780
all 11781
all 11782
spec 440 421 1977
spec 11783 142 11784
spec 11774 17 11785
spec 11758 127 11786
spec 11744 1 11787
spec 11731 5 11788
mp 11720 11789 1977
mp 432 11790 1977
mp 429 11791 1977
mp 123 6382 11792
= 2365 2453
imp 11794 89
all 11795
imp 11796 89
= 11711 782
= 11714 782
imp 11799 560
imp 11798 11800
imp 11797 11801
= 3869 2455
imp 11803 89
all 11804
imp 11805 89
+ 10478 421
= 11807 789
+ 11738 142
= 11809 789
imp 11810 219
imp 11808 11811
imp 11806 11812
all 11813
= 4257 2457
imp 11815 89
all 11816
imp 11817 89
+ 10678 782
= 11819 934
imp 11820 11754
imp 11818 11821
all 11822
all 11823
spec 11774 127 11785
spec 11824 17 11825
spec 11814 5 11826
spec 11802 1 11827
mp 426 11828 1977
mp 429 11829 1977
mp 432 11830 1977
mp 219 11793 11831
subst 1010 5 1 11832 4166
subst 1684 1 5 11833 5310
refl 11699
law 11835
subst 11716 5 1 11834 11836
= 1 11725
refl 431
law 11839
subst 11838 431 421 1977 11840
subst 4582 431 11699 11837 11841
subst 11712 421 11699 11842 1977
mp 11700 11709 11843
mp 11698 1977 11844
intro 11845
gen 11846
mp 11697 1977 11847
intro 11848
dne 11849
mp 37 1977 11850
intro 11851
gen 11852
mp 835 1977 11853
intro 11854
dne 11855
intro 11856
mp 843 1977 1977
intro 11858
intro 11859
mp 845 1977 11860
intro 11861
dne 11862
mp 843 11857 11863
intro 11864
mp 578 1977 1977
intro 11866
intro 11867
mp 845 1977 11868
intro 11869
dne 11870
mp 578 11865 11871
intro 11872
mp 846 11873 1977
intro 11874
mp 836 1977 1977
intro 11876
intro 11877
mp 838 1977 11878
intro 11879
dne 11880
mp 836 11875 11881
intro 11882
intro 10133
intro 11884
mp 838 1977 11885
intro 11886
dne 11887
mp 831 11883 11888
intro 11889
mp 839 11890 1977
intro 11891
intro 11892
gen 11893
gen 11894
gen 11895
gen 11896
mp 852 11695 11897
intro 11898
+ 5 608
= 11900 142
spec 7341 608 1977
* 5 703
+ 17 11903
= 11904 1
spec 5528 608 5529
subst 11905 609 142 11670 11906
mp 11901 11902 11907
intro 11908
mp 7343 1977 11909
intro 11910
gen 11911
mp 612 11665 11912
intro 11913
dne 11914
intro 11915
gen 11916
gen 11917
gen 11918
gen 11919
mp 827 11899 11920
intro 11921
* 6 421
s 11923
* 11924 1
* 10967 17
s 11926
= 11925 11927
imp 11928 89
all 11929
imp 11930 89
imp 288 11931
all 11932
imp 11933 89
all 11934
imp 219 655
imp 253 11936
all 11937
* 6 782
s 11939
* 11940 1
* 1731 17
s 11942
= 11941 11943
imp 11944 89
all 11945
imp 11946 89
imp 272 11947
all 11948
imp 11949 89
all 11950
imp 11951 89
imp 11938 11952
imp 647 11953
spec 717 17 1977
spec 11954 5 11955
mp 284 11956 1977
mp 770 11957 1977
+ 10972 127
= 5 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11528 11964
imp 11965 89
imp 943 10622
imp 927 11967
all 11968
all 11969
imp 11970 89
imp 11966 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
s 11667
* 702 421
+ 11978 17
* 11977 11979
+ 421 11980
= 11981 737
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 735 11986
imp 11987 89
* 10994 127
s 11989
* 10993 789
+ 11991 142
* 11990 11992
+ 789 11993
= 11994 791
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 788 11999
imp 12000 89
imp 798 12001
imp 781 12002
all 12003
all 12004
imp 12005 89
imp 11988 12006
imp 12007 89
s 599
* 593 142
+ 12010 5
* 12009 12011
+ 142 12012
spec 11974 12013 1977
= 25 702
imp 12015 89
all 12016
imp 12017 89
imp 136 11257
spec 190 5 1977
spec 12019 593 12020
= 143 702
imp 12022 89
all 12023
imp 12024 89
= 128 421
imp 12026 89
all 12027
imp 12028 89
imp 9703 136
imp 12029 12030
= 143 17
imp 12032 89
all 12033
imp 12034 89
imp 123 880
imp 12035 12036
all 12037
spec 140 5 1977
spec 12038 127 12039
spec 12031 593 12040
mp 7258 12041 1977
+ 2080 1
= 12043 702
imp 12044 89
all 12045
imp 12046 89
= 143 2080
imp 12048 89
all 12049
imp 12050 89
= 3900 2111
imp 12052 89
all 12053
imp 12054 89
+ 2111 1
= 12056 5
imp 12057 89
all 12058
imp 12059 89
imp 12060 9703
imp 12055 12061
= 3947 17
imp 12063 89
all 12064
imp 12065 89
imp 123 10386
imp 12066 12067
all 12068
spec 140 127 1977
spec 12069 1715 12070
spec 12062 593 12071
= 127 1715
spec 9725 1715 9726
= 1 2080
spec 56 127 1977
refl 1715
law 12077
subst 12075 1715 127 12076 12078
mp 12073 12074 12079
mp 12051 12072 12080
= 249 442
imp 12082 89
all 12083
imp 12084 89
= 249 351
imp 12086 89
all 12087
imp 12088 89
= 12056 427
imp 12090 89
all 12091
imp 12092 89
imp 9703 12093
imp 12089 12094
= 249 422
imp 12096 89
all 12097
imp 12098 89
* 51 17
+ 12100 1
= 12101 10331
imp 12102 89
all 12103
imp 12104 89
imp 123 12105
imp 12099 12106
all 12107
= 12101 163
imp 12109 89
all 12110
imp 12111 89
imp 123 12112
imp 284 12113
all 12114
all 12115
spec 172 51 1977
spec 12116 183 12117
spec 12108 127 12118
spec 12095 127 12119
spec 536 17 1977
mp 12085 12120 12121
mp 3967 12122 3969
mp 12047 12081 12123
mp 12025 12042 12124
mp 12018 12021 12125
mp 735 1977 12126
* 1 12011
+ 12128 142
* 12129 594
+ 12130 5
= 12013 12131
spec 11983 12129 1977
s 745
* 12134 11979
+ 421 12135
* 1 11979
+ 12137 421
* 12138 703
+ 12139 17
= 12136 12140
s 11529
* 10966 782
+ 12143 5
* 12142 12144
+ 782 12145
* 1 12144
+ 12147 782
* 12148 10967
+ 12149 5
= 12146 12150
all 12151
s 11552
* 10993 17
+ 12154 5
* 12153 12155
+ 17 12156
* 1 12155
+ 12158 17
* 12159 10994
+ 12160 5
= 12157 12161
all 12162
all 12163
spec 730 593 1977
spec 12164 142 12165
spec 12152 5 12166
spec 12141 1 12167
mp 12132 12133 12168
intro 12169
mp 11985 12127 12170
intro 12171
mp 11988 1977 12172
= 11607 11993
imp 12174 89
all 12175
imp 12176 89
* 2171 1
= 12178 5
imp 12179 89
all 12180
imp 12181 89
+ 934 5
= 12183 2177
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 2175 12188
imp 12189 89
imp 12182 12190
imp 2184 12191
+ 12143 127
* 11927 12193
* 351 934
s 12195
= 184 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 17
= 1505 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
* 12196 1
= 12210 5
imp 12211 89
all 12212
imp 12213 89
+ 1505 5
= 12215 12202
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12200 12220
imp 12221 89
imp 12214 12222
imp 12209 12223
all 12224
* 2410 1
= 12226 5
imp 12227 89
all 12228
imp 12229 89
+ 1512 5
= 12231 2416
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 2414 12236
imp 12237 89
imp 12230 12238
imp 2423 12239
all 12240
all 12241
= 1488 737
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 735 12247
imp 12248 89
+ 1488 5
= 12250 737
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 735 12255
imp 12256 89
imp 749 12257
imp 12249 12258
all 12259
all 12260
all 12261
spec 763 782 1977
spec 12262 421 12263
spec 12242 5 12264
spec 12225 1 12265
spec 12192 12194 12266
mp 798 12267 1977
= 11607 11990
imp 12269 89
all 12270
imp 12271 89
* 2453 789
s 12273
* 12274 142
s 12275
= 12178 12276
imp 12277 89
all 12278
imp 12279 89
* 12276 5
= 12178 12281
imp 12282 89
all 12283
imp 12284 89
imp 12280 12285
= 12210 17
imp 12287 89
all 12288
imp 12289 89
= 12210 69
imp 12291 89
all 12292
imp 12293 89
imp 12290 12294
all 12295
spec 552 11924 1977
spec 12296 11927 12297
spec 12286 12193 12298
* 6 789
s 12300
* 12301 1
= 12302 12276
imp 12303 89
all 12304
imp 12305 89
imp 7804 12306
spec 12307 5 1977
mp 781 12308 1977
mp 12272 12299 12309
mp 12177 12268 12310
intro 12311
intro 12312
gen 12313
gen 12314
mp 12005 12173 12315
intro 12316
mp 12008 12014 12317
intro 12318
mp 11976 1977 12319
intro 12320
gen 12321
mp 11935 11958 12322
intro 12323
dne 12324
intro 12325
intro 12326
intro 12327
gen 12328
gen 12329
gen 12330
gen 12331
mp 822 11922 12332
intro 12333
mp 735 1977 1977
intro 12335
intro 12336
mp 743 1977 12337
intro 12338
dne 12339
mp 735 1977 12340
mp 741 1977 1977
intro 12342
intro 12343
mp 743 1977 12344
intro 12345
dne 12346
+ 782 17
= 12348 11959
imp 12349 89
all 12350
imp 12351 89
= 11529 17
imp 12353 89
all 12354
+ 789 127
+ 10999 142
= 12356 12357
imp 12358 89
all 12359
imp 12360 89
* 8 10967
+ 12362 127
= 12348 12363
spec 12359 8 1977
* 18 10994
+ 12366 142
= 9135 12367
* 5 10967
+ 12369 127
subst 5301 782 12370 1977 5303
* 17 10994
+ 12372 142
+ 12373 1
= 12374 12367
* 10994 5
= 1 12376
refl 11529
law 12378
subst 12377 11529 17 1977 12379
subst 991 17 11529 12380 5218
+ 12373 12376
= 12382 1
* 1 5779
* 5 5779
+ 6156 127
+ 12385 12386
+ 5 12387
+ 5807 12388
+ 12384 12389
+ 1 12390
= 1 12367
= 12367 1
+ 12385 6156
+ 5 12394
+ 5807 12395
+ 12384 12396
+ 1 12397
+ 12398 127
* 5 6966
* 17 6966
+ 12401 5910
+ 17 12402
+ 6110 12403
+ 12400 12404
+ 5 12405
+ 12406 142
= 12407 1
+ 12397 127
+ 1 12409
+ 12405 142
+ 5 12411
= 12412 8
= 12411 1
+ 12396 127
+ 12384 12415
+ 12404 142
+ 12400 12417
+ 12400 1
= 12418 12419
= 12417 1
+ 12395 127
+ 5807 12422
+ 12403 142
+ 6110 12424
+ 6110 1
= 12425 12426
= 12424 1
+ 12394 127
+ 5 12429
+ 12402 142
+ 17 12431
= 12432 25
+ 12402 1
+ 5910 1
+ 12401 12435
= 12434 12436
* 782 789
* 127 12438
+ 12439 5
+ 12440 1
+ 12439 8
= 12441 12442
all 12443
spec 23 12385 1977
spec 12444 6156 12445
spec 12437 127 12446
refl 12430
law 12448
subst 12433 12429 12387 12447 12449
+ 12403 1
+ 17 12434
= 12451 12452
spec 5409 12394 5410
spec 12453 127 12454
subst 12428 12430 12388 12450 12455
refl 12423
law 12457
subst 12427 12422 12388 12456 12458
+ 12404 1
+ 6110 12451
= 12460 12461
+ 6119 5
+ 12463 1
+ 6119 8
= 12464 12465
all 12466
spec 23 5807 1977
spec 12467 12395 12468
spec 12462 127 12469
subst 12421 12423 12389 12459 12470
refl 12416
law 12472
subst 12420 12415 12389 12471 12473
+ 12405 1
+ 12400 12460
= 12475 12476
* 17 12438
+ 12478 5
+ 12479 1
+ 12478 8
= 12480 12481
all 12482
spec 23 12384 1977
spec 12483 12396 12484
spec 12477 127 12485
subst 12414 12416 12390 12474 12486
refl 12410
law 12488
subst 12413 12409 12390 12487 12489
+ 12406 1
+ 5 12475
= 12491 12492
spec 23 1 1977
spec 22 12397 12494
spec 12493 127 12495
subst 12408 12410 12391 12490 12496
= 12367 5398
= 12366 1
+ 5779 421
+ 51 12500
* 13 12501
+ 6966 782
+ 51 12503
* 9553 12504
= 12505 1
+ 12384 5807
+ 1 12507
+ 12508 12395
+ 12400 6110
+ 5 12510
+ 12511 12403
= 12512 1
+ 12507 12395
+ 1 12514
+ 12510 12403
+ 5 12516
= 12517 8
+ 12510 1
+ 12400 12426
= 12519 12520
spec 12483 5807 12484
spec 12521 12395 12522
refl 12515
law 12524
subst 12518 12514 12397 12523 12525
+ 12511 1
+ 5 12519
= 12527 12528
spec 22 12507 12494
spec 12529 12395 12530
subst 12513 12515 12398 12526 12531
* 1 12501
* 5 12501
+ 12533 12534
* 5 12504
* 17 12504
+ 12536 12537
= 12538 1
+ 12508 12534
+ 12511 12537
= 12541 12527
= 12537 1
* 5 12500
+ 6593 12544
* 17 12503
+ 6578 12546
= 12547 1
+ 5 12544
+ 17 12546
= 12550 25
+ 6966 1
* 17 12552
+ 12401 70
= 12553 12554
* 127 8
+ 163 496
= 12556 12557
all 12558
spec 74 5 1977
spec 12559 5779 12560
spec 12555 421 12561
refl 12549
law 12563
subst 12551 12544 12394 12562 12564
+ 1 12546
= 12547 12566
spec 53 5 1977
refl 12545
law 12569
subst 12567 6593 5 12568 12570
subst 12548 12549 12395 12565 12571
* 17 249
+ 6578 70
= 12573 12574
spec 12559 51 12560
spec 12575 12500 12576
subst 12543 12545 12395 12572 12577
refl 12540
law 12579
subst 12542 12534 12395 12578 12580
+ 1 12537
= 12538 12582
= 12536 1
* 1 12500
+ 52 12585
* 5 12503
+ 6593 12587
= 12588 1
+ 1 12585
+ 5 12587
= 12591 8
* 5 12552
+ 12400 59
= 12593 12594
spec 74 1 1977
spec 73 5779 12596
spec 12595 421 12597
refl 12590
law 12599
subst 12592 12585 12507 12598 12600
+ 1 12587
= 12588 12602
spec 53 1 1977
refl 12586
law 12605
subst 12603 52 1 12604 12606
subst 12589 12590 12508 12601 12607
* 5 249
+ 6593 59
= 12609 12610
spec 73 51 12596
spec 12611 12500 12612
subst 12584 12586 12508 12608 12613
refl 12535
law 12615
subst 12583 12533 12508 12614 12616
subst 12539 12540 12509 12581 12617
* 9553 1
+ 59 70
= 12619 12620
spec 80 1 1977
spec 79 5 12622
spec 12621 12501 12623
subst 12506 12535 12509 12618 12624
subst 12506 12509 12398 12532 12625
* 13 10967
* 9553 10994
= 12628 12619
= 10994 1
+ 12500 51
+ 12503 51
= 12632 1
+ 51 421
+ 5779 12634
+ 6966 249
+ 51 12552
= 12636 12637
+ 12438 8
+ 12438 1
+ 5 12640
= 12639 12641
all 12642
spec 34 5779 1977
spec 12643 51 12644
spec 12638 421 12645
+ 421 51
+ 5779 12647
+ 782 51
+ 6966 12649
= 12650 12552
spec 9205 51 9206
refl 12648
law 12653
subst 12651 12647 12634 12652 12654
+ 12503 1
+ 6966 3947
= 12656 12657
+ 12438 5
+ 12659 1
= 12660 12639
all 12661
spec 23 5779 1977
spec 12662 421 12663
spec 12658 51 12664
subst 12633 12648 12635 12655 12665
subst 12633 12635 12501 12646 12666
s 12500
= 1 12632
+ 12500 0
s 12670
+ 12503 0
s 12672
= 12673 208
add0 12500
law 12675
refl 12671
law 12677
subst 12674 12670 12500 12676 12678
addS 12500 0
law 12680
subst 12633 12671 12668 12679 12681
refl 12631
law 12683
subst 12669 12631 12668 12682 12684
= 10994 208
= 10993 1
* 5442 421
* 12634 782
= 12689 1
+ 421 5779
spec 9205 5779 9206
+ 2111 5779
+ 2140 6966
+ 1 6966
= 12694 12695
refl 12693
law 12697
subst 12696 2111 421 5915 12698
* 12634 1
+ 55 1083
= 12700 12701
* 5454 1
+ 55 59
= 12703 12704
all 12705
spec 80 51 1977
spec 12706 142 12707
spec 12702 421 12708
subst 12690 12693 12691 12699 12709
subst 12690 12691 12500 12692 12710
= 10993 6228
= 422 1
spec 8846 51 8847
= 1 12647
= 12647 1
+ 421 0
s 12717
= 12718 208
add0 142
law 12720
refl 5470
law 12722
subst 12719 5469 142 12721 12723
addS 142 0
law 12725
subst 12716 5470 351 12724 12726
refl 5395
law 12728
subst 12715 5395 351 12727 12729
subst 12713 5395 5442 12714 12730
refl 10966
law 12732
subst 12712 351 5442 12731 12733
subst 12687 12688 12500 12711 12734
refl 10967
law 12736
subst 12686 10966 12500 12735 12737
subst 12630 12668 12631 12685 12738
subst 12630 12631 12501 12667 12739
refl 12627
law 12741
subst 12629 10967 12501 12740 12742
= 12366 10999
refl 12362
law 12745
subst 12744 8 13 9575 12746
subst 12499 12627 12502 12743 12747
subst 12499 12502 12398 12626 12748
refl 12363
law 12750
subst 12498 12362 12398 12749 12751
subst 12393 12399 12391 12497 12752
subst 12392 12363 12391 12753 12751
+ 12388 12508
+ 5910 142
+ 12401 12756
+ 17 12757
+ 12758 12511
= 12759 1
+ 5807 12387
+ 12384 12761
+ 1 12762
+ 5 12763
+ 6110 12757
+ 12400 12765
+ 5 12766
+ 17 12767
= 12768 1
+ 5 12762
+ 1 12770
+ 17 12766
+ 5 12772
= 12773 8
= 12772 1
+ 5 12761
+ 12384 12776
+ 17 12765
+ 12400 12778
= 12779 12419
+ 17 12426
+ 6110 25
= 12781 12782
spec 5389 5807 5390
spec 12783 12387 12784
refl 12777
law 12786
subst 12780 12776 12389 12785 12787
+ 17 12419
+ 12400 25
= 12789 12790
spec 5389 12384 5390
spec 12791 12761 12792
subst 12775 12777 12390 12788 12793
refl 12771
law 12795
subst 12774 12770 12390 12794 12796
spec 5389 1 5390
spec 32 12762 12798
subst 12769 12771 12391 12797 12799
+ 12387 12508
+ 5 12801
+ 12757 12511
+ 17 12803
= 12804 25
= 12803 1
+ 5807 12386
+ 12384 12807
+ 1 12808
+ 12385 12809
+ 6110 12756
+ 12400 12811
+ 5 12812
+ 12401 12813
= 12814 1
+ 12385 12808
+ 1 12816
+ 12401 12812
+ 5 12818
= 12819 8
= 12818 1
+ 12385 12807
+ 12384 12822
+ 12401 12811
+ 12400 12824
= 12825 12419
+ 12401 12426
+ 12401 1
+ 6110 12828
= 12827 12829
+ 12439 1
+ 5 12831
= 12442 12832
all 12833
spec 34 12385 1977
spec 12834 5807 12835
spec 12830 12386 12836
refl 12823
law 12838
subst 12826 12822 12761 12837 12839
+ 12401 12419
+ 12400 12828
= 12841 12842
spec 12834 12384 12835
spec 12843 12807 12844
subst 12821 12823 12762 12840 12845
refl 12817
law 12847
subst 12820 12816 12762 12846 12848
+ 12401 8
+ 5 12828
= 12850 12851
spec 12834 1 12835
spec 12852 12808 12853
subst 12815 12817 12763 12849 12854
+ 12386 12508
+ 12385 12856
+ 12756 12511
+ 12401 12858
= 12859 12828
= 12858 1
+ 5807 127
+ 12384 12862
+ 1 12863
+ 6156 12864
+ 6110 142
+ 12400 12866
+ 5 12867
+ 5910 12868
= 12869 1
+ 6156 12863
+ 1 12871
+ 5910 12867
+ 5 12873
= 12874 8
= 12873 1
+ 6156 12862
+ 12384 12877
+ 5910 12866
+ 12400 12879
= 12880 12419
+ 5910 12426
+ 6110 12435
= 12882 12883
+ 8775 8
+ 8775 1
+ 5 12886
= 12885 12887
all 12888
spec 34 6156 1977
spec 12889 5807 12890
spec 12884 127 12891
refl 12878
law 12893
subst 12881 12877 12807 12892 12894
+ 5910 12419
+ 12400 12435
= 12896 12897
spec 12889 12384 12890
spec 12898 12862 12899
subst 12876 12878 12808 12895 12900
refl 12872
law 12902
subst 12875 12871 12808 12901 12903
+ 5910 8
+ 5 12435
= 12905 12906
spec 12889 1 12890
spec 12907 12863 12908
subst 12870 12872 12809 12904 12909
+ 127 12508
+ 6156 12911
+ 142 12511
+ 5910 12913
= 12914 12435
= 12913 1
+ 127 12507
+ 1 12917
+ 142 12510
+ 5 12919
= 12920 8
= 12919 1
+ 127 5807
+ 12384 12923
+ 142 6110
+ 12400 12925
= 12926 12419
spec 5399 5807 5400
refl 12924
law 12929
subst 12927 12923 12862 12928 12930
+ 142 12419
+ 12400 143
= 12932 12933
spec 5520 12384 5521
spec 12934 5807 12935
subst 12922 12924 12863 12931 12936
refl 12918
law 12938
subst 12921 12917 12863 12937 12939
+ 142 8
+ 5 143
= 12941 12942
spec 5520 1 5521
spec 12943 12507 12944
subst 12916 12918 12864 12940 12945
refl 12912
law 12947
subst 12915 12911 12864 12946 12948
+ 12756 1
+ 5910 143
= 12950 12951
+ 8775 5
+ 12953 1
= 12954 12885
all 12955
spec 23 6156 1977
spec 12956 127 12957
spec 12952 12508 12958
subst 12861 12912 12865 12949 12959
subst 12861 12865 12809 12910 12960
refl 12857
law 12962
subst 12860 12856 12809 12961 12963
+ 12757 1
+ 12401 12950
= 12965 12966
spec 12444 12386 12445
spec 12967 12508 12968
subst 12806 12857 12810 12964 12969
subst 12806 12810 12763 12855 12970
refl 12802
law 12972
subst 12805 12801 12763 12971 12973
+ 12758 1
+ 17 12965
= 12975 12976
spec 5409 12387 5410
spec 12977 12508 12978
subst 12760 12802 12764 12974 12979
subst 12760 12764 12391 12800 12980
+ 12388 11529
+ 12758 12376
= 12983 12975
= 12376 1
* 12501 1
* 12504 5
= 12987 1
* 12500 1
+ 55 12989
* 51 5
* 12503 5
+ 12991 12992
= 12993 1
+ 1 12989
+ 5 12992
= 12996 8
= 12992 1
+ 7163 1083
* 6966 5
+ 13000 6977
= 13001 1
+ 12384 1083
+ 12400 6977
= 13004 12419
spec 6229 1 6230
refl 13003
law 13007
subst 13005 1083 5807 13006 13008
= 13001 9871
= 13000 1
* 142 5807
* 421 6110
= 13013 1
* 7137 421
* 6156 1
* 5 1083
= 13016 13017
spec 85 142 8737
spec 13018 421 13019
* 1115 421
* 1081 782
= 13022 6228
spec 5808 1 5809
refl 13021
law 13025
subst 13023 1115 7137 13024 13026
= 1 13022
spec 7226 1 7227
spec 7149 421 13029
subst 13028 13021 13012 13030 13026
subst 13014 13021 13015 13027 13031
subst 13014 13015 12384 13020 13032
* 421 6977
= 13034 1083
refl 7164
law 13036
subst 13035 1083 5807 13006 13037
* 6966 1
* 421 5919
= 13039 13040
spec 7226 421 7227
spec 13041 1 13042
subst 13011 7164 13012 13038 13043
subst 13011 13012 12384 13033 13044
refl 12999
law 13046
subst 13010 7163 12384 13045 13047
subst 13002 13003 12507 13009 13048
* 12503 1
+ 13039 5919
= 13050 13051
* 12659 1
* 12438 1
+ 13054 59
= 13053 13055
all 13056
spec 80 5779 1977
spec 13057 421 13058
spec 13052 1 13059
subst 12998 12999 12507 13049 13060
refl 12995
law 13062
subst 12997 12989 12507 13061 13063
+ 1 12992
= 12993 13065
spec 56 1 1977
refl 12990
law 13068
subst 13066 55 1 13067 13069
subst 12994 12995 12508 13064 13070
* 12504 1
+ 55 13050
= 13072 13073
spec 12706 12500 12707
spec 13074 1 13075
subst 12988 12990 12508 13071 13076
= 12376 64
subst 13078 10967 12501 12740 12379
subst 12985 12986 12508 13077 13079
refl 12982
law 13081
subst 12984 11529 12508 13080 13082
+ 1 12376
= 12382 13084
= 12373 1
= 12373 5398
= 12372 1
= 12372 70
refl 12369
law 13090
subst 13089 10967 12501 12740 13091
subst 13088 12534 12395 12578 13092
refl 12370
law 13094
subst 13087 12369 12395 13093 13095
subst 13086 12422 12388 12456 13096
+ 12370 11529
refl 13098
law 13099
subst 13085 12370 12388 13097 13100
subst 12383 12982 12755 13083 13101
subst 12383 12755 12391 12981 13102
subst 12383 12391 12363 12754 13103
subst 12375 11529 17 12381 13104
subst 12368 12370 782 12371 13105
mp 12364 12365 13106
intro 13107
mp 12361 1977 13108
intro 13109
gen 13110
mp 12355 1977 13111
intro 13112
dne 13113
mp 12352 1977 13114
intro 13115
gen 13116
mp 740 12347 13117
intro 13118
dne 13119
mp 754 12341 13120
intro 13121
intro 13122
intro 13123
gen 13124
gen 13125
gen 13126
gen 13127
gen 13128
mp 764 12334 13129
intro 13130
* 910 449
+ 127 13132
= 13133 1
* 1 1323
* 127 127
* 17 13136
* 1 13137
+ 17 1286
+ 5 13139
+ 13138 13140
+ 10215 13141
+ 13135 13142
+ 64 13143
* 5 449
+ 13145 127
* 13146 351
+ 13147 17
= 1 13148
= 13148 1
+ 13138 13139
+ 10215 13151
+ 13135 13152
+ 64 13153
+ 13154 5
* 5 1281
* 142 142
* 127 13157
* 5 13158
+ 127 5652
+ 13159 13160
+ 7116 13161
+ 13156 13162
+ 1316 13163
+ 13164 17
= 13165 1
+ 13153 5
+ 64 13167
+ 13163 17
+ 1316 13169
+ 1316 1
= 13170 13171
= 13169 1
+ 13152 5
+ 13135 13174
+ 13162 17
+ 13156 13176
+ 13156 1
= 13177 13178
= 13176 1
+ 13151 5
+ 10215 13181
+ 13161 17
+ 7116 13183
+ 7116 1
= 13184 13185
= 13183 1
+ 13139 5
+ 13138 13188
+ 13160 17
+ 13159 13190
+ 13159 1
= 13191 13192
= 13190 1
+ 5 1286
+ 17 13195
+ 127 25
+ 17 128
= 13197 13198
all 12943
spec 34 17 1977
spec 13200 5 13201
spec 13199 1286 13202
+ 1286 5
+ 17 13204
+ 5652 17
+ 127 13206
= 13207 128
+ 5652 1
+ 1 5652
= 13209 13210
spec 15 1286 1977
spec 13211 5 13212
refl 13205
law 13214
subst 13208 13204 13195 13213 13215
+ 13160 1
+ 127 13209
= 13217 13218
= 9611 12941
all 13220
spec 23 17 1977
spec 13221 1286 13222
spec 13219 5 13223
subst 13194 13205 13196 13216 13224
subst 13194 13196 13140 13203 13225
refl 13189
law 13227
subst 13193 13188 13140 13226 13228
+ 13161 1
+ 13159 13217
= 13230 13231
* 421 421
* 142 13233
* 17 13234
+ 13235 5
+ 13236 1
+ 13235 8
= 13237 13238
all 13239
spec 23 13138 1977
spec 13240 13139 13241
spec 13232 5 13242
subst 13187 13189 13141 13229 13243
refl 13182
law 13245
subst 13186 13181 13141 13244 13246
+ 13162 1
+ 7116 13230
= 13248 13249
* 17 5779
+ 13251 5
+ 13252 1
+ 13251 8
= 13253 13254
all 13255
spec 23 10215 1977
spec 13256 13151 13257
spec 13250 5 13258
subst 13180 13182 13142 13247 13259
refl 13175
law 13261
subst 13179 13174 13142 13260 13262
+ 13163 1
+ 13156 13248
= 13264 13265
* 17 6718
+ 13267 5
+ 13268 1
+ 13267 8
= 13269 13270
all 13271
spec 23 13135 1977
spec 13272 13152 13273
spec 13266 5 13274
subst 13173 13175 13143 13263 13275
refl 13168
law 13277
subst 13172 13167 13143 13276 13278
+ 13164 1
+ 1316 13264
= 13280 13281
+ 13204 1
+ 1286 8
= 13283 13284
all 13285
spec 23 64 1977
spec 13286 13153 13287
spec 13282 5 13288
subst 13166 13168 13144 13279 13289
= 13148 42
= 13147 1
+ 10215 17
+ 64 13293
* 13294 5381
+ 7116 127
+ 1316 13296
* 13297 5442
= 13298 1
+ 64 13135
+ 13300 13152
+ 1316 13156
+ 13302 1
+ 1316 13178
= 13303 13304
spec 13286 13135 13287
spec 13305 13152 13306
* 64 5381
* 13293 5381
+ 13308 13309
* 1316 5442
* 13296 5442
+ 13311 13312
= 13313 1
+ 13300 13309
+ 13302 13312
= 13316 13303
= 13312 1
+ 10215 13138
+ 13319 13139
+ 7116 13159
+ 13321 1
+ 7116 13192
= 13322 13323
spec 13256 13138 13257
spec 13324 13139 13325
* 10215 5381
* 17 5381
+ 13327 13328
* 7116 5442
* 127 5442
+ 13330 13331
= 13332 1
+ 13319 13328
+ 13321 13331
= 13335 13322
= 13331 1
+ 6578 1286
* 127 51
+ 13339 5652
= 13340 13210
refl 13338
law 13342
subst 13341 6578 17 6579 13343
* 127 249
+ 13339 496
= 13345 13346
* 142 8
+ 458 1115
= 13348 13349
all 13350
spec 74 17 1977
spec 13351 51 13352
spec 13347 127 13353
subst 13337 13338 13139 13344 13354
refl 13334
law 13356
subst 13336 13328 13139 13355 13357
+ 1 13331
= 13332 13359
= 13330 1
* 10215 51
* 10215 127
+ 13362 13363
* 7116 51
* 7116 142
+ 13365 13366
= 13367 1
+ 10215 13363
+ 7116 13366
= 13370 13185
= 13366 1
* 1286 127
* 1 13373
* 5652 142
* 5 13375
= 13376 59
spec 10271 127 10272
refl 13374
law 13379
subst 13377 13373 13137 13378 13380
* 7116 1
* 5 10269
= 13382 13383
spec 85 1286 8737
spec 13384 127 13385
subst 13372 13374 13138 13381 13386
refl 13369
law 13388
subst 13371 13363 13138 13387 13389
+ 1 13366
= 13367 13391
spec 53 10215 1977
refl 13364
law 13394
subst 13392 13362 10215 13393 13395
subst 13368 13369 13319 13390 13396
* 7116 249
+ 13365 13382
= 13398 13399
* 13251 8
* 13251 5
* 13251 1
+ 13402 13403
= 13401 13404
all 13405
spec 74 10215 1977
spec 13406 51 13407
spec 13400 127 13408
subst 13361 13364 13319 13397 13409
refl 13329
law 13411
subst 13360 13327 13319 13410 13412
subst 13333 13334 13320 13358 13413
* 13296 1
+ 13382 496
= 13415 13416
* 13252 1
+ 13403 59
= 13418 13419
all 13420
spec 80 10215 1977
spec 13421 17 13422
spec 13417 5381 13423
subst 13318 13329 13320 13414 13424
subst 13318 13320 13152 13326 13425
refl 13315
law 13427
subst 13317 13309 13152 13426 13428
+ 1 13312
= 13313 13430
= 13311 1
* 64 51
* 64 127
+ 13433 13434
* 1316 51
* 1316 142
+ 13436 13437
= 13438 1
+ 64 13434
+ 1316 13437
= 13441 13171
* 5 70
= 1317 13443
spec 85 5 8737
spec 13444 127 13445
refl 13440
law 13447
subst 13442 13434 13135 13446 13448
+ 1 13437
= 13438 13450
spec 53 64 1977
refl 13435
law 13453
subst 13451 13433 64 13452 13454
subst 13439 13440 13300 13449 13455
* 1316 249
+ 13436 1317
= 13457 13458
* 1286 8
* 1286 5
+ 13461 6683
= 13460 13462
all 13463
spec 74 64 1977
spec 13464 51 13465
spec 13459 127 13466
subst 13432 13435 13300 13456 13467
refl 13310
law 13469
subst 13431 13308 13300 13468 13470
subst 13314 13315 13301 13429 13471
* 13297 1
+ 1317 13415
= 13473 13474
* 13204 1
+ 6683 59
= 13476 13477
all 13478
spec 80 64 1977
spec 13479 13293 13480
spec 13475 5381 13481
subst 13299 13310 13301 13472 13482
subst 13299 13301 13154 13307 13483
* 13294 442
* 13297 351
= 13486 13473
refl 13485
law 13488
subst 13487 442 5381 5483 13489
* 1 351
= 13147 13491
= 13146 1
+ 64 10215
+ 13494 17
+ 1316 7116
+ 13496 1
+ 1316 13185
= 13497 13498
spec 13286 10215 13287
spec 13499 17 13500
= 13146 9135
= 13145 1
* 1 13195
* 5 25
+ 1316 59
= 13505 13506
spec 73 5 12596
spec 13507 1286 13508
= 13145 59
= 449 1
= 449 42
refl 720
law 13513
subst 13512 289 1286 10224 13514
subst 13511 13204 13195 13213 13515
refl 723
law 13517
subst 13510 720 13195 13516 13518
subst 13503 13504 13494 13509 13519
refl 724
law 13521
subst 13502 723 13494 13520 13522
subst 13493 13495 13294 13501 13523
refl 725
law 13525
subst 13492 724 13294 13524 13526
subst 13292 13485 13295 13490 13527
subst 13292 13295 13154 13484 13528
refl 726
law 13530
subst 13291 725 13154 13529 13531
subst 13150 13155 13144 13290 13532
subst 13149 726 13144 13533 13531
+ 13138 13195
+ 10215 13535
+ 13135 13536
+ 64 13537
+ 17 13538
+ 17 5652
+ 13159 13540
+ 7116 13541
+ 13156 13542
+ 1316 13543
+ 127 13544
= 13545 1
+ 17 13537
+ 64 13547
+ 127 13543
+ 1316 13549
= 13550 13171
= 13549 1
+ 17 13536
+ 13135 13553
+ 127 13542
+ 13156 13555
= 13556 13178
= 13555 1
+ 17 13535
+ 10215 13559
+ 127 13541
+ 7116 13561
= 13562 13185
= 13561 1
+ 13138 13196
+ 127 13540
+ 13159 13566
= 13567 13192
refl 13565
law 13569
subst 13568 13196 13140 13203 13570
+ 127 13192
+ 13159 128
= 13572 13573
spec 13200 13138 13201
spec 13574 13195 13575
subst 13564 13565 13141 13571 13576
refl 13560
law 13578
subst 13563 13559 13141 13577 13579
+ 127 13185
+ 7116 128
= 13581 13582
spec 13200 10215 13201
spec 13583 13535 13584
subst 13558 13560 13142 13580 13585
refl 13554
law 13587
subst 13557 13553 13142 13586 13588
+ 127 13178
+ 13156 128
= 13590 13591
spec 13200 13135 13201
spec 13592 13536 13593
subst 13552 13554 13143 13589 13594
refl 13548
law 13596
subst 13551 13547 13143 13595 13597
+ 127 13171
+ 1316 128
= 13599 13600
spec 13200 64 13201
spec 13601 13537 13602
subst 13546 13548 13144 13598 13603
= 13133 128
= 13132 1
+ 1 5632
+ 51 13607
* 13608 13195
+ 5 1318
+ 51 13610
* 13611 13540
= 13612 1
+ 13135 13319
+ 64 13614
+ 13195 13615
+ 13156 13321
+ 1316 13617
+ 13540 13618
= 13619 1
+ 13138 1286
+ 10215 13621
+ 13135 13622
+ 64 13623
+ 5 13624
+ 13159 5652
+ 7116 13626
+ 13156 13627
+ 1316 13628
+ 17 13629
= 13630 1
+ 5 13623
+ 64 13632
+ 17 13628
+ 1316 13634
= 13635 13171
= 13634 1
+ 5 13622
+ 13135 13638
+ 17 13627
+ 13156 13640
= 13641 13178
= 13640 1
+ 5 13621
+ 10215 13644
+ 17 13626
+ 7116 13646
= 13647 13185
+ 17 13192
+ 13159 25
= 13649 13650
spec 5389 13138 5390
spec 13651 1286 13652
refl 13645
law 13654
subst 13648 13644 13535 13653 13655
+ 17 13185
+ 7116 25
= 13657 13658
spec 5389 10215 5390
spec 13659 13621 13660
subst 13643 13645 13536 13656 13661
refl 13639
law 13663
subst 13642 13638 13536 13662 13664
+ 17 13178
+ 13156 25
= 13666 13667
spec 5389 13135 5390
spec 13668 13622 13669
subst 13637 13639 13537 13665 13670
refl 13633
law 13672
subst 13636 13632 13537 13671 13673
+ 17 13171
+ 1316 25
= 13675 13676
spec 5389 64 5390
spec 13677 13623 13678
subst 13631 13633 13538 13674 13679
+ 1286 13615
+ 5 13681
+ 5652 13618
+ 17 13683
= 13684 25
= 13683 1
+ 1286 13614
+ 64 13687
+ 5652 13617
+ 1316 13689
= 13690 13171
= 13689 1
+ 1286 13319
+ 13135 13693
+ 5652 13321
+ 13156 13695
= 13696 13178
= 13695 1
+ 1286 13138
+ 10215 13699
+ 5652 13159
+ 7116 13701
= 13702 13185
spec 13211 13138 13212
refl 13700
law 13705
subst 13703 13699 13621 13704 13706
+ 5652 13185
+ 7116 13209
= 13708 13709
+ 5779 8
+ 5779 1
+ 5 13712
= 13711 13713
all 13714
spec 34 1286 1977
spec 13715 10215 13716
spec 13710 13138 13717
subst 13698 13700 13622 13707 13718
refl 13694
law 13720
subst 13697 13693 13622 13719 13721
+ 5652 13178
+ 13156 13209
= 13723 13724
spec 13715 13135 13716
spec 13725 13319 13726
subst 13692 13694 13623 13722 13727
refl 13688
law 13729
subst 13691 13687 13623 13728 13730
+ 5652 13171
+ 1316 13209
= 13732 13733
spec 13715 64 13716
spec 13734 13614 13735
subst 13686 13688 13624 13731 13736
refl 13682
law 13738
subst 13685 13681 13624 13737 13739
+ 13540 1
+ 17 13209
= 13741 13742
spec 5409 1286 5410
spec 13743 13615 13744
subst 13620 13682 13625 13740 13745
subst 13620 13625 13538 13680 13746
* 51 13195
* 13607 13195
+ 13748 13749
* 51 13540
* 13610 13540
+ 13751 13752
= 13753 1
+ 13195 13749
+ 13540 13752
= 13756 13741
= 13752 1
+ 13135 13138
+ 13494 13759
+ 13156 13159
+ 13496 13761
= 13762 1
+ 10215 13759
+ 64 13764
+ 7116 13761
+ 1316 13766
= 13767 13171
+ 7116 13178
+ 13156 13185
= 13769 13770
+ 13251 1
+ 5 13772
= 13254 13773
all 13774
spec 34 10215 1977
spec 13775 13135 13776
spec 13771 13138 13777
refl 13765
law 13779
subst 13768 13764 13614 13778 13780
spec 13499 13759 13500
subst 13763 13765 13615 13781 13782
* 5632 13195
+ 13504 13784
* 5 13540
* 1318 13540
+ 13786 13787
= 13788 1
+ 13494 13784
+ 13496 13787
= 13791 13497
= 13787 1
* 5632 5
* 5632 1286
+ 13794 13795
* 1318 17
* 1318 5652
+ 13797 13798
= 13799 1
+ 13135 13795
+ 13156 13798
= 13802 13178
= 13798 1
* 127 1286
* 1 13805
* 142 5652
* 5 13807
= 13808 59
= 13807 1
* 289 127
* 448 142
= 13812 7137
refl 13811
law 13814
subst 13813 289 1286 10224 13815
= 1 13812
* 142 496
= 10203 13818
spec 7150 17 7151
spec 13819 127 13820
subst 13817 13811 13805 13821 13815
subst 13810 13811 13373 13816 13822
subst 13810 13373 13137 13378 13823
refl 13806
law 13825
subst 13809 13805 13137 13824 13826
spec 10231 1286 10232
subst 13804 13806 13138 13827 13828
refl 13801
law 13830
subst 13803 13795 13138 13829 13831
+ 1 13798
= 13799 13833
= 13797 1
* 1 163
* 5 161
= 13837 59
refl 13836
law 13839
subst 13838 163 1323 7140 13840
spec 10231 5 10232
subst 13835 13836 13135 13841 13842
refl 13796
law 13844
subst 13834 13794 13135 13843 13845
subst 13800 13801 13759 13832 13846
* 1318 25
+ 13797 10229
= 13848 13849
* 1276 8
* 1276 5
* 1276 1
+ 13852 13853
= 13851 13854
all 13855
spec 74 5632 1977
spec 13856 5 13857
spec 13850 1286 13858
subst 13793 13796 13759 13847 13859
refl 13790
law 13861
subst 13792 13784 13759 13860 13862
+ 1 13787
= 13788 13864
refl 13785
law 13866
subst 13865 13504 13494 13509 13867
subst 13789 13790 13760 13863 13868
* 13610 1
+ 59 10229
= 13870 13871
spec 79 5632 12622
spec 13872 13195 13873
subst 13758 13785 13760 13869 13874
subst 13758 13760 13615 13783 13875
refl 13755
law 13877
subst 13757 13749 13615 13876 13878
+ 1 13752
= 13753 13880
= 13751 1
* 51 1286
+ 12991 13883
* 51 5652
+ 12100 13885
= 13886 1
+ 5 13883
+ 17 13885
= 13889 25
spec 56 1286 1977
refl 13888
law 13892
subst 13890 13883 1286 13891 13893
+ 1 13885
= 13886 13895
spec 56 5 1977
refl 13884
law 13898
subst 13896 12991 5 13897 13899
subst 13887 13888 13195 13894 13900
* 51 25
+ 12100 55
= 13902 13903
* 51 8
+ 12991 55
= 13905 13906
all 13907
spec 74 51 1977
spec 13908 5 13909
spec 13904 1286 13910
subst 13882 13884 13195 13901 13911
refl 13750
law 13913
subst 13881 13748 13195 13912 13914
subst 13754 13755 13616 13879 13915
* 13611 1
+ 55 13870
= 13917 13918
spec 12706 13607 12707
spec 13919 13195 13920
subst 13613 13750 13616 13916 13921
subst 13613 13616 13538 13747 13922
* 13608 720
* 13611 449
= 13925 13917
refl 13924
law 13927
subst 13926 720 13195 13516 13928
* 1 449
= 13132 13930
= 910 1
+ 13607 51
+ 13610 51
= 13934 1
+ 51 5632
+ 1 13936
+ 5 249
= 13938 5456
spec 34 1 1977
spec 33 51 13940
spec 13939 5632 13941
+ 5632 51
+ 1 13943
+ 1318 51
+ 5 13945
= 13946 8
+ 1318 1
+ 1 1318
= 13948 13949
spec 15 5632 1977
spec 13950 51 13951
refl 13944
law 13953
subst 13947 13943 13936 13952 13954
+ 13610 1
+ 5 13948
= 13956 13957
spec 22 5632 12494
spec 13958 51 13959
subst 13935 13944 13937 13955 13960
subst 13935 13937 13608 13942 13961
s 13607
= 1 13934
+ 13607 0
s 13965
+ 13610 0
s 13967
= 13968 208
add0 13607
law 13970
refl 13966
law 13972
subst 13969 13965 13607 13971 13973
addS 13607 0
law 13975
subst 13935 13966 13963 13974 13976
refl 13933
law 13978
subst 13964 13933 13963 13977 13979
= 910 208
= 427 1
* 5381 1
* 5442 5
= 13984 1
+ 55 496
+ 12991 458
= 13987 1
+ 1 496
+ 5 458
= 13990 8
refl 13989
law 13992
subst 13991 496 5632 9525 13993
+ 1 458
= 13987 13995
refl 13986
law 13997
subst 13996 55 1 13067 13998
subst 13988 13989 13607 13994 13999
* 5442 1
+ 55 1115
= 14001 14002
spec 12706 127 12707
spec 14003 1 14004
subst 13985 13986 13607 14000 14005
= 427 64
refl 579
law 14008
subst 14007 442 5381 5483 14009
subst 13982 13983 13607 14006 14010
refl 719
law 14012
subst 13981 579 13607 14011 14013
subst 13932 13963 13933 13980 14014
subst 13932 13933 13608 13962 14015
refl 721
law 14017
subst 13931 719 13608 14016 14018
subst 13606 13924 13609 13929 14019
subst 13606 13609 13538 13923 14020
refl 722
law 14022
subst 13605 721 13538 14021 14023
subst 13134 13539 13144 13604 14024
subst 13134 13144 726 13534 14025
gen 14026
gen 14027
gen 14028
gen 14029
mp 731 13131 14030
intro 14031
imp 272 11931
all 14033
imp 14034 89
all 14035
imp 14036 89
imp 219 14037
all 14038
spec 14038 1 1977
mp 107 14040 6518
intro 14041
imp 578 11931
all 14043
imp 14044 89
all 14045
imp 14046 89
imp 347 14047
imp 14038 14048
all 14049
= 7 0
imp 14051 89
all 14052
imp 14053 89
imp 14054 709
all 14055
imp 14056 89
all 14057
imp 14058 89
imp 112 14059
ind 14038
* 6 127
s 14062
* 14063 1
* 594 0
s 14065
= 14064 14066
imp 14067 89
all 14068
imp 14069 89
imp 14054 14070
all 14071
spec 14057 0 1977
spec 196 1 1977
imp 112 201
imp 10887 14075
spec 7371 0 7372
spec 14076 1 14077
mp 14054 14078 1977
mp 112 14079 8205
mp 195 14074 14080
intro 14081
dne 14082
intro 14083
gen 14084
mp 14072 14073 14085
intro 14086
intro 14087
mp 14060 14061 14088
spec 11488 5 11489
mp 117 14090 11491
mp 347 14091 1977
mp 219 1977 14092
* 10994 17
s 14094
= 11941 14095
imp 14096 89
all 14097
imp 14098 89
imp 7356 14099
all 14100
imp 14101 89
all 14102
imp 14103 89
* 663 5
= 14105 12142
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
* 784 5
= 14112 12153
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 288 14119
imp 3967 14120
imp 10992 14121
imp 5885 14122
imp 10554 5850
imp 253 14124
all 14125
* 929 5
s 12178
= 14127 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 347 14135
imp 7343 14136
imp 14126 14137
imp 7450 14138
all 14139
imp 651 6141
imp 253 14141
all 14142
* 10347 5
* 1633 1
s 14145
= 14144 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 347 14153
imp 316 14154
imp 14143 14155
imp 7487 14156
all 14157
all 14158
spec 679 127 1977
spec 14159 17 14160
spec 14140 17 14161
spec 14123 5 14162
mp 647 14163 1977
mp 658 14164 1977
mp 5651 14165 5684
mp 2607 14166 1977
* 12274 17
s 14168
= 12302 14169
imp 14170 89
all 14171
imp 14172 89
imp 10117 14173
all 14174
imp 14175 89
all 14176
imp 14177 89
= 7 2453
imp 14179 89
all 14180
imp 14181 89
* 11268 1
* 11299 17
s 14184
= 14183 14185
imp 14186 89
all 14187
imp 14188 89
imp 14182 14189
all 14190
imp 14191 89
all 14192
imp 14193 89
* 142 14169
+ 14195 17
* 12274 14196
s 14197
= 12302 14198
imp 14199 89
all 14200
imp 14201 89
imp 10117 14202
all 14203
* 17 12142
+ 14205 1
spec 14192 14206 1977
* 10347 1
= 14208 5
imp 14209 89
all 14210
imp 14211 89
s 12376
* 11990 14213
* 127 14213
+ 14215 5
* 10994 14216
s 14217
= 1 14198
* 12274 1
s 14220
* 142 14221
+ 14222 1
* 12274 14223
s 14224
* 12276 14221
= 14225 14226
* 11299 1
s 14228
* 5 14229
+ 14230 1
* 11299 14231
s 14232
* 11299 5
s 14234
* 14235 14229
= 14233 14236
all 14237
spec 690 10994 1977
spec 14238 127 14239
spec 14227 5 14240
refl 14218
law 14242
subst 14219 14218 14214 14241 14243
imp 5121 89
* 12276 14169
= 12302 14246
imp 14247 89
all 14248
imp 14249 89
* 11299 421
s 14251
= 14208 14252
imp 14253 89
all 14254
imp 14255 89
* 14252 5
= 14208 14257
imp 14258 89
all 14259
imp 14260 89
imp 14256 14261
= 12226 17
imp 14263 89
all 14264
imp 14265 89
= 12226 69
imp 14267 89
all 14268
imp 14269 89
imp 14266 14270
all 14271
* 208 782
s 14273
spec 552 14274 1977
spec 14272 11990 14275
spec 14262 14213 14276
= 14183 14252
imp 14278 89
all 14279
imp 14280 89
imp 7804 14281
spec 14282 1 1977
spec 225 1 1977
spec 224 142 14284
spec 554 142 7357
mp 10117 14286 1977
mp 3863 14285 14287
mp 14245 14288 1977
mp 457 14283 14289
mp 12306 14277 14290
mp 14250 1977 14291
intro 14292
* 11299 127
s 14294
* 14252 14295
= 14183 14296
imp 14297 89
all 14298
imp 14299 89
subst 1684 1 142 1977 5310
* 2453 934
s 14302
* 14303 1
= 14304 5
imp 14305 89
all 14306
imp 14307 89
* 14213 11990
= 1 14246
* 12276 1
* 1 12276
= 14311 14312
spec 66 11990 1977
spec 14313 14213 14314
refl 14214
law 14316
subst 14310 14214 14309 14315 14317
* 422 789
s 14319
* 14320 1
= 14321 14169
imp 14322 89
all 14323
imp 14324 89
= 14304 14295
imp 14326 89
all 14327
imp 14328 89
* 14295 5
= 14304 14330
imp 14331 89
all 14332
imp 14333 89
imp 14329 14334
* 2455 1505
s 14336
* 14337 1
= 14338 17
imp 14339 89
all 14340
imp 14341 89
= 14338 69
imp 14343 89
all 14344
imp 14345 89
imp 14342 14346
all 14347
* 351 782
s 14349
spec 552 14350 1977
spec 14348 14213 14351
spec 14335 11990 14352
* 14350 17
= 14354 14213
spec 14323 17 1977
mp 14355 14356 1977
intro 14357
mp 14325 14353 14358
subst 14308 14309 14214 14318 14359
subst 14300 142 1 14301 14360
mp 14250 1977 14361
intro 14362
mp 14245 14293 14363
intro 14364
dne 14365
subst 14212 14214 14218 14244 14366
intro 14367
gen 14368
mp 14204 14207 14369
intro 14370
mp 14194 1977 14371
intro 14372
gen 14373
mp 14108 1977 14374
intro 14375
dne 14376
mp 14178 1977 14377
intro 14378
gen 14379
mp 14111 14167 14380
intro 14381
dne 14382
mp 14104 1977 14383
intro 14384
gen 14385
mp 14036 14093 14386
intro 14387
dne 14388
intro 14389
intro 14390
gen 14391
mp 14050 14089 14392
mp 14039 14042 14393
intro 14394
intro 14395
gen 14396
gen 14397
mp 718 14032 14398
intro 14399
* 17 1367
+ 14401 5
* 127 14402
s 14403
= 14404 1
* 17 17
* 5 14406
* 1 14407
+ 5630 1316
+ 14408 14409
+ 51 14410
* 1477 1367
= 1 14412
= 14412 1
+ 51 1316
+ 51 5630
* 14415 14416
+ 51 1286
+ 51 1323
* 14418 14419
= 14420 1
+ 14408 1316
+ 14416 14422
* 5 13137
+ 14424 1286
+ 14419 14425
= 14426 1
+ 5630 14422
+ 51 14428
+ 1323 14425
+ 51 14430
= 14431 249
+ 14424 1
+ 1323 14433
+ 1323 1
+ 14424 14435
= 14434 14436
+ 1281 8
+ 1281 1
+ 5 14439
= 14438 14440
all 14441
spec 34 5630 1977
spec 14442 14408 14443
spec 14437 1316 14444
refl 14429
law 14446
subst 14432 14428 14410 14445 14447
+ 14419 1
+ 51 14435
= 14449 14450
spec 5458 5630 5459
spec 14451 14422 14452
subst 14427 14429 14411 14448 14453
* 51 14416
* 1316 14416
+ 14455 14456
* 51 14419
* 1286 14419
+ 14458 14459
= 14460 1
+ 14416 14456
+ 14419 14459
= 14463 14449
= 14459 1
+ 1316 14408
+ 1286 1
+ 1 1286
= 14467 14468
spec 15 1316 1977
spec 14469 14408 14470
* 1316 5630
+ 13436 14472
* 1286 51
* 1286 1323
+ 14474 14475
= 14476 1
+ 1316 14472
+ 1286 14475
= 14479 14467
= 14475 1
* 1 14406
* 5 14482
* 5 13136
* 17 14484
= 14485 1
* 64 14406
spec 13444 14406 13445
* 59 14406
* 69 13136
* 1 13136
= 14490 14491
= 70 5630
spec 66 5 1977
spec 14493 1 14494
refl 14489
law 14496
subst 14492 59 64 14495 14497
= 1 14490
spec 7131 1 7132
spec 84 14406 14500
subst 14499 14489 14483 14501 14497
subst 14486 14489 14487 14498 14502
subst 14486 14487 14408 14488 14503
* 17 5630
* 5 14505
* 127 1323
* 17 14507
= 14508 70
= 14507 1
* 5630 17
spec 8783 17 8784
* 70 17
* 163 127
= 14514 5632
refl 14513
law 14516
subst 14515 70 5630 5635 14517
= 1 14514
spec 7130 17 8796
subst 14519 14513 14505 14520 14517
subst 14510 14513 14511 14518 14521
subst 14510 14511 14482 14512 14522
refl 14506
law 14524
subst 14509 14505 14482 14523 14525
spec 8859 5630 8860
subst 14481 14506 14483 14526 14527
subst 14481 14483 14408 14504 14528
refl 14478
law 14530
subst 14480 14472 14408 14529 14531
+ 1 14475
= 14476 14533
spec 53 1316 1977
refl 14473
law 14536
subst 14534 13436 1316 14535 14537
subst 14477 14478 14466 14532 14538
* 1286 249
+ 14474 6683
= 14540 14541
* 5652 8
+ 7118 10269
= 14543 14544
all 14545
spec 74 1316 1977
spec 14546 51 14547
spec 14542 5630 14548
subst 14465 14473 14466 14539 14549
subst 14465 14466 14422 14471 14550
refl 14462
law 14552
subst 14464 14456 14422 14551 14553
+ 1 14459
= 14460 14555
= 14458 1
* 51 5630
+ 402 14558
* 51 1323
+ 402 14560
= 14561 1
+ 51 14558
+ 51 14560
= 14564 249
spec 56 5630 1977
refl 14563
law 14567
subst 14565 14558 5630 14566 14568
+ 1 14560
= 14561 14570
spec 56 51 1977
refl 14559
law 14573
subst 14571 402 51 14572 14574
subst 14562 14563 14416 14569 14575
* 51 249
+ 402 55
= 14577 14578
spec 13908 51 13909
spec 14579 5630 14580
subst 14557 14559 14416 14576 14581
refl 14457
law 14583
subst 14556 14455 14416 14582 14584
subst 14461 14462 14423 14554 14585
* 14418 1
+ 55 6683
= 14587 14588
spec 12706 1316 12707
spec 14589 14416 14590
subst 14421 14457 14423 14586 14591
subst 14421 14423 14411 14454 14592
* 14415 681
* 14418 1367
= 14595 14587
= 1367 1
+ 5630 51
+ 1 1323
= 14435 14599
spec 15 5630 1977
spec 14600 51 14601
s 5630
+ 1323 51
= 1 14604
= 14604 1
+ 5630 0
s 14607
+ 1323 0
s 14609
= 14610 208
add0 5630
law 14612
refl 14608
law 14614
subst 14611 14607 5630 14613 14615
addS 5630 0
law 14617
subst 14606 14608 14603 14616 14618
refl 14598
law 14620
subst 14605 14598 14603 14619 14621
= 1367 208
refl 681
law 14624
subst 14623 70 5630 5635 14625
subst 14597 14603 14598 14622 14626
subst 14597 14598 14416 14602 14627
refl 14594
law 14629
subst 14596 681 14416 14628 14630
* 1 1367
= 14412 14632
= 1477 1
+ 1316 51
spec 14469 51 14470
s 1316
+ 1286 51
= 1 14638
= 14638 1
+ 1316 0
s 14641
+ 1286 0
s 14643
= 14644 208
add0 1316
law 14646
refl 14642
law 14648
subst 14645 14641 1316 14647 14649
addS 1316 0
law 14651
subst 14640 14642 14637 14650 14652
refl 14635
law 14654
subst 14639 14635 14637 14653 14655
= 1477 208
refl 686
law 14658
subst 14657 69 1316 5644 14659
subst 14634 14637 14635 14656 14660
subst 14634 14635 14415 14636 14661
refl 687
law 14663
subst 14633 686 14415 14662 14664
subst 14414 14594 14417 14631 14665
subst 14414 14417 14411 14593 14666
subst 14413 687 14411 14667 14664
+ 14410 51
+ 1323 1286
+ 14424 14670
+ 14671 51
= 14672 1
+ 51 14409
+ 14408 14674
+ 14424 249
+ 51 14433
= 14676 14677
* 17 13158
+ 14679 8
+ 14679 1
+ 5 14681
= 14680 14682
all 14683
spec 34 14408 1977
spec 14684 51 14685
spec 14678 14409 14686
+ 14409 51
+ 14408 14688
+ 14670 51
+ 14424 14690
= 14691 14433
= 14690 1
+ 5630 14415
+ 1323 249
= 14695 14450
spec 14442 51 14443
spec 14696 1316 14697
+ 5630 14635
+ 1323 14638
= 14700 14435
refl 14699
law 14702
subst 14701 14635 14415 14636 14703
+ 14670 1
+ 1323 14467
= 14705 14706
+ 1281 5
+ 14708 1
= 14709 14438
all 14710
spec 23 5630 1977
spec 14711 1316 14712
spec 14707 51 14713
subst 14693 14699 14694 14704 14714
subst 14693 14694 14674 14698 14715
refl 14689
law 14717
subst 14692 14688 14674 14716 14718
+ 14671 1
+ 14424 14705
= 14720 14721
+ 14679 5
+ 14723 1
= 14724 14680
all 14725
spec 23 14408 1977
spec 14726 14409 14727
spec 14722 51 14728
subst 14673 14689 14675 14719 14729
subst 14673 14675 14411 14687 14730
s 14410
= 1 14672
+ 14410 0
s 14734
+ 14671 0
s 14736
= 14737 208
add0 14410
law 14739
refl 14735
law 14741
subst 14738 14734 14410 14740 14742
addS 14410 0
law 14744
subst 14673 14735 14732 14743 14745
refl 14669
law 14747
subst 14733 14669 14732 14746 14748
= 14404 208
= 14403 1
* 1 1316
+ 14752 5
+ 1 14753
* 17 14754
* 5 1286
+ 14756 17
+ 5 14757
* 127 14758
= 14759 1
* 17 14753
+ 70 14761
* 127 14757
+ 163 14763
= 14764 1
+ 5630 14761
+ 1323 14763
= 14767 14435
= 14763 1
* 17 14752
+ 14770 69
* 127 14756
+ 14772 289
= 14773 1
+ 14408 69
+ 14424 289
= 14776 14433
refl 14775
law 14778
subst 14777 69 1316 5644 14779
+ 1 289
= 14773 14781
= 14772 1
* 17 1316
* 1 14784
* 5 13805
= 14786 59
= 13805 1
* 1316 17
spec 8859 17 8860
* 69 17
= 13811 5632
refl 14791
law 14793
subst 14792 69 1316 5644 14794
= 1 13811
spec 8870 17 8871
subst 14796 14791 14784 14797 14794
subst 14788 14791 14789 14795 14798
subst 14788 14789 14407 14790 14799
refl 14785
law 14801
subst 14787 14784 14407 14800 14802
* 5630 1316
spec 8783 1316 8784
* 70 1316
* 163 1286
= 14807 10215
refl 14806
law 14809
subst 14808 70 5630 5635 14810
= 1 14807
spec 7130 1316 8796
subst 14812 14806 14770 14813 14810
subst 14783 14806 14804 14811 14814
subst 14783 14804 14785 14805 14815
subst 14783 14785 14408 14803 14816
refl 14771
law 14818
subst 14782 14770 14408 14817 14819
subst 14774 14775 14422 14780 14820
+ 14756 1
* 127 14822
+ 14772 496
= 14823 14824
spec 13351 14752 13352
spec 14825 5 14826
subst 14769 14771 14422 14821 14827
refl 14766
law 14829
subst 14768 14761 14422 14828 14830
+ 1 14763
= 14764 14832
refl 14762
law 14834
subst 14833 70 5630 5635 14835
subst 14765 14766 14428 14831 14836
spec 13351 1 13352
spec 12558 14753 14838
subst 14760 14762 14428 14837 14839
subst 14760 14428 14410 14445 14840
= 14403 496
= 14402 1
+ 14753 1
+ 14757 5
= 14845 1
+ 14752 13
+ 14756 8
+ 5 14822
= 14848 14849
* 17 5652
+ 14851 8
+ 14851 1
+ 5 14853
= 14852 14854
all 14855
spec 34 14752 1977
spec 14856 1 14857
spec 14850 5 14858
+ 14752 8
+ 14756 18
= 14861 14822
refl 14860
law 14863
subst 14862 8 13 9575 14864
+ 14757 1
+ 14756 25
= 14866 14867
+ 14851 5
+ 14869 1
= 14870 14852
all 14871
spec 23 14752 1977
spec 14872 5 14873
spec 14868 1 14874
subst 14846 14860 14847 14865 14875
subst 14846 14847 14754 14859 14876
= 14402 13
= 14401 1
* 5 14416
* 17 14419
= 14881 1
+ 5 14752
spec 5528 14752 5529
* 5 5630
+ 6593 14885
* 17 1323
+ 6578 14887
= 14888 1
+ 5 14885
+ 17 14887
= 14891 25
= 14887 1
* 64 17
spec 13444 17 13445
* 59 17
* 69 127
= 14897 5632
refl 14896
law 14899
subst 14898 59 64 14495 14900
= 1 14897
spec 84 17 14500
subst 14902 14896 14885 14903 14900
subst 14893 14896 14894 14901 14904
subst 14893 14894 14752 14895 14905
refl 14890
law 14907
subst 14892 14885 14752 14906 14908
+ 1 14887
= 14888 14910
refl 14886
law 14912
subst 14911 6593 5 12568 14913
subst 14889 14890 14883 14909 14914
spec 12575 5630 12576
subst 14882 14886 14883 14915 14916
subst 14882 14883 14753 14884 14917
= 14401 70
refl 682
law 14920
subst 14919 681 14416 14628 14921
subst 14879 14880 14753 14918 14922
refl 683
law 14924
subst 14878 682 14753 14923 14925
subst 14843 14844 14754 14877 14926
refl 684
law 14928
subst 14842 683 14754 14927 14929
subst 14751 14755 14410 14841 14930
refl 685
law 14932
subst 14750 684 14410 14931 14933
subst 14405 14732 14669 14749 14934
subst 14405 14669 14411 14731 14935
subst 14405 14411 687 14668 14936
gen 14937
gen 14938
gen 14939
mp 691 14400 14940
intro 14941
* 1731 5
* 14350 1
s 14944
= 14943 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
= 58 421
imp 14953 89
all 14954
spec 10991 208 1977
spec 536 1 1977
mp 536 14956 14957
spec 7364 127 7373
+ 208 5
= 14960 17
spec 270 5 1977
+ 6 17
= 14963 1
+ 51 13
+ 183 5
= 1 14966
= 14966 1
+ 5512 5
= 14969 1
+ 51 18
= 14971 249
refl 5456
law 14973
subst 14972 8 13 9575 14974
+ 5512 1
= 14976 5384
spec 5458 5 5459
spec 14977 1 14978
subst 14970 5456 14965 14975 14979
= 14966 13
refl 7
law 14982
subst 14981 6 5454 5550 14983
subst 14968 5455 14965 14980 14984
subst 14967 7 14965 14985 14983
+ 249 5
spec 5458 1 5459
spec 5457 5 14988
= 14963 42
= 6 1
+ 1 51
spec 15 1 1977
spec 14 51 14993
= 1 5527
= 5527 1
+ 1 0
s 14997
= 5535 208
add0 1
law 15000
refl 14998
law 15002
subst 14999 14997 1 15001 15003
addS 1 0
law 15005
subst 14996 14998 208 15004 15006
refl 14992
law 15008
subst 14995 14992 208 15007 15009
subst 14991 14992 249 14994 15010
refl 14960
law 15012
subst 14990 208 249 15011 15013
subst 14964 14987 14965 14989 15014
subst 14964 14965 7 14986 15015
subst 14964 7 17 1977 15016
mp 14961 14962 15017
intro 15018
mp 272 14959 15019
mp 6482 15020 1977
mp 288 14958 15021
* 2332 5
s 14321
= 15023 15024
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
* 1731 1
* 1730 1730
* 1730 15033
s 15034
= 15032 15035
imp 15036 89
all 15037
= 249 1730
imp 15039 89
all 15040
imp 15041 89
spec 635 659 1977
= 249 427
imp 15044 89
all 15045
imp 15046 89
imp 253 15047
imp 12089 15048
spec 544 183 1977
spec 15049 421 15050
mp 12085 15051 12121
mp 7450 15052 1977
mp 15042 15043 15053
* 2371 5
s 14304
= 15055 15056
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
* 351 17
* 351 2331
* 15064 15065
+ 15066 5
* 2332 15067
= 15068 15024
imp 15069 89
all 15070
imp 15071 89
* 442 1730
* 10102 15073
+ 15074 1
spec 15061 15075 1977
* 1731 15075
* 14350 15074
s 15078
= 15077 15079
spec 15070 15074 1977
= 15068 1
* 1731 15074
+ 15083 15032
* 2332 15066
+ 15085 15023
= 15086 1
+ 15083 15035
* 2331 2331
* 2331 15089
s 15090
+ 15085 15091
= 15092 1
* 783 15074
s 15094
+ 15083 15095
* 2170 15066
s 15097
+ 15085 15098
= 15099 1
+ 1731 783
* 15101 15074
s 15102
+ 2332 2170
* 15104 15066
s 15105
* 1 15066
s 15107
= 15106 15108
= 1 14320
= 14320 1
+ 442 183
* 15112 782
s 15113
+ 351 442
* 15115 789
s 15116
= 15117 1
+ 1730 783
s 15119
= 1 15104
+ 2332 1
+ 2331 1
s 15123
= 15122 15124
spec 11 1730 1977
spec 15125 783 15126
refl 15101
law 15128
subst 15121 15101 15120 15127 15129
= 15117 208
* 15115 1
+ 430 579
= 15132 15133
+ 422 5
* 15135 1
+ 11713 59
= 15136 15137
all 15138
spec 80 442 1977
spec 15139 183 15140
spec 15134 782 15141
refl 15114
law 15143
subst 15131 15113 15119 15142 15144
subst 15118 15120 15101 15130 15145
s 8726
= 14320 15147
+ 442 17
s 15149
= 1 15115
addS 442 17
law 15152
refl 15112
law 15154
subst 15151 15112 15150 15153 15155
= 422 208
+ 351 127
= 1 15158
refl 15149
law 15160
subst 15159 15149 142 1977 15161
refl 351
law 15163
subst 15157 142 15149 15162 15164
subst 12713 15150 15112 15156 15165
refl 14350
law 15167
subst 15148 351 15112 15166 15168
subst 15111 15114 15101 15146 15169
subst 15110 14350 15101 15170 15168
refl 15103
law 15172
subst 15109 15101 14350 15171 15173
+ 15083 15094
s 15175
+ 15085 15097
s 15177
= 15178 208
= 1 15105
* 15104 1
* 2332 1
* 2170 1
+ 15182 15183
= 15181 15184
+ 2371 5
* 15186 1
* 2371 1
+ 15188 59
= 15187 15189
all 15190
spec 80 1731 1977
spec 15191 783 15192
spec 15185 15074 15193
refl 15102
law 15195
subst 15180 15102 15175 15194 15196
refl 15176
law 15198
subst 15179 15175 15102 15197 15199
addS 15083 15094
law 15201
subst 15100 15176 15103 15200 15202
subst 15100 15103 15079 15174 15203
+ 15085 208
= 15092 15205
= 1 15097
= 15097 1
* 183 10102
* 782 15073
* 15209 15210
* 789 15065
* 1 15212
= 15213 15090
* 442 15064
= 1 15215
= 15215 1
* 183 5
* 442 15218
* 442 17
* 351 15220
= 15221 430
refl 15219
law 15223
subst 15222 15218 782 1977 15224
+ 14756 1323
+ 1316 15226
+ 5 15227
= 1 15221
= 15221 1
+ 5 1316
* 5381 15231
* 5442 13139
= 15233 1
+ 15231 15226
+ 13139 1
+ 17 14467
= 15236 15237
spec 5409 1316 5410
spec 15238 15226 15239
* 51 15231
* 127 15231
+ 15241 15242
* 51 13139
* 142 13139
+ 15244 15245
= 15246 1
+ 15231 15242
+ 13139 15245
= 15249 15236
= 15245 1
+ 1323 14756
+ 1 1281
= 14439 15253
spec 15 1323 1977
spec 15254 14756 15255
* 127 1316
+ 163 15257
* 142 1286
+ 161 15259
= 15260 1
+ 1323 15257
+ 1281 15259
= 15263 14439
= 15259 1
* 5 289
* 17 448
= 15267 70
refl 15266
law 15269
subst 15268 289 1286 10224 15270
* 1323 17
spec 7127 17 7133
* 163 17
* 161 127
= 15275 5632
refl 15274
law 15277
subst 15276 163 1323 7140 15278
= 1 15275
spec 7146 17 7152
subst 15280 15274 15257 15281 15278
subst 15265 15274 15272 15279 15282
subst 15265 15272 15266 15273 15283
subst 15265 15266 14756 15271 15284
refl 15262
law 15286
subst 15264 15257 14756 15285 15287
+ 1 15259
= 15260 15289
refl 15258
law 15291
subst 15290 163 1323 7140 15292
subst 15261 15262 15252 15288 15293
* 142 25
+ 161 1115
= 15295 15296
* 421 8
+ 1081 1083
= 15298 15299
all 15300
spec 74 127 1977
spec 15301 5 15302
spec 15297 1316 15303
subst 15251 15258 15252 15294 15304
subst 15251 15252 15226 15256 15305
refl 15248
law 15307
subst 15250 15242 15226 15306 15308
+ 1 15245
= 15246 15310
= 15244 1
* 51 1316
+ 12991 15313
+ 12100 13883
= 15315 1
+ 5 15313
+ 17 13883
= 15318 25
spec 56 1316 1977
refl 15317
law 15321
subst 15319 15313 1316 15320 15322
+ 1 13883
= 15315 15324
refl 15314
law 15326
subst 15325 12991 5 13897 15327
subst 15316 15317 15231 15323 15328
spec 13904 1316 13910
subst 15312 15314 15231 15329 15330
refl 15243
law 15332
subst 15311 15241 15231 15331 15333
subst 15247 15248 15235 15309 15334
spec 14003 15231 14004
subst 15234 15243 15235 15335 15336
subst 15234 15235 15228 15240 15337
* 5381 15218
* 5442 15220
= 15340 14001
= 15220 1
* 5512 5
* 5381 17
= 15344 1
+ 12991 69
+ 12100 289
= 15347 1
+ 5 69
+ 17 289
= 15350 25
refl 15349
law 15352
subst 15351 69 1316 5644 15353
= 15347 14781
refl 15346
law 15356
subst 15355 12991 5 13897 15357
subst 15348 15349 15231 15354 15358
= 13983 13986
spec 12706 17 12707
spec 15360 5 15361
subst 15345 15346 15231 15359 15362
= 15220 5630
= 442 1
spec 9136 51 9137
= 1 5393
= 5393 1
= 5468 208
add0 17
law 15370
refl 5537
law 15372
subst 15369 5536 17 15371 15373
addS 17 0
law 15375
subst 15368 5537 183 15374 15376
refl 5531
law 15378
subst 15367 5531 183 15377 15379
subst 15365 5531 5512 15366 15380
refl 15218
law 15382
subst 15364 183 5512 15381 15383
subst 15342 15343 15231 15363 15384
refl 15339
law 15386
subst 15341 15218 15231 15385 15387
* 1 15220
= 15221 15389
subst 15390 442 5381 5483 15224
subst 15230 15339 15232 15388 15391
subst 15230 15232 15228 15338 15392
subst 15229 15219 15228 15393 15224
+ 5 1323
* 5512 15395
+ 17 1281
* 5381 15397
= 15398 1
+ 1316 14756
+ 15395 15400
+ 1286 14851
+ 15397 15402
= 15403 1
+ 1323 15400
+ 5 15405
+ 1281 15402
+ 17 15407
= 15408 25
= 15407 1
+ 1316 15252
+ 1281 14851
+ 1286 15412
= 15413 14467
refl 15411
law 15415
subst 15414 15252 15226 15256 15416
+ 1281 14467
+ 1286 14439
= 15418 15419
+ 6718 8
+ 6718 1
+ 5 15422
= 15421 15423
all 15424
spec 34 1323 1977
spec 15425 1316 15426
spec 15420 14756 15427
subst 15410 15411 15227 15417 15428
refl 15406
law 15430
subst 15409 15405 15227 15429 15431
+ 15397 1
+ 17 14439
= 15433 15434
spec 5409 1323 5410
spec 15435 15400 15436
subst 15404 15406 15228 15432 15437
* 51 15395
* 17 15395
+ 15439 15440
* 51 15397
* 127 15397
+ 15442 15443
= 15444 1
+ 15395 15440
+ 15397 15443
= 15447 15433
= 15443 1
+ 69 14887
* 127 1281
+ 289 15451
= 15452 1
+ 1316 14887
+ 1286 15451
= 15455 14467
= 15451 1
* 1316 127
spec 8859 127 8860
* 289 142
= 15460 7137
refl 14897
law 15462
subst 15461 69 1316 5644 15463
= 1 15460
spec 8870 127 8871
subst 15465 14897 14887 15466 15463
subst 15457 14897 15458 15464 15467
subst 15457 15458 14756 15459 15468
refl 15454
law 15470
subst 15456 14887 14756 15469 15471
+ 1 15451
= 15452 15473
refl 15450
law 15475
subst 15474 69 1316 5644 15476
subst 15453 15454 15400 15472 15477
* 127 25
+ 289 496
= 15479 15480
spec 13351 5 13352
spec 15481 1323 15482
subst 15449 15450 15400 15478 15483
refl 15446
law 15485
subst 15448 15440 15400 15484 15486
+ 1 15443
= 15444 15488
= 15442 1
+ 12991 14560
* 51 1281
+ 12100 15492
= 15493 1
+ 5 14560
+ 17 15492
= 15496 25
spec 56 1323 1977
refl 15495
law 15499
subst 15497 14560 1323 15498 15500
+ 1 15492
= 15493 15502
refl 15491
law 15504
subst 15503 12991 5 13897 15505
subst 15494 15495 15395 15501 15506
spec 13904 1323 13910
subst 15490 15491 15395 15507 15508
refl 15441
law 15510
subst 15489 15439 15395 15509 15511
subst 15445 15446 15401 15487 15512
spec 15360 15395 15361
subst 15399 15441 15401 15513 15514
subst 15399 15401 15228 15438 15515
* 5512 10102
* 5381 15064
= 15518 13983
= 15064 1
* 5381 5
* 5442 17
= 15522 1
+ 12991 163
+ 12100 161
= 15525 1
+ 5 163
+ 17 161
= 15528 25
refl 15527
law 15530
subst 15529 163 1323 7140 15531
+ 1 161
= 15525 15533
refl 15524
law 15535
subst 15534 12991 5 13897 15536
subst 15526 15527 15395 15532 15537
spec 14003 5 14004
subst 15523 15524 15395 15538 15539
= 15064 5630
refl 10102
law 15542
subst 15541 442 5381 5483 15543
subst 15520 15521 15395 15540 15544
refl 15517
law 15546
subst 15519 10102 15395 15545 15547
* 1 15064
= 15215 15549
refl 15209
law 15551
subst 15550 183 5512 15381 15552
subst 15217 15517 15396 15548 15553
subst 15217 15396 15228 15516 15554
subst 15217 15228 15219 15394 15555
subst 15217 15219 1730 15225 15556
subst 15216 15209 1730 15557 15552
* 2331 1
= 15559 15090
= 1 15212
= 15212 1
* 782 442
* 15563 1730
* 789 351
* 15565 2331
* 1 2331
= 15566 15567
spec 8727 442 8728
refl 15564
law 15570
subst 15568 15563 1730 15569 15571
= 1 15566
* 15565 1
* 789 430
= 15574 15575
spec 8754 442 8755
spec 15576 1730 15577
subst 15573 15564 15210 15578 15571
subst 15562 15564 15033 15572 15579
refl 15210
law 15581
subst 15561 15210 15033 15580 15582
refl 15034
law 15584
subst 15560 15033 15210 15583 15585
subst 15214 1730 15209 15558 15586
* 15064 1
* 2170 15588
* 15215 7492
= 15589 15590
* 12195 59
* 427 7628
= 15592 15593
all 15594
* 11710 59
* 10331 70
= 15596 15597
all 15598
all 15599
spec 642 183 1977
spec 15600 782 15601
spec 15595 10102 15602
spec 15591 15073 15603
subst 15208 15211 15034 15587 15604
refl 15094
law 15606
subst 15207 15094 15034 15605 15607
refl 15088
law 15609
subst 15206 15034 15094 15608 15610
subst 15093 15096 15079 15204 15611
+ 15085 1
= 15086 15613
refl 15084
law 15615
subst 15614 15032 15035 1977 15616
subst 15087 15088 15079 15612 15617
+ 15066 1
* 2332 15619
+ 15085 15182
= 15620 15621
* 2371 8
+ 15055 15188
= 15623 15624
all 15625
spec 74 1731 1977
spec 15626 15074 15627
spec 15622 1 15628
subst 15082 15084 15079 15618 15629
mp 15080 15081 15630
intro 15631
mp 15072 15076 15632
intro 15633
mp 15063 1977 15634
intro 15635
gen 15636
mp 15038 15054 15637
intro 15638
dne 15639
mp 15031 1977 15640
intro 15641
gen 15642
mp 14955 15022 15643
intro 15644
dne 15645
mp 14952 1977 15646
intro 15647
gen 15648
mp 346 1977 15649
intro 15650
dne 15651
intro 15652
intro 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
gen 15659
mp 680 14942 15660
intro 15661
* 448 69
= 15663 1
* 127 83
* 127 69
* 142 15666
= 15667 1
* 127 13443
* 161 163
= 1 15670
spec 7146 70 7152
refl 638
law 15673
subst 15671 638 15669 15672 15674
= 15667 1115
= 15666 1
* 17 163
= 1 15678
= 15678 1
= 15678 70
refl 13443
law 15682
subst 15681 70 5630 5635 15683
subst 15680 14885 14752 14906 15684
subst 15679 13443 14752 15685 15683
* 17 64
= 15257 1
* 1 69
= 15266 59
refl 15689
law 15691
subst 15690 69 1316 5644 15692
* 5630 5
spec 8783 5 8784
* 70 5
= 15274 5630
refl 15696
law 15698
subst 15697 70 5630 5635 15699
= 1 15274
spec 7130 5 8796
subst 15701 15696 15687 15702 15699
subst 15688 15696 15694 15700 15703
subst 15688 15694 15689 15695 15704
subst 15688 15689 14752 15693 15705
= 15666 496
refl 83
law 15708
subst 15707 59 64 14495 15709
subst 15677 15687 14752 15706 15710
subst 15677 14752 13443 15686 15711
refl 15665
law 15713
subst 15676 83 13443 15712 15714
subst 15668 15669 638 15675 15715
spec 13819 59 13820
subst 15664 15665 638 15716 15717
gen 15718
gen 15719
gen 15720
gen 15721
mp 643 15662 15722
intro 15723
* 17 14406
s 15725
= 10089 15726
imp 15727 89
all 15728
imp 15729 89
s 59
* 6 15731
= 15732 630
spec 15728 15731 1977
s 64
* 208 15735
* 1 1
* 1 15737
s 15738
= 15736 15739
s 6
* 6 5
s 15742
* 15741 15743
= 15744 1
+ 15737 15738
+ 15737 15746
+ 15737 15747
+ 1 15748
+ 1 15749
+ 1 15750
+ 51 15751
+ 51 15752
* 208 208
* 208 15754
s 15755
* 6 6
* 6 15757
s 15758
= 1 15759
= 15759 1
+ 15752 51
+ 628 629
+ 628 15763
+ 628 15764
+ 5 15765
+ 5 15766
+ 5 15767
+ 51 15768
+ 15769 51
= 15770 1
+ 15751 51
+ 51 15772
+ 15768 51
+ 51 15774
= 15775 249
= 15774 1
+ 51 15750
+ 1 15778
spec 13939 15750 13941
+ 15750 51
+ 1 15781
+ 15767 51
+ 5 15783
= 15784 8
= 15783 1
+ 51 15749
+ 1 15787
spec 13939 15749 13941
+ 15749 51
+ 1 15790
+ 15766 51
+ 5 15792
= 15793 8
= 15792 1
+ 51 15748
+ 1 15796
spec 13939 15748 13941
+ 15748 51
+ 1 15799
+ 15765 51
+ 5 15801
= 15802 8
= 15801 1
+ 51 15747
+ 15737 15805
+ 628 249
+ 628 1
+ 51 15808
= 15807 15809
+ 14406 8
+ 14406 1
+ 5 15812
= 15811 15813
all 15814
spec 34 15737 1977
spec 15815 51 15816
spec 15810 15747 15817
+ 15747 51
+ 15737 15819
+ 15764 51
+ 628 15821
= 15822 15808
= 15821 1
+ 51 15746
+ 15737 15825
spec 15810 15746 15817
+ 15746 51
+ 15737 15828
+ 15763 51
+ 628 15830
= 15831 15808
= 15830 1
+ 51 15738
+ 15737 15834
spec 15810 15738 15817
+ 15738 51
+ 15737 15837
+ 629 51
+ 628 15839
= 15840 15808
+ 629 1
+ 1 629
= 15842 15843
spec 15 15738 1977
spec 15844 51 15845
refl 15838
law 15847
subst 15841 15837 15834 15846 15848
+ 15763 1
+ 628 15842
= 15850 15851
+ 14406 5
+ 15853 1
= 15854 15811
all 15855
spec 23 15737 1977
spec 15856 15738 15857
spec 15852 51 15858
subst 15833 15838 15835 15849 15859
subst 15833 15835 15825 15836 15860
refl 15829
law 15862
subst 15832 15828 15825 15861 15863
+ 15764 1
+ 628 15850
= 15865 15866
spec 15856 15746 15857
spec 15867 51 15868
subst 15824 15829 15826 15864 15869
subst 15824 15826 15805 15827 15870
refl 15820
law 15872
subst 15823 15819 15805 15871 15873
+ 15765 1
+ 628 15865
= 15875 15876
spec 15856 15747 15857
spec 15877 51 15878
subst 15804 15820 15806 15874 15879
subst 15804 15806 15796 15818 15880
refl 15800
law 15882
subst 15803 15799 15796 15881 15883
+ 15766 1
+ 5 15875
= 15885 15886
spec 22 15748 12494
spec 15887 51 15888
subst 15795 15800 15797 15884 15889
subst 15795 15797 15787 15798 15890
refl 15791
law 15892
subst 15794 15790 15787 15891 15893
+ 15767 1
+ 5 15885
= 15895 15896
spec 22 15749 12494
spec 15897 51 15898
subst 15786 15791 15788 15894 15899
subst 15786 15788 15778 15789 15900
refl 15782
law 15902
subst 15785 15781 15778 15901 15903
+ 15768 1
+ 5 15895
= 15905 15906
spec 22 15750 12494
spec 15907 51 15908
subst 15777 15782 15779 15904 15909
subst 15777 15779 15752 15780 15910
refl 15773
law 15912
subst 15776 15772 15752 15911 15913
+ 15769 1
+ 51 15905
= 15915 15916
spec 5458 15751 5459
spec 15917 51 15918
subst 15771 15773 15753 15914 15919
s 15752
= 1 15770
+ 15752 0
s 15923
+ 15769 0
s 15925
= 15926 208
add0 15752
law 15928
refl 15924
law 15930
subst 15927 15923 15752 15929 15931
addS 15752 0
law 15933
subst 15771 15924 15921 15932 15934
refl 15762
law 15936
subst 15922 15762 15921 15935 15937
= 15759 208
= 15758 1
+ 1 15737
+ 1 15941
+ 51 15942
* 249 15943
+ 5 628
+ 5 15945
+ 51 15946
* 5454 15947
= 15948 1
+ 1 15747
+ 15943 15950
+ 5 15764
+ 15947 15952
= 15953 1
+ 15942 15950
+ 51 15955
+ 15946 15952
+ 51 15957
= 15958 249
= 15957 1
+ 15941 15950
+ 1 15961
+ 15945 15952
+ 5 15963
= 15964 8
= 15963 1
+ 15737 15950
+ 1 15967
+ 628 15952
+ 5 15969
= 15970 8
+ 628 8
+ 5 15808
= 15972 15973
spec 15815 1 15816
spec 15974 15747 15975
refl 15968
law 15977
subst 15971 15967 15749 15976 15978
+ 15945 1
= 15980 15973
spec 22 15737 12494
spec 15981 15950 15982
subst 15966 15968 15750 15979 15983
refl 15962
law 15985
subst 15965 15961 15750 15984 15986
+ 15946 1
+ 5 15980
= 15988 15989
spec 22 15941 12494
spec 15990 15950 15991
subst 15960 15962 15751 15987 15992
refl 15956
law 15994
subst 15959 15955 15751 15993 15995
+ 15947 1
+ 51 15988
= 15997 15998
spec 5458 15942 5459
spec 15999 15950 16000
subst 15954 15956 15752 15996 16001
* 51 15943
* 1 15943
+ 16003 16004
* 51 15947
* 5 15947
+ 16006 16007
= 16008 1
+ 15943 16004
+ 15947 16007
= 16011 15997
= 16007 1
* 1 15942
+ 52 16014
* 5 15946
+ 6593 16016
= 16017 1
+ 1 16014
+ 5 16016
= 16020 8
= 16016 1
* 1 15941
+ 15737 16023
* 5 15945
+ 628 16025
= 16026 15808
* 5 8
+ 628 59
= 16028 16029
spec 73 1 12596
spec 16030 15737 16031
refl 16024
law 16033
subst 16027 16023 15746 16032 16034
spec 16030 15941 16031
subst 16022 16024 15747 16035 16036
refl 16019
law 16038
subst 16021 16014 15747 16037 16039
+ 1 16016
= 16017 16041
refl 16015
law 16043
subst 16042 52 1 12604 16044
subst 16018 16019 15950 16040 16045
spec 12611 15942 12612
subst 16013 16015 15950 16046 16047
refl 16010
law 16049
subst 16012 16004 15950 16048 16050
+ 1 16007
= 16008 16052
= 16006 1
* 51 15942
+ 402 16055
* 51 15946
+ 402 16057
= 16058 1
+ 51 16055
+ 51 16057
= 16061 249
= 16057 1
* 51 15941
+ 55 16064
* 51 15945
+ 12991 16066
= 16067 1
+ 1 16064
+ 5 16066
= 16070 8
= 16066 1
* 51 15737
+ 55 16073
* 51 628
+ 12991 16075
= 16076 1
+ 1 16073
+ 5 16075
= 16079 8
spec 56 15737 1977
refl 16078
law 16082
subst 16080 16073 15737 16081 16083
+ 1 16075
= 16076 16085
refl 16074
law 16087
subst 16086 55 1 13067 16088
subst 16077 16078 15941 16084 16089
spec 13908 1 13909
spec 13907 15737 16091
subst 16072 16074 15941 16090 16092
refl 16069
law 16094
subst 16071 16064 15941 16093 16095
+ 1 16066
= 16067 16097
refl 16065
law 16099
subst 16098 55 1 13067 16100
subst 16068 16069 15942 16096 16101
spec 13907 15941 16091
subst 16063 16065 15942 16102 16103
refl 16060
law 16105
subst 16062 16055 15942 16104 16106
+ 1 16057
= 16058 16108
refl 16056
law 16110
subst 16109 402 51 14572 16111
subst 16059 16060 15943 16107 16112
spec 14579 15942 14580
subst 16054 16056 15943 16113 16114
refl 16005
law 16116
subst 16053 16003 15943 16115 16117
subst 16009 16010 15951 16051 16118
spec 12706 1 12707
spec 12705 15943 16120
subst 15949 16005 15951 16119 16121
subst 15949 15951 15752 16002 16122
* 249 15754
* 5454 15757
= 16125 12703
= 15757 1
* 249 249
* 5454 5454
= 16129 1
+ 249 15941
spec 5457 15941 14988
* 1 249
+ 14577 16133
* 51 5454
* 5 5454
+ 16135 16136
= 16137 1
+ 249 16133
+ 5454 16136
= 16140 5455
= 16136 1
+ 52 15737
+ 6593 628
+ 1 628
= 16144 16145
refl 16143
law 16147
subst 16146 52 1 12604 16148
spec 12611 1 12612
subst 16142 16143 15941 16149 16150
refl 16139
law 16152
subst 16141 16133 15941 16151 16153
+ 1 16136
= 16137 16155
= 16135 1
+ 402 12991
= 16158 1
+ 51 55
+ 51 12991
= 16161 249
refl 16160
law 16163
subst 16162 55 1 13067 16164
+ 1 12991
= 16158 16166
refl 14578
law 16168
subst 16167 402 51 14572 16169
subst 16159 16160 249 16165 16170
spec 14579 1 14580
subst 16157 14578 249 16171 16172
refl 16134
law 16174
subst 16156 14577 249 16173 16175
subst 16138 16139 16131 16154 16176
spec 12705 249 16120
subst 16130 16134 16131 16177 16178
subst 16130 16131 15943 16132 16179
* 249 208
* 5454 6
= 16182 12703
refl 16181
law 16184
subst 16183 208 249 15011 16185
* 1 6
= 15757 16187
refl 15754
law 16189
subst 16188 208 249 15011 16190
subst 16127 16181 16128 16186 16191
subst 16127 16128 15943 16180 16192
refl 16124
law 16194
subst 16126 15754 15943 16193 16195
* 1 15757
= 15758 16197
refl 15755
law 16199
subst 16198 208 249 15011 16200
subst 15940 16124 15944 16196 16201
subst 15940 15944 15752 16123 16202
refl 15756
law 16204
subst 15939 15755 15752 16203 16205
subst 15761 15921 15762 15938 16206
subst 15761 15762 15753 15920 16207
subst 15760 15756 15753 16208 16205
+ 51 249
+ 51 15941
* 16210 16211
+ 51 5454
+ 51 15945
* 16213 16214
= 16215 1
+ 1 15950
+ 51 16217
+ 16211 16218
+ 5 15952
+ 51 16220
+ 16214 16221
= 16222 1
+ 15941 16218
+ 51 16224
+ 15945 16221
+ 51 16226
= 16227 249
= 16226 1
+ 15737 16218
+ 1 16230
+ 628 16221
+ 5 16232
= 16233 8
= 16232 1
+ 15737 16217
+ 51 16236
+ 628 16220
+ 51 16238
= 16239 249
= 16238 1
spec 15974 15950 15975
subst 16241 15968 15750 15979 16242
refl 16237
law 16244
subst 16240 16236 15750 16243 16245
spec 15810 16217 15817
subst 16235 16237 15778 16246 16247
refl 16231
law 16249
subst 16234 16230 15778 16248 16250
spec 15981 16218 15982
subst 16229 16231 15779 16251 16252
subst 16229 15779 15752 15780 16253
refl 16225
law 16255
subst 16228 16224 15752 16254 16256
+ 16214 1
+ 51 15980
= 16258 16259
spec 5458 15941 5459
spec 16260 16218 16261
subst 16223 16225 15753 16257 16262
* 51 16211
* 249 16211
+ 16264 16265
* 51 16214
* 5454 16214
+ 16267 16268
= 16269 1
+ 16211 16265
+ 16214 16268
= 16272 16258
= 16268 1
+ 1 15746
+ 16211 16275
+ 5 15763
+ 16214 16277
= 16278 1
+ 15941 16275
+ 51 16280
+ 15945 16277
+ 51 16282
= 16283 249
= 16282 1
+ 15737 16275
+ 1 16286
+ 628 16277
+ 5 16288
= 16289 8
spec 15974 15746 15975
refl 16287
law 16292
subst 16290 16286 15950 16291 16293
spec 15981 16275 15982
subst 16285 16287 16217 16294 16295
refl 16281
law 16297
subst 16284 16280 16217 16296 16298
spec 16260 16275 16261
subst 16279 16281 16218 16299 16300
* 1 16211
+ 16264 16302
* 5 16214
+ 16267 16304
= 16305 1
+ 16211 16302
+ 16214 16304
= 16308 16258
= 16304 1
+ 52 16023
+ 6593 16025
= 16312 1
+ 1 16023
+ 5 16025
= 16315 8
refl 16314
law 16317
subst 16316 16023 15746 16032 16318
+ 1 16025
= 16312 16320
refl 16311
law 16322
subst 16321 52 1 12604 16323
subst 16313 16314 16275 16319 16324
spec 12611 15941 12612
subst 16310 16311 16275 16325 16326
refl 16307
law 16328
subst 16309 16302 16275 16327 16329
+ 1 16304
= 16305 16331
= 16267 1
+ 402 16064
+ 402 16066
= 16335 1
+ 51 16064
+ 51 16066
= 16338 249
refl 16337
law 16340
subst 16339 16064 15941 16093 16341
= 16335 16097
refl 16334
law 16344
subst 16343 402 51 14572 16345
subst 16336 16337 16211 16342 16346
spec 14579 15941 14580
subst 16333 16334 16211 16347 16348
refl 16303
law 16350
subst 16332 16264 16211 16349 16351
subst 16306 16307 16276 16330 16352
spec 12705 16211 16120
subst 16274 16303 16276 16353 16354
subst 16274 16276 16218 16301 16355
refl 16271
law 16357
subst 16273 16265 16218 16356 16358
+ 1 16268
= 16269 16360
refl 16266
law 16362
subst 16361 16264 16211 16349 16363
subst 16270 16271 16219 16359 16364
* 16213 1
+ 55 12703
= 16366 16367
spec 12706 249 12707
spec 16368 16211 16369
subst 16216 16266 16219 16365 16370
subst 16216 16219 15753 16263 16371
* 208 1
s 16373
* 16210 16374
* 16213 15743
= 16376 16366
= 15743 1
+ 15941 51
+ 15945 51
= 16380 1
+ 51 15737
+ 1 16382
spec 13939 15737 13941
+ 15737 51
+ 1 16385
+ 628 51
+ 5 16387
= 16388 8
= 15808 16145
spec 15 15737 1977
spec 16390 51 16391
refl 16386
law 16393
subst 16389 16385 16382 16392 16394
spec 15981 51 15982
subst 16381 16386 16383 16395 16396
subst 16381 16383 16211 16384 16397
s 15941
= 1 16380
+ 15941 0
s 16401
+ 15945 0
s 16403
= 16404 208
add0 15941
law 16406
refl 16402
law 16408
subst 16405 16401 15941 16407 16409
addS 15941 0
law 16411
subst 16381 16402 16399 16410 16412
refl 16379
law 16414
subst 16400 16379 16399 16413 16415
= 15743 208
= 15742 1
* 249 1
* 5454 5
= 16420 1
+ 55 15737
+ 12991 628
= 16423 16145
refl 16422
law 16425
subst 16424 55 1 13067 16426
spec 12705 1 16120
subst 16421 16422 15941 16427 16428
= 15742 64
refl 16373
law 16431
subst 16430 208 249 15011 16432
subst 16418 16419 15941 16429 16433
refl 16374
law 16435
subst 16417 16373 15941 16434 16436
subst 16378 16399 16379 16416 16437
subst 16378 16379 16211 16398 16438
refl 16375
law 16440
subst 16377 16374 16211 16439 16441
* 1 15743
= 15744 16443
s 208
= 15741 1
+ 249 51
+ 5454 51
= 16448 1
+ 51 14992
+ 51 5527
= 16451 249
refl 16450
law 16453
subst 16452 14992 249 14994 16454
spec 5457 51 14988
subst 16449 16450 16210 16455 16456
s 249
= 1 16448
+ 249 0
s 16460
+ 5454 0
s 16462
= 16463 208
add0 249
law 16465
refl 16461
law 16467
subst 16464 16460 249 16466 16468
addS 249 0
law 16470
subst 16449 16461 16458 16469 16471
refl 16447
law 16473
subst 16459 16447 16458 16472 16474
= 15741 208
refl 16445
law 16477
subst 16476 208 249 15011 16478
subst 16446 16458 16447 16475 16479
subst 16446 16447 16210 16457 16480
* 16445 16374
refl 16482
law 16483
subst 16444 16445 16210 16481 16484
subst 15745 16375 16212 16442 16485
subst 15745 16212 15753 16372 16486
subst 15745 15753 15756 16209 16487
subst 15740 208 5 10084 16488
mp 15733 15734 16489
intro 16490
mp 15730 1977 16491
intro 16492
gen 16493
mp 211 10077 16494
intro 16495
dne 16496
intro 16497
gen 16498
mp 636 15724 16499
intro 16500
imp 607 89
all 16502
= 11509 17
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 861 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
* 208 5
spec 591 16514 1977
spec 16513 17 16515
imp 869 89
all 16517
imp 16518 89
spec 16517 1 1977
imp 11516 869
* 660 1
+ 16522 5
= 16523 782
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 2030 16528
imp 16529 89
imp 16530 2039
all 16531
= 600 789
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 598 16537
imp 16538 89
= 789 609
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 598 16544
imp 16545 89
imp 16539 16546
all 16547
all 16548
spec 620 127 1977
spec 16549 17 16550
spec 16532 5 16551
spec 16521 1 16552
mp 607 16553 1977
mp 616 16520 16554
intro 16555
mp 16519 1977 16556
intro 16557
gen 16558
mp 16503 16516 16559
intro 16560
dne 16561
gen 16562
gen 16563
gen 16564
mp 627 16501 16565
intro 16566
mp 606 1977 11655
intro 16568
dne 16569
mp 598 1977 16570
mp 604 1977 1977
intro 16572
intro 16573
mp 606 1977 16574
intro 16575
dne 16576
spec 739 1 1977
= 1 11668
subst 16579 600 142 1977 11676
subst 4522 600 609 11677 16580
mp 610 16578 16581
intro 16582
mp 741 1977 16583
intro 16584
gen 16585
mp 603 16577 16586
intro 16587
dne 16588
mp 613 16571 16589
intro 16590
intro 16591
gen 16592
gen 16593
gen 16594
gen 16595
mp 621 16567 16596
intro 16597
= 580 183
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 578 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 590 16608
all 16609
= 10090 0
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 10088 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
ind 590
+ 58 0
= 16622 0
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 536 16627
imp 16628 89
spec 16618 0 1977
mp 536 1977 14957
* 208 0
+ 16632 0
= 16633 0
spec 16624 0 1977
* 6 0
+ 16636 0
= 16637 1
mul0 208
law 16639
add0 16632
law 16641
subst 16638 16632 0 16640 16642
mp 16634 16635 16643
intro 16644
mp 16626 16631 16645
intro 16646
mp 16629 16630 16647
intro 16648
mp 16620 16621 16649
+ 430 5
= 16651 442
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 7356 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
mp 584 1977 1977
intro 16662
intro 16663
mp 586 1977 16664
intro 16665
dne 16666
+ 11713 5
= 16668 351
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 10117 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
= 6 442
imp 16679 89
+ 2055 1
= 16681 351
imp 16682 89
all 16683
imp 16684 89
+ 430 183
= 16686 442
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16685 16691
imp 16692 89
spec 16676 6 1977
imp 5526 89
+ 1594 1
= 16696 5
imp 16697 89
all 16698
imp 16699 89
imp 16695 16700
imp 7368 16701
spec 225 6 1977
spec 16702 442 16703
mp 10874 16704 1977
mp 16680 16705 1977
mp 16685 1977 16706
+ 579 6
= 16708 183
spec 16688 1 1977
+ 427 183
= 16711 1
s 580
s 11699
= 16714 208
refl 16713
law 16716
subst 16715 580 17 1977 16717
addS 579 5
law 16719
subst 16712 16713 183 16718 16720
mp 16709 16710 16721
intro 16722
mp 16690 16707 16723
intro 16724
mp 16693 16694 16725
intro 16726
mp 16678 1977 16727
intro 16728
+ 430 0
= 16730 442
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 12089 16735
imp 16736 89
spec 16676 0 1977
spec 536 127 1977
mp 12089 1977 16739
* 442 208
+ 16741 0
= 16742 183
spec 16732 208 1977
* 351 6
+ 16745 0
= 16746 1
+ 579 442
+ 427 351
= 16749 1
+ 64 1
+ 64 183
= 16751 16752
refl 6
law 16754
subst 3910 6 442 1977 16755
refl 442
law 16757
subst 5127 442 6 16756 16758
+ 58 6
refl 16760
law 16761
subst 16753 6 442 16759 16762
subst 16750 16708 183 16721 16763
mulS 442 1
law 16765
add0 16741
law 16767
subst 16747 16741 16748 16766 16768
subst 16747 16748 183 16764 16769
mp 16743 16744 16770
intro 16771
mp 16734 16740 16772
intro 16773
mp 16737 16738 16774
intro 16775
mp 16678 1977 16776
intro 16777
mp 16680 16729 16778
intro 16779
dne 16780
mp 16678 1977 16781
intro 16782
gen 16783
mp 583 16667 16784
intro 16785
dne 16786
intro 16787
mp 586 1977 11868
intro 16789
dne 16790
mp 578 16788 16791
mp 16661 1977 16792
intro 16793
gen 16794
mp 589 1977 16795
intro 16796
dne 16797
intro 16798
gen 16799
mp 16610 16650 16800
gen 16801
mp 592 16598 16802
intro 16803
= 8 442
imp 16805 89
all 16806
imp 16807 89
imp 16808 525
imp 253 16809
all 16810
imp 16811 564
imp 16812 89
imp 16813 89
imp 253 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 572 16819
all 16820
imp 972 525
imp 253 16822
all 16823
imp 16824 215
imp 16825 89
imp 16826 89
imp 253 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
ind 572
= 59 183
imp 16834 89
all 16835
imp 16836 89
imp 972 16837
imp 253 16838
all 16839
imp 117 89
imp 16840 16841
imp 16842 89
imp 16843 89
imp 536 16844
imp 16845 89
spec 16830 208 1977
= 249 0
imp 16848 89
all 16849
imp 16850 89
spec 196 0 1977
spec 10038 1 10039
spec 10037 0 16853
mp 253 16854 1977
mp 972 16855 1977
mp 16851 16852 16856
intro 16857
dne 16858
intro 16859
intro 16860
gen 16861
mp 16840 1977 16862
mp 117 16863 11491
intro 16864
mp 16843 16631 16865
intro 16866
mp 16846 16847 16867
intro 16868
mp 16832 16833 16869
= 8 351
imp 16871 89
all 16872
imp 16873 89
imp 16874 525
imp 253 16875
all 16876
imp 880 89
imp 16877 16878
imp 16879 89
imp 16880 89
imp 253 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
* 5 183
= 249 16887
imp 16888 89
all 16889
imp 16890 89
* 17 442
= 59 16892
imp 16893 89
all 16894
imp 16895 89
imp 16808 16896
imp 253 16897
all 16898
= 128 16887
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16899 16904
imp 16905 89
imp 16906 89
imp 16891 16907
imp 16908 89
spec 16884 16187 1977
spec 544 1 1977
spec 543 6 16911
mp 253 16912 1977
spec 536 5 1977
mp 10033 16913 16914
mp 16891 1977 16915
imp 3910 89
= 70 163
imp 16918 89
all 16919
imp 16920 89
imp 1306 16921
spec 552 1 1977
spec 551 5 16923
spec 16922 183 16924
imp 651 695
imp 253 16926
spec 16927 1 1977
mp 253 16928 1977
spec 554 17 7357
spec 224 183 14284
mp 16808 16931 1977
mp 16917 16932 1977
mp 578 16930 16933
mp 560 16929 16934
mp 525 16925 16935
mp 16896 1977 16936
intro 16937
= 64 16887
spec 16894 5 1977
= 5630 16892
subst 1684 1 183 1977 5310
* 1 442
= 579 16943
spec 66 183 1977
spec 16944 5 16945
subst 16941 183 1 16942 16946
mp 16939 16940 16947
intro 16948
mp 16896 1977 16949
intro 16950
mp 16917 16938 16951
intro 16952
dne 16953
intro 16954
intro 16955
gen 16956
mp 16899 1977 16957
= 8 16887
imp 16959 89
all 16960
imp 16961 89
spec 10665 1 10666
spec 12037 16187 16963
mp 136 16964 1977
spec 259 1 1977
spec 258 6 16966
mp 10033 16967 16914
mp 16962 16965 16968
mp 16903 16958 16969
intro 16970
mp 16906 16916 16971
intro 16972
mp 16909 16910 16973
intro 16974
intro 16975
mp 136 1977 1977
intro 16977
intro 16978
mp 565 1977 16979
intro 16980
dne 16981
mp 136 16976 16982
intro 16983
mp 563 1977 1977
intro 16985
intro 16986
mp 565 1977 16987
intro 16988
dne 16989
mp 563 16984 16990
intro 16991
mp 566 1977 1977
intro 16993
intro 16994
mp 568 1977 16995
intro 16996
dne 16997
mp 566 16992 16998
intro 16999
mp 568 1977 10840
intro 17001
dne 17002
mp 253 17000 17003
intro 17004
mp 569 17005 1977
mp 16886 1977 17006
intro 17007
gen 17008
mp 571 1977 17009
intro 17010
dne 17011
intro 17012
gen 17013
mp 16821 16870 17014
gen 17015
mp 574 16804 17016
intro 17017
+ 5531 1
= 17019 5527
imp 17020 89
all 17021
imp 17022 89
= 9611 18
imp 17024 89
all 17025
imp 17026 89
imp 17027 12035
all 17028
spec 181 5 1977
spec 17029 1 17030
spec 179 51 17031
= 184 5527
imp 17033 89
all 17034
imp 17035 89
= 17019 183
imp 17037 89
all 17038
imp 17039 89
+ 5393 1
= 17041 442
imp 17042 89
all 17043
imp 17044 89
= 17041 5
imp 17046 89
all 17047
imp 17048 89
imp 7368 17049
imp 17045 17050
+ 5395 1
= 17052 17
imp 17053 89
all 17054
imp 17055 89
= 17052 5
imp 17057 89
all 17058
imp 17059 89
imp 123 17060
imp 17056 17061
all 17062
spec 140 5527 1977
spec 17063 6 17064
spec 17051 14992 17065
= 5527 6
imp 5533 17049
spec 125 5527 1977
spec 17068 6 17069
subst 3910 6 5454 5550 16755
subst 5533 5454 6 17071 5530
mp 17067 17070 17072
mp 17040 17066 17073
= 7 5527
imp 17075 89
all 17076
imp 17077 89
= 443 183
imp 17079 89
all 17080
imp 17081 89
imp 201 7368
imp 17082 17083
spec 10925 208 10926
spec 17084 14992 17085
mp 188 17086 1977
= 208 14992
imp 14991 201
spec 125 208 1977
spec 17089 14992 17090
subst 14995 14992 249 14994 15009
subst 14991 249 14992 17092 15011
mp 17088 17091 17093
mp 17078 17087 17094
mp 17036 17074 17095
mp 17023 17032 17096
intro 17097
gen 17098
gen 17099
mp 556 17018 17100
intro 17101
= 1115 289
imp 17103 89
all 17104
imp 17105 89
* 127 64
= 17107 69
spec 17104 64 1977
* 142 1316
= 17110 1
* 496 5
* 458 17
= 17113 5630
refl 17112
law 17115
subst 17114 496 17 1977 17116
= 1 17113
spec 8793 5 10241
subst 17118 17112 17107 17119 17116
subst 17111 17112 69 17117 17120
mp 17108 17109 17121
intro 17122
mp 17106 1977 17123
intro 17124
gen 17125
mp 499 1977 17126
intro 17127
dne 17128
intro 17129
gen 17130
gen 17131
gen 17132
mp 553 17102 17133
intro 17134
= 403 69
imp 17136 89
all 17137
imp 17138 89
= 249 402
imp 17140 89
all 17141
imp 17142 89
= 403 5
imp 17144 89
all 17145
imp 17146 89
imp 17147 253
imp 17143 17148
spec 10038 402 10039
spec 17149 59 17150
= 51 402
= 51 1
imp 17153 253
spec 125 51 1977
spec 17154 402 17155
= 1 402
refl 402
law 17158
subst 17157 402 51 14572 17159
mp 17152 17156 17160
mp 17143 17151 17161
= 403 163
imp 17163 89
all 17164
imp 17165 89
imp 253 17166
imp 284 17167
= 12101 458
imp 17169 89
all 17170
imp 17171 89
imp 123 17172
imp 647 17173
all 17174
spec 12116 5 12117
spec 17175 51 17176
spec 17168 1 17177
mp 312 17178 1977
mp 253 17179 1977
mp 17139 17162 17180
intro 17181
intro 17182
gen 17183
gen 17184
mp 545 17135 17185
intro 17186
gen 10045
mp 537 17187 17188
intro 17189
gen 10183
mp 93 17190 17191
intro 17192
gen 6373
mp 98 17193 17194
intro 17195
mp 279 1977 6406
intro 17197
mp 206 17198 8207
intro 17199
mp 5887 8206 17200
mp 253 1977 17201
mp 219 17202 6393
intro 17203
intro 17204
intro 17205
gen 17206
gen 17207
mp 532 17196 17208
intro 17209
spec 49 1 1977
= 1 7952
refl 48
law 17213
subst 17212 48 5 1977 17214
subst 465 48 0 17211 17215
mp 279 1977 17216
intro 17217
gen 17218
mp 519 1977 17219
intro 17220
dne 17221
intro 17222
gen 17223
mp 522 17210 17224
intro 17225
= 161 1
= 161 1115
= 459 127
imp 17229 89
imp 457 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 647 17235
imp 17236 89
imp 8213 17237
imp 17238 89
= 162 127
imp 17240 89
imp 457 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 647 17246
imp 17247 89
imp 7773 17248
imp 17249 89
imp 370 278
+ 6461 1
= 17252 142
imp 17253 89
imp 7804 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 5885 17259
imp 17260 89
imp 17251 17261
imp 17262 89
imp 370 206
imp 7804 9741
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 5885 17269
imp 17270 89
imp 17264 17271
imp 17272 89
imp 17273 465
imp 17263 17274
imp 7008 279
= 9752 421
imp 17277 89
imp 8031 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 7450 17283
imp 17284 89
imp 17276 17285
imp 17286 89
imp 7008 206
= 8032 421
imp 17289 89
imp 8031 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 7450 17295
imp 17296 89
imp 17288 17297
imp 17298 89
imp 17299 119
imp 17287 17300
all 17301
= 290 782
imp 17303 89
imp 288 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 284 17309
imp 17310 89
imp 280 17311
imp 17312 89
= 478 782
imp 17314 89
imp 288 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 284 17320
imp 17321 89
imp 477 17322
imp 17323 89
imp 17324 119
imp 17313 17325
all 17326
all 17327
spec 494 17 1977
spec 17328 127 17329
spec 17302 5 17330
spec 17275 1 17331
mp 17250 17332 1977
+ 496 0
= 17334 17
imp 17335 89
imp 647 17336
imp 17337 89
imp 7804 9773
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 5885 17343
imp 17344 89
imp 7800 17345
imp 17346 89
imp 17232 17347
imp 17266 17287
all 17349
imp 7717 17313
all 17351
all 17352
spec 305 17 1977
spec 17353 127 17354
spec 17350 1 17355
spec 17348 0 17356
= 0 127
imp 17358 89
spec 7388 127 7389
spec 112 127 1977
mp 4026 17360 17361
subst 206 0 127 1977 7394
mp 1203 1977 17363
intro 17364
mp 17359 17362 17365
mp 647 1977 17366
+ 458 0
= 17368 1
subst 7017 496 5632 9525 7019
+ 5632 0
add0 5632
law 17372
= 17368 14997
refl 17334
law 17375
subst 17374 496 5632 9525 17376
subst 17369 17371 5632 17373 17377
subst 17369 5632 496 17370 17378
subst 17369 496 17 1977 17379
mp 17335 17367 17380
intro 17381
mp 17338 17357 17382
mp 17239 17333 17383
subst 17228 5 1 17384 9508
subst 17227 496 17 1977 17385
mp 7092 1977 17386
intro 17387
* 0 17
= 17389 1
= 7952 1
= 7952 64
refl 127
law 17393
subst 5121 127 0 1977 17394
subst 17392 0 127 17395 17214
subst 17391 496 17 1977 17396
subst 17212 48 0 17211 17214
subst 17390 0 48 17398 7953
subst 17390 48 17 17397 17399
= 161 5630
subst 17401 127 0 1977 9508
subst 17227 7952 17 17400 17402
mp 7092 1977 17403
intro 17404
mp 7005 17388 17405
intro 17406
dne 17407
mp 7092 1977 17408
intro 17409
gen 17410
mp 499 1977 17411
intro 17412
dne 17413
intro 17414
intro 17415
gen 17416
gen 17417
gen 17418
mp 516 17226 17419
intro 17420
mp 284 7980 7398
mp 7781 1977 1977
intro 17423
intro 17424
mp 7783 1977 17425
intro 17426
dne 17427
mp 647 17428 17366
imp 11698 202
= 17252 782
imp 17431 89
imp 7804 17432
imp 17433 89
imp 11702 466
imp 17435 89
imp 17434 17436
imp 8012 17437
spec 8043 17 8106
spec 17438 1 17439
mp 8007 17440 1977
mp 7777 17441 1977
mp 11698 1977 1977
intro 17443
intro 17444
mp 17430 17442 17445
intro 17446
dne 17447
intro 17448
mp 7774 1977 1977
intro 17450
intro 17451
mp 7776 1977 17452
intro 17453
dne 17454
mp 7774 17449 17455
intro 17456
mp 457 1977 1977
intro 17458
intro 17459
mp 7776 1977 17460
intro 17461
dne 17462
mp 457 17457 17463
intro 17464
mp 7777 17465 1977
mp 11698 1977 17466
intro 17467
gen 17468
mp 7779 17429 17469
intro 17470
dne 17471
intro 17472
mp 291 17473 8164
intro 17474
mp 288 17475 8172
intro 17476
mp 294 17477 1977
mp 37 1977 17478
intro 17479
gen 17480
mp 296 17422 17481
intro 17482
dne 17483
mp 119 1977 17484
intro 17485
mp 477 1977 1977
intro 17487
intro 17488
mp 488 1977 17489
intro 17490
dne 17491
mp 278 17492 1977
subst 1684 1 0 17493 5310
mp 280 1977 1977
intro 17495
intro 17496
mp 300 1977 17497
intro 17498
dne 17499
mp 278 17500 1977
subst 465 0 1 17494 17501
mp 119 1977 17502
intro 17503
mp 307 17486 17504
intro 17505
dne 17506
intro 17507
intro 17508
gen 17509
gen 17510
gen 17511
gen 17512
mp 495 17421 17513
intro 17514
spec 419 142 1977
imp 10922 253
imp 12089 17517
spec 10038 183 10039
spec 17518 142 17519
spec 10042 17 10043
mp 7386 17521 7391
mp 12085 17520 17522
intro 8119
intro 17524
mp 452 1977 17525
intro 17526
dne 17527
mp 447 17523 17528
mp 5885 17516 17529
= 142 17
imp 464 89
imp 17531 17532
imp 17533 89
= 352 6
imp 17535 89
all 17536
imp 17537 89
* 208 142
+ 17539 127
= 17540 782
imp 17541 89
imp 17538 17542
imp 17543 89
* 208 17
+ 17545 5
= 17546 782
imp 17547 89
imp 188 17548
imp 17549 89
imp 10554 4522
imp 10386 17551
spec 229 142 1977
spec 17552 17 17553
+ 14062 17
= 17555 789
+ 58 142
= 17557 789
imp 17558 651
imp 17556 17559
imp 17082 17560
= 352 442
imp 17562 89
all 17563
imp 17564 89
+ 15218 127
= 17566 934
+ 10089 421
= 17568 934
imp 17569 219
imp 17567 17570
imp 17565 17571
all 17572
= 2365 351
imp 17574 89
all 17575
imp 17576 89
+ 10102 142
= 17578 1505
= 832 1505
imp 17580 219
imp 17579 17581
imp 17577 17582
all 17583
all 17584
= 428 1488
= 431 1488
imp 17587 219
imp 17586 17588
imp 426 17589
all 17590
all 17591
all 17592
all 17593
spec 440 782 1977
spec 17594 1 17595
spec 11782 5 17596
spec 17585 127 17597
spec 17573 17 17598
spec 17561 142 17599
mp 188 17600 1977
mp 17547 17601 1977
mp 17541 17602 1977
mp 6503 17554 17603
= 2365 183
imp 17605 89
all 17606
imp 17607 89
+ 11923 142
= 17609 789
+ 58 17
= 17611 789
imp 17612 10554
imp 17610 17613
imp 17608 17614
+ 15218 421
= 17616 934
+ 10089 127
= 17618 934
imp 17619 219
imp 17617 17620
imp 4011 17621
all 17622
+ 10102 782
= 17624 1505
imp 17625 17581
imp 4329 17626
all 17627
all 17628
spec 11782 127 17596
spec 17629 5 17630
spec 17623 142 17631
spec 17615 17 17632
mp 17538 17633 1977
mp 17541 17634 1977
mp 17547 17635 1977
mp 12029 17604 17636
mp 17531 1977 17637
+ 17539 5
= 17540 17639
= 5398 42
imp 17641 17531
spec 11706 5 11707
spec 17642 17539 17643
= 17609 1
= 789 1
= 17555 17611
subst 4824 142 17 17637 5088
refl 17546
law 17649
subst 17647 17 142 17648 17650
= 1 17555
subst 17652 17546 782 1977 17650
subst 17646 17546 17639 17651 17653
subst 17645 782 17639 17654 1977
mp 17640 17644 17655
mp 464 17638 17656
intro 17657
intro 17658
mp 17547 1977 1977
intro 17660
intro 17661
mp 17549 1977 17662
intro 17663
dne 17664
mp 17547 17659 17665
intro 17666
mp 188 1977 1977
intro 17668
intro 17669
mp 17549 1977 17670
intro 17671
dne 17672
mp 188 17667 17673
intro 17674
+ 5632 17
= 17676 789
imp 17677 89
imp 7368 17678
imp 17679 89
subst 17680 421 208 1977 1977
mp 17550 17675 17681
intro 17682
mp 17541 1977 1977
intro 17684
intro 17685
mp 17543 1977 17686
intro 17687
dne 17688
mp 17541 17683 17689
intro 17690
mp 17538 1977 1977
intro 17692
intro 17693
mp 17543 1977 17694
intro 17695
dne 17696
mp 17538 17691 17697
intro 17698
= 2365 5
imp 17700 89
all 17701
imp 17702 89
+ 5807 142
= 17704 789
imp 17705 89
imp 17703 17706
imp 17707 89
subst 17708 421 208 1977 1977
mp 17544 17699 17709
mp 17534 1977 17710
intro 17711
gen 17712
mp 5879 17530 17713
intro 17714
dne 17715
intro 17716
intro 17717
gen 17718
gen 17719
gen 17720
gen 17721
gen 17722
gen 17723
mp 476 17515 17724
intro 17725
s 11711
+ 17727 1
= 17728 11711
imp 17729 89
all 17730
imp 17731 89
spec 196 428 1977
+ 11725 1
= 17734 11711
imp 17735 89
all 17736
imp 17737 89
= 17728 11725
imp 17739 89
all 17740
imp 17741 89
* 2453 127
+ 17743 421
s 17744
+ 17745 1
* 2453 17
+ 17747 142
= 17746 17748
imp 17749 89
all 17750
imp 17751 89
+ 17748 1
= 17753 5
imp 17754 89
all 17755
imp 17756 89
= 17746 5
imp 17758 89
all 17759
imp 17760 89
imp 17757 17761
imp 17752 17762
* 2455 142
+ 17764 782
s 17765
+ 17766 1
= 17767 17
imp 17768 89
all 17769
imp 17770 89
= 17767 5
imp 17772 89
all 17773
imp 17774 89
imp 123 17775
imp 17771 17776
all 17777
s 428
spec 140 17779 1977
spec 17778 431 17780
spec 17763 428 17781
+ 11710 422
+ 17783 1
= 17784 11725
imp 17785 89
all 17786
imp 17787 89
= 17728 17783
imp 17789 89
all 17790
imp 17791 89
+ 17743 2453
= 17746 17793
imp 17794 89
all 17795
imp 17796 89
+ 17793 1
= 17798 5
imp 17799 89
all 17800
imp 17801 89
imp 17802 17761
imp 17797 17803
spec 17778 16749 17780
spec 17804 431 17805
+ 11710 351
+ 17807 1
= 17808 17783
imp 17809 89
all 17810
imp 17811 89
= 17728 17807
imp 17813 89
all 17814
imp 17815 89
+ 17743 422
= 17746 17817
imp 17818 89
all 17819
imp 17820 89
+ 17817 1
= 17822 5
imp 17823 89
all 17824
imp 17825 89
imp 17826 17761
imp 17821 17827
+ 427 442
spec 17778 17829 17780
spec 17828 16749 17830
= 17779 17829
= 17727 1
imp 17833 17761
spec 125 17779 1977
spec 17834 17829 17835
= 1 17807
addS 427 127
law 17838
refl 17829
law 17840
subst 17837 17829 17779 17839 17841
mp 17832 17836 17842
mp 17816 17831 17843
+ 11710 1
= 17845 11710
imp 17846 89
all 17847
imp 17848 89
+ 17743 1
= 17850 17743
imp 17851 89
all 17852
imp 17853 89
+ 17743 5
= 17822 17855
imp 17856 89
all 17857
imp 17858 89
imp 17703 17859
imp 17854 17860
+ 17764 1
= 17862 17764
imp 17863 89
all 17864
imp 17865 89
+ 17764 17
+ 17867 1
+ 17764 5
= 17868 17869
imp 17870 89
all 17871
imp 17872 89
imp 123 17873
imp 17866 17874
all 17875
* 2457 421
+ 17877 1
= 17878 127
imp 17879 89
all 17880
imp 17881 89
+ 17877 17
+ 17883 1
= 17884 150
imp 17885 89
all 17886
imp 17887 89
imp 123 17888
imp 17882 17889
all 17890
all 17891
spec 159 427 1977
spec 17892 427 17893
spec 17876 442 17894
spec 17861 351 17895
spec 107 427 1977
mp 17849 17896 17897
mp 426 17898 1977
mp 17812 17844 17899
mp 17792 17806 17900
+ 10331 1
= 17902 11725
imp 17903 89
all 17904
imp 17905 89
= 17784 10331
imp 17907 89
all 17908
imp 17909 89
= 17798 17747
imp 17911 89
all 17912
imp 17913 89
+ 17747 1
= 17915 5
imp 17916 89
all 17917
imp 17918 89
imp 17919 17802
imp 17914 17920
+ 17764 2455
+ 17922 1
= 17923 17
imp 17924 89
all 17925
imp 17926 89
= 17923 5
imp 17928 89
all 17929
imp 17930 89
imp 123 17931
imp 17927 17932
all 17933
spec 140 16749 1977
spec 17934 430 17935
spec 17921 431 17936
* 422 183
+ 17938 1
= 17939 10331
imp 17940 89
all 17941
imp 17942 89
= 17784 17938
imp 17944 89
all 17945
imp 17946 89
* 2453 442
= 17798 17948
imp 17949 89
all 17950
imp 17951 89
+ 17948 1
= 17953 5
imp 17954 89
all 17955
imp 17956 89
imp 17957 17802
imp 17952 17958
spec 17934 16745 17935
spec 17959 430 17960
= 16749 16745
= 17783 1
imp 17963 17802
spec 125 16749 1977
spec 17964 16745 17965
= 1 17938
mulS 351 5
law 17968
refl 16745
law 17970
subst 17967 16745 16749 17969 17971
mp 17962 17966 17972
mp 17947 17961 17973
= 2365 422
imp 17975 89
all 17976
imp 17977 89
= 3869 2453
imp 17979 89
all 17980
imp 17981 89
= 17953 10478
imp 17983 89
all 17984
imp 17985 89
imp 7368 17986
imp 17982 17987
= 4257 2455
imp 17989 89
all 17990
imp 17991 89
* 2455 17
+ 17993 1
= 17994 10678
imp 17995 89
all 17996
imp 17997 89
imp 123 17998
imp 17992 17999
all 18000
= 4388 127
imp 18002 89
all 18003
imp 18004 89
* 2457 17
+ 18006 1
= 18007 163
imp 18008 89
all 18009
imp 18010 89
imp 123 18011
imp 18005 18012
all 18013
all 18014
spec 172 351 1977
spec 18015 351 18016
spec 18001 6 18017
spec 17988 1 18018
spec 107 351 1977
mp 17978 18019 18020
mp 201 18021 1977
mp 17943 17974 18022
mp 17910 17937 18023
= 431 431
spec 17904 17 1977
mp 18025 18026 11840
intro 18027
mp 17906 18024 18028
mp 17788 17901 18029
mp 17742 17782 18030
= 431 428
= 11725 1
imp 18033 17757
spec 125 431 1977
spec 18034 428 18035
= 1 11711
refl 428
law 18038
subst 18037 428 421 1977 18039
subst 18033 421 428 18040 1977
mp 18032 18036 18041
mp 17738 18031 18042
mp 17732 17733 18043
intro 18044
spec 349 1 1977
spec 348 5 18046
mp 526 18047 1977
mp 201 18045 18048
intro 18049
dne 18050
intro 18051
intro 18052
intro 18053
gen 18054
gen 18055
gen 18056
gen 18057
gen 18058
gen 18059
mp 441 17726 18060
intro 18061
spec 213 1 1977
mp 207 18063 8273
intro 18064
gen 18065
mp 420 18062 18066
intro 18067
+ 402 0
= 18069 51
imp 18070 89
imp 397 18071
imp 18072 89
imp 407 414
+ 12991 1
= 18075 51
imp 18076 89
imp 401 18077
imp 18078 89
imp 392 279
= 12101 51
imp 18081 89
imp 401 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 397 18087
imp 18088 89
imp 18080 18089
imp 18090 89
imp 18079 18091
all 18092
= 273 51
imp 18094 89
imp 272 18095
imp 18096 89
= 290 51
imp 18098 89
imp 288 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 284 18104
imp 18105 89
imp 280 18106
imp 18107 89
imp 18097 18108
all 18109
all 18110
spec 305 51 1977
spec 18111 51 18112
spec 18093 51 18113
spec 18074 0 18114
spec 107 51 1977
mp 397 1977 18116
= 18069 1
+ 51 0
add0 51
law 18120
= 18069 14997
refl 18069
law 18123
subst 18122 402 51 14572 18124
subst 18118 18119 51 18121 18125
mp 18070 18117 18126
intro 18127
mp 18073 18115 18128
mp 414 1977 18129
mp 415 18130 14572
intro 18131
mp 418 18068 18132
intro 18133
= 1316 1
= 1 69
refl 59
law 18137
subst 18136 59 64 14495 18138
subst 18135 59 17 1977 18139
intro 18140
gen 18141
gen 18142
gen 18143
mp 391 18134 18144
intro 18145
imp 16878 288
spec 349 17 1977
spec 18147 1 18148
s 6067
+ 18150 1
= 18151 163
imp 18152 89
all 18153
imp 18154 89
imp 880 18155
imp 647 18156
imp 5665 18157
= 3869 142
imp 18159 89
all 18160
imp 18161 89
s 5912
+ 18163 1
= 18164 458
imp 18165 89
all 18166
imp 18167 89
imp 123 18168
imp 312 18169
imp 18162 18170
all 18171
= 4257 127
imp 18173 89
all 18174
imp 18175 89
s 8877
+ 18177 1
= 18178 163
imp 18179 89
all 18180
imp 18181 89
imp 123 18182
imp 312 18183
imp 18176 18184
all 18185
all 18186
spec 368 127 1977
spec 18187 5 18188
spec 18172 17 18189
spec 18158 1 18190
mp 375 18191 1977
= 448 1
mul0 127
law 18194
* 142 0
= 1115 18196
refl 7747
law 18198
subst 18197 0 17 9595 18199
subst 18193 7747 0 18195 18200
= 1 448
refl 289
law 18203
subst 18202 289 142 1977 18204
subst 4522 289 0 18201 18205
mp 370 1977 18206
intro 18207
mp 278 18208 7395
intro 18209
mp 7382 7392 18210
mp 284 18192 18211
mp 136 18212 1977
subst 1446 289 142 1977 18213
subst 4254 59 142 1977 18214
mp 4245 4246 18215
intro 18216
mp 564 18149 18217
intro 18218
intro 18219
intro 18220
intro 18221
gen 18222
gen 18223
gen 18224
gen 18225
gen 18226
mp 386 18146 18227
intro 18228
+ 15064 1
= 18230 163
imp 18231 89
all 18232
imp 18233 89
= 358 15064
imp 18235 89
all 18236
imp 18237 89
= 6463 10510
imp 18239 89
all 18240
imp 18241 89
+ 10510 1
= 18243 5
imp 18244 89
all 18245
imp 18246 89
imp 18247 6471
imp 18242 18248
* 782 142
s 18250
+ 18251 1
= 18252 17
imp 18253 89
all 18254
imp 18255 89
= 18252 5
imp 18257 89
all 18258
imp 18259 89
imp 123 18260
imp 18256 18261
all 18262
spec 140 1367 1977
spec 18263 10102 18264
spec 18249 70 18265
+ 161 51
+ 18267 1
= 18268 15064
imp 18269 89
all 18270
imp 18271 89
= 358 18267
imp 18273 89
all 18274
imp 18275 89
+ 6461 51
= 6463 18277
imp 18278 89
all 18279
imp 18280 89
+ 18277 1
= 18282 5
imp 18283 89
all 18284
imp 18285 89
imp 18286 6471
imp 18281 18287
+ 163 51
spec 18263 18289 18264
spec 18288 10102 18290
= 1367 18289
= 357 1
imp 18293 6471
spec 125 1367 1977
spec 18294 18289 18295
= 1 18267
= 18267 1
spec 15254 51 15255
= 18267 14992
refl 18289
law 18301
subst 18300 163 1323 7140 18302
subst 18298 14604 14419 18299 18303
subst 18297 18289 14419 18304 18302
s 1323
+ 1281 51
= 1 18307
= 18307 1
+ 1281 0
s 18310
= 18311 208
add0 1323
law 18313
refl 14610
law 18315
subst 18312 14609 1323 18314 18316
addS 1323 0
law 18318
subst 18309 14610 18306 18317 18319
refl 14604
law 18321
subst 18308 14604 18306 18320 18322
= 357 208
refl 1367
law 18325
subst 18324 163 1323 7140 18326
subst 18293 18306 14604 18323 18327
subst 18293 14604 14419 18299 18328
subst 18293 14419 18289 18305 18329
mp 18292 18296 18330
mp 18276 18291 18331
+ 161 17
+ 18333 1
= 18334 15064
imp 18335 89
all 18336
imp 18337 89
= 18268 18333
imp 18339 89
all 18340
imp 18341 89
+ 6461 127
= 18282 18343
imp 18344 89
all 18345
imp 18346 89
+ 18343 1
= 18348 5
imp 18349 89
all 18350
imp 18351 89
imp 18352 18286
imp 18347 18353
+ 18250 51
+ 18355 1
= 18356 17
imp 18357 89
all 18358
imp 18359 89
= 18356 5
imp 18361 89
all 18362
imp 18363 89
imp 123 18364
imp 18360 18365
all 18366
+ 163 5
spec 140 18289 1977
spec 18367 18368 18369
spec 18354 10102 18370
= 162 161
imp 18372 89
all 18373
imp 18374 89
= 17252 6461
imp 18376 89
all 18377
imp 18378 89
+ 6461 5
= 18282 18380
imp 18381 89
all 18382
imp 18383 89
imp 253 18384
imp 18379 18385
+ 18250 1
= 18387 18250
imp 18388 89
all 18389
imp 18390 89
+ 18250 17
+ 18392 1
+ 18250 5
= 18393 18394
imp 18395 89
all 18396
imp 18397 89
imp 123 18398
imp 18391 18399
all 18400
* 789 421
+ 18402 1
= 18403 127
imp 18404 89
all 18405
imp 18406 89
+ 18402 17
+ 18408 1
= 18409 150
imp 18410 89
all 18411
imp 18412 89
imp 123 18413
imp 18407 18414
all 18415
all 18416
spec 159 163 1977
spec 18417 163 18418
spec 18401 51 18419
spec 18386 5 18420
spec 107 163 1977
mp 18375 18421 18422
mp 312 18423 1977
mp 18342 18371 18424
= 18368 10102
= 18333 1
imp 18427 18352
spec 125 18368 1977
spec 18428 10102 18429
= 1 15064
subst 18431 10102 15395 15545 15543
+ 1323 5
spec 15254 5 15255
= 18333 42
refl 18368
law 18436
subst 18435 163 1323 7140 18437
subst 18427 18433 15395 18434 18438
subst 18427 15395 10102 18432 18439
mp 18426 18430 18440
mp 18338 18425 18441
mp 18272 18332 18442
mp 18238 18266 18443
= 2365 142
imp 18445 89
all 18446
imp 18447 89
= 18243 458
imp 18449 89
all 18450
imp 18451 89
imp 136 18452
imp 18448 18453
= 3869 421
imp 18455 89
all 18456
imp 18457 89
= 17915 1081
imp 18459 89
all 18460
imp 18461 89
imp 123 18462
imp 18458 18463
all 18464
= 17994 163
imp 18466 89
all 18467
imp 18468 89
imp 123 18469
imp 18176 18470
all 18471
all 18472
spec 172 442 1977
spec 18473 17 18474
spec 18465 5 18475
spec 18454 1 18476
mp 356 18477 1977
mp 123 18478 1977
mp 18234 18444 18479
intro 18480
intro 18481
intro 18482
gen 18483
gen 18484
gen 18485
gen 18486
mp 369 18229 18487
intro 18488
imp 1684 89
spec 224 5 14284
mp 219 18491 9855
imp 465 136
spec 125 5 1977
spec 18493 1 18494
subst 1684 1 5 1977 5310
mp 119 18495 18496
mp 123 1977 18497
intro 18498
mp 18490 18492 18499
intro 18500
gen 18501
gen 18502
mp 350 18489 18503
intro 18504
subst 123 5 0 1977 1977
mp 972 16855 18506
mp 16851 16852 18507
intro 18508
intro 18509
intro 18510
gen 18511
gen 18512
mp 343 18505 18513
intro 18514
= 0 5
imp 18516 89
spec 7388 5 7389
mp 2079 18518 10930
= 69 1
= 64 7952
subst 18521 0 5 6397 17214
subst 18520 48 0 17211 18522
subst 18136 59 17 1977 18138
subst 8000 59 0 18523 18524
mp 278 1977 18525
intro 18526
subst 206 0 5 1977 7394
mp 279 18527 18528
intro 18529
mp 18517 18519 18530
mp 312 1977 18531
spec 6384 17 6385
spec 1304 1 1977
mp 308 18534 1977
intro 18535
mp 1306 18533 18536
mp 307 18537 1977
mp 316 1977 18538
+ 59 0
= 18540 17
imp 18541 89
imp 312 18542
imp 18543 89
imp 482 7784
all 18545
spec 17353 5 17354
spec 18546 1 18547
spec 302 0 18548
+ 69 0
= 18550 1
+ 64 0
add0 64
law 18553
= 18550 14997
refl 18540
law 18556
subst 18555 59 64 14495 18557
subst 18551 18552 64 18554 18558
subst 18551 64 59 18139 18559
subst 18551 59 17 1977 18560
mp 18541 18532 18561
intro 18562
mp 18544 18549 18563
mp 324 1977 18564
mul0 5
law 18566
= 70 7740
refl 8254
law 18569
subst 18568 0 1 6416 18570
subst 18520 8254 0 18567 18571
subst 8000 59 0 18572 18524
mp 278 1977 18573
intro 18574
mp 206 18575 8207
intro 18576
mp 5887 8206 18577
mp 253 18565 18578
intro 18579
mp 327 18539 18580
intro 18581
mp 330 18532 18582
intro 18583
intro 18584
intro 18585
gen 18586
gen 18587
gen 18588
mp 338 18515 18589
intro 18590
mp 280 1977 10055
spec 295 1 1977
mp 277 18593 1977
intro 18594
intro 18595
mp 298 18592 18596
intro 18597
intro 18598
gen 18599
gen 18600
gen 18601
gen 18602
mp 306 18591 18603
intro 18604
all 502
imp 18606 89
= 128 163
imp 18608 89
all 18609
imp 18610 89
= 143 161
imp 18612 89
all 18613
imp 18614 89
= 162 5
imp 18616 89
all 18617
imp 18618 89
imp 18619 880
imp 18615 18620
spec 10665 70 10666
spec 18621 5 18622
= 143 458
imp 18624 89
all 18625
imp 18626 89
imp 253 18627
spec 259 17 1977
spec 18628 1 18629
mp 253 18630 8210
mp 18611 18623 18631
imp 8623 18619
spec 125 70 1977
spec 18633 5 18634
mp 261 18635 1977
mp 18607 18632 18636
intro 18637
= 163 496
subst 18639 1 0 1977 5637
subst 8623 7740 0 7753 18640
subst 465 70 0 18641 8636
mp 279 1977 18642
intro 18643
mp 207 18638 18644
mp 132 1977 18645
intro 18646
gen 18647
mp 263 1977 18648
intro 18649
dne 18650
intro 18651
intro 18652
gen 18653
gen 18654
mp 268 18605 18655
intro 18656
+ 6578 1
= 18658 69
imp 18659 89
all 18660
imp 18661 89
= 25 6578
imp 18663 89
all 18664
imp 18665 89
= 128 13339
imp 18667 89
all 18668
imp 18669 89
+ 13339 1
= 18671 5
imp 18672 89
all 18673
imp 18674 89
imp 18675 136
imp 18670 18676
spec 12038 6593 12039
spec 18677 59 18678
= 5 6593
spec 18493 6593 18494
= 1 6578
refl 6593
law 18683
subst 18682 6593 5 12568 18684
mp 18680 18681 18685
mp 18666 18679 18686
= 18671 163
imp 18688 89
all 18689
imp 18690 89
imp 253 18691
imp 5651 18692
= 162 458
imp 18694 89
all 18695
imp 18696 89
imp 123 18697
imp 3967 18698
all 18699
spec 6512 5 6513
spec 18700 51 18701
spec 18693 1 18702
mp 2048 18703 2050
mp 253 18704 1977
mp 18662 18687 18705
intro 18706
gen 18707
gen 18708
mp 260 18657 18709
intro 18710
gen 10185
gen 18712
mp 248 18711 18713
intro 18714
imp 132 89
= 236 235
= 235 5902
imp 18718 1855
imp 6482 18719
imp 12035 5904
all 18721
spec 241 5 1977
spec 18722 17 18723
spec 18720 1 18724
imp 16878 651
spec 221 17 1977
spec 18726 5 18727
mp 18716 18728 1977
mp 316 18725 18729
* 127 6
= 1 18731
refl 235
law 18733
subst 18732 235 236 1977 18734
mp 18717 18730 18735
subst 1010 5 17 18736 4166
mp 37 1977 18737
intro 18738
= 5902 235
imp 18740 11698
imp 147 18741
* 142 208
= 18743 236
imp 18744 8018
imp 9630 18745
all 18746
spec 241 17 1977
spec 18747 5 18748
spec 18742 1 18749
mp 132 18750 1977
mp 237 18751 1977
mp 37 1977 18752
intro 18753
mp 18716 18739 18754
intro 18755
dne 18756
intro 18757
gen 18758
gen 18759
gen 18760
mp 245 18715 18761
intro 18762
= 16187 0
= 142 143
= 1 5469
refl 5467
law 18767
subst 18766 5467 127 5473 18768
subst 18765 0 1 6416 18769
subst 9724 128 17 1977 18770
intro 18771
= 16751 0
= 13171 0
imp 18774 206
spec 233 64 1977
spec 18775 1 18776
+ 1316 5
= 18778 1
= 1 16887
mulS 1 5
law 18781
refl 16187
law 18783
subst 18780 16187 16751 18782 18784
subst 18779 16187 0 1977 18785
mp 18773 18777 18786
mp 206 18772 18787
intro 18788
+ 18731 16187
+ 18731 0
= 18790 18791
+ 1 16887
= 18793 14997
= 16887 0
imp 18794 18795
+ 1 16892
= 18797 13
= 16892 5
imp 18798 18799
all 18800
spec 46 16187 1977
spec 18801 0 18802
spec 18796 18731 18803
* 142 183
+ 18805 16887
= 18806 1
* 128 6
* 4999 183
= 18809 1
* 17 6
* 127 183
= 18812 1
+ 18805 0
= 1 18814
add0 18731
law 18816
refl 18791
law 18818
subst 18815 18791 18731 18817 18819
= 1 18805
refl 18731
law 18822
subst 18821 18731 18811 1977 18823
subst 18813 18731 18791 18820 18824
* 1 183
= 18809 18826
refl 18808
law 18828
subst 18827 128 17 1977 18829
subst 18810 18811 18791 18825 18830
+ 1323 127
+ 64 18832
+ 1 18833
= 1 18809
* 9135 5454
+ 5 142
* 18837 5512
= 18838 1
+ 1 64
+ 18840 18832
+ 15231 1
+ 5 13171
= 18842 18843
spec 22 64 12494
spec 18844 18832 18845
* 1 5454
* 127 5454
+ 18847 18848
* 5 5512
* 142 5512
+ 18850 18851
= 18852 1
+ 18840 18848
+ 15231 18851
= 18855 18842
= 18851 1
+ 127 1323
spec 5399 1323 5400
+ 13339 163
* 142 51
+ 18861 161
= 18862 1
+ 127 163
+ 142 161
= 18865 143
refl 18864
law 18867
subst 18866 163 1323 7140 18868
= 18862 15533
spec 53 127 1977
refl 18860
law 18872
subst 18870 13339 127 18871 18873
subst 18863 18864 18858 18869 18874
* 142 249
+ 18861 1115
= 18876 18877
spec 15301 51 15302
spec 18878 5 18879
subst 18857 18860 18858 18875 18880
subst 18857 18858 18832 18859 18881
refl 18854
law 18883
subst 18856 18848 18832 18882 18884
+ 1 18851
= 18852 18886
= 18850 1
+ 52 64
+ 6593 1316
+ 1 1316
= 18890 18891
refl 18889
law 18893
subst 18892 52 1 12604 18894
spec 12611 5 12612
subst 18888 18889 18840 18895 18896
refl 18849
law 18898
subst 18887 18847 18840 18897 18899
subst 18853 18854 18841 18885 18900
* 18837 1
+ 59 1115
= 18902 18903
spec 79 127 12622
spec 18904 5454 18905
subst 18839 18849 18841 18901 18906
subst 18839 18841 18834 18846 18907
* 9135 6
* 18837 183
= 18910 18902
refl 18909
law 18912
subst 18911 6 5454 5550 18913
spec 5399 1 5400
subst 18827 128 9135 18915 18829
subst 18810 18909 18836 18914 18916
subst 18810 18836 18834 18908 18917
subst 18835 18808 18834 18918 18829
+ 18832 18840
+ 1281 142
+ 18921 15231
= 18922 1
+ 64 127
+ 1 18924
+ 1323 18925
+ 1316 142
+ 5 18927
+ 1281 18928
= 18929 1
+ 1323 18924
+ 1 18931
+ 1281 18927
+ 5 18933
= 18934 8
+ 1281 13171
+ 1316 14439
= 18936 18937
spec 15425 64 15426
spec 18938 127 18939
refl 18932
law 18941
subst 18935 18931 18833 18940 18942
spec 15425 1 15426
spec 14441 18924 18944
subst 18930 18932 18834 18943 18945
+ 127 18840
+ 1323 18947
+ 142 15231
+ 1281 18949
= 18950 14439
= 18949 1
+ 127 64
+ 1 18953
+ 142 1316
+ 5 18955
= 18956 8
spec 5399 64 5400
refl 18954
law 18959
subst 18957 18953 18924 18958 18960
spec 12943 64 12944
subst 18952 18954 18925 18961 18962
refl 18948
law 18964
subst 18951 18947 18925 18963 18965
+ 18921 1
+ 1281 143
= 18967 18968
+ 6718 5
+ 18970 1
= 18971 15421
all 18972
spec 23 1323 1977
spec 18973 127 18974
spec 18969 18840 18975
subst 18923 18948 18926 18966 18976
subst 18923 18926 18834 18946 18977
+ 18832 16187
+ 18921 16887
= 18980 18967
= 16887 1
= 16887 59
subst 18983 6 5454 5550 18784
subst 18982 18847 18840 18897 18984
refl 18979
law 18986
subst 18981 16187 18840 18985 18987
= 18806 18793
= 18805 1
= 18805 1115
subst 18991 6 5454 5550 18823
subst 18990 18848 18832 18882 18992
refl 18790
law 18994
subst 18989 18731 18832 18993 18995
subst 18807 18979 18920 18988 18996
subst 18807 18920 18834 18978 18997
subst 18807 18834 18808 18919 18998
subst 18807 18808 18791 18831 18999
mp 18792 18804 19000
mp 18764 18789 19001
mp 11698 1977 19002
intro 19003
gen 19004
mp 131 1977 19005
intro 19006
dne 19007
intro 19008
intro 19009
gen 19010
gen 19011
gen 19012
mp 242 18763 19013
intro 19014
+ 5 208
= 19016 0
= 208 0
imp 19017 19018
imp 232 19019
all 19020
= 14997 0
imp 19022 8252
ind 232
mp 19023 19024 8268
= 9 0
nz 8
law 19027
= 1592 1
+ 17 6
= 1 19030
addS 5 1
law 19032
refl 19016
law 19034
subst 19031 19016 9 19033 19035
subst 19029 19016 0 1977 19036
mp 19026 19028 19037
intro 19038
dne 19039
intro 19040
intro 19041
gen 19042
mp 19021 19025 19043
gen 19044
mp 234 19015 19045
intro 19046
spec 10925 1 10926
spec 7370 5 19048
spec 11251 1 11252
mp 123 19050 1977
mp 202 19051 1977
mp 201 19049 19052
mp 219 19053 1977
mp 10911 10912 19054
intro 19055
dne 19056
intro 19057
intro 19058
gen 19059
gen 19060
mp 230 19047 19061
intro 19062
mp 207 18063 1977
spec 354 1 1977
+ 351 5
= 19066 1
subst 4823 150 17 1977 5313
subst 991 17 150 19068 5218
= 19066 143
+ 51 9135
+ 127 208
+ 142 6
= 1 19073
= 19073 1
+ 127 249
+ 142 5454
= 19077 1
+ 51 128
+ 51 4999
= 19080 249
refl 19079
law 19082
subst 19081 128 9135 18915 19083
spec 5516 1 5522
subst 19078 19079 19071 19084 19085
= 19073 143
refl 19072
law 19088
subst 19087 208 249 15011 19089
subst 19075 19076 19071 19086 19090
subst 19074 19072 19071 19091 19089
+ 5381 1
+ 5442 5
= 19094 1
spec 5453 1 5460
subst 19095 19079 19071 19084 19096
= 19066 13
refl 443
law 19099
subst 19098 442 5381 5483 19100
subst 19067 19093 19071 19097 19101
subst 19067 19071 19072 19092 19102
subst 19070 208 5 10084 19103
subst 19067 150 17 19069 19104
mp 1411 19065 19105
intro 19106
mp 356 1977 19107
intro 19108
gen 19109
mp 211 19064 19110
intro 19111
dne 19112
mp 1414 1977 19113
intro 19114
= 127 128
= 1 5467
refl 5536
law 19118
subst 19117 5536 17 15371 19119
subst 19116 0 1 6416 19120
subst 8000 25 5 1977 19121
mp 37 1977 19122
intro 19123
dne 19124
mp 1414 1977 19125
intro 19126
mp 207 19115 19127
intro 19128
dne 19129
mp 1414 1977 19130
intro 19131
gen 19132
mp 122 1977 19133
intro 19134
dne 19135
intro 19136
intro 19137
gen 19138
gen 19139
mp 226 19063 19140
intro 19141
imp 201 89
= 8 183
imp 19144 89
all 19145
imp 19146 89
imp 19143 19147
all 19148
imp 221 19149
all 19150
imp 112 89
imp 19152 972
all 19153
ind 221
mp 112 1977 8205
intro 19156
dne 19157
intro 19158
gen 19159
mp 19154 19155 19160
spec 190 1 1977
spec 189 17 19162
spec 18726 1 1977
imp 880 17538
spec 190 17 1977
spec 19165 1 19166
mp 136 19167 1977
subst 10922 208 5 10084 19168
mp 1414 1977 19169
intro 19170
mp 564 19164 19171
mp 560 19163 19172
subst 16874 208 5 10084 19173
mp 7272 1977 19174
intro 19175
gen 19176
mp 211 19064 19177
intro 19178
dne 19179
mp 19147 1977 19180
intro 19181
spec 112 6 1977
subst 16808 0 1 6416 19183
mp 19147 1977 19184
intro 19185
mp 207 19182 19186
intro 19187
dne 19188
intro 19189
gen 19190
intro 19191
gen 19192
mp 19151 19161 19193
mp 222 19142 19194
intro 19195
imp 19018 89
= 6 208
imp 19198 89
all 19199
imp 19200 89
imp 19197 19201
imp 213 19202
all 19203
imp 8252 89
= 0 208
imp 19206 89
all 19207
imp 19208 89
imp 19205 19209
ind 213
mp 8252 1977 7394
intro 19212
dne 19213
intro 19214
mp 19210 19211 19215
= 208 208
spec 19199 1 1977
refl 208
law 19219
mp 19217 19218 19220
intro 19221
intro 19222
intro 19223
gen 19224
mp 19204 19216 19225
mp 214 19196 19226
intro 19227
mp 201 19049 1977
spec 125 1 1977
spec 124 5 19230
subst 1010 5 1 1977 4166
mp 1684 19231 19232
mp 219 19229 19233
mp 10911 10912 19234
intro 19235
intro 19236
gen 19237
gen 19238
mp 205 19228 19239
intro 19240
nz 1
law 19242
= 19016 5534
+ 1 6
= 19245 14997
= 6 0
imp 19246 19247
+ 1 183
= 19249 13
= 183 5
imp 19250 19251
all 19252
spec 46 208 1977
spec 19253 0 19254
spec 19248 5 19255
= 19030 1
= 1 5536
refl 5534
law 19259
subst 19258 5534 5 5540 19260
subst 14968 5 5534 19261 1977
+ 17 5454
= 19263 1
spec 5385 1 5391
subst 19264 5456 14965 14975 19265
= 19030 25
subst 19267 208 249 15011 19035
subst 19257 13938 14965 19266 19268
subst 19257 14965 7 14986 19269
subst 19257 7 5534 19262 19270
mp 19244 19256 19271
mp 19018 19243 19272
mp 89 1977 19273
intro 19274
gen 19275
mp 194 1977 19276
intro 19277
dne 19278
intro 19279
gen 19280
mp 197 19241 19281
intro 19282
spec 17080 1 1977
= 5484 208
= 1 150
refl 25
law 19287
subst 19286 25 5 1977 19288
subst 1010 5 25 19289 4166
= 5484 1
+ 51 42
s 25
= 1 4825
= 4825 1
+ 42 51
= 5377 1
+ 1 5512
spec 13939 17 13941
+ 1 5531
= 5394 8
refl 19300
law 19302
subst 19301 5531 5512 15366 19303
+ 5374 1
= 19305 5387
spec 22 17 12494
spec 19306 51 19307
subst 19297 19300 19298 19304 19308
subst 19297 19298 19292 19299 19309
s 42
= 1 5377
+ 42 0
s 19313
= 5418 208
add0 42
law 19316
refl 19314
law 19318
subst 19315 19313 42 19317 19319
addS 42 0
law 19321
subst 19297 19314 19311 19320 19322
refl 19296
law 19324
subst 19312 19296 19311 19323 19325
= 4825 208
refl 19293
law 19328
subst 19327 25 42 9138 19329
subst 19295 19311 19296 19326 19330
subst 19295 19296 19292 19310 19331
subst 19294 19293 19292 19332 19329
= 5441 1
= 5445 249
refl 5384
law 19336
subst 19335 25 42 9138 19337
= 19093 19079
spec 5458 17 5459
spec 19339 1 19340
subst 19334 5384 19292 19338 19341
= 5484 13
refl 184
law 19344
subst 19343 183 5512 15381 19345
subst 19291 14976 19292 19342 19346
subst 19291 19292 19293 19333 19347
subst 19285 25 5 19290 19348
mp 185 19284 19349
intro 19350
mp 17082 1977 19351
intro 19352
gen 19353
mp 122 1977 19354
intro 19355
dne 19356
intro 19357
gen 19358
gen 19359
mp 191 19283 19360
intro 19361
spec 145 1 1977
+ 128 5
= 19364 18
= 9611 128
= 4999 127
imp 19366 19367
= 10301 8
= 10300 5
imp 19369 19370
all 19371
spec 40 128 1977
spec 19372 17 19373
spec 19368 5 19374
+ 4999 17
= 19376 1
+ 1 5374
+ 148 5
= 1 19379
= 19379 1
+ 5378 5
= 19382 1
+ 5 9135
spec 32 127 12798
+ 17 4999
= 19386 25
refl 5387
law 19388
subst 19387 128 9135 18915 19389
spec 5407 1 5411
subst 19383 5387 19384 19390 19391
subst 19383 19384 19378 19385 19392
= 19379 13
refl 174
law 19395
subst 19394 150 5374 5434 19396
subst 19381 19305 19378 19393 19397
subst 19380 174 19378 19398 19396
+ 9135 5
+ 18837 17
= 19401 1
+ 1 150
+ 5 148
= 19404 8
refl 19403
law 19406
subst 19405 150 5374 5434 19407
+ 18837 1
= 19409 12942
spec 22 127 12494
spec 19410 5 19411
subst 19402 19403 19378 19408 19412
= 19376 42
refl 19364
law 19415
subst 19414 128 9135 18915 19416
subst 19377 19400 19378 19413 19417
subst 19377 19378 174 19399 19418
subst 19377 174 18 1977 19419
mp 19365 19375 19420
mp 129 19363 19421
intro 19422
mp 147 1977 19423
intro 19424
gen 19425
mp 177 1977 19426
intro 19427
dne 19428
intro 19429
gen 19430
gen 19431
gen 19432
mp 182 19362 19433
intro 19434
= 17252 161
imp 19436 89
all 19437
imp 19438 89
= 18387 6461
imp 19440 89
all 19441
imp 19442 89
+ 1323 1115
+ 6461 19444
= 19445 161
spec 19441 19444 1977
+ 1281 64
+ 18250 19448
= 19449 5632
= 1 12348
refl 750
law 19452
subst 19451 750 142 1977 19453
subst 4824 142 750 19454 5088
* 12348 5
+ 1281 19456
+ 18250 19457
* 12348 1
= 19458 19459
= 1 4999
refl 128
law 19462
subst 19461 128 17 1977 19463
subst 991 17 128 19464 5218
= 19458 1
+ 1323 6718
+ 5807 19467
+ 64 19468
* 750 128
* 12348 4999
= 1 19471
= 19471 1
+ 5 421
* 19474 9135
+ 17 782
* 19476 18837
= 19477 1
+ 64 1323
+ 5807 6718
+ 19479 19480
+ 1316 1281
+ 6110 6820
+ 19482 19483
= 19484 1
+ 1323 19480
+ 64 19486
+ 1281 19483
+ 1316 19488
= 19489 13171
+ 1281 12426
+ 6110 14439
= 19491 19492
spec 15425 5807 15426
spec 19493 6718 19494
refl 19487
law 19496
subst 19490 19486 19468 19495 19497
+ 19482 1
= 19499 18937
spec 13286 1323 13287
spec 19500 19480 19501
subst 19485 19487 19469 19498 19502
* 5 9135
* 421 9135
+ 19504 19505
* 17 18837
* 782 18837
+ 19507 19508
= 19509 1
+ 19479 19505
+ 19482 19508
= 19512 19499
= 19508 1
+ 1083 6461
+ 6977 18250
= 19516 1
+ 5807 6461
+ 6110 18250
= 19519 12426
spec 6229 127 6230
refl 19518
law 19522
subst 19520 6461 6718 19521 19523
+ 1 18250
= 19516 19525
refl 19515
law 19527
subst 19526 1083 5807 13006 19528
subst 19517 19518 19480 19524 19529
* 782 8
+ 6977 5919
= 19531 19532
spec 9902 1 9903
spec 19533 127 19534
subst 19514 19515 19480 19530 19535
refl 19511
law 19537
subst 19513 19505 19480 19536 19538
+ 1 19508
= 19509 19540
= 19507 1
+ 59 1323
+ 69 1281
= 19544 15253
refl 19543
law 19546
subst 19545 59 64 14495 19547
spec 12559 1 12560
spec 72 127 19549
subst 19542 19543 19479 19548 19550
refl 19506
law 19552
subst 19541 19504 19479 19551 19553
subst 19510 19511 19481 19539 19554
* 19476 1
+ 70 5919
= 19556 19557
* 150 1
+ 496 59
= 19559 19560
all 19561
spec 80 5 1977
spec 19562 421 19563
spec 19558 9135 19564
subst 19478 19506 19481 19555 19565
subst 19478 19481 19469 19503 19566
* 19474 128
* 19476 4999
= 19569 19556
refl 19568
law 19571
subst 19570 128 9135 18915 19572
* 1 4999
= 19471 19574
spec 9205 5 9206
refl 19470
law 19577
subst 19575 750 19474 19576 19578
subst 19473 19568 19475 19573 19579
subst 19473 19475 19469 19567 19580
subst 19472 19470 19469 19581 19578
+ 5807 1323
+ 64 19583
+ 6718 19584
+ 6110 1281
+ 1316 19586
+ 6820 19587
= 19588 1
+ 6718 19583
+ 64 19590
+ 6820 19586
+ 1316 19592
= 19593 13171
= 19592 1
+ 6718 1323
+ 5807 19596
+ 6820 1281
+ 6110 19598
= 19599 12426
+ 6820 1
+ 1 6820
= 19601 19602
spec 15 6718 1977
spec 19603 1323 19604
refl 19597
law 19606
subst 19600 19596 19467 19605 19607
+ 6820 12426
+ 6110 19601
= 19609 19610
+ 6929 8
+ 6929 1
+ 5 19613
= 19612 19614
all 19615
spec 34 6718 1977
spec 19616 5807 19617
spec 19611 1323 19618
subst 19595 19597 19468 19608 19619
refl 19591
law 19621
subst 19594 19590 19468 19620 19622
+ 6820 13171
+ 1316 19601
= 19624 19625
spec 19616 64 19617
spec 19626 19583 19627
subst 19589 19591 19469 19623 19628
* 750 1
+ 1323 19630
+ 6718 19631
+ 6820 19457
= 19633 19601
= 19457 1
+ 64 5807
+ 1323 19636
+ 1316 6110
+ 1281 19638
= 19639 1
+ 1323 5807
+ 64 19641
+ 1281 6110
+ 1316 19643
= 19644 13171
spec 15254 5807 15255
refl 19642
law 19647
subst 19645 19641 19583 19646 19648
spec 18938 5807 18939
subst 19640 19642 19584 19649 19650
= 19457 14439
= 19456 1
* 19474 1
* 19476 5
= 19655 1
+ 59 1083
+ 69 6977
= 19658 1
+ 64 1083
+ 1316 6977
= 19661 13171
refl 19660
law 19663
subst 19662 1083 5807 13006 19664
= 19658 9871
refl 19657
law 19667
subst 19666 59 64 14495 19668
subst 19659 19660 19636 19665 19669
spec 19558 1 19564
subst 19656 19657 19636 19670 19671
= 19456 64
refl 19630
law 19674
subst 19673 750 19474 19576 19675
subst 19653 19654 19636 19672 19676
refl 19631
law 19678
subst 19652 19630 19636 19677 19679
subst 19635 19637 19584 19651 19680
refl 19632
law 19682
subst 19634 19631 19584 19681 19683
+ 1 19457
= 19458 19685
+ 6461 19631
refl 19687
law 19688
subst 19686 6461 6718 19521 19689
subst 19466 19632 19585 19684 19690
subst 19466 19585 19469 19629 19691
subst 19466 19469 19470 19582 19692
subst 19460 128 17 19465 19693
subst 19450 750 142 19455 19694
mp 19446 19447 19695
intro 19696
mp 19443 1977 19697
intro 19698
gen 19699
mp 131 1977 19700
intro 19701
dne 19702
mp 19439 1977 19703
intro 19704
gen 19705
mp 146 1977 19706
intro 19707
dne 19708
intro 19709
intro 19710
gen 19711
gen 19712
gen 19713
gen 19714
mp 173 19435 19715
intro 19716
+ 421 127
+ 19718 1
= 19719 148
imp 19720 89
all 19721
imp 19722 89
+ 782 142
+ 19724 1
= 19725 19718
imp 19726 89
all 19727
imp 19728 89
+ 19718 8
= 19730 148
spec 19727 8 1977
+ 19724 18
= 19733 9135
+ 12348 1
= 19733 19735
= 19733 1
+ 127 421
+ 5 19738
+ 1 19739
+ 750 128
+ 12348 4999
= 1 19742
= 19742 1
+ 19474 9135
+ 19476 18837
= 19746 1
+ 1 19738
+ 5 19748
spec 32 19738 12798
+ 421 9135
+ 5 19751
+ 782 18837
+ 17 19753
= 19754 25
= 19753 1
+ 1 19718
+ 5 19724
= 19758 8
spec 9205 127 9206
refl 19757
law 19761
subst 19759 19718 19738 19760 19762
+ 789 8
+ 5 5091
= 19764 19765
all 19766
spec 34 421 1977
spec 19767 1 19768
spec 9092 127 19769
subst 19756 19757 19748 19763 19770
refl 19752
law 19772
subst 19755 19751 19748 19771 19773
+ 19476 1
+ 17 3947
= 19775 19776
spec 5409 421 5410
spec 19777 9135 19778
subst 19747 19752 19749 19774 19779
subst 19747 19749 19740 19750 19780
+ 19474 128
+ 19476 4999
= 19783 19775
refl 19782
law 19785
subst 19784 128 9135 18915 19786
+ 1 4999
= 19742 19788
refl 19741
law 19790
subst 19789 750 19474 19576 19791
subst 19744 19782 19745 19787 19792
subst 19744 19745 19740 19781 19793
subst 19743 19741 19740 19794 19791
+ 19738 13
+ 142 782
+ 19797 9553
= 19798 1
+ 1 19474
+ 127 19800
+ 5 19476
+ 142 19802
= 19803 1
+ 127 19474
+ 1 19805
+ 142 19476
+ 5 19807
= 19808 8
+ 142 25
= 19810 5406
spec 5520 5 5521
spec 19811 421 19812
refl 19806
law 19814
subst 19809 19805 19739 19813 19815
spec 12943 19474 12944
subst 19804 19806 19740 19816 19817
+ 421 13
+ 127 19819
+ 782 9553
+ 142 19821
= 19822 143
= 19821 1
+ 1 750
+ 5 12348
= 19826 8
refl 19825
law 19828
subst 19827 750 19474 19576 19829
spec 9092 5 19769
subst 19824 19825 19800 19830 19831
refl 19820
law 19833
subst 19823 19819 19800 19832 19834
+ 19797 1
+ 142 3947
= 19836 19837
= 9622 5517
all 19839
spec 23 127 1977
spec 19840 421 19841
spec 19838 13 19842
subst 19799 19820 19801 19835 19843
subst 19799 19801 19740 19818 19844
+ 19738 8
+ 19797 18
= 19847 19836
refl 19846
law 19849
subst 19848 8 13 9575 19850
+ 1 18
= 19733 19852
refl 19730
law 19854
subst 19853 19718 19738 19760 19855
subst 19737 19846 19796 19851 19856
subst 19737 19796 19740 19845 19857
subst 19737 19740 19741 19795 19858
subst 19736 128 17 19465 19859
subst 19734 750 142 19455 19860
mp 19731 19732 19861
intro 19862
mp 19729 1977 19863
intro 19864
gen 19865
mp 131 1977 19866
intro 19867
dne 19868
mp 19723 1977 19869
intro 19870
gen 19871
mp 146 1977 19872
intro 19873
dne 19874
intro 19875
intro 19876
gen 19877
gen 19878
gen 19879
gen 19880
mp 160 19717 19881
intro 19882
= 12941 17
spec 6501 8 1977
+ 421 18
= 19886 1
= 19886 13
= 1 10300
subst 19889 4999 127 1977 10472
subst 5121 127 4999 19890 17394
+ 1 18837
+ 10300 5
= 1 19893
= 19893 1
+ 10669 5
= 19896 1
+ 5 5398
spec 32 142 12798
+ 17 750
= 19900 25
spec 8846 1 8847
refl 12942
law 19903
subst 19901 143 5398 19902 19904
+ 10669 1
+ 17 3900
= 19906 19907
spec 5409 142 5410
spec 19908 1 19909
subst 19897 12942 19898 19905 19910
subst 19897 19898 19892 19899 19911
= 19893 13
spec 8846 5 8847
refl 9611
law 19915
subst 19913 4999 18837 19914 19916
subst 19895 19409 19892 19912 19917
subst 19894 9611 19892 19918 19916
+ 142 13
+ 421 9553
= 19921 1
+ 5 10300
= 19923 8
refl 19788
law 19925
subst 19924 4999 18837 19914 19926
spec 9093 1 9094
spec 5519 5 19928
subst 19922 19788 19892 19927 19929
= 19886 3900
refl 12941
law 19932
subst 19931 8 13 9575 19933
subst 19887 19920 19892 19930 19934
subst 19887 19892 9611 19919 19935
subst 19888 4999 127 19891 19936
subst 19887 128 17 19465 19937
mp 19884 19885 19938
intro 19939
mp 6503 1977 19940
intro 19941
gen 19942
mp 131 1977 19943
intro 19944
dne 19945
mp 12035 1977 19946
intro 19947
gen 19948
mp 131 1977 19949
intro 19950
dne 19951
intro 19952
intro 19953
gen 19954
gen 19955
gen 19956
mp 141 19883 19957
intro 19958
= 5534 1
spec 121 0 1977
= 5536 1
subst 19962 5 1 1977 5540
mp 19960 19961 19963
intro 19964
intro 19965
gen 19966
gen 19967
mp 126 19959 19968
intro 19969
= 14992 208
spec 115 51 1977
subst 1681 208 249 15011 19220
subst 14996 249 208 19973 14994
mp 19971 19972 19974
intro 19975
gen 19976
mp 118 19970 19977
intro 19978
spec 110 1 1977
mp 3 19980 7949
intro 19981
gen 19982
mp 113 19979 19983
intro 19984
= 14997 1
spec 105 0 1977
mp 19986 19987 15001
intro 19988
gen 19989
mp 108 19985 19990
intro 19991
* 1 0
= 19993 0
spec 100 0 1977
mul0 1
law 19996
mp 19994 19995 19997
intro 19998
gen 19999
mp 103 19992 20000
intro 20001
spec 95 1 1977
mp 56 20003 13067
intro 20004
gen 20005
mp 98 20002 20006
intro 20007
spec 90 51 1977
mp 53 20009 12604
intro 20010
gen 20011
mp 93 20008 20012
intro 20013
* 69 208
* 17 236
= 20015 20016
imp 84 20017
all 20018
* 59 0
* 5 19993
= 20020 20021
ind 84
* 69 0
= 20024 1
= 7740 70
= 1 8254
refl 19993
law 20028
subst 20027 19993 0 19997 20029
subst 20026 0 19993 20030 18570
= 1 7740
subst 20032 8254 0 18567 18570
subst 5886 8254 20021 20031 20033
mul0 59
law 20035
subst 20025 0 20021 20034 20036
mp 20022 20023 20037
* 289 6
= 20039 1
+ 82 69
* 289 5
+ 20042 289
= 20043 1
+ 83 69
+ 15666 289
= 20046 1
+ 59 5
* 17 20048
+ 69 17
* 127 20050
= 20051 496
= 1 18811
mulS 5 1
law 20054
refl 236
law 20056
subst 20053 236 20048 20055 20057
refl 20049
law 20059
subst 20052 20048 236 20058 20060
= 1 20051
* 127 273
+ 15666 496
= 20063 20064
spec 13351 59 13352
spec 20065 5 20066
subst 20062 20049 20045 20067 20060
subst 20047 20049 20016 20061 20068
= 20043 14781
refl 20041
law 20071
subst 20070 82 83 1977 20072
subst 20044 20045 20016 20069 20073
mulS 69 1
law 20075
subst 20040 20041 20016 20074 20076
intro 20077
gen 20078
mp 20019 20038 20079
gen 20080
gen 20081
mp 87 20014 20082
intro 20083
* 9585 5
= 20085 1
* 1 18
* 5 9585
= 20088 1
+ 5630 64
+ 1323 1316
= 20091 1
+ 70 64
+ 163 1316
= 20094 478
spec 66 1 1977
spec 65 5 20096
refl 20093
law 20098
subst 20095 64 59 20097 20099
= 20091 18891
spec 65 17 20096
refl 20090
law 20103
subst 20101 5630 70 20102 20104
subst 20092 20093 77 20100 20105
* 5 128
+ 1323 59
= 20107 20108
spec 73 17 12596
spec 20109 5 20110
subst 20089 20090 77 20106 20111
* 9585 1
* 1 9585
= 20113 20114
spec 66 18 1977
spec 20115 1 20116
subst 20086 20087 77 20112 20117
gen 20118
gen 20119
gen 20120
mp 81 20084 20121
intro 20122
* 17 19016
+ 69 235
= 20124 20125
imp 72 20126
all 20127
* 5 14997
+ 59 8254
= 20129 20130
ind 72
* 17 5534
= 20133 1
= 18550 273
subst 20135 0 8254 20033 18557
= 1 18550
add0 59
law 20138
subst 20137 18540 59 20139 18557
subst 18520 18540 20130 20136 20140
= 20133 70
refl 20129
law 20143
subst 20142 14997 1 15001 20144
subst 20134 59 20130 20141 20145
mp 20131 20132 20146
* 127 19030
= 20148 1
* 17 9
* 127 1592
= 20151 1
+ 68 17
* 127 18
+ 20154 127
= 20155 1
+ 71 17
+ 289 163
+ 20158 127
= 20159 1
+ 70 17
+ 69 20161
+ 163 127
+ 289 20163
= 20164 290
mulS 17 1
law 20166
subst 18732 235 20161 20167 18734
refl 20162
law 20169
subst 20165 20161 235 20168 20170
+ 20158 1
+ 289 478
= 20172 20173
+ 8003 1
+ 448 8
= 20175 20176
all 20177
spec 23 69 1977
spec 20178 70 20179
spec 20174 17 20180
subst 20160 20162 20125 20171 20181
= 20155 9135
refl 20153
law 20184
subst 20183 68 71 1977 20185
subst 20156 20157 20125 20182 20186
mulS 17 8
law 20188
subst 20152 20153 20125 20187 20189
= 20148 496
refl 20124
law 20192
subst 20191 19016 9 19033 20193
subst 20149 20150 20125 20190 20194
intro 20195
gen 20196
mp 20128 20147 20197
gen 20198
gen 20199
mp 75 20123 20200
intro 20201
= 236 16514
imp 65 20203
all 20204
= 19993 48
ind 65
= 8254 1
subst 20208 0 48 17398 19997
mp 20206 20207 20209
= 18811 1
= 20050 1
+ 64 5
* 6 17
= 1 20214
spec 62 1 1977
spec 61 5 20216
refl 16514
law 20218
subst 20215 16514 20213 20217 20219
= 20050 42
refl 20048
law 20222
subst 20221 59 64 1977 20223
subst 20212 20213 16514 20220 20224
subst 20211 20048 16514 20225 20055
intro 20226
gen 20227
mp 20205 20210 20228
gen 20229
mp 67 20202 20230
intro 20231
* 6 208
+ 236 208
= 20233 20234
imp 61 20235
all 20236
+ 19993 0
= 16632 20238
ind 61
= 16636 1
+ 8254 0
= 1 20242
add0 19993
law 20244
refl 20238
law 20246
subst 20243 20238 19993 20245 20247
subst 5886 19993 20238 20248 20030
subst 20241 0 20238 20249 16640
mp 20239 20240 20250
* 183 6
= 20252 1
+ 15218 183
= 20254 1
+ 60 6
+ 69 5
+ 20257 183
= 20258 1
+ 60 5
s 20260
+ 20257 17
s 20262
= 20263 1
+ 20048 1
s 20265
+ 20050 5
s 20267
= 20268 1
+ 20048 208
+ 20050 6
= 20271 19245
refl 20270
law 20273
subst 20272 20048 236 20058 20274
= 1 20271
addS 20048 1
law 20277
subst 20276 20270 20266 20278 20274
subst 20269 20270 20234 20275 20279
= 20263 208
+ 20257 1
+ 273 5
= 20282 20283
+ 720 1
+ 290 5
= 20285 20286
all 20287
spec 29 59 1977
spec 20288 1 20289
spec 20284 5 20290
refl 20261
law 20292
subst 20281 20260 20265 20291 20293
subst 20264 20266 20234 20280 20294
addS 60 5
law 20296
subst 20259 20261 20234 20295 20297
= 20254 19249
subst 20299 58 60 1977 16762
subst 20255 20256 20234 20298 20300
mulS 6 1
law 20302
subst 20253 16760 20234 20301 20303
intro 20304
gen 20305
mp 20237 20251 20306
gen 20307
mp 63 20232 20308
intro 20309
= 5897 208
imp 56 20311
all 20312
* 51 0
= 20314 0
ind 56
mul0 51
law 20317
mp 20315 20316 20318
* 51 6
= 20320 1
+ 55 51
+ 12991 51
= 20323 1
+ 55 0
s 20325
+ 12991 0
s 20327
= 20328 1
s 55
s 12991
= 20331 208
refl 20330
law 20333
subst 20332 55 1 1977 20334
= 20328 208
add0 55
law 20337
refl 20326
law 20339
subst 20336 20325 55 20338 20340
subst 20329 20330 208 20335 20341
addS 55 0
law 20343
subst 20324 20326 208 20342 20344
mulS 51 1
law 20346
subst 20321 20322 208 20345 20347
intro 20348
gen 20349
mp 20313 20319 20350
mp 57 20310 20351
intro 20352
= 6593 1
+ 19993 1
+ 8254 5
= 20356 1
= 20356 13
refl 20355
law 20359
subst 20358 19993 0 19997 20360
subst 20357 2 1 7949 20361
mulS 1 0
law 20363
subst 20354 20355 1 20362 20364
gen 20365
mp 54 20353 20366
intro 20367
* 0 208
= 20369 0
imp 49 20370
all 20371
* 0 0
= 20373 0
ind 49
mul0 0
law 20376
mp 20374 20375 20377
* 0 6
= 20379 1
+ 48 0
+ 7952 0
= 20382 1
add0 48
law 20384
subst 20383 48 0 1977 20385
mulS 0 1
law 20387
subst 20380 20381 0 20386 20388
intro 20389
gen 20390
mp 20372 20378 20391
mp 50 20368 20392
intro 20393
= 128 25
imp 20395 11698
= 143 8
imp 20397 8018
all 20398
spec 40 17 1977
spec 20399 5 20400
spec 20396 1 20401
= 150 1
= 5374 1
spec 14 5 14993
subst 20404 13 8 20405 1977
subst 20403 42 8 20406 9138
mp 36 20402 20407
intro 20408
gen 20409
gen 20410
gen 20411
mp 47 20394 20412
intro 20413
+ 17 208
= 20415 19016
imp 20416 37
imp 38 20417
all 20418
= 5534 14997
imp 20420 119
ind 38
subst 19962 14997 1 15001 1977
subst 465 5534 1 20423 19261
intro 20424
mp 20421 20422 20425
= 19293 9
inj 25 8
law 20428
= 5551 1
subst 20430 19016 9 19033 1977
= 1 5551
addS 17 1
law 20433
refl 20415
law 20435
subst 20432 20415 19293 20434 20436
subst 19295 20415 9 20431 20437
mp 20427 20429 20438
mp 36 1977 20439
intro 20440
intro 20441
gen 20442
mp 20419 20426 20443
gen 20444
gen 20445
mp 41 20414 20446
intro 20447
+ 127 18
= 20449 1
+ 9585 5
= 20451 1
+ 9553 1
+ 9676 1
= 20454 13198
spec 5409 17 5410
spec 20455 1 20456
= 20451 13
spec 9136 5 9137
refl 19
law 20460
subst 20458 18 9553 20459 20461
subst 20452 20453 31 20457 20462
= 1 20451
+ 9585 1
= 20465 13197
spec 13221 5 13222
spec 20466 1 20467
subst 20464 19 20 20468 20461
subst 20450 19 31 20463 20469
gen 20470
gen 20471
gen 20472
mp 35 20448 20473
intro 20474
+ 17 13
+ 150 17
= 1 20477
spec 13221 1 13222
spec 5408 5 20479
refl 26
law 20481
subst 20478 26 20476 20480 20482
= 20449 128
refl 20
law 20485
subst 20484 8 13 9575 20486
subst 20450 20476 26 20483 20487
subst 20452 20 26 20488 20468
gen 20489
gen 20490
gen 20491
mp 30 20475 20492
intro 20493
+ 18 208
+ 17 19016
= 20495 20496
imp 21 20497
all 20498
+ 8 0
+ 5 14997
= 20500 20501
ind 21
+ 18 0
= 20504 1
= 18 25
= 1 5534
refl 14997
law 20508
subst 20507 14997 1 15001 20509
refl 8
law 20511
subst 20506 1 14997 20510 20512
add0 8
law 20514
subst 20505 8 20501 20513 20515
mp 20502 20503 20516
+ 9585 6
= 20518 1
s 19
s 20451
= 20521 1
s 20
s 20449
= 20524 1
+ 17 9
+ 127 1592
= 20527 128
refl 20526
law 20529
subst 20528 9 19016 19036 20530
= 1 20527
addS 17 8
law 20533
subst 20532 20526 20523 20534 20530
subst 20525 20526 20496 20531 20535
= 20521 208
refl 20520
law 20538
subst 20537 19 20 1977 20539
subst 20522 20523 20496 20536 20540
addS 18 1
law 20542
subst 20519 20520 20496 20541 20543
intro 20544
gen 20545
mp 20499 20517 20546
gen 20547
gen 20548
mp 24 20494 20549
intro 20550
= 19016 14960
imp 14 20552
all 20553
= 14997 2
ind 14
= 1 9612
refl 2
law 20558
subst 20557 2 1 7949 20559
subst 19960 1 2 20560 15001
mp 20555 20556 20561
s 13
= 1 14963
spec 11 1 1977
spec 10 5 20565
subst 20564 14960 20563 20566 15013
= 1592 208
refl 9
law 20569
subst 20568 8 13 1977 20570
subst 19029 20563 14960 20567 20571
subst 19257 9 14960 20572 19033
intro 20573
gen 20574
mp 20554 20562 20575
gen 20576
mp 16 20551 20577
intro 20578
+ 6 208
s 19016
= 20580 20581
imp 10 20582
all 20583
+ 208 0
= 20585 14998
ind 10
+ 6 0
= 20588 1
subst 19198 1 14997 20510 19220
add0 208
law 20591
subst 20589 208 14998 20590 20592
mp 20586 20587 20593
+ 183 6
= 20595 1
s 7
s 14966
= 20598 1
s 9
s 1592
= 20601 208
refl 20600
law 20603
subst 20602 9 19016 19036 20604
= 20598 208
refl 20597
law 20607
subst 20606 7 9 1977 20608
subst 20599 20600 20581 20605 20609
addS 6 1
law 20611
subst 20596 20597 20581 20610 20612
intro 20613
gen 20614
mp 20584 20594 20615
gen 20616
mp 12 20579 20617
intro 20618
+ 0 208
= 20620 208
imp 3 20621
all 20622
+ 0 0
= 20624 0
ind 3
add0 0
law 20627
mp 20625 20626 20628
+ 0 6
= 20630 1
s 2
s 9612
= 20633 208
refl 20632
law 20635
subst 20634 2 1 1977 20636
addS 0 1
law 20638
subst 20631 20632 208 20637 20639
intro 20640
gen 20641
mp 20623 20629 20642
mp 4 20619 20643"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n3) → False)) → False) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) → ((((((((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) → ((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0)) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n0 * n1)) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n0 * n1)) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n0 * n2)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n0 * n2)) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 * n1)) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n0 * n1)) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((n0 * n3) = n2) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n1)) + n3) = (n0 * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n11)) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n13 + n14))) → False)) → False) → False)) → False))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n13 + n14))) → False)) → False) → False)) → False))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → ((((n12 = n9) → (n14 = (Nat.succ n13))) → ((((n12 = n9) → False) → (n14 = n13)) → False)) → False))))))) → (n11 = (Nat.succ n10)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n17 : Nat, ((n7 = ((n17 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n15) * n8))) → False)) → False) → (((∀ n17 : Nat, ((n7 = ((n17 * (Nat.succ ((Nat.succ n15) * n8))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n15) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ n15) * n10))) + n6)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n15) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n15) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n17) * n8))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n17) * n12))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n8))) + (n18 + n19))) → False)) → False) → False)) → False))))))) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n15) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n17) * n10))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n10))) + (n18 + n19))) → False)) → False) → False)) → False))))))) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n15) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n17) * n12))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n19)) → False)) → False) → False)) → False) → ((((n17 = n16) → (n19 = (Nat.succ n18))) → ((((n17 = n16) → False) → (n19 = n18)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n3 = n2)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) ∧ (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n3)) → (((n1 * n2) = n0) → (((n3 * n4) = n0) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n2) = n0) → ((n2 * n1) = n0))))) ∧ ((((((Nat.succ 0) = 0) → ((Nat.succ 0) = 0)) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) → (∃ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) ∧ ((((Nat.succ 0) * (Nat.succ 0)) + n0) = (Nat.succ 0)))))) ∧ (((Nat.succ 0) * (Nat.succ 0)) = (Nat.succ 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n0 * n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = (n0 * n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = (n0 * n2))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = (n0 * n2))) → (∃ n4 : Nat, ((n3 * n4) = n0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 * n1))) → (((∃ n3 : Nat, ((n0 * n3) = (n0 * n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, ((n3 * n4) = n0))))))) → (∃ n3 : Nat, (((n0 * n3) = n2) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (∃ n3 : Nat, ((n2 * n3) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n1)) + n3) = (n0 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n13 + n14))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n13 + n14))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → (((n12 = n9) → (n14 = (Nat.succ n13))) ∧ (((n12 = n9) → False) → (n14 = n13))))))))) → (n11 = (Nat.succ n10)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n17 : Nat, (n7 = ((n17 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n15) * n8)))) ∧ (∃ n17 : Nat, (n7 = ((n17 * (Nat.succ ((Nat.succ n15) * n8))) + n5)))) ∧ (((∃ n17 : Nat, (((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n15) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ n15) * n10))) + n6)))) ∧ ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n15)) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n15)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n17) * n8))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n17) * n12))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n8))) + (n18 + n19))))))))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n15)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n17) * n10))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n10))) + (n18 + n19))))))))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n15)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n17) * n12))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n19)))) → (((n17 = n16) → (n19 = (Nat.succ n18))) ∧ (((n17 = n16) → False) → (n19 = n18)))))))))))))))))))))))))))))))) → (n3 = n2)))))))))))))))))))))))) :=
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
