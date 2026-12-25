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
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
= 208 4
imp 840 10
all 841
imp 842 10
= 374 107
imp 844 10
all 845
imp 846 10
imp 847 10
imp 194 848
imp 401 849
all 850
imp 851 10
imp 843 852
imp 853 10
imp 854 10
imp 476 855
imp 856 10
= 374 4
imp 858 10
all 859
imp 860 10
imp 861 10
imp 485 862
imp 401 863
all 864
imp 865 10
imp 378 866
imp 867 10
imp 868 10
imp 401 869
imp 870 10
= 196 4
imp 872 10
imp 194 873
imp 874 10
imp 875 10
all 876
imp 877 10
imp 190 878
imp 879 10
imp 185 880
imp 881 10
+ 14 2
= 883 6
imp 884 10
all 885
imp 886 10
imp 882 887
imp 871 888
imp 857 889
all 890
all 891
all 892
all 893
+ 5 2
= 895 0
imp 896 10
all 897
imp 898 10
* 5 26
s 900
= 25 901
imp 902 10
all 903
imp 904 10
* 2 901
+ 906 14
= 33 907
imp 908 10
all 909
imp 910 10
imp 911 10
imp 905 912
imp 913 10
+ 348 2
= 915 40
imp 916 10
all 917
imp 918 10
= 32 534
imp 920 10
all 921
imp 922 10
+ 539 6
= 158 924
imp 925 10
all 926
imp 927 10
imp 928 10
imp 923 929
imp 930 10
imp 931 887
imp 167 932
imp 919 933
all 934
all 935
all 936
imp 937 887
imp 344 938
imp 914 939
imp 317 940
imp 899 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
imp 949 10
imp 894 950
imp 951 10
imp 952 10
imp 839 953
imp 954 10
imp 955 10
imp 680 956
imp 957 10
imp 958 10
imp 625 959
imp 960 10
imp 961 10
imp 614 962
imp 963 10
imp 964 10
imp 525 965
imp 966 10
imp 967 10
imp 507 968
imp 969 10
imp 970 10
imp 472 971
imp 972 10
imp 973 10
imp 435 974
imp 975 10
imp 976 10
imp 416 977
imp 978 10
imp 979 10
imp 391 980
imp 981 10
imp 982 10
imp 283 983
imp 984 10
imp 985 10
imp 81 986
imp 987 10
= 186 627
imp 989 10
all 990
imp 991 10
+ 632 82
= 14 993
imp 994 10
all 995
imp 996 10
imp 997 10
imp 992 998
imp 999 10
= 374 33
imp 1001 10
all 1002
imp 1003 10
imp 378 514
imp 1004 1005
all 1006
s 31
+ 1008 2
= 1009 646
imp 1010 10
all 1011
imp 1012 10
+ 651 31
= 4 1014
imp 1015 10
all 1016
imp 1017 10
imp 1018 10
imp 1013 1019
imp 1020 10
imp 1007 1021
imp 1007 10
= 32 646
imp 1024 10
all 1025
imp 1026 10
+ 651 6
= 4 1028
imp 1029 10
all 1030
imp 1031 10
imp 1032 10
imp 1027 1033
imp 1034 10
imp 1023 1035
imp 1036 10
imp 1022 1037
imp 1038 10
imp 64 1039
imp 30 1040
all 1041
all 1042
imp 1043 664
imp 1044 10
imp 1045 10
imp 1000 1046
imp 1047 10
imp 1048 10
all 1049
imp 1050 10
imp 1051 10
all 1052
imp 1053 10
imp 1054 10
all 1055
imp 1056 10
all 1057
* 40 33
= 25 1059
imp 1060 10
all 1061
imp 1062 10
* 151 40
= 374 1064
imp 1065 10
all 1066
imp 1067 10
imp 1068 1005
all 1069
imp 1070 1021
imp 1070 10
imp 1072 1035
imp 1073 10
imp 1071 1074
imp 1075 10
imp 64 1076
imp 1063 1077
all 1078
all 1079
* 26 107
s 1081
* 1082 6
s 1083
= 895 1084
imp 1085 10
all 1086
imp 1087 10
* 2 1084
+ 1089 4
= 14 1090
imp 1091 10
all 1092
imp 1093 10
imp 1094 10
imp 1088 1095
imp 1096 10
imp 1097 10
imp 1080 1098
imp 1099 10
imp 1100 10
imp 1000 1101
imp 1102 10
imp 1103 10
all 1104
imp 1105 10
imp 1106 10
all 1107
imp 1108 10
= 374 40
imp 1110 10
all 1111
imp 1112 10
imp 1113 1005
all 1114
imp 1115 1021
imp 1115 10
imp 1117 1035
imp 1118 10
imp 1116 1119
imp 1120 10
imp 64 1121
imp 776 1122
all 1123
all 1124
imp 1125 795
imp 1126 10
imp 1127 10
imp 1000 1128
imp 1129 10
imp 1130 10
all 1131
imp 1132 10
imp 1133 10
all 1134
imp 1135 10
* 0 2
= 6 1137
imp 1136 1138
imp 1109 1139
all 1140
all 1141
imp 212 1142
imp 532 1143
all 1144
all 1145
imp 212 10
= 25 1064
imp 1148 10
all 1149
imp 1150 10
* 158 151
= 374 1152
imp 1153 10
all 1154
imp 1155 10
imp 1156 1005
all 1157
imp 1158 1021
imp 1158 10
imp 1160 1035
imp 1161 10
imp 1159 1162
imp 1163 10
imp 64 1164
imp 1151 1165
all 1166
all 1167
+ 216 2
* 33 26
s 1170
* 1171 6
s 1172
= 1169 1173
imp 1174 10
all 1175
imp 1176 10
* 2 1173
+ 1178 107
= 14 1179
imp 1180 10
all 1181
imp 1182 10
imp 1183 10
imp 1177 1184
imp 1185 10
imp 1186 10
imp 1168 1187
imp 1188 10
imp 1189 10
imp 1000 1190
imp 1191 10
imp 1192 10
all 1193
imp 1194 10
imp 1195 10
all 1196
imp 1197 10
= 186 107
imp 1199 10
all 1200
imp 1201 10
+ 83 6
= 1203 4
imp 1202 1204
+ 107 2
= 1206 83
imp 1207 10
all 1208
imp 1209 10
imp 1210 183
imp 1211 10
imp 1205 1212
imp 1213 10
= 25 40
imp 1215 10
all 1216
imp 1217 10
= 374 151
imp 1219 10
all 1220
imp 1221 10
imp 1222 1005
all 1223
imp 1224 1021
imp 1224 10
imp 1226 1035
imp 1227 10
imp 1225 1228
imp 1229 10
imp 64 1230
imp 1218 1231
all 1232
all 1233
s 26
* 1235 6
s 1236
= 3 1237
imp 1238 10
all 1239
imp 1240 10
* 2 1237
+ 1242 0
= 14 1243
imp 1244 10
all 1245
imp 1246 10
imp 1247 10
imp 1241 1248
imp 1249 10
imp 1250 10
imp 1234 1251
imp 1252 10
imp 1253 10
imp 1000 1254
imp 1255 10
imp 1256 10
all 1257
imp 1258 10
imp 1259 10
all 1260
imp 1261 10
= 14 374
imp 1262 1263
imp 1214 1264
imp 1198 1265
all 1266
all 1267
all 1268
imp 1147 1269
imp 532 1270
all 1271
all 1272
= 25 83
imp 1274 10
all 1275
imp 1276 10
= 374 83
imp 1278 10
all 1279
imp 1280 10
imp 1281 1005
all 1282
imp 1283 1021
imp 1283 10
imp 1285 1035
imp 1286 10
imp 1284 1287
imp 1288 10
imp 64 1289
imp 1277 1290
all 1291
all 1292
s 446
= 3 1294
imp 1295 10
all 1296
imp 1297 10
* 2 1294
+ 1299 0
= 14 1300
imp 1301 10
all 1302
imp 1303 10
imp 1304 10
imp 1298 1305
imp 1306 10
imp 1307 10
imp 1293 1308
imp 1309 10
imp 1310 10
imp 1000 1311
imp 1312 10
imp 1313 10
all 1314
imp 1315 10
imp 1316 10
all 1317
imp 1318 10
imp 1319 514
all 1320
= 25 82
imp 1322 10
all 1323
imp 1324 10
= 374 82
imp 1326 10
all 1327
imp 1328 10
imp 1329 1005
all 1330
imp 1331 1021
imp 1331 10
imp 1333 1035
imp 1334 10
imp 1332 1335
imp 1336 10
imp 64 1337
imp 1325 1338
all 1339
all 1340
= 3 627
imp 1342 10
all 1343
imp 1344 10
+ 632 0
= 14 1346
imp 1347 10
all 1348
imp 1349 10
imp 1350 10
imp 1345 1351
imp 1352 10
imp 1353 10
imp 1341 1354
imp 1355 10
imp 1356 10
imp 1000 1357
imp 1358 10
imp 1359 10
all 1360
imp 1361 10
imp 1362 10
all 1363
imp 1364 10
= 2 82
imp 1365 1366
all 1367
imp 1368 10
imp 1321 1369
imp 1370 10
imp 1371 10
imp 1273 1372
imp 1373 10
imp 1374 10
imp 1146 1375
imp 1376 10
imp 1377 10
imp 1058 1378
imp 1379 10
imp 1380 10
imp 988 1381
imp 1382 10"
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
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
= 70 127
imp 2783 89
all 2784
imp 2785 89
imp 527 89
imp 453 2787
imp 1120 2788
all 2789
imp 2790 89
imp 2786 2791
imp 2792 89
imp 2793 89
imp 1221 2794
imp 2795 89
imp 446 123
imp 1120 2797
imp 2796 2798
all 2799
all 2800
all 2801
= 70 142
imp 2803 89
all 2804
imp 2805 89
imp 398 89
imp 453 2807
imp 1120 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
imp 1221 2814
imp 2815 89
imp 409 2787
imp 1120 2817
all 2818
imp 2819 89
imp 446 2820
imp 2821 89
imp 2822 89
imp 1120 2823
imp 2824 89
= 930 142
imp 2826 89
imp 453 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 255 2832
imp 2833 89
imp 928 2834
imp 2835 89
imp 2836 123
imp 2825 2837
imp 2816 2838
all 2839
all 2840
all 2841
all 2842
* 591 542
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 549 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
= 1273 720
imp 2859 89
all 2860
imp 2861 89
= 7 1888
imp 2863 89
all 2864
imp 2865 89
+ 1893 5
= 903 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 123
imp 912 2875
imp 2862 2876
all 2877
all 2878
all 2879
imp 2880 123
imp 1068 2881
imp 2858 2882
imp 750 2883
imp 1294 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
imp 2892 89
imp 2843 2893
imp 2894 89
imp 2895 89
imp 2782 2896
imp 2897 89
imp 2898 89
imp 2125 2899
imp 2900 89
imp 2901 89
imp 1951 2902
imp 2903 89
imp 2904 89
imp 1945 2905
imp 2906 89
imp 2907 89
imp 1463 2908
imp 2909 89
imp 2910 89
imp 1442 2911
imp 2912 89
imp 2913 89
imp 1200 2914
imp 2915 89
imp 2916 89
imp 1150 2917
imp 2918 89
imp 2919 89
imp 1131 2920
imp 2921 89
imp 2922 89
imp 1110 2923
imp 2924 89
imp 2925 89
imp 1013 2926
imp 2927 89
imp 2928 89
imp 746 2929
imp 2930 89
= 246 1953
imp 2932 89
all 2933
imp 2934 89
+ 1958 0
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2935 2941
imp 2942 89
imp 1777 1830
all 2944
s 6
+ 2946 1
= 2947 1976
imp 2948 89
all 2949
imp 2950 89
+ 1981 6
= 142 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2951 2957
imp 2958 89
imp 2945 2959
imp 2945 89
= 7 1976
imp 2962 89
all 2963
imp 2964 89
+ 1981 5
= 142 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2961 2973
imp 2974 89
imp 2960 2975
imp 2976 89
imp 355 2977
imp 1970 2978
all 2979
all 2980
imp 2943 89
imp 2981 2982
imp 2983 89
imp 2984 89
imp 2943 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
all 2993
= 59 720
imp 2995 89
all 2996
imp 2997 89
imp 2998 1830
all 2999
imp 3000 2959
imp 3000 89
imp 3002 2973
imp 3003 89
imp 3001 3004
imp 3005 89
imp 355 3006
imp 713 3007
all 3008
all 3009
imp 3010 2066
imp 3011 89
imp 3012 89
imp 2943 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 527 1830
all 3022
imp 3023 89
imp 2082 3007
all 3025
all 3026
imp 3027 2184
imp 3028 89
imp 3029 89
imp 2943 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3024 3038
imp 3021 3039
all 3040
all 3041
all 3042
= 1273 2091
imp 3044 89
all 3045
imp 3046 89
+ 2096 313
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 3027 3056
imp 3057 89
imp 3058 89
imp 2943 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3023 3067
imp 3021 3068
all 3069
all 3070
all 3071
imp 3021 89
all 3073
imp 3074 89
all 3075
all 3076
= 59 549
imp 3078 89
all 3079
imp 3080 89
imp 3081 1830
all 3082
imp 3083 2959
imp 3083 89
imp 3085 2973
imp 3086 89
imp 3084 3087
imp 3088 89
imp 355 3089
imp 713 3090
all 3091
all 3092
imp 3093 2066
imp 3094 89
imp 3095 89
imp 2943 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
all 3107
imp 1970 3090
all 3109
all 3110
imp 3111 2157
imp 3112 89
imp 3113 89
imp 2943 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 206
all 3123
all 3124
= 59 896
imp 3126 89
all 3127
imp 3128 89
imp 3129 1830
all 3130
imp 3131 2959
imp 3131 89
imp 3133 2973
imp 3134 89
imp 3132 3135
imp 3136 89
imp 355 3137
imp 2199 3138
all 3139
all 3140
imp 3141 2234
imp 3142 89
imp 3143 89
imp 2943 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 398 1846
all 3153
imp 3154 209
imp 3154 89
imp 3156 119
imp 3157 89
imp 3155 3158
imp 3159 89
imp 3160 89
imp 3152 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3038 3166
all 3167
all 3168
all 3169
imp 3141 2270
imp 3171 89
imp 3172 89
imp 2943 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3152 119
imp 3181 3182
all 3183
all 3184
all 3185
all 3186
= 184 2470
imp 3188 89
all 3189
imp 3190 89
imp 3191 3138
all 3192
all 3193
* 948 5
s 3195
= 695 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 127
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 89
imp 3194 3210
imp 3211 89
imp 3212 89
imp 2943 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
= 1 6
imp 3154 3222
imp 3156 1205
imp 3224 89
imp 3223 3225
imp 3226 89
imp 3221 3227
imp 3181 3228
all 3229
all 3230
all 3231
all 3232
imp 527 1811
all 3234
imp 1813 3235
imp 272 3236
all 3237
all 3238
all 3239
imp 1813 1832
all 3241
all 3242
= 59 751
imp 3244 89
all 3245
imp 3246 89
imp 3247 1811
all 3248
imp 1813 89
imp 3235 3250
imp 3251 89
imp 3249 3252
imp 3252 3249
imp 3254 89
imp 3253 3255
imp 3256 89
all 3257
all 3258
all 3259
* 896 720
= 59 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 1830
all 3266
imp 3267 2959
imp 3267 89
imp 3269 2973
imp 3270 89
imp 3268 3271
imp 3272 89
imp 355 3273
imp 713 3274
all 3275
all 3276
imp 3277 2066
imp 3278 89
imp 3279 89
imp 2943 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3021 3288
all 3289
all 3290
imp 944 3291
all 3292
all 3293
imp 1154 1563
imp 272 3295
all 3296
all 3297
all 3298
+ 127 17
= 59 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 1203
imp 446 3305
all 3306
imp 3307 1813
imp 1813 3307
imp 3309 89
imp 3308 3310
imp 3311 89
all 3312
all 3313
imp 713 3138
all 3315
all 3316
imp 3317 2066
imp 3318 89
imp 3319 89
imp 2943 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 2322 3138
all 3329
all 3330
+ 394 127
s 3332
+ 3333 1
= 3334 2332
imp 3335 89
all 3336
imp 3337 89
+ 2337 3332
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 3331 3347
imp 3348 89
imp 3349 89
imp 2943 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3328 3358
all 3359
all 3360
imp 3104 3361
all 3362
all 3363
* 394 549
= 184 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 3007
all 3370
all 3371
* 127 142
s 3373
+ 3374 1
* 2087 5
s 3376
= 3375 3377
imp 3378 89
all 3379
imp 3380 89
* 1 3377
+ 3382 3373
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3381 3388
imp 3389 89
imp 3390 89
imp 3372 3391
imp 3392 89
imp 3393 89
imp 2943 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
all 3402
imp 3104 3403
all 3404
all 3405
* 720 549
= 184 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 3274
all 3412
all 3413
* 542 394
s 3415
* 3416 5
s 3417
= 592 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 142
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3414 3432
imp 3433 89
imp 3434 89
imp 2943 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 2199 3007
all 3444
all 3445
imp 3446 2234
imp 3447 89
imp 3448 89
imp 2943 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 5 268
imp 3457 3458
imp 3443 3459
all 3460
all 3461
imp 944 3462
imp 1405 3463
all 3464
all 3465
* 896 549
= 184 3467
imp 3468 89
all 3469
imp 3470 89
* 903 896
= 59 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 1830
all 3477
imp 3478 2959
imp 3478 89
imp 3480 2973
imp 3481 89
imp 3479 3482
imp 3483 89
imp 355 3484
imp 3471 3485
all 3486
all 3487
* 549 394
s 3489
* 3490 5
s 3491
= 592 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 142
= 17 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 89
imp 3488 3506
imp 3507 89
imp 3508 89
imp 2943 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3471 3138
all 3518
all 3519
+ 142 127
s 3521
+ 3522 1
= 3523 3492
imp 3524 89
all 3525
imp 3526 89
+ 3497 3521
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
imp 3520 3536
imp 3537 89
imp 3538 89
imp 2943 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3152 3547
imp 3517 3548
all 3549
all 3550
s 3467
= 184 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 3485
all 3557
all 3558
s 3490
* 3560 5
s 3561
= 592 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 142
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3575 89
imp 3559 3576
imp 3577 89
imp 3578 89
imp 2943 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3556 3138
all 3588
all 3589
= 3523 3562
imp 3591 89
all 3592
imp 3593 89
+ 3567 3521
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 3590 3603
imp 3604 89
imp 3605 89
imp 2943 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3221 3614
imp 3587 3615
all 3616
all 3617
imp 3551 3618
imp 1868 3619
imp 1867 3620
all 3621
all 3622
all 3623
imp 398 1830
all 3625
* 949 903
= 59 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 1830
all 3632
imp 3633 2959
imp 3633 89
imp 3635 2973
imp 3636 89
imp 3634 3637
imp 3638 89
imp 355 3639
imp 2368 3640
all 3641
all 3642
imp 3643 2387
imp 3644 89
imp 3645 89
imp 2943 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
= 59 903
imp 3655 89
all 3656
imp 3657 89
imp 3658 1830
all 3659
imp 3660 2959
imp 3660 89
imp 3662 2973
imp 3663 89
imp 3661 3664
imp 3665 89
imp 355 3666
imp 2199 3667
all 3668
all 3669
imp 3670 2234
imp 3671 89
imp 3672 89
imp 2943 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 2368 3667
all 3682
all 3683
= 3523 2373
imp 3685 89
all 3686
imp 3687 89
+ 2378 3521
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 3684 3697
imp 3698 89
imp 3699 89
imp 2943 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3681 3708
imp 3654 3709
all 3710
all 3711
s 720
= 184 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 3640
all 3718
all 3719
s 2078
* 3721 5
s 3722
= 592 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 142
= 17 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3736 89
imp 3720 3737
imp 3738 89
imp 3739 89
imp 2943 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3717 3667
all 3749
all 3750
= 3523 3723
imp 3752 89
all 3753
imp 3754 89
+ 3728 3521
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 89
imp 3751 3764
imp 3765 89
imp 3766 89
imp 2943 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3681 3775
imp 3748 3776
all 3777
all 3778
imp 3712 3779
imp 3626 3780
all 3781
all 3782
all 3783
all 3784
* 903 720
+ 3786 2470
= 184 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 3640
all 3792
all 3793
* 720 542
+ 3795 593
s 3796
* 3797 5
s 3798
= 592 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 142
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
imp 3794 3813
imp 3814 89
imp 3815 89
imp 2943 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
= 695 3723
imp 3825 89
all 3826
imp 3827 89
+ 3728 127
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 3751 3837
imp 3838 89
imp 3839 89
imp 2943 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3791 3667
all 3849
all 3850
= 3523 3799
imp 3852 89
all 3853
imp 3854 89
+ 3804 3521
= 17 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
imp 3863 89
imp 3851 3864
imp 3865 89
imp 3866 89
imp 2943 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3848 3875
imp 3824 3876
all 3877
all 3878
imp 786 3879
all 3880
imp 3551 3881
imp 1868 3882
imp 1867 3883
all 3884
all 3885
all 3886
imp 944 89
all 3551
imp 3888 3889
imp 1405 3890
all 3891
all 3892
= 1 142
imp 1204 3894
imp 398 3895
all 3896
imp 3897 89
imp 2598 3898
imp 3899 89
imp 1645 89
imp 3446 2270
imp 3902 89
imp 3903 89
imp 2943 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
= 695 3418
imp 3913 89
all 3914
imp 3915 89
+ 3423 127
= 17 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 3924 89
imp 3414 3925
imp 3926 89
imp 3927 89
imp 2943 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
= 13 163
imp 3936 3937
imp 3912 3938
imp 3901 3939
imp 3900 3940
all 3941
all 3942
all 3943
all 3944
= 208 127
= 3375 3418
imp 3947 89
all 3948
imp 3949 89
+ 3423 3373
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 89
imp 3414 3959
imp 3960 89
imp 3961 89
imp 2943 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3946 3970
imp 3912 3971
imp 3901 3972
imp 3900 3973
all 3974
all 3975
all 3976
all 3977
= 184 3261
imp 3979 89
all 3980
imp 3981 89
imp 3982 3485
all 3983
all 3984
+ 593 1
* 549 542
s 3987
* 3988 5
s 3989
= 3986 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 394
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 89
imp 3985 4004
imp 4005 89
imp 4006 89
imp 2943 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
= 246 394
imp 4016 89
all 4017
imp 4018 89
+ 51 5
= 4020 142
imp 4019 4021
imp 2522 781
imp 4023 89
imp 4022 4024
imp 4025 89
imp 2368 3138
all 4027
all 4028
imp 4029 2540
imp 4030 89
imp 4031 89
imp 2943 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 17 59
imp 4040 4041
imp 4026 4042
imp 4015 4043
all 4044
all 4045
all 4046
imp 3888 4047
imp 1405 4048
all 4049
all 4050
imp 1471 1811
all 4052
imp 89 89
imp 4053 4054
imp 4054 4053
imp 4056 89
imp 4055 4057
imp 4058 89
all 4059
= 184 51
imp 4061 89
all 4062
imp 4063 89
imp 1471 1830
all 4065
imp 4066 2959
imp 4066 89
imp 4068 2973
imp 4069 89
imp 4067 4070
imp 4071 89
imp 355 4072
imp 4064 4073
all 4074
all 4075
s 1174
= 695 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 127
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
imp 4090 89
imp 4076 4091
imp 4092 89
imp 4093 89
imp 2943 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 1203
all 4103
imp 102 1830
all 4105
imp 4106 2959
imp 4106 89
imp 4108 2973
imp 4109 89
imp 4107 4110
imp 4111 89
imp 355 4112
imp 1970 4113
all 4114
all 4115
imp 4116 2157
imp 4117 89
imp 4118 89
imp 2943 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 206
all 4128
imp 4129 89
imp 4104 4130
imp 4131 89
imp 4132 89
imp 4051 4133
imp 4134 89
imp 4135 89
imp 3466 4136
imp 4137 89
imp 4138 89
imp 3108 4139
imp 4140 89
hyp
mp 2931 4142 4142
mp 3108 4142 4142
mp 3466 4142 4142
mp 4051 4142 4142
mp 4104 4142 4142
mp 4129 4147 4142
intro 4148
mp 4132 4146 4149
intro 4150
mp 4135 4145 4151
intro 4152
mp 4138 4144 4153
intro 4154
mp 4141 4143 4155
intro 4156
intro 4157
imp 4116 2982
imp 4159 89
imp 4160 89
imp 2943 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 592 1953
imp 4170 89
all 4171
imp 4172 89
+ 1958 142
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 4116 4182
imp 4183 89
imp 4184 89
imp 2943 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4127 119
imp 4193 4194
all 4195
imp 2199 4113
all 4197
all 4198
imp 4199 2270
imp 4200 89
imp 4201 89
imp 2943 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4199 2234
imp 4211 89
imp 4212 89
imp 2943 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 119
imp 4210 4222
all 4223
all 4224
spec 3186 0 4142
spec 4225 0 4226
spec 4196 1 4227
spec 4195 0 4228
mp 4127 4229 4142
spec 2993 0 4142
mp 4169 4230 4231
intro 4232
gen 4233
mp 4129 4158 4234
intro 4235
= 846 4077
imp 4237 89
all 4238
imp 4239 89
+ 4082 51
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
imp 4076 4249
imp 4250 89
imp 4251 89
imp 2943 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 592 4077
imp 4261 89
all 4262
imp 4263 89
+ 4082 142
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 4076 4273
imp 4274 89
imp 4275 89
imp 2943 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4102 119
imp 4284 4285
all 4286
imp 2199 4073
all 4288
all 4289
imp 4290 2270
imp 4291 89
imp 4292 89
imp 2943 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4290 2234
imp 4302 89
imp 4303 89
imp 2943 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 119
imp 4301 4313
all 4314
all 4315
spec 3186 51 4142
spec 4316 51 4317
spec 4287 1 4318
spec 4286 51 4319
mp 4102 4320 4142
imp 102 1203
imp 1471 4322
all 4323
imp 1970 4073
all 4325
all 4326
imp 4327 2982
imp 4328 89
imp 4329 89
imp 2943 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4327 2157
imp 4339 89
imp 4340 89
imp 2943 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 1273 4077
imp 4350 89
all 4351
imp 4352 89
+ 4082 313
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 4076 4362
imp 4363 89
imp 4364 89
imp 2943 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4324 4373
imp 4349 4374
imp 713 4073
all 4376
all 4377
imp 4378 2066
imp 4379 89
imp 4380 89
imp 2943 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 2082 4073
all 4390
all 4391
imp 4392 3056
imp 4393 89
imp 4394 89
imp 2943 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4066 4403
imp 4389 4404
all 4405
spec 3071 51 4142
spec 4406 0 4407
spec 4375 0 4408
spec 2993 51 4142
mp 4338 4409 4410
imp 4324 4054
imp 4054 4324
imp 4413 89
imp 4412 4414
spec 4059 0 4142
mp 4413 4142 4142
intro 4417
intro 4418
mp 4415 4416 4419
intro 4420
dne 4421
intro 4142
mp 4054 4422 4423
mp 4324 4411 4424
mp 4260 4321 4425
intro 4426
gen 4427
mp 4104 4236 4428
intro 4429
intro 4423
mp 4055 4142 4431
spec 1472 1 4142
mp 1471 4433 4142
intro 4434
intro 4435
gen 4436
intro 4437
mp 4056 4432 4438
intro 4439
gen 4440
mp 4060 4430 4441
intro 4442
s 751
+ 4444 1
= 4445 3990
imp 4446 89
all 4447
imp 4448 89
+ 3995 751
= 17 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
imp 4457 89
imp 3985 4458
imp 4459 89
imp 4460 89
imp 2943 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 184 3472
imp 4470 89
all 4471
imp 4472 89
imp 4473 3640
all 4474
all 4475
+ 2078 1
s 3407
* 4478 5
s 4479
= 4477 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 542
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4476 4494
imp 4495 89
imp 4496 89
imp 2943 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
= 695 4480
imp 4506 89
all 4507
imp 4508 89
+ 4485 127
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 89
imp 4476 4518
imp 4519 89
imp 4520 89
imp 2943 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
= 127 1
imp 4529 4530
imp 4505 4531
= 184 3627
imp 4533 89
all 4534
imp 4535 89
* 956 949
= 59 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 1830
all 4542
imp 4543 2959
imp 4543 89
imp 4545 2973
imp 4546 89
imp 4544 4547
imp 4548 89
imp 355 4549
imp 4536 4550
all 4551
all 4552
s 3261
* 4554 5
s 4555
= 592 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 142
= 17 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
imp 4569 89
imp 4553 4570
imp 4571 89
imp 4572 89
imp 2943 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
= 695 4556
imp 4582 89
all 4583
imp 4584 89
+ 4561 127
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 4593 89
imp 4553 4594
imp 4595 89
imp 4596 89
imp 2943 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 119
imp 4581 4606
all 4607
v n13
* 4609 956
= 59 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 1830
all 4615
imp 4616 2959
imp 4616 89
imp 4618 2973
imp 4619 89
imp 4617 4620
imp 4621 89
imp 355 4622
imp 2199 4623
all 4624
all 4625
imp 4626 2270
imp 4627 89
imp 4628 89
imp 2943 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4626 2234
imp 4638 89
imp 4639 89
imp 2943 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 119
imp 4637 4649
all 4650
all 4651
spec 3186 751 4142
spec 4652 751 4653
spec 4608 17 4654
spec 4532 59 4655
mp 4015 4656 4142
= 6 142
= 1588 142
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
= 1 394
imp 1204 4664
imp 1777 4665
all 4666
imp 4667 89
imp 2424 4668
imp 4669 89
= 1 542
imp 1204 4671
imp 3081 4672
all 4673
imp 4674 89
imp 2717 4675
imp 4676 89
= 2719 394
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 2466 3667
all 4683
all 4684
= 592 2472
imp 4686 89
all 4687
imp 4688 89
+ 2477 142
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 4685 4698
imp 4699 89
imp 4700 89
imp 2943 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
= 208 394
= 3375 4480
imp 4711 89
all 4712
imp 4713 89
+ 4485 3373
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 4476 4723
imp 4724 89
imp 4725 89
imp 2943 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4710 4734
imp 4709 4735
imp 4682 4736
imp 4677 4737
= 846 549
imp 4739 89
all 4740
imp 4741 89
= 1 549
imp 1204 4743
imp 2998 4744
all 4745
imp 4746 89
imp 4742 4747
imp 4748 89
* 549 1
= 4750 542
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
= 184 903
imp 4756 89
all 4757
imp 4758 89
= 59 949
imp 4760 89
all 4761
imp 4762 89
imp 4763 1830
all 4764
imp 4765 2959
imp 4765 89
imp 4767 2973
imp 4768 89
imp 4766 4769
imp 4770 89
imp 355 4771
imp 4759 4772
all 4773
all 4774
* 3713 5
s 4776
= 592 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 142
= 17 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
imp 4790 89
imp 4775 4791
imp 4792 89
imp 4793 89
imp 2943 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 208 542
= 3375 4556
imp 4804 89
all 4805
imp 4806 89
+ 4561 3373
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
imp 4553 4816
imp 4817 89
imp 4818 89
imp 2943 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4803 4827
imp 4802 4828
imp 4755 4829
imp 4749 4830
all 4831
= 846 720
imp 4833 89
all 4834
imp 4835 89
= 1 720
imp 1204 4837
imp 3129 4838
all 4839
imp 4840 89
imp 4836 4841
imp 4842 89
* 720 1
= 4844 127
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
= 208 549
* 956 549
= 184 4851
imp 4852 89
all 4853
imp 4854 89
* 4609 720
= 59 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 1830
all 4861
imp 4862 2959
imp 4862 89
imp 4864 2973
imp 4865 89
imp 4863 4866
imp 4867 89
imp 355 4868
imp 4855 4869
all 4870
all 4871
* 903 394
s 4873
* 4874 5
s 4875
= 3375 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 3373
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 89
imp 4872 4890
imp 4891 89
imp 4892 89
imp 2943 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4850 4901
imp 3912 4902
imp 4849 4903
imp 4843 4904
all 4905
all 4906
spec 3977 142 4142
spec 4907 127 4908
spec 4832 1 4909
spec 4738 5 4910
mp 4670 4911 4142
mp 4663 4912 4142
mp 4040 4913 4142
= 183 1
mp 4022 4142 4142
intro 4916
intro 4917
mp 4025 4142 4918
intro 4919
dne 4920
= 246 845
imp 4922 89
all 4923
imp 4924 89
imp 1120 259
imp 4925 4926
imp 123 259
imp 255 4928
all 4929
spec 140 51 4142
spec 4930 845 4931
spec 4927 142 4932
spec 117 51 4142
mp 4925 4933 4934
mp 2424 4142 4142
intro 4936
intro 4937
mp 4669 4142 4938
intro 4939
dne 4940
mp 2424 4935 4941
mp 4019 4921 4942
+ 5 51
= 25 42
spec 15 5 4142
spec 4945 51 4946
+ 17 51
= 1 4948
= 4948 1
+ 5 0
s 4951
+ 17 0
s 4953
= 4954 208
add0 5
law 4956
refl 4952
law 4958
subst 4955 4951 5 4957 4959
addS 5 0
law 4961
subst 4950 4952 6 4960 4962
refl 4944
law 4964
subst 4949 4944 6 4963 4965
subst 4915 4944 4020 4947 4966
subst 4915 4020 142 4943 4967
mp 4658 4914 4968
mp 4469 4657 4969
intro 4970
intro 4971
intro 4972
gen 4973
gen 4974
gen 4975
intro 4976
intro 4977
gen 4978
gen 4979
mp 4051 4443 4980
intro 4981
= 695 3990
imp 4983 89
all 4984
imp 4985 89
+ 3995 127
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 89
imp 3985 4995
imp 4996 89
imp 4997 89
imp 2943 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 713 3640
all 5009
all 5010
imp 5011 2066
imp 5012 89
imp 5013 89
imp 2943 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
spec 3076 378 4142
spec 5025 378 5026
* 142 394
s 5028
+ 5029 1
= 5030 3990
imp 5031 89
all 5032
imp 5033 89
+ 3995 5028
= 17 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 5042 89
imp 3985 5043
imp 5044 89
imp 5045 89
imp 2943 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
+ 1069 17
= 42 5055
= 8 930
= 5 929
imp 5057 5058
spec 40 1 4142
spec 39 1069 5060
spec 5059 17 5061
+ 5 127
= 5063 1
+ 929 127
= 2246 5065
= 1 183
refl 6
law 5068
subst 5067 6 142 4142 5069
refl 142
law 5071
subst 4664 142 6 5070 5072
= 332 1
* 4020 17
+ 51 17
* 5076 127
= 5077 1
+ 17 1069
+ 1 127
= 128 5080
spec 15 17 4142
spec 5081 1069 5082
* 51 17
+ 5084 1069
* 51 127
+ 5086 929
+ 1 929
= 5087 5088
spec 56 17 4142
refl 5085
law 5091
subst 5089 5084 17 5090 5092
* 5076 1
+ 55 70
= 5094 5095
* 4020 1
+ 55 59
= 5097 5098
all 5099
spec 80 51 4142
spec 5100 5 5101
spec 5096 17 5102
subst 5078 5085 5079 5093 5103
subst 5078 5079 5055 5083 5104
= 332 2246
* 6 17
refl 5107
law 5108
subst 5106 6 4020 4967 5109
subst 5074 5075 5055 5105 5110
subst 5066 6 142 5073 5111
= 3986 2373
imp 5113 89
all 5114
imp 5115 89
+ 2378 394
= 17 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5116 5122
imp 5123 89
imp 5124 89
imp 4029 5125
imp 5126 89
imp 5127 89
imp 2943 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
= 4477 2472
imp 5137 89
all 5138
imp 5139 89
+ 2477 542
= 17 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5140 5146
imp 5147 89
imp 5148 89
imp 4685 5149
imp 5150 89
imp 5151 89
imp 2943 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
= 5080 2326
imp 4529 5161
imp 5160 5162
imp 4682 5163
imp 4677 5164
* 542 5
= 13 5166
imp 4605 5167
imp 4802 5168
imp 4755 5169
imp 4749 5170
all 5171
= 695 4876
imp 5173 89
all 5174
imp 5175 89
+ 4881 127
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 89
imp 4872 5185
imp 5186 89
imp 5187 89
imp 2943 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
* 549 5
= 13 5197
imp 5196 5198
imp 3912 5199
imp 4849 5200
imp 4843 5201
all 5202
all 5203
spec 3944 142 4142
spec 5204 127 5205
spec 5172 17 5206
spec 5165 1 5207
mp 4670 5208 4142
mp 4663 5209 4142
mp 5136 5210 4142
mp 5006 5211 4142
subst 5064 161 5055 5112 5212
mp 5056 5062 5213
subst 4529 1 1069 5214 4142
mp 5054 4142 5215
intro 5216
gen 5217
mp 5008 5027 5218
intro 5219
dne 5220
intro 5221
intro 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
gen 5228
mp 3978 4982 5229
intro 5230
imp 3411 3007
all 5232
all 5233
* 542 142
s 5235
+ 5236 1
= 5237 3418
imp 5238 89
all 5239
imp 5240 89
+ 3423 5235
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 5234 5250
imp 5251 89
imp 5252 89
imp 2943 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
+ 127 142
s 5262
+ 5263 1
= 5264 3418
imp 5265 89
all 5266
imp 5267 89
+ 3423 5262
= 17 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5268 5274
imp 5275 89
imp 5276 89
imp 5234 5277
imp 5278 89
imp 5279 89
imp 2943 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 3982 3138
all 5289
all 5290
+ 142 394
s 5292
+ 5293 1
= 5294 3990
imp 5295 89
all 5296
imp 5297 89
+ 3995 5292
= 17 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 89
imp 5291 5307
imp 5308 89
imp 5309 89
imp 2943 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5291 4995
imp 5319 89
imp 5320 89
imp 2943 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
+ 5 17
= 5330 1
imp 5329 5331
imp 5318 5332
imp 4473 3667
all 5334
all 5335
= 592 4480
imp 5337 89
all 5338
imp 5339 89
+ 4485 142
= 17 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
imp 5348 89
imp 5336 5349
imp 5350 89
imp 5351 89
imp 2943 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5336 4518
imp 5361 89
imp 5362 89
imp 2943 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 119
imp 5360 5372
all 5373
imp 2199 4772
all 5375
all 5376
imp 5377 2270
imp 5378 89
imp 5379 89
imp 2943 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5377 2234
imp 5389 89
imp 5390 89
imp 2943 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 119
imp 5388 5400
all 5401
all 5402
spec 3186 17 4142
spec 5403 378 5404
spec 5374 13 5405
spec 5333 163 5406
= 592 3990
imp 5408 89
all 5409
imp 5410 89
+ 3995 142
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 3985 5420
imp 5421 89
imp 5422 89
imp 2943 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
= 3523 3990
imp 5432 89
all 5433
imp 5434 89
+ 3995 3521
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 5291 5444
imp 5445 89
imp 5446 89
imp 2943 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 4040 5455
imp 5431 5456
imp 4476 5349
imp 5458 89
imp 5459 89
imp 2943 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 4685 2486
imp 5469 89
imp 5470 89
imp 2943 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
= 3523 4480
imp 5480 89
all 5481
imp 5482 89
+ 4485 3521
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 5336 5492
imp 5493 89
imp 5494 89
imp 2943 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5479 5503
imp 5468 5504
all 5505
* 949 549
= 184 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 4550
all 5512
all 5513
* 896 394
s 5515
* 5516 5
s 5517
= 592 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 142
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
imp 5531 89
imp 5514 5532
imp 5533 89
imp 5534 89
imp 2943 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5511 4772
all 5544
all 5545
= 3523 5518
imp 5547 89
all 5548
imp 5549 89
+ 5523 3521
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 5546 5559
imp 5560 89
imp 5561 89
imp 2943 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5399 5570
imp 5543 5571
all 5572
all 5573
* 4609 896
= 59 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 1830
all 5580
imp 5581 2959
imp 5581 89
imp 5583 2973
imp 5584 89
imp 5582 5585
imp 5586 89
imp 355 5587
imp 4855 5588
all 5589
all 5590
= 592 4876
imp 5592 89
all 5593
imp 5594 89
+ 4881 142
= 17 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 89
imp 5591 5604
imp 5605 89
imp 5606 89
imp 2943 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 4855 3138
all 5616
all 5617
= 3523 4876
imp 5619 89
all 5620
imp 5621 89
+ 4881 3521
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
imp 5630 89
imp 5618 5631
imp 5632 89
imp 5633 89
imp 2943 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 3152 5642
imp 5615 5643
all 5644
all 5645
all 5646
imp 2462 5647
imp 4670 5648
spec 3892 127 4142
spec 5649 17 5650
mp 3900 5651 4142
mp 3901 5652 4142
spec 5574 17 5653
spec 5506 1 5654
spec 5457 5 5655
mp 3936 5656 4142
mp 3912 5657 4142
mp 5288 5407 5658
* 394 720
= 184 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 3138
all 5665
all 5666
* 127 542
s 5668
* 5669 5
s 5670
= 2088 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 2086
= 17 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
imp 5684 89
imp 5667 5685
imp 5686 89
imp 5687 89
imp 2943 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
* 394 896
= 184 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 3667
all 5702
all 5703
* 127 549
s 5705
* 5706 5
s 5707
= 3375 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 3373
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5704 5722
imp 5723 89
imp 5724 89
imp 2943 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
all 5733
imp 4040 5734
spec 3405 17 4142
spec 5735 5 5736
mp 3912 5737 4142
spec 5696 127 5738
mp 5261 5659 5739
intro 5740
intro 5741
intro 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 3945 5231 5748
intro 5749
* 896 2470
= 184 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 3485
all 5756
all 5757
* 549 593
s 5759
* 5760 5
s 5761
= 592 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 142
= 17 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 89
imp 5758 5776
imp 5777 89
imp 5778 89
imp 2943 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5755 3138
all 5788
all 5789
= 3523 5762
imp 5791 89
all 5792
imp 5793 89
+ 5767 3521
= 17 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 89
imp 5790 5803
imp 5804 89
imp 5805 89
imp 2943 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 3221 5814
imp 5787 5815
all 5816
all 5817
imp 3551 5818
all 5819
* 720 0
= 184 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 3274
all 5826
all 5827
* 542 0
s 5829
* 5830 5
s 5831
= 592 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 142
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 89
imp 5828 5846
imp 5847 89
imp 5848 89
imp 2943 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1970 3007
all 5858
all 5859
imp 5860 2157
imp 5861 89
imp 5862 89
imp 2943 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5825 3007
all 5872
all 5873
= 3523 5832
imp 5875 89
all 5876
imp 5877 89
+ 5837 3521
= 17 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5878 5884
imp 5885 89
imp 5886 89
imp 5874 5887
imp 5888 89
imp 5889 89
imp 2943 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5871 5898
imp 5857 5899
all 5900
all 5901
ind 3551
imp 2199 3485
all 5904
all 5905
imp 5906 2270
imp 5907 89
imp 5908 89
imp 2943 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 1970 3138
all 5918
all 5919
imp 5920 2157
imp 5921 89
imp 5922 89
imp 2943 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
= 3523 2220
imp 5932 89
all 5933
imp 5934 89
+ 2225 3521
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 89
imp 3141 5944
imp 5945 89
imp 5946 89
imp 2943 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5931 5955
imp 5917 5956
all 5957
all 5958
* 5 0
* 17 0
= 1 5961
mul0 5
law 5963
refl 5960
law 5965
subst 5962 5960 0 5964 5966
= 1 18
= 13 5
imp 1970 3274
all 5970
all 5971
imp 5972 4182
imp 5973 89
imp 5974 89
imp 2943 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 1970 3485
all 5984
all 5985
imp 5986 2157
imp 5987 89
imp 5988 89
imp 2943 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 206
spec 3124 378 4142
spec 5998 5 5999
mp 5983 6000 4142
refl 5
law 6002
subst 1399 5 0 6001 6003
spec 3 1 4142
subst 5969 0 5 6004 6005
refl 8
law 6007
subst 5968 8 1 6006 6008
subst 5931 1 8 6009 4142
intro 6010
intro 6011
gen 6012
gen 6013
subst 5959 0 5960 5967 6014
mp 5902 5903 6015
= 127 208
imp 6017 89
all 6018
spec 213 17 4142
= 0 17
= 0 1
imp 6022 89
imp 259 6023
spec 204 0 4142
spec 6024 17 6025
spec 4927 17 4932
mp 4925 6027 4934
mp 1861 4142 4142
intro 6029
intro 6030
mp 1866 4142 6031
intro 6032
dne 6033
mp 1861 6028 6034
mp 523 6026 6035
refl 17
law 6037
subst 1501 17 0 4142 6038
mp 6021 6036 6039
intro 6040
mp 1760 6020 6041
* 903 3713
= 184 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 3640
all 6048
all 6049
* 720 2078
s 6051
* 6052 5
s 6053
= 592 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 142
= 17 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
imp 6067 89
imp 6050 6068
imp 6069 89
imp 6070 89
imp 2943 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6047 3667
all 6080
all 6081
= 3523 6054
imp 6083 89
all 6084
imp 6085 89
+ 6059 3521
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6094 89
imp 6082 6095
imp 6096 89
imp 6097 89
imp 2943 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 3848 6106
imp 6079 6107
all 6108
all 6109
imp 2199 4550
all 6111
all 6112
imp 6113 2270
imp 6114 89
imp 6115 89
imp 2943 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
s 896
= 184 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 4772
all 6130
all 6131
s 2470
* 6133 5
s 6134
= 695 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 127
= 17 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6148 89
imp 6132 6149
imp 6150 89
imp 6151 89
imp 2943 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 5377 5944
imp 6161 89
imp 6162 89
imp 2943 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6160 6171
imp 6124 6172
all 6173
all 6174
+ 163 208
* 127 6
+ 2552 6
* 1 183
= 6178 6179
refl 127
law 6181
subst 3894 127 208 4142 6182
+ 5107 6
= 6184 1
+ 64 5
+ 1 6186
+ 51 6187
* 208 6
* 6 183
= 1 6190
= 6190 1
* 246 4020
* 4020 5076
= 6194 1
+ 1 64
+ 4020 6196
+ 5 1069
+ 5076 6198
= 6199 1
+ 5 6196
+ 51 6201
+ 17 6198
+ 51 6203
= 6204 246
= 6203 1
+ 5 64
+ 1 6207
+ 5 5079
= 6209 8
spec 4945 64 4946
refl 6208
law 6212
subst 6210 6207 6186 6211 6213
+ 127 8
+ 5 128
= 6215 6216
all 6217
spec 34 5 4142
spec 6218 1 6219
spec 32 64 6220
subst 6206 6208 6187 6214 6221
refl 6202
law 6223
subst 6205 6201 6187 6222 6224
+ 5076 1
+ 51 25
= 6226 6227
+ 4020 1
+ 51 8
= 6229 6230
all 6231
spec 23 51 4142
spec 6232 5 6233
spec 6228 6196 6234
subst 6200 6202 6188 6225 6235
* 51 4020
* 1 4020
+ 6237 6238
* 51 5076
* 5 5076
+ 6240 6241
= 6242 1
+ 4020 6238
+ 5076 6241
= 6245 6226
= 6241 1
+ 52 64
* 5 51
+ 6249 1069
+ 1 1069
= 6250 6251
spec 53 1 4142
refl 6248
law 6254
subst 6252 52 1 6253 6255
* 5 246
+ 6249 59
= 6257 6258
spec 74 1 4142
spec 73 51 6260
spec 6259 5 6261
subst 6247 6248 6196 6256 6262
refl 6244
law 6264
subst 6246 6238 6196 6263 6265
+ 1 6241
= 6242 6267
= 6240 1
+ 1233 1952
+ 1233 5084
= 6271 1
+ 51 1952
+ 51 5084
= 6274 246
spec 56 5 4142
refl 6273
law 6277
subst 6275 1952 5 6276 6278
+ 1 5084
= 6271 6280
spec 56 51 4142
refl 6270
law 6283
subst 6281 1233 51 6282 6284
subst 6272 6273 4020 6279 6285
* 51 246
+ 1233 55
= 6287 6288
* 51 8
+ 1952 55
= 6290 6291
all 6292
spec 74 51 4142
spec 6293 51 6294
spec 6289 5 6295
subst 6269 6270 4020 6286 6296
refl 6239
law 6298
subst 6268 6237 4020 6297 6299
subst 6243 6244 6197 6266 6300
spec 5100 1 5101
spec 5099 4020 6302
subst 6195 6239 6197 6301 6303
subst 6195 6197 6188 6236 6304
* 246 6
* 4020 183
= 6307 5097
refl 6306
law 6309
subst 6308 6 4020 4967 6310
= 6190 6179
= 6 1
+ 1 51
spec 15 1 4142
spec 14 51 6315
= 1 4944
= 4944 1
+ 1 0
s 6319
= 4952 208
add0 1
law 6322
refl 6320
law 6324
subst 6321 6319 1 6323 6325
addS 1 0
law 6327
subst 6318 6320 208 6326 6328
refl 6314
law 6330
subst 6317 6314 208 6329 6331
subst 6313 6314 246 6316 6332
refl 6189
law 6334
subst 6312 208 246 6333 6335
subst 6192 6306 6193 6311 6336
subst 6192 6193 6188 6305 6337
subst 6191 6189 6188 6338 6335
+ 6186 246
+ 5055 4020
= 6341 1
+ 51 13
+ 64 6343
+ 51 5330
+ 1069 6345
= 6346 1
+ 64 13
+ 51 6348
+ 1069 5330
+ 51 6350
= 6351 246
+ 1069 8
+ 1069 1
+ 5 6354
= 6353 6355
+ 929 8
+ 5 930
= 6357 6358
all 6359
spec 34 64 4142
spec 6360 1 6361
spec 6356 5 6362
refl 6349
law 6364
subst 6352 6348 6187 6363 6365
+ 1069 246
+ 51 6354
= 6367 6368
spec 6360 51 6361
spec 6369 13 6370
subst 6347 6349 6188 6366 6371
+ 5 246
+ 64 6373
+ 17 4020
+ 1069 6375
= 6376 6354
= 6375 1
+ 51 18
= 6379 246
spec 4945 1 4946
refl 6230
law 6382
subst 6380 8 13 6381 6383
+ 17 246
= 6385 6227
spec 6218 51 6219
spec 6386 1 6387
subst 6378 6230 6343 6384 6388
refl 6374
law 6390
subst 6377 6373 6343 6389 6391
+ 5055 1
+ 1069 25
= 6393 6394
+ 929 5
+ 6396 1
= 6397 6357
all 6398
spec 23 64 4142
spec 6399 5 6400
spec 6395 246 6401
subst 6342 6374 6344 6392 6402
subst 6342 6344 6188 6372 6403
+ 6186 208
+ 5055 6
= 6406 6393
refl 6405
law 6408
subst 6407 208 246 6333 6409
+ 1 6
= 6184 6411
* 208 5
= 5107 1
* 246 5
= 5075 1
+ 1952 64
= 5085 6251
refl 6417
law 6419
subst 6418 1952 5 6276 6420
spec 5099 5 6302
subst 6416 6417 6207 6421 6422
subst 6416 6207 6186 6211 6423
= 5107 2552
refl 6413
law 6426
subst 6425 208 246 6333 6427
subst 6414 6415 6186 6424 6428
+ 6413 208
refl 6430
law 6431
subst 6412 6413 6186 6429 6432
subst 6185 6405 6340 6410 6433
subst 6185 6340 6188 6404 6434
subst 6185 6188 6189 6339 6435
subst 6180 208 127 6183 6436
* 949 896
+ 6438 2470
= 184 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 4550
all 6444
all 6445
+ 3467 593
s 6447
* 6448 5
s 6449
= 592 6450
imp 6451 89
all 6452
imp 6453 89
* 1 6450
+ 6455 142
= 17 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6454 6461
imp 6462 89
imp 6463 89
imp 6446 6464
imp 6465 89
imp 6466 89
imp 2943 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6443 4772
all 6476
all 6477
= 3523 6450
imp 6479 89
all 6480
imp 6481 89
+ 6455 3521
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
imp 6478 6491
imp 6492 89
imp 6493 89
imp 2943 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6160 6502
imp 6475 6503
all 6504
all 6505
imp 760 6506
= 184 3786
imp 6508 89
all 6509
imp 6510 89
imp 6511 3640
all 6512
all 6513
s 3795
* 6515 5
s 6516
= 592 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 142
= 17 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
imp 6530 89
imp 6514 6531
imp 6532 89
imp 6533 89
imp 2943 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 3684 2540
imp 6543 89
imp 6544 89
imp 2943 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6511 3667
all 6554
all 6555
= 3523 6517
imp 6557 89
all 6558
imp 6559 89
+ 6522 3521
= 17 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6560 6566
imp 6567 89
imp 6568 89
imp 6556 6569
imp 6570 89
imp 6571 89
imp 2943 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6553 6580
imp 6542 6581
all 6582
all 6583
= 7 542
imp 6585 89
all 6586
imp 6587 89
* 956 720
+ 6589 2470
= 184 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 4623
all 6595
all 6596
* 903 542
+ 6598 593
s 6599
* 6600 5
s 6601
= 592 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 142
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 89
imp 6597 6616
imp 6617 89
imp 6618 89
imp 2943 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
= 59 956
imp 6628 89
all 6629
imp 6630 89
imp 6631 1830
all 6632
imp 6633 2959
imp 6633 89
imp 6635 2973
imp 6636 89
imp 6634 6637
imp 6638 89
imp 355 6639
imp 3717 6640
all 6641
all 6642
imp 6643 3837
imp 6644 89
imp 6645 89
imp 2943 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6594 6640
all 6655
all 6656
= 3523 6602
imp 6658 89
all 6659
imp 6660 89
+ 6607 3521
= 17 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6661 6667
imp 6668 89
imp 6669 89
imp 6657 6670
imp 6671 89
imp 6672 89
imp 2943 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6654 6681
imp 6627 6682
all 6683
all 6684
imp 6588 6685
all 6686
imp 5574 6687
imp 4663 6688
imp 4670 6689
= 2719 17
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
= 7 549
imp 6696 89
all 6697
imp 6698 89
+ 4856 2470
= 184 6700
imp 6701 89
all 6702
imp 6703 89
v n14
* 6705 903
= 59 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 1830
all 6711
imp 6712 2959
imp 6712 89
imp 6714 2973
imp 6715 89
imp 6713 6716
imp 6717 89
imp 355 6718
imp 6704 6719
all 6720
all 6721
* 949 542
+ 6723 593
s 6724
* 6725 5
s 6726
= 592 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 142
= 17 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
imp 6740 89
imp 6722 6741
imp 6742 89
imp 6743 89
imp 2943 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6704 3667
all 6753
all 6754
= 3523 6727
imp 6756 89
all 6757
imp 6758 89
+ 6732 3521
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 6767 89
imp 6755 6768
imp 6769 89
imp 6770 89
imp 2943 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 3848 6779
imp 6752 6780
all 6781
all 6782
imp 6699 6783
all 6784
imp 5646 6785
imp 6695 6786
imp 4677 6787
all 6788
spec 3886 127 4142
spec 6789 17 6790
spec 6690 5 6791
mp 3900 6792 4142
mp 3901 6793 4142
mp 6584 6794 4142
spec 6507 1 6795
imp 6313 201
spec 125 208 4142
spec 6797 127 6798
mp 3946 6799 6183
mp 786 6796 6800
subst 6175 6176 6177 6437 6801
mp 6110 4142 6802
intro 6803
gen 6804
mp 6019 6042 6805
intro 6806
dne 6807
intro 6808
gen 6809
mp 5820 6016 6810
intro 6811
intro 6812
gen 6813
gen 6814
mp 3893 5750 6815
intro 6816
= 2947 142
imp 6818 89
all 6819
imp 6820 89
+ 3786 6133
= 184 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 3640
all 6827
all 6828
+ 3795 948
s 6830
* 6831 5
s 6832
= 592 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 142
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 89
imp 6829 6847
imp 6848 89
imp 6849 89
imp 2943 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6826 3667
all 6859
all 6860
= 3523 6833
imp 6862 89
all 6863
imp 6864 89
+ 6838 3521
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 6861 6874
imp 6875 89
imp 6876 89
imp 2943 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 3848 6885
imp 6858 6886
all 6887
all 6888
imp 6821 6889
imp 3880 6890
all 6891
+ 3467 51
= 184 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 3485
all 6898
all 6899
+ 3489 51
s 6901
* 6902 5
s 6903
= 592 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 142
= 17 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
imp 6917 89
imp 6900 6918
imp 6919 89
imp 6920 89
imp 2943 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6897 3138
all 6930
all 6931
= 3523 6904
imp 6933 89
all 6934
imp 6935 89
+ 6909 3521
= 17 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6944 89
imp 6932 6945
imp 6946 89
imp 6947 89
imp 2943 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 3221 6956
imp 6929 6957
all 6958
all 6959
imp 523 6960
ind 3880
imp 2199 3640
all 6963
all 6964
imp 6965 2270
imp 6966 89
imp 6967 89
imp 2943 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 3670 5944
imp 6977 89
imp 6978 89
imp 2943 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 3848 6987
imp 6976 6988
all 6989
all 6990
+ 70 51
s 163
= 6993 1
+ 51 2552
+ 163 51
= 1 6996
= 6996 1
+ 2552 51
* 5 127
+ 7000 1
+ 1 7000
= 7001 7002
spec 15 2552 4142
spec 7003 51 7004
= 6996 6314
= 268 2246
spec 66 17 4142
spec 7007 1 7008
refl 6992
law 7010
subst 7006 70 2552 7009 7011
subst 6998 6999 6995 7005 7012
subst 6997 6992 6995 7013 7011
s 2552
+ 7000 51
= 1 7016
= 7016 1
+ 2552 0
s 7019
+ 7000 0
s 7021
= 7022 208
add0 2552
law 7024
refl 7020
law 7026
subst 7023 7019 2552 7025 7027
addS 2552 0
law 7029
subst 7018 7020 7015 7028 7030
refl 6999
law 7032
subst 7017 6999 7015 7031 7033
= 6993 208
refl 432
law 7036
subst 7035 70 2552 7009 7037
subst 6994 7015 6999 7034 7038
subst 6994 6999 6995 7005 7039
subst 6994 6995 6992 7014 7040
* 903 549
= 184 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 3640
all 7047
all 7048
* 720 394
s 7050
* 7051 5
s 7052
= 592 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 142
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
imp 7066 89
imp 7049 7067
imp 7068 89
imp 7069 89
imp 2943 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7046 3667
all 7079
all 7080
= 3523 7053
imp 7082 89
all 7083
imp 7084 89
+ 7058 3521
= 17 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 89
imp 7081 7094
imp 7095 89
imp 7096 89
imp 2943 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 3681 7105
imp 7078 7106
all 7107
all 7108
s 7042
= 184 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 3640
all 7115
all 7116
s 7051
* 7118 5
s 7119
= 592 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 142
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
imp 7133 89
imp 7117 7134
imp 7135 89
imp 7136 89
imp 2943 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 3191 3667
all 7146
all 7147
imp 7148 3210
imp 7149 89
imp 7150 89
imp 2943 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7114 3667
all 7160
all 7161
= 3523 7120
imp 7163 89
all 7164
imp 7165 89
+ 7125 3521
= 17 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7166 7172
imp 7173 89
imp 7174 89
imp 7162 7175
imp 7176 89
imp 7177 89
imp 2943 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7159 7186
imp 7145 7187
all 7188
all 7189
imp 7109 7190
imp 3901 7191
imp 3900 7192
* 956 896
= 59 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 1830
all 7199
imp 7200 2959
imp 7200 89
imp 7202 2973
imp 7203 89
imp 7201 7204
imp 7205 89
imp 355 7206
imp 5511 7207
all 7208
all 7209
imp 7210 5532
imp 7211 89
imp 7212 89
imp 2943 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 5511 3138
all 7222
all 7223
imp 7224 5559
imp 7225 89
imp 7226 89
imp 2943 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 3152 7235
imp 7221 7236
all 7237
all 7238
s 5507
= 184 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 7207
all 7245
all 7246
s 5516
* 7248 5
s 7249
= 592 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 142
= 17 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
imp 7263 89
imp 7247 7264
imp 7265 89
imp 7266 89
imp 2943 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7244 3138
all 7276
all 7277
= 3523 7250
imp 7279 89
all 7280
imp 7281 89
+ 7255 3521
= 17 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 89
imp 7278 7291
imp 7292 89
imp 7293 89
imp 2943 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 3221 7302
imp 7275 7303
all 7304
all 7305
imp 7239 7306
imp 2565 7307
imp 4670 7308
all 7309
spec 3623 17 4142
spec 7310 5 7311
spec 7193 1 7312
mp 1867 7313 4142
mp 1868 7314 4142
mp 3551 7315 4142
subst 6991 432 6992 7041 7316
intro 7317
mp 6961 6962 7318
s 6176
s 208
+ 163 7321
+ 161 6
s 7323
= 7324 1
+ 51 7002
+ 51 7326
+ 161 2946
= 1 7328
= 7328 1
+ 51 246
+ 7000 7331
+ 51 4020
+ 945 7333
= 7334 1
+ 7000 246
+ 51 7336
+ 945 4020
+ 51 7338
= 7339 246
= 7338 1
+ 51 7001
+ 945 5
+ 51 7343
= 7344 246
+ 945 1
+ 1 945
= 7346 7347
spec 15 7000 4142
spec 7348 1 7349
refl 7342
law 7351
subst 7345 7001 7002 7350 7352
+ 945 246
+ 51 7346
= 7354 7355
+ 2086 8
+ 2086 1
+ 5 7358
= 7357 7359
all 7360
spec 34 7000 4142
spec 7361 51 7362
spec 7356 1 7363
subst 7341 7342 7326 7353 7364
refl 7337
law 7366
subst 7340 7336 7326 7365 7367
spec 7356 246 7363
subst 7335 7337 7327 7368 7369
+ 7000 7321
+ 945 2946
= 7372 7346
= 2946 1
+ 246 51
+ 4020 51
= 7376 1
+ 51 6314
+ 51 4944
= 7379 246
refl 7378
law 7381
subst 7380 6314 246 6316 7382
spec 6232 1 6233
spec 6231 51 7384
subst 7377 7378 7331 7383 7385
s 246
= 1 7376
+ 246 0
s 7389
+ 4020 0
s 7391
= 7392 208
add0 246
law 7394
refl 7390
law 7396
subst 7393 7389 246 7395 7397
addS 246 0
law 7399
subst 7377 7390 7387 7398 7400
refl 7375
law 7402
subst 7388 7375 7387 7401 7403
= 2946 208
refl 7321
law 7406
subst 7405 208 246 6333 7407
subst 7374 7387 7375 7404 7408
subst 7374 7375 7331 7386 7409
refl 7371
law 7411
subst 7373 7321 7331 7410 7412
+ 1 2946
= 7328 7414
* 1 142
= 1620 7416
spec 66 127 4142
spec 7417 5 7418
refl 7322
law 7420
subst 7415 163 7000 7419 7421
subst 7330 7371 7332 7413 7422
subst 7330 7332 7327 7370 7423
subst 7329 7322 7327 7424 7421
+ 7326 51
+ 5 945
+ 51 7427
+ 7428 51
= 7429 1
+ 7002 51
+ 51 7431
+ 7427 51
+ 51 7433
= 7434 246
= 7433 1
+ 51 7000
+ 1 7437
= 6373 6230
spec 34 1 4142
spec 33 51 7440
spec 7439 7000 7441
+ 1 7016
+ 945 51
+ 5 7444
= 7445 8
spec 7348 51 7349
refl 7443
law 7448
subst 7446 7016 7437 7447 7449
+ 7427 1
+ 5 7346
= 7451 7452
spec 23 1 4142
spec 22 7000 7454
spec 7453 51 7455
subst 7436 7443 7438 7450 7456
subst 7436 7438 7326 7442 7457
refl 7432
law 7459
subst 7435 7431 7326 7458 7460
+ 7428 1
+ 51 7451
= 7462 7463
spec 6232 7002 6233
spec 7464 51 7465
subst 7430 7432 7327 7461 7466
s 7326
= 1 7429
+ 7326 0
s 7470
+ 7428 0
s 7472
= 7473 208
add0 7326
law 7475
refl 7471
law 7477
subst 7474 7470 7326 7476 7478
addS 7326 0
law 7480
subst 7430 7471 7468 7479 7481
refl 7426
law 7483
subst 7469 7426 7468 7482 7484
= 7324 208
= 7323 1
+ 7000 208
+ 945 6
= 7489 7346
refl 7488
law 7491
subst 7490 208 246 6333 7492
= 7323 6411
refl 6176
law 7495
subst 7494 163 7000 7419 7496
subst 7487 7488 7336 7493 7497
subst 7487 7336 7326 7365 7498
refl 7320
law 7500
subst 7486 6176 7326 7499 7501
subst 7325 7468 7426 7485 7502
subst 7325 7426 7327 7467 7503
subst 7325 7327 7322 7425 7504
+ 2326 183
= 59 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 1203
imp 398 7511
all 7512
+ 5235 313
= 59 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 1203
imp 1777 7519
all 7520
+ 6438 3713
= 184 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 4550
all 7527
all 7528
+ 3467 2078
s 7530
* 7531 5
s 7532
= 592 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 142
= 17 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
imp 7546 89
imp 7529 7547
imp 7548 89
imp 7549 89
imp 2943 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7526 4772
all 7559
all 7560
= 3523 7533
imp 7562 89
all 7563
imp 7564 89
+ 7538 3521
= 17 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 89
imp 7561 7574
imp 7575 89
imp 7576 89
imp 2943 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 5399 7585
imp 7558 7586
all 7587
all 7588
s 7522
= 184 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 4550
all 7595
all 7596
s 7531
* 7598 5
s 7599
= 592 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 142
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7597 7614
imp 7615 89
imp 7616 89
imp 2943 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7594 4772
all 7626
all 7627
= 3523 7600
imp 7629 89
all 7630
imp 7631 89
+ 7605 3521
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 7628 7641
imp 7642 89
imp 7643 89
imp 2943 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 5399 7652
imp 7625 7653
all 7654
all 7655
imp 7589 7656
imp 7521 7657
imp 2368 4623
all 7659
all 7660
imp 7661 2387
imp 7662 89
imp 7663 89
imp 2943 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 2199 6640
all 7673
all 7674
imp 7675 2234
imp 7676 89
imp 7677 89
imp 2943 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 2368 6640
all 7687
all 7688
imp 7689 3697
imp 7690 89
imp 7691 89
imp 2943 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7686 7700
imp 7672 7701
all 7702
all 7703
imp 3717 4623
all 7705
all 7706
imp 7707 3737
imp 7708 89
imp 7709 89
imp 2943 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 6643 3764
imp 7719 89
imp 7720 89
imp 2943 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7686 7729
imp 7718 7730
all 7731
all 7732
imp 7704 7733
imp 3083 7734
all 7735
imp 2368 6719
all 7737
all 7738
imp 7739 2387
imp 7740 89
imp 7741 89
imp 2943 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 3709
all 7751
all 7752
imp 3717 6719
all 7754
all 7755
imp 7756 3737
imp 7757 89
imp 7758 89
imp 2943 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 3776
all 7768
all 7769
imp 7753 7770
imp 3000 7771
all 7772
all 7773
spec 3784 127 4142
spec 7774 17 7775
spec 7736 6176 7776
spec 7658 6 7777
= 1588 7506
imp 7779 89
all 7780
imp 7781 89
+ 1974 1
= 7783 183
imp 7784 89
all 7785
imp 7786 89
spec 196 6 4142
= 2518 183
imp 7789 89
all 7790
imp 7791 89
= 7783 394
imp 7793 89
all 7794
imp 7795 89
= 1273 542
imp 7797 89
all 7798
imp 7799 89
= 2669 5
imp 7801 89
all 7802
imp 7803 89
= 1273 5
imp 7805 89
all 7806
imp 7807 89
imp 7804 7808
imp 7800 7809
+ 2089 1
= 7811 17
imp 7812 89
all 7813
imp 7814 89
= 7811 5
imp 7816 89
all 7817
imp 7818 89
imp 123 7819
imp 7815 7820
all 7821
spec 140 2946 4142
spec 7822 142 7823
spec 7810 6 7824
mp 7796 7825 4142
= 6 0
imp 7827 89
= 1588 183
imp 7829 89
all 7830
imp 7831 89
imp 207 7804
imp 2762 7833
spec 1347 142 4142
spec 7834 6 7835
= 1588 2326
imp 7837 89
all 7838
imp 7839 89
= 2719 5235
imp 7841 89
all 7842
imp 7843 89
+ 5235 5
= 2719 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 2762
imp 7844 7850
= 4750 17
imp 7852 89
all 7853
imp 7854 89
= 4750 18
imp 7856 89
all 7857
imp 7858 89
= 4750 5
imp 7860 89
all 7861
imp 7862 89
imp 7859 7863
imp 7855 7864
all 7865
spec 1567 142 4142
spec 7866 161 7867
spec 7851 6 7868
= 161 161
spec 7838 17 4142
refl 161
law 7872
mp 7870 7871 7873
intro 7874
mp 7840 7869 7875
mp 7782 7876 4142
mp 7832 7836 7877
nz 5
law 7879
mp 7828 7878 7880
mp 7792 7826 7881
mp 7787 7788 7882
intro 7883
mp 4667 4142 4142
intro 7885
intro 7886
mp 4669 4142 7887
intro 7888
dne 7889
spec 4666 1 7890
mp 398 7891 4142
mp 1204 7892 4142
subst 7518 1 142 7893 4142
mp 7782 7884 7894
intro 7895
dne 7896
intro 7897
intro 7898
gen 7899
mp 7513 7778 7900
= 7 2946
imp 7902 89
all 7903
imp 7904 89
= 184 1974
imp 7906 89
all 7907
imp 7908 89
= 7783 5
imp 7910 89
all 7911
imp 7912 89
imp 7913 201
imp 7909 7914
= 695 17
imp 7916 89
all 7917
imp 7918 89
= 695 5
imp 7920 89
all 7921
imp 7922 89
imp 123 7923
imp 7919 7924
all 7925
spec 140 208 4142
spec 7926 7321 7927
spec 7915 127 7928
spec 190 1 4142
spec 189 208 7930
spec 117 1 4142
mp 117 7931 7932
mp 7905 7929 7933
mp 6821 7934 4142
mp 786 4142 7935
mp 3879 7901 7936
subst 6175 7320 7322 7505 7937
intro 7938
intro 7939
gen 7940
mp 6892 7319 7941
intro 7942
intro 7943
intro 7944
gen 7945
gen 7946
gen 7947
mp 3887 6817 7948
intro 7949
imp 2466 4550
all 7951
all 7952
imp 7953 2486
imp 7954 89
imp 7955 89
imp 2943 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 713 4623
all 7967
all 7968
imp 7969 2066
imp 7970 89
imp 7971 89
imp 2943 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
* 394 142
spec 3076 7984 4142
spec 7983 127 7985
+ 394 142
s 7987
+ 7988 1
= 7989 6135
imp 7990 89
all 7991
imp 7992 89
+ 6140 7987
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 89
imp 6132 8002
imp 8003 89
imp 8004 89
imp 2943 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 2466 4772
all 8014
all 8015
= 5264 2472
imp 8017 89
all 8018
imp 8019 89
+ 2477 5262
= 17 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 89
imp 8016 8029
imp 8030 89
imp 8031 89
imp 2943 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 1777 1203
imp 3081 8041
all 8042
imp 8043 89
s 903
= 184 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 6640
all 8050
all 8051
s 3713
* 8053 5
s 8054
= 695 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 127
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
imp 8068 89
imp 8052 8069
imp 8070 89
imp 8071 89
imp 2943 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
= 5330 42
= 59 3407
imp 8082 89
all 8083
imp 8084 89
imp 8085 8041
all 8086
imp 8087 89
= 17 208
imp 8087 8089
imp 8088 768
imp 8091 89
imp 8090 8092
imp 6129 4550
all 8094
all 8095
= 3986 6135
imp 8097 89
all 8098
imp 8099 89
+ 6140 394
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 8096 8109
imp 8110 89
imp 8111 89
imp 2943 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 4759 4623
all 8121
all 8122
imp 8123 4791
imp 8124 89
imp 8125 89
imp 2943 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8049 4623
all 8135
all 8136
imp 8137 8069
imp 8138 89
imp 8139 89
imp 2943 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 3081 1203
imp 3265 8149
all 8150
imp 8151 3222
imp 8151 89
imp 8153 1205
imp 8154 89
imp 8152 8155
imp 8156 89
imp 8148 8157
imp 8134 8158
= 184 949
imp 8160 89
all 8161
imp 8162 89
* 6705 4609
= 59 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 1830
all 8169
imp 8170 2959
imp 8170 89
imp 8172 2973
imp 8173 89
imp 8171 8174
imp 8175 89
imp 355 8176
imp 8163 8177
all 8178
all 8179
* 6125 5
s 8181
= 592 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 142
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
imp 8195 89
imp 8180 8196
imp 8197 89
imp 8198 89
imp 2943 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
s 949
= 184 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 8177
all 8213
all 8214
s 6125
* 8216 5
s 8217
= 695 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 127
= 17 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
imp 8231 89
imp 8215 8232
imp 8233 89
imp 8234 89
imp 2943 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 2998 1203
imp 3476 8244
all 8245
imp 8246 3222
imp 8246 89
imp 8248 1205
imp 8249 89
imp 8247 8250
imp 8251 89
imp 8243 8252
imp 8207 8253
all 8254
v n15
* 8256 6705
= 59 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 1830
all 8262
imp 8263 2959
imp 8263 89
imp 8265 2973
imp 8266 89
imp 8264 8267
imp 8268 89
imp 355 8269
imp 2199 8270
all 8271
all 8272
imp 8273 2270
imp 8274 89
imp 8275 89
imp 2943 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 3191 8270
all 8285
all 8286
imp 8287 3210
imp 8288 89
imp 8289 89
imp 2943 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 3631 1846
all 8299
imp 8300 3222
imp 8300 89
imp 8302 1205
imp 8303 89
imp 8301 8304
imp 8305 89
imp 8298 8306
imp 8284 8307
all 8308
all 8309
spec 3232 3415 4142
spec 8310 142 8311
spec 8255 1 8312
spec 8159 17 8313
mp 7964 8314 4142
mp 8120 8315 4142
mp 8091 4142 4142
intro 8317
intro 8318
mp 8093 8316 8319
intro 8320
dne 8321
= 2719 3987
imp 8323 89
all 8324
imp 8325 89
= 4750 3407
imp 8327 89
all 8328
imp 8329 89
imp 3265 1811
all 8331
imp 2998 1811
all 8333
imp 8332 8334
imp 8330 8335
= 4844 17
imp 8337 89
all 8338
imp 8339 89
imp 3129 1811
all 8341
imp 1813 8342
imp 8340 8343
all 8344
spec 3239 394 4142
spec 8345 3415 8346
spec 8336 142 8347
* 394 542
= 8349 3415
spec 8324 542 4142
= 1 3987
* 1 549
= 4750 8353
spec 66 542 4142
spec 8354 394 8355
refl 3415
law 8357
subst 8352 3415 8349 8356 8358
mp 8350 8351 8359
intro 8360
mp 8326 8348 8361
mp 8087 8362 4142
mp 8043 4142 8363
intro 8364
mp 8088 8322 8365
subst 1501 17 1 8366 6038
refl 13
law 8368
subst 8081 1 17 8367 8369
imp 4759 6640
all 8371
all 8372
= 695 4777
imp 8374 89
all 8375
imp 8376 89
+ 4782 127
= 17 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
imp 8385 89
imp 8373 8386
imp 8387 89
imp 8388 89
imp 2943 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 2998 8149
all 8398
imp 8399 89
imp 8400 8080
imp 8397 8401
= 59 4609
imp 8403 89
all 8404
imp 8405 89
imp 8406 1830
all 8407
imp 8408 2959
imp 8408 89
imp 8410 2973
imp 8411 89
imp 8409 8412
imp 8413 89
imp 355 8414
imp 713 8415
all 8416
all 8417
imp 8418 2066
imp 8419 89
imp 8420 89
imp 2943 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 2082 8415
all 8430
all 8431
imp 8432 2184
imp 8433 89
imp 8434 89
imp 2943 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 3133 8443
imp 8429 8444
all 8445
spec 3042 394 4142
spec 8446 142 8447
spec 8402 13 8448
mp 8040 8449 4142
mp 8044 8450 4142
subst 8080 13 18 8370 8451
mp 8013 4142 8452
intro 8453
s 13
s 5330
= 8456 42
mp 8090 4142 4142
intro 8458
intro 8459
mp 8093 8316 8460
intro 8461
dne 8462
imp 2998 8041
all 8464
imp 8465 8044
imp 8466 89
imp 8087 8467
imp 8467 8087
imp 8469 89
imp 8468 8470
imp 8334 89
imp 8342 8472
imp 8473 89
imp 8332 8474
imp 8474 8332
imp 8476 89
imp 8475 8477
imp 8478 89
* 903 127
= 59 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 1811
all 8485
imp 3658 1811
all 8487
imp 8488 3250
imp 8489 89
imp 8486 8490
imp 8490 8486
imp 8492 89
imp 8491 8493
imp 8494 89
all 8495
spec 3259 542 4142
spec 8496 394 8497
spec 8479 142 8498
mp 8469 4142 4142
intro 8500
intro 8501
mp 8471 8499 8502
intro 8503
dne 8504
mp 8465 4142 4142
mp 8043 8506 4142
intro 8507
mp 8467 8505 8508
mp 8087 8463 8509
subst 1501 17 208 8510 6038
= 8456 1
+ 208 5
+ 6 17
= 1 8514
= 8514 1
+ 246 5
spec 6231 5 7384
= 8514 42
refl 8513
law 8520
subst 8519 208 246 6333 8521
subst 8516 8517 6343 8518 8522
subst 8515 8513 6343 8523 8521
+ 13 51
+ 5330 51
= 8526 1
+ 1 4020
spec 7439 5 7441
+ 1 4944
+ 5 4948
= 8531 8
refl 8530
law 8533
subst 8532 4944 4020 4947 8534
+ 5330 1
= 8536 31
spec 22 5 7454
spec 8537 51 8538
subst 8527 8530 8528 8535 8539
subst 8527 8528 6343 8529 8540
= 1 8526
+ 13 0
s 8543
+ 5330 0
s 8545
= 8546 208
add0 13
law 8548
refl 8544
law 8550
subst 8547 8543 13 8549 8551
addS 13 0
law 8553
subst 8527 8544 8455 8552 8554
refl 8525
law 8556
subst 8542 8525 8455 8555 8557
subst 8512 8525 6343 8541 8558
subst 8512 6343 8513 8524 8559
subst 8457 208 17 8511 8560
= 1273 8055
imp 8562 89
all 8563
imp 8564 89
+ 8060 313
= 17 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8565 8571
imp 8572 89
imp 8573 89
imp 8052 8574
imp 8575 89
imp 8576 89
imp 2943 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8399 8585
imp 8397 8586
imp 8432 3056
imp 8588 89
imp 8589 89
imp 2943 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 3131 8598
imp 8429 8599
all 8600
spec 3071 394 4142
spec 8601 142 8602
spec 8587 13 8603
mp 8040 8604 4142
mp 8043 8605 4142
subst 8080 8455 18 8561 8606
mp 8013 4142 8607
intro 8608
mp 8044 8454 8609
intro 8610
dne 8611
intro 8612
imp 2368 4772
all 8614
all 8615
imp 8616 2387
imp 8617 89
imp 8618 89
imp 2943 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 2466 6640
all 8628
all 8629
imp 8630 2486
imp 8631 89
imp 8632 89
imp 2943 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
= 3523 4777
imp 8642 89
all 8643
imp 8644 89
+ 4782 3521
= 17 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8645 8651
imp 8652 89
imp 8653 89
imp 8373 8654
imp 8655 89
imp 8656 89
imp 2943 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8641 8665
imp 8134 8666
imp 4759 8415
all 8668
all 8669
imp 8670 8386
imp 8671 89
imp 8672 89
imp 2943 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8163 8415
all 8682
all 8683
= 3523 8182
imp 8685 89
all 8686
imp 8687 89
+ 8187 3521
= 17 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8688 8694
imp 8695 89
imp 8696 89
imp 8684 8697
imp 8698 89
imp 8699 89
imp 2943 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8681 8708
imp 8207 8709
all 8710
spec 8711 1 4142
spec 8667 5 8712
mp 7964 8713 4142
mp 8627 8714 4142
mp 8040 8613 8715
mp 8013 4142 8716
intro 8717
gen 8718
mp 7966 7986 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
gen 8725
intro 8726
intro 8727
gen 8728
gen 8729
gen 8730
gen 8731
mp 3785 7950 8732
intro 8733
= 695 6517
imp 8735 89
all 8736
imp 8737 89
+ 6522 127
= 17 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8738 8744
imp 8745 89
imp 8746 89
imp 6514 8747
imp 8748 89
imp 8749 89
imp 2943 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 713 4550
all 8761
all 8762
imp 8763 2066
imp 8764 89
imp 8765 89
imp 2943 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
spec 3076 751 4142
spec 8777 161 8778
s 3786
= 184 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 3667
all 8785
all 8786
s 6515
* 8788 5
s 8789
= 7989 8790
imp 8791 89
all 8792
imp 8793 89
* 1 8790
+ 8795 7987
= 17 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8794 8801
imp 8802 89
imp 8803 89
imp 8787 8804
imp 8805 89
imp 8806 89
imp 2943 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8016 2486
imp 8816 89
imp 8817 89
imp 2943 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 713 6640
all 8829
all 8830
imp 8831 2066
imp 8832 89
imp 8833 89
imp 2943 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
spec 3076 142 4142
spec 8845 127 8846
s 6438
= 184 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 4772
all 8853
all 8854
+ 542 394
s 8856
+ 8857 1
s 3552
* 8859 5
s 8860
= 8858 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 8856
= 17 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
imp 8874 89
imp 8855 8875
imp 8876 89
imp 8877 89
imp 2943 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
= 184 6438
imp 8887 89
all 8888
imp 8889 89
imp 8890 4772
all 8891
all 8892
* 3552 5
s 8894
= 3523 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 3521
= 17 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
imp 8908 89
imp 8893 8909
imp 8910 89
imp 8911 89
imp 2943 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
* 956 903
s 8921
= 184 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 6640
all 8927
all 8928
s 8780
* 8930 5
s 8931
= 695 8932
imp 8933 89
all 8934
imp 8935 89
* 1 8932
+ 8937 127
= 17 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8936 8943
imp 8944 89
imp 8945 89
imp 8929 8946
imp 8947 89
imp 8948 89
imp 2943 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
= 18 5080
= 59 3795
imp 8959 89
all 8960
imp 8961 89
imp 8962 1203
imp 8085 8963
all 8964
imp 8965 89
= 127 6
imp 8965 8967
imp 8966 767
imp 8969 89
imp 8968 8970
imp 8852 4550
all 8972
all 8973
= 4477 8861
imp 8975 89
all 8976
imp 8977 89
+ 8866 542
= 17 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 8986 89
imp 8974 8987
imp 8988 89
imp 8989 89
imp 2943 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8890 4550
all 8999
all 9000
= 592 8895
imp 9002 89
all 9003
imp 9004 89
+ 8900 142
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 89
imp 9001 9014
imp 9015 89
imp 9016 89
imp 2943 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
= 184 8921
imp 9026 89
all 9027
imp 9028 89
imp 9029 4623
all 9030
all 9031
* 8780 5
s 9033
= 3986 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 394
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 9032 9048
imp 9049 89
imp 9050 89
imp 2943 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 8926 4623
all 9060
all 9061
imp 9062 8946
imp 9063 89
imp 9064 89
imp 2943 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
= 59 3467
imp 9074 89
all 9075
imp 9076 89
imp 9077 1203
imp 3265 9078
all 9079
imp 9080 5067
imp 9080 89
imp 9082 1399
imp 9083 89
imp 9081 9084
imp 9085 89
imp 9073 9086
imp 9059 9087
* 4609 949
= 184 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 8177
all 9094
all 9095
* 8848 5
s 9097
= 592 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 142
= 17 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
imp 9111 89
imp 9096 9112
imp 9113 89
imp 9114 89
imp 2943 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
s 9089
= 184 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 8177
all 9129
all 9130
s 8848
* 9132 5
s 9133
= 695 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 127
= 17 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
imp 9147 89
imp 9131 9148
imp 9149 89
imp 9150 89
imp 2943 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
= 59 3786
imp 9160 89
all 9161
imp 9162 89
imp 9163 1203
imp 3476 9164
all 9165
imp 9166 3222
imp 9166 89
imp 9168 1205
imp 9169 89
imp 9167 9170
imp 9171 89
imp 9159 9172
imp 9123 9173
all 9174
spec 8310 5235 8311
spec 9175 5 9176
spec 9088 127 9177
mp 9025 9178 4142
mp 8998 9179 4142
mp 8969 4142 4142
intro 9181
intro 9182
mp 8971 9180 9183
intro 9184
dne 9185
= 4750 3489
imp 9187 89
all 9188
imp 9189 89
= 542 51
= 51 542
= 51 1
imp 9193 89
imp 1120 9194
spec 204 51 4142
spec 9195 542 9196
mp 4742 4142 4142
intro 9198
intro 9199
mp 4748 4142 9200
intro 9201
dne 9202
mp 4742 9197 9203
refl 542
law 9205
subst 4743 542 51 4142 9206
mp 9192 9204 9207
intro 9208
= 4750 549
imp 9210 89
all 9211
imp 9212 89
imp 2998 8963
= 4750 3987
imp 9215 89
all 9216
imp 9217 89
= 4844 3407
imp 9219 89
all 9220
imp 9221 89
imp 8332 8342
imp 9222 9223
* 896 1
= 9225 17
imp 9226 89
all 9227
imp 9228 89
imp 1813 8488
imp 9229 9230
all 9231
spec 3239 542 4142
spec 9232 3415 9233
spec 9224 5235 9234
= 3415 3415
spec 9216 394 4142
mp 9236 9237 8358
intro 9238
mp 9218 9235 9239
mp 8965 9240 4142
spec 9214 542 9241
spec 92 542 4142
mp 9213 9242 9243
mp 9190 9244 4142
mp 9191 9209 9245
intro 9246
= 5235 5235
spec 9188 142 4142
refl 5235
law 9250
mp 9248 9249 9251
intro 9252
mp 9190 9247 9253
intro 9254
mp 8966 9186 9255
subst 3894 127 5 9256 6182
= 18 25
imp 8043 8089
imp 8044 768
imp 9260 89
imp 9259 9261
imp 6132 8109
imp 9263 89
imp 9264 89
imp 2943 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 8373 4791
imp 9274 89
imp 9275 89
imp 2943 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 8399 3222
imp 8400 1205
imp 9286 89
imp 9285 9287
imp 9288 89
imp 8080 9289
imp 9284 9290
imp 8684 8196
imp 9292 89
imp 9293 89
imp 2943 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 8212 8415
all 9303
all 9304
imp 9305 8232
imp 9306 89
imp 9307 89
imp 2943 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 3129 8244
all 9317
imp 9318 3222
imp 9318 89
imp 9320 1205
imp 9321 89
imp 9319 9322
imp 9323 89
imp 9316 9324
imp 9302 9325
all 9326
= 59 6705
imp 9328 89
all 9329
imp 9330 89
imp 9331 1830
all 9332
imp 9333 2959
imp 9333 89
imp 9335 2973
imp 9336 89
imp 9334 9337
imp 9338 89
imp 355 9339
imp 2199 9340
all 9341
all 9342
imp 9343 2270
imp 9344 89
imp 9345 89
imp 2943 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 3191 9340
all 9355
all 9356
imp 9357 3210
imp 9358 89
imp 9359 89
imp 2943 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 3658 1846
all 9369
imp 9370 3222
imp 9370 89
imp 9372 1205
imp 9373 89
imp 9371 9374
imp 9375 89
imp 9368 9376
imp 9354 9377
all 9378
all 9379
spec 3232 394 4142
spec 9380 142 9381
spec 9327 1 9382
spec 9291 17 9383
mp 8826 9384 4142
mp 9273 9385 4142
mp 9260 4142 4142
intro 9387
intro 9388
mp 9262 9386 9389
intro 9390
dne 9391
mp 8044 9392 4142
subst 1501 17 1 9393 6038
subst 9258 1 17 9394 6008
subst 8958 5 127 9257 9395
imp 3081 8963
all 9397
imp 9398 89
imp 9029 6640
all 9400
all 9401
= 695 9034
imp 9403 89
all 9404
imp 9405 89
+ 9039 127
= 17 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9406 9412
imp 9413 89
imp 9414 89
imp 9402 9415
imp 9416 89
imp 9417 89
imp 2943 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 2998 9078
all 9427
imp 9428 89
imp 9429 8957
imp 9426 9430
spec 8446 5235 8447
spec 9431 8 9432
mp 8920 9433 4142
imp 1777 8149
all 9435
imp 3081 1811
all 9437
imp 298 8149
all 9439
imp 9438 9440
spec 3242 142 4142
spec 9441 394 9442
imp 8962 8149
all 9444
= 1588 3489
imp 9446 89
all 9447
imp 9448 89
= 2719 3795
imp 9450 89
all 9451
imp 9452 89
imp 9077 1811
all 9454
imp 9455 9438
imp 9453 9456
imp 1813 8334
imp 7855 9458
all 9459
spec 3239 142 4142
spec 9460 5235 9461
spec 9457 394 9462
* 142 542
= 9464 5235
spec 9447 542 4142
= 1 3489
spec 8354 142 8355
subst 9467 5235 9464 9468 9251
mp 9465 9466 9469
intro 9470
mp 9449 9463 9471
imp 298 8244
all 9473
imp 8334 9474
spec 3242 394 4142
spec 9475 5235 9476
mp 9398 9477 4142
mp 9445 9472 9478
mp 9436 9443 9479
mp 8043 4142 9480
intro 9481
mp 9399 9434 9482
subst 8957 8 3300 9396 9483
mp 8886 4142 9484
intro 9485
s 18
= 9487 5080
= 9487 25
mp 9259 4142 4142
intro 9490
intro 9491
mp 9262 9386 9492
intro 9493
dne 9494
mp 8043 9495 4142
subst 1501 17 208 9496 6038
= 9487 1
+ 5 208
+ 17 6
= 1 9500
= 9500 1
= 9500 25
refl 9499
law 9504
subst 9503 208 246 6333 9505
subst 9502 6373 6343 6389 9506
subst 9501 9499 6343 9507 9505
= 9487 208
refl 9
law 9510
subst 9509 8 13 6381 9511
subst 9498 8455 8525 8558 9512
subst 9498 8525 6343 8541 9513
subst 9498 6343 9499 9508 9514
subst 9489 208 17 9497 9515
subst 9488 5 127 9257 9516
= 1273 8932
imp 9518 89
all 9519
imp 9520 89
+ 8937 313
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 9529 89
imp 8929 9530
imp 9531 89
imp 9532 89
imp 2943 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9428 9541
imp 9426 9542
spec 8601 5235 8602
spec 9543 8 9544
mp 8920 9545 4142
imp 298 9078
all 9547
imp 9455 9548
spec 3242 5235 4142
spec 9549 394 9550
imp 9436 89
imp 8399 9552
imp 9553 89
imp 9445 9554
imp 9554 9445
imp 9556 89
imp 9555 9557
imp 9438 89
imp 8342 9559
imp 9560 89
imp 9455 9561
imp 9561 9455
imp 9563 89
imp 9562 9564
imp 9565 89
spec 8496 142 8497
spec 9566 394 9567
mp 9556 4142 4142
intro 9569
intro 9570
mp 9558 9568 9571
intro 9572
dne 9573
= 4844 549
imp 9575 89
all 9576
imp 9577 89
mp 4840 4142 4142
intro 9579
intro 9580
mp 4842 4142 9581
intro 9582
dne 9583
spec 4839 1 9584
mp 2998 9585 4142
mp 1204 9586 4142
subst 2998 1 549 9587 4142
mp 9578 4142 9588
intro 9589
dne 9590
intro 9591
intro 9592
gen 9593
mp 8399 4142 9594
spec 9475 142 9476
mp 8043 9596 4142
mp 9436 9595 9597
intro 9598
mp 9554 9574 9599
mp 9445 9551 9600
mp 9398 9546 9601
subst 8957 9 3300 9517 9602
mp 8886 4142 9603
intro 9604
mp 8044 9486 9605
intro 9606
dne 9607
intro 9608
= 3334 9034
imp 9610 89
all 9611
imp 9612 89
+ 9039 3332
= 17 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
imp 9621 89
imp 9402 9622
imp 9623 89
imp 9624 89
imp 2943 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 8397 9633
imp 9059 9634
= 695 8182
imp 9636 89
all 9637
imp 9638 89
+ 8187 127
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 89
imp 8684 9648
imp 9649 89
imp 9650 89
imp 2943 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9093 8415
all 9660
all 9661
= 3523 9098
imp 9663 89
all 9664
imp 9665 89
+ 9103 3521
= 17 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 9666 9672
imp 9673 89
imp 9674 89
imp 9662 9675
imp 9676 89
imp 9677 89
imp 2943 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9659 9686
imp 9123 9687
all 9688
spec 9689 5 4142
spec 9635 1 9690
mp 9025 9691 4142
mp 8826 9692 4142
mp 8920 9609 9693
mp 8886 4142 9694
intro 9695
gen 9696
mp 8828 8847 9697
intro 9698
dne 9699
mp 8815 4142 9700
intro 9701
gen 9702
mp 8760 8779 9703
intro 9704
dne 9705
intro 9706
intro 9707
gen 9708
gen 9709
intro 9710
intro 9711
intro 9712
gen 9713
gen 9714
gen 9715
mp 3624 8734 9716
intro 9717
* 542 127
s 9719
+ 9720 1
= 9721 3418
imp 9722 89
all 9723
imp 9724 89
+ 3423 9719
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
imp 9733 89
imp 3414 9734
imp 9735 89
imp 9736 89
imp 2943 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 5006 768
imp 4015 9746
imp 4529 119
imp 5468 9748
all 9749
imp 6113 2234
imp 9751 89
imp 9752 89
imp 2943 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 119
imp 6124 9762
all 9763
all 9764
spec 3186 378 4142
spec 9765 378 9766
spec 9750 5 9767
spec 9747 268 9768
mp 3443 9769 4142
imp 5234 9734
imp 9771 89
imp 9772 89
imp 2943 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 5329 5006
imp 713 3667
all 9783
all 9784
imp 9785 2066
imp 9786 89
imp 9787 89
imp 2943 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 5022
all 9797
= 59 6589
imp 9799 89
all 9800
imp 9801 89
imp 9802 1830
all 9803
imp 9804 2959
imp 9804 89
imp 9806 2973
imp 9807 89
imp 9805 9808
imp 9809 89
imp 355 9810
imp 713 9811
all 9812
all 9813
imp 9814 2066
imp 9815 89
imp 9816 89
imp 2943 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 3021 9825
all 9826
all 9827
imp 2461 9828
spec 3293 127 4142
spec 9829 17 9830
mp 1645 9831 4142
spec 9798 378 9832
spec 9782 268 9833
= 3375 5671
imp 9835 89
all 9836
imp 9837 89
+ 5676 3373
= 17 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9846 89
imp 5667 9847
imp 9848 89
imp 9849 89
imp 2943 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
spec 5735 1 5736
mp 3457 9859 4142
spec 9858 127 9860
mp 9781 9834 9861
mp 9745 9770 9862
intro 9863
intro 9864
gen 9865
gen 9866
intro 9867
intro 9868
gen 9869
gen 9870
mp 3466 9718 9871
intro 9872
* 593 549
= 184 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 3007
all 9879
all 9880
+ 458 1
* 414 5
s 9883
= 9882 9884
imp 9885 89
all 9886
imp 9887 89
* 1 9884
+ 9889 457
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9888 9895
imp 9896 89
imp 9897 89
imp 9881 9898
imp 9899 89
imp 9900 89
imp 2943 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 3402 9909
all 9910
* 0 542
= 184 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 3090
all 9917
all 9918
* 0 127
s 9920
+ 9921 1
* 0 142
s 9923
* 9924 5
s 9925
= 9922 9926
imp 9927 89
all 9928
imp 9929 89
* 1 9926
+ 9931 9920
= 17 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9930 9937
imp 9938 89
imp 9939 89
imp 9919 9940
imp 9941 89
imp 9942 89
imp 2943 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
ind 3402
imp 541 3007
all 9953
all 9954
+ 9924 1
* 313 5
s 9957
= 9956 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 9923
= 17 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
imp 9971 89
imp 9955 9972
imp 9973 89
imp 9974 89
imp 2943 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
* 0 5
* 0 17
= 1 9985
spec 49 5 4142
refl 9984
law 9988
subst 9986 9984 0 9987 9989
= 1 9984
spec 49 1 4142
refl 48
law 9993
subst 9991 48 0 9992 9994
spec 2993 5 4142
subst 5871 0 48 9995 9996
subst 9983 0 9984 9990 9997
mp 9951 9952 9998
imp 541 3138
all 10000
all 10001
* 591 394
s 10003
+ 10004 1
= 10005 9958
imp 10006 89
all 10007
imp 10008 89
+ 9963 10003
= 17 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
imp 10017 89
imp 10002 10018
imp 10019 89
imp 10020 89
imp 2943 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
+ 17 2552
* 208 17
+ 127 7000
= 10032 1
+ 2552 17
* 6 127
= 1 10035
= 10035 1
* 246 17
* 4020 127
= 10039 1
spec 5081 2552 5082
+ 5084 2552
+ 5086 7000
= 10043 7002
refl 10042
law 10045
subst 10044 5084 17 5090 10046
spec 5099 17 6302
subst 10040 10042 10030 10047 10048
subst 10040 10030 10034 10041 10049
= 10035 2246
refl 10031
law 10052
subst 10051 208 246 6333 10053
subst 10037 10038 10034 10050 10054
subst 10036 10031 10034 10055 10053
subst 10033 10034 10031 10056 10041
* 542 720
+ 720 10058
= 184 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 3138
all 10064
all 10065
+ 542 9464
s 10067
* 10068 5
s 10069
= 695 10070
imp 10071 89
all 10072
imp 10073 89
* 1 10070
+ 10075 127
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10074 10081
imp 10082 89
imp 10083 89
imp 10066 10084
imp 10085 89
imp 10086 89
imp 2943 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
= 5079 1
= 1 5107
subst 10097 6413 6186 6429 6427
subst 10096 6186 6413 10098 6211
= 184 10058
imp 10100 89
all 10101
imp 10102 89
imp 10103 3138
all 10104
all 10105
s 9464
* 10107 5
s 10108
= 695 10109
imp 10110 89
all 10111
imp 10112 89
* 1 10109
+ 10114 127
= 17 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10113 10120
imp 10121 89
imp 10122 89
imp 10106 10123
imp 10124 89
imp 10125 89
imp 2943 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
= 3334 10070
imp 10135 89
all 10136
imp 10137 89
+ 10075 3332
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 10066 10147
imp 10148 89
imp 10149 89
imp 2943 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10134 10158
+ 896 542
= 184 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 3667
all 10165
all 10166
+ 542 127
s 10168
+ 10169 1
+ 549 142
s 10171
* 10172 5
s 10173
= 10170 10174
imp 10175 89
all 10176
imp 10177 89
* 1 10174
+ 10179 10168
= 17 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
imp 10187 89
imp 10167 10188
imp 10189 89
imp 10190 89
imp 2943 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 9796 10199
all 10200
imp 713 4772
all 10202
all 10203
imp 10204 2066
imp 10205 89
imp 10206 89
imp 2943 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
+ 903 542
= 184 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 4772
all 10221
all 10222
+ 720 142
s 10224
* 10225 5
s 10226
= 3334 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 3332
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
imp 10240 89
imp 10223 10241
imp 10242 89
imp 10243 89
imp 2943 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10215 10252
all 10253
all 10254
imp 4040 10255
spec 3363 17 4142
spec 10256 5 10257
mp 3912 10258 4142
spec 10201 2552 10259
spec 10159 64 10260
mp 3402 10261 4142
subst 10095 6207 6413 10099 10262
subst 10029 10030 10031 10057 10263
intro 10264
gen 10265
mp 9911 9999 10266
intro 10267
gen 10268
gen 10269
mp 3406 9873 10270
intro 10271
imp 2082 3138
all 10273
all 10274
imp 10275 2184
imp 10276 89
imp 10277 89
imp 2943 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
+ 720 2078
= 184 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 3138
all 10292
all 10293
+ 542 591
s 10295
* 10296 5
s 10297
= 3334 10298
imp 10299 89
all 10300
imp 10301 89
* 1 10298
+ 10303 3332
= 17 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
imp 10311 89
imp 10294 10312
imp 10313 89
imp 10314 89
imp 2943 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10286 10323
all 10324
imp 3360 10325
all 10326
+ 549 0
= 184 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 3007
all 10333
all 10334
+ 394 0
s 10336
* 10337 5
s 10338
= 3523 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 3521
= 17 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
imp 10352 89
imp 10335 10353
imp 10354 89
imp 10355 89
imp 2943 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 5871 10364
all 10365
ind 3360
+ 720 0
= 184 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 3138
all 10373
all 10374
+ 542 0
s 10376
* 10377 5
s 10378
= 3334 10379
imp 10380 89
all 10381
imp 10382 89
* 1 10379
+ 10384 3332
= 17 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10383 10390
imp 10391 89
imp 10392 89
imp 10375 10393
imp 10394 89
imp 10395 89
imp 2943 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 5860 2982
imp 10405 89
imp 10406 89
imp 2943 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 5920 2982
imp 10416 89
imp 10417 89
imp 2943 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 5931 6022
imp 10426 10427
imp 1970 3667
all 10429
all 10430
imp 10431 4182
imp 10432 89
imp 10433 89
imp 2943 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10431 2157
imp 10443 89
imp 10444 89
imp 2943 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 119
imp 10442 10454
all 10455
spec 5403 0 5404
spec 10456 0 10457
spec 10428 1 10458
spec 2993 17 4142
mp 10415 10459 10460
mp 5871 10461 4142
+ 10337 1
= 10463 9958
imp 10464 89
all 10465
imp 10466 89
+ 9963 10336
= 17 10468
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10467 10473
imp 10474 89
imp 10475 89
imp 10002 10476
imp 10477 89
imp 10478 89
imp 2943 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
+ 127 0
= 1 10488
add0 17
law 10490
refl 4953
law 10492
subst 10489 4953 17 10491 10493
= 1 4953
refl 4951
law 10496
subst 10495 4951 5 4957 10497
subst 4040 5 4951 10498 4142
subst 10487 17 4953 10494 10499
subst 10404 0 1 10462 10500
intro 10501
gen 10502
mp 10366 10367 10503
imp 3681 89
all 10505
imp 10215 89
all 10507
imp 10508 89
spec 3076 127 4142
spec 10509 5 10510
+ 896 2470
= 184 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 3667
all 10517
all 10518
+ 2330 1
+ 549 593
s 10521
* 10522 5
s 10523
= 10520 10524
imp 10525 89
all 10526
imp 10527 89
* 1 10524
+ 10529 2329
= 17 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 10528 10535
imp 10536 89
imp 10537 89
imp 10519 10538
imp 10539 89
imp 10540 89
imp 2943 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
+ 896 549
= 184 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 3667
all 10555
all 10556
+ 549 394
s 10558
* 10559 5
s 10560
= 10170 10561
imp 10562 89
all 10563
imp 10564 89
* 1 10561
+ 10566 10168
= 17 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10565 10572
imp 10573 89
imp 10574 89
imp 10557 10575
imp 10576 89
imp 10577 89
imp 2943 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 1777 1846
all 10587
imp 10588 89
+ 903 3713
= 184 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 4772
all 10595
all 10596
+ 549 127
s 10598
+ 10599 1
s 10287
* 10601 5
s 10602
= 10600 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 10598
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
imp 10616 89
imp 10597 10617
imp 10618 89
imp 10619 89
imp 2943 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10588 209
imp 10589 119
imp 10630 89
imp 10629 10631
= 592 3196
imp 10633 89
all 10634
imp 10635 89
+ 3201 142
= 17 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10644 89
imp 7148 10645
imp 10646 89
imp 10647 89
imp 2943 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 3717 4772
all 10657
all 10658
imp 10659 3837
imp 10660 89
imp 10661 89
imp 2943 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 398 1203
imp 3081 10671
all 10672
imp 10673 3222
imp 10673 89
imp 10675 1205
imp 10676 89
imp 10674 10677
imp 10678 89
imp 10670 10679
imp 8627 10680
imp 8630 4698
imp 10682 89
imp 10683 89
imp 2943 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 6129 6640
all 10693
all 10694
imp 10695 6149
imp 10696 89
imp 10697 89
imp 2943 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 8465 3222
imp 8465 89
imp 10708 1205
imp 10709 89
imp 10707 10710
imp 10711 89
imp 10706 10712
imp 10692 10713
all 10714
imp 2199 8415
all 10716
all 10717
imp 10718 2270
imp 10719 89
imp 10720 89
imp 2943 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 3191 8415
all 10730
all 10731
imp 10732 3210
imp 10733 89
imp 10734 89
imp 2943 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 3129 1846
all 10744
imp 10745 3222
imp 10745 89
imp 10747 1205
imp 10748 89
imp 10746 10749
imp 10750 89
imp 10743 10751
imp 10729 10752
all 10753
all 10754
spec 3232 142 4142
spec 10755 17 10756
spec 10715 1 10757
spec 10681 5 10758
mp 3681 10759 4142
mp 10656 10760 4142
mp 10630 4142 4142
intro 10762
intro 10763
mp 10632 10761 10764
intro 10765
dne 10766
mp 10589 10767 4142
subst 1399 5 1 10768 6003
imp 541 4772
all 10770
all 10771
+ 10172 1
= 10773 9958
imp 10774 89
all 10775
imp 10776 89
+ 9963 10171
= 17 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10777 10783
imp 10784 89
imp 10785 89
imp 10772 10786
imp 10787 89
imp 10788 89
imp 2943 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
s 148
+ 142 183
= 3333 1
+ 17 142
+ 51 10801
+ 394 313
= 1 10803
= 10803 1
+ 142 5076
+ 51 127
+ 394 10807
= 10808 1
+ 51 148
+ 51 3332
= 10811 246
+ 1 394
= 2518 10813
spec 15 142 4142
spec 10814 17 10815
refl 10810
law 10817
subst 10812 148 10801 10816 10818
+ 394 246
+ 51 2518
= 10820 10821
+ 542 8
+ 5 2669
= 10823 10824
all 10825
spec 34 142 4142
spec 10826 51 10827
spec 10822 17 10828
subst 10809 10810 10802 10819 10829
= 10803 2518
= 313 1
spec 5081 51 5082
+ 127 51
= 1 10834
= 10834 1
s 10488
= 10837 208
refl 4954
law 10839
subst 10838 4953 17 10491 10840
addS 17 0
law 10842
subst 10836 4954 183 10841 10843
refl 4948
law 10845
subst 10835 4948 183 10844 10846
subst 10832 4948 5076 10833 10847
refl 10799
law 10849
subst 10831 183 5076 10848 10850
subst 10805 10806 10802 10830 10851
subst 10804 10799 10802 10852 10850
+ 10801 51
+ 127 394
+ 10855 51
= 10856 1
+ 51 142
+ 17 10858
+ 127 246
+ 51 128
= 10860 10861
+ 142 8
+ 5 143
= 10863 10864
all 10865
spec 34 17 4142
spec 10866 51 10867
spec 10862 142 10868
+ 142 51
+ 17 10870
+ 394 51
+ 127 10872
= 10873 128
spec 10814 51 10815
refl 10871
law 10876
subst 10874 10870 10858 10875 10877
+ 10855 1
+ 127 2518
= 10879 10880
+ 142 5
+ 10882 1
= 10883 10863
all 10884
spec 23 17 4142
spec 10885 142 10886
spec 10881 51 10887
subst 10857 10871 10859 10878 10888
subst 10857 10859 10802 10869 10889
s 10801
= 1 10856
+ 10801 0
s 10893
+ 10855 0
s 10895
= 10896 208
add0 10801
law 10898
refl 10894
law 10900
subst 10897 10893 10801 10899 10901
addS 10801 0
law 10903
subst 10857 10894 10891 10902 10904
refl 10854
law 10906
subst 10892 10854 10891 10905 10907
= 3333 208
refl 10798
law 10910
subst 10909 148 10801 10816 10911
subst 10800 10891 10854 10908 10912
subst 10800 10854 10802 10890 10913
subst 10800 10802 10799 10853 10914
+ 903 720
s 10916
= 184 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 4772
all 10922
all 10923
s 2318
s 10925
* 10926 5
s 10927
= 695 10928
imp 10929 89
all 10930
imp 10931 89
* 1 10928
+ 10933 127
= 17 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10932 10939
imp 10940 89
imp 10941 89
imp 10924 10942
imp 10943 89
imp 10944 89
imp 2943 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
refl 128
law 10954
= 59 2329
imp 10956 89
all 10957
imp 10958 89
imp 10959 1203
imp 1777 10960
all 10961
imp 10962 89
= 184 10916
imp 10964 89
all 10965
imp 10966 89
imp 10967 4772
all 10968
all 10969
* 10925 5
s 10971
= 695 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 127
= 17 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10985 89
imp 10970 10986
imp 10987 89
imp 10988 89
imp 2943 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
= 59 10558
imp 10998 89
all 10999
imp 11000 89
imp 11001 1203
imp 3081 11002
all 11003
imp 11004 89
imp 11005 10953
imp 10997 11006
imp 2082 6640
all 11008
all 11009
imp 11010 2184
imp 11011 89
imp 11012 89
imp 2943 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 3002 11021
imp 8842 11022
all 11023
spec 3042 142 4142
spec 11024 148 11025
spec 11007 128 11026
mp 10586 11027 4142
imp 10962 10588
imp 10588 10962
imp 11030 89
imp 11029 11031
+ 549 17
= 59 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 1203
imp 3081 11038
all 11039
imp 11040 9438
imp 9438 11040
imp 11042 89
imp 11041 11043
imp 11044 89
spec 3313 142 4142
spec 11045 17 11046
mp 11029 4142 4142
intro 11048
intro 11049
mp 11032 11047 11050
intro 11051
dne 11052
mp 10962 11053 4142
mp 10588 4142 11054
intro 11055
mp 10963 11028 11056
subst 10953 128 128 10955 11057
subst 10797 10798 10799 10915 11058
subst 10628 1 5 10769 11059
mp 10549 4142 11060
intro 11061
mp 10629 4142 4142
intro 11063
intro 11064
mp 10632 10761 11065
intro 11066
dne 11067
mp 10588 11068 4142
subst 1399 5 208 11069 6003
+ 549 591
s 11071
+ 11072 1
= 11073 9958
imp 11074 89
all 11075
imp 11076 89
+ 9963 11071
= 17 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 89
imp 10772 11086
imp 11087 89
imp 11088 89
imp 2943 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
s 128
+ 127 208
s 10882
= 11100 1
+ 51 5080
+ 142 6
= 1 11103
= 11103 1
+ 142 4020
= 11106 1
+ 51 10882
= 11108 246
+ 1 142
= 143 11110
spec 15 127 4142
spec 11111 1 11112
refl 10861
law 11114
subst 11109 128 5080 11113 11115
+ 142 246
+ 51 143
= 11117 11118
+ 394 8
+ 5 2518
= 11120 11121
all 11122
spec 34 127 4142
spec 11123 51 11124
spec 11119 1 11125
subst 11107 10861 11102 11116 11126
= 11103 143
refl 11099
law 11129
subst 11128 208 246 6333 11130
subst 11105 10860 11102 11127 11131
subst 11104 11099 11102 11132 11130
+ 5080 51
+ 5 142
+ 11135 51
= 11136 1
+ 1 10807
spec 7439 127 7441
+ 1 10834
+ 5 10870
= 11141 8
spec 11111 51 11112
refl 11140
law 11144
subst 11142 10834 10807 11143 11145
+ 11135 1
= 11147 10864
spec 22 127 7454
spec 11148 51 11149
subst 11137 11140 11138 11146 11150
subst 11137 11138 11102 11139 11151
s 5080
= 1 11136
+ 5080 0
s 11155
+ 11135 0
s 11157
= 11158 208
add0 5080
law 11160
refl 11156
law 11162
subst 11159 11155 5080 11161 11163
addS 5080 0
law 11165
subst 11137 11156 11153 11164 11166
refl 11134
law 11168
subst 11154 11134 11153 11167 11169
= 11100 208
refl 11098
law 11172
subst 11171 128 5080 11113 11173
subst 11101 11153 11134 11170 11174
subst 11101 11134 11102 11152 11175
subst 11101 11102 11099 11133 11176
= 1273 10928
imp 11178 89
all 11179
imp 11180 89
+ 10933 313
= 17 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 89
imp 10924 11190
imp 11191 89
imp 11192 89
imp 2943 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11004 11201
imp 10997 11202
imp 11010 3056
imp 11204 89
imp 11205 89
imp 2943 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 3000 11214
imp 8842 11215
all 11216
spec 3071 142 4142
spec 11217 148 11218
spec 11203 128 11219
mp 10586 11220 4142
mp 11030 4142 4142
intro 11222
intro 11223
mp 11032 11047 11224
intro 11225
dne 11226
mp 10588 11227 4142
mp 10962 11221 11228
subst 10953 11098 11099 11177 11229
subst 11097 10798 10799 10915 11230
subst 10628 208 5 11070 11231
mp 10549 4142 11232
intro 11233
mp 10589 11062 11234
intro 11235
dne 11236
intro 11237
imp 8616 2540
imp 11239 89
imp 11240 89
imp 2943 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
= 10600 10972
imp 11250 89
all 11251
imp 11252 89
+ 10977 10598
= 17 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
imp 11261 89
imp 10970 11262
imp 11263 89
imp 11264 89
imp 2943 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11249 11273
spec 11274 1 4142
mp 3681 11275 4142
mp 10586 11238 11276
mp 10549 4142 11277
intro 11278
gen 11279
mp 10506 10511 11280
intro 11281
dne 11282
intro 11283
gen 11284
intro 11285
gen 11286
mp 10327 10504 11287
intro 11288
gen 11289
gen 11290
mp 3364 10272 11291
intro 11292
= 59 3521
imp 11294 89
all 11295
imp 11296 89
imp 11297 1203
imp 527 11298
spec 11299 1 4142
mp 446 11300 4142
= 70 10882
imp 11302 89
all 11303
imp 11304 89
imp 944 11305
imp 2806 11306
spec 3298 1 4142
spec 3297 17 11308
spec 11307 5 11309
mp 446 11310 4142
mp 298 11311 4142
mp 3304 11301 11312
intro 11313
intro 11314
gen 11315
intro 11316
mp 3308 4142 11317
spec 3022 1 4142
mp 446 11319 4142
imp 11305 944
imp 2806 11321
spec 1567 1 4142
spec 1566 17 11323
spec 11322 5 11324
mp 446 11325 4142
mp 3304 11326 4142
mp 298 11320 11327
intro 11328
intro 11329
gen 11330
intro 11331
mp 3309 11318 11332
intro 11333
gen 11334
gen 11335
mp 3314 11293 11336
intro 11337
= 1620 3300
imp 11339 89
all 11340
imp 11341 89
= 1620 17
imp 11343 89
all 11344
= 1588 3521
imp 11346 89
all 11347
imp 11348 89
* 142 8
= 11350 3300
spec 11347 8 4142
* 394 18
= 11353 1
+ 761 1620
* 394 17
+ 11356 1586
= 11357 1
= 1587 143
refl 1630
law 11360
subst 11359 1620 17 4142 11361
+ 1 1586
= 11357 11363
refl 11355
law 11365
subst 11364 761 127 4142 11366
subst 11358 1630 3300 11362 11367
* 394 25
+ 11356 1588
= 11369 11370
* 542 8
+ 5166 2719
= 11372 11373
all 11374
spec 74 142 4142
spec 11375 5 11376
spec 11371 1 11377
subst 11354 11355 3300 11368 11378
mp 11351 11352 11379
intro 11380
mp 11349 4142 11381
intro 11382
gen 11383
mp 11345 4142 11384
intro 11385
dne 11386
mp 11342 4142 11387
intro 11388
gen 11389
mp 271 4142 11390
intro 11391
dne 11392
intro 11393
intro 11394
gen 11395
gen 11396
gen 11397
mp 3299 11338 11398
intro 11399
imp 2082 3274
all 11401
all 11402
imp 11403 2184
imp 11404 89
imp 11405 89
imp 2943 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 3038 11414
all 11415
imp 3290 11416
all 11417
imp 8085 1830
all 11419
imp 11420 2959
imp 11420 89
imp 11422 2973
imp 11423 89
imp 11421 11424
imp 11425 89
imp 355 11426
imp 1970 11427
all 11428
all 11429
imp 11430 2157
imp 11431 89
imp 11432 89
imp 2943 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 3122 11441
all 11442
ind 3290
imp 5972 2157
imp 11445 89
imp 11446 89
imp 2943 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 3111 2982
imp 11456 89
imp 11457 89
imp 2943 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 5871 6022
imp 10415 11467
imp 5920 4182
imp 11469 89
imp 11470 89
imp 2943 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 5931 119
imp 11479 11480
all 11481
imp 3670 2270
imp 11483 89
imp 11484 89
imp 2943 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 3681 119
imp 11493 11494
all 11495
all 11496
spec 3186 5 4142
spec 11497 0 11498
spec 11482 0 11499
spec 11468 1 11500
mp 11466 11501 9996
mp 3122 11502 4142
spec 2993 69 4142
subst 11455 0 1 11503 11504
intro 11505
gen 11506
mp 11443 11444 11507
imp 3152 89
all 11509
imp 9796 89
all 11511
imp 11512 89
spec 3076 17 4142
spec 11513 5 11514
imp 3191 3485
all 11516
all 11517
imp 11518 10645
imp 11519 89
imp 11520 89
imp 2943 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 5906 2234
imp 11530 89
imp 11531 89
imp 2943 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 3720 3837
imp 11541 89
imp 11542 89
imp 2943 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 3194 10645
imp 11552 89
imp 11553 89
imp 2943 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 3684 2387
imp 11563 89
imp 11564 89
imp 2943 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 1777 10671
all 11574
imp 11575 3222
imp 11575 89
imp 11577 1205
imp 11578 89
imp 11576 11579
imp 11580 89
imp 3848 11581
imp 11573 11582
imp 8016 4698
imp 11584 89
imp 11585 89
imp 2943 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 8043 3222
imp 8044 1205
imp 11596 89
imp 11595 11597
imp 11598 89
imp 6160 11599
imp 11594 11600
all 11601
imp 7675 2270
imp 11603 89
imp 11604 89
imp 2943 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 3191 6640
all 11614
all 11615
imp 11616 3210
imp 11617 89
imp 11618 89
imp 2943 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 2998 1846
all 11628
imp 11629 3222
imp 11629 89
imp 11631 1205
imp 11632 89
imp 11630 11633
imp 11634 89
imp 11627 11635
imp 11613 11636
all 11637
all 11638
spec 3232 127 4142
spec 11639 17 11640
spec 11602 1 11641
spec 11583 5 11642
mp 3152 11643 4142
mp 11562 11644 4142
mp 3157 4142 4142
intro 11646
intro 11647
mp 3159 11645 11648
intro 11649
dne 11650
mp 3156 11651 4142
subst 1399 5 1 11652 6003
= 59 3415
imp 11654 89
all 11655
imp 11656 89
imp 11657 1846
all 11658
imp 11659 89
imp 3643 2540
imp 11661 89
imp 11662 89
imp 2943 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
= 59 3987
imp 11672 89
all 11673
imp 11674 89
imp 11675 10671
all 11676
imp 11677 89
imp 11678 11551
imp 11671 11679
imp 2082 4550
all 11681
all 11682
imp 11683 2184
imp 11684 89
imp 11685 89
imp 2943 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11422 11694
imp 8774 11695
all 11696
spec 3042 751 4142
spec 11697 17 11698
spec 11680 1 11699
mp 11540 11700 4142
= 1620 7984
imp 11702 89
all 11703
imp 11704 89
= 1588 3415
imp 11706 89
all 11707
imp 11708 89
imp 11675 1811
all 11710
imp 1777 1811
all 11712
imp 11711 11713
imp 11709 11714
imp 1813 9438
imp 6694 11716
all 11717
spec 3239 127 4142
spec 11718 751 11719
spec 11715 17 11720
= 3373 751
spec 11703 142 4142
= 1 7984
* 1 394
= 1588 11725
spec 66 142 4142
spec 11726 127 11727
refl 751
law 11729
subst 11724 751 3373 11728 11730
mp 11722 11723 11731
intro 11732
mp 11705 11721 11733
mp 11659 11734 4142
mp 3154 4142 11735
intro 11736
mp 11660 11701 11737
subst 11551 1 5 11653 11738
mp 11529 4142 11739
intro 11740
mp 3155 4142 4142
intro 11742
intro 11743
mp 3159 11645 11744
intro 11745
dne 11746
mp 3154 11747 4142
subst 1399 5 208 11748 6003
= 1273 3723
imp 11750 89
all 11751
imp 11752 89
+ 3728 313
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11761 89
imp 3720 11762
imp 11763 89
imp 11764 89
imp 2943 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11677 11773
imp 11671 11774
imp 11683 3056
imp 11776 89
imp 11777 89
imp 2943 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11420 11786
imp 8774 11787
all 11788
spec 3071 751 4142
spec 11789 17 11790
spec 11775 1 11791
mp 11540 11792 4142
imp 10588 3156
imp 11794 89
imp 11659 11795
imp 11795 11659
imp 11797 89
imp 11796 11798
imp 11713 89
imp 9438 11800
imp 11801 89
imp 11711 11802
imp 11802 11711
imp 11804 89
imp 11803 11805
imp 11806 89
* 720 127
= 59 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 1811
all 11813
imp 8334 3250
imp 11815 89
imp 11814 11816
imp 11816 11814
imp 11818 89
imp 11817 11819
imp 11820 89
all 11821
spec 3259 142 4142
spec 11822 127 11823
spec 11807 17 11824
mp 11797 4142 4142
intro 11826
intro 11827
mp 11799 11825 11828
intro 11829
dne 11830
imp 11713 9438
imp 4681 11832
spec 9460 127 9461
spec 11833 17 11834
mp 4662 11835 4142
mp 3154 11836 4142
mp 10588 4142 11837
mp 3154 11838 4142
intro 11839
mp 11795 11831 11840
mp 11659 11793 11841
subst 11551 208 5 11749 11842
mp 11529 4142 11843
intro 11844
mp 3156 11741 11845
intro 11846
dne 11847
intro 11848
imp 6553 11671
spec 11850 1 4142
mp 3152 11851 4142
mp 11540 11849 11852
mp 11529 4142 11853
intro 11854
gen 11855
mp 11510 11515 11856
intro 11857
dne 11858
intro 11859
gen 11860
intro 11861
gen 11862
mp 11418 11508 11863
intro 11864
gen 11865
gen 11866
mp 3294 11400 11867
intro 11868
= 268 378
imp 11870 89
all 11871
imp 11872 89
= 1620 751
imp 11874 89
all 11875
imp 11876 89
= 59 7984
imp 11878 89
all 11879
imp 11880 89
imp 11881 1811
all 11882
imp 398 1811
all 11884
imp 11883 11885
imp 11877 11886
imp 1813 11713
imp 2564 11888
all 11889
spec 3239 17 4142
spec 11890 69 11891
spec 11887 1 11892
= 69 69
spec 11871 5 4142
refl 69
law 11896
mp 11894 11895 11897
intro 11898
mp 11873 11893 11899
mp 3249 11900 4142
mp 3235 4142 11901
= 70 378
imp 11903 89
all 11904
imp 11905 89
= 268 751
imp 11907 89
all 11908
imp 11909 89
imp 11883 3235
imp 11910 11911
imp 11345 89
imp 1813 11885
imp 11913 11914
all 11915
spec 3239 5 4142
spec 11916 69 11917
spec 11912 1 11918
= 1069 69
spec 11904 17 4142
= 1 378
spec 7007 5 7008
subst 11922 69 1069 11923 11897
mp 11920 11921 11924
intro 11925
mp 11906 11919 11926
mp 3249 11927 4142
mp 1813 11902 11928
intro 11929
intro 11930
mp 3253 4142 11931
imp 3247 446
imp 446 3247
imp 11934 89
imp 11933 11935
imp 298 10671
all 11937
imp 298 8041
all 11939
imp 11881 527
imp 527 11881
imp 11942 89
imp 11941 11943
imp 11944 89
imp 11940 11945
* 542 17
= 59 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 298
imp 298 11951
imp 11953 89
imp 11952 11954
imp 11955 89
imp 9440 11956
all 11957
spec 1856 127 4142
spec 11958 17 11959
spec 11946 1 11960
imp 446 10671
all 11962
imp 3235 1813
imp 2786 11964
spec 3239 1 4142
spec 3238 5 11966
spec 11965 127 11967
mp 298 11968 4142
imp 11713 11940
spec 3242 127 4142
spec 11970 5 11971
mp 3626 11972 4142
mp 11963 11969 11973
mp 11938 11961 11974
mp 11933 4142 4142
intro 11976
intro 11977
mp 11936 11975 11978
intro 11979
dne 11980
mp 3247 11981 4142
mp 446 11319 11982
mp 298 11983 4142
intro 11984
intro 11985
gen 11986
intro 11987
mp 1813 4142 4142
intro 11989
intro 11990
mp 3251 4142 11991
intro 11992
dne 11993
mp 1813 11988 11994
intro 11995
mp 3235 4142 4142
intro 11997
intro 11998
mp 3251 4142 11999
intro 12000
dne 12001
mp 3235 11996 12002
intro 12003
mp 3252 12004 4142
intro 12005
mp 3254 11932 12006
intro 12007
gen 12008
gen 12009
gen 12010
mp 3260 11869 12011
intro 12012
mp 298 11320 4142
intro 12014
intro 12015
gen 12016
intro 12017
gen 12018
gen 12019
mp 3243 12013 12020
intro 12021
= 70 394
imp 12023 89
all 12024
imp 12025 89
imp 2461 944
imp 12026 12027
spec 1158 1 4142
spec 1157 127 12029
spec 12028 17 12030
mp 527 12031 4142
mp 1645 12032 4142
mp 446 11319 12033
mp 298 12034 4142
intro 12035
intro 12036
gen 12037
intro 12038
intro 12039
gen 12040
gen 12041
gen 12042
mp 3240 12022 12043
intro 12044
= 7811 3196
imp 12046 89
all 12047
imp 12048 89
+ 3201 591
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 3194 12058
imp 12059 89
imp 12060 89
imp 2943 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 3751 3737
imp 12070 89
imp 12071 89
imp 2943 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 3848 119
imp 12080 12081
= 592 6135
imp 12083 89
all 12084
imp 12085 89
+ 6140 142
= 17 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12086 12092
imp 12093 89
imp 12094 89
imp 6132 12095
imp 12096 89
imp 12097 89
imp 2943 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 6160 119
imp 12106 12107
all 12108
imp 7686 119
imp 11613 12110
all 12111
all 12112
spec 3186 127 4142
spec 12113 183 12114
spec 12109 1 12115
spec 12082 6 12116
mp 3221 12117 4142
imp 3751 11762
imp 12119 89
imp 12120 89
imp 2943 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 11575 12129
imp 6553 12130
imp 2082 4772
all 12132
all 12133
imp 12134 3056
imp 12135 89
imp 12136 89
imp 2943 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 3083 12145
imp 10215 12146
all 12147
spec 3071 127 4142
spec 12148 17 12149
spec 12131 5 12150
mp 3181 12151 4142
mp 3154 12152 4142
mp 12069 12118 12153
intro 12154
mp 3223 4142 12155
spec 12082 5 12116
mp 3221 12157 4142
imp 11577 3848
imp 6553 12159
imp 12134 2184
imp 12161 89
imp 12162 89
imp 2943 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 3085 12171
imp 10215 12172
all 12173
spec 3042 127 4142
spec 12174 17 12175
spec 12160 5 12176
mp 3181 12177 4142
mp 3156 12178 4142
mp 11562 12158 12179
intro 12180
mp 3224 12156 12181
intro 12182
intro 12183
intro 12184
gen 12185
gen 12186
gen 12187
gen 12188
mp 3233 12045 12189
intro 12190
imp 3221 119
imp 11562 12192
all 12193
all 12194
imp 3185 12195
all 12196
imp 5860 4182
imp 12198 89
imp 12199 89
imp 2943 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 5871 119
imp 12208 12209
all 12210
all 12211
ind 3185
imp 5931 206
spec 3124 17 4142
spec 12214 1 12215
mp 5871 12216 4142
refl 1
law 12218
subst 1205 1 0 12217 12219
spec 12214 5 12215
mp 12208 12221 4142
subst 768 0 1 12220 12222
intro 12223
intro 12224
gen 12225
gen 12226
mp 12212 12213 12227
imp 11575 8089
imp 11577 768
imp 12230 89
imp 12229 12231
imp 12232 89
imp 12233 89
imp 6553 12234
imp 12235 89
imp 12236 89
all 12237
imp 8043 209
imp 8044 119
imp 12240 89
imp 12239 12241
imp 12242 89
imp 12243 89
imp 8826 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 3848 12249
imp 11629 209
imp 11631 119
imp 12252 89
imp 12251 12253
imp 12254 89
imp 12255 89
imp 7686 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12171 12261
all 12262
spec 3169 127 4142
spec 12263 17 12264
spec 12250 5 12265
mp 11562 12266 4142
imp 9262 89
imp 12268 89
imp 8826 12269
imp 12270 89
imp 12271 89
all 12272
imp 8399 209
imp 8400 119
imp 12275 89
imp 12274 12276
imp 12277 89
imp 12278 89
imp 8397 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 6160 12284
imp 10718 2234
imp 12286 89
imp 12287 89
imp 2943 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 10745 209
imp 10747 119
imp 12298 89
imp 12297 12299
imp 12300 89
imp 12301 89
imp 12296 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 11021 12307
all 12308
spec 3169 142 4142
spec 12309 127 12310
spec 12285 5 12311
mp 12080 12312 4142
= 127 17
= 142 1
mp 9262 4142 9389
intro 12316
dne 12317
mp 8044 12318 4142
subst 1501 17 1 12319 6038
= 3986 4777
imp 12321 89
all 12322
imp 12323 89
+ 4782 394
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 89
imp 8373 12333
imp 12334 89
imp 12335 89
imp 2943 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 8397 768
imp 12344 12345
imp 9659 119
imp 9302 12347
all 12348
spec 12349 5 4142
spec 12346 1 12350
mp 11594 12351 4142
mp 8826 12352 4142
subst 768 1 17 12320 12353
imp 8043 8967
imp 8044 767
imp 12356 89
imp 12355 12357
mp 12356 4142 4142
intro 12359
intro 12360
mp 12358 4142 12361
intro 12362
dne 12363
mp 8044 12364 4142
subst 12315 5 17 12354 12365
mp 12314 4142 12366
intro 12367
mp 9262 4142 9492
intro 12369
dne 12370
mp 8043 12371 4142
subst 1501 17 208 12372 6038
= 183 208
subst 12374 5 1 12353 5069
subst 4915 208 17 12373 12375
mp 12355 4142 4142
intro 12377
intro 12378
mp 12358 4142 12379
intro 12380
dne 12381
mp 8043 12382 4142
subst 12315 6 17 12376 12383
mp 12314 4142 12384
intro 12385
mp 8044 12368 12386
intro 12387
dne 12388
intro 12389
mp 12268 4142 4142
intro 12391
intro 12392
mp 12270 4142 12393
intro 12394
dne 12395
mp 12268 12390 12396
intro 12397
mp 8826 4142 4142
intro 12399
intro 12400
mp 12270 4142 12401
intro 12402
dne 12403
mp 8826 12398 12404
intro 12405
mp 12271 12406 4142
mp 12314 4142 12407
intro 12408
gen 12409
mp 12273 12313 12410
intro 12411
dne 12412
intro 12413
mp 12233 4142 4142
intro 12415
intro 12416
mp 12235 4142 12417
intro 12418
dne 12419
mp 12233 12414 12420
intro 12421
mp 6553 4142 4142
intro 12423
intro 12424
mp 12235 4142 12425
intro 12426
dne 12427
mp 6553 12422 12428
intro 12429
mp 12236 12430 4142
mp 37 4142 12431
intro 12432
gen 12433
mp 12238 12267 12434
intro 12435
dne 12436
intro 12437
intro 12438
gen 12439
gen 12440
intro 12441
gen 12442
mp 12197 12228 12443
gen 12444
mp 3187 12191 12445
intro 12446
imp 12238 89
imp 8043 6017
imp 8044 4530
imp 12450 89
imp 12449 12451
imp 12452 89
imp 12453 89
imp 8826 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
* 593 17
s 12460
= 7 12461
imp 12462 89
all 12463
imp 12464 89
* 1 12461
+ 12466 5
= 127 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12465 12472
imp 12473 89
imp 12474 89
all 12475
= 394 348
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 337 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
all 12486
spec 365 5 4142
spec 12487 1 12488
spec 363 127 12489
= 142 208
imp 8399 12491
imp 8400 12315
imp 12493 89
imp 12492 12494
imp 12495 89
imp 12496 89
imp 8397 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
spec 12500 1 4142
= 142 2936
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 2935 12508
imp 12509 89
= 542 348
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 337 12515
imp 12516 89
= 542 2952
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 2951 12522
imp 12523 89
imp 3660 12524
= 542 2966
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 2965 12530
imp 12531 89
imp 3662 12532
imp 12533 89
imp 12525 12534
imp 12535 89
imp 12517 12536
imp 2368 12537
all 12538
all 12539
= 184 2373
imp 12541 89
all 12542
imp 12543 89
+ 2378 17
= 142 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
imp 12552 89
imp 12540 12553
imp 12554 89
imp 12555 89
imp 12510 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
spec 8824 17 4142
s 5084
= 246 12563
imp 12564 89
all 12565
imp 12566 89
* 1 12563
+ 12568 0
= 127 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12567 12574
imp 12575 89
* 1974 142
s 12577
= 2947 12578
imp 12579 89
all 12580
imp 12581 89
* 1 12578
+ 12583 6
= 394 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12582 12589
imp 12590 89
imp 3131 12591
= 7 12578
imp 12593 89
all 12594
imp 12595 89
+ 12583 5
= 394 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12596 12602
imp 12603 89
imp 3133 12604
imp 12605 89
imp 12592 12606
imp 12607 89
imp 2036 12608
imp 2199 12609
all 12610
all 12611
imp 12612 12475
imp 12613 89
imp 12614 89
imp 12576 12615
imp 12616 89
spec 12559 5 4142
mp 12576 4142 4142
= 695 3713
imp 12620 89
all 12621
imp 12622 89
= 7 414
imp 12624 89
all 12625
imp 12626 89
* 1 414
+ 12628 5
= 542 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12627 12634
imp 12635 89
* 1072 394
s 12637
= 2947 12638
imp 12639 89
all 12640
imp 12641 89
* 1 12638
+ 12643 6
= 542 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12642 12649
imp 12650 89
imp 9370 12651
= 7 12638
imp 12653 89
all 12654
imp 12655 89
+ 12643 5
= 542 12657
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
imp 12656 12662
imp 12663 89
imp 9372 12664
imp 12665 89
imp 12652 12666
imp 12667 89
imp 12636 12668
imp 12623 12669
* 1974 542
s 12671
= 2947 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 6
= 549 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
imp 4765 12685
= 7 12672
imp 12687 89
all 12688
imp 12689 89
+ 12677 5
= 549 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12690 12696
imp 12697 89
imp 4767 12698
imp 12699 89
imp 12686 12700
imp 12701 89
imp 558 12702
imp 6129 12703
all 12704
spec 12705 5 4142
spec 12670 1 12706
+ 549 1
= 12708 2470
imp 12709 89
all 12710
imp 12711 89
= 695 720
imp 12713 89
all 12714
imp 12715 89
+ 720 1
= 12717 5
imp 12718 89
all 12719
imp 12720 89
imp 12721 7923
imp 12716 12722
= 592 17
imp 12724 89
all 12725
imp 12726 89
= 592 5
imp 12728 89
all 12729
imp 12730 89
imp 123 12731
imp 12727 12732
all 12733
spec 140 6 4142
spec 12734 542 12735
spec 12723 2078 12736
mp 2199 12737 4142
spec 117 542 4142
mp 12712 12738 12739
mp 3191 12707 12740
mp 2036 12741 4142
intro 12742
intro 12743
gen 12744
gen 12745
mp 12612 4142 12746
mp 12474 12747 4142
intro 12748
mp 12614 12619 12749
intro 12750
mp 12617 12618 12751
intro 12752
mp 12561 12562 12753
intro 12754
mp 8826 4142 12755
* 948 17
s 12757
= 2947 12758
imp 12759 89
all 12760
imp 12761 89
* 1 12758
+ 12763 6
= 127 12764
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 12762 12769
imp 12770 89
= 592 12758
imp 12772 89
all 12773
imp 12774 89
+ 12763 142
= 127 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
* 3721 127
s 12784
= 3986 12785
imp 12786 89
all 12787
imp 12788 89
* 1 12785
+ 12790 394
= 142 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12789 12796
imp 12797 89
= 7 12785
imp 12799 89
all 12800
imp 12801 89
+ 12790 5
= 142 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12802 12808
imp 12809 89
imp 12810 12315
imp 12798 12811
* 6133 142
s 12813
= 184 12814
imp 12815 89
all 12816
imp 12817 89
* 1 12814
+ 12819 17
= 394 12820
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
imp 12818 12825
imp 12826 89
= 7 12814
imp 12828 89
all 12829
imp 12830 89
+ 12819 5
= 394 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12831 12837
imp 12838 89
imp 12839 119
imp 12827 12840
all 12841
= 184 414
imp 12843 89
all 12844
imp 12845 89
+ 12628 17
= 542 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12846 12852
imp 12853 89
imp 12636 119
imp 12854 12855
all 12856
all 12857
= 549 492
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 490 12863
imp 12864 89
= 549 647
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 646 12870
imp 12871 89
imp 12872 119
imp 12865 12873
all 12874
all 12875
all 12876
spec 660 17 4142
spec 12877 5 12878
spec 12858 591 12879
spec 12842 127 12880
spec 12812 208 12881
mp 12783 12882 4142
imp 8043 12771
= 7 12758
imp 12885 89
all 12886
imp 12887 89
+ 12763 5
= 127 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12888 12894
imp 12895 89
imp 8044 12896
imp 12897 89
imp 12884 12898
= 3986 593
imp 12900 89
all 12901
imp 12902 89
= 4477 2078
imp 12904 89
all 12905
imp 12906 89
* 2078 127
s 12908
= 7 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 5
= 142 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
= 2947 12785
imp 12923 89
all 12924
imp 12925 89
+ 12790 6
= 142 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
imp 8399 12934
imp 8400 12810
imp 12936 89
imp 12935 12937
imp 12938 89
imp 12922 12939
imp 12907 12940
imp 3191 12609
all 12942
spec 12943 142 4142
spec 12941 1 12944
spec 107 591 4142
mp 12903 12945 12946
mp 12474 12947 4142
mp 12884 4142 4142
intro 12949
intro 12950
mp 12899 12948 12951
intro 12952
dne 12953
mp 8043 12954 4142
mp 12771 12883 12955
intro 12956
mp 12449 4142 12957
spec 12812 1 12881
mp 12783 12959 4142
mp 12897 4142 4142
intro 12961
intro 12962
mp 12899 12948 12963
intro 12964
dne 12965
mp 8044 12966 4142
mp 12896 12960 12967
intro 12968
mp 12450 12958 12969
intro 12970
mp 12453 12756 12971
intro 12972
mp 12456 12503 12973
intro 12974
mp 12502 4142 12975
intro 12976
gen 12977
mp 12476 12490 12978
intro 12979
dne 12980
intro 12981
mp 2183 4142 4142
intro 12983
intro 12984
mp 3028 4142 12985
intro 12986
dne 12987
mp 2183 12982 12988
intro 12989
mp 3027 4142 4142
intro 12991
intro 12992
mp 3028 4142 12993
intro 12994
dne 12995
mp 3027 12990 12996
intro 12997
mp 3029 4142 4142
intro 12999
intro 13000
mp 3031 4142 13001
intro 13002
dne 13003
mp 3029 12998 13004
intro 13005
mp 2943 4142 4142
intro 13007
intro 13008
mp 3031 4142 13009
intro 13010
dne 13011
mp 2943 13006 13012
intro 13013
mp 3032 13014 4142
mp 12459 4142 13015
intro 13016
gen 13017
mp 3034 4142 13018
intro 13019
dne 13020
mp 12448 4142 13021
intro 13022
gen 13023
mp 3037 4142 13024
intro 13025
dne 13026
intro 13027
gen 13028
gen 13029
gen 13030
mp 3170 12447 13031
intro 13032
= 592 12563
imp 13034 89
all 13035
imp 13036 89
+ 12568 142
= 127 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
= 7 12563
imp 13046 89
all 13047
imp 13048 89
+ 12568 5
= 127 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13049 13055
imp 13056 89
imp 13057 4530
imp 13045 13058
s 5086
= 184 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 17
= 142 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
= 7 13060
imp 13074 89
all 13075
imp 13076 89
+ 13065 5
= 142 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13077 13083
imp 13084 89
imp 13085 119
imp 13073 13086
all 13087
= 542 492
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
imp 490 13093
imp 13094 89
= 542 647
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 646 13100
imp 13101 89
imp 13102 119
imp 13095 13103
all 13104
all 13105
all 13106
spec 660 5 4142
spec 13107 1 13108
spec 658 0 13109
spec 13088 17 13110
spec 13059 0 13111
mp 2156 13112 4142
mp 2943 13113 4142
intro 13114
mp 2156 4142 4142
intro 13116
intro 13117
mp 3112 4142 13118
intro 13119
dne 13120
mp 2156 13115 13121
intro 13122
mp 3111 4142 4142
intro 13124
intro 13125
mp 3112 4142 13126
intro 13127
dne 13128
mp 3111 13123 13129
intro 13130
mp 3113 4142 4142
intro 13132
intro 13133
mp 3115 4142 13134
intro 13135
dne 13136
mp 3113 13131 13137
intro 13138
mp 3115 4142 13009
intro 13140
dne 13141
mp 2943 13139 13142
intro 13143
mp 3116 13144 4142
mp 780 4142 13145
intro 13146
gen 13147
mp 3118 4142 13148
intro 13149
dne 13150
mp 781 4142 13151
intro 13152
gen 13153
mp 3121 4142 13154
intro 13155
dne 13156
intro 13157
gen 13158
gen 13159
mp 3125 13033 13160
intro 13161
spec 3076 1 4142
spec 3075 1 13163
gen 13164
mp 3108 13162 13165
intro 13166
imp 3038 89
all 13168
imp 13169 89
imp 3075 13170
all 13171
imp 3122 89
all 13173
imp 13174 89
ind 3075
spec 13173 0 4142
spec 2993 1 4142
mp 2993 13177 13178
intro 13179
mp 13175 13176 13180
imp 3221 89
all 13182
imp 13183 89
spec 13182 1 4142
imp 3156 3221
imp 3152 13186
imp 2082 3667
all 13188
all 13189
imp 13190 2184
imp 13191 89
imp 13192 89
imp 2943 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 2961 13201
imp 9796 13202
all 13203
spec 3042 17 4142
spec 13204 5 13205
spec 13187 1 13206
mp 3021 13207 4142
mp 3024 13208 4142
mp 3038 13185 13209
intro 13210
mp 13184 4142 13211
intro 13212
spec 13182 208 4142
= 1273 3196
imp 13215 89
all 13216
imp 13217 89
+ 3201 313
= 17 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13218 13224
imp 13225 89
imp 13226 89
imp 3194 13227
imp 13228 89
imp 13229 89
imp 2943 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 3154 13238
imp 3152 13239
imp 13190 3056
imp 13241 89
imp 13242 89
imp 2943 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 2945 13251
imp 9796 13252
all 13253
spec 3071 17 4142
spec 13254 5 13255
spec 13240 1 13256
mp 3021 13257 4142
mp 3023 13258 4142
mp 3067 13214 13259
intro 13260
mp 13184 4142 13261
intro 13262
mp 3024 13213 13263
intro 13264
dne 13265
mp 13184 4142 13266
intro 13267
gen 13268
mp 3074 4142 13269
intro 13270
dne 13271
intro 13272
gen 13273
mp 13172 13181 13274
gen 13275
mp 3077 13167 13276
intro 13277
+ 948 1
= 13279 3723
imp 13280 89
all 13281
imp 13282 89
+ 3728 593
= 17 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13283 13289
imp 13290 89
imp 13291 89
imp 3751 13292
imp 13293 89
imp 13294 89
imp 2943 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 1041 355
imp 3717 13304
all 13305
all 13306
imp 13307 89
imp 13291 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 558 355
imp 6129 13316
all 13317
all 13318
imp 13319 89
imp 6148 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
= 896 722
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 719 13333
imp 13334 89
imp 13335 355
imp 713 13336
all 13337
all 13338
imp 13339 89
imp 709 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
all 13348
all 13349
spec 745 5 4142
spec 13350 1 13351
spec 743 313 13352
spec 13328 183 13353
+ 3721 1
= 13355 6135
imp 13356 89
all 13357
imp 13358 89
+ 6140 2078
= 17 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13359 13365
imp 13366 89
imp 13367 89
imp 6132 13368
imp 13369 89
imp 13370 89
imp 2943 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
+ 6133 1
= 13380 8055
imp 13381 89
all 13382
imp 13383 89
+ 8060 2470
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
imp 8052 13393
imp 13394 89
imp 13395 89
imp 2943 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 8399 13291
= 3986 3723
imp 13406 89
all 13407
imp 13408 89
+ 3728 394
= 17 13410
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 13409 13415
imp 13416 89
imp 8400 13417
imp 13418 89
imp 13405 13419
imp 13420 89
= 127 2936
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 2935 13426
imp 13427 89
= 394 2952
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 2951 13433
imp 13434 89
imp 4765 13435
= 394 2966
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 2965 13441
imp 13442 89
imp 4767 13443
imp 13444 89
imp 13436 13445
imp 13446 89
imp 12483 13447
imp 6129 13448
all 13449
all 13450
= 127 13360
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13359 13456
imp 13457 89
imp 13458 89
imp 13451 13459
imp 13460 89
imp 13461 89
imp 13428 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
spec 13402 5 4142
spec 13465 1 4142
= 246 13060
imp 13470 89
all 13471
imp 13472 89
+ 13065 0
= 142 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
= 246 2078
imp 13482 89
all 13483
imp 13484 89
= 246 2470
imp 13486 89
all 13487
imp 13488 89
= 7 863
imp 13490 89
all 13491
imp 13492 89
+ 868 5
= 394 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
imp 13501 13057
imp 13489 13502
spec 13306 0 4142
spec 13503 0 13504
spec 250 394 4142
mp 13485 13505 13506
mp 13481 13507 4142
mp 2943 4142 13508
= 5 549
imp 13510 89
* 1974 394
s 13512
= 2947 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 6
= 542 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
= 7783 3713
imp 13527 89
all 13528
imp 13529 89
= 1273 6125
imp 13531 89
all 13532
imp 13533 89
* 1072 542
s 13535
= 7 13536
imp 13537 89
all 13538
imp 13539 89
* 1 13536
+ 13541 5
= 549 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13540 13547
imp 13548 89
* 1072 142
s 13550
= 7 13551
imp 13552 89
all 13553
imp 13554 89
* 1 13551
+ 13556 5
= 394 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13555 13562
imp 13563 89
imp 13549 13564
imp 13534 13565
imp 729 1041
imp 8049 13567
all 13568
spec 13569 6 4142
spec 13566 208 13570
= 1273 6
imp 13572 89
all 13573
imp 13574 89
imp 7923 13575
spec 190 6 4142
spec 13576 549 13577
mp 2368 13578 4142
mp 13530 13571 13579
imp 3660 13526
= 7 13513
imp 13582 89
all 13583
imp 13584 89
+ 13518 5
= 542 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13585 13591
imp 13592 89
imp 3662 13593
imp 13594 89
imp 13581 13595
= 695 896
imp 13597 89
all 13598
imp 13599 89
imp 4763 1846
all 13601
= 2947 13536
imp 13603 89
all 13604
imp 13605 89
+ 13541 6
= 549 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
imp 13602 13614
imp 13602 89
imp 13616 13549
imp 13617 89
imp 13615 13618
imp 13619 89
imp 1068 13620
imp 13600 13621
* 1974 549
s 13623
= 2947 13624
imp 13625 89
all 13626
imp 13627 89
* 1 13624
+ 13629 6
= 720 13630
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13628 13635
imp 13636 89
imp 6633 13637
= 7 13624
imp 13639 89
all 13640
imp 13641 89
+ 13629 5
= 720 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13642 13648
imp 13649 89
imp 6635 13650
imp 13651 89
imp 13638 13652
imp 13653 89
imp 729 13654
imp 4759 13655
all 13656
spec 13657 5 4142
spec 13622 1 13658
mp 2368 13659 4142
all 13569
imp 8212 2022
all 13662
all 13663
= 695 6125
imp 13665 89
all 13666
imp 13667 89
imp 654 1068
imp 13668 13669
imp 13664 13670
s 956
= 184 13672
imp 13673 89
all 13674
imp 13675 89
* 183 896
s 13677
= 7 13678
imp 13679 89
all 13680
imp 13681 89
* 1 13678
+ 13683 5
= 903 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13682 13689
imp 13690 89
imp 13691 729
imp 13676 13692
all 13693
all 13694
imp 1041 729
imp 8049 13696
imp 13695 13697
all 13698
* 183 903
s 13700
= 7 13701
imp 13702 89
all 13703
imp 13704 89
* 1 13701
+ 13706 5
= 949 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13705 13712
imp 13713 89
imp 13714 2021
imp 541 13715
all 13716
all 13717
imp 558 2021
imp 2029 13719
imp 13718 13720
all 13721
all 13722
* 183 949
s 13724
= 7 13725
imp 13726 89
all 13727
imp 13728 89
* 1 13725
+ 13730 5
= 956 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13729 13736
imp 13737 89
= 903 551
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 548 13743
imp 13744 89
imp 13738 13745
imp 541 13746
all 13747
all 13748
= 720 673
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 671 13754
imp 13755 89
imp 13756 13691
imp 2029 13757
imp 13749 13758
all 13759
all 13760
all 13761
* 183 956
s 13763
= 7 13764
imp 13765 89
all 13766
imp 13767 89
* 1 13764
+ 13769 5
= 4609 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13768 13775
imp 13776 89
imp 13777 558
imp 541 13778
all 13779
all 13780
imp 2036 13714
imp 2029 13782
imp 13781 13783
all 13784
all 13785
all 13786
all 13787
= 6705 2014
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 2012 13793
imp 13794 89
imp 13795 558
imp 541 13796
all 13797
all 13798
= 956 551
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 548 13804
imp 13805 89
imp 2036 13806
imp 2029 13807
imp 13799 13808
all 13809
all 13810
all 13811
all 13812
all 13813
spec 2045 394 4142
spec 13814 142 13815
spec 13788 127 13816
spec 13762 17 13817
spec 13723 2470 13818
spec 13699 5 13819
spec 13671 1 13820
mp 13661 13821 4142
mp 3717 13822 4142
mp 355 13823 4142
mp 1041 13660 13824
mp 13581 4142 4142
intro 13826
intro 13827
mp 13596 13825 13828
intro 13829
dne 13830
mp 3660 13831 4142
mp 13526 13580 13832
intro 13833
mp 3661 4142 13834
spec 13566 1 13570
mp 13530 13836 13579
mp 13594 4142 4142
intro 13838
intro 13839
mp 13596 13825 13840
intro 13841
dne 13842
mp 3662 13843 4142
mp 13593 13837 13844
intro 13845
mp 3663 13835 13846
intro 13847
intro 13848
= 25 720
imp 13850 89
all 13851
imp 13852 89
imp 769 7923
imp 136 13854
spec 225 5 4142
spec 13855 549 13856
= 695 6
imp 13858 89
all 13859
imp 13860 89
imp 13861 136
spec 282 5 4142
spec 13862 549 13863
mp 3717 13864 4142
mp 13853 13857 13865
mp 13511 13866 4142
mp 2368 13849 13867
mp 3666 4142 13868
intro 13869
imp 4763 1811
all 13871
* 2946 142
s 13873
= 7783 13874
imp 13875 89
all 13876
imp 13877 89
* 1 13874
+ 13879 183
= 394 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13878 13885
imp 13886 89
imp 13872 13887
imp 13872 89
= 184 13874
imp 13890 89
all 13891
imp 13892 89
+ 13879 17
= 394 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13889 13901
imp 13902 89
imp 13888 13903
imp 13904 89
subst 1399 5 549 4142 6003
imp 3658 1203
imp 4763 13907
all 13908
* 8216 142
s 13910
= 2947 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 6
= 394 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
imp 13909 13924
imp 13909 89
= 7 13911
imp 13927 89
all 13928
imp 13929 89
+ 13916 5
= 394 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13930 13936
imp 13937 89
imp 13926 13938
imp 13939 89
imp 13925 13940
imp 13941 89
* 3713 127
s 13943
= 7 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 5
= 142 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
+ 2470 1
= 13958 13944
imp 13959 89
all 13960
imp 13961 89
+ 13949 549
= 142 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13962 13968
imp 13969 89
+ 3713 1
* 6125 142
s 13972
= 13971 13973
imp 13974 89
all 13975
imp 13976 89
* 1 13973
+ 13978 720
= 394 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13977 13984
imp 13985 89
= 7 13973
imp 13987 89
all 13988
imp 13989 89
+ 13978 5
= 394 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
= 549 1
imp 13998 13999
imp 13986 14000
* 8045 394
s 14002
= 184 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 17
= 542 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
= 7 14003
imp 14017 89
all 14018
imp 14019 89
+ 14008 5
= 542 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
imp 14028 119
imp 14016 14029
all 14030
imp 1068 119
imp 891 14032
all 14033
all 14034
= 720 492
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 490 14040
imp 14041 89
= 720 647
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 646 14047
imp 14048 89
imp 14049 119
imp 14042 14050
all 14051
all 14052
all 14053
spec 660 127 4142
spec 14054 17 14055
spec 14035 549 14056
spec 14031 542 14057
spec 14001 1 14058
* 3713 394
s 14060
= 13958 14061
imp 14062 89
all 14063
imp 14064 89
* 1 14061
+ 14066 549
= 542 14067
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 14065 14072
imp 14073 89
= 13971 3713
imp 14075 89
all 14076
imp 14077 89
+ 6125 1
= 14079 6125
imp 14080 89
all 14081
imp 14082 89
* 6125 542
s 14084
= 7 14085
imp 14086 89
all 14087
imp 14088 89
* 1 14085
+ 14090 5
= 549 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14089 14096
imp 14097 89
imp 14098 13998
imp 14083 14099
spec 13569 549 4142
spec 14100 542 14101
spec 107 2470 4142
mp 14078 14102 14103
mp 14074 14104 4142
mp 13970 14059 14105
= 184 455
imp 14107 89
all 14108
imp 14109 89
* 1 455
+ 14111 17
= 394 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14110 14117
imp 14118 89
subst 14119 5 549 4142 4142
mp 13957 14106 14120
subst 13942 542 1 14121 4142
subst 13905 549 5 13906 14122
mp 3666 4142 14123
intro 14124
mp 13511 13870 14125
intro 14126
dne 14127
intro 14128
intro 14129
gen 14130
gen 14131
mp 3751 4142 14132
mp 13291 14133 4142
intro 14134
mp 13294 13509 14135
intro 14136
mp 13297 13469 14137
intro 14138
mp 13467 13468 14139
intro 14140
intro 14141
mp 13405 4142 4423
mp 8399 4142 4142
intro 14144
dne 14145
intro 14146
mp 13418 14143 14147
intro 14148
mp 13421 14142 14149
intro 14150
mp 13307 4142 4142
intro 14152
intro 14153
mp 13309 4142 14154
intro 14155
dne 14156
mp 13307 14151 14157
intro 14158
mp 13291 4142 4142
intro 14160
intro 14161
mp 13309 4142 14162
intro 14163
dne 14164
mp 13291 14159 14165
intro 14166
mp 13310 14167 4142
mp 13404 4142 14168
intro 14169
gen 14170
mp 13312 4142 14171
intro 14172
dne 14173
mp 13379 4142 14174
intro 14175
gen 14176
mp 13315 13354 14177
intro 14178
dne 14179
intro 14180
mp 709 4142 4142
intro 14182
intro 14183
mp 3011 4142 14184
intro 14185
dne 14186
mp 709 14181 14187
intro 14188
mp 3010 4142 4142
intro 14190
intro 14191
mp 3011 4142 14192
intro 14193
dne 14194
mp 3010 14189 14195
intro 14196
mp 3012 4142 4142
intro 14198
intro 14199
mp 3014 4142 14200
intro 14201
dne 14202
mp 3012 14197 14203
intro 14204
mp 3014 4142 13009
intro 14206
dne 14207
mp 2943 14205 14208
intro 14209
mp 3015 14210 4142
mp 13303 4142 14211
intro 14212
gen 14213
mp 3017 4142 14214
intro 14215
dne 14216
mp 12069 4142 14217
intro 14218
gen 14219
mp 3020 4142 14220
intro 14221
dne 14222
intro 14223
intro 14224
gen 14225
gen 14226
gen 14227
mp 3072 13278 14228
intro 14229
imp 13417 89
imp 3751 14231
imp 14232 89
imp 14233 89
imp 2943 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 13417 13308
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
spec 13328 17 13353
= 4477 6135
imp 14251 89
all 14252
imp 14253 89
+ 6140 542
= 17 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14254 14260
imp 14261 89
imp 14262 89
imp 6132 14263
imp 14264 89
imp 14265 89
imp 2943 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
= 13958 8055
imp 14275 89
all 14276
imp 14277 89
+ 8060 549
= 17 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14278 14284
imp 14285 89
imp 14286 89
imp 8052 14287
imp 14288 89
imp 14289 89
imp 2943 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
= 127 14255
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14254 14303
imp 14304 89
imp 14305 89
imp 13451 14306
imp 14307 89
imp 14308 89
imp 13428 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
spec 14296 5 4142
spec 14312 1 4142
mp 13417 14133 4142
intro 14317
mp 14233 13509 14318
intro 14319
mp 14236 14316 14320
intro 14321
mp 14314 14315 14322
intro 14323
intro 14324
mp 13405 4142 14147
mp 13418 14326 4423
intro 14327
mp 13421 14325 14328
intro 14329
mp 14243 4142 14154
intro 14331
dne 14332
mp 13307 14330 14333
intro 14334
mp 13417 4142 4142
intro 14336
intro 14337
mp 14243 4142 14338
intro 14339
dne 14340
mp 13417 14335 14341
intro 14342
mp 14244 14343 4142
mp 14298 4142 14344
intro 14345
gen 14346
mp 14246 4142 14347
intro 14348
dne 14349
mp 14274 4142 14350
intro 14351
gen 14352
mp 14249 14250 14353
intro 14354
dne 14355
intro 14356
mp 709 14357 14187
intro 14358
mp 3010 14359 14195
intro 14360
mp 3012 14361 14203
intro 14362
mp 2943 14363 14208
intro 14364
mp 3015 14365 4142
mp 14242 4142 14366
intro 14367
gen 14368
mp 3017 4142 14369
intro 14370
dne 14371
mp 11562 4142 14372
intro 14373
gen 14374
mp 3020 4142 14375
intro 14376
dne 14377
intro 14378
intro 14379
gen 14380
gen 14381
gen 14382
mp 3043 14230 14383
intro 14384
= 0 2936
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 2935 14390
imp 14391 89
= 0 348
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 337 14397
imp 14398 89
= 0 2952
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 2951 14404
imp 14405 89
imp 3626 14406
imp 3626 89
= 0 2966
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 2965 14413
imp 14414 89
imp 14408 14415
imp 14416 89
imp 14407 14417
imp 14418 89
imp 14399 14419
imp 1970 14420
all 14421
all 14422
imp 14392 89
imp 14423 14424
imp 14425 89
imp 14426 89
imp 14392 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
spec 2991 0 4142
* 51 0
s 14434
= 246 14435
imp 14436 89
all 14437
imp 14438 89
* 1 14435
+ 14440 0
= 0 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14439 14446
imp 14447 89
* 183 0
s 14449
= 7 14450
imp 14451 89
all 14452
imp 14453 89
* 1 14450
+ 14455 5
= 0 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14454 14461
imp 14462 89
* 1974 0
s 14464
= 2947 14465
imp 14466 89
all 14467
imp 14468 89
* 1 14465
+ 14470 6
= 0 14471
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 14469 14476
imp 14477 89
imp 3023 14478
= 7 14465
imp 14480 89
all 14481
imp 14482 89
+ 14470 5
= 0 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14483 14489
imp 14490 89
imp 3024 14491
imp 14492 89
imp 14479 14493
imp 14494 89
imp 14463 14495
imp 1970 14496
all 14497
all 14498
imp 14448 89
imp 14499 14500
imp 14501 89
imp 14502 89
imp 14448 14503
imp 14504 89
spec 14430 0 4142
+ 51 0
= 14507 14435
spec 14437 0 4142
= 14507 1
= 1 14435
= 14435 208
mul0 51
law 14513
refl 14435
law 14515
subst 14512 14434 0 14514 14516
subst 14511 14435 51 14517 14516
add0 51
law 14519
subst 14510 51 14435 14518 14520
mp 14508 14509 14521
intro 14522
mp 14439 4142 14523
* 0 14435
+ 14525 0
= 0 14526
spec 14443 0 4142
= 1 14526
= 14526 1
+ 0 0
add0 0
law 14532
= 14526 6319
= 14525 1
* 0 51
spec 49 51 4142
= 14525 48
refl 14525
law 14539
subst 14538 14435 51 14517 14540
subst 14535 14536 0 14537 14541
refl 14526
law 14543
subst 14534 14525 0 14542 14544
subst 14530 14531 0 14533 14545
subst 14529 14526 0 14546 14544
mp 14527 14528 14547
intro 14548
mp 14445 14524 14549
intro 14550
mp 14448 4142 14551
= 184 17
imp 14553 89
all 14554
imp 14555 89
spec 196 5 4142
= 2 17
imp 14558 89
all 14559
imp 14560 89
= 695 0
imp 14562 89
all 14563
imp 14564 89
imp 112 7923
imp 14565 14566
spec 12734 0 12735
spec 14567 5 14568
mp 1970 14569 4142
spec 112 5 4142
mp 14561 14570 14571
mp 14556 14557 14572
intro 14573
dne 14574
intro 14575
intro 14576
gen 14577
gen 14578
mp 14499 4142 14579
mp 14448 14580 14551
intro 14581
mp 14502 14552 14582
intro 14583
mp 14505 14506 14584
intro 14585
mp 14432 14433 14586
intro 14587
gen 14588
mp 2994 14385 14589
intro 14590
mp 746 4142 4142
mp 1013 4142 4142
mp 1110 4142 4142
mp 1131 4142 4142
mp 1150 4142 4142
mp 1200 4142 4142
mp 1442 4142 4142
mp 1463 4142 4142
mp 1945 4142 4142
mp 1951 4142 4142
mp 2125 4142 4142
mp 2782 4142 4142
mp 2843 4142 4142
mp 2892 14604 4142
intro 14605
mp 2895 14603 14606
intro 14607
mp 2898 14602 14608
intro 14609
mp 2901 14601 14610
intro 14611
mp 2904 14600 14612
intro 14613
mp 2907 14599 14614
intro 14615
mp 2910 14598 14616
intro 14617
mp 2913 14597 14618
intro 14619
mp 2916 14596 14620
intro 14621
mp 2919 14595 14622
intro 14623
mp 2922 14594 14624
intro 14625
mp 2925 14593 14626
intro 14627
mp 2928 14592 14628
intro 14629
mp 2931 14591 14630
intro 14631
= 695 142
imp 14633 89
all 14634
imp 14635 89
* 313 903
s 14637
= 184 14638
imp 14639 89
all 14640
imp 14641 89
* 1 14638
+ 14643 17
= 949 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14642 14649
imp 14650 89
* 591 903
s 14652
= 7 14653
imp 14654 89
all 14655
imp 14656 89
* 1 14653
+ 14658 5
= 949 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
imp 14666 123
imp 14651 14667
imp 14636 14668
all 14669
all 14670
all 14671
imp 6588 14672
all 14673
= 3986 142
imp 14675 89
all 14676
imp 14677 89
s 9874
= 695 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 127
= 720 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
* 591 549
s 14693
= 7 14694
imp 14695 89
all 14696
imp 14697 89
* 1 14694
+ 14699 5
= 720 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
imp 14707 136
imp 14692 14708
imp 14678 14709
= 4477 394
imp 14711 89
all 14712
imp 14713 89
* 2078 720
s 14715
= 184 14716
imp 14717 89
all 14718
imp 14719 89
* 1 14716
+ 14721 17
= 896 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14720 14727
imp 14728 89
* 593 720
s 14730
= 7 14731
imp 14732 89
all 14733
imp 14734 89
* 1 14731
+ 14736 5
= 896 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14735 14742
imp 14743 89
imp 14744 123
imp 14729 14745
imp 14714 14746
all 14747
* 2078 896
s 14749
= 7 14750
imp 14751 89
all 14752
imp 14753 89
* 1 14750
+ 14755 5
= 903 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14754 14761
imp 14762 89
imp 14763 123
imp 912 14764
imp 895 14765
all 14766
all 14767
spec 14673 17 4142
mp 750 14769 4142
spec 14768 127 14770
spec 14748 5 14771
spec 14710 1 14772
mp 1294 14773 4142
mp 2858 14774 4142
mp 1068 14775 4142
intro 14776
= 2947 542
imp 14778 89
all 14779
imp 14780 89
= 695 591
imp 14782 89
all 14783
imp 14784 89
* 2089 903
s 14786
= 7 14787
imp 14788 89
all 14789
imp 14790 89
* 1 14787
+ 14792 5
= 949 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 14791 14798
imp 14799 89
imp 14800 123
imp 14651 14801
imp 14785 14802
all 14803
all 14804
all 14805
imp 14781 14806
imp 14673 14807
all 14808
* 51 896
s 14810
= 7 14811
imp 14812 89
all 14813
imp 14814 89
* 1 14811
+ 14816 5
= 903 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14815 14822
imp 14823 89
imp 14824 123
imp 912 14825
imp 14565 14826
all 14827
all 14828
all 14829
imp 4019 14830
ind 14673
= 695 127
imp 14833 89
all 14834
imp 14835 89
spec 196 17 4142
= 2 127
imp 14838 89
all 14839
imp 14840 89
= 592 0
imp 14842 89
all 14843
imp 14844 89
imp 112 12731
imp 14845 14846
= 3986 17
imp 14848 89
all 14849
imp 14850 89
= 3986 5
imp 14852 89
all 14853
imp 14854 89
imp 123 14855
imp 14851 14856
all 14857
spec 140 183 4142
spec 14858 0 14859
spec 14847 17 14860
mp 14565 14861 4142
spec 112 17 4142
mp 14841 14862 14863
mp 14836 14837 14864
intro 14865
dne 14866
intro 14867
intro 14868
intro 14869
gen 14870
gen 14871
gen 14872
intro 14873
mp 14831 14832 14874
* 593 949
s 14876
= 7 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 5
= 956 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 89
all 14891
imp 13777 89
all 14893
imp 14894 89
= 6705 348
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 337 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
all 14905
spec 365 903 4142
spec 14906 896 14907
spec 14895 127 14908
= 127 142
imp 14910 89
imp 123 665
imp 2503 14912
= 2518 17
imp 14914 89
all 14915
imp 14916 89
= 2518 5
imp 14918 89
all 14919
imp 14920 89
imp 123 14921
imp 14917 14922
all 14923
spec 140 17 4142
spec 14924 1 14925
spec 14913 5 14926
* 591 949
s 14928
= 695 14929
imp 14930 89
all 14931
imp 14932 89
* 1 14929
+ 14934 127
= 956 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14933 14940
imp 14941 89
= 592 394
imp 14943 89
all 14944
imp 14945 89
= 3986 542
imp 14947 89
all 14948
imp 14949 89
* 593 956
s 14951
= 592 14952
imp 14953 89
all 14954
imp 14955 89
* 1 14952
+ 14957 142
= 4609 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14956 14963
imp 14964 89
* 2078 956
s 14966
= 7 14967
imp 14968 89
all 14969
imp 14970 89
* 1 14967
+ 14972 5
= 4609 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
imp 14980 665
imp 14965 14981
imp 14950 14982
= 4477 549
imp 14984 89
all 14985
imp 14986 89
* 2078 4609
s 14988
= 184 14989
imp 14990 89
all 14991
imp 14992 89
* 1 14989
+ 14994 17
= 6705 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14993 15000
imp 15001 89
* 2470 4609
s 15003
= 7 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 5
= 6705 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
imp 15017 123
imp 15002 15018
imp 14987 15019
all 15020
* 313 6705
s 15022
= 184 15023
imp 15024 89
all 15025
imp 15026 89
* 1 15023
+ 15028 17
= 8256 15029
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 15027 15034
imp 15035 89
* 3713 6705
s 15037
= 7 15038
imp 15039 89
all 15040
imp 15041 89
* 1 15038
+ 15043 5
= 8256 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15042 15049
imp 15050 89
imp 15051 123
imp 15036 15052
imp 12716 15053
all 15054
all 15055
= 3986 903
imp 15057 89
all 15058
imp 15059 89
= 4477 5
imp 15061 89
all 15062
imp 15063 89
imp 15064 15064
imp 12907 15065
= 13958 17
imp 15067 89
all 15068
imp 15069 89
= 13958 5
imp 15071 89
all 15072
imp 15073 89
imp 123 15074
imp 15070 15075
all 15076
spec 140 591 4142
spec 15077 591 15078
spec 15066 896 15079
mp 12903 15080 12946
= 13279 903
imp 15082 89
all 15083
imp 15084 89
= 3986 948
imp 15086 89
all 15087
imp 15088 89
= 4477 3721
imp 15090 89
all 15091
imp 15092 89
= 13355 5
imp 15094 89
all 15095
imp 15096 89
imp 15097 15064
imp 15093 15098
spec 15077 2089 15078
spec 15099 896 15100
spec 117 591 4142
mp 15089 15101 15102
mp 15085 15103 4142
mp 15060 15081 15104
mp 15060 4142 15105
spec 15056 127 15106
spec 15021 17 15107
spec 14983 1 15108
= 143 394
imp 15110 89
all 15111
imp 15112 89
imp 12315 89
imp 15114 14855
imp 14921 15115
spec 225 127 4142
spec 15116 142 15117
= 3986 6
imp 15119 89
all 15120
imp 15121 89
imp 15122 14921
spec 282 127 4142
spec 15123 142 15124
mp 597 15125 4142
mp 15113 15118 15126
mp 14911 15127 4142
mp 14946 15109 15128
mp 14942 15129 4142
mp 14890 15130 4142
mp 136 14927 15131
= 184 951
imp 15133 89
all 15134
imp 15135 89
+ 957 17
= 956 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15136 15142
imp 15143 89
= 13355 949
imp 15145 89
all 15146
imp 15147 89
= 184 14967
imp 15149 89
all 15150
imp 15151 89
+ 14972 17
= 4609 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15152 15158
imp 15159 89
* 3721 956
s 15161
= 7 15162
imp 15163 89
all 15164
imp 15165 89
* 1 15162
+ 15167 5
= 4609 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15166 15173
imp 15174 89
imp 15175 123
imp 15160 15176
imp 15148 15177
= 13380 956
imp 15179 89
all 15180
imp 15181 89
= 184 15004
imp 15183 89
all 15184
imp 15185 89
+ 15009 17
= 6705 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15186 15192
imp 15193 89
* 6133 4609
s 15195
= 7 15196
imp 15197 89
all 15198
imp 15199 89
* 1 15196
+ 15201 5
= 6705 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15200 15207
imp 15208 89
imp 15209 123
imp 15194 15210
imp 15182 15211
all 15212
= 1273 4609
imp 15214 89
all 15215
imp 15216 89
* 1072 6705
s 15218
= 7 15219
imp 15220 89
all 15221
imp 15222 89
* 1 15219
+ 15224 5
= 8256 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15223 15230
imp 15231 89
imp 15232 123
imp 15036 15233
imp 15217 15234
all 15235
all 15236
spec 15237 142 4142
spec 15213 1 15238
spec 15178 5 15239
mp 15085 15240 4142
mp 14890 15241 4142
mp 15144 15242 4142
mp 219 15132 15243
mp 132 4142 15244
intro 15245
= 695 14877
imp 15247 89
all 15248
imp 15249 89
+ 14882 127
= 956 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15250 15256
imp 15257 89
= 592 14967
imp 15259 89
all 15260
imp 15261 89
+ 14972 142
= 4609 15263
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 15262 15268
imp 15269 89
imp 14980 4530
imp 15270 15271
imp 15017 119
imp 15194 15273
all 15274
= 7 15023
imp 15276 89
all 15277
imp 15278 89
+ 15028 5
= 8256 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15279 15285
imp 15286 89
imp 15287 119
imp 15036 15288
all 15289
all 15290
v n16
= 15292 492
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 490 15297
imp 15298 89
= 15292 647
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 646 15304
imp 15305 89
imp 15306 119
imp 15299 15307
all 15308
all 15309
all 15310
spec 660 949 4142
spec 15311 903 15312
spec 15291 142 15313
spec 15275 17 15314
spec 15272 1 15315
* 6 956
s 15317
= 592 15318
imp 15319 89
all 15320
imp 15321 89
* 1 15318
+ 15323 142
= 4609 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15322 15329
imp 15330 89
subst 15331 127 142 4142 4142
mp 15258 15316 15332
mp 14890 15333 4142
subst 1501 17 1 15334 6038
subst 294 1 17 15335 15243
mp 132 4142 15336
intro 15337
mp 14911 15246 15338
intro 15339
dne 15340
mp 132 4142 15341
intro 15342
gen 15343
mp 14892 14909 15344
intro 15345
dne 15346
intro 15347
intro 15348
intro 15349
gen 15350
gen 15351
gen 15352
intro 15353
intro 15354
gen 15355
mp 14809 14875 15356
mp 14674 14777 15357
intro 15358
intro 15359
intro 15360
intro 15361
intro 15362
gen 15363
gen 15364
gen 15365
gen 15366
gen 15367
gen 15368
gen 15369
mp 2892 14632 15370
intro 15371
imp 1777 89
imp 786 15373
imp 1120 15374
all 15375
imp 15376 89
imp 1769 15377
imp 15378 89
imp 15379 89
imp 1861 15380
imp 15381 89
imp 398 136
imp 1120 15383
imp 15382 15384
= 70 542
imp 15386 89
all 15387
imp 15388 89
imp 3081 89
imp 453 15390
imp 1120 15391
all 15392
imp 15393 89
imp 15389 15394
imp 15395 89
imp 15396 89
imp 1221 15397
imp 15398 89
imp 1777 123
imp 1120 15400
imp 15399 15401
all 15402
spec 2801 127 4142
spec 15403 5 15404
spec 15385 1 15405
mp 2816 15406 4142
mp 1120 15407 4142
imp 2602 944
imp 2806 15409
spec 1157 17 12029
spec 15410 127 15411
mp 446 15412 4142
= 69 127
spec 1771 5 4142
= 378 1
= 800 394
imp 15417 89
imp 786 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 523 15423
imp 15424 89
imp 799 15425
imp 15426 89
imp 15427 2803
imp 1769 15428
imp 1713 206
= 762 17
imp 15431 89
imp 760 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 389 15437
imp 15438 89
imp 15430 15439
imp 15440 89
imp 15441 1151
imp 11913 15442
all 15443
spec 843 5 4142
spec 15444 127 15445
spec 15429 17 15446
mp 2806 15447 4142
mp 2836 15448 4142
subst 15416 1069 127 15449 11923
mp 15414 15415 15450
intro 15451
mp 1773 15413 15452
mp 527 15408 15453
intro 15454
mp 2819 4142 4142
intro 15456
intro 15457
mp 2821 4142 15458
intro 15459
dne 15460
mp 2819 15455 15461
intro 15462
mp 446 4142 4142
intro 15464
intro 15465
mp 2821 4142 15466
intro 15467
dne 15468
mp 446 15463 15469
intro 15470
mp 2822 4142 4142
intro 15472
intro 15473
mp 2824 4142 15474
intro 15475
dne 15476
mp 2822 15471 15477
intro 15478
mp 1120 4142 4142
intro 15480
intro 15481
mp 2824 4142 15482
intro 15483
dne 15484
mp 1120 15479 15485
intro 15486
mp 2825 15487 4142
intro 15488
mp 2810 4142 4142
intro 15490
intro 15491
mp 2812 4142 15492
intro 15493
dne 15494
mp 2810 15489 15495
intro 15496
mp 2806 4142 4142
intro 15498
intro 15499
mp 2812 4142 15500
intro 15501
dne 15502
mp 2806 15497 15503
intro 15504
mp 2813 4142 4142
intro 15506
intro 15507
mp 2815 4142 15508
intro 15509
dne 15510
mp 2813 15505 15511
intro 15512
mp 1221 4142 4142
intro 15514
intro 15515
mp 2815 4142 15516
intro 15517
dne 15518
mp 1221 15513 15519
intro 15520
mp 2816 15521 4142
intro 15522
intro 15523
intro 15524
gen 15525
gen 15526
gen 15527
gen 15528
mp 2843 15372 15529
intro 15530
spec 1162 1 4142
spec 1161 5 15532
spec 2789 1 4142
mp 1120 15534 4142
mp 409 15535 4142
mp 446 15536 4142
intro 15537
mp 1349 15533 15538
intro 15539
mp 2790 4142 4142
intro 15541
intro 15542
mp 2792 4142 15543
intro 15544
dne 15545
mp 2790 15540 15546
intro 15547
mp 2786 4142 4142
intro 15549
intro 15550
mp 2792 4142 15551
intro 15552
dne 15553
mp 2786 15548 15554
intro 15555
mp 2793 4142 4142
intro 15557
intro 15558
mp 2795 4142 15559
intro 15560
dne 15561
mp 2793 15556 15562
intro 15563
mp 2795 4142 15516
intro 15565
dne 15566
mp 1221 15564 15567
intro 15568
mp 2796 15569 4142
intro 15570
intro 15571
intro 15572
gen 15573
gen 15574
gen 15575
mp 2802 15531 15576
intro 15577
imp 2673 89
= 25 142
imp 15580 89
all 15581
imp 15582 89
= 8 394
imp 15584 89
all 15585
imp 15586 89
imp 15587 12315
imp 14921 15588
spec 229 127 4142
spec 15589 5 15590
imp 2706 1777
all 15592
imp 15593 2503
imp 2503 15593
imp 15595 89
imp 15594 15596
imp 2751 2752
all 15598
= 394 0
imp 15600 89
* 5 956
s 15602
+ 15603 1
= 15604 1976
imp 15605 89
all 15606
imp 15607 89
+ 1981 15602
= 142 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 15608 15614
imp 15615 89
imp 355 15616
imp 2368 15617
all 15618
all 15619
imp 15620 2540
imp 15621 89
imp 15622 89
imp 1966 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
= 64 542
imp 15631 15632
all 15633
imp 7863 89
imp 4759 15617
all 15636
all 15637
imp 15638 8386
imp 15639 89
imp 15640 89
imp 1966 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 3081
all 15650
= 2518 127
imp 15652 89
all 15653
imp 15654 89
imp 15651 15655
imp 15655 15651
imp 15657 89
imp 15656 15658
imp 15659 89
imp 15635 15660
imp 15634 15661
imp 15601 15662
imp 4742 15663
= 542 0
imp 15665 89
* 5 4609
s 15667
+ 15668 1
= 15669 1976
imp 15670 89
all 15671
imp 15672 89
+ 1981 15667
= 142 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 15673 15679
imp 15680 89
imp 355 15681
imp 2199 15682
all 15683
all 15684
imp 15685 2234
imp 15686 89
imp 15687 89
imp 1966 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
= 64 549
imp 15696 15697
all 15698
= 4844 5
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 8163 15682
all 15705
all 15706
imp 15707 9648
imp 15708 89
imp 15709 89
imp 1966 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 2998
all 15719
= 2669 17
imp 15721 89
all 15722
imp 15723 89
imp 15720 15724
imp 15724 15720
imp 15726 89
imp 15725 15727
imp 15728 89
imp 15704 15729
imp 15699 15730
imp 15666 15731
imp 4836 15732
all 15733
= 846 896
imp 15735 89
all 15736
imp 15737 89
* 5 6705
s 15739
+ 15740 1
= 15741 1976
imp 15742 89
all 15743
imp 15744 89
+ 1981 15739
= 142 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15745 15751
imp 15752 89
imp 355 15753
imp 2199 15754
all 15755
all 15756
imp 15757 2234
imp 15758 89
imp 15759 89
imp 1966 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 2455
all 15769
= 9225 5
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
= 184 956
imp 15776 89
all 15777
imp 15778 89
imp 15779 15754
all 15780
all 15781
* 8045 5
s 15783
= 695 15784
imp 15785 89
all 15786
imp 15787 89
* 1 15784
+ 15789 127
= 17 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15788 15795
imp 15796 89
imp 15797 89
imp 15782 15798
imp 15799 89
imp 15800 89
imp 1966 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 527
all 15810
= 12708 17
imp 15812 89
all 15813
imp 15814 89
imp 15811 15815
imp 15815 15811
imp 15817 89
imp 15816 15818
imp 15819 89
imp 15775 15820
imp 15770 15821
imp 1760 15822
imp 15738 15823
all 15824
all 15825
= 846 903
imp 15827 89
all 15828
imp 15829 89
* 5 8256
s 15831
+ 15832 1
= 15833 1976
imp 15834 89
all 15835
imp 15836 89
+ 1981 15831
= 142 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15837 15843
imp 15844 89
imp 355 15845
imp 2199 15846
all 15847
all 15848
imp 15849 2234
imp 15850 89
imp 15851 89
imp 1966 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 2455
all 15861
* 903 1
= 15863 5
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 2466 15846
all 15869
all 15870
imp 15871 2486
imp 15872 89
imp 15873 89
imp 1966 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
imp 15882 527
all 15883
imp 15884 2503
imp 2503 15884
imp 15886 89
imp 15885 15887
imp 15888 89
imp 15868 15889
imp 15862 15890
imp 1760 15891
imp 15830 15892
all 15893
all 15894
all 15895
spec 2516 394 4142
spec 15896 127 15897
spec 15826 142 15898
spec 15734 5 15899
spec 15664 1 15900
= 12708 5
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15906 6699
spec 589 394 4142
spec 15907 51 15908
mp 15579 15909 4142
mp 2717 15901 15910
mp 2718 15911 4142
= 12708 51
imp 15913 89
all 15914
imp 15915 89
imp 15916 780
imp 15600 780
imp 15632 89
imp 15631 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15601 15635
imp 4742 15925
imp 15926 89
imp 15924 15927
imp 15928 89
imp 15929 89
imp 15918 15930
imp 15931 89
imp 15932 89
imp 15917 15933
imp 15934 89
imp 15935 15634
= 12717 51
imp 15937 89
all 15938
imp 15939 89
imp 15940 781
imp 15665 781
imp 15697 89
imp 15696 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15666 15704
imp 4836 15949
imp 15950 89
imp 15948 15951
imp 15952 89
imp 15953 89
imp 15942 15954
imp 15955 89
imp 15956 89
imp 15941 15957
imp 15958 89
imp 15959 15699
all 15960
+ 896 1
= 15962 51
imp 15963 89
all 15964
imp 15965 89
imp 15966 781
imp 15768 2589
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 1760 15775
imp 15738 15973
imp 15974 89
imp 15972 15975
imp 15976 89
imp 15977 89
imp 782 15978
imp 15979 89
imp 15980 89
imp 15967 15981
imp 15982 89
imp 15983 15770
all 15984
all 15985
spec 2619 394 4142
spec 15986 142 15987
spec 15961 5 15988
spec 15936 1 15989
mp 2774 15990 4142
mp 15599 15912 15991
imp 15935 15926
imp 15959 15950
all 15994
imp 15983 15974
all 15996
all 15997
spec 2624 394 4142
spec 15998 142 15999
spec 15995 5 16000
spec 15993 1 16001
mp 2774 16002 4142
mp 2717 16003 15910
mp 2718 16004 4142
mp 2763 15992 16005
mp 15594 4142 4142
intro 16007
intro 16008
mp 15597 16006 16009
intro 16010
dne 16011
imp 15916 2675
imp 15600 2675
imp 15649 15919
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 15927
imp 16020 89
imp 16021 89
imp 16014 16022
imp 16023 89
imp 16024 89
imp 16013 16025
imp 16026 89
imp 16027 15651
imp 15696 2998
all 16029
imp 15959 16030
all 16031
imp 15768 527
all 16033
imp 15983 16034
all 16035
all 16036
spec 2631 394 4142
spec 16037 142 16038
spec 16032 127 16039
spec 16028 17 16040
mp 2735 16041 4142
mp 15593 16012 16042
mp 2503 15591 16043
imp 2751 1777
all 16045
imp 16046 15583
imp 15583 16046
imp 16048 89
imp 16047 16049
imp 2706 2707
all 16051
imp 15649 15632
all 16053
imp 15631 3081
all 16055
= 128 394
imp 16057 89
all 16058
imp 16059 89
imp 16056 16060
imp 16060 16056
imp 16062 89
imp 16061 16063
imp 16064 89
imp 15635 16065
imp 16054 16066
imp 15601 16067
imp 4742 16068
imp 2466 15682
all 16070
all 16071
imp 16072 2486
imp 16073 89
imp 16074 89
imp 1966 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 2998
all 16084
imp 16085 2503
imp 2503 16085
imp 16087 89
imp 16086 16088
imp 16089 89
imp 15704 16090
imp 15699 16091
imp 15666 16092
imp 4836 16093
all 16094
imp 4759 15754
all 16096
all 16097
imp 16098 8386
imp 16099 89
imp 16100 89
imp 1966 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 527
all 16110
imp 16111 14917
imp 14917 16111
imp 16113 89
imp 16112 16114
imp 16115 89
imp 15775 16116
imp 15770 16117
imp 1760 16118
imp 15738 16119
all 16120
all 16121
spec 15896 5 15897
spec 16122 142 16123
spec 16095 127 16124
spec 16069 17 16125
mp 2717 16126 15910
mp 2718 16127 4142
imp 16027 16054
spec 15961 127 15988
spec 16129 17 16130
mp 2735 16131 4142
mp 16052 16128 16132
imp 16027 15926
spec 15995 127 16000
spec 16134 17 16135
mp 2735 16136 4142
mp 2717 16137 15910
mp 2718 16138 4142
mp 2724 16133 16139
mp 16047 4142 4142
intro 16141
intro 16142
mp 16050 16140 16143
intro 16144
dne 16145
imp 15935 16056
spec 16032 5 16039
spec 16147 1 16148
mp 2774 16149 4142
mp 16046 16146 16150
mp 15583 16044 16151
mp 767 4142 16152
intro 16153
imp 2751 2641
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 2647 2763
imp 2717 16160
imp 16161 89
imp 16159 16162
imp 16163 89
imp 16164 89
imp 2639 16165
imp 16166 89
imp 16167 89
imp 2736 16168
imp 16169 89
imp 2638 780
imp 15631 2641
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 2647 15635
imp 4742 16177
imp 16178 89
imp 16176 16179
imp 16180 89
imp 16181 89
imp 16171 16182
imp 16183 89
imp 16184 89
imp 15917 16185
imp 16186 89
imp 16187 780
imp 15696 2641
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 2647 15704
imp 4836 16194
imp 16195 89
imp 16193 16196
imp 16197 89
imp 16198 89
imp 2639 16199
imp 16200 89
imp 16201 89
imp 15941 16202
imp 16203 89
imp 16204 781
all 16205
spec 2662 394 4142
spec 16206 5 16207
spec 16188 1 16208
imp 206 780
= 2552 5
imp 16211 89
imp 15631 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 7855 89
imp 207 16218
imp 4742 16219
imp 16220 89
imp 16217 16221
imp 16222 89
imp 16223 89
imp 16210 16224
imp 16225 89
imp 16226 89
imp 15917 16227
imp 16228 89
subst 16229 142 0 4142 4142
mp 16170 16209 16230
subst 1399 5 0 16231 6003
imp 2638 1713
= 2246 0
imp 16234 89
imp 2706 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 2647 2724
imp 2717 16241
imp 16242 89
imp 16240 16243
imp 16244 89
imp 16245 89
imp 16233 16246
imp 16247 89
imp 16248 89
imp 2674 16249
imp 16250 89
imp 2638 2675
imp 15649 2641
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 16179
imp 16258 89
imp 16259 89
imp 16252 16260
imp 16261 89
imp 16262 89
imp 16013 16263
imp 16264 89
imp 16265 2675
spec 16206 127 16207
spec 16266 17 16267
imp 206 2675
= 7416 5
imp 16270 89
imp 15649 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
= 4750 142
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 207 16281
imp 4742 16282
imp 16283 89
imp 16276 16284
imp 16285 89
imp 16286 89
imp 16269 16287
imp 16288 89
imp 16289 89
imp 16013 16290
imp 16291 89
subst 16292 142 0 4142 4142
mp 16251 16268 16293
subst 12315 0 5 16232 16294
mp 767 4142 16295
intro 16296
mp 2718 16154 16297
intro 16298
dne 16299
mp 767 4142 16300
intro 16301
imp 15935 15917
imp 15959 15941
all 16304
imp 15983 15967
all 16306
all 16307
spec 2667 394 4142
spec 16308 142 16309
spec 16305 5 16310
spec 16303 1 16311
mp 2774 16312 4142
mp 2673 16313 4142
subst 1399 5 0 16314 6003
imp 16027 16013
spec 16305 127 16310
spec 16316 17 16317
mp 2735 16318 4142
mp 2673 16319 4142
subst 12315 0 5 16315 16320
mp 767 4142 16321
intro 16322
mp 15579 16302 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
gen 16330
gen 16331
gen 16332
gen 16333
mp 2782 15578 16334
intro 16335
mp 2587 4142 4142
intro 16337
mp 2605 4142 4142
intro 16339
intro 16340
mp 2607 4142 16341
intro 16342
dne 16343
mp 2605 16338 16344
intro 16345
mp 2594 4142 4142
intro 16347
intro 16348
mp 2607 4142 16349
intro 16350
dne 16351
mp 2594 16346 16352
intro 16353
mp 2608 4142 4142
intro 16355
intro 16356
mp 2610 4142 16357
intro 16358
dne 16359
mp 2608 16354 16360
intro 16361
mp 782 4142 4142
intro 16363
intro 16364
mp 2610 4142 16365
intro 16366
dne 16367
mp 782 16362 16368
intro 16369
mp 2611 4142 4142
intro 16371
intro 16372
mp 2613 4142 16373
intro 16374
dne 16375
mp 2611 16370 16376
intro 16377
mp 2588 4142 4142
intro 16379
intro 16380
mp 2613 4142 16381
intro 16382
dne 16383
mp 2588 16378 16384
intro 16385
mp 2614 16386 4142
intro 16387
intro 16388
gen 16389
gen 16390
gen 16391
gen 16392
mp 2668 16336 16393
intro 16394
refl 0
law 16396
mp 2638 4142 16397
intro 16398
mp 2650 4142 4142
intro 16400
intro 16401
mp 2652 4142 16402
intro 16403
dne 16404
mp 2650 16399 16405
intro 16406
mp 2646 4142 4142
intro 16408
intro 16409
mp 2652 4142 16410
intro 16411
dne 16412
mp 2646 16407 16413
intro 16414
mp 2653 4142 4142
intro 16416
intro 16417
mp 2655 4142 16418
intro 16419
dne 16420
mp 2653 16415 16421
intro 16422
mp 2639 4142 4142
intro 16424
intro 16425
mp 2655 4142 16426
intro 16427
dne 16428
mp 2639 16423 16429
intro 16430
mp 2656 4142 4142
intro 16432
intro 16433
mp 2658 4142 16434
intro 16435
dne 16436
mp 2656 16431 16437
intro 16438
mp 2637 4142 4142
intro 16440
intro 16441
mp 2658 4142 16442
intro 16443
dne 16444
mp 2637 16439 16445
intro 16446
mp 2659 16447 4142
intro 16448
gen 16449
gen 16450
gen 16451
mp 2663 16395 16452
intro 16453
spec 525 5 4142
imp 2551 2553
imp 2735 16456
= 2552 542
imp 16458 89
imp 15649 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 15601 16218
imp 4742 16465
imp 16466 89
imp 16464 16467
imp 16468 89
imp 16469 89
imp 16014 16470
imp 16471 89
imp 16472 89
imp 16013 16473
imp 16474 89
imp 2706 2752
imp 16475 16476
all 16477
imp 15940 780
imp 15665 780
imp 2368 15682
all 16481
all 16482
imp 16483 2540
imp 16484 89
imp 16485 89
imp 1966 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
= 2552 549
imp 16495 89
imp 16494 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 8340 89
imp 15666 16502
imp 4836 16503
imp 16504 89
imp 16501 16505
imp 16506 89
imp 16507 89
imp 16480 16508
imp 16509 89
imp 16510 89
imp 16479 16511
imp 16512 89
imp 2199 15617
all 16514
all 16515
imp 16516 2234
imp 16517 89
imp 16518 89
imp 1966 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 15632
imp 16513 16528
all 16529
all 16530
imp 15966 780
imp 2368 15754
all 16533
all 16534
imp 16535 2540
imp 16536 89
imp 16537 89
imp 1966 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 2554
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 9229 89
imp 2560 16552
imp 15738 16553
imp 16554 89
imp 16551 16555
imp 16556 89
imp 16557 89
imp 2524 16558
imp 16559 89
imp 16560 89
imp 16532 16561
imp 16562 89
imp 15696 2455
imp 16563 16564
all 16565
all 16566
all 16567
spec 2582 142 4142
spec 16568 127 16569
spec 16531 17 16570
spec 16478 5 16571
spec 16457 1 16572
mp 2576 16573 4142
mp 2412 16574 4142
mp 2455 16455 16575
intro 16576
intro 16577
gen 16578
intro 16579
gen 16580
gen 16581
gen 16582
gen 16583
mp 2632 16454 16584
intro 16585
mp 2598 4142 4142
mp 1760 16587 4142
intro 16588
mp 2605 16589 16344
intro 16590
mp 2594 16591 16352
intro 16592
mp 2608 16593 16360
intro 16594
mp 782 16595 16368
intro 16596
mp 2611 16597 16376
intro 16598
mp 2588 16599 16384
intro 16600
mp 2614 16601 4142
intro 16602
intro 16603
intro 16604
gen 16605
gen 16606
gen 16607
gen 16608
mp 2625 16586 16609
intro 16610
intro 16575
gen 16612
intro 16613
gen 16614
gen 16615
gen 16616
gen 16617
mp 2620 16611 16618
intro 16619
= 1069 142
imp 2527 2387
imp 16622 89
imp 16623 89
imp 1966 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 2695 4698
imp 16633 89
imp 16634 89
imp 1966 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 2706 119
imp 16643 16644
imp 15638 4791
imp 16646 89
imp 16647 89
imp 1966 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 15649 119
imp 16656 16657
all 16658
imp 15685 2270
imp 16660 89
imp 16661 89
imp 1966 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 15696 119
imp 16670 16671
all 16672
all 16673
spec 2286 394 4142
spec 16674 127 16675
spec 16659 1 16676
spec 16645 5 16677
mp 2551 16678 4142
mp 16632 16679 4142
subst 2707 1 5 16680 4142
intro 16681
mp 2553 4142 4142
intro 16683
intro 16684
mp 2555 4142 16685
intro 16686
dne 16687
mp 2553 16682 16688
intro 16689
mp 2551 4142 4142
intro 16691
intro 16692
mp 2555 4142 16693
intro 16694
dne 16695
mp 2551 16690 16696
intro 16697
mp 2556 16698 4142
mp 16621 4142 16699
intro 16700
gen 16701
mp 2558 4142 16702
intro 16703
dne 16704
intro 16705
mp 2567 4142 4142
intro 16707
intro 16708
mp 2569 4142 16709
intro 16710
dne 16711
mp 2567 16706 16712
intro 16713
mp 2559 4142 4142
intro 16715
intro 16716
mp 2569 4142 16717
intro 16718
dne 16719
mp 2559 16714 16720
intro 16721
mp 2570 4142 4142
intro 16723
intro 16724
mp 2572 4142 16725
intro 16726
dne 16727
mp 2570 16722 16728
intro 16729
mp 2524 4142 4142
intro 16731
intro 16732
mp 2572 4142 16733
intro 16734
dne 16735
mp 2524 16730 16736
intro 16737
mp 2573 4142 4142
intro 16739
intro 16740
mp 2575 4142 16741
intro 16742
dne 16743
mp 2573 16738 16744
intro 16745
mp 2523 4142 4142
intro 16747
intro 16748
mp 2575 4142 16749
intro 16750
dne 16751
mp 2523 16746 16752
intro 16753
mp 2576 16754 4142
intro 16755
intro 16756
gen 16757
gen 16758
gen 16759
gen 16760
gen 16761
mp 2583 16620 16762
intro 16763
imp 2454 89
all 16765
imp 713 2692
all 16767
all 16768
imp 16769 2066
imp 16770 89
imp 16771 89
imp 1966 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
spec 2124 142 4142
spec 16783 5 16784
imp 4759 2692
all 16786
all 16787
imp 16788 8386
imp 16789 89
imp 16790 89
imp 1966 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 713 15617
all 16802
all 16803
imp 16804 2066
imp 16805 89
imp 16806 89
imp 1966 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
spec 2124 394 4142
spec 16818 142 16819
* 17 549
* 16821 1
= 16822 394
imp 16823 89
all 16824
imp 16825 89
= 4750 127
imp 16827 89
all 16828
imp 16829 89
= 16822 929
imp 16831 89
all 16832
imp 16833 89
* 127 720
* 16835 1
= 16836 163
imp 16837 89
all 16838
imp 16839 89
imp 16840 15703
imp 1760 16841
* 161 1
= 16843 761
imp 16844 89
all 16845
imp 16846 89
imp 16847 944
imp 2560 16848
all 16849
spec 1764 5 4142
spec 16850 542 16851
spec 16842 17 16852
= 394 1
subst 1399 5 0 4142 6003
spec 49 17 4142
subst 16234 0 5 16855 16856
= 1 929
refl 1069
law 16859
subst 16858 1069 142 4142 16860
subst 16854 1069 0 16857 16861
mp 2675 4142 16862
intro 16863
mp 1340 16853 16864
= 16836 5
imp 16866 89
all 16867
imp 16868 89
subst 16869 142 1069 16861 4142
mp 16834 16865 16870
mp 16830 4142 16871
intro 16872
= 16822 5
imp 16874 89
all 16875
imp 16876 89
= 16836 17
imp 16878 89
all 16879
imp 16880 89
imp 944 16869
imp 16881 16882
* 142 896
* 16884 1
= 16885 17
imp 16886 89
all 16887
imp 16888 89
= 16885 5
imp 16890 89
all 16891
imp 16892 89
imp 944 16893
imp 16889 16894
all 16895
spec 1158 2126 4142
spec 16896 1 16897
spec 16883 142 16898
imp 3717 2692
all 16900
all 16901
s 16884
+ 16903 1
= 16904 3723
imp 16905 89
all 16906
imp 16907 89
+ 3728 16884
= 17 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16908 16914
imp 16915 89
imp 16916 89
imp 16902 16917
imp 16918 89
imp 16919 89
imp 1966 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
= 592 542
imp 16929 89
all 16930
imp 16931 89
= 3986 549
imp 16933 89
all 16934
imp 16935 89
imp 6129 15617
all 16937
all 16938
* 394 903
s 16940
+ 16941 1
= 16942 6135
imp 16943 89
all 16944
imp 16945 89
+ 6140 16940
= 17 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16946 16952
imp 16953 89
imp 16954 89
imp 16939 16955
imp 16956 89
imp 16957 89
imp 1966 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 8163 15617
all 16967
all 16968
imp 16969 9648
imp 16970 89
imp 16971 89
imp 1966 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16980 16869
imp 16966 16981
imp 16936 16982
= 4477 720
imp 16984 89
all 16985
imp 16986 89
imp 8049 15682
all 16988
all 16989
= 592 8055
imp 16991 89
all 16992
imp 16993 89
+ 8060 142
= 17 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 16994 17000
imp 17001 89
imp 17002 89
imp 16990 17003
imp 17004 89
imp 17005 89
imp 1966 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 15779 15682
all 17015
all 17016
imp 17017 15798
imp 17018 89
imp 17019 89
imp 1966 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 944
imp 17014 17029
imp 16987 17030
all 17031
= 13958 127
imp 17033 89
all 17034
imp 17035 89
imp 8212 15754
all 17037
all 17038
= 592 8218
imp 17040 89
all 17041
imp 17042 89
+ 8223 142
= 17 17044
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 17043 17049
imp 17050 89
imp 17051 89
imp 17039 17052
imp 17053 89
imp 17054 89
imp 1966 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 15768 944
imp 17063 17064
imp 17036 17065
all 17066
all 17067
imp 2368 15846
all 17069
all 17070
imp 17071 2387
imp 17072 89
imp 17073 89
imp 1966 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 15860 944
imp 17082 17083
imp 147 17084
all 17085
all 17086
all 17087
spec 2419 542 4142
spec 17088 313 17089
spec 17068 394 17090
spec 17032 2126 17091
spec 16983 1 17092
= 2669 142
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
spec 15907 127 15908
mp 17098 17099 4142
mp 16932 17093 17100
imp 2368 2692
all 17102
all 17103
imp 17104 2387
imp 17105 89
imp 17106 89
imp 1966 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 2466 15617
all 17116
all 17117
imp 17118 2486
imp 17119 89
imp 17120 89
imp 1966 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
* 127 903
s 17130
+ 17131 1
= 17132 6135
imp 17133 89
all 17134
imp 17135 89
+ 6140 17130
= 17 17137
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
imp 17136 17142
imp 17143 89
imp 17144 89
imp 16939 17145
imp 17146 89
imp 17147 89
imp 1966 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 17129 17156
imp 713 15682
all 17158
all 17159
imp 17160 2066
imp 17161 89
imp 17162 89
imp 1966 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 2082 15682
all 17172
all 17173
* 127 949
s 17175
+ 17176 1
= 17177 2091
imp 17178 89
all 17179
imp 17180 89
+ 2096 17175
= 17 17182
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 17181 17187
imp 17188 89
imp 17189 89
imp 17174 17190
imp 17191 89
imp 17192 89
imp 1966 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17171 17201
all 17202
spec 2119 542 4142
spec 17203 127 17204
spec 17157 5 17205
mp 17115 17206 4142
mp 16928 17101 17207
mp 16799 17208 4142
mp 16877 16899 17209
imp 16980 1777
spec 17211 1 4142
mp 16799 17212 4142
mp 398 17210 17213
mp 16826 16873 17214
intro 17215
imp 17129 2707
spec 17217 5 4142
mp 17115 17218 4142
mp 16621 17216 17219
mp 89 4142 17220
intro 17221
gen 17222
mp 16801 16820 17223
intro 17224
dne 17225
mp 89 4142 17226
intro 17227
gen 17228
mp 16766 16785 17229
intro 17230
dne 17231
intro 17232
dne 17233
intro 17234
mp 2504 4142 17235
imp 17104 2540
imp 17237 89
imp 17238 89
imp 1966 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
spec 16818 17 16819
imp 944 2602
imp 11913 17251
all 17252
spec 1158 5 4142
spec 17253 1 17254
spec 1156 142 17255
imp 16788 4791
imp 17257 89
imp 17258 89
imp 1966 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
= 12708 394
imp 17268 89
all 17269
imp 17270 89
= 3986 8182
imp 17272 89
all 17273
imp 17274 89
+ 8187 394
= 17 17276
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 17275 17281
imp 17282 89
imp 17283 89
imp 16969 17284
imp 17285 89
imp 17286 89
imp 1966 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17129 1154
imp 17295 17296
imp 17271 17297
= 12717 542
imp 17299 89
all 17300
imp 17301 89
= 592 15784
imp 17303 89
all 17304
imp 17305 89
+ 15789 142
= 17 17307
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
imp 17306 17312
imp 17313 89
imp 17314 89
imp 17017 17315
imp 17316 89
imp 17317 89
imp 1966 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 4759 15682
all 17327
all 17328
imp 17329 8386
imp 17330 89
imp 17331 89
imp 1966 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 944
imp 17326 17341
imp 17302 17342
all 17343
= 15962 127
imp 17345 89
all 17346
imp 17347 89
= 184 4609
imp 17349 89
all 17350
imp 17351 89
imp 17352 15754
all 17353
all 17354
* 8208 5
s 17356
= 592 17357
imp 17358 89
all 17359
imp 17360 89
* 1 17357
+ 17362 142
= 17 17363
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 17361 17368
imp 17369 89
imp 17370 89
imp 17355 17371
imp 17372 89
imp 17373 89
imp 1966 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 17064
imp 17348 17383
all 17384
all 17385
spec 17088 394 17089
spec 17386 127 17387
spec 17344 5 17388
spec 17298 1 17389
mp 17097 17390 4142
mp 17267 17391 4142
mp 17247 17392 4142
mp 944 17256 17393
spec 396 17 4142
spec 17217 1 4142
mp 17247 17396 4142
mp 2553 17395 17397
intro 17398
mp 398 17394 17399
mp 12026 4142 17400
intro 17401
gen 17402
mp 17249 17250 17403
intro 17404
dne 17405
intro 17406
gen 17407
intro 17408
mp 2505 17236 17409
intro 17410
intro 17411
intro 17412
intro 17413
intro 17414
gen 17415
gen 17416
gen 17417
gen 17418
gen 17419
mp 2517 16764 17420
intro 17421
spec 16818 1 16819
= 3986 2472
imp 17424 89
all 17425
imp 17426 89
+ 2477 394
= 17 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17427 17433
imp 17434 89
imp 17435 89
imp 2695 17436
imp 17437 89
imp 17438 89
imp 1966 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
= 9721 2472
imp 17448 89
all 17449
imp 17450 89
+ 2477 9719
= 17 17452
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 17451 17457
imp 17458 89
imp 17459 89
imp 2695 17460
imp 17461 89
imp 17462 89
imp 1966 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
* 549 142
s 17472
+ 17473 1
= 17474 4777
imp 17475 89
all 17476
imp 17477 89
+ 4782 17472
= 17 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17478 17484
imp 17485 89
imp 17486 89
imp 15638 17487
imp 17488 89
imp 17489 89
imp 1966 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
= 761 1
imp 15649 17499
imp 17498 17500
imp 15707 8196
imp 17502 89
imp 17503 89
imp 1966 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 15718 119
imp 17512 17513
all 17514
imp 15757 2270
imp 17516 89
imp 17517 89
imp 1966 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 15768 119
imp 17526 17527
all 17528
all 17529
spec 2286 542 4142
spec 17530 142 17531
spec 17515 268 17532
spec 17501 17 17533
imp 541 15617
all 17535
all 17536
= 17474 9958
imp 17538 89
all 17539
imp 17540 89
+ 9963 17472
= 17 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17541 17547
imp 17548 89
imp 17549 89
imp 17537 17550
imp 17551 89
imp 17552 89
imp 1966 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
+ 949 549
= 184 17562
imp 17563 89
all 17564
imp 17565 89
imp 17566 15617
all 17567
all 17568
* 549 127
s 17570
+ 17571 1
+ 896 394
s 17573
* 17574 5
s 17575
= 17572 17576
imp 17577 89
all 17578
imp 17579 89
* 1 17576
+ 17581 17570
= 17 17582
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 17580 17587
imp 17588 89
imp 17589 89
imp 17569 17590
imp 17591 89
imp 17592 89
imp 1966 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 16527 17601
+ 956 542
= 184 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 15682
all 17608
all 17609
s 11808
+ 17611 1
+ 903 142
s 17613
* 17614 5
s 17615
= 17612 17616
imp 17617 89
all 17618
imp 17619 89
* 1 17616
+ 17621 11808
= 17 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17620 17627
imp 17628 89
imp 17629 89
imp 17610 17630
imp 17631 89
imp 17632 89
imp 1966 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17171 17641
all 17642
= 4477 4777
imp 17644 89
all 17645
imp 17646 89
+ 4782 542
= 17 17648
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 17647 17653
imp 17654 89
imp 17655 89
imp 16788 17656
imp 17657 89
imp 17658 89
imp 1966 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 713 15754
all 17668
all 17669
imp 17670 2066
imp 17671 89
imp 17672 89
imp 1966 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
+ 4609 542
= 184 17682
imp 17683 89
all 17684
imp 17685 89
imp 17686 15754
all 17687
all 17688
+ 949 142
s 17690
* 17691 5
s 17692
= 2328 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 2326
= 17 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
imp 17706 89
imp 17689 17707
imp 17708 89
imp 17709 89
imp 1966 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17681 17718
all 17719
all 17720
imp 16980 17721
imp 713 15846
all 17723
all 17724
imp 17725 2066
imp 17726 89
imp 17727 89
imp 1966 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 2322 15846
all 17737
all 17738
imp 17739 2346
imp 17740 89
imp 17741 89
imp 1966 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17736 17750
all 17751
all 17752
imp 17171 17753
all 17754
spec 2363 542 4142
spec 17755 394 17756
spec 17722 127 17757
mp 17667 17758 4142
spec 17643 5 17759
spec 17602 1 17760
mp 16780 17761 4142
subst 17561 505 142 4142 17762
mp 17471 17534 17763
mp 17447 17764 4142
= 268 268
= 1620 761
imp 17767 89
spec 17768 1 4142
refl 268
law 17770
mp 17766 17769 17771
intro 17772
subst 2461 268 17 17765 17773
mp 1645 4142 17774
intro 17775
gen 17776
mp 16782 17423 17777
intro 17778
dne 17779
mp 272 4142 17780
intro 17781
gen 17782
mp 146 4142 17783
intro 17784
dne 17785
intro 17786
intro 17787
intro 17788
gen 17789
gen 17790
gen 17791
gen 17792
gen 17793
mp 2420 17422 17794
intro 17795
imp 2082 2303
all 17797
all 17798
imp 17799 2184
imp 17800 89
imp 17801 89
imp 1966 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 10291 2303
all 17811
all 17812
= 2328 10298
imp 17814 89
all 17815
imp 17816 89
+ 10303 2326
= 17 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17817 17823
imp 17824 89
imp 17825 89
imp 17813 17826
imp 17827 89
imp 17828 89
imp 1966 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17810 17837
all 17838
imp 2359 17839
all 17840
imp 1970 2215
all 17842
all 17843
imp 17844 2157
imp 17845 89
imp 17846 89
imp 1966 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 10332 2215
all 17856
all 17857
= 4445 10339
imp 17859 89
all 17860
imp 17861 89
+ 10344 751
= 17 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17862 17868
imp 17869 89
imp 17870 89
imp 17858 17871
imp 17872 89
imp 17873 89
imp 1966 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17855 17882
all 17883
ind 2359
imp 10372 2303
all 17886
all 17887
= 695 10379
imp 17889 89
all 17890
imp 17891 89
+ 10384 127
= 17 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17892 17898
imp 17899 89
imp 17900 89
imp 17888 17901
imp 17902 89
imp 17903 89
imp 1966 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
= 1 69
imp 1970 2303
all 17914
all 17915
imp 17916 2157
imp 17917 89
imp 17918 89
imp 1966 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 1203
spec 2170 127 4142
spec 17928 1 17929
mp 17855 17930 4142
subst 1205 1 51 17931 12219
spec 53 5 4142
subst 1424 51 1 17932 17933
refl 59
law 17935
subst 17913 59 5 17934 17936
imp 541 2303
all 17938
all 17939
= 3986 9958
imp 17941 89
all 17942
imp 17943 89
+ 9963 394
= 17 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
imp 17944 17950
imp 17951 89
imp 17952 89
imp 17940 17953
imp 17954 89
imp 17955 89
imp 1966 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
subst 17964 17 4953 10494 4142
subst 17912 5 59 17937 17965
intro 17966
gen 17967
mp 17884 17885 17968
= 5 11725
imp 17970 89
imp 2454 17971
imp 17972 89
imp 17973 89
all 17974
imp 3191 2440
all 17976
all 17977
imp 17978 3210
imp 17979 89
imp 17980 89
imp 1966 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
* 1 542
= 5 17990
imp 17991 89
imp 17247 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17989 17997
imp 2082 2692
all 17999
all 18000
imp 18001 2184
imp 18002 89
imp 18003 89
imp 1966 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
= 5 8353
imp 18013 89
imp 16527 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 18012 18019
all 18020
spec 2256 142 4142
spec 18021 5 18022
spec 17998 1 18023
mp 17810 18024 4142
imp 10516 2440
all 18026
all 18027
= 5237 10524
imp 18029 89
all 18030
imp 18031 89
+ 10529 5235
= 17 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 18032 18038
imp 18039 89
imp 18040 89
imp 18028 18041
imp 18042 89
imp 18043 89
imp 1966 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 10594 2692
all 18053
all 18054
= 695 10603
imp 18056 89
all 18057
imp 18058 89
+ 10608 127
= 17 18060
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18059 18065
imp 18066 89
imp 18067 89
imp 18055 18068
imp 18069 89
imp 18070 89
imp 1966 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
* 268 394
* 761 542
= 18081 1
* 127 11725
* 142 2126
= 18084 1620
subst 1399 5 11725 4142 6003
refl 18083
law 18087
subst 18085 11725 5 18086 18088
* 1 2086
= 1 18084
= 18084 1
* 2246 394
* 5 142
* 18094 1
* 5 1620
= 18095 18096
spec 86 1 4142
spec 85 127 18098
spec 18097 394 18099
= 18081 17990
spec 7417 1 7418
refl 18080
law 18103
subst 18101 268 2246 18102 18104
= 1 18081
* 761 1
* 142 59
= 18107 18108
* 1586 1
* 394 59
= 18110 18111
all 18112
spec 86 127 4142
spec 18113 1 18114
spec 18109 394 18115
subst 18106 18080 18083 18116 18104
subst 18092 18080 18093 18105 18117
subst 18092 18093 18090 18100 18118
subst 18091 18083 18090 18119 18088
subst 18082 18093 18090 18100 18105
subst 18082 18090 18083 18120 18121
subst 18082 18083 163 18089 18122
imp 541 2692
all 18124
all 18125
* 17472 896
s 18127
+ 18128 1
= 18129 9958
imp 18130 89
all 18131
imp 18132 89
+ 9963 18127
= 17 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18133 18139
imp 18140 89
imp 18141 89
imp 18126 18142
imp 18143 89
imp 18144 89
imp 1966 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 10554 2440
all 18154
all 18155
= 9721 10561
imp 18157 89
all 18158
imp 18159 89
+ 10566 9719
= 17 18161
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 18160 18166
imp 18167 89
imp 18168 89
imp 18156 18169
imp 18170 89
imp 18171 89
imp 1966 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 10967 2692
all 18181
all 18182
imp 18183 10986
imp 18184 89
imp 18185 89
imp 1966 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 10921 2692
all 18195
all 18196
* 127 896
s 18198
+ 18199 1
= 18200 10928
imp 18201 89
all 18202
imp 18203 89
+ 10933 18198
= 17 18205
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 18204 18210
imp 18211 89
imp 18212 89
imp 18197 18213
imp 18214 89
imp 18215 89
imp 1966 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18194 18224
imp 2082 15617
all 18226
all 18227
= 17132 2091
imp 18229 89
all 18230
imp 18231 89
+ 2096 17130
= 17 18233
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
imp 18232 18238
imp 18239 89
imp 18240 89
imp 18228 18241
imp 18242 89
imp 18243 89
imp 1966 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 16815 18252
all 18253
spec 2119 394 4142
spec 18254 148 18255
spec 18225 268 18256
= 17572 10972
imp 18258 89
all 18259
imp 18260 89
+ 10977 17570
= 17 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 18261 18267
imp 18268 89
imp 18269 89
imp 18183 18270
imp 18271 89
imp 18272 89
imp 1966 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 17247 18281
spec 18282 1 4142
mp 2454 18283 4142
mp 18180 18257 18284
subst 18153 10798 10799 10915 18285
subst 18079 18080 163 18123 18286
intro 18287
mp 17970 4142 4142
intro 18289
intro 18290
mp 17972 4142 18291
intro 18292
dne 18293
mp 17970 18288 18294
intro 18295
mp 2454 4142 4142
intro 18297
intro 18298
mp 17972 4142 18299
intro 18300
dne 18301
mp 2454 18296 18302
intro 18303
mp 17973 18304 4142
mp 18052 4142 18305
intro 18306
gen 18307
mp 17975 18025 18308
intro 18309
dne 18310
intro 18311
gen 18312
intro 18313
gen 18314
mp 17841 17969 18315
intro 18316
gen 18317
gen 18318
gen 18319
mp 2364 17796 18320
intro 18321
imp 3191 2215
all 18323
all 18324
imp 18325 10645
imp 18326 89
imp 18327 89
imp 1966 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18325 3210
imp 18337 89
imp 18338 89
imp 1966 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 119
imp 18336 18348
all 18349
all 18350
imp 2285 18351
all 18352
imp 1970 2062
all 18354
all 18355
imp 18356 4182
imp 18357 89
imp 18358 89
imp 1966 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18356 2157
imp 18368 89
imp 18369 89
imp 1966 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 119
imp 18367 18379
all 18380
all 18381
ind 2285
imp 17855 1203
spec 2170 17 4142
spec 18384 1 18385
mp 18378 18386 4142
subst 1205 1 51 18387 12219
spec 18384 5 18385
mp 18367 18389 4142
subst 768 51 1 18388 18390
intro 18391
intro 18392
gen 18393
gen 18394
mp 18382 18383 18395
imp 2371 2540
imp 18397 89
imp 18398 89
imp 1966 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
= 17 7416
imp 18408 89
imp 18407 18409
imp 18410 89
imp 18411 89
all 18412
imp 3717 2303
all 18414
all 18415
imp 18416 3837
imp 18417 89
imp 18418 89
imp 1966 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 2497 17971
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18427 18432
imp 2082 2440
all 18434
all 18435
imp 18436 2184
imp 18437 89
imp 18438 89
imp 1966 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 2751 17992
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18447 18452
all 18453
spec 2256 127 4142
spec 18454 17 18455
spec 18433 5 18456
mp 18336 18457 4142
= 17 11725
imp 18459 89
imp 2497 18460
imp 18461 89
imp 18462 89
all 18463
imp 18416 3737
imp 18465 89
imp 18466 89
imp 1966 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 6129 2440
all 18476
all 18477
imp 18478 6149
imp 18479 89
imp 18480 89
imp 1966 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
imp 16799 17992
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18489 18494
spec 18021 127 18022
spec 18495 5 18496
mp 18475 18497 4142
* 17 542
= 18499 1
mp 18459 4142 4142
intro 18501
intro 18502
mp 18461 4142 18503
intro 18504
dne 18505
subst 1501 17 11725 18506 6038
= 18499 17990
imp 2469 4698
imp 18509 89
imp 18510 89
imp 1966 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 16788 12333
imp 18520 89
imp 18521 89
imp 1966 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 16799 768
imp 18530 18531
imp 16969 8196
imp 18533 89
imp 18534 89
imp 1966 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 16980 119
imp 18543 18544
all 18545
spec 18546 5 4142
spec 18532 1 18547
= 127 1971
imp 18549 89
imp 18519 18550
mp 18519 4142 4142
intro 18552
intro 18553
mp 18551 4142 18554
intro 18555
dne 18556
mp 18519 18548 18557
mp 2497 4142 4142
intro 18559
intro 18560
mp 18461 4142 18561
intro 18562
dne 18563
mp 2497 18558 18564
refl 1971
law 18566
subst 18508 5 1 18565 18567
subst 18500 11725 17 18507 18568
mp 18549 4142 4142
intro 18570
intro 18571
mp 18551 4142 18572
intro 18573
dne 18574
subst 12315 1971 17 18569 18575
mp 12314 4142 18576
intro 18577
gen 18578
mp 18464 18498 18579
intro 18580
dne 18581
mp 37 4142 18582
intro 18583
gen 18584
mp 18413 18458 18585
intro 18586
dne 18587
intro 18588
intro 18589
gen 18590
gen 18591
intro 18592
gen 18593
mp 18353 18396 18594
gen 18595
mp 2287 18322 18596
intro 18597
imp 18413 89
= 127 11725
imp 18600 89
imp 2497 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
= 142 17990
imp 18607 89
imp 16799 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
spec 18611 1 4142
= 142 1959
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 1957 18619
imp 18620 89
= 542 2295
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
imp 2294 18626
imp 18627 89
imp 12517 18628
imp 2368 18629
all 18630
all 18631
imp 18632 12553
imp 18633 89
imp 18634 89
imp 18621 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
spec 2495 17 4142
= 846 12563
imp 18642 89
all 18643
imp 18644 89
+ 12568 51
= 127 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18645 18651
imp 18652 89
= 2202 12578
imp 18654 89
all 18655
imp 18656 89
+ 12583 2200
= 394 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18657 18663
imp 18664 89
imp 2036 18665
imp 2199 18666
all 18667
all 18668
imp 18669 12475
imp 18670 89
imp 18671 89
imp 18653 18672
imp 18673 89
spec 18638 5 4142
mp 18653 4142 4142
= 2290 12638
imp 18677 89
all 18678
imp 18679 89
+ 12643 2288
= 542 18681
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
imp 18680 18686
imp 18687 89
imp 12636 18688
imp 12623 18689
= 2427 12672
imp 18691 89
all 18692
imp 18693 89
+ 12677 2425
= 549 18695
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 18694 18700
imp 18701 89
imp 558 18702
imp 6129 18703
all 18704
spec 18705 5 4142
spec 18690 1 18706
mp 3191 18707 12740
mp 2036 18708 4142
intro 18709
intro 18710
gen 18711
gen 18712
mp 18669 4142 18713
mp 12474 18714 4142
intro 18715
mp 18671 18676 18716
intro 18717
mp 18674 18675 18718
intro 18719
mp 18640 18641 18720
intro 18721
mp 2497 4142 18722
= 2128 12758
imp 18724 89
all 18725
imp 18726 89
+ 12763 2126
= 127 18728
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 18727 18733
imp 18734 89
spec 12812 11725 12881
mp 12783 18736 4142
= 2049 12785
imp 18738 89
all 18739
imp 18740 89
+ 12790 2047
= 142 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18741 18747
imp 18748 89
imp 12922 18749
imp 12907 18750
imp 3191 18666
all 18752
spec 18753 142 4142
spec 18751 1 18754
mp 12903 18755 12946
mp 12474 18756 4142
mp 18735 18737 18757
mp 18600 18723 18758
intro 18759
mp 18603 18614 18760
intro 18761
mp 18613 4142 18762
intro 18763
gen 18764
mp 12476 12490 18765
intro 18766
dne 18767
intro 18768
mp 2185 4142 12985
intro 18770
dne 18771
mp 2183 18769 18772
intro 18773
mp 2085 4142 4142
intro 18775
intro 18776
mp 2185 4142 18777
intro 18778
dne 18779
mp 2085 18774 18780
intro 18781
mp 2186 4142 4142
intro 18783
intro 18784
mp 2188 4142 18785
intro 18786
dne 18787
mp 2186 18782 18788
intro 18789
mp 1966 4142 4142
intro 18791
intro 18792
mp 2188 4142 18793
intro 18794
dne 18795
mp 1966 18790 18796
intro 18797
mp 2189 18798 4142
mp 18606 4142 18799
intro 18800
gen 18801
mp 2191 4142 18802
intro 18803
dne 18804
mp 18599 4142 18805
intro 18806
gen 18807
mp 2194 4142 18808
intro 18809
dne 18810
intro 18811
gen 18812
gen 18813
gen 18814
mp 2257 18598 18815
intro 18816
= 17 51
spec 13059 51 13111
mp 2156 18819 4142
mp 1966 18820 4142
intro 18821
mp 2158 4142 13118
intro 18823
dne 18824
mp 2156 18822 18825
intro 18826
mp 2144 4142 4142
intro 18828
intro 18829
mp 2158 4142 18830
intro 18831
dne 18832
mp 2144 18827 18833
intro 18834
mp 2159 4142 4142
intro 18836
intro 18837
mp 2161 4142 18838
intro 18839
dne 18840
mp 2159 18835 18841
intro 18842
mp 2161 4142 18793
intro 18844
dne 18845
mp 1966 18843 18846
intro 18847
mp 2162 18848 4142
mp 18818 4142 18849
intro 18850
gen 18851
mp 2164 4142 18852
intro 18853
dne 18854
mp 1201 4142 18855
intro 18856
gen 18857
mp 2167 4142 18858
intro 18859
dne 18860
intro 18861
gen 18862
gen 18863
mp 2171 18817 18864
intro 18865
imp 2195 89
all 18867
imp 18868 89
imp 2123 18869
all 18870
imp 2168 89
all 18872
imp 18873 89
ind 2123
spec 18872 51 4142
spec 2005 1 4142
mp 2005 18876 18877
intro 18878
mp 18874 18875 18879
imp 18347 89
all 18881
imp 18882 89
spec 18881 2552 4142
+ 5669 1
= 18885 3196
imp 18886 89
all 18887
imp 18888 89
+ 3201 5668
= 17 18890
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 18889 18895
imp 18896 89
imp 18897 89
imp 18325 18898
imp 18899 89
imp 18900 89
imp 1966 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 2245 18909
+ 5706 1
= 18911 2091
imp 18912 89
all 18913
imp 18914 89
+ 2096 5705
= 17 18916
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
imp 18915 18921
imp 18922 89
imp 18923 89
imp 17799 18924
imp 18925 89
imp 18926 89
imp 1966 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 2317 18935
all 18936
spec 2119 17 4142
spec 18937 5 18938
spec 18910 1 18939
mp 2077 18940 4142
mp 2116 18884 18941
intro 18942
mp 18883 4142 18943
intro 18944
gen 18945
mp 2122 4142 18946
intro 18947
dne 18948
intro 18949
gen 18950
mp 18871 18880 18951
gen 18952
mp 2125 18866 18953
intro 18954
+ 10107 1
= 18956 3196
imp 18957 89
all 18958
imp 18959 89
+ 3201 9464
= 17 18961
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
imp 18960 18966
imp 18967 89
imp 18968 89
imp 18325 18969
imp 18970 89
imp 18971 89
imp 1966 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
s 3365
+ 18981 1
= 18982 3723
imp 18983 89
all 18984
imp 18985 89
+ 3728 3365
= 17 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18986 18992
imp 18993 89
imp 18994 89
imp 18416 18995
imp 18996 89
imp 18997 89
imp 1966 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 18994 13308
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
spec 13328 945 13353
s 10058
+ 19015 1
= 19016 6135
imp 19017 89
all 19018
imp 19019 89
+ 6140 10058
= 17 19021
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 19020 19026
imp 19027 89
imp 19028 89
imp 18478 19029
imp 19030 89
imp 19031 89
imp 1966 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 8049 2692
all 19041
all 19042
* 549 896
s 19044
+ 19045 1
= 19046 8055
imp 19047 89
all 19048
imp 19049 89
+ 8060 19044
= 17 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 19050 19056
imp 19057 89
imp 19058 89
imp 19043 19059
imp 19060 89
imp 19061 89
imp 1966 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
= 127 1959
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 1957 19075
imp 19076 89
= 394 2432
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 2431 19082
imp 19083 89
imp 12483 19084
imp 6129 19085
all 19086
all 19087
= 127 19021
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
imp 19020 19093
imp 19094 89
imp 19095 89
imp 19088 19096
imp 19097 89
imp 19098 89
imp 19077 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
spec 19068 5 4142
spec 19102 1 4142
= 846 13060
imp 19107 89
all 19108
imp 19109 89
+ 13065 51
= 142 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19110 19116
imp 19117 89
spec 13503 51 13504
mp 13485 19119 13506
mp 19118 19120 4142
mp 1966 4142 19121
= 2290 13513
imp 19123 89
all 19124
imp 19125 89
+ 13518 2288
= 542 19127
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
imp 19126 19132
imp 19133 89
* 1 720
spec 13566 19135 13570
mp 13530 19136 13579
= 2427 13536
imp 19138 89
all 19139
imp 19140 89
+ 13541 2425
= 549 19142
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
imp 19141 19147
imp 19148 89
imp 1068 19149
imp 13600 19150
= 2679 13624
imp 19152 89
all 19153
imp 19154 89
+ 13629 2677
= 720 19156
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 19155 19161
imp 19162 89
imp 729 19163
imp 4759 19164
all 19165
spec 19166 5 4142
spec 19151 1 19167
mp 2368 19168 4142
mp 1041 19169 13824
mp 19134 19137 19170
intro 19171
mp 2368 19172 13867
mp 2302 4142 19173
intro 19174
* 17 903
s 19176
+ 19177 1
= 19178 13874
imp 19179 89
all 19180
imp 19181 89
+ 13879 19176
= 394 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19182 19188
imp 19189 89
= 2427 13911
imp 19191 89
all 19192
imp 19193 89
+ 13916 2425
= 394 19195
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
imp 19194 19200
imp 19201 89
subst 19202 542 1 14121 4142
subst 19190 549 5 13906 19203
mp 2302 4142 19204
intro 19205
mp 13511 19175 19206
intro 19207
dne 19208
intro 19209
intro 19210
gen 19211
gen 19212
mp 18416 4142 19213
mp 18994 19214 4142
intro 19215
mp 18997 19122 19216
intro 19217
mp 19000 19106 19218
intro 19219
mp 19104 19105 19220
intro 19221
intro 19222
mp 19007 4142 14154
intro 19224
dne 19225
mp 13307 19223 19226
intro 19227
mp 18994 4142 4142
intro 19229
intro 19230
mp 19007 4142 19231
intro 19232
dne 19233
mp 18994 19228 19234
intro 19235
mp 19008 19236 4142
mp 19070 4142 19237
intro 19238
gen 19239
mp 19010 4142 19240
intro 19241
dne 19242
mp 19040 4142 19243
intro 19244
gen 19245
mp 19013 19014 19246
intro 19247
dne 19248
intro 19249
mp 2067 4142 14184
intro 19251
dne 19252
mp 709 19250 19253
intro 19254
mp 2065 4142 4142
intro 19256
intro 19257
mp 2067 4142 19258
intro 19259
dne 19260
mp 2065 19255 19261
intro 19262
mp 2068 4142 4142
intro 19264
intro 19265
mp 2070 4142 19266
intro 19267
dne 19268
mp 2068 19263 19269
intro 19270
mp 2070 4142 18793
intro 19272
dne 19273
mp 1966 19271 19274
intro 19275
mp 2071 19276 4142
mp 19006 4142 19277
intro 19278
gen 19279
mp 2073 4142 19280
intro 19281
dne 19282
mp 18980 4142 19283
intro 19284
gen 19285
mp 2076 4142 19286
intro 19287
dne 19288
intro 19289
gen 19290
gen 19291
gen 19292
mp 2120 18955 19293
intro 19294
imp 927 89
all 19296
imp 2021 89
all 19298
imp 19299 89
= 903 348
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
imp 337 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
all 19310
spec 365 542 4142
spec 19311 394 19312
spec 19300 5 19313
= 184 914
imp 19315 89
all 19316
imp 19317 89
+ 919 17
= 720 19319
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 19318 19324
imp 19325 89
* 591 720
s 19327
= 7 19328
imp 19329 89
all 19330
imp 19331 89
* 1 19328
+ 19333 5
= 896 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 19332 19339
imp 19340 89
= 7 2845
imp 19342 89
all 19343
imp 19344 89
+ 2850 5
= 549 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19345 19351
imp 19352 89
imp 19353 119
imp 2858 19354
= 184 14679
imp 19356 89
all 19357
imp 19358 89
+ 14684 17
= 720 19360
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
imp 19359 19365
imp 19366 89
= 7 14679
imp 19368 89
all 19369
imp 19370 89
+ 14684 5
= 720 19372
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
imp 19371 19377
imp 19378 89
imp 19379 119
imp 19367 19380
all 19381
= 7 1043
imp 19383 89
all 19384
imp 19385 89
+ 1048 5
= 896 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19386 19392
imp 19393 89
imp 19394 119
imp 1056 19395
all 19396
all 19397
= 903 492
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 490 19403
imp 19404 89
= 903 647
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 646 19410
imp 19411 89
imp 19412 119
imp 19405 19413
all 19414
all 19415
all 19416
spec 660 394 4142
spec 19417 142 19418
spec 19398 17 19419
spec 19382 1 19420
spec 19355 5 19421
imp 19341 19353
imp 14946 19423
imp 713 13692
all 19425
spec 19426 17 4142
spec 19424 1 19427
mp 14636 19428 4142
mp 927 19429 4142
mp 12636 19422 19430
mp 12854 19431 4142
subst 19341 1 5 19432 4142
mp 19326 4142 19433
intro 19434
gen 19435
mp 19297 19314 19436
intro 19437
dne 19438
intro 19439
intro 19440
intro 19441
gen 19442
gen 19443
gen 19444
gen 19445
gen 19446
gen 19447
gen 19448
mp 2046 19295 19449
intro 19450
= 51 1959
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 1957 19456
imp 19457 89
= 51 348
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 337 19463
imp 19464 89
s 18094
+ 19466 1
= 19467 1976
imp 19468 89
all 19469
imp 19470 89
+ 1981 18094
= 51 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19471 19477
imp 19478 89
imp 19465 19479
imp 1970 19480
all 19481
all 19482
imp 19458 89
imp 19483 19484
imp 19485 89
imp 19486 89
imp 19458 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
spec 2003 51 4142
s 1233
= 846 19494
imp 19495 89
all 19496
imp 19497 89
* 1 19494
+ 19499 51
= 51 19500
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 19498 19505
imp 19506 89
* 183 51
s 19508
= 7 19509
imp 19510 89
all 19511
imp 19512 89
* 1 19509
+ 19514 5
= 51 19515
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 19513 19520
imp 19521 89
s 7000
+ 19523 1
* 1974 51
s 19525
= 19524 19526
imp 19527 89
all 19528
imp 19529 89
* 1 19526
+ 19531 7000
= 51 19532
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 19530 19537
imp 19538 89
imp 19522 19539
imp 1970 19540
all 19541
all 19542
imp 19507 89
imp 19543 19544
imp 19545 89
imp 19546 89
imp 19507 19547
imp 19548 89
spec 19490 51 4142
+ 845 0
= 19551 19494
spec 19496 0 4142
= 19551 1
+ 51 51
= 1 19494
= 19494 1
= 1 19555
= 19555 1
s 14507
= 19560 208
refl 19560
law 19562
subst 19561 14507 51 14520 19563
addS 51 0
law 19565
subst 19559 19560 845 19564 19566
refl 19555
law 19568
subst 19558 19555 845 19567 19569
= 19494 208
refl 19494
law 19572
subst 19571 1233 51 6282 19573
subst 19557 845 19555 19570 19574
subst 19556 19494 19555 19575 19573
+ 19555 0
add0 19555
law 19578
= 19551 6319
refl 19551
law 19581
subst 19580 845 19555 19570 19582
subst 19554 19577 19555 19579 19583
subst 19554 19555 19494 19576 19584
mp 19552 19553 19585
intro 19586
mp 19498 4142 19587
* 0 19494
+ 19589 51
= 51 19590
spec 19502 0 4142
= 1 19590
= 19590 1
+ 0 51
spec 3 51 4142
= 19590 6314
= 19589 1
* 0 19555
spec 49 19555 4142
= 19589 48
refl 19589
law 19602
subst 19601 19494 19555 19575 19603
subst 19598 19599 0 19600 19604
refl 19590
law 19606
subst 19597 19589 0 19605 19607
subst 19594 19595 51 19596 19608
subst 19593 19590 51 19609 19607
mp 19591 19592 19610
intro 19611
mp 19504 19588 19612
intro 19613
mp 19507 4142 19614
mp 19543 4142 14579
mp 19507 19616 19614
intro 19617
mp 19546 19615 19618
intro 19619
mp 19549 19550 19620
intro 19621
mp 19492 19493 19622
intro 19623
gen 19624
mp 2006 19451 19625
intro 19626
mp 523 6026 4142
mp 6021 19628 6039
intro 19629
mp 1760 6020 19630
* 127 208
= 19632 235
imp 19633 12314
* 142 208
= 19635 236
= 142 5
imp 19636 19637
all 19638
spec 244 17 4142
spec 19639 5 19640
spec 19634 1 19641
= 268 70
= 3373 1
= 751 1
subst 19645 163 7000 7419 4142
= 1 751
spec 7417 17 7418
refl 378
law 19649
subst 19647 378 929 19648 19650
subst 19644 378 7000 19646 19651
subst 19643 127 208 4142 19652
mp 237 19642 19653
mp 37 4142 19654
intro 19655
gen 19656
mp 6019 19631 19657
intro 19658
dne 19659
intro 19660
intro 19661
gen 19662
gen 19663
gen 19664
mp 1951 19627 19665
intro 19666
* 6 549
s 19668
= 3986 19669
imp 19670 89
all 19671
imp 19672 89
* 1 19669
+ 19674 394
= 720 19675
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
imp 19673 19680
imp 19681 89
imp 19682 89
imp 453 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 2602 19688
imp 2021 19689
all 19690
imp 393 19691
all 19692
* 6 542
s 19694
= 592 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 142
= 549 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
imp 19708 89
imp 760 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 1154 19714
imp 14707 19715
= 128 127
imp 19717 89
all 19718
imp 19719 89
spec 19692 17 4142
spec 107 17 4142
mp 19720 19721 19722
spec 19716 1 19723
mp 1068 19724 4142
mp 944 19725 4142
intro 19726
* 1974 720
s 19728
= 7 19729
imp 19730 89
all 19731
imp 19732 89
* 1 19729
+ 19734 5
= 896 19735
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 19733 19740
imp 19741 89
imp 317 19683
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 2602 19747
imp 19742 19748
all 19749
imp 786 19750
imp 19692 19751
all 19752
* 51 549
s 19754
= 7 19755
imp 19756 89
all 19757
imp 19758 89
* 1 19755
+ 19760 5
= 720 19761
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 19759 19766
imp 19767 89
= 7 0
imp 19769 89
all 19770
imp 19771 89
imp 19772 19709
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 1154 19777
imp 19768 19778
all 19779
imp 14841 19780
ind 19692
= 268 51
imp 19783 89
all 19784
imp 19785 89
spec 1475 17 4142
mp 1867 19787 4142
= 846 19755
imp 19789 89
all 19790
imp 19791 89
+ 19760 51
= 720 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19792 19798
imp 19799 89
* 51 720
s 19801
= 184 19802
imp 19803 89
all 19804
imp 19805 89
* 1 19802
+ 19807 17
= 896 19808
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
imp 19806 19813
imp 19814 89
= 7 19802
imp 19816 89
all 19817
imp 19818 89
+ 19807 5
= 896 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19819 19825
imp 19826 89
imp 19827 119
imp 19815 19828
= 184 14811
imp 19830 89
all 19831
imp 19832 89
+ 14816 17
= 903 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19833 19839
imp 19840 89
imp 14824 119
imp 19841 19842
all 19843
= 7 14638
imp 19845 89
all 19846
imp 19847 89
+ 14643 5
= 949 19849
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 19848 19854
imp 19855 89
imp 19856 119
imp 14651 19857
all 19858
all 19859
= 956 492
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 490 19865
imp 19866 89
= 956 647
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 646 19872
imp 19873 89
imp 19874 119
imp 19867 19875
all 19876
all 19877
all 19878
spec 660 549 4142
spec 19879 542 19880
spec 19860 0 19881
spec 19844 1 19882
spec 19829 51 19883
mp 19768 19884 4142
mp 19800 19885 4142
subst 2602 1 51 19886 4142
mp 19786 19788 19887
intro 19888
dne 19889
intro 19890
intro 19891
gen 19892
intro 19893
mp 19781 19782 19894
= 7 898
imp 19896 89
all 19897
imp 19898 89
+ 904 5
= 903 19900
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
imp 19899 19905
imp 19906 89
imp 19907 89
all 19908
imp 13714 89
all 19910
imp 19911 89
= 956 348
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 337 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
all 19922
spec 365 720 4142
spec 19923 549 19924
spec 19912 5 19925
= 7 591
imp 19927 89
all 19928
imp 19929 89
* 6 720
s 19931
= 4477 19932
imp 19933 89
all 19934
imp 19935 89
* 1 19932
+ 19937 542
= 896 19938
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 19936 19943
imp 19944 89
imp 19945 89
imp 19930 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19341 89
all 19952
imp 13691 89
all 19954
imp 19955 89
= 949 348
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 337 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
all 19966
spec 365 549 4142
spec 19967 542 19968
spec 19956 17 19969
= 7 593
imp 19971 89
all 19972
imp 19973 89
* 6 896
s 19975
= 13958 19976
imp 19977 89
all 19978
imp 19979 89
* 1 19976
+ 19981 549
= 903 19982
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 19980 19987
imp 19988 89
imp 19989 89
imp 19974 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 760 19990
imp 19996 89
imp 19997 89
all 19998
= 184 14653
imp 20000 89
all 20001
imp 20002 89
+ 14658 17
= 949 20004
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 20003 20009
imp 20010 89
* 6 903
s 20012
= 13971 20013
imp 20014 89
all 20015
imp 20016 89
* 1 20013
+ 20018 720
= 949 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20017 20024
imp 20025 89
imp 20026 89
imp 6588 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 7863 20032
imp 14890 20033
= 143 549
imp 20035 89
all 20036
imp 20037 89
= 592 549
imp 20039 89
all 20040
imp 20041 89
= 143 591
imp 20043 89
all 20044
imp 20045 89
= 2518 593
imp 20047 89
all 20048
imp 20049 89
imp 14855 14921
imp 20050 20051
imp 123 7804
imp 15724 20053
all 20054
spec 140 127 4142
spec 20055 313 20056
spec 20052 542 20057
spec 117 127 4142
mp 20046 20058 20059
mp 20042 20060 4142
mp 20038 4142 20061
spec 20034 5 20062
mp 20011 20063 4142
= 2719 1069
imp 20065 89
all 20066
imp 20067 89
imp 2763 6694
imp 20068 20069
imp 20069 20068
imp 20071 89
imp 20070 20072
= 4750 69
imp 20074 89
all 20075
imp 20076 89
imp 16218 7863
imp 20077 20078
imp 20078 20077
imp 20080 89
imp 20079 20081
imp 20082 89
imp 4749 20083
= 4844 69
imp 20085 89
all 20086
imp 20087 89
imp 16502 15703
imp 20088 20089
imp 20089 20088
imp 20091 89
imp 20090 20092
imp 20093 89
imp 4843 20094
all 20095
spec 1877 394 4142
spec 20096 1 20097
spec 20084 5 20098
mp 4677 20099 4142
mp 20070 4142 4142
intro 20101
intro 20102
mp 20073 20100 20103
intro 20104
dne 20105
= 1 1069
= 695 14787
imp 20108 89
all 20109
imp 20110 89
+ 14792 127
= 949 20112
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
imp 20111 20117
imp 20118 89
= 1071 14787
imp 20120 89
all 20121
imp 20122 89
+ 14792 1069
= 949 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
s 929
+ 20132 1
= 20133 951
imp 20134 89
all 20135
imp 20136 89
+ 957 929
= 956 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
= 7 951
imp 20146 89
all 20147
imp 20148 89
+ 957 5
= 956 20150
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
imp 20149 20155
imp 20156 89
= 1069 1
imp 20157 20158
imp 20145 20159
= 184 15162
imp 20161 89
all 20162
imp 20163 89
+ 15167 17
= 4609 20165
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
imp 20164 20170
imp 20171 89
imp 15175 119
imp 20172 20173
all 20174
* 313 4609
s 20176
= 184 20177
imp 20178 89
all 20179
imp 20180 89
* 1 20177
+ 20182 17
= 6705 20183
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
imp 20181 20188
imp 20189 89
= 7 20177
imp 20191 89
all 20192
imp 20193 89
+ 20182 5
= 6705 20195
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20194 20200
imp 20201 89
imp 20202 119
imp 20190 20203
all 20204
all 20205
= 8256 492
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 490 20211
imp 20212 89
= 8256 647
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 646 20218
imp 20219 89
imp 20220 119
imp 20213 20221
all 20222
all 20223
all 20224
spec 660 903 4142
spec 20225 896 20226
spec 20206 313 20227
spec 20175 64 20228
spec 20160 17 20229
= 3986 720
imp 20231 89
all 20232
imp 20233 89
* 593 896
s 20235
= 7 20236
imp 20237 89
all 20238
imp 20239 89
* 1 20236
+ 20241 5
= 903 20242
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 20240 20247
imp 20248 89
= 19524 951
imp 20250 89
all 20251
imp 20252 89
+ 957 7000
= 956 20254
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
imp 20253 20259
imp 20260 89
imp 20249 20261
imp 15258 20262
imp 20234 20263
= 4477 896
imp 20265 89
all 20266
imp 20267 89
* 2078 903
s 20269
= 7 20270
imp 20271 89
all 20272
imp 20273 89
* 1 20270
+ 20275 5
= 949 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20274 20281
imp 20282 89
= 1071 15162
imp 20284 89
all 20285
imp 20286 89
+ 15167 1069
= 4609 20288
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20287 20293
imp 20294 89
imp 20283 20295
imp 15160 20296
imp 20268 20297
all 20298
= 695 903
imp 20300 89
all 20301
imp 20302 89
* 313 949
s 20304
= 7 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 5
= 956 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
* 1072 4609
s 20319
= 1071 20320
imp 20321 89
all 20322
imp 20323 89
* 1 20320
+ 20325 1069
= 6705 20326
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 20324 20331
imp 20332 89
imp 20318 20333
imp 20190 20334
imp 20303 20335
all 20336
all 20337
spec 20338 127 4142
spec 20299 5 20339
spec 20264 1 20340
mp 20042 20341 4142
mp 20011 20342 4142
mp 19341 20343 4142
mp 20131 20230 20344
mp 20119 20345 4142
refl 64
law 20347
subst 20107 64 17 20346 20348
subst 7863 17 64 20349 4142
mp 20068 20106 20350
mp 2763 20351 4142
mp 6694 20064 20352
= 7 2078
imp 20354 89
all 20355
imp 20356 89
imp 20357 20027
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
spec 20360 1 4142
imp 7804 201
imp 713 20364
spec 7926 142 7927
spec 20365 591 20366
mp 760 20367 4142
spec 117 142 4142
mp 20050 20368 20369
mp 19974 4142 20370
mp 19989 20371 4142
intro 20372
mp 19992 20363 20373
intro 20374
intro 20375
mp 19989 4142 4142
intro 20377
intro 20378
mp 19996 4142 20379
intro 20380
dne 20381
mp 19989 20376 20382
intro 20383
mp 760 4142 4142
intro 20385
intro 20386
mp 19996 4142 20387
intro 20388
dne 20389
mp 760 20384 20390
intro 20391
mp 19997 20392 4142
mp 20362 4142 20393
intro 20394
gen 20395
mp 19999 20353 20396
intro 20397
dne 20398
mp 19995 4142 20399
intro 20400
= 592 591
imp 20402 89
all 20403
imp 20404 89
= 4477 19328
imp 20406 89
all 20407
imp 20408 89
+ 19333 542
= 896 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20409 20415
imp 20416 89
imp 20417 89
imp 20405 20418
imp 20419 89
spec 19993 127 4142
spec 107 313 4142
mp 20405 4142 20422
imp 2762 16854
imp 16854 2762
imp 20425 89
imp 20424 20426
= 542 1
imp 7863 20428
imp 20428 7863
imp 20430 89
imp 20429 20431
imp 20432 89
imp 1211 20433
imp 4749 20434
spec 1885 394 4142
spec 20435 1 20436
mp 4677 20437 4142
imp 20249 1211
imp 20234 20439
imp 13714 1211
imp 2466 20441
all 20442
spec 20443 127 4142
spec 20440 1 20444
mp 20042 20445 4142
mp 19341 20446 4142
mp 1211 20438 20447
mp 20424 4142 4142
intro 20449
intro 20450
mp 20427 20448 20451
intro 20452
dne 20453
mp 2762 20454 4142
refl 394
law 20456
subst 4671 394 1 20455 20457
subst 20249 1 394 20458 4142
mp 20417 20423 20459
intro 20460
mp 20420 20421 20461
intro 20462
mp 19995 4142 20463
intro 20464
mp 2763 20401 20465
intro 20466
dne 20467
mp 19995 4142 20468
intro 20469
gen 20470
mp 19953 19970 20471
intro 20472
dne 20473
mp 19951 4142 20474
intro 20475
gen 20476
mp 19909 19926 20477
intro 20478
dne 20479
intro 20480
intro 20481
gen 20482
intro 20483
intro 20484
gen 20485
mp 19753 19895 20486
mp 19693 19727 20487
intro 20488
intro 20489
intro 20490
intro 20491
intro 20492
intro 20493
gen 20494
gen 20495
gen 20496
gen 20497
gen 20498
gen 20499
gen 20500
mp 1945 19667 20501
intro 20502
mp 1208 4142 4142
intro 20504
intro 20505
mp 1210 4142 20506
intro 20507
dne 20508
spec 1207 5 20509
mp 944 20510 4142
= 51 5
spec 9195 5 9196
mp 1404 4142 15516
intro 20514
dne 20515
mp 1221 20513 20516
subst 1399 5 51 4142 6003
mp 20512 20517 20518
intro 20519
mp 1202 20511 20520
intro 20521
mp 1879 4142 20522
spec 92 5 4142
subst 1154 5 1 4142 20524
intro 20525
mp 1808 20523 20526
intro 20527
intro 20528
intro 20529
gen 20530
gen 20531
mp 1886 20503 20532
intro 20533
imp 276 1154
imp 1154 276
imp 20536 89
imp 20535 20537
= 59 161
imp 20539 89
all 20540
imp 20541 89
imp 20542 298
imp 298 20542
imp 20544 89
imp 20543 20545
imp 20546 89
imp 11938 20547
all 20548
spec 1856 5 4142
spec 20549 1 20550
spec 1854 17 20551
mp 3897 4142 4142
intro 20553
intro 20554
mp 3899 4142 20555
intro 20556
dne 20557
spec 3896 1 20558
mp 527 20559 4142
mp 1204 20560 4142
subst 527 1 127 20561 4142
mp 1645 4142 20562
intro 20563
dne 20564
intro 20565
intro 20566
gen 20567
mp 3023 20552 20568
mp 20535 4142 4142
intro 20570
intro 20571
mp 20538 20569 20572
intro 20573
dne 20574
mp 276 20575 4142
intro 20576
intro 20577
mp 1870 4142 20578
= 70 2552
spec 66 5 4142
spec 20580 1 20581
subst 17913 59 64 20582 17936
= 1620 69
imp 20584 89
all 20585
imp 20586 89
imp 11913 20587
= 1588 69
imp 20589 89
all 20590
imp 20591 89
imp 2564 20592
all 20593
spec 279 17 4142
spec 20594 1 20595
spec 20588 5 20596
mp 1868 4142 4142
mp 1154 20597 20598
subst 2602 64 59 20583 20599
mp 276 4142 20600
intro 20601
= 1620 163
imp 20603 89
all 20604
imp 20605 89
imp 1645 20606
spec 20594 5 20595
spec 20607 1 20608
mp 272 20609 4142
mp 276 4142 20610
intro 20611
mp 1868 20602 20612
intro 20613
dne 20614
intro 20615
mp 1871 20579 20616
intro 20617
intro 20618
gen 20619
gen 20620
gen 20621
mp 1878 20534 20622
intro 20623
imp 1799 298
imp 298 1799
imp 20626 89
imp 20625 20627
= 59 3373
imp 20629 89
all 20630
imp 20631 89
imp 20632 446
imp 446 20632
imp 20634 89
imp 20633 20635
imp 20636 89
imp 11938 20637
imp 20542 527
imp 527 20542
imp 20640 89
imp 20639 20641
imp 20642 89
imp 1832 20643
all 20644
spec 1844 5 4142
spec 20645 17 20646
spec 20638 1 20647
mp 1848 20648 4142
mp 20625 4142 4142
intro 20650
intro 20651
mp 20628 20649 20652
intro 20653
dne 20654
subst 944 69 1069 11923 4142
mp 1799 20655 20656
intro 20657
mp 1849 4142 20658
= 70 163
imp 20660 89
all 20661
imp 20662 89
imp 2786 20663
spec 279 1 4142
spec 278 5 20665
spec 20664 17 20666
mp 298 20667 4142
subst 944 1069 69 11924 20668
intro 20669
mp 1850 20659 20670
intro 20671
intro 20672
gen 20673
gen 20674
gen 20675
mp 1857 20624 20676
intro 20677
* 17 51
spec 53 17 4142
= 59 163
imp 20681 89
all 20682
imp 20683 89
imp 446 1471
imp 298 20685
all 20686
imp 20687 89
imp 1817 20688
imp 20689 89
imp 20690 89
imp 97 20691
imp 20692 89
= 55 127
imp 20694 89
all 20695
imp 20696 89
imp 527 1471
imp 446 20698
all 20699
imp 20700 89
imp 20697 20701
imp 20702 89
imp 20703 89
imp 1817 20704
imp 20705 89
* 142 51
= 59 20707
imp 20708 89
all 20709
imp 20710 89
imp 3247 20711
imp 20542 20712
imp 20706 20713
= 55 142
imp 20715 89
all 20716
imp 20717 89
imp 398 1471
imp 527 20719
all 20720
imp 20721 89
imp 20718 20722
imp 20723 89
imp 20724 89
imp 20697 20725
imp 20726 89
= 59 20679
imp 20728 89
all 20729
imp 20730 89
imp 1795 20731
imp 1799 20732
imp 20727 20733
all 20734
imp 1777 527
imp 398 20736
all 20737
imp 20738 89
imp 1769 20739
imp 20740 89
imp 20741 89
imp 1773 20742
imp 20743 89
imp 1791 1799
imp 1795 20745
imp 20744 20746
all 20747
all 20748
spec 1806 1 4142
spec 1805 5 20750
spec 20749 51 20751
spec 20735 17 20752
spec 20714 1 20753
spec 1828 1 4142
spec 1827 5 20755
mp 1832 20756 4142
mp 20693 20754 20757
= 2552 70
spec 20682 17 4142
= 1 163
refl 70
law 20762
subst 20761 70 2552 7009 20763
mp 20759 20760 20764
intro 20765
mp 20684 20758 20766
mp 1836 20767 4142
subst 944 20679 17 20680 20768
intro 20769
mp 1837 4142 20770
= 70 761
imp 20772 89
all 20773
imp 20774 89
imp 2806 20775
spec 278 17 20665
spec 20776 5 20777
mp 446 20778 4142
intro 20779
mp 1838 20771 20780
intro 20781
intro 20782
gen 20783
gen 20784
gen 20785
mp 1845 20678 20786
intro 20787
spec 97 5 4142
mp 1817 4142 20789
spec 97 1 4142
mp 97 4142 20791
spec 1809 1 4142
spec 1808 51 20793
mp 1203 20794 12014
intro 20795
intro 20796
gen 20797
mp 1820 20792 20798
intro 20799
mp 1823 20790 20800
intro 20801
intro 20802
gen 20803
gen 20804
mp 1829 20788 20805
intro 20806
gen 20526
gen 20808
mp 1810 20807 20809
intro 20810
= 59 5668
imp 20812 89
all 20813
imp 20814 89
= 59 2086
imp 20816 89
all 20817
imp 20818 89
* 142 549
= 59 20820
imp 20821 89
all 20822
imp 20823 89
= 59 9464
imp 20825 89
all 20826
imp 20827 89
imp 20828 298
imp 20824 20829
all 20830
imp 20831 89
imp 20819 20832
imp 20833 89
imp 20834 89
imp 20815 20835
imp 20836 89
imp 20837 89
all 20838
= 59 5660
imp 20840 89
all 20841
imp 20842 89
imp 20843 1538
all 20844
imp 20845 89
imp 298 20846
imp 20847 89
imp 20848 89
imp 20824 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
spec 1749 18094 4142
spec 20854 7000 20855
= 70 3373
imp 20857 89
all 20858
imp 20859 89
= 268 2086
imp 20861 89
all 20862
imp 20863 89
= 268 5668
imp 20865 89
all 20866
imp 20867 89
mp 20834 4142 4142
intro 20869
intro 20870
mp 20836 4142 20871
intro 20872
dne 20873
mp 20831 4142 4142
intro 20875
intro 20876
mp 20833 20874 20877
intro 20878
dne 20879
spec 20830 17 20880
= 1787 1787
spec 20866 394 4142
refl 1787
law 20884
mp 20882 20883 20885
intro 20886
mp 20868 20881 20887
= 945 945
spec 20862 142 4142
refl 945
law 20891
mp 20889 20890 20892
intro 20893
mp 20864 20888 20894
= 268 5028
imp 20896 89
all 20897
imp 20898 89
= 70 5028
imp 20900 89
all 20901
imp 20902 89
imp 1154 2602
imp 1645 20904
imp 944 2461
imp 2564 20906
all 20907
spec 1158 17 4142
spec 20908 5 20909
spec 20905 3373 20910
= 268 9464
imp 20912 89
all 20913
imp 20914 89
= 268 20820
imp 20916 89
all 20917
imp 20918 89
= 59 3365
imp 20920 89
all 20921
imp 20922 89
imp 20923 446
imp 20843 20924
= 70 9464
imp 20926 89
all 20927
imp 20928 89
all 20925
imp 20930 89
imp 20929 20931
= 70 20820
imp 20933 89
all 20934
imp 20935 89
imp 20932 89
imp 20937 89
imp 20936 20938
mp 20937 4142 4142
intro 20940
intro 20941
mp 20939 4142 20942
intro 20943
dne 20944
mp 20930 4142 4142
intro 20946
intro 20947
mp 20932 20945 20948
intro 20949
dne 20950
spec 20925 17 20951
mp 20919 20952 4142
mp 20915 20953 4142
mp 272 20911 20954
= 59 8349
imp 20956 89
all 20957
imp 20958 89
* 11356 1
= 20960 1586
imp 20961 89
all 20962
imp 20963 89
imp 944 20964
* 11947 1
= 20966 5166
imp 20967 89
all 20968
imp 20969 89
imp 944 20970
all 20971
spec 1758 127 4142
spec 20972 1 20973
spec 20965 142 20974
imp 3081 1777
imp 2998 20976
= 1588 542
imp 20978 89
all 20979
imp 20980 89
all 20977
imp 20982 89
imp 20981 20983
= 1588 549
imp 20985 89
all 20986
imp 20987 89
imp 20984 89
imp 20989 89
imp 20988 20990
mp 20989 4142 4142
intro 20992
intro 20993
mp 20991 4142 20994
intro 20995
dne 20996
mp 20982 4142 4142
intro 20998
intro 20999
mp 20984 20997 21000
intro 21001
dne 21002
spec 20977 1 21003
= 18107 20820
imp 21005 89
all 21006
imp 21007 89
imp 20964 944
imp 2718 21009
imp 20970 944
imp 15601 21011
all 21012
spec 1764 127 4142
spec 21013 1 21014
spec 21010 542 21015
mp 2560 21016 4142
= 1 761
subst 21018 268 5 4142 17771
mp 20936 4142 4142
intro 21020
intro 21021
mp 20939 4142 21022
intro 21023
dne 21024
subst 20843 5 268 21019 21025
mp 21008 21017 21026
mp 3081 21004 21027
= 18107 9464
imp 21029 89
all 21030
imp 21031 89
spec 21010 394 21015
mp 2560 21033 4142
mp 20929 4142 4142
intro 21035
intro 21036
mp 20932 20945 21037
intro 21038
dne 21039
subst 20923 5 268 21019 21040
mp 21032 21034 21041
mp 1777 21028 21042
mp 398 20975 21043
subst 20959 268 5 4142 21044
mp 20903 20955 21045
mp 20899 4142 21046
intro 21047
gen 21048
mp 1153 20895 21049
intro 21050
dne 21051
mp 20860 4142 21052
intro 21053
gen 21054
mp 20839 20856 21055
intro 21056
dne 21057
mp 1799 4142 21058
intro 21059
subst 16858 1069 0 16857 16860
spec 102 1 4142
subst 944 0 1069 21061 21062
mp 1799 4142 21063
intro 21064
mp 1340 21060 21065
intro 21066
dne 21067
intro 21068
intro 21069
intro 21070
gen 21071
gen 21072
gen 21073
gen 21074
gen 21075
mp 1807 20811 21076
intro 21077
spec 270 1 4142
imp 12491 89
all 21080
spec 213 127 4142
mp 2560 21082 4142
= 163 17
* 163 208
= 21085 235
* 161 208
= 21087 19632
= 161 127
imp 21088 21089
* 2326 208
= 21091 236
= 2326 5
imp 21092 21093
all 21094
spec 244 163 4142
spec 21095 17 21096
spec 21090 1 21097
= 16843 268
* 161 394
= 21100 1
* 751 5
* 7984 17
= 21103 1
spec 11726 17 11727
subst 21104 161 945 21105 4142
* 5 3373
= 1 21103
* 3373 5
* 5028 17
= 21110 1
* 127 18094
* 142 1787
= 21113 1
* 7000 142
* 945 1
* 17 1620
= 21116 21117
* 163 1
* 127 59
= 21119 21120
all 21121
spec 86 5 4142
spec 21122 127 21123
spec 21118 142 21124
* 163 142
= 21100 11725
refl 21126
law 21128
subst 21127 163 7000 7419 21129
= 1 21100
* 142 70
= 16843 21132
spec 18113 5 18114
spec 21133 142 21134
subst 21131 21126 21112 21135 21129
subst 21114 21126 21115 21130 21136
subst 21114 21115 21107 21125 21137
* 127 761
* 142 11356
= 21140 1620
spec 11726 5 11727
refl 21139
law 21143
subst 21141 761 18094 21142 21144
* 5028 1
* 142 1588
= 21146 21147
spec 18113 142 18114
spec 21148 5 21149
subst 21111 21139 21112 21145 21150
subst 21111 21112 21107 21138 21151
= 21103 2552
refl 21102
law 21154
subst 21153 751 3373 11728 21155
subst 21104 21109 21107 21152 21156
subst 21108 21102 21107 21157 21155
subst 21101 21115 21107 21125 21130
subst 21101 21107 21102 21158 21159
subst 21101 21102 945 21106 21160
subst 21099 142 208 4142 21161
mp 21086 21098 21162
mp 21084 4142 21163
intro 21164
gen 21165
mp 21081 21083 21166
intro 21167
dne 21168
mp 839 21079 21169
intro 21170
mp 272 4142 21171
intro 21172
gen 21173
mp 1754 4142 21174
intro 21175
dne 21176
intro 21177
intro 21178
gen 21179
gen 21180
gen 21181
mp 1765 21078 21182
intro 21183
* 751 1
= 21185 161
imp 21186 89
all 21187
imp 21188 89
spec 21187 1 4142
= 21102 1
* 127 70
* 142 163
= 21193 1620
refl 21192
law 21195
subst 21194 70 5 4142 21196
* 1 929
= 1 21193
= 21193 1
* 127 2552
* 142 7000
= 21202 1
* 1 378
* 5 751
= 21205 59
refl 21204
law 21207
subst 21206 378 929 19648 21208
* 2246 17
spec 18097 17 18099
* 268 17
* 761 127
= 21213 2246
refl 21212
law 21215
subst 21214 268 2246 18102 21216
= 1 21213
spec 18109 17 18115
subst 21218 21212 21201 21219 21216
subst 21203 21212 21210 21217 21220
subst 21203 21210 21204 21211 21221
subst 21203 21204 21198 21209 21222
subst 21194 70 2552 7009 21196
subst 21200 21201 21198 21223 21224
subst 21199 21192 21198 21225 21196
* 929 1
= 21109 1
* 17 2246
= 21112 1
* 2552 127
* 7000 1
* 5 268
= 21232 21233
spec 85 17 18098
spec 21234 127 21235
* 70 127
= 21126 7416
refl 21237
law 21239
subst 21238 70 2552 7009 21240
= 1 21126
all 18109
spec 86 17 4142
spec 21243 1 21244
spec 21121 127 21245
subst 21242 21237 21229 21246 21240
subst 21230 21237 21231 21241 21247
subst 21230 21231 21198 21236 21248
* 17 268
= 21139 268
refl 21250
law 21252
subst 21251 268 2246 18102 21253
* 3373 1
* 127 1620
= 21255 21256
spec 21243 127 21244
spec 21257 1 21258
subst 21228 21250 21229 21254 21259
subst 21228 21229 21198 21249 21260
= 21102 64
refl 1751
law 21263
subst 21262 378 929 19648 21264
subst 21191 21227 21198 21261 21265
subst 21191 21198 21192 21226 21266
subst 21191 21192 163 21197 21267
mp 1752 21190 21268
intro 21269
mp 21189 4142 21270
intro 21271
gen 21272
mp 943 4142 21273
intro 21274
dne 21275
intro 21276
gen 21277
gen 21278
gen 21279
mp 1759 21184 21280
intro 21281
= 25 17
imp 21283 89
all 21284
imp 21285 89
imp 398 1538
all 21287
imp 21288 89
imp 298 21289
imp 21290 89
imp 21291 89
imp 527 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 19720 21297
imp 15583 1744
all 21299
spec 1747 5 4142
spec 21300 5 21301
spec 21298 1 21302
spec 107 5 4142
mp 21286 21303 21304
gen 21305
gen 21306
mp 1750 21282 21307
intro 21308
= 25 313
imp 21310 89
all 21311
imp 21312 89
imp 21313 1744
all 21314
all 21315
imp 1747 21316
all 21317
= 25 0
imp 21319 89
all 21320
imp 21321 89
imp 21322 1744
all 21323
all 21324
ind 1747
imp 446 1482
all 21327
imp 21328 89
imp 92 21329
imp 21330 89
imp 21331 89
imp 298 21332
imp 21333 89
spec 1742 1 4142
imp 446 446
imp 298 21336
all 21337
imp 21338 89
imp 1427 21339
imp 21340 89
imp 21341 89
imp 944 21342
imp 21343 89
spec 1480 5 4142
mp 21322 21345 4142
subst 1399 5 0 21346 6003
spec 1490 1 4142
subst 21344 0 5 21347 21348
mp 21334 21335 21349
intro 21350
intro 21351
gen 21352
gen 21353
mp 21325 21326 21354
imp 780 1205
= 1503 17
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
imp 453 21361
imp 21362 89
imp 523 21363
imp 21364 89
imp 21356 21365
imp 21366 89
imp 21367 89
all 21368
spec 1536 1 4142
spec 1535 5 21370
imp 1735 89
all 21372
imp 21373 89
imp 1671 89
all 21375
= 25 394
imp 21377 89
all 21378
imp 21379 89
imp 21380 1744
= 25 542
imp 21382 89
all 21383
imp 21384 89
imp 21385 1744
all 21386
spec 21387 1 4142
spec 21381 17 21388
spec 282 1 4142
spec 281 127 21390
= 128 591
imp 21392 89
all 21393
imp 21394 89
imp 665 201
imp 1097 21396
spec 7926 17 7927
spec 21397 313 21398
mp 21364 4142 4142
intro 21400
intro 21401
mp 21366 4142 21402
intro 21403
dne 21404
imp 6021 89
imp 6023 259
imp 112 21407
spec 225 0 4142
spec 21408 17 21409
mp 14841 21410 14863
subst 206 0 17 4142 16397
mp 780 4142 21412
intro 21413
mp 21406 21411 21414
mp 523 21405 21415
mp 453 4142 4142
intro 21417
intro 21418
mp 21362 21416 21419
intro 21420
dne 21421
mp 453 21399 21422
mp 21395 21423 4142
mp 19930 21391 21424
mp 393 21389 21425
imp 1777 1655
all 21427
imp 21428 89
imp 527 21429
imp 21430 89
imp 21431 89
imp 398 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
spec 21435 1 4142
= 17 127
imp 2675 21439
+ 1588 127
= 21441 142
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
imp 750 21446
imp 21447 89
imp 4019 21448
imp 21449 89
imp 21440 21450
imp 21451 89
imp 1777 298
imp 527 21453
all 21454
imp 21455 89
imp 398 21456
imp 21457 89
imp 21458 89
imp 446 21459
imp 21460 89
imp 21461 21434
imp 21452 21462
= 5 142
imp 15600 21464
= 246 542
imp 21466 89
all 21467
imp 21468 89
+ 2719 17
= 21470 394
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
imp 713 21475
imp 21476 89
imp 21469 21477
imp 21478 89
imp 21465 21479
imp 21480 89
imp 3081 298
imp 446 21482
all 21483
imp 21484 89
imp 1777 21485
imp 21486 89
imp 21487 89
imp 298 21488
imp 21489 89
imp 3081 21453
all 21491
imp 21492 89
imp 398 21493
imp 21494 89
imp 21495 89
imp 1777 21496
imp 21497 89
imp 21490 21498
imp 21481 21499
all 21500
imp 15665 1714
= 246 549
imp 21503 89
all 21504
imp 21505 89
+ 4750 17
= 21507 127
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 2199 21512
imp 21513 89
imp 21506 21514
imp 21515 89
imp 21502 21516
imp 21517 89
imp 2998 298
imp 446 21519
all 21520
imp 21521 89
imp 3081 21522
imp 21523 89
imp 21524 89
imp 298 21525
imp 21526 89
imp 2998 1547
all 21528
imp 21529 89
imp 446 21530
imp 21531 89
imp 21532 89
imp 3081 21533
imp 21534 89
imp 21527 21535
imp 21518 21536
all 21537
all 21538
spec 1740 127 4142
spec 21539 17 21540
spec 21501 5 21541
spec 21463 1 21542
mp 1727 21543 4142
mp 1671 21544 4142
mp 1735 21438 21545
intro 21546
mp 21437 4142 21547
intro 21548
gen 21549
mp 21376 21426 21550
intro 21551
dne 21552
mp 21374 4142 21553
intro 21554
gen 21555
mp 21369 21371 21556
intro 21557
dne 21558
mp 1744 4142 21559
intro 21560
subst 21344 0 5 16855 21348
mp 21334 21335 21562
intro 21563
mp 1744 4142 21564
intro 21565
mp 1340 21561 21566
intro 21567
dne 21568
intro 21569
gen 21570
gen 21571
intro 21572
gen 21573
mp 21318 21355 21574
mp 1748 21309 21575
intro 21576
imp 398 21453
all 21578
imp 21579 89
imp 398 21580
imp 21581 89
imp 21582 89
imp 527 21583
imp 21584 89
imp 21585 21434
imp 1777 1538
all 21587
imp 21588 89
imp 298 21589
imp 21590 89
imp 21591 89
imp 398 21592
imp 21593 89
imp 446 21453
all 21595
imp 21596 89
imp 398 21597
imp 21598 89
imp 21599 89
imp 298 21600
imp 21601 89
imp 21594 21602
all 21603
spec 1558 17 4142
spec 21604 127 21605
spec 21586 1 21606
+ 142 1588
= 1597 21608
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
+ 142 5166
+ 394 2719
= 21616 21617
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21461 21585
imp 21624 21625
+ 394 5197
+ 127 4750
= 21627 21628
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 398 21482
all 21636
imp 21637 89
imp 1777 21638
imp 21639 89
imp 21640 89
imp 527 21641
imp 21642 89
imp 21643 21490
imp 21635 21644
all 21645
* 720 5
+ 142 21647
+ 127 4844
= 21648 21649
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 527 21519
all 21657
imp 21658 89
imp 3081 21659
imp 21660 89
imp 21661 89
imp 446 21662
imp 21663 89
imp 21664 21527
imp 21656 21665
all 21666
all 21667
spec 1676 127 4142
spec 21668 5 21669
spec 21646 17 21670
spec 21626 1 21671
imp 2675 1501
+ 1588 5
= 21674 142
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
imp 760 21679
imp 21680 89
imp 4019 21681
imp 21682 89
imp 21673 21683
imp 21684 89
+ 17 5166
= 21686 21617
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21685 21693
imp 781 3894
= 1521 394
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 409 21700
imp 21701 89
imp 255 21702
imp 21703 89
imp 21695 21704
imp 21705 89
+ 542 268
= 1574 21707
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
imp 21706 21714
all 21715
spec 1711 17 4142
spec 21716 127 21717
spec 21694 5 21718
mp 1727 21719 4142
mp 21615 21672 21720
mp 1671 21721 4142
mp 1663 21607 21722
intro 21723
intro 21724
gen 21725
gen 21726
gen 21727
gen 21728
mp 1741 21577 21729
intro 21730
imp 811 89
all 21732
= 818 394
imp 21734 89
imp 453 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 255 21740
imp 21741 89
imp 1678 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
spec 1686 17 4142
spec 21747 5 21748
+ 394 1620
= 1619 21750
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
spec 21755 1 4142
+ 5 70
+ 127 5961
= 21759 21760
spec 1703 0 4142
= 1574 1
+ 163 17
= 21764 1
* 127 0
+ 142 21766
= 1 21767
= 21767 1
add0 127
law 21770
= 21767 143
mul0 17
law 21773
refl 21760
law 21775
subst 21772 5961 0 21774 21776
subst 21769 10488 127 21771 21777
subst 21768 21760 127 21778 21776
= 5 127
imp 780 21780
+ 268 17
= 21782 142
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 2029 21787
imp 21788 89
imp 523 21789
imp 21790 89
imp 21781 21791
imp 21792 89
imp 1713 781
= 162 394
imp 21795 89
imp 760 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 389 21801
imp 21802 89
imp 21794 21803
imp 21804 89
imp 1713 3894
+ 1620 5
= 21807 394
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
imp 786 21812
imp 21813 89
imp 389 21814
imp 21815 89
imp 21806 21816
imp 21817 89
imp 21818 801
imp 21805 21819
+ 11356 1
= 21821 542
imp 21822 89
imp 6588 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 4019 21828
imp 21829 89
imp 2737 21830
imp 21831 89
imp 2675 4664
= 21674 542
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 760 21838
imp 21839 89
imp 4019 21840
imp 21841 89
imp 21833 21842
imp 21843 89
imp 21844 763
imp 21832 21845
all 21846
= 787 549
imp 21848 89
imp 786 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
imp 523 21854
imp 21855 89
imp 782 21856
imp 21857 89
imp 780 4671
= 1503 549
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
imp 453 21864
imp 21865 89
imp 523 21866
imp 21867 89
imp 21859 21868
imp 21869 89
= 818 542
imp 21870 21871
imp 21858 21872
all 21873
all 21874
spec 1699 127 4142
spec 21875 17 21876
spec 21847 1 21877
spec 21820 5 21878
mp 811 21879 4142
mp 21793 21880 4142
subst 21765 127 21760 21779 21881
+ 2552 5
= 1 21764
= 21764 42
refl 1521
law 21886
subst 21885 70 2552 7009 21887
subst 21884 1521 21883 21888 21887
+ 5 2552
spec 4945 2552 4946
= 1574 25
refl 21759
law 21893
subst 21892 70 2552 7009 21894
subst 21763 21890 21883 21891 21895
subst 21763 21883 1521 21889 21896
subst 21763 1521 21760 21882 21897
mp 21761 21762 21898
intro 21899
mp 1705 21758 21900
intro 21901
mp 21757 4142 21902
intro 21903
gen 21904
mp 21733 21749 21905
intro 21906
dne 21907
intro 21908
gen 21909
gen 21910
gen 21911
mp 1712 21731 21912
intro 21913
+ 751 1
= 21915 394
imp 21916 89
imp 760 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 389 21922
imp 21923 89
imp 2524 21924
imp 21925 89
imp 21818 791
imp 21926 21927
imp 389 21928
imp 21844 766
imp 21832 21930
imp 4019 21931
all 21932
imp 21871 89
imp 453 21934
imp 21935 89
imp 21870 21936
imp 21858 21937
imp 523 21938
all 21939
all 21940
spec 1693 127 4142
spec 21941 17 21942
spec 21933 5 21943
spec 21929 1 21944
mp 523 21945 21415
mp 798 21946 4142
mp 1514 21947 4142
mp 819 4142 4142
intro 21949
intro 21950
mp 821 21948 21951
intro 21952
dne 21953
mp 819 4142 21954
intro 21955
= 475 1
mp 1502 4142 4142
intro 21958
intro 21959
mp 1513 4142 21960
intro 21961
dne 21962
mp 780 21963 4142
= 475 13
= 378 2552
subst 21966 17 0 4142 11897
subst 15416 9984 0 9987 21967
refl 818
law 21969
subst 21965 69 0 21968 21970
subst 21957 2 1 6005 21971
subst 21957 1 127 21964 21972
mp 819 4142 21973
intro 21974
mp 1760 21956 21975
intro 21976
dne 21977
intro 21978
intro 21979
gen 21980
gen 21981
gen 21982
gen 21983
mp 1700 21914 21984
intro 21985
mp 795 4142 4142
intro 21987
intro 21988
mp 797 4142 21989
intro 21990
dne 21991
mp 523 21992 4142
= 475 142
imp 21994 89
imp 1097 21995
imp 21996 89
= 1716 394
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 1097 22002
imp 22003 89
imp 750 21999
imp 22005 89
+ 7984 1
= 22007 542
imp 22008 89
imp 6588 22009
imp 22010 89
imp 1714 89
imp 4530 22012
+ 751 5
= 22014 394
imp 22015 89
imp 541 22016
imp 22017 89
+ 7984 17
= 22019 542
imp 22020 89
imp 895 22021
imp 22022 89
+ 1586 1
= 22024 542
imp 22025 89
imp 6588 22026
imp 22027 89
imp 19637 769
imp 22029 89
imp 22028 22030
imp 22023 22031
+ 3415 127
= 22033 549
imp 22034 89
imp 20042 22035
imp 22036 89
+ 5166 1
= 22038 549
imp 22039 89
imp 6699 22040
imp 22041 89
= 394 5
imp 4530 89
imp 22043 22044
imp 22045 89
imp 22042 22046
imp 22037 22047
all 22048
+ 3987 17
= 22050 720
imp 22051 89
imp 12716 22052
imp 22053 89
= 7 720
imp 22055 89
all 22056
imp 22057 89
+ 5197 1
= 22059 720
imp 22060 89
imp 22058 22061
imp 22062 89
= 542 5
imp 22064 769
imp 22065 89
imp 22063 22066
imp 22054 22067
all 22068
all 22069
+ 11808 17
= 22071 896
imp 22072 89
imp 13600 22073
imp 22074 89
= 7 896
imp 22076 89
all 22077
imp 22078 89
+ 21647 1
= 22080 896
imp 22081 89
imp 22079 22082
imp 22083 89
imp 22084 771
imp 22075 22085
all 22086
all 22087
all 22088
= 752 903
imp 22090 89
imp 750 22091
imp 22092 89
= 762 903
imp 22094 89
imp 760 22095
imp 22096 89
imp 22097 771
imp 22093 22098
all 22099
all 22100
all 22101
all 22102
spec 778 394 4142
spec 22103 142 22104
spec 22089 127 22105
spec 22070 5 22106
spec 22049 1 22107
spec 22032 17 22108
mp 22018 22109 4142
mp 22006 22110 4142
mp 1714 4142 4142
intro 22112
intro 22113
mp 22013 22111 22114
intro 22115
dne 22116
subst 22011 5 17 22117 4142
intro 22118
mp 750 4142 4142
mp 21998 22120 4142
intro 22121
mp 22006 22119 22122
mp 756 4142 22123
intro 22124
gen 22125
mp 22000 4142 22126
intro 22127
dne 22128
intro 22129
mp 22001 4142 4142
intro 22131
intro 22132
mp 22003 4142 22133
intro 22134
dne 22135
mp 22001 22130 22136
intro 22137
mp 1097 4142 4142
intro 22139
intro 22140
mp 22003 4142 22141
intro 22142
dne 22143
mp 1097 22138 22144
intro 22145
imp 1713 21464
imp 389 22004
imp 22148 89
imp 22147 22149
mp 22148 4142 4142
intro 22151
intro 22152
mp 22150 4142 22153
intro 22154
dne 22155
mp 389 22156 4142
mp 22004 22146 22157
intro 22158
mp 788 4142 4142
intro 22160
intro 22161
mp 790 4142 22162
intro 22163
dne 22164
mp 788 22159 22165
intro 22166
mp 786 4142 4142
intro 22168
intro 22169
mp 790 4142 22170
intro 22171
dne 22172
mp 786 22167 22173
intro 22174
mp 791 22175 4142
mp 21997 4142 22176
intro 22177
gen 22178
mp 793 21993 22179
intro 22180
dne 22181
intro 22182
intro 22183
intro 22184
gen 22185
gen 22186
gen 22187
gen 22188
mp 1694 21986 22189
intro 22190
= 818 142
imp 22192 89
imp 453 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 259 22201
spec 1499 5 4142
spec 22202 1 22203
spec 21408 1 21409
spec 112 1 4142
mp 112 22205 22206
subst 206 0 1 4142 16397
mp 206 4142 22208
intro 22209
mp 6023 22207 22210
mp 259 22204 22211
imp 21733 89
imp 766 89
all 22214
imp 22215 89
imp 389 22216
imp 22217 89
imp 15430 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
spec 22221 5 4142
imp 791 21926
imp 766 21832
all 22226
imp 21936 21858
all 22228
all 22229
spec 826 127 4142
spec 22230 17 22231
spec 22227 5 22232
spec 22225 1 22233
mp 822 22234 4142
mp 798 22224 22235
intro 22236
mp 22223 4142 22237
intro 22238
gen 22239
mp 1493 4142 22240
intro 22241
dne 22242
mp 22213 4142 22243
intro 22244
gen 22245
mp 1496 22212 22246
intro 22247
dne 22248
mp 1685 4142 22249
intro 22250
imp 206 2638
+ 5960 1
= 22253 17
imp 22254 89
imp 409 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 259 22260
imp 22261 89
imp 22252 22262
imp 22263 89
spec 1683 0 4142
intro 16397
mp 22252 4142 22266
spec 6024 1 6025
mp 259 22268 4142
subst 1205 1 0 4142 12219
mp 6022 22269 22270
intro 22271
dne 22272
intro 22273
mp 22261 22267 22274
intro 22275
mp 22264 22265 22276
intro 22277
mp 1685 4142 22278
intro 22279
mp 207 22251 22280
intro 22281
dne 22282
gen 22283
gen 22284
mp 1687 22191 22285
intro 22286
+ 127 69
+ 0 70
= 22288 22289
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
spec 1584 1 4142
spec 1583 5 22297
+ 142 69
= 22299 22289
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
all 22304
imp 22305 89
+ 142 70
= 22288 22307
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
+ 142 163
+ 394 268
= 22315 22316
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
+ 394 163
+ 17 268
= 22324 22325
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
= 22315 22325
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22332 22339
imp 22323 22340
+ 394 761
= 22342 1630
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
= 22342 1621
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 1628 22356
imp 22349 22357
all 22358
spec 1617 1 4142
spec 1616 5 22360
spec 22359 17 22361
spec 22341 0 22362
+ 127 70
= 22299 22364
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
= 1574 22316
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22332 22378
spec 1640 1 4142
spec 1639 17 22380
spec 22379 5 22381
+ 394 5166
+ 17 2719
= 22383 22384
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 22332
imp 12026 22392
= 268 542
imp 22394 89
all 22395
imp 22396 89
+ 127 5197
+ 17 4750
= 22398 22399
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
imp 22406 1628
imp 22397 22407
all 22408
spec 1650 1 4142
spec 1649 127 22410
spec 22409 17 22411
spec 22393 5 22412
mp 1660 4142 4142
intro 22414
intro 22415
mp 1662 4142 22416
intro 22417
dne 22418
mp 527 4142 4142
intro 22420
intro 22421
mp 1659 22419 22422
intro 22423
dne 22424
mp 527 22413 22425
mp 1596 22426 4142
mp 22371 22382 22427
mp 22314 22363 22428
spec 1653 1 4142
spec 1652 17 22430
mp 1662 4142 15466
intro 22432
dne 22433
mp 446 22431 22434
mp 22306 22429 22435
mp 22296 22298 22436
mp 298 4142 22437
mp 527 4142 22425
imp 1777 446
imp 398 22440
all 22441
imp 22442 89
imp 12026 22443
imp 22444 89
imp 22445 89
imp 2806 22446
mp 22445 4142 4142
intro 22448
intro 22449
mp 22447 4142 22450
intro 22451
dne 22452
mp 22442 4142 4142
intro 22454
intro 22455
mp 22444 22453 22456
intro 22457
dne 22458
spec 22441 1 22459
+ 394 69
= 22461 22289
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
spec 1583 127 22297
= 22461 22307
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
+ 542 163
= 22477 22316
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
= 22477 22325
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22332 22491
imp 22484 22492
+ 549 761
= 22494 1630
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
= 22494 1621
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
all 22506
imp 22507 89
imp 1628 22508
imp 22501 22509
all 22510
spec 1616 127 22360
spec 22511 17 22512
spec 22493 0 22513
+ 394 70
= 22299 22515
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
spec 22379 127 22381
= 21627 22399
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 22332
imp 15389 22531
= 268 549
imp 22533 89
all 22534
imp 22535 89
+ 127 21647
+ 17 4844
= 22537 22538
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 1628
imp 22536 22546
all 22547
spec 1649 142 22410
spec 22548 17 22549
spec 22532 127 22550
mp 398 22551 4142
+ 142 2719
= 22383 22553
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
+ 542 5197
= 22561 22399
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
+ 17 5197
+ 542 4750
= 22569 22570
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22568 22577
+ 17 21647
= 22579 21649
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22545 22586
all 22587
spec 1640 142 4142
spec 22588 127 22589
spec 22578 17 22590
mp 22560 22591 4142
mp 21624 22552 22592
mp 22522 22523 22593
mp 22476 22514 22594
mp 446 22431 4142
mp 22306 22595 22596
mp 22468 22469 22597
mp 527 22460 22598
mp 398 22599 4142
intro 22600
intro 22601
gen 22602
mp 1665 22439 22603
intro 22604
mp 1668 22438 22605
intro 22606
intro 22607
intro 22608
gen 22609
gen 22610
gen 22611
gen 22612
mp 1677 22287 22613
intro 22614
+ 0 1620
= 1619 22616
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
+ 17 21766
= 22624 1575
imp 22625 89
all 22626
imp 22627 89
spec 22621 0 4142
+ 5 5961
= 22630 22289
spec 22626 1 4142
= 22624 1
= 163 1
+ 0 163
= 1 22635
= 22635 1
+ 0 2552
spec 3 2552 4142
= 22635 2
refl 22289
law 22641
subst 22640 70 2552 7009 22642
subst 22637 22638 2552 22639 22643
subst 22636 22289 2552 22644 22642
subst 22634 2552 22289 22645 7009
subst 20761 70 5 4142 20763
subst 768 70 22289 22646 22647
= 22624 25
refl 22630
law 22650
subst 22649 5961 0 21774 22651
subst 22633 4951 5 4957 22652
subst 22633 5 22289 22648 22653
mp 22631 22632 22654
intro 22655
mp 22628 22629 22656
intro 22657
mp 22623 4142 22658
intro 22659
gen 22660
mp 943 4142 22661
intro 22662
dne 22663
intro 22664
gen 22665
gen 22666
mp 1654 22615 22667
intro 22668
+ 127 2719
= 21616 22670
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
+ 142 4750
= 21627 22678
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
+ 542 21647
+ 394 4844
= 22686 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
* 549 378
+ 394 22695
= 22696 22678
imp 22697 89
all 22698
imp 22699 89
spec 22692 69 4142
* 542 69
+ 142 22702
* 542 70
+ 127 22704
= 22703 22705
spec 22698 70 4142
= 22696 1
* 11947 5
+ 142 22709
* 17570 17
+ 394 22711
= 22712 1
+ 394 11947
= 22714 1
= 21616 1
+ 127 20966
* 17570 5
+ 142 22718
= 22719 1
* 1 18499
+ 22721 127
* 549 163
+ 142 22723
= 1 22724
= 22724 1
+ 127 22721
spec 11111 22721 11112
= 22724 143
= 22723 1
* 542 2552
* 549 7000
= 22732 1
* 1 11947
* 5 17570
= 22735 59
spec 8354 17 8355
refl 22734
law 22738
subst 22736 11947 18499 22737 22739
* 17990 17
* 2047 1
* 5 4750
= 22742 22743
spec 85 542 18098
spec 22744 17 22745
* 2719 17
* 5197 127
= 22748 2246
spec 8354 1 8355
refl 22747
law 22751
subst 22749 2719 17990 22750 22752
= 1 22748
* 5197 1
* 549 59
= 22755 22756
* 21647 1
* 720 59
= 22758 22759
all 22760
spec 86 542 4142
spec 22761 1 22762
spec 22757 17 22763
subst 22754 22747 22731 22764 22752
subst 22733 22747 22741 22753 22765
subst 22733 22741 22734 22746 22766
subst 22733 22734 22721 22740 22767
= 22723 4750
refl 22704
law 22770
subst 22769 70 2552 7009 22771
subst 22730 22731 22721 22768 22772
refl 22705
law 22774
subst 22729 22704 22721 22773 22775
subst 22726 22727 22722 22728 22776
subst 22725 22705 22722 22777 22775
= 22719 143
= 22718 1
* 18499 1
* 5705 5
= 22782 1
* 17 17990
* 127 2047
= 22785 1
* 2552 542
spec 21234 542 21235
* 70 542
* 163 549
= 22790 8353
refl 22789
law 22792
subst 22791 70 2552 7009 22793
= 1 22790
spec 21121 542 21245
subst 22795 22789 22784 22796 22793
subst 22786 22789 22787 22794 22797
subst 22786 22787 22721 22788 22798
* 17 2719
* 127 5197
= 22801 268
refl 22800
law 22803
subst 22802 2719 17990 22750 22804
* 5705 1
* 127 4750
= 22806 22807
spec 21243 542 21244
spec 22808 1 22809
subst 22783 22800 22784 22805 22810
subst 22783 22784 22721 22799 22811
= 22718 64
refl 20966
law 22814
subst 22813 11947 18499 22737 22815
subst 22780 22781 22721 22812 22816
refl 22717
law 22818
subst 22779 20966 22721 22817 22819
subst 22720 22727 22722 22728 22820
subst 22720 22722 22705 22778 22821
+ 142 64
= 21616 22823
= 1 17570
refl 11947
law 22826
subst 22825 11947 394 4142 22827
refl 1589
law 22829
subst 22824 394 11947 22828 22830
subst 22716 22717 22705 22822 22831
subst 22715 1589 22705 22832 4142
+ 394 2552
= 22712 22834
refl 22710
law 22836
subst 22835 11947 394 4142 22837
subst 22713 1587 22705 22833 22838
* 5 18499
+ 22840 142
= 1 22712
+ 142 22840
spec 10814 22840 10815
= 22712 2518
= 22711 1
* 18499 5
* 5705 17
= 22848 1
* 17 2126
* 127 16821
= 22851 1
* 1069 542
= 21227 21250
spec 21122 17 21123
spec 22854 542 22855
* 69 542
* 378 549
= 22858 8353
refl 22857
law 22860
subst 22859 69 1069 11923 22861
= 1 22858
= 1751 21192
spec 21243 5 21244
spec 22864 542 22865
subst 22863 22857 22850 22866 22861
subst 22852 22857 22853 22862 22867
subst 22852 22853 22840 22856 22868
* 17 5166
* 549 17
* 127 22871
= 22872 268
spec 8354 5 8355
refl 22870
law 22875
subst 22873 5166 2126 22874 22876
spec 22808 5 22809
subst 22849 22870 22850 22877 22878
subst 22849 22850 22840 22869 22879
= 22711 2552
refl 22709
law 22882
subst 22881 11947 18499 22737 22883
subst 22846 22847 22840 22880 22884
subst 22845 22709 22840 22885 22837
subst 22713 22843 22841 22844 22886
subst 22842 22710 22841 22887 22837
= 22696 2518
= 22695 1
* 542 1069
* 549 929
= 22892 1
* 5 11947
* 17 17570
= 22895 70
refl 22894
law 22897
subst 22896 11947 18499 22737 22898
* 2126 17
* 17 4750
= 16822 22901
spec 21122 542 21123
spec 22902 17 22903
* 5166 17
* 22871 127
= 22906 2246
refl 22905
law 22908
subst 22907 5166 2126 22874 22909
= 1 22906
* 22871 1
* 549 70
= 22912 22913
spec 22761 5 22762
spec 22914 17 22915
subst 22911 22905 22891 22916 22909
subst 22893 22905 22900 22910 22917
subst 22893 22900 22894 22904 22918
subst 22893 22894 22840 22899 22919
= 22695 4750
refl 22702
law 22922
subst 22921 69 1069 11923 22923
subst 22890 22891 22840 22920 22924
refl 22703
law 22926
subst 22889 22702 22840 22925 22927
subst 22708 22843 22841 22844 22928
subst 22708 22841 22710 22888 22929
subst 22708 22710 22705 22839 22930
mp 22706 22707 22931
intro 22932
mp 22700 22701 22933
intro 22934
mp 22694 4142 22935
intro 22936
gen 22937
mp 1592 4142 22938
intro 22939
dne 22940
mp 22685 4142 22941
intro 22942
gen 22943
mp 1595 4142 22944
intro 22945
dne 22946
mp 22677 4142 22947
intro 22948
gen 22949
mp 1644 4142 22950
intro 22951
dne 22952
intro 22953
intro 22954
gen 22955
gen 22956
gen 22957
gen 22958
mp 1651 22669 22959
intro 22960
spec 21622 1 4142
= 1621 1619
spec 21610 5 4142
+ 142 11356
= 1 22965
refl 1619
law 22967
subst 22966 1619 1621 4142 22968
mp 22963 22964 22969
intro 22970
mp 21612 22962 22971
intro 22972
mp 21624 4142 22973
intro 22974
gen 22975
mp 1624 4142 22976
intro 22977
dne 22978
mp 21615 4142 22979
intro 22980
gen 22981
mp 1627 4142 22982
intro 22983
dne 22984
intro 22985
gen 22986
gen 22987
gen 22988
mp 1641 22961 22989
intro 22990
= 22383 22670
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
= 22561 22678
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
+ 549 21647
= 23006 22687
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
* 896 5
+ 720 23014
+ 542 9225
= 23015 23016
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
* 720 148
+ 549 23024
= 23025 22687
imp 23026 89
all 23027
imp 23028 89
spec 23021 150 4142
* 549 150
+ 542 23031
* 549 25
+ 142 23033
= 23032 23034
spec 23027 25 4142
= 23025 1
+ 542 17570
+ 23038 5197
* 720 142
+ 549 23040
* 720 17
+ 23041 23042
= 23043 1
+ 394 22871
+ 23045 5197
+ 542 11808
+ 23047 23042
= 23048 1
+ 21627 22871
+ 542 23042
+ 23051 11808
= 23052 1
+ 22678 22871
+ 394 21647
+ 23055 11808
= 23056 1
+ 16821 142
+ 8353 23058
* 720 150
+ 394 23060
= 1 23061
= 23061 1
+ 8353 16821
+ 142 23064
+ 2200 16835
+ 394 23066
= 23067 1
+ 142 16821
+ 8353 23069
+ 394 16835
+ 2200 23071
+ 2200 1
= 23072 23073
spec 10814 16821 10815
refl 23070
law 23076
subst 23074 23069 23058 23075 23077
+ 394 23073
+ 2200 2518
= 23079 23080
spec 10826 8353 10827
spec 23081 16821 23082
subst 23068 23070 23059 23078 23083
= 23061 2518
= 23060 1
* 549 42
* 720 5063
= 23088 1
+ 4750 22871
+ 21647 11808
= 23091 1
+ 8353 22871
+ 2200 11808
= 23094 23073
= 4844 19135
spec 66 549 4142
spec 23096 17 23097
refl 23093
law 23099
subst 23095 22871 16821 23098 23100
+ 1 11808
= 23091 23102
spec 23096 1 23097
refl 23090
law 23105
subst 23103 4750 8353 23104 23106
subst 23092 23093 23064 23101 23107
* 720 8
+ 21647 4844
= 23109 23110
* 896 8
+ 23014 9225
= 23112 23113
all 23114
spec 74 549 4142
spec 23115 1 23116
spec 23111 17 23117
subst 23089 23090 23064 23108 23118
= 23060 4844
spec 5081 1 5082
refl 23033
law 23122
subst 23120 25 42 23121 23123
subst 23086 23087 23064 23119 23124
refl 23034
law 23126
subst 23085 23033 23064 23125 23127
subst 23063 23065 23059 23084 23128
subst 23062 23034 23059 23129 23127
+ 8353 142
+ 23131 16821
+ 2200 394
+ 23133 16835
= 23134 1
+ 23133 1
= 23136 23080
* 17 896
+ 23138 5
+ 23139 1
+ 23138 8
= 23140 23141
all 23142
spec 23 8353 4142
spec 23143 142 23144
spec 23137 16821 23145
subst 23135 23070 23059 23078 23146
+ 23131 22871
+ 23133 11808
= 23149 23136
refl 23148
law 23151
subst 23150 22871 16821 23098 23152
= 23056 23102
= 23055 1
+ 142 8353
spec 10814 8353 10815
= 23055 2518
refl 22678
law 23159
subst 23158 4750 8353 23104 23160
subst 23155 23156 23131 23157 23161
refl 23054
law 23163
subst 23154 22678 23131 23162 23164
subst 23057 23148 23132 23153 23165
subst 23057 23132 23059 23147 23166
subst 23057 23059 23034 23130 23167
= 23052 23102
refl 23050
law 23170
subst 23169 21627 22678 4142 23171
subst 23053 23054 23034 23168 23172
+ 16821 394
+ 2047 23174
= 1 23052
+ 2047 394
+ 23177 16821
* 17 720
+ 23179 542
+ 23180 16835
= 23181 1
+ 394 16821
+ 2047 23183
+ 542 16835
+ 23179 23185
+ 23179 1
= 23186 23187
+ 1 542
= 2669 23189
spec 15 394 4142
spec 23190 16821 23191
refl 23184
law 23193
subst 23188 23183 23174 23192 23194
+ 23180 1
+ 23179 2669
= 23196 23197
+ 18198 5
+ 23199 1
+ 18198 8
= 23200 23201
all 23202
spec 23 2047 4142
spec 23203 394 23204
spec 23198 16821 23205
subst 23182 23184 23175 23195 23206
+ 23177 22871
+ 23180 11808
= 23209 23196
refl 23208
law 23211
subst 23210 22871 16821 23098 23212
= 23051 1
+ 394 2047
spec 23190 2047 23191
= 23051 2669
spec 23096 5 23097
refl 21627
law 23219
subst 23217 5197 2047 23218 23220
subst 23214 23215 23177 23216 23221
subst 23169 21627 23177 23222 23171
subst 23053 23208 23178 23213 23223
subst 23053 23178 23175 23207 23224
subst 23176 23050 23175 23225 23171
+ 23174 2047
+ 16835 542
+ 23228 23179
= 23229 1
+ 16821 23177
+ 16835 23187
+ 16835 1
+ 23179 23233
= 23232 23234
+ 16884 8
+ 16884 1
+ 5 23237
= 23236 23238
all 23239
spec 34 16821 4142
spec 23240 2047 23241
spec 23235 394 23242
+ 16821 23215
+ 542 23179
+ 16835 23245
= 23246 23233
refl 23244
law 23248
subst 23247 23215 23177 23216 23249
+ 23228 1
+ 16835 2669
= 23251 23252
+ 16884 5
+ 23254 1
= 23255 23236
all 23256
spec 23 16821 4142
spec 23257 394 23258
spec 23253 2047 23259
subst 23230 23244 23231 23250 23260
subst 23230 23231 23175 23243 23261
+ 23174 5197
+ 23228 23042
= 23264 23251
refl 23263
law 23266
subst 23265 5197 2047 23218 23267
+ 1 23042
= 23048 23269
= 23047 1
= 23047 2669
refl 23045
law 23273
subst 23272 22871 16821 23098 23274
subst 23271 23183 23174 23192 23275
refl 23046
law 23277
subst 23270 23045 23174 23276 23278
subst 23049 23263 23227 23268 23279
subst 23049 23227 23175 23262 23280
subst 23049 23175 23050 23226 23281
subst 23049 23050 23034 23173 23282
= 23043 23269
refl 23039
law 23285
subst 23284 23038 23045 4142 23286
subst 23044 23046 23034 23283 23287
+ 5705 542
+ 2047 23289
= 1 23043
+ 23289 2047
* 142 720
+ 23293 549
+ 23294 23179
= 23295 1
+ 2047 542
+ 5705 23297
+ 23293 23187
+ 23293 1
+ 23179 23300
= 23299 23301
+ 5697 8
+ 5697 1
+ 5 23304
= 23303 23305
all 23306
spec 34 5705 4142
spec 23307 2047 23308
spec 23302 542 23309
+ 542 2047
+ 5705 23311
+ 549 23179
+ 23293 23313
= 23314 23300
+ 1 549
= 12708 23316
spec 15 542 4142
spec 23317 2047 23318
refl 23312
law 23320
subst 23315 23311 23297 23319 23321
+ 23294 1
+ 23293 12708
= 23323 23324
+ 5697 5
+ 23326 1
= 23327 23303
all 23328
spec 23 5705 4142
spec 23329 542 23330
spec 23325 2047 23331
subst 23296 23312 23298 23322 23332
subst 23296 23298 23290 23310 23333
+ 23289 5197
+ 23294 23042
= 23336 23323
refl 23335
law 23338
subst 23337 5197 2047 23218 23339
= 23041 1
+ 542 5705
spec 23317 5705 23318
= 23041 12708
spec 23096 127 23097
refl 23038
law 23346
subst 23344 17570 5705 23345 23347
subst 23341 23342 23289 23343 23348
subst 23284 23038 23289 23349 23286
subst 23044 23335 23292 23340 23350
subst 23044 23292 23290 23334 23351
subst 23291 23039 23290 23352 23286
+ 2047 5705
+ 542 23354
+ 23179 23293
+ 549 23356
= 23357 1
+ 2047 23342
+ 549 23293
+ 23179 23360
= 23361 23187
refl 23359
law 23363
subst 23362 23342 23289 23343 23364
+ 549 23187
+ 23179 12708
= 23366 23367
+ 720 8
+ 5 12717
= 23369 23370
all 23371
spec 34 542 4142
spec 23372 2047 23373
spec 23368 5705 23374
subst 23358 23359 23290 23365 23375
= 23025 12708
= 23024 1
* 549 5063
* 720 10801
= 23380 1
+ 5197 17570
+ 23042 23040
= 23383 1
+ 2047 17570
+ 23179 23040
= 23386 23187
refl 23385
law 23388
subst 23387 17570 5705 23345 23389
+ 1 23040
= 23383 23391
refl 23382
law 23393
subst 23392 5197 2047 23218 23394
subst 23384 23385 23354 23390 23395
* 720 25
+ 23042 4844
= 23397 23398
spec 23115 5 23116
spec 23399 127 23400
subst 23381 23382 23354 23396 23401
= 23024 4844
spec 11111 5 11112
refl 23031
law 23405
subst 23403 150 5063 23404 23406
subst 23378 23379 23354 23402 23407
refl 23032
law 23409
subst 23377 23031 23354 23408 23410
subst 23037 23355 23290 23376 23411
subst 23037 23290 23039 23353 23412
subst 23037 23039 23034 23288 23413
mp 23035 23036 23414
intro 23415
mp 23029 23030 23416
intro 23417
mp 23023 4142 23418
intro 23419
gen 23420
mp 22681 4142 23421
intro 23422
dne 23423
mp 23013 4142 23424
intro 23425
gen 23426
mp 22684 4142 23427
intro 23428
dne 23429
mp 23005 4142 23430
intro 23431
gen 23432
mp 1592 4142 23433
intro 23434
dne 23435
mp 22998 4142 23436
intro 23437
gen 23438
mp 1595 4142 23439
intro 23440
dne 23441
intro 23442
intro 23443
gen 23444
gen 23445
gen 23446
gen 23447
mp 1618 22991 23448
intro 23449
+ 127 161
= 1620 23451
imp 23452 89
all 23453
imp 23454 89
= 1620 161
imp 23456 89
all 23457
imp 23458 89
= 1588 10882
imp 23460 89
all 23461
imp 23462 89
imp 23463 4662
imp 2461 23464
= 2719 18
imp 23466 89
all 23467
imp 23468 89
imp 23469 6694
imp 2762 23470
all 23471
spec 1572 127 4142
spec 23472 17 23473
spec 23465 163 23474
= 163 163
spec 23457 5 4142
refl 163
law 23478
mp 23476 23477 23479
intro 23480
mp 23459 23475 23481
= 268 1574
spec 23453 1 4142
= 1 23451
refl 1574
law 23486
subst 23485 1574 1575 4142 23487
+ 0 761
= 1 23489
= 23489 1
+ 0 2246
spec 3 2246 4142
= 23489 2
refl 1575
law 23495
subst 23494 268 2246 18102 23496
subst 23491 23492 2246 23493 23497
subst 23490 1575 2246 23498 23496
subst 17499 2246 1575 23499 18102
subst 17499 1575 1574 23488 23500
mp 23483 23484 23501
intro 23502
mp 23455 23482 23503
mp 1645 4142 23504
intro 23505
gen 23506
mp 1578 4142 23507
intro 23508
dne 23509
mp 272 4142 23510
intro 23511
gen 23512
mp 1581 4142 23513
intro 23514
dne 23515
intro 23516
gen 23517
gen 23518
mp 1585 23450 23519
intro 23520
= 268 5330
imp 23522 89
all 23523
imp 23524 89
= 1620 18
imp 23526 89
all 23527
imp 23528 89
imp 23529 2602
imp 11913 23530
= 1588 18
imp 23532 89
all 23533
imp 23534 89
imp 23535 2461
imp 2564 23536
all 23537
spec 1567 17 4142
spec 23538 1 23539
spec 23531 5 23540
mp 1154 23541 4142
subst 2602 8 13 6381 4142
mp 23525 23542 23543
intro 23544
intro 23545
gen 23546
gen 23547
gen 23548
mp 1573 23521 23549
intro 23550
= 1588 127
imp 23552 89
all 23553
imp 23554 89
+ 3521 1
= 23556 142
imp 23557 89
all 23558
imp 23559 89
spec 102 142 4142
subst 2762 0 17 6039 23561
intro 23562
= 128 0
imp 23564 89
all 23565
imp 23566 89
spec 1480 17 4142
+ 5262 1
+ 0 142
= 23569 23570
imp 23571 89
all 23572
imp 23573 89
+ 0 5
= 10883 23575
imp 23576 89
all 23577
imp 23578 89
= 143 0
imp 23580 89
all 23581
imp 23582 89
imp 23579 23583
+ 505 1
= 23585 18
imp 23586 89
all 23587
imp 23588 89
imp 23589 14917
all 23590
spec 181 17 4142
spec 23591 0 23592
spec 23584 127 23593
= 23556 23570
imp 23595 89
all 23596
imp 23597 89
= 23569 3521
imp 23599 89
all 23600
imp 23601 89
+ 5292 1
= 23603 7987
imp 23604 89
all 23605
imp 23606 89
+ 7987 1
= 23608 5
imp 23609 89
all 23610
imp 23611 89
= 23603 5
imp 23613 89
all 23614
imp 23615 89
imp 23612 23616
imp 23607 23617
+ 0 127
+ 394 542
+ 23620 1
= 23621 17
imp 23622 89
all 23623
imp 23624 89
= 23621 5
imp 23626 89
all 23627
imp 23628 89
imp 123 23629
imp 23625 23630
all 23631
+ 17 127
spec 140 23633 4142
spec 23632 3300 23634
spec 23618 23619 23635
= 23633 3300
= 5262 1
imp 23638 23616
spec 125 23633 4142
spec 23639 3300 23640
= 1 3521
spec 11111 17 11112
refl 3300
law 23644
subst 23642 3300 23633 23643 23645
mp 23637 23641 23646
mp 23602 23636 23647
= 143 23570
imp 23649 89
all 23650
imp 23651 89
= 23608 394
imp 23653 89
all 23654
imp 23655 89
imp 14921 23612
imp 23656 23657
+ 8856 1
= 23659 17
imp 23660 89
all 23661
imp 23662 89
= 23659 5
imp 23664 89
all 23665
imp 23666 89
imp 123 23667
imp 23663 23668
all 23669
spec 140 3300 4142
spec 23670 127 23671
spec 23658 23619 23672
mp 23560 23673 4142
= 127 23619
imp 12315 14921
spec 125 127 4142
spec 23676 23619 23677
= 1 23570
spec 3 127 4142
refl 23619
law 23681
subst 23679 23619 127 23680 23682
mp 23675 23678 23683
mp 23652 23674 23684
mp 23598 23648 23685
mp 23574 23594 23686
mp 23567 23568 23687
mp 780 23563 23688
intro 23689
= 22024 142
imp 23691 89
all 23692
imp 23693 89
= 23556 1586
imp 23695 89
all 23696
imp 23697 89
= 23608 11947
imp 23699 89
all 23700
imp 23701 89
+ 11947 1
= 23703 5
imp 23704 89
all 23705
imp 23706 89
imp 23707 23612
imp 23702 23708
spec 23670 1620 23671
spec 23709 127 23710
= 3300 1620
= 3521 1
imp 23713 23612
spec 125 3300 4142
spec 23714 1620 23715
= 1 1586
refl 1620
law 23718
subst 23717 1620 3300 4142 23719
mp 23712 23716 23720
mp 23698 23711 23721
= 21821 142
imp 23723 89
all 23724
imp 23725 89
= 22024 11356
imp 23727 89
all 23728
imp 23729 89
= 23703 9719
imp 23731 89
all 23732
imp 23733 89
+ 9719 1
= 23735 5
imp 23736 89
all 23737
imp 23738 89
imp 23739 23707
imp 23734 23740
+ 17570 1
= 23742 17
imp 23743 89
all 23744
imp 23745 89
= 23742 5
imp 23747 89
all 23748
imp 23749 89
imp 123 23750
imp 23746 23751
all 23752
spec 140 1620 4142
spec 23753 761 23754
spec 23741 127 23755
= 2518 394
imp 23757 89
all 23758
imp 23759 89
= 2669 542
imp 23761 89
all 23762
imp 23763 89
= 23703 5166
imp 23765 89
all 23766
imp 23767 89
imp 123 23768
imp 23764 23769
= 12708 549
imp 23771 89
all 23772
imp 23773 89
+ 22871 1
= 23775 5197
imp 23776 89
all 23777
imp 23778 89
imp 123 23779
imp 23774 23780
all 23781
= 12717 127
imp 23783 89
all 23784
imp 23785 89
+ 23042 1
= 23787 163
imp 23788 89
all 23789
imp 23790 89
imp 123 23791
imp 23786 23792
all 23793
all 23794
spec 172 142 4142
spec 23795 142 23796
spec 23782 1 23797
spec 23770 5 23798
spec 107 142 4142
mp 23760 23799 23800
imp 302 294
spec 221 5 4142
spec 23802 1 23803
mp 215 23804 4142
mp 219 23801 23805
mp 23730 23756 23806
= 761 127
= 11356 1
imp 23809 23739
spec 125 761 4142
spec 23810 127 23811
mp 23808 23812 4142
mp 23726 23807 23813
mp 23694 23722 23814
mp 23560 23690 23815
mp 23555 4142 23816
intro 23817
= 2719 142
imp 23819 89
all 23820
imp 23821 89
spec 23820 1 4142
= 21608 3521
+ 1 5166
= 23825 11110
= 5166 142
imp 23826 23827
+ 1 22871
= 23829 13
= 22871 5
imp 23830 23831
all 23832
spec 46 1588 4142
spec 23833 127 23834
spec 23828 142 23835
= 22383 1
+ 9719 5166
= 23838 1
* 542 150
= 23840 1
= 23840 2719
refl 11369
law 23843
subst 23842 25 5 4142 23844
subst 23841 1586 3521 4142 23845
= 1 23840
* 542 128
+ 9719 2719
= 23848 23849
* 549 8
+ 5197 4750
= 23851 23852
all 23853
spec 74 394 4142
spec 23854 17 23855
spec 23850 1 23856
subst 23847 11369 11370 23857 23844
subst 23839 11369 3521 23846 23858
= 22383 23825
= 1 9719
refl 11356
law 23862
subst 23861 11356 142 4142 23863
refl 21608
law 23865
subst 23860 142 11356 23864 23866
subst 23837 11370 3521 23859 23867
mp 23824 23836 23868
mp 23552 23823 23869
intro 23870
mp 23822 4142 23871
intro 23872
gen 23873
mp 122 4142 23874
intro 23875
dne 23876
mp 23555 4142 23877
intro 23878
mp 215 23818 23879
intro 23880
dne 23881
mp 23555 4142 23882
intro 23883
gen 23884
mp 11341 4142 23885
intro 23886
dne 23887
mp 11913 4142 23888
intro 23889
gen 23890
mp 271 4142 23891
intro 23892
dne 23893
intro 23894
intro 23895
gen 23896
gen 23897
gen 23898
mp 1568 23551 23899
intro 23900
mp 1543 4142 4142
intro 23902
intro 23903
mp 1545 4142 23904
intro 23905
dne 23906
mp 298 4142 4142
intro 23908
intro 23909
mp 1542 23907 23910
intro 23911
dne 23912
mp 298 4142 23913
mp 1545 4142 15466
intro 23915
dne 23916
mp 446 4142 23917
imp 527 446
imp 398 23919
all 23920
imp 23921 89
imp 2786 23922
imp 23923 89
imp 23924 89
imp 2806 23925
mp 23924 4142 4142
intro 23927
intro 23928
mp 23926 4142 23929
intro 23930
dne 23931
mp 23921 4142 4142
intro 23933
intro 23934
mp 23923 23932 23935
intro 23936
dne 23937
spec 23920 1 23938
mp 527 23939 4142
mp 446 23940 4142
intro 23941
intro 23942
gen 23943
mp 1549 23918 23944
intro 23945
mp 1552 23914 23946
intro 23947
intro 23948
gen 23949
gen 23950
gen 23951
mp 1559 23901 23952
intro 23953
imp 1514 89
all 23955
imp 23956 89
imp 21818 89
all 23958
imp 23959 89
spec 23958 1 4142
imp 791 21818
imp 766 21844
all 23963
imp 21936 21870
all 23965
all 23966
spec 1518 127 4142
spec 23967 17 23968
spec 23964 5 23969
spec 23962 1 23970
mp 822 23971 4142
mp 1514 23961 23972
intro 23973
mp 23960 4142 23974
intro 23975
gen 23976
mp 1493 4142 23977
intro 23978
dne 23979
mp 23957 4142 23980
intro 23981
gen 23982
mp 1496 22212 23983
intro 23984
dne 23985
mp 1535 4142 23986
intro 23987
= 5 5
imp 206 23989
+ 59 17
= 23991 17
imp 23992 89
all 23993
imp 23994 89
imp 23995 89
imp 201 23996
imp 23997 89
imp 259 23998
imp 23999 89
imp 23990 24000
imp 24001 89
spec 1533 5 4142
intro 6003
mp 23990 4142 24004
mp 23999 24005 22274
intro 24006
mp 24002 24003 24007
intro 24008
mp 1535 4142 24009
intro 24010
mp 207 23988 24011
intro 24012
dne 24013
gen 24014
gen 24015
mp 1537 23954 24016
intro 24017
= 246 183
imp 24019 89
all 24020
imp 24021 89
imp 201 259
imp 24022 24023
spec 4930 208 4931
spec 24024 17 24025
imp 112 250
spec 190 0 4142
spec 24027 1 24028
mp 112 24029 22206
mp 250 24026 24030
mp 821 4142 21419
intro 24032
dne 24033
mp 453 24031 24034
mp 523 6026 24035
mp 6021 24036 6039
intro 24037
dne 24038
intro 24039
mp 1502 4142 24040
mp 453 4142 24034
spec 1505 5 4142
mp 821 4142 21951
intro 24044
dne 24045
mp 819 24043 24046
intro 24047
mp 1507 24042 24048
intro 24049
intro 24050
mp 1511 24041 24051
intro 24052
intro 24053
gen 24054
gen 24055
gen 24056
gen 24057
mp 1519 24018 24058
intro 24059
spec 367 1 4142
mp 259 24061 4142
imp 807 89
all 24063
imp 24064 89
imp 21740 89
all 24066
imp 24067 89
subst 1399 5 208 4142 6003
= 7 183
imp 24070 89
all 24071
imp 24072 89
* 183 1
+ 24074 5
= 24075 142
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 24073 24080
imp 24081 89
imp 24082 89
all 24083
spec 330 1 4142
spec 329 17 24085
+ 9957 1
= 24087 394
imp 24088 89
imp 19930 24089
imp 24090 89
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
all 24095
imp 24096 89
+ 598 1
= 24098 542
imp 24099 89
imp 19974 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
spec 24106 1 4142
imp 616 24077
imp 24110 89
spec 24092 5 4142
mp 616 4142 4142
mp 24076 24113 4142
intro 24114
mp 24111 24112 24115
intro 24116
mp 24094 24109 24117
intro 24118
mp 24108 4142 24119
intro 24120
gen 24121
mp 24078 4142 24122
intro 24123
dne 24124
intro 24125
mp 24079 4142 4142
intro 24127
intro 24128
mp 24081 4142 24129
intro 24130
dne 24131
mp 24079 24126 24132
intro 24133
mp 24073 4142 4142
intro 24135
intro 24136
mp 24081 4142 24137
intro 24138
dne 24139
mp 24073 24134 24140
intro 24141
mp 24082 24142 4142
mp 24097 4142 24143
intro 24144
gen 24145
mp 24084 24086 24146
intro 24147
dne 24148
subst 24068 208 5 24069 24149
mp 24065 4142 24150
intro 24151
gen 24152
mp 211 24062 24153
intro 24154
dne 24155
intro 24156
gen 24157
gen 24158
mp 1500 24060 24159
intro 24160
mp 102 4142 21062
spec 92 1 4142
mp 92 4142 24163
gen 4431
mp 1484 24164 24165
intro 24166
mp 1487 24162 24167
intro 24168
gen 24169
mp 1491 24161 24170
intro 24171
spec 229 1 4142
spec 228 0 24173
mp 1479 24174 4142
mp 112 24175 22206
intro 24176
gen 24177
mp 1481 24172 24178
intro 24179
spec 9195 1 9196
mp 1210 4142 15482
intro 24182
dne 24183
mp 1120 24181 24184
subst 1205 1 51 4142 12219
mp 9193 24185 24186
intro 24187
mp 1203 24188 4434
intro 24189
intro 24190
gen 24191
mp 1476 24180 24192
intro 24193
spec 1466 1 4142
spec 1465 51 24195
mp 1471 24196 4142
mp 97 24197 20791
intro 24198
gen 24199
mp 1473 24194 24200
intro 24201
imp 294 768
imp 136 24203
spec 229 5 4142
spec 24204 1 24205
imp 207 136
imp 1154 24207
spec 1347 5 4142
spec 24208 1 24209
mp 944 24210 4142
mp 207 24211 4142
mp 123 24206 24212
spec 1347 1 4142
spec 1346 5 24214
mp 298 24215 4142
mp 1340 24216 4142
mp 219 24213 24217
mp 119 4142 24218
intro 24219
subst 119 0 5 16855 4142
intro 24221
= 48 17
imp 24223 89
all 24224
imp 24225 89
spec 1338 5 4142
subst 446 1 0 4142 4142
mp 24226 24227 24228
mp 781 24222 24229
subst 1205 1 5 24230 12219
mp 119 4142 24231
intro 24232
mp 207 24220 24233
intro 24234
dne 24235
mp 119 4142 24236
intro 24237
subst 768 0 1 22270 4142
intro 24239
spec 1338 1 4142
subst 298 5 0 4142 4142
mp 1337 24241 24242
mp 206 24240 24243
mp 119 4142 24244
intro 24245
mp 1340 24238 24246
intro 24247
dne 24248
intro 24249
intro 24250
gen 24251
gen 24252
mp 1467 24202 24253
intro 24254
spec 1453 1 4142
mp 1450 4142 4142
intro 24257
intro 24258
mp 1452 24256 24259
intro 24260
dne 24261
imp 1154 944
imp 2786 24263
spec 1157 5 12029
spec 24264 17 24265
mp 298 24266 4142
mp 2786 24267 4142
mp 446 15536 24268
intro 24269
intro 24270
intro 24271
gen 24272
mp 1445 15480 24273
intro 24274
mp 1448 24262 24275
intro 24276
mp 1417 4142 4142
intro 24278
intro 24279
mp 1456 4142 24280
intro 24281
dne 24282
mp 1417 24277 24283
intro 24284
mp 1456 4142 23910
intro 24286
dne 24287
mp 298 24285 24288
intro 24289
mp 1457 4142 4142
intro 24291
intro 24292
mp 1459 4142 24293
intro 24294
dne 24295
mp 1457 24290 24296
intro 24297
mp 1459 4142 15482
intro 24299
dne 24300
mp 1120 24298 24301
intro 24302
mp 1460 24303 4142
intro 24304
gen 24305
gen 24306
mp 1463 24255 24307
intro 24308
mp 1120 4142 24184
spec 1225 1 4142
spec 1224 5 24311
mp 298 24312 4142
mp 1120 24313 4142
mp 409 24314 4142
mp 1405 24315 4142
intro 24316
intro 24317
intro 24318
gen 24319
mp 1445 24310 24320
intro 24321
intro 24322
mp 1449 4142 24323
spec 1359 1 4142
mp 1120 24325 4142
mp 1212 24326 4142
spec 1429 1 4142
mp 1120 24328 4142
mp 409 24329 4142
mp 298 24330 4142
intro 24331
mp 409 4142 4142
intro 24333
intro 24334
mp 1350 4142 24335
intro 24336
dne 24337
mp 409 24332 24338
intro 24339
mp 1350 4142 15482
intro 24341
dne 24342
mp 1120 24340 24343
intro 24344
mp 1351 4142 4142
intro 24346
intro 24347
mp 1353 4142 24348
intro 24349
dne 24350
mp 1351 24345 24351
intro 24352
mp 1353 4142 23910
intro 24354
dne 24355
mp 298 24353 24356
intro 24357
mp 1354 24358 4142
mp 89 4142 24359
intro 24360
gen 24361
mp 1356 24327 24362
intro 24363
dne 24364
intro 24365
dne 24366
intro 24367
mp 1445 4142 4142
intro 24369
intro 24370
mp 1447 4142 24371
intro 24372
dne 24373
mp 1445 24368 24374
intro 24375
mp 1447 4142 15482
intro 24377
dne 24378
mp 1120 24376 24379
intro 24380
mp 1448 24381 4142
intro 24382
mp 1450 24324 24383
intro 24384
gen 24385
mp 1454 24309 24386
intro 24387
mp 1427 4142 20524
spec 1224 17 24311
mp 446 24390 4142
mp 1120 24391 4142
mp 453 24392 4142
= 695 1361
imp 24394 89
all 24395
imp 24396 89
= 592 369
imp 24398 89
all 24399
imp 24400 89
imp 409 2807
imp 1120 24402
all 24403
imp 24404 3900
imp 24401 24405
imp 1120 24406
imp 2598 24407
spec 1422 17 4142
spec 24408 5 24409
mp 1861 24410 4142
mp 1221 24411 4142
mp 24397 24412 4142
mp 2790 24413 4142
mp 1867 24393 24414
intro 24415
intro 24416
intro 24417
gen 24418
mp 1430 24389 24419
intro 24420
mp 1433 15514 24421
intro 24422
intro 24423
intro 24424
intro 24425
intro 24426
gen 24427
gen 24428
mp 1442 24388 24429
intro 24430
spec 4927 1 4932
mp 4925 24432 4934
mp 1120 24433 4142
mp 259 24061 24434
imp 219 2787
imp 1120 24436
all 24437
= 592 1243
imp 24439 89
all 24440
imp 24441 89
imp 219 2807
imp 1120 24443
all 24444
imp 24445 3900
imp 24442 24446
imp 2598 24447
spec 1409 17 4142
spec 24448 1 24449
mp 1861 24450 4142
subst 24401 5 208 4142 4142
mp 1374 24451 24452
imp 786 2807
imp 1120 24454
spec 24455 1 4142
mp 1120 24456 4142
subst 1501 17 6 4142 6038
spec 189 5 7930
mp 219 24459 4142
subst 201 6 17 24458 24460
mp 453 24457 24461
intro 24462
intro 24463
gen 24464
mp 24438 24453 24465
mp 1867 4142 24466
intro 24467
gen 24468
mp 211 24435 24469
intro 24470
dne 24471
intro 24472
intro 24473
intro 24474
intro 24475
gen 24476
gen 24477
mp 1423 24431 24478
intro 24479
= 1249 142
imp 24481 89
all 24482
imp 24483 89
imp 24442 89
imp 24484 24485
imp 24486 89
imp 24487 123
all 24488
imp 24489 1170
imp 1120 24490
all 24491
imp 24492 89
imp 1221 24493
imp 24494 89
imp 1405 24495
imp 24495 1405
imp 24497 89
imp 24496 24498
spec 1394 5 4142
mp 24497 4142 4142
intro 24501
intro 24502
mp 24499 24500 24503
intro 24504
dne 24505
imp 294 2787
imp 1120 24507
spec 24508 1 4142
mp 1120 24509 4142
imp 7923 89
imp 24511 294
spec 1162 5 4142
spec 24512 1 24513
imp 24487 89
all 24515
spec 1289 17 4142
= 592 142
imp 24518 89
all 24519
imp 24520 89
spec 196 127 4142
* 313 313
+ 24523 1
= 24524 142
imp 24525 89
all 24526
imp 24527 89
= 592 24523
imp 24529 89
all 24530
imp 24531 89
* 591 591
= 3986 24533
imp 24534 89
all 24535
imp 24536 89
+ 24533 1
= 24538 5
imp 24539 89
all 24540
imp 24541 89
imp 24542 14855
imp 24537 24543
= 4477 17
imp 24545 89
all 24546
imp 24547 89
imp 123 15064
imp 24548 24549
all 24550
* 183 183
spec 140 313 4142
spec 24551 24552 24553
spec 24544 127 24554
mp 24532 24555 4142
= 24524 369
imp 24557 89
all 24558
imp 24559 89
= 24538 1361
imp 24561 89
all 24562
imp 24563 89
= 1362 5
imp 24565 89
all 24566
imp 24567 89
imp 24568 24542
imp 24564 24569
* 593 593
+ 24571 1
= 24572 17
imp 24573 89
all 24574
imp 24575 89
= 24572 5
imp 24577 89
all 24578
imp 24579 89
imp 123 24580
imp 24576 24581
all 24582
* 1 1
spec 140 24552 4142
spec 24583 24584 24585
spec 24570 127 24586
= 24538 69
imp 24588 89
all 24589
imp 24590 89
imp 12731 24591
imp 12727 24592
= 3986 127
imp 24594 89
all 24595
imp 24596 89
+ 12460 1
= 24598 163
imp 24599 89
all 24600
imp 24601 89
imp 123 24602
imp 24597 24603
all 24604
= 4477 127
imp 24606 89
all 24607
imp 24608 89
* 2078 17
+ 24610 1
= 24611 163
imp 24612 89
all 24613
imp 24614 89
imp 123 24615
imp 24609 24616
all 24617
all 24618
spec 172 183 4142
spec 24619 1 24620
spec 24605 183 24621
spec 24593 1 24622
imp 136 12731
imp 1294 24624
spec 14858 5 14859
spec 24625 1 24626
mp 7919 24627 4142
= 1249 394
imp 24629 89
all 24630
imp 24631 89
= 3986 1243
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
imp 24632 24637
imp 24638 89
imp 24639 136
spec 24640 1 4142
mp 24487 24641 4142
mp 123 24628 24642
mp 7923 24623 24643
mp 7923 24644 24643
mp 24560 24587 24645
mp 24484 4142 4142
intro 24647
intro 24648
mp 24486 4142 24649
intro 24650
dne 24651
mp 24484 24646 24652
mp 24528 24556 24653
mp 24521 24522 24654
mp 89 4142 24655
intro 24656
gen 24657
mp 24516 24517 24658
intro 24659
dne 24660
intro 24661
mp 1160 24514 24662
mp 219 24510 24663
mp 446 24664 4142
intro 24665
intro 24666
intro 24667
gen 24668
mp 24492 15514 24669
intro 24670
mp 24495 24506 24671
intro 24672
intro 24673
intro 24674
gen 24675
gen 24676
mp 1410 24480 24677
intro 24678
imp 1377 89
all 24680
spec 1289 5 4142
imp 7923 1212
imp 1861 24683
imp 1154 24684
spec 1225 5 4142
spec 24685 17 24686
mp 2786 24687 4142
mp 1221 24688 4142
= 695 183
imp 24690 89
all 24691
imp 24692 89
imp 201 7923
imp 24693 24694
spec 12734 208 12735
spec 24695 17 24696
imp 136 13861
spec 190 5 4142
spec 24698 1 24699
imp 24487 136
spec 24701 1 4142
mp 1377 24702 4142
mp 123 24700 24703
mp 188 24697 24704
imp 24487 786
spec 1319 17 4142
mp 1861 24707 6034
spec 24706 1 24708
mp 1377 24709 4142
mp 453 24705 24710
mp 2029 24689 24711
mp 1867 24712 4142
mp 89 4142 24713
intro 24714
gen 24715
mp 24681 24682 24716
intro 24717
dne 24718
intro 24719
intro 24720
intro 24721
gen 24722
mp 1386 24310 24723
intro 24724
intro 24725
mp 1390 4142 24726
imp 24639 123
all 24728
imp 24729 2787
imp 1120 24730
spec 24731 1 4142
imp 9194 1120
imp 259 24733
spec 225 51 4142
spec 24734 1 24735
spec 1343 1 4142
spec 1342 17 24737
= 64 17
spec 444 5 4142
subst 20158 59 17 4142 20583
mp 24739 24740 24741
intro 24742
mp 446 24738 24743
mp 1861 6028 4142
mp 523 6026 24745
mp 6021 24746 6039
intro 24747
mp 1760 24744 24748
mp 206 24749 22208
intro 24750
mp 6023 22207 24751
mp 259 24736 24752
imp 7923 769
spec 204 5 4142
spec 24754 17 24755
mp 2029 24756 4142
subst 1424 51 1 24186 17933
subst 17913 59 5 24758 17936
subst 768 59 17 4142 24759
mp 1714 24757 24760
intro 24761
refl 51
law 24763
subst 1203 51 1 4142 24764
mp 1203 24762 24765
intro 24766
mp 9194 24753 24767
mp 1120 24732 24768
= 1362 142
imp 24770 89
all 24771
imp 24772 89
* 127 127
+ 24774 1
= 24775 394
imp 24776 89
all 24777
imp 24778 89
imp 24779 24640
= 1362 542
imp 24781 89
all 24782
imp 24783 89
= 1249 542
imp 24785 89
all 24786
imp 24787 89
= 4477 1243
imp 24789 89
all 24790
imp 24791 89
imp 24792 89
imp 24788 24793
imp 24794 89
imp 24795 123
imp 24784 24796
all 24797
spec 1381 127 4142
spec 24798 5 24799
spec 24780 1 24800
all 789
imp 24802 89
= 1362 378
imp 24804 89
all 24805
imp 24806 89
= 24775 751
imp 24808 89
all 24809
imp 24810 89
= 21915 5
imp 24812 89
all 24813
imp 24814 89
= 24775 5
imp 24816 89
all 24817
imp 24818 89
imp 24815 24819
imp 24811 24820
* 142 142
+ 24822 1
= 24823 17
imp 24824 89
all 24825
imp 24826 89
= 24823 5
imp 24828 89
all 24829
imp 24830 89
imp 123 24831
imp 24827 24832
all 24833
spec 140 369 4142
spec 24834 69 24835
spec 24821 127 24836
= 128 142
imp 24838 89
all 24839
imp 24840 89
= 24775 761
imp 24842 89
all 24843
imp 24844 89
imp 136 24845
imp 24841 24846
= 162 1586
imp 24848 89
all 24849
imp 24850 89
imp 123 24851
imp 15113 24852
all 24853
= 21821 163
imp 24855 89
all 24856
imp 24857 89
imp 123 24858
imp 15655 24859
all 24860
all 24861
spec 172 5 4142
spec 24862 17 24863
spec 24854 5 24864
spec 24847 5 24865
imp 132 89
imp 665 89
imp 24868 393
spec 221 17 4142
spec 24869 5 24870
mp 24867 24871 4142
mp 405 24866 24872
mp 21286 24873 21304
mp 24807 24837 24874
imp 15416 24815
spec 125 69 4142
spec 24876 127 24877
mp 15414 24878 4142
mp 24803 24875 24879
mp 24773 24801 24880
mp 24487 24881 4142
intro 24882
gen 24883
mp 24489 24769 24884
mp 446 24885 24743
mp 89 4142 24886
intro 24887
all 24701
spec 24731 5 4142
mp 1221 24890 4142
= 24775 142
imp 24892 89
all 24893
imp 24894 89
= 24823 394
imp 24896 89
all 24897
imp 24898 89
imp 24639 665
imp 24899 24900
spec 24798 17 24799
spec 24901 1 24902
= 24775 378
imp 24904 89
all 24905
imp 24906 89
= 24823 751
imp 24908 89
all 24909
imp 24910 89
imp 24815 24831
imp 24911 24912
* 394 394
+ 24914 1
= 24915 17
imp 24916 89
all 24917
imp 24918 89
= 24915 5
imp 24920 89
all 24921
imp 24922 89
imp 123 24923
imp 24919 24924
all 24925
spec 140 1361 4142
spec 24926 69 24927
spec 24913 127 24928
= 143 142
imp 24930 89
all 24931
imp 24932 89
= 24823 761
imp 24934 89
all 24935
imp 24936 89
imp 665 24937
imp 24933 24938
= 21821 1586
imp 24940 89
all 24941
imp 24942 89
imp 123 24943
imp 23760 24944
all 24945
= 2669 127
imp 24947 89
all 24948
imp 24949 89
= 23703 163
imp 24951 89
all 24952
imp 24953 89
imp 123 24954
imp 24950 24955
all 24956
all 24957
spec 172 17 4142
spec 24958 17 24959
spec 24946 17 24960
spec 24939 5 24961
mp 19720 24962 19722
mp 132 24963 4142
mp 24907 24929 24964
mp 24803 24965 24879
mp 24895 24903 24966
mp 24487 24967 4142
intro 24968
gen 24969
mp 24889 24891 24970
mp 2786 24971 4142
mp 89 4142 24972
intro 24973
mp 215 24888 24974
intro 24975
dne 24976
mp 89 4142 24977
intro 24978
gen 24979
mp 297 4142 24980
intro 24981
dne 24982
intro 24983
mp 409 24984 24338
intro 24985
mp 1120 24986 24343
intro 24987
mp 1351 24988 24351
intro 24989
mp 298 24990 24356
intro 24991
mp 1354 24992 4142
mp 89 4142 24993
intro 24994
gen 24995
mp 1356 24327 24996
intro 24997
dne 24998
intro 24999
dne 25000
intro 25001
mp 1386 4142 4142
intro 25003
intro 25004
mp 1388 4142 25005
intro 25006
dne 25007
mp 1386 25002 25008
intro 25009
mp 1388 4142 15482
intro 25011
dne 25012
mp 1120 25010 25013
intro 25014
mp 1389 25015 4142
intro 25016
mp 1391 24727 25017
intro 25018
gen 25019
mp 1395 24679 25020
intro 25021
+ 1243 1
= 25023 127
imp 25024 89
all 25025
imp 25026 89
= 592 24552
imp 25028 89
all 25029
imp 25030 89
+ 24552 1
= 25032 5
imp 25033 89
all 25034
imp 25035 89
imp 25036 12731
imp 25031 25037
* 208 208
spec 14858 25039 14859
spec 25038 17 25040
mp 1374 4142 4142
intro 25042
intro 25043
mp 1376 4142 25044
intro 25045
dne 25046
mp 1374 25041 25047
= 25023 1361
imp 25049 89
all 25050
imp 25051 89
= 25032 24774
imp 25053 89
all 25054
imp 25055 89
imp 24819 25036
imp 25056 25057
= 24524 17
imp 25059 89
all 25060
imp 25061 89
= 24524 5
imp 25063 89
all 25064
imp 25065 89
imp 123 25066
imp 25062 25067
all 25068
spec 140 25039 4142
spec 25069 369 25070
spec 25058 17 25071
= 25032 163
imp 25073 89
all 25074
imp 25075 89
imp 201 25076
imp 2029 25077
* 313 17
+ 25079 1
= 25080 761
imp 25081 89
all 25082
imp 25083 89
imp 123 25084
imp 14636 25085
all 25086
* 591 17
+ 25088 1
= 25089 163
imp 25090 89
all 25091
imp 25092 89
imp 123 25093
imp 1294 25094
all 25095
all 25096
spec 172 208 4142
spec 25097 5 25098
spec 25087 208 25099
spec 25078 5 25100
mp 409 25101 4142
mp 409 25102 4142
mp 25052 25072 25103
mp 1366 25104 4142
mp 25027 25048 25105
mp 14836 14837 25106
intro 25107
mp 1349 15533 25108
intro 25109
intro 25110
gen 25111
gen 25112
gen 25113
mp 1382 25022 25114
intro 25115
spec 1332 1 4142
mp 1120 25117 4142
mp 1212 25118 4142
imp 453 89
imp 1120 25120
imp 25121 89
imp 25122 89
imp 446 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
spec 25126 1 4142
spec 1342 5 24737
mp 298 25130 4142
= 0 5
spec 6024 5 6025
spec 4927 5 4932
mp 4925 25134 4934
mp 1221 25135 4142
mp 255 25133 25136
mp 25132 25137 16855
intro 25138
mp 1340 25131 25139
mp 206 25140 22208
intro 25141
mp 6023 22207 25142
mp 259 24736 25143
mp 1203 4142 24765
intro 25145
mp 9194 25144 25146
mp 1120 4142 25147
spec 225 1 4142
spec 224 5 25149
mp 1340 24216 25139
mp 219 25150 25151
mp 1321 25152 4142
mp 409 25148 25153
intro 25154
mp 1351 23908 25155
intro 25156
mp 1354 25129 25157
intro 25158
intro 25159
mp 1321 4142 4142
intro 25161
intro 25162
mp 1323 4142 25163
intro 25164
dne 25165
mp 1321 25160 25166
intro 25167
mp 1204 4142 4142
intro 25169
intro 25170
mp 1323 4142 25171
intro 25172
dne 25173
mp 1204 25168 25174
intro 25175
mp 1324 4142 4142
intro 25177
intro 25178
mp 1326 4142 25179
intro 25180
dne 25181
mp 1324 25176 25182
intro 25183
mp 1326 4142 23910
intro 25185
dne 25186
mp 298 25184 25187
intro 25188
mp 1327 25189 4142
mp 25128 4142 25190
intro 25191
gen 25192
mp 1329 25119 25193
intro 25194
dne 25195
intro 25196
intro 25197
gen 25198
mp 1360 25116 25199
intro 25200
all 829
imp 25202 89
= 128 163
imp 25204 89
all 25205
imp 25206 89
= 143 161
imp 25208 89
all 25209
imp 25210 89
= 162 5
imp 25212 89
all 25213
imp 25214 89
imp 25215 665
imp 25211 25216
spec 14924 70 14925
spec 25217 5 25218
= 143 761
imp 25220 89
all 25221
imp 25222 89
imp 259 25223
spec 289 17 4142
spec 25224 1 25225
mp 259 25226 22211
mp 25207 25219 25227
imp 22634 25215
spec 125 70 4142
spec 25229 5 25230
mp 839 25231 4142
mp 25203 25228 25232
intro 25233
= 163 268
subst 25235 1 0 4142 20763
subst 22634 5961 0 21774 25236
subst 768 70 0 25237 22647
mp 781 4142 25238
intro 25239
mp 207 25234 25240
mp 132 4142 25241
intro 25242
gen 25243
mp 943 4142 25244
intro 25245
dne 25246
intro 25247
intro 25248
gen 25249
gen 25250
mp 1348 25201 25251
intro 25252
mp 206 4142 24243
intro 25254
intro 25255
intro 25256
gen 25257
gen 25258
mp 1344 25253 25259
intro 25260
subst 9991 48 5 4142 9994
subst 768 48 0 9992 25262
mp 781 4142 25263
intro 25264
gen 25265
mp 1336 4142 25266
intro 25267
dne 25268
intro 25269
gen 25270
mp 1339 25261 25271
intro 25272
imp 1399 89
imp 25274 89
imp 1204 25275
imp 25276 89
imp 25277 89
imp 446 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
spec 25281 1 4142
mp 1321 25169 4142
intro 25285
mp 1324 23908 25286
intro 25287
mp 1327 25284 25288
intro 25289
mp 25283 4142 25290
intro 25291
dne 25292
intro 25293
intro 25294
gen 25295
mp 1208 15480 25296
intro 25297
mp 1211 4142 25298
intro 25299
dne 25300
intro 25301
intro 25302
gen 25303
mp 1333 25273 25304
intro 25305
imp 1377 453
imp 1861 25307
spec 1316 5 4142
spec 25308 1 25309
mp 1221 25310 4142
mp 1268 25311 4142
intro 25312
gen 25313
intro 25314
gen 25315
mp 1320 25306 25316
intro 25317
imp 302 453
spec 589 5 4142
spec 25319 1 25320
= 1362 17
imp 25322 89
all 25323
imp 25324 89
= 184 1361
imp 25326 89
all 25327
imp 25328 89
= 695 24774
imp 25330 89
all 25331
imp 25332 89
imp 24819 7923
imp 25333 25334
spec 12734 369 12735
spec 25335 5 25336
spec 1312 5 4142
mp 1221 25338 4142
mp 25329 25337 25339
= 1362 369
imp 25341 89
all 25342
imp 25343 89
= 24775 1361
imp 25345 89
all 25346
imp 25347 89
imp 24568 24819
imp 25348 25349
spec 24834 24584 24835
spec 25350 5 25351
= 24775 69
imp 25353 89
all 25354
imp 25355 89
imp 136 25356
imp 132 25357
spec 24862 1 24863
spec 170 5 25359
spec 25358 1 25360
mp 123 25361 4142
mp 123 25362 4142
mp 25344 25352 25363
mp 1261 4142 4142
intro 25365
intro 25366
mp 1267 4142 25367
intro 25368
dne 25369
mp 1261 25364 25370
mp 25325 25340 25371
mp 14556 14557 25372
intro 25373
mp 215 25321 25374
intro 25375
intro 25376
gen 25377
gen 25378
mp 1317 25318 25379
intro 25380
+ 1953 1
= 25382 369
imp 25383 89
all 25384
imp 25385 89
= 7 1953
imp 25387 89
all 25388
imp 25389 89
= 184 12563
imp 25391 89
all 25392
imp 25393 89
+ 12563 1
= 25395 5
imp 25396 89
all 25397
imp 25398 89
imp 25399 201
imp 25394 25400
s 55
spec 7926 25402 7927
spec 25401 24584 25403
= 208 25402
spec 6797 25402 6798
= 1 1953
= 1953 1
= 1953 208
spec 56 1 4142
refl 25402
law 25411
subst 25409 55 1 25410 25412
subst 25408 208 6314 6332 25413
subst 25408 6314 246 6316 25414
subst 25407 25402 246 25415 25412
subst 6313 246 25402 25416 6333
mp 25405 25406 25417
mp 25390 25404 25418
= 25395 1361
imp 25420 89
all 25421
imp 25422 89
imp 24568 25399
imp 25423 25424
+ 13060 1
= 25426 17
imp 25427 89
all 25428
imp 25429 89
= 25426 5
imp 25431 89
all 25432
imp 25433 89
imp 123 25434
imp 25430 25435
all 25436
spec 140 25402 4142
spec 25437 24584 25438
spec 25425 24584 25439
= 25395 69
imp 25441 89
all 25442
imp 25443 89
imp 123 25444
imp 255 25445
imp 1221 25446
= 25395 163
imp 25448 89
all 25449
imp 25450 89
imp 123 25451
imp 255 25452
imp 1861 25453
all 25454
all 25455
spec 1306 51 4142
spec 25456 1 25457
spec 25455 1 25458
spec 25447 1 25459
mp 1120 25460 4142
mp 259 25461 24434
spec 107 1 4142
mp 107 25462 25463
mp 25386 25440 25464
= 24584 24584
= 369 1
imp 25467 24568
spec 125 24584 4142
spec 25468 24584 25469
refl 24584
law 25471
mp 25466 25470 25472
mp 1253 25465 25473
mp 25386 25419 25474
intro 25475
gen 25476
mp 1313 25381 25477
intro 25478
= 1296 25088
imp 25480 89
all 25481
imp 25482 89
* 593 127
= 2328 25484
imp 25485 89
all 25486
imp 25487 89
+ 25484 1
= 25489 5
imp 25490 89
all 25491
imp 25492 89
= 2328 5
imp 25494 89
all 25495
imp 25496 89
imp 25493 25497
imp 25488 25498
= 5237 17
imp 25500 89
all 25501
imp 25502 89
= 5237 5
imp 25504 89
all 25505
imp 25506 89
imp 123 25507
imp 25503 25508
all 25509
spec 140 6993 4142
spec 25510 9957 25511
spec 25499 70 25512
+ 161 51
+ 25514 1
= 25515 25088
imp 25516 89
all 25517
imp 25518 89
= 1296 25514
imp 25520 89
all 25521
imp 25522 89
+ 2326 51
= 2328 25524
imp 25525 89
all 25526
imp 25527 89
+ 25524 1
= 25529 5
imp 25530 89
all 25531
imp 25532 89
imp 25533 25497
imp 25528 25534
spec 25510 6996 25511
spec 25535 9957 25536
= 6993 6996
= 1295 1
imp 25539 25497
spec 125 6993 4142
spec 25540 6996 25541
= 1 25514
= 25514 1
= 25514 6314
refl 6996
law 25546
subst 25545 163 7000 7419 25547
subst 25544 7016 7437 7447 25548
subst 25543 6996 7437 25549 25547
= 1 7444
= 7444 1
+ 945 0
s 25553
= 25554 208
add0 7000
law 25556
refl 7022
law 25558
subst 25555 7021 7000 25557 25559
addS 7000 0
law 25561
subst 25552 7022 19523 25560 25562
refl 7016
law 25564
subst 25551 7016 19523 25563 25565
= 1295 208
refl 6993
law 25568
subst 25567 163 7000 7419 25569
subst 25539 19523 7016 25566 25570
subst 25539 7016 7437 7447 25571
subst 25539 7437 6996 25550 25572
mp 25538 25542 25573
mp 25523 25537 25574
+ 161 17
+ 25576 1
= 25577 25088
imp 25578 89
all 25579
imp 25580 89
= 25515 25576
imp 25582 89
all 25583
imp 25584 89
+ 2326 127
= 25529 25586
imp 25587 89
all 25588
imp 25589 89
+ 25586 1
= 25591 5
imp 25592 89
all 25593
imp 25594 89
imp 25595 25533
imp 25590 25596
+ 5235 51
+ 25598 1
= 25599 17
imp 25600 89
all 25601
imp 25602 89
= 25599 5
imp 25604 89
all 25605
imp 25606 89
imp 123 25607
imp 25603 25608
all 25609
+ 163 5
spec 140 6996 4142
spec 25610 25611 25612
spec 25597 9957 25613
= 162 161
imp 25615 89
all 25616
imp 25617 89
+ 2326 1
= 25619 2326
imp 25620 89
all 25621
imp 25622 89
+ 2326 5
= 25529 25624
imp 25625 89
all 25626
imp 25627 89
imp 259 25628
imp 25623 25629
+ 5235 1
= 25631 5235
imp 25632 89
all 25633
imp 25634 89
+ 5235 17
+ 25636 1
= 25637 7845
imp 25638 89
all 25639
imp 25640 89
imp 123 25641
imp 25635 25642
all 25643
+ 3489 1
= 25645 127
imp 25646 89
all 25647
imp 25648 89
+ 3489 17
+ 25650 1
= 25651 150
imp 25652 89
all 25653
imp 25654 89
imp 123 25655
imp 25649 25656
all 25657
all 25658
spec 159 163 4142
spec 25659 163 25660
spec 25644 51 25661
spec 25630 5 25662
spec 107 163 4142
mp 25618 25663 25664
mp 255 25665 4142
mp 25585 25614 25666
= 25611 9957
= 25576 1
imp 25669 25595
spec 125 25611 4142
spec 25670 9957 25671
+ 5 7000
= 1 25088
= 25088 1
* 10807 5
* 10858 17
= 25677 1
+ 1952 163
+ 5084 161
= 25680 1
+ 5 163
+ 17 161
= 25683 25
refl 25682
law 25685
subst 25684 163 7000 7419 25686
+ 1 161
= 25680 25688
refl 25679
law 25690
subst 25689 1952 5 6276 25691
subst 25681 25682 25673 25687 25692
* 10858 1
+ 55 1620
= 25694 25695
spec 5100 127 5101
spec 25696 5 25697
subst 25678 25679 25673 25693 25698
= 25088 2552
= 591 1
= 1 10870
= 10870 1
+ 142 0
s 25704
= 25705 208
refl 10837
law 25707
subst 25706 10488 127 21771 25708
addS 127 0
law 25710
subst 25703 10837 313 25709 25711
refl 10834
law 25713
subst 25702 10834 313 25712 25714
subst 25701 10834 10807 11143 25715
refl 9957
law 25717
subst 25700 313 10807 25716 25718
subst 25675 25676 25673 25699 25719
subst 25674 9957 25673 25720 25718
+ 7000 5
spec 7348 5 7349
= 25576 42
refl 25611
law 25725
subst 25724 163 7000 7419 25726
subst 25669 25722 25673 25723 25727
subst 25669 25673 9957 25721 25728
mp 25668 25672 25729
mp 25581 25667 25730
mp 25519 25575 25731
mp 25483 25513 25732
= 25489 761
imp 25734 89
all 25735
imp 25736 89
imp 136 25737
imp 14678 25738
= 24611 1586
imp 25740 89
all 25741
imp 25742 89
imp 123 25743
imp 14714 25744
all 25745
* 2470 17
+ 25747 1
= 25748 163
imp 25749 89
all 25750
imp 25751 89
imp 123 25752
imp 17036 25753
all 25754
all 25755
spec 172 313 4142
spec 25756 17 25757
spec 25746 5 25758
spec 25739 1 25759
mp 1294 25760 4142
mp 123 25761 4142
mp 25093 25733 25762
intro 25763
intro 25764
intro 25765
gen 25766
gen 25767
gen 25768
gen 25769
mp 1307 25479 25770
intro 25771
= 1249 183
imp 25773 89
all 25774
imp 25775 89
= 7783 1243
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 25776 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 1289 25786
all 25787
= 1249 0
imp 25789 89
all 25790
imp 25791 89
= 246 1243
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
imp 25792 25797
imp 25798 89
imp 25799 89
all 25800
imp 25801 89
ind 1289
spec 25800 0 4142
mp 1240 25804 4142
intro 25805
mp 25802 25803 25806
= 1249 591
imp 25808 89
all 25809
imp 25810 89
= 7811 1243
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
imp 25811 25816
imp 25817 89
imp 25818 89
all 25819
imp 25820 89
imp 1377 25821
spec 1285 5 4142
spec 25822 1 25823
mp 1268 25824 4142
mp 1283 4142 25825
intro 25826
gen 25827
mp 1288 4142 25828
intro 25829
dne 25830
intro 25831
gen 25832
mp 25788 25807 25833
mp 1290 25772 25834
intro 25835
= 25023 183
imp 25837 89
all 25838
imp 25839 89
* 2946 2946
= 7783 25841
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 25840 25846
imp 25847 89
spec 1281 208 4142
* 1974 1974
= 7 25850
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
imp 25036 25855
imp 25856 89
= 8 24552
imp 25858 89
all 25859
imp 25860 89
= 1243 1
imp 25861 25862
imp 25036 25863
spec 229 25039 4142
spec 25864 6 25865
imp 7808 89
= 8 313
imp 25868 89
all 25869
imp 25870 89
imp 25867 25871
spec 1162 6 4142
spec 25872 25039 25873
mp 25781 25874 4142
mp 25840 25866 25875
mp 1265 4142 4142
intro 25877
intro 25878
mp 1267 4142 25879
intro 25880
dne 25881
mp 1265 25876 25882
spec 1256 208 4142
subst 25857 25039 6 25883 25884
mp 25848 25849 25885
intro 25886
mp 1283 4142 25887
intro 25888
spec 1281 1 4142
= 25 183
imp 25891 89
all 25892
imp 25893 89
imp 136 24568
imp 1366 25895
= 24775 17
imp 25897 89
all 25898
imp 25899 89
imp 123 24819
imp 25900 25901
all 25902
spec 140 24584 4142
spec 25903 5 25904
spec 25896 6 25905
mp 1261 25906 25370
spec 117 5 4142
mp 25894 25907 25908
mp 25776 4142 25909
mp 25780 25910 4142
intro 25911
mp 25783 25890 25912
intro 25913
mp 1283 4142 25914
intro 25915
mp 25781 25889 25916
intro 25917
dne 25918
intro 25919
gen 25920
gen 25921
mp 1286 25836 25922
intro 25923
spec 107 24584 4142
mp 1253 4142 25925
spec 1247 1 4142
mp 1247 25926 25927
intro 25928
gen 25929
mp 1257 25924 25930
intro 25931
s 24584
+ 1 1
+ 25933 25934
= 25935 25039
spec 1245 25934 4142
+ 5 5
+ 1241 25938
= 25939 1
+ 1 24584
+ 1 25941
+ 51 25942
= 1 1243
* 246 246
* 4020 4020
= 25946 1
+ 246 25941
spec 6231 25941 7384
* 1 246
+ 6287 25950
* 5 4020
+ 6237 25952
= 25953 1
+ 246 25950
+ 4020 25952
= 25956 6229
= 25952 1
+ 52 24584
+ 6249 369
+ 1 369
= 25960 25961
refl 25959
law 25963
subst 25962 52 1 6253 25964
spec 6259 1 6261
subst 25958 25959 25941 25965 25966
refl 25955
law 25968
subst 25957 25950 25941 25967 25969
+ 1 25952
= 25953 25971
= 6237 1
= 6270 1
+ 51 55
= 6273 246
refl 25975
law 25977
subst 25976 55 1 25410 25978
+ 1 1952
= 6270 25980
refl 6288
law 25982
subst 25981 1233 51 6282 25983
subst 25974 25975 246 25979 25984
spec 6289 1 6295
subst 25973 6288 246 25985 25986
refl 25951
law 25988
subst 25972 6287 246 25987 25989
subst 25954 25955 25948 25970 25990
spec 5099 246 6302
subst 25947 25951 25948 25991 25992
subst 25947 25948 25943 25949 25993
* 246 208
* 4020 6
= 25996 5097
refl 25995
law 25998
subst 25997 208 246 6333 25999
* 1 6
= 1243 26001
refl 25039
law 26003
subst 26002 208 246 6333 26004
subst 25862 25995 25945 26000 26005
subst 25862 25945 25943 25994 26006
subst 25944 25039 25943 26007 26004
+ 51 24584
+ 26009 25934
+ 51 369
+ 26011 25938
= 26012 1
+ 24584 25934
+ 51 26014
+ 369 25938
+ 51 26016
= 26017 246
= 26016 1
+ 24584 1
+ 1 26020
+ 369 5
+ 5 26022
= 26023 8
= 1249 25961
spec 15 24584 4142
spec 26025 1 26026
refl 26021
law 26028
subst 26024 26020 25941 26027 26029
+ 369 8
+ 5 1249
= 26031 26032
+ 1361 8
+ 5 1362
= 26034 26035
all 26036
spec 34 24584 4142
spec 26037 1 26038
spec 26033 1 26039
subst 26019 26021 25942 26030 26040
refl 26015
law 26042
subst 26018 26014 25942 26041 26043
+ 26011 1
+ 51 1249
= 26045 26046
spec 6232 24584 6233
spec 26047 25934 26048
subst 26013 26015 25943 26044 26049
+ 1 25938
= 25939 26051
= 1241 1
+ 24584 51
spec 26025 51 26026
+ 369 51
= 1 26056
= 26056 1
+ 24584 0
s 26059
+ 369 0
s 26061
= 26062 208
add0 24584
law 26064
refl 26060
law 26066
subst 26063 26059 24584 26065 26067
addS 24584 0
law 26069
subst 26058 26060 25933 26068 26070
refl 26054
law 26072
subst 26057 26054 25933 26071 26073
subst 26053 26054 26009 26055 26074
refl 25935
law 26076
subst 26052 25933 26009 26075 26077
subst 25940 26010 25943 26050 26078
subst 25940 25943 25039 26008 26079
mp 25936 25937 26080
intro 26081
gen 26082
mp 1248 25932 26083
intro 26084
+ 1227 0
= 26086 0
spec 1230 0 4142
= 26086 1
= 26086 6319
mul0 0
law 26091
refl 26086
law 26093
subst 26090 1227 0 26092 26094
subst 26089 14531 0 14533 26095
mp 26087 26088 26096
intro 26097
mp 1232 4142 26098
= 14507 1233
spec 1235 0 4142
= 1 1233
refl 1233
law 26103
subst 26102 1233 51 6282 26104
subst 14510 51 1233 26105 14520
mp 26100 26101 26106
intro 26107
mp 1237 26099 26108
intro 26109
mp 1240 26085 26110
intro 26111
imp 18818 89
imp 769 1212
imp 26113 26114
imp 1154 26115
spec 1216 5 4142
spec 26116 1 26117
mp 944 26118 4142
mp 1221 20513 4142
mp 20512 26120 20518
intro 26121
mp 1202 26119 26122
spec 24754 1 24755
mp 201 26124 4142
mp 202 26123 26125
intro 26126
intro 26127
intro 26128
gen 26129
gen 26130
mp 1226 26112 26131
intro 26132
mp 1202 20511 4142
mp 119 4142 26134
intro 26135
intro 26136
intro 26137
intro 26138
gen 26139
gen 26140
mp 1217 26133 26141
intro 26142
imp 1169 89
= 1 1175
imp 26145 89
= 1111 127
imp 26147 89
all 26148
imp 26149 89
imp 944 1115
imp 1185 26151
all 26152
spec 1158 845 4142
spec 26153 1 26154
spec 26152 17 26155
* 845 6
= 26157 1
spec 1113 6 4142
* 845 183
= 26160 1
s 1175
+ 1187 1
= 26163 5
imp 26164 89
all 26165
imp 26166 89
= 8 1187
imp 26168 89
all 26169
imp 26170 89
spec 228 26162 24173
spec 281 26162 21390
mp 1192 26173 4142
mp 26171 26172 26174
= 1175 1
imp 26176 89
+ 1165 1
= 26178 5
imp 26179 89
all 26180
imp 26181 89
* 845 127
+ 26183 51
+ 26184 1
= 26185 5
imp 26186 89
all 26187
imp 26188 89
= 1165 1
imp 26190 89
s 26184
+ 26192 1
= 26193 5
imp 26194 89
all 26195
imp 26196 89
imp 26191 26197
imp 26189 26198
spec 225 1175 4142
spec 26199 1 26200
spec 1161 1175 15532
mp 26144 26202 4142
mp 26182 26201 26203
= 1 1165
refl 1175
law 26206
subst 26205 1175 1 4142 26207
mp 26145 4142 26208
intro 26209
mp 26177 26204 26210
mp 26167 26175 26211
subst 1205 1 26162 26212 12219
+ 51 25938
+ 51 26214
= 1 1187
= 1187 1
+ 26214 51
+ 17 17
+ 51 26219
+ 26220 51
= 26221 1
+ 25938 51
+ 51 26223
+ 26219 51
+ 51 26225
= 26226 246
= 26225 1
+ 5 4020
spec 6386 5 6387
+ 5 4944
+ 17 4948
= 26232 25
refl 26231
law 26234
subst 26233 4944 4020 4947 26235
+ 26219 1
+ 17 25
= 26237 26238
= 174 6215
all 26240
spec 23 5 4142
spec 26241 5 26242
spec 26239 51 26243
subst 26228 26231 26229 26236 26244
subst 26228 26229 26214 26230 26245
refl 26224
law 26247
subst 26227 26223 26214 26246 26248
+ 26220 1
+ 51 26237
= 26250 26251
spec 6232 25938 6233
spec 26252 51 26253
subst 26222 26224 26215 26249 26254
s 26214
= 1 26221
+ 26214 0
s 26258
+ 26220 0
s 26260
= 26261 208
add0 26214
law 26263
refl 26259
law 26265
subst 26262 26258 26214 26264 26266
addS 26214 0
law 26268
subst 26222 26259 26256 26267 26269
refl 26218
law 26271
subst 26257 26218 26256 26270 26272
= 1187 208
= 1165 6314
= 1164 1
* 19555 5
* 19555 17
= 26278 1
+ 1952 1952
+ 5084 5084
= 26281 1
+ 5 1952
+ 17 5084
= 26284 25
refl 26283
law 26286
subst 26285 1952 5 6276 26287
= 26281 6280
refl 26280
law 26290
subst 26289 1952 5 6276 26291
subst 26282 26283 25938 26288 26292
* 19555 1
+ 55 55
= 26294 26295
spec 5100 51 5101
spec 26296 5 26297
subst 26279 26280 25938 26293 26298
= 1164 2552
refl 1174
law 26301
subst 26300 845 19555 19570 26302
subst 26276 26277 25938 26299 26303
subst 26275 1174 25938 26304 26207
subst 26190 26223 26214 26246 26305
refl 26162
law 26307
subst 26274 1175 26214 26306 26308
subst 26217 26256 26218 26273 26309
subst 26217 26218 26215 26255 26310
subst 26216 26162 26215 26311 26308
* 19555 4020
* 19555 5076
= 26314 1
+ 4020 4020
+ 5076 5076
= 26317 1
+ 51 26229
+ 17 5076
+ 51 26320
= 26321 246
refl 26319
law 26323
subst 26322 26229 26214 26230 26324
spec 6228 4020 6234
subst 26318 26319 26215 26325 26326
+ 6237 6237
+ 6240 6240
= 26329 1
+ 4020 6237
+ 5076 6240
= 26332 6226
refl 26331
law 26334
subst 26333 6237 4020 6297 26335
+ 1 6240
= 26329 26337
refl 26328
law 26339
subst 26338 6237 4020 6297 26340
subst 26330 26331 26316 26336 26341
spec 26296 4020 26297
subst 26315 26328 26316 26342 26343
subst 26315 26316 26215 26327 26344
* 19555 6
* 19555 183
= 26347 26294
refl 26346
law 26349
subst 26348 6 4020 4967 26350
= 26160 6179
refl 26157
law 26353
subst 26352 845 19555 19570 26354
subst 26161 26346 26313 26351 26355
subst 26161 26313 26215 26345 26356
subst 26161 26215 26162 26312 26357
subst 26161 26162 1 26213 26358
mp 26158 26159 26359
intro 26360
mp 1115 26156 26361
mp 446 26362 4142
mp 26150 4142 26363
intro 26364
mp 1170 4142 26365
intro 26366
subst 1205 1 1175 4142 12219
subst 2787 1175 1 26368 4142
mp 1170 4142 26369
intro 26370
mp 26146 26367 26371
intro 26372
dne 26373
mp 1170 4142 26374
intro 26375
= 7 26184
imp 26377 89
all 26378
imp 26379 89
imp 26380 2787
imp 1120 26381
spec 26382 1 4142
mp 1120 26383 4142
mp 1169 26384 4142
mp 1170 4142 26385
intro 26386
mp 26144 26376 26387
intro 26388
dne 26389
intro 26390
intro 26391
gen 26392
intro 26393
intro 26394
intro 26395
gen 26396
gen 26397
mp 1200 26143 26398
intro 26399
imp 219 89
spec 589 1 4142
spec 588 5 26402
mp 26401 26403 4142
mp 201 4142 26404
intro 26405
dne 26406
intro 26407
gen 26408
gen 26409
mp 1163 26400 26410
intro 26411
= 18108 17
spec 23553 59 4142
* 394 69
= 26415 1
* 11356 5
= 26417 1
= 26417 64
refl 18107
law 26420
subst 26419 761 127 4142 26421
subst 26418 268 17 4142 26422
= 1 26417
* 394 70
= 20960 26425
* 5166 1
* 542 59
= 26427 26428
all 26429
spec 86 142 4142
spec 26430 5 26431
spec 26426 1 26432
subst 26424 18107 18108 26433 26421
subst 26416 18107 17 26423 26434
mp 26413 26414 26435
intro 26436
mp 23555 4142 26437
intro 26438
gen 26439
mp 271 4142 26440
intro 26441
dne 26442
mp 11913 4142 26443
intro 26444
gen 26445
mp 271 4142 26446
intro 26447
dne 26448
intro 26449
intro 26450
gen 26451
gen 26452
gen 26453
mp 1159 26412 26454
intro 26455
spec 107 845 4142
mp 1135 4142 26457
mp 1115 4142 4142
spec 196 1 4142
= 184 845
imp 26461 89
all 26462
imp 26463 89
imp 1120 201
imp 26464 26465
spec 7926 845 7927
spec 26466 1 26467
mp 1139 26468 4142
mp 1120 26469 4142
mp 195 26460 26470
intro 26471
dne 26472
intro 26473
intro 26474
gen 26475
mp 1142 26459 26476
intro 26477
mp 1145 26458 26478
intro 26479
intro 26480
gen 26481
mp 1150 26456 26482
intro 26483
= 8 845
imp 26485 89
all 26486
imp 26487 89
spec 228 845 24173
spec 281 845 21390
mp 1125 26490 4142
mp 26488 26489 26491
mp 1120 26492 4142
subst 1205 1 845 26493 12219
subst 1170 845 1 26494 4142
intro 26495
intro 26496
gen 26497
intro 26498
gen 26499
mp 1131 26484 26500
intro 26501
imp 729 446
imp 1097 26503
all 26504
all 26505
imp 729 26506
all 26507
imp 294 26508
all 26509
imp 558 446
imp 541 26511
all 26512
all 26513
imp 1068 26514
spec 26509 5 4142
mp 21286 26516 21304
spec 26515 1 26517
mp 1041 26518 4142
intro 26519
= 184 591
imp 26521 89
all 26522
imp 26523 89
imp 26524 26503
all 26525
all 26526
imp 13650 26527
all 26528
imp 453 26529
imp 26509 26530
all 26531
= 7 848
imp 26533 89
all 26534
imp 26535 89
+ 853 5
= 549 26537
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
imp 26536 26542
imp 26543 89
imp 1970 26511
all 26545
all 26546
imp 26544 26547
all 26548
imp 14561 26549
ind 26509
intro 14579
gen 26552
intro 26553
mp 26550 26551 26554
* 593 903
s 26556
= 7 26557
imp 26558 89
all 26559
imp 26560 89
* 1 26557
+ 26562 5
= 949 26563
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 26561 26568
imp 26569 89
imp 26570 89
all 26571
imp 13738 89
all 26573
imp 26574 89
= 4609 348
imp 26576 89
all 26577
imp 26578 89
imp 26579 89
imp 337 26580
imp 26581 89
imp 26582 89
all 26583
imp 26584 89
all 26585
spec 365 896 4142
spec 26586 720 26587
spec 26575 127 26588
imp 14763 89
all 26590
spec 19912 142 19925
= 127 394
imp 26593 89
* 3721 949
s 26595
= 3986 26596
imp 26597 89
all 26598
imp 26599 89
* 1 26596
+ 26601 394
= 956 26602
imp 26603 89
all 26604
imp 26605 89
imp 26606 89
imp 26600 26607
imp 26608 89
= 1071 26596
imp 26610 89
all 26611
imp 26612 89
+ 26601 1069
= 956 26614
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
imp 26613 26619
imp 26620 89
* 6133 956
s 26622
= 20133 26623
imp 26624 89
all 26625
imp 26626 89
* 1 26623
+ 26628 929
= 4609 26629
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 26627 26634
imp 26635 89
= 7 26623
imp 26637 89
all 26638
imp 26639 89
+ 26628 5
= 4609 26641
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 26640 26646
imp 26647 89
imp 26648 20158
imp 26636 26649
* 8053 4609
s 26651
= 184 26652
imp 26653 89
all 26654
imp 26655 89
* 1 26652
+ 26657 17
= 6705 26658
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 26656 26663
imp 26664 89
= 7 26652
imp 26666 89
all 26667
imp 26668 89
+ 26657 5
= 6705 26670
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
imp 26669 26675
imp 26676 89
imp 26677 119
imp 26665 26678
all 26679
spec 15291 593 15313
spec 26680 64 26681
spec 26650 142 26682
* 2078 949
s 26684
= 184 26685
imp 26686 89
all 26687
imp 26688 89
* 1 26685
+ 26690 17
= 956 26691
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
imp 26689 26696
imp 26697 89
= 13958 896
imp 26699 89
all 26700
imp 26701 89
* 2470 956
s 26703
= 695 26704
imp 26705 89
all 26706
imp 26707 89
* 1 26704
+ 26709 127
= 4609 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
imp 26708 26715
imp 26716 89
* 2470 903
s 26718
= 7 26719
imp 26720 89
all 26721
imp 26722 89
* 1 26719
+ 26724 5
= 949 26725
imp 26726 89
all 26727
imp 26728 89
imp 26729 89
imp 26723 26730
imp 26731 89
= 19524 26623
imp 26733 89
all 26734
imp 26735 89
+ 26628 7000
= 4609 26737
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
imp 26736 26742
imp 26743 89
imp 26732 26744
imp 26717 26745
imp 26702 26746
= 13971 903
imp 26748 89
all 26749
imp 26750 89
* 3713 4609
s 26752
= 184 26753
imp 26754 89
all 26755
imp 26756 89
* 1 26753
+ 26758 17
= 6705 26759
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
imp 26757 26764
imp 26765 89
* 3713 949
s 26767
= 7 26768
imp 26769 89
all 26770
imp 26771 89
* 1 26768
+ 26773 5
= 956 26774
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
imp 26772 26779
imp 26780 89
= 1071 26652
imp 26782 89
all 26783
imp 26784 89
+ 26657 1069
= 6705 26786
imp 26787 89
all 26788
imp 26789 89
imp 26790 89
imp 26785 26791
imp 26792 89
imp 26781 26793
imp 26766 26794
imp 26751 26795
all 26796
= 695 949
imp 26798 89
all 26799
imp 26800 89
* 313 956
s 26802
= 7 26803
imp 26804 89
all 26805
imp 26806 89
* 1 26803
+ 26808 5
= 4609 26809
imp 26810 89
all 26811
imp 26812 89
imp 26813 89
imp 26807 26814
imp 26815 89
= 1071 15219
imp 26817 89
all 26818
imp 26819 89
+ 15224 1069
= 8256 26821
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
imp 26820 26826
imp 26827 89
imp 26816 26828
imp 15036 26829
imp 26801 26830
all 26831
all 26832
spec 26833 394 4142
spec 26797 5 26834
spec 26747 1 26835
mp 16987 26836 4142
mp 26698 26837 4142
mp 14763 26838 4142
mp 26621 26683 26839
mp 26609 26840 4142
* 591 896
s 26842
= 695 26843
imp 26844 89
all 26845
imp 26846 89
* 1 26843
+ 26848 127
= 903 26849
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 26847 26854
imp 26855 89
imp 26570 446
imp 16936 26857
imp 13738 527
imp 2368 26859
all 26860
= 7 26704
imp 26862 89
all 26863
imp 26864 89
+ 26709 5
= 4609 26866
imp 26867 89
all 26868
imp 26869 89
imp 26870 89
imp 26865 26871
imp 26872 89
imp 13777 446
imp 2466 26874
all 26875
all 26876
imp 26873 26877
= 2669 720
imp 26879 89
all 26880
imp 26881 89
= 2669 2078
imp 26883 89
all 26884
imp 26885 89
imp 15074 15905
imp 12712 26887
= 12717 17
imp 26889 89
all 26890
imp 26891 89
imp 123 12721
imp 26892 26893
all 26894
spec 140 394 4142
spec 26895 593 26896
spec 26888 549 26897
spec 117 394 4142
mp 26886 26898 26899
mp 16987 26900 4142
mp 26882 4142 26901
spec 26878 5 26902
mp 26698 26903 4142
spec 26861 127 26904
spec 26858 17 26905
= 143 542
imp 26907 89
all 26908
imp 26909 89
spec 15116 394 15117
= 592 2078
imp 26912 89
all 26913
imp 26914 89
spec 15123 394 15124
mp 26915 26916 4142
mp 26910 26911 26917
mp 26594 26918 4142
mp 16932 26906 26919
mp 26856 26920 4142
mp 272 20609 26921
subst 2602 59 64 20582 26922
subst 2602 64 142 26841 26923
mp 1769 4142 26924
intro 26925
= 695 14750
imp 26927 89
all 26928
imp 26929 89
+ 14755 127
= 903 26931
imp 26932 89
all 26933
imp 26934 89
imp 26935 89
imp 26930 26936
imp 26937 89
= 592 26719
imp 26939 89
all 26940
imp 26941 89
+ 26724 142
= 949 26943
imp 26944 89
all 26945
imp 26946 89
imp 26947 89
imp 26942 26948
imp 26949 89
imp 26732 4530
imp 26950 26951
= 184 26768
imp 26953 89
all 26954
imp 26955 89
+ 26773 17
= 956 26957
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
imp 26956 26962
imp 26963 89
imp 26781 119
imp 26964 26965
all 26966
= 184 26803
imp 26968 89
all 26969
imp 26970 89
+ 26808 17
= 4609 26972
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 26971 26977
imp 26978 89
imp 26816 119
imp 26979 26980
all 26981
all 26982
= 6705 492
imp 26984 89
all 26985
imp 26986 89
imp 26987 89
imp 490 26988
imp 26989 89
= 6705 647
imp 26991 89
all 26992
imp 26993 89
imp 26994 89
imp 646 26995
imp 26996 89
imp 26997 119
imp 26990 26998
all 26999
all 27000
all 27001
spec 660 896 4142
spec 27002 720 27003
spec 26983 394 27004
spec 26967 17 27005
spec 26952 1 27006
= 592 20013
imp 27008 89
all 27009
imp 27010 89
+ 20018 142
= 949 27012
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 27011 27017
imp 27018 89
subst 27019 127 394 4142 4142
mp 26938 27007 27020
mp 14763 27021 4142
subst 1501 17 1 27022 6038
= 64 64
= 59 1069
imp 27025 89
spec 27026 5 4142
mp 27024 27027 20348
intro 27028
subst 944 64 142 26841 27029
subst 1777 1 17 27023 27030
mp 1769 4142 27031
intro 27032
mp 26594 26926 27033
intro 27034
dne 27035
mp 1769 4142 27036
intro 27037
gen 27038
mp 26591 26592 27039
intro 27040
dne 27041
mp 2806 4142 27042
intro 27043
gen 27044
mp 26572 26589 27045
intro 27046
dne 27047
intro 27048
intro 27049
gen 27050
gen 27051
intro 27052
gen 27053
intro 27054
intro 27055
gen 27056
mp 26532 26555 27057
mp 26510 26520 27058
intro 27059
intro 27060
intro 27061
gen 27062
gen 27063
gen 27064
gen 27065
gen 27066
gen 27067
mp 1110 26502 27068
intro 27069
imp 927 119
imp 912 27071
all 27072
all 27073
imp 393 27074
all 27075
= 695 14694
imp 27077 89
all 27078
imp 27079 89
+ 14699 127
= 720 27081
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
imp 27080 27086
imp 27087 89
= 7 10004
imp 27089 89
all 27090
imp 27091 89
* 1 10004
+ 27093 5
= 542 27094
imp 27095 89
all 27096
imp 27097 89
imp 27098 89
imp 27092 27099
imp 27100 89
imp 27101 768
imp 27088 27102
= 184 14731
imp 27104 89
all 27105
imp 27106 89
+ 14736 17
= 896 27108
imp 27109 89
all 27110
imp 27111 89
imp 27112 89
imp 27107 27113
imp 27114 89
* 593 542
s 27116
= 7 27117
imp 27118 89
all 27119
imp 27120 89
* 1 27117
+ 27122 5
= 549 27123
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27121 27128
imp 27129 89
imp 27130 119
imp 27115 27131
all 27132
spec 27075 17 4142
mp 19720 27134 19722
spec 27133 5 27135
spec 27103 1 27136
mp 891 27137 4142
mp 654 27138 4142
intro 27139
= 184 1888
imp 27141 89
all 27142
imp 27143 89
+ 1893 17
= 903 27145
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
imp 27144 27150
imp 27151 89
* 1072 549
s 27153
= 7 27154
imp 27155 89
all 27156
imp 27157 89
* 1 27154
+ 27159 5
= 720 27160
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
imp 27158 27165
imp 27166 89
imp 27167 119
imp 27152 27168
all 27169
all 27170
imp 786 27171
imp 27075 27172
all 27173
imp 26544 119
imp 19815 27175
all 27176
all 27177
imp 14841 27178
ind 27075
= 184 19755
imp 27181 89
all 27182
imp 27183 89
+ 19760 17
= 720 27185
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 27184 27190
imp 27191 89
imp 19768 119
imp 27192 27193
all 19829
imp 19907 119
imp 912 27196
all 27197
all 27198
= 949 492
imp 27200 89
all 27201
imp 27202 89
imp 27203 89
imp 490 27204
imp 27205 89
= 949 647
imp 27207 89
all 27208
imp 27209 89
imp 27210 89
imp 646 27211
imp 27212 89
imp 27213 119
imp 27206 27214
all 27215
all 27216
all 27217
spec 660 542 4142
spec 27218 394 27219
spec 27199 0 27220
spec 27195 1 27221
spec 27194 51 27222
mp 26544 27223 4142
mp 861 27224 4142
subst 1205 1 51 27225 12219
= 846 19802
imp 27227 89
all 27228
imp 27229 89
+ 19807 51
= 896 27231
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
imp 27230 27236
imp 27237 89
= 695 14811
imp 27239 89
all 27240
imp 27241 89
+ 14816 127
= 903 27243
imp 27244 89
all 27245
imp 27246 89
imp 27247 89
imp 27242 27248
imp 27249 89
imp 14824 768
imp 27250 27251
* 51 903
s 27253
= 184 27254
imp 27255 89
all 27256
imp 27257 89
* 1 27254
+ 27259 17
= 949 27260
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
imp 27258 27265
imp 27266 89
= 7 27254
imp 27268 89
all 27269
imp 27270 89
+ 27259 5
= 949 27272
imp 27273 89
all 27274
imp 27275 89
imp 27276 89
imp 27271 27277
imp 27278 89
imp 27279 119
imp 27267 27280
all 27281
= 184 20305
imp 27283 89
all 27284
imp 27285 89
+ 20310 17
= 956 27287
imp 27288 89
all 27289
imp 27290 89
imp 27291 89
imp 27286 27292
imp 27293 89
imp 20318 119
imp 27294 27295
all 27296
all 27297
= 4609 492
imp 27299 89
all 27300
imp 27301 89
imp 27302 89
imp 490 27303
imp 27304 89
= 4609 647
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 646 27310
imp 27311 89
imp 27312 119
imp 27305 27313
all 27314
all 27315
all 27316
spec 660 720 4142
spec 27317 549 27318
spec 27298 0 27319
spec 27282 5 27320
spec 27252 51 27321
mp 19815 27322 4142
mp 27238 27323 4142
subst 768 51 1 27226 27324
intro 27325
intro 27326
gen 27327
gen 27328
intro 27329
mp 27179 27180 27330
imp 14666 89
all 27332
spec 26575 17 26588
imp 20249 89
all 27335
spec 19912 127 19925
= 947 15196
imp 27338 89
all 27339
imp 27340 89
+ 15201 945
= 6705 27342
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 27341 27347
imp 27348 89
* 6133 949
s 27350
= 7 27351
imp 27352 89
all 27353
imp 27354 89
* 1 27351
+ 27356 5
= 956 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 27355 27362
imp 27363 89
imp 27364 89
imp 27349 27365
imp 27366 89
imp 27367 89
imp 944 27368
imp 27369 89
imp 27370 89
imp 941 27371
imp 27372 89
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
all 27377
= 184 14877
imp 27379 89
all 27380
imp 27381 89
+ 14882 17
= 956 27383
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
imp 27382 27388
imp 27389 89
= 695 14967
imp 27391 89
all 27392
imp 27393 89
+ 14972 127
= 4609 27395
imp 27396 89
all 27397
imp 27398 89
imp 27399 89
imp 27394 27400
imp 27401 89
s 1787
+ 27403 1
* 8053 6705
s 27405
= 27404 27406
imp 27407 89
all 27408
imp 27409 89
* 1 27406
+ 27411 1787
= 8256 27412
imp 27413 89
all 27414
imp 27415 89
imp 27416 89
imp 27410 27417
imp 27418 89
* 8053 956
s 27420
= 7 27421
imp 27422 89
all 27423
imp 27424 89
* 1 27421
+ 27426 5
= 4609 27427
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
imp 27425 27432
imp 27433 89
imp 27434 89
imp 27419 27435
imp 27436 89
imp 27437 89
imp 944 27438
imp 27439 89
imp 27440 89
imp 941 27441
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
all 27447
imp 27448 89
imp 20283 27449
imp 27402 27450
imp 20268 27451
= 13958 903
imp 27453 89
all 27454
imp 27455 89
* 2470 949
s 27457
= 7 27458
imp 27459 89
all 27460
imp 27461 89
* 1 27458
+ 27463 5
= 956 27464
imp 27465 89
all 27466
imp 27467 89
imp 27468 89
imp 27462 27469
imp 27470 89
* 8216 8256
s 27472
= 947 27473
imp 27474 89
all 27475
imp 27476 89
* 1 27473
+ 27478 945
= 15292 27479
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 27477 27484
imp 27485 89
* 8216 4609
s 27487
= 7 27488
imp 27489 89
all 27490
imp 27491 89
* 1 27488
+ 27493 5
= 6705 27494
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
imp 27492 27499
imp 27500 89
imp 27501 89
imp 27486 27502
imp 27503 89
imp 27504 89
imp 944 27505
imp 27506 89
imp 27507 89
imp 941 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27471 27516
imp 15194 27517
imp 27456 27518
all 27519
* 948 15292
s 27521
= 947 27522
imp 27523 89
all 27524
imp 27525 89
v n17
* 1 27522
+ 27528 945
= 27527 27529
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
imp 27526 27534
imp 27535 89
* 948 6705
s 27537
= 7 27538
imp 27539 89
all 27540
imp 27541 89
* 1 27538
+ 27543 5
= 8256 27544
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 27542 27549
imp 27550 89
imp 27551 89
imp 27536 27552
imp 27553 89
imp 27554 89
imp 944 27555
imp 27556 89
imp 27557 89
imp 941 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
imp 26816 27566
imp 15036 27567
imp 26801 27568
all 27569
all 27570
spec 27571 142 4142
spec 27520 5 27572
spec 27452 1 27573
mp 20234 27574 4142
mp 27390 27575 4142
mp 20249 27576 4142
= 142 127
= 394 142
= 945 1
= 929 1
= 3986 27351
imp 27582 89
all 27583
imp 27584 89
+ 27356 394
= 956 27586
imp 27587 89
all 27588
imp 27589 89
imp 27590 89
imp 27585 27591
imp 27592 89
= 184 27421
imp 27594 89
all 27595
imp 27596 89
+ 27426 17
= 4609 27598
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
imp 27597 27603
imp 27604 89
imp 27434 119
imp 27605 27606
= 184 27488
imp 27608 89
all 27609
imp 27610 89
+ 27493 17
= 6705 27612
imp 27613 89
all 27614
imp 27615 89
imp 27616 89
imp 27611 27617
imp 27618 89
imp 27501 119
imp 27619 27620
all 27621
spec 15291 2078 15313
spec 27622 1 27623
spec 27607 142 27624
mp 27364 27625 4142
mp 27593 27626 4142
spec 15444 1 15445
spec 841 17 27628
mp 944 27629 4142
mp 941 27630 4142
subst 27581 1 142 27627 27631
= 70 929
= 695 27458
imp 27634 89
all 27635
imp 27636 89
+ 27463 127
= 956 27638
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
imp 27637 27643
imp 27644 89
= 592 15004
imp 27646 89
all 27647
imp 27648 89
+ 15009 142
= 6705 27650
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 27649 27655
imp 27656 89
= 3986 15038
imp 27658 89
all 27659
imp 27660 89
+ 15043 394
= 8256 27662
imp 27663 89
all 27664
imp 27665 89
imp 27666 89
imp 27661 27667
imp 27668 89
* 3713 956
s 27670
= 7 27671
imp 27672 89
all 27673
imp 27674 89
* 1 27671
+ 27676 5
= 4609 27677
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
imp 27675 27682
imp 27683 89
imp 27684 12315
imp 27669 27685
* 6125 8256
s 27687
= 184 27688
imp 27689 89
all 27690
imp 27691 89
* 1 27688
+ 27693 17
= 15292 27694
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
imp 27692 27699
imp 27700 89
* 6125 4609
s 27702
= 7 27703
imp 27704 89
all 27705
imp 27706 89
* 1 27703
+ 27708 5
= 6705 27709
imp 27710 89
all 27711
imp 27712 89
imp 27713 89
imp 27707 27714
imp 27715 89
imp 27716 119
imp 27701 27717
all 27718
= 12708 903
imp 27720 89
all 27721
imp 27722 89
= 12717 3713
imp 27724 89
all 27725
imp 27726 89
= 13971 5
imp 27728 89
all 27729
imp 27730 89
imp 27731 12721
imp 27727 27732
= 15962 17
imp 27734 89
all 27735
imp 27736 89
= 15962 5
imp 27738 89
all 27739
imp 27740 89
imp 123 27741
imp 27737 27742
all 27743
spec 140 542 4142
spec 27744 2078 27745
spec 27733 896 27746
mp 12712 27747 12739
mp 27456 27748 4142
mp 27723 4142 27749
spec 27719 127 27750
spec 27686 17 27751
mp 27657 27752 4142
mp 27645 27753 4142
subst 3894 127 17 27754 6182
subst 27633 17 127 27755 16860
subst 27580 1069 142 27632 27756
= 4477 15196
imp 27758 89
all 27759
imp 27760 89
+ 15201 542
= 6705 27762
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
imp 27761 27767
imp 27768 89
= 13958 27406
imp 27770 89
all 27771
imp 27772 89
+ 27411 549
= 8256 27774
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 27773 27779
imp 27780 89
= 7 27406
imp 27782 89
all 27783
imp 27784 89
+ 27411 5
= 8256 27786
imp 27787 89
all 27788
imp 27789 89
imp 27790 89
imp 27785 27791
imp 27792 89
imp 27793 20428
imp 27781 27794
= 184 27473
imp 27796 89
all 27797
imp 27798 89
+ 27478 17
= 15292 27800
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
imp 27799 27805
imp 27806 89
= 7 27473
imp 27808 89
all 27809
imp 27810 89
+ 27478 5
= 15292 27812
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
imp 27811 27817
imp 27818 89
imp 27819 119
imp 27807 27820
all 27821
* 313 15292
s 27823
= 184 27824
imp 27825 89
all 27826
imp 27827 89
* 1 27824
+ 27829 17
= 27527 27830
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
imp 27828 27835
imp 27836 89
= 7 27824
imp 27838 89
all 27839
imp 27840 89
+ 27829 5
= 27527 27842
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
imp 27841 27847
imp 27848 89
imp 27849 119
imp 27837 27850
all 27851
all 27852
v n18
= 27854 492
imp 27855 89
all 27856
imp 27857 89
imp 27858 89
imp 490 27859
imp 27860 89
= 27854 647
imp 27862 89
all 27863
imp 27864 89
imp 27865 89
imp 646 27866
imp 27867 89
imp 27868 119
imp 27861 27869
all 27870
all 27871
all 27872
spec 660 4609 4142
spec 27873 956 27874
spec 27853 2078 27875
spec 27822 394 27876
spec 27795 7000 27877
mp 27769 27878 4142
mp 27349 27879 4142
subst 20428 7000 142 27757 27880
intro 27881
mp 27364 4142 4142
intro 27883
intro 27884
mp 27366 4142 27885
intro 27886
dne 27887
mp 27364 27882 27888
intro 27889
mp 27349 4142 4142
intro 27891
intro 27892
mp 27366 4142 27893
intro 27894
dne 27895
mp 27349 27890 27896
intro 27897
mp 27367 4142 4142
intro 27899
intro 27900
mp 27369 4142 27901
intro 27902
dne 27903
mp 27367 27898 27904
intro 27905
mp 944 4142 4142
intro 27907
intro 27908
mp 27369 4142 27909
intro 27910
dne 27911
mp 944 27906 27912
intro 27913
mp 27370 4142 4142
intro 27915
intro 27916
mp 27372 4142 27917
intro 27918
dne 27919
mp 27370 27914 27920
intro 27921
mp 941 4142 4142
intro 27923
intro 27924
mp 27372 4142 27925
intro 27926
dne 27927
mp 941 27922 27928
intro 27929
mp 27373 27930 4142
mp 27579 4142 27931
intro 27932
gen 27933
mp 27375 4142 27934
intro 27935
dne 27936
mp 27578 4142 27937
intro 27938
gen 27939
mp 27378 27577 27940
intro 27941
dne 27942
mp 12314 4142 27943
intro 27944
gen 27945
mp 27336 27337 27946
intro 27947
dne 27948
mp 37 4142 27949
intro 27950
gen 27951
mp 27333 27334 27952
intro 27953
dne 27954
intro 27955
intro 27956
gen 27957
gen 27958
intro 27959
intro 27960
gen 27961
mp 27174 27331 27962
mp 27076 27140 27963
intro 27964
intro 27965
intro 27966
intro 27967
intro 27968
gen 27969
gen 27970
gen 27971
gen 27972
gen 27973
gen 27974
gen 27975
mp 1013 27070 27976
intro 27977
= 161 1
= 161 1620
= 762 127
imp 27981 89
imp 760 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
imp 389 27987
imp 27988 89
imp 15430 27989
imp 27990 89
= 162 127
imp 27992 89
imp 760 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 389 27998
imp 27999 89
imp 21794 28000
imp 28001 89
imp 2675 780
= 25619 142
imp 28004 89
imp 6588 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
imp 4019 28010
imp 28011 89
imp 28003 28012
imp 28013 89
imp 2675 206
imp 6588 23692
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 4019 28020
imp 28021 89
imp 28015 28022
imp 28023 89
imp 28024 768
imp 28014 28025
imp 15600 781
= 23703 394
imp 28028 89
imp 6699 28029
imp 28030 89
imp 28031 89
all 28032
imp 28033 89
imp 21469 28034
imp 28035 89
imp 28027 28036
imp 28037 89
imp 15600 206
= 22038 394
imp 28040 89
imp 6699 28041
imp 28042 89
imp 28043 89
all 28044
imp 28045 89
imp 21469 28046
imp 28047 89
imp 28039 28048
imp 28049 89
imp 28050 119
imp 28038 28051
all 28052
= 787 542
imp 28054 89
imp 786 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 523 28060
imp 28061 89
imp 782 28062
imp 28063 89
= 800 542
imp 28065 89
imp 786 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 523 28071
imp 28072 89
imp 799 28073
imp 28074 89
imp 28075 119
imp 28064 28076
all 28077
all 28078
spec 816 17 4142
spec 28079 127 28080
spec 28053 5 28081
spec 28026 1 28082
mp 28002 28083 4142
+ 268 0
= 28085 17
imp 28086 89
imp 389 28087
imp 28088 89
imp 6588 23724
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 4019 28094
imp 28095 89
imp 2737 28096
imp 28097 89
imp 27984 28098
imp 28017 28038
all 28100
imp 21737 28064
all 28102
all 28103
spec 826 17 4142
spec 28104 127 28105
spec 28101 1 28106
spec 28099 0 28107
= 0 127
imp 28109 89
= 2 142
imp 28111 89
all 28112
imp 28113 89
spec 21408 127 21409
spec 112 127 4142
mp 28114 28115 28116
subst 206 0 127 4142 16397
mp 1713 4142 28118
intro 28119
mp 28110 28117 28120
mp 389 4142 28121
+ 761 0
= 28123 1
subst 21018 268 2246 18102 17771
+ 2246 0
add0 2246
law 28127
= 28123 6319
refl 28085
law 28130
subst 28129 268 2246 18102 28131
subst 28124 28126 2246 28128 28132
subst 28124 2246 268 28125 28133
subst 28124 268 17 4142 28134
mp 28086 28122 28135
intro 28136
mp 28089 28108 28137
mp 27991 28084 28138
subst 27980 5 1 28139 23479
subst 27979 268 17 4142 28140
mp 21084 4142 28141
intro 28142
= 9985 1
= 9984 1
= 9984 64
subst 3894 127 0 4142 6182
subst 28146 0 127 28147 9994
subst 28145 268 17 4142 28148
subst 28144 0 48 9995 9987
subst 28144 48 17 28149 28150
= 161 2552
subst 28152 127 0 4142 23479
subst 27979 9984 17 28151 28153
mp 21084 4142 28154
intro 28155
mp 2560 28143 28156
intro 28157
dne 28158
mp 21084 4142 28159
intro 28160
gen 28161
mp 271 4142 28162
intro 28163
dne 28164
intro 28165
intro 28166
gen 28167
gen 28168
gen 28169
mp 844 27978 28170
intro 28171
mp 782 4142 24040
spec 792 1 4142
mp 822 28174 4142
intro 28175
intro 28176
mp 795 28173 28177
intro 28178
intro 28179
gen 28180
gen 28181
gen 28182
gen 28183
mp 827 28172 28184
intro 28185
mp 523 21992 21415
mp 21802 4142 4142
intro 28188
intro 28189
mp 21804 4142 28190
intro 28191
dne 28192
mp 389 28193 28121
imp 12314 202
= 25619 542
imp 28196 89
imp 6588 28197
imp 28198 89
imp 27578 769
imp 28200 89
imp 28199 28201
imp 22023 28202
spec 22049 17 22107
spec 28203 1 28204
mp 22018 28205 4142
mp 21798 28206 4142
mp 12314 4142 4142
intro 28208
intro 28209
mp 28195 28207 28210
intro 28211
dne 28212
intro 28213
mp 21795 4142 4142
intro 28215
intro 28216
mp 21797 4142 28217
intro 28218
dne 28219
mp 21795 28214 28220
intro 28221
mp 21797 4142 20387
intro 28223
dne 28224
mp 760 28222 28225
intro 28226
mp 21798 28227 4142
mp 12314 4142 28228
intro 28229
gen 28230
mp 21800 28194 28231
intro 28232
dne 28233
intro 28234
mp 788 28235 22165
intro 28236
mp 786 28237 22173
intro 28238
mp 791 28239 4142
mp 37 4142 28240
intro 28241
gen 28242
mp 793 28187 28243
intro 28244
dne 28245
mp 119 4142 28246
intro 28247
mp 799 4142 4142
intro 28249
intro 28250
mp 810 4142 28251
intro 28252
dne 28253
mp 780 28254 4142
subst 1205 1 0 28255 12219
mp 797 4142 16365
intro 28257
dne 28258
mp 780 28259 4142
subst 768 0 1 28256 28260
mp 119 4142 28261
intro 28262
mp 1760 28248 28263
intro 28264
dne 28265
intro 28266
intro 28267
gen 28268
gen 28269
gen 28270
gen 28271
mp 817 28186 28272
intro 28273
= 394 208
imp 28275 89
all 28276
spec 367 142 4142
= 246 313
imp 28279 89
all 28280
imp 28281 89
= 246 591
imp 28283 89
all 28284
imp 28285 89
imp 12731 259
imp 28286 28287
spec 4930 183 4931
spec 28288 142 28289
spec 24027 17 24028
mp 14841 28291 14863
mp 28282 28290 28292
intro 22120
intro 28294
mp 755 4142 28295
intro 28296
dne 28297
mp 750 28293 28298
mp 4019 28278 28299
= 142 17
imp 767 89
imp 28301 28302
imp 28303 89
= 592 6
imp 28305 89
all 28306
imp 28307 89
* 208 142
+ 28309 127
= 28310 542
imp 28311 89
imp 28308 28312
imp 28313 89
+ 10031 5
= 28315 542
imp 28316 89
imp 188 28317
imp 28318 89
= 8 542
imp 28320 89
all 28321
imp 28322 89
imp 28323 16854
imp 7804 28324
spec 229 142 4142
spec 28325 17 28326
+ 10035 17
= 28328 549
+ 58 142
= 28330 549
imp 28331 393
imp 28329 28332
imp 24693 28333
= 592 313
imp 28335 89
all 28336
imp 28337 89
* 183 5
+ 28339 127
= 28340 720
+ 24074 394
= 28342 720
imp 28343 219
imp 28341 28344
imp 28338 28345
all 28346
= 3986 591
imp 28348 89
all 28349
imp 28350 89
+ 9957 142
= 28352 896
= 617 896
imp 28354 219
imp 28353 28355
imp 28351 28356
all 28357
all 28358
= 599 903
= 602 903
imp 28361 219
imp 28360 28362
imp 597 28363
all 28364
all 28365
all 28366
= 599 949
= 602 949
imp 28369 219
imp 28368 28370
imp 597 28371
all 28372
all 28373
all 28374
all 28375
spec 611 542 4142
spec 28376 1 28377
spec 28367 5 28378
spec 28359 127 28379
spec 28347 17 28380
spec 28334 142 28381
mp 188 28382 4142
mp 28316 28383 4142
mp 28311 28384 4142
mp 15655 28327 28385
= 3986 183
imp 28387 89
all 28388
imp 28389 89
+ 1912 142
= 28391 549
+ 58 17
= 28393 549
imp 28394 28323
imp 28392 28395
imp 28390 28396
= 4477 313
imp 28398 89
all 28399
imp 28400 89
+ 28339 394
= 28402 720
+ 24074 127
= 28404 720
imp 28405 219
imp 28403 28406
imp 28401 28407
all 28408
= 13958 591
imp 28410 89
all 28411
imp 28412 89
+ 9957 542
= 28414 896
imp 28415 28355
imp 28413 28416
all 28417
all 28418
spec 28367 127 28378
spec 28419 5 28420
spec 28409 142 28421
spec 28397 17 28422
mp 28308 28423 4142
mp 28311 28424 4142
mp 28316 28425 4142
mp 16060 28386 28426
mp 28301 4142 28427
+ 28309 5
= 28310 28429
= 11110 42
imp 28431 28301
= 10813 13
imp 28433 22043
all 28434
spec 46 127 4142
spec 28435 5 28436
spec 28432 28309 28437
= 28391 1
= 28328 28393
subst 4664 142 17 28427 5072
refl 28315
law 28442
subst 28440 17 142 28441 28443
= 1 28328
subst 28445 28315 542 4142 28443
subst 13999 28315 28429 28444 28446
subst 28439 542 28429 28447 4142
mp 28430 28438 28448
mp 767 28428 28449
intro 28450
intro 28451
mp 28316 4142 4142
intro 28453
intro 28454
mp 28318 4142 28455
intro 28456
dne 28457
mp 28316 28452 28458
intro 28459
mp 188 4142 4142
intro 28461
intro 28462
mp 28318 4142 28463
intro 28464
dne 28465
mp 188 28460 28466
intro 28467
+ 2246 17
= 28469 549
imp 28470 89
imp 7923 28471
imp 28472 89
subst 28473 394 208 4142 4142
mp 28319 28468 28474
intro 28475
mp 28311 4142 4142
intro 28477
intro 28478
mp 28313 4142 28479
intro 28480
dne 28481
mp 28311 28476 28482
intro 28483
mp 28308 4142 4142
intro 28485
intro 28486
mp 28313 4142 28487
intro 28488
dne 28489
mp 28308 28484 28490
intro 28491
+ 11725 142
= 28493 549
imp 28494 89
imp 14855 28495
imp 28496 89
subst 28497 394 208 4142 4142
mp 28314 28492 28498
mp 28304 4142 28499
intro 28500
gen 28501
mp 28277 28300 28502
intro 28503
dne 28504
intro 28505
intro 28506
gen 28507
gen 28508
gen 28509
gen 28510
gen 28511
gen 28512
mp 779 28274 28513
intro 28514
imp 393 298
imp 259 28516
all 28517
+ 394 17
+ 28519 1
= 28520 5
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
imp 28518 28525
imp 28526 89
imp 28527 89
imp 259 28528
imp 28529 89
imp 28530 89
all 28531
+ 10168 1
= 28533 5
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
imp 301 28538
imp 28539 89
imp 28540 89
imp 259 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
spec 311 128 4142
spec 28546 5 28547
imp 2021 355
imp 2199 28549
all 28550
all 28551
imp 28552 89
imp 2269 28553
imp 28554 89
imp 28555 89
all 28556
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
imp 729 680
imp 713 28562
all 28563
all 28564
imp 28565 89
all 28566
imp 15587 298
imp 259 28568
all 28569
imp 2021 680
imp 2199 28571
all 28572
all 28573
imp 28574 89
all 28575
imp 28576 89
imp 7804 28577
imp 28570 28578
imp 259 28579
imp 13691 680
imp 541 28581
all 28582
all 28583
imp 28584 89
all 28585
imp 28586 89
imp 15905 28587
imp 301 28588
imp 259 28589
all 28590
= 949 551
imp 28592 89
all 28593
imp 28594 89
imp 28595 89
imp 548 28596
imp 28597 89
imp 28598 680
imp 541 28599
all 28600
all 28601
imp 28602 89
all 28603
imp 28604 89
imp 12721 28605
imp 301 28606
imp 259 28607
all 28608
all 28609
spec 693 142 4142
spec 28610 127 28611
spec 28591 17 28612
spec 28580 1 28613
mp 259 28614 4142
mp 28518 28615 4142
= 2518 28519
imp 28617 89
all 28618
imp 28619 89
= 2669 10168
imp 28621 89
all 28622
imp 28623 89
imp 28537 7804
imp 28624 28625
imp 123 15905
imp 15815 28627
all 28628
spec 140 142 4142
spec 28629 10882 28630
spec 28626 1 28631
= 10882 10882
spec 28618 5 4142
refl 10882
law 28635
mp 28633 28634 28636
intro 28637
mp 28620 28632 28638
mp 28524 28639 4142
mp 14921 28616 28640
imp 13691 355
imp 2368 28642
all 28643
all 28644
imp 28645 89
imp 5124 28646
imp 28647 89
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
all 28652
imp 28653 89
s 25484
= 592 28655
imp 28656 89
all 28657
imp 28658 89
* 1 28655
+ 28660 142
= 5 28661
imp 28662 89
all 28663
imp 28664 89
imp 28665 89
imp 28659 28666
imp 28667 89
= 142 1034
imp 28669 89
all 28670
imp 28671 89
imp 28672 89
imp 1032 28673
imp 28674 89
= 127 1034
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
imp 1032 28680
imp 28681 89
imp 28675 28682
imp 2199 28683
all 28684
all 28685
imp 28686 89
imp 28668 28687
imp 28688 89
imp 28689 89
all 28690
imp 15587 446
imp 259 28692
all 28693
imp 28323 527
imp 259 28695
all 28696
* 2078 142
s 28698
= 184 28699
imp 28700 89
all 28701
imp 28702 89
* 1 28699
+ 28704 17
= 5 28705
imp 28706 89
all 28707
imp 28708 89
imp 28709 89
imp 28703 28710
imp 28711 89
= 394 551
imp 28713 89
all 28714
imp 28715 89
imp 28716 89
imp 548 28717
imp 28718 89
imp 28719 565
imp 2368 28720
all 28721
all 28722
imp 28723 89
imp 28712 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
imp 294 28729
imp 28697 28730
imp 523 28731
imp 294 398
imp 259 28733
all 28734
= 5 12847
imp 28736 89
all 28737
imp 28738 89
imp 28739 89
imp 12846 28740
imp 28741 89
= 542 722
imp 28743 89
all 28744
imp 28745 89
imp 28746 89
imp 719 28747
imp 28748 89
= 127 722
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
imp 719 28754
imp 28755 89
imp 28749 28756
imp 541 28757
all 28758
all 28759
imp 28760 89
imp 28742 28761
imp 28762 89
imp 28763 89
all 28764
imp 28765 89
imp 393 28766
imp 28735 28767
imp 389 28768
all 28769
spec 581 1 4142
spec 580 5 28771
spec 28770 127 28772
spec 28732 17 28773
mp 255 28774 4142
mp 28694 28775 4142
= 28533 17
imp 28777 89
all 28778
imp 28779 89
= 128 10168
imp 28781 89
all 28782
imp 28783 89
= 143 10171
imp 28785 89
all 28786
imp 28787 89
+ 10171 1
= 28789 5
imp 28790 89
all 28791
imp 28792 89
imp 28793 665
imp 28788 28794
spec 14924 28519 14925
spec 28795 5 28796
+ 17 394
= 28798 28519
spec 28782 394 4142
spec 5081 394 5082
mp 28799 28800 28801
intro 28802
mp 28784 28797 28803
mp 28780 28804 4142
mp 132 28776 28805
imp 13714 355
imp 2466 28807
all 28808
all 28809
imp 28810 89
imp 5148 28811
imp 28812 89
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
spec 28817 1 4142
imp 2021 28682
imp 2199 28821
all 28822
all 28823
imp 28824 89
imp 28668 28825
imp 28826 89
spec 28649 17 4142
mp 28668 4142 4142
= 394 1061
imp 28830 89
all 28831
imp 28832 89
imp 28833 89
imp 1060 28834
imp 28835 89
= 142 1061
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 1060 28841
imp 28842 89
imp 28836 28843
imp 12716 28844
= 394 722
imp 28846 89
all 28847
imp 28848 89
imp 28849 89
imp 719 28850
imp 28851 89
imp 28749 28852
imp 2466 28853
all 28854
spec 28855 5 4142
spec 28845 1 28856
mp 2199 28857 4142
imp 19907 28836
imp 12716 28859
imp 13714 28749
imp 2466 28861
all 28862
spec 28863 5 4142
spec 28860 1 28864
mp 2199 28865 4142
mp 2021 28866 4142
mp 28675 28858 28867
intro 28868
intro 28869
gen 28870
gen 28871
mp 28824 28829 28872
intro 28873
mp 28827 28828 28874
intro 28875
mp 28651 28820 28876
intro 28877
intro 28878
mp 28686 4142 4142
intro 28880
intro 28881
mp 28688 4142 28882
intro 28883
dne 28884
mp 28686 28879 28885
intro 28886
intro 28829
intro 28888
mp 28688 4142 28889
intro 28890
dne 28891
mp 28668 28887 28892
intro 28893
mp 28689 28894 4142
mp 28819 4142 28895
intro 28896
gen 28897
mp 28691 28806 28898
intro 28899
dne 28900
mp 28654 4142 28901
intro 28902
gen 28903
mp 28567 28641 28904
intro 28905
dne 28906
intro 28907
mp 28524 4142 4142
intro 28909
intro 28910
mp 28526 4142 28911
intro 28912
dne 28913
mp 28524 28908 28914
intro 28915
mp 28518 4142 4142
intro 28917
intro 28918
mp 28526 4142 28919
intro 28920
dne 28921
mp 28518 28916 28922
intro 28923
mp 28527 4142 4142
intro 28925
intro 28926
mp 28529 4142 28927
intro 28928
dne 28929
mp 28527 28924 28930
intro 28931
mp 259 4142 4142
intro 28933
intro 28934
mp 28529 4142 28935
intro 28936
dne 28937
mp 259 28932 28938
intro 28939
mp 28530 28940 4142
mp 28561 4142 28941
intro 28942
gen 28943
mp 28532 28548 28944
intro 28945
dne 28946
gen 28947
gen 28948
gen 28949
gen 28950
mp 746 28515 28951
intro 28952
imp 729 28682
imp 1097 28954
all 28955
all 28956
imp 28957 89
all 28958
imp 28959 89
imp 294 28960
all 28961
spec 28961 5 4142
mp 21286 28963 21304
intro 28964
imp 26524 28954
all 28966
all 28967
imp 28968 89
all 28969
imp 28970 89
imp 453 28971
imp 28961 28972
all 28973
imp 1970 681
all 28975
all 28976
imp 28977 89
all 28978
imp 28979 89
imp 14561 28980
ind 28961
imp 1041 14399
imp 1970 28983
all 28984
all 28985
spec 28978 0 4142
mp 28986 28987 14579
intro 28988
intro 28989
mp 28981 28982 28990
mp 294 4142 4142
= 184 593
imp 28993 89
all 28994
imp 28995 89
imp 2021 565
imp 28996 28997
all 28998
all 28999
imp 29000 89
all 29001
imp 29002 89
imp 1068 89
all 29004
imp 729 89
all 29006
imp 29007 89
= 896 348
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
imp 337 29013
imp 29014 89
imp 29015 89
all 29016
imp 29017 89
all 29018
spec 365 394 4142
spec 29019 142 29020
spec 29008 5 29021
imp 13691 28756
imp 2082 29023
all 29024
all 29025
imp 29026 89
all 29027
imp 29028 89
= 184 10004
imp 29030 89
all 29031
imp 29032 89
+ 27093 17
= 5 29034
imp 29035 89
all 29036
imp 29037 89
imp 29038 89
imp 29033 29039
imp 29040 89
imp 28852 28756
imp 713 29042
all 29043
all 29044
imp 29045 89
imp 29041 29046
imp 29047 89
imp 29048 89
all 29049
imp 15587 1777
imp 259 29051
all 29052
= 184 27117
imp 29054 89
all 29055
imp 29056 89
+ 27122 17
= 5 29058
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
imp 29057 29063
imp 29064 89
= 542 2014
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
imp 2012 29070
imp 29071 89
= 127 2014
imp 29073 89
all 29074
imp 29075 89
imp 29076 89
imp 2012 29077
imp 29078 89
imp 29072 29079
imp 2199 29080
all 29081
all 29082
imp 29083 89
imp 29065 29084
imp 29085 89
imp 29086 89
all 29087
imp 29088 89
imp 15587 29089
imp 29053 29090
imp 4019 29091
imp 294 3081
imp 259 29093
all 29094
= 5 19319
imp 29096 89
all 29097
imp 29098 89
imp 29099 89
imp 19318 29100
imp 29101 89
= 549 13684
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
imp 13682 29107
imp 29108 89
= 127 13684
imp 29110 89
all 29111
imp 29112 89
imp 29113 89
imp 13682 29114
imp 29115 89
imp 29109 29116
imp 541 29117
all 29118
all 29119
imp 29120 89
imp 29102 29121
imp 29122 89
imp 29123 89
all 29124
imp 29125 89
imp 28323 29126
imp 29095 29127
imp 21469 29128
all 29129
= 720 551
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
imp 548 29135
imp 29136 89
imp 29137 565
imp 541 29138
all 29139
all 29140
imp 29141 89
imp 537 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 294 29147
imp 530 29148
imp 523 29149
all 29150
all 29151
spec 581 5 4142
spec 29152 127 29153
spec 29130 17 29154
spec 29092 1 29155
mp 389 29156 4142
= 8 549
imp 29158 89
all 29159
imp 29160 89
imp 29161 1777
imp 259 29162
spec 29163 1 4142
mp 259 29164 4142
imp 14921 123
imp 21380 29166
spec 140 1 4142
spec 139 127 29168
spec 29167 394 29169
mp 393 29170 4142
mp 26910 29171 4142
mp 28323 29165 29172
intro 29173
intro 29174
gen 29175
mp 401 29157 29176
= 12708 142
imp 29178 89
all 29179
imp 29180 89
imp 12721 123
imp 13853 29182
spec 139 542 29168
spec 29183 127 29184
= 8 720
imp 29186 89
all 29187
imp 29188 89
imp 14707 29189
= 8 896
imp 29191 89
all 29192
imp 29193 89
imp 2021 29194
all 29195
= 8 903
imp 29197 89
all 29198
imp 29199 89
imp 19307 29200
all 29201
all 29202
spec 586 542 4142
spec 29203 394 29204
spec 29196 17 29205
spec 29190 1 29206
mp 1068 29207 4142
mp 29161 29185 29208
mp 29181 29209 4142
mp 393 29177 29210
imp 13714 29079
imp 3191 29212
all 29213
all 29214
imp 29215 89
all 29216
imp 29217 89
spec 29216 1 4142
= 5 394
imp 29220 89
= 695 549
imp 29222 89
all 29223
imp 29224 89
= 542 19387
imp 29226 89
all 29227
imp 29228 89
imp 29229 89
imp 19386 29230
imp 29231 89
= 142 19387
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
imp 19386 29237
imp 29238 89
imp 29232 29239
imp 29225 29240
= 394 13684
imp 29242 89
all 29243
imp 29244 89
imp 29245 89
imp 13682 29246
imp 29247 89
imp 29109 29248
imp 2368 29249
all 29250
spec 29251 5 4142
spec 29241 1 29252
mp 713 29253 4142
imp 19856 29232
imp 29225 29255
imp 13738 29109
imp 2368 29257
all 29258
spec 29259 5 4142
spec 29256 1 29260
mp 713 29261 4142
mp 13691 29262 4142
mp 28852 29254 29263
intro 29264
spec 13855 394 13856
spec 13862 394 13863
mp 2082 29267 4142
mp 21385 29266 29268
mp 29221 29269 4142
mp 713 29265 29270
mp 28756 4142 29271
intro 29272
= 184 19932
imp 29274 89
all 29275
imp 29276 89
+ 19937 17
= 142 29278
imp 29279 89
all 29280
imp 29281 89
imp 29282 89
imp 29277 29283
imp 29284 89
subst 1399 5 394 4142 6003
* 2470 720
s 29287
= 7 29288
imp 29289 89
all 29290
imp 29291 89
* 1 29288
+ 29293 5
= 142 29294
imp 29295 89
all 29296
imp 29297 89
imp 29298 89
imp 29292 29299
imp 29300 89
= 592 14750
imp 29302 89
all 29303
imp 29304 89
+ 14755 142
= 903 29306
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
imp 29305 29311
imp 29312 89
= 3986 26719
imp 29314 89
all 29315
imp 29316 89
+ 26724 394
= 949 29318
imp 29319 89
all 29320
imp 29321 89
imp 29322 89
imp 29317 29323
imp 29324 89
imp 26732 12315
imp 29325 29326
spec 26967 127 27005
spec 29327 1 29328
mp 29313 29329 4142
mp 14763 29330 4142
subst 29301 127 1 29331 4142
intro 29332
= 184 20013
imp 29334 89
all 29335
imp 29336 89
+ 20018 17
= 949 29338
imp 29339 89
all 29340
imp 29341 89
imp 29342 89
imp 29337 29343
imp 29344 89
subst 4671 394 5 29286 20457
subst 29345 5 394 29346 4142
mp 14763 29333 29347
subst 29285 394 5 29286 29348
mp 28756 4142 29349
intro 29350
mp 29221 29273 29351
intro 29352
dne 29353
intro 29354
intro 29355
gen 29356
gen 29357
mp 29026 29219 29358
intro 29359
intro 29360
mp 29045 4142 4142
intro 29362
intro 29363
mp 29047 4142 29364
intro 29365
dne 29366
mp 29045 29361 29367
intro 29368
mp 29041 4142 4142
intro 29370
intro 29371
mp 29047 4142 29372
intro 29373
dne 29374
mp 29041 29369 29375
intro 29376
mp 29048 29377 4142
mp 29218 4142 29378
intro 29379
gen 29380
mp 29050 29211 29381
intro 29382
dne 29383
mp 29029 4142 29384
intro 29385
gen 29386
mp 29005 29022 29387
intro 29388
dne 29389
mp 29003 4142 29390
intro 29391
gen 29392
mp 28959 28992 29393
intro 29394
dne 29395
intro 29396
imp 201 123
imp 25894 29398
spec 139 208 29168
spec 29399 17 29400
mp 117 29401 7932
mp 453 29402 4142
mp 294 29397 29403
intro 29404
intro 29405
gen 29406
mp 28974 28991 29407
mp 28962 28965 29408
intro 29409
intro 29410
intro 29411
gen 29412
gen 29413
gen 29414
gen 29415
mp 694 28953 29416
intro 29417
+ 500 5
= 29419 394
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
imp 646 29424
imp 29425 89
+ 500 17
= 29427 394
imp 29428 89
all 29429
imp 29430 89
imp 29431 89
imp 490 29432
imp 29433 89
= 695 10004
imp 29435 89
all 29436
imp 29437 89
* 10004 1
+ 29439 127
= 29440 542
imp 29441 89
all 29442
imp 29443 89
imp 29444 89
imp 29438 29445
imp 29446 89
+ 29439 5
= 29448 542
imp 29449 89
all 29450
imp 29451 89
imp 29452 89
imp 27092 29453
imp 29454 89
imp 29455 768
imp 29447 29456
* 27117 1
+ 29458 17
= 29459 549
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
imp 29057 29464
imp 29465 89
+ 29458 5
= 29467 549
imp 29468 89
all 29469
imp 29470 89
imp 29471 89
imp 27121 29472
imp 29473 89
imp 29474 119
imp 29466 29475
all 29476
= 617 720
imp 29478 89
all 29479
imp 29480 89
imp 29481 89
imp 616 29482
imp 29483 89
= 319 720
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
imp 317 29489
imp 29490 89
imp 29491 119
imp 29484 29492
all 29493
all 29494
spec 636 142 4142
spec 29495 332 29496
spec 29477 5 29497
spec 29457 1 29498
imp 27101 29455
* 544 1
+ 29501 5
= 29502 549
imp 29503 89
all 29504
imp 29505 89
imp 29506 89
imp 548 29507
imp 29508 89
imp 558 29509
all 29510
= 720 348
imp 29512 89
all 29513
imp 29514 89
imp 29515 89
imp 337 29516
imp 29517 89
= 339 720
imp 29519 89
all 29520
imp 29521 89
imp 29522 89
imp 337 29523
imp 29524 89
imp 29518 29525
all 29526
all 29527
spec 641 142 4142
spec 29528 127 29529
spec 29511 17 29530
spec 29500 5 29531
mp 499 29532 4142
mp 29434 29499 29533
spec 29500 1 29531
mp 654 29535 4142
mp 29426 29534 29536
intro 29537
intro 29538
gen 29539
gen 29540
gen 29541
gen 29542
gen 29543
mp 661 29418 29544
intro 29545
mp 337 4142 4142
intro 29547
intro 29548
mp 354 4142 29549
intro 29550
dne 29551
mp 337 4142 29552
mp 352 4142 4142
intro 29554
intro 29555
mp 354 4142 29556
intro 29557
dne 29558
spec 29429 1 4142
* 458 5
+ 29561 17
= 29562 1
subst 4664 142 348 4142 5072
= 29562 42
= 500 491
spec 66 333 4142
spec 29566 1 29567
refl 339
law 29569
subst 29565 338 347 29568 29570
subst 29563 348 142 29564 29571
mp 340 29560 29572
intro 29573
mp 29431 4142 29574
intro 29575
gen 29576
mp 351 29559 29577
intro 29578
dne 29579
mp 343 29553 29580
intro 29581
intro 29582
gen 29583
gen 29584
gen 29585
gen 29586
mp 642 29546 29587
intro 29588
imp 603 89
all 29590
+ 598 17
= 599 29592
= 11110 5080
imp 29594 27578
spec 28435 17 28436
spec 29595 598 29596
+ 12460 142
= 29598 1
* 593 1
+ 29600 127
+ 12460 127
= 29601 29602
= 695 593
imp 29604 89
all 29605
imp 29606 89
+ 2219 127
= 29608 542
+ 29600 142
= 29610 542
imp 29611 219
imp 29609 29612
imp 26915 29613
= 3986 2470
imp 29615 89
all 29616
imp 29617 89
+ 2372 142
= 29619 549
* 2078 1
+ 29621 394
= 29622 549
imp 29623 219
imp 29620 29624
imp 29618 29625
all 29626
= 4477 3713
imp 29628 89
all 29629
imp 29630 89
+ 2471 394
= 29632 720
* 2470 1
+ 29634 17
= 29635 720
imp 29636 219
imp 29633 29637
imp 29631 29638
all 29639
all 29640
= 592 6125
imp 29642 89
all 29643
imp 29644 89
+ 4776 127
= 29646 896
* 3713 1
+ 29648 17
= 29649 896
imp 29650 219
imp 29647 29651
imp 29645 29652
all 29653
all 29654
all 29655
all 28367
spec 611 394 4142
spec 29657 142 29658
spec 29656 17 29659
spec 29641 127 29660
spec 29627 1 29661
spec 29614 5 29662
mp 29607 29663 4142
mp 603 29664 4142
mp 600 29665 4142
mp 123 24206 29666
= 3986 2078
imp 29668 89
all 29669
imp 29670 89
= 29598 542
= 29601 542
imp 29673 294
imp 29672 29674
imp 29671 29675
= 4477 2470
imp 29677 89
all 29678
imp 29679 89
+ 2372 394
= 29681 549
+ 29621 142
= 29683 549
imp 29684 219
imp 29682 29685
imp 29680 29686
all 29687
= 13958 3713
imp 29689 89
all 29690
imp 29691 89
+ 2471 542
= 29693 720
imp 29694 29637
imp 29692 29695
all 29696
all 29697
spec 29656 127 29659
spec 29698 17 29699
spec 29688 5 29700
spec 29676 1 29701
mp 597 29702 4142
mp 600 29703 4142
mp 603 29704 4142
mp 219 29667 29705
subst 1399 5 1 29706 6003
subst 1205 1 5 29707 12219
refl 29592
law 29709
subst 29603 5 1 29708 29710
= 1 29608
refl 602
law 29713
subst 29712 602 394 4142 29714
subst 20428 602 29592 29711 29715
subst 29599 394 29592 29716 4142
mp 29593 29597 29717
mp 12314 4142 29718
intro 29719
gen 29720
mp 29591 4142 29721
intro 29722
dne 29723
mp 37 4142 29724
intro 29725
gen 29726
mp 620 4142 29727
intro 29728
dne 29729
intro 29730
mp 628 4142 4142
intro 29732
intro 29733
mp 630 4142 29734
intro 29735
dne 29736
mp 628 29731 29737
intro 29738
mp 317 4142 4142
intro 29740
intro 29741
mp 630 4142 29742
intro 29743
dne 29744
mp 317 29739 29745
intro 29746
mp 631 29747 4142
intro 29748
mp 621 4142 4142
intro 29750
intro 29751
mp 623 4142 29752
intro 29753
dne 29754
mp 621 29749 29755
intro 29756
intro 24113
intro 29758
mp 623 4142 29759
intro 29760
dne 29761
mp 616 29757 29762
intro 29763
mp 624 29764 4142
intro 29765
intro 29766
gen 29767
gen 29768
gen 29769
gen 29770
mp 637 29589 29771
intro 29772
s 29598
+ 29774 1
= 29775 29598
imp 29776 89
all 29777
imp 29778 89
spec 196 599 4142
+ 29608 1
= 29781 29598
imp 29782 89
all 29783
imp 29784 89
= 29775 29608
imp 29786 89
all 29787
imp 29788 89
+ 12908 394
s 29790
+ 29791 1
+ 24610 142
= 29792 29793
imp 29794 89
all 29795
imp 29796 89
+ 29793 1
= 29798 5
imp 29799 89
all 29800
imp 29801 89
= 29792 5
imp 29803 89
all 29804
imp 29805 89
imp 29802 29806
imp 29797 29807
* 2470 142
+ 29809 542
s 29810
+ 29811 1
= 29812 17
imp 29813 89
all 29814
imp 29815 89
= 29812 5
imp 29817 89
all 29818
imp 29819 89
imp 123 29820
imp 29816 29821
all 29822
s 599
spec 140 29824 4142
spec 29823 602 29825
spec 29808 599 29826
+ 12460 593
+ 29828 1
= 29829 29608
imp 29830 89
all 29831
imp 29832 89
= 29775 29828
imp 29834 89
all 29835
imp 29836 89
+ 12908 2078
= 29792 29838
imp 29839 89
all 29840
imp 29841 89
+ 29838 1
= 29843 5
imp 29844 89
all 29845
imp 29846 89
imp 29847 29806
imp 29842 29848
+ 598 591
spec 29823 29850 29825
spec 29849 602 29851
+ 12460 591
+ 29853 1
= 29854 29828
imp 29855 89
all 29856
imp 29857 89
= 29775 29853
imp 29859 89
all 29860
imp 29861 89
+ 12908 593
= 29792 29863
imp 29864 89
all 29865
imp 29866 89
+ 29863 1
= 29868 5
imp 29869 89
all 29870
imp 29871 89
imp 29872 29806
imp 29867 29873
+ 598 313
spec 29823 29875 29825
spec 29874 29850 29876
= 29824 29875
= 29774 1
imp 29879 29806
spec 125 29824 4142
spec 29880 29875 29881
= 1 29853
addS 598 127
law 29884
refl 29875
law 29886
subst 29883 29875 29824 29885 29887
mp 29878 29882 29888
mp 29862 29877 29889
= 24598 12460
imp 29891 89
all 29892
imp 29893 89
+ 12908 1
= 29895 12908
imp 29896 89
all 29897
imp 29898 89
+ 12908 5
= 29868 29900
imp 29901 89
all 29902
imp 29903 89
imp 14855 29904
imp 29899 29905
+ 29809 1
= 29907 29809
imp 29908 89
all 29909
imp 29910 89
+ 29809 17
+ 29912 1
+ 29809 5
= 29913 29914
imp 29915 89
all 29916
imp 29917 89
imp 123 29918
imp 29911 29919
all 29920
+ 14060 1
= 29922 127
imp 29923 89
all 29924
imp 29925 89
+ 14060 17
+ 29927 1
= 29928 150
imp 29929 89
all 29930
imp 29931 89
imp 123 29932
imp 29926 29933
all 29934
all 29935
spec 159 598 4142
spec 29936 598 29937
spec 29921 313 29938
spec 29906 591 29939
spec 107 598 4142
mp 29894 29940 29941
mp 597 29942 4142
mp 29858 29890 29943
mp 29837 29852 29944
+ 2219 1
= 29946 29608
imp 29947 89
all 29948
imp 29949 89
= 29829 2219
imp 29951 89
all 29952
imp 29953 89
= 29843 24610
imp 29955 89
all 29956
imp 29957 89
= 24611 5
imp 29959 89
all 29960
imp 29961 89
imp 29962 29847
imp 29958 29963
+ 29809 2470
+ 29965 1
= 29966 17
imp 29967 89
all 29968
imp 29969 89
= 29966 5
imp 29971 89
all 29972
imp 29973 89
imp 123 29974
imp 29970 29975
all 29976
spec 140 29850 4142
spec 29977 601 29978
spec 29964 602 29979
* 593 183
+ 29981 1
= 29982 2219
imp 29983 89
all 29984
imp 29985 89
= 29829 29981
imp 29987 89
all 29988
imp 29989 89
* 2078 313
= 29843 29991
imp 29992 89
all 29993
imp 29994 89
+ 29991 1
= 29996 5
imp 29997 89
all 29998
imp 29999 89
imp 30000 29847
imp 29995 30001
* 591 6
spec 29977 30003 29978
spec 30002 601 30004
= 29850 30003
= 29828 1
imp 30007 29847
spec 125 29850 4142
spec 30008 30003 30009
= 1 29981
mulS 591 5
law 30012
refl 30003
law 30014
subst 30011 30003 29850 30013 30015
mp 30006 30010 30016
mp 29990 30005 30017
= 29996 2372
imp 30019 89
all 30020
imp 30021 89
imp 7923 30022
imp 12907 30023
= 13958 2470
imp 30025 89
all 30026
imp 30027 89
= 25748 2471
imp 30029 89
all 30030
imp 30031 89
imp 123 30032
imp 30028 30033
all 30034
= 13971 127
imp 30036 89
all 30037
imp 30038 89
* 3713 17
+ 30040 1
= 30041 163
imp 30042 89
all 30043
imp 30044 89
imp 123 30045
imp 30039 30046
all 30047
all 30048
spec 172 591 4142
spec 30049 591 30050
spec 30035 6 30051
spec 30024 1 30052
mp 12903 30053 12946
mp 201 30054 4142
mp 29986 30018 30055
mp 29954 29980 30056
= 602 602
spec 29948 17 4142
mp 30058 30059 29714
intro 30060
mp 29950 30057 30061
mp 29833 29945 30062
mp 29789 29827 30063
= 602 599
= 29608 1
imp 30066 29802
spec 125 602 4142
spec 30067 599 30068
= 1 29598
refl 599
law 30071
subst 30070 599 394 4142 30072
subst 30066 394 599 30073 4142
mp 30065 30069 30074
mp 29785 30064 30075
mp 29779 29780 30076
intro 30077
mp 201 30078 26404
intro 30079
dne 30080
intro 30081
intro 30082
intro 30083
gen 30084
gen 30085
gen 30086
gen 30087
gen 30088
gen 30089
mp 612 29773 30090
intro 30091
mp 219 25150 23805
imp 768 136
spec 125 5 4142
spec 30094 1 30095
subst 1205 1 5 4142 12219
mp 119 30096 30097
mp 123 4142 30098
intro 30099
mp 1321 30093 30100
intro 30101
gen 30102
gen 30103
mp 590 30092 30104
intro 30105
+ 5 347
= 30107 142
spec 21378 347 4142
* 5 458
+ 17 30110
= 30111 1
spec 4945 347 4946
subst 30112 348 142 29564 30113
mp 30108 30109 30114
intro 30115
mp 21380 4142 30116
intro 30117
gen 30118
mp 351 29559 30119
intro 30120
dne 30121
intro 30122
gen 30123
gen 30124
gen 30125
gen 30126
mp 587 30106 30127
intro 30128
* 1913 1
* 10004 17
s 30131
= 30130 30132
imp 30133 89
all 30134
imp 30135 89
imp 786 30136
all 30137
imp 30138 89
all 30139
imp 219 398
imp 259 30141
all 30142
* 19695 1
* 878 17
s 30145
= 30144 30146
imp 30147 89
all 30148
imp 30149 89
imp 453 30150
all 30151
imp 30152 89
all 30153
imp 30154 89
imp 30143 30155
imp 389 30156
spec 472 17 4142
spec 30157 5 30158
mp 523 30159 4142
mp 530 30160 4142
+ 27093 127
= 5 30162
imp 30163 89
all 30164
imp 30165 89
imp 30166 89
imp 29438 30167
imp 30168 89
imp 729 28756
imp 713 30170
all 30171
all 30172
imp 30173 89
imp 30169 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
s 29561
* 457 394
+ 30181 17
* 30180 30182
+ 394 30183
= 30184 492
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
imp 490 30189
imp 30190 89
* 27117 127
s 30192
* 27116 549
+ 30194 142
* 30193 30195
+ 549 30196
= 30197 551
imp 30198 89
all 30199
imp 30200 89
imp 30201 89
imp 548 30202
imp 30203 89
imp 558 30204
imp 541 30205
all 30206
all 30207
imp 30208 89
imp 30191 30209
imp 30210 89
s 338
* 332 142
+ 30213 5
* 30212 30214
+ 142 30215
spec 30177 30216 4142
= 25 457
imp 30218 89
all 30219
imp 30220 89
spec 24698 332 24699
= 143 457
imp 30223 89
all 30224
imp 30225 89
imp 14921 136
imp 16060 30227
all 14913
spec 140 5 4142
spec 30229 127 30230
spec 30228 332 30231
mp 15583 30232 4142
+ 862 1
= 30234 457
imp 30235 89
all 30236
imp 30237 89
= 143 862
imp 30239 89
all 30240
imp 30241 89
= 2518 1014
imp 30243 89
all 30244
imp 30245 89
+ 1014 1
= 30247 5
imp 30248 89
all 30249
imp 30250 89
imp 30251 14921
imp 30246 30252
spec 20055 5086 20056
spec 30253 332 30254
= 127 5086
spec 23676 5086 23677
= 1 862
spec 56 127 4142
refl 5086
law 30260
subst 30258 5086 127 30259 30261
mp 30256 30257 30262
mp 30242 30255 30263
= 30247 598
imp 30265 89
all 30266
imp 30267 89
imp 14921 30268
imp 28286 30269
= 246 593
imp 30271 89
all 30272
imp 30273 89
+ 5084 1
= 30275 2219
imp 30276 89
all 30277
imp 30278 89
imp 123 30279
imp 30274 30280
all 30281
= 30275 163
imp 30283 89
all 30284
imp 30285 89
imp 123 30286
imp 523 30287
all 30288
all 30289
spec 172 51 4142
spec 30290 183 30291
spec 30282 127 30292
spec 30270 127 30293
spec 250 17 4142
mp 28282 30294 30295
spec 107 127 4142
mp 24933 30296 30297
mp 30238 30264 30298
mp 30226 30233 30299
mp 30221 30222 30300
mp 490 4142 30301
* 1 30214
+ 30303 142
* 30304 333
+ 30305 5
= 30216 30306
spec 30186 30304 4142
s 500
* 30309 30182
+ 394 30310
* 1 30182
+ 30312 394
* 30313 458
+ 30314 17
= 30311 30315
s 29439
* 10003 542
+ 30318 5
* 30317 30319
+ 542 30320
* 1 30319
+ 30322 542
* 30323 10004
+ 30324 5
= 30321 30325
all 30326
s 29458
* 27116 17
+ 30329 5
* 30328 30330
+ 17 30331
* 1 30330
+ 30333 17
* 30334 27117
+ 30335 5
= 30332 30336
all 30337
all 30338
spec 485 332 4142
spec 30339 142 30340
spec 30327 5 30341
spec 30316 1 30342
mp 30307 30308 30343
intro 30344
mp 30188 30302 30345
intro 30346
mp 30191 4142 30347
= 29501 30196
imp 30349 89
all 30350
imp 30351 89
* 914 1
= 30353 5
imp 30354 89
all 30355
imp 30356 89
+ 720 5
= 30358 19319
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 19318 30363
imp 30364 89
imp 30357 30365
imp 19326 30366
+ 30318 127
* 30132 30368
= 184 19328
imp 30370 89
all 30371
imp 30372 89
+ 19333 17
= 896 30374
imp 30375 89
all 30376
imp 30377 89
imp 30378 89
imp 30373 30379
imp 30380 89
* 19328 1
= 30382 5
imp 30383 89
all 30384
imp 30385 89
+ 896 5
= 30387 30374
imp 30388 89
all 30389
imp 30390 89
imp 30391 89
imp 30373 30392
imp 30393 89
imp 30386 30394
imp 30381 30395
all 30396
* 898 1
= 30398 5
imp 30399 89
all 30400
imp 30401 89
+ 903 5
= 30403 905
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
imp 902 30408
imp 30409 89
imp 30402 30410
imp 912 30411
all 30412
all 30413
+ 949 5
= 30415 492
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
imp 490 30420
imp 30421 89
imp 504 30422
imp 27206 30423
all 30424
all 30425
all 30426
spec 518 542 4142
spec 30427 394 30428
spec 30414 5 30429
spec 30397 1 30430
spec 30367 30369 30431
mp 558 30432 4142
= 29501 30193
imp 30434 89
all 30435
imp 30436 89
* 2078 549
s 30438
* 30439 142
s 30440
= 30353 30441
imp 30442 89
all 30443
imp 30444 89
* 30441 5
= 30353 30446
imp 30447 89
all 30448
imp 30449 89
imp 30445 30450
= 30382 17
imp 30452 89
all 30453
imp 30454 89
= 30382 69
imp 30456 89
all 30457
imp 30458 89
imp 30455 30459
all 30460
spec 279 1913 4142
spec 30461 30132 30462
spec 30451 30368 30463
* 19669 1
= 30465 30441
imp 30466 89
all 30467
imp 30468 89
imp 6588 30469
spec 30470 5 4142
mp 541 30471 4142
mp 30437 30464 30472
mp 30352 30433 30473
intro 30474
intro 30475
gen 30476
gen 30477
mp 30208 30348 30478
intro 30479
mp 30211 30217 30480
intro 30481
mp 30179 4142 30482
intro 30483
gen 30484
mp 30140 30161 30485
intro 30486
dne 30487
intro 30488
intro 30489
intro 30490
gen 30491
gen 30492
gen 30493
gen 30494
mp 582 30129 30495
intro 30496
mp 490 4142 4142
intro 30498
intro 30499
mp 498 4142 30500
intro 30501
dne 30502
mp 490 4142 30503
mp 496 4142 4142
intro 30505
intro 30506
mp 498 4142 30507
intro 30508
dne 30509
+ 542 17
= 30511 30162
imp 30512 89
all 30513
imp 30514 89
= 29439 17
imp 30516 89
all 30517
+ 27122 142
= 10598 30519
imp 30520 89
all 30521
imp 30522 89
* 8 10004
+ 30524 127
= 30511 30525
spec 30521 8 4142
* 18 27117
+ 30528 142
= 5080 30529
* 5 10004
+ 30531 127
subst 4743 542 30532 4142 9206
* 17 27117
+ 30534 142
+ 30535 1
= 30536 30529
* 27117 5
= 1 30538
refl 29439
law 30540
subst 30539 29439 17 4142 30541
subst 1501 17 29439 30542 6038
+ 30535 30538
= 30544 1
* 1 5028
* 5 5028
+ 1971 127
+ 30547 30548
+ 5 30549
+ 11725 30550
+ 30546 30551
+ 1 30552
= 1 30529
= 30529 1
+ 30547 1971
+ 5 30556
+ 11725 30557
+ 30546 30558
+ 1 30559
+ 30560 127
* 5 8349
* 17 8349
+ 30563 18499
+ 17 30564
+ 2126 30565
+ 30562 30566
+ 5 30567
+ 30568 142
= 30569 1
+ 30559 127
+ 1 30571
+ 30567 142
+ 5 30573
= 30574 8
= 30573 1
+ 30558 127
+ 30546 30577
+ 30566 142
+ 30562 30579
+ 30562 1
= 30580 30581
= 30579 1
+ 30557 127
+ 11725 30584
+ 30565 142
+ 2126 30586
+ 2126 1
= 30587 30588
= 30586 1
+ 30556 127
+ 5 30591
+ 30564 142
+ 17 30593
= 30594 25
+ 30564 1
+ 18499 1
+ 30563 30597
= 30596 30598
* 542 549
* 127 30600
+ 30601 5
+ 30602 1
+ 30601 8
= 30603 30604
all 30605
spec 23 30547 4142
spec 30606 1971 30607
spec 30599 127 30608
refl 30592
law 30610
subst 30595 30591 30549 30609 30611
+ 30565 1
+ 17 30596
= 30613 30614
spec 26241 30556 26242
spec 30615 127 30616
subst 30590 30592 30550 30612 30617
refl 30585
law 30619
subst 30589 30584 30550 30618 30620
+ 30566 1
+ 2126 30613
= 30622 30623
+ 16821 5
+ 30625 1
+ 16821 8
= 30626 30627
all 30628
spec 23 11725 4142
spec 30629 30557 30630
spec 30624 127 30631
subst 30583 30585 30551 30621 30632
refl 30578
law 30634
subst 30582 30577 30551 30633 30635
+ 30567 1
+ 30562 30622
= 30637 30638
* 17 30600
+ 30640 5
+ 30641 1
+ 30640 8
= 30642 30643
all 30644
spec 23 30546 4142
spec 30645 30558 30646
spec 30639 127 30647
subst 30576 30578 30552 30636 30648
refl 30572
law 30650
subst 30575 30571 30552 30649 30651
+ 30568 1
+ 5 30637
= 30653 30654
spec 22 30559 7454
spec 30655 127 30656
subst 30570 30572 30553 30652 30657
= 30529 11110
= 30528 1
+ 5028 394
+ 51 30661
* 13 30662
+ 8349 542
+ 51 30664
* 5330 30665
= 30666 1
+ 30546 11725
+ 1 30668
+ 30669 30557
+ 30562 2126
+ 5 30671
+ 30672 30565
= 30673 1
+ 30668 30557
+ 1 30675
+ 30671 30565
+ 5 30677
= 30678 8
+ 30671 1
+ 30562 30588
= 30680 30681
spec 30645 11725 30646
spec 30682 30557 30683
refl 30676
law 30685
subst 30679 30675 30559 30684 30686
+ 30672 1
+ 5 30680
= 30688 30689
spec 22 30668 7454
spec 30690 30557 30691
subst 30674 30676 30560 30687 30692
* 1 30662
* 5 30662
+ 30694 30695
* 5 30665
* 17 30665
+ 30697 30698
= 30699 1
+ 30669 30695
+ 30672 30698
= 30702 30688
= 30698 1
* 5 30661
+ 6249 30705
* 17 30664
+ 20679 30707
= 30708 1
+ 5 30705
+ 17 30707
= 30711 25
+ 8349 1
* 17 30713
+ 30563 70
= 30714 30715
* 127 8
+ 163 268
= 30717 30718
all 30719
spec 74 5 4142
spec 30720 5028 30721
spec 30716 394 30722
refl 30710
law 30724
subst 30712 30705 30556 30723 30725
+ 1 30707
= 30708 30727
refl 30706
law 30729
subst 30728 6249 5 17933 30730
subst 30709 30710 30557 30726 30731
* 17 246
+ 20679 70
= 30733 30734
spec 30720 51 30721
spec 30735 30661 30736
subst 30704 30706 30557 30732 30737
refl 30701
law 30739
subst 30703 30695 30557 30738 30740
+ 1 30698
= 30699 30742
= 30697 1
* 1 30661
+ 52 30745
* 5 30664
+ 6249 30747
= 30748 1
+ 1 30745
+ 5 30747
= 30751 8
* 5 30713
+ 30562 59
= 30753 30754
spec 73 5028 6260
spec 30755 394 30756
refl 30750
law 30758
subst 30752 30745 30668 30757 30759
+ 1 30747
= 30748 30761
refl 30746
law 30763
subst 30762 52 1 6253 30764
subst 30749 30750 30669 30760 30765
spec 6259 30661 6261
subst 30744 30746 30669 30766 30767
refl 30696
law 30769
subst 30743 30694 30669 30768 30770
subst 30700 30701 30670 30741 30771
* 5330 1
+ 59 70
= 30773 30774
spec 80 1 4142
spec 79 5 30776
spec 30775 30662 30777
subst 30667 30696 30670 30772 30778
subst 30667 30670 30560 30693 30779
* 13 10004
* 5330 27117
= 30782 30773
= 27117 1
+ 30661 51
+ 30664 51
= 30786 1
+ 51 394
+ 5028 30788
+ 8349 246
+ 51 30713
= 30790 30791
+ 30600 8
+ 30600 1
+ 5 30794
= 30793 30795
all 30796
spec 34 5028 4142
spec 30797 51 30798
spec 30792 394 30799
+ 5028 10872
+ 542 51
+ 8349 30802
= 30803 30713
spec 23190 51 23191
refl 30801
law 30806
subst 30804 10872 30788 30805 30807
+ 30664 1
+ 8349 2669
= 30809 30810
+ 30600 5
+ 30812 1
= 30813 30793
all 30814
spec 23 5028 4142
spec 30815 394 30816
spec 30811 51 30817
subst 30787 30801 30789 30808 30818
subst 30787 30789 30662 30800 30819
s 30661
= 1 30786
+ 30661 0
s 30823
+ 30664 0
s 30825
= 30826 208
add0 30661
law 30828
refl 30824
law 30830
subst 30827 30823 30661 30829 30831
addS 30661 0
law 30833
subst 30787 30824 30821 30832 30834
refl 30785
law 30836
subst 30822 30785 30821 30835 30837
= 27117 208
= 27116 1
* 10858 394
* 30788 542
= 30842 1
+ 394 5028
spec 23190 5028 23191
+ 1014 5028
+ 847 8349
+ 1 8349
= 30847 30848
spec 56 394 4142
refl 30846
law 30851
subst 30849 1014 394 30850 30852
* 30788 1
+ 55 1588
= 30854 30855
spec 5100 142 5101
spec 30856 394 30857
subst 30843 30846 30844 30853 30858
subst 30843 30844 30661 30845 30859
= 27116 17990
= 593 1
= 1 10872
= 10872 1
= 10337 208
add0 142
law 30866
refl 25705
law 30868
subst 30865 25704 142 30867 30869
addS 142 0
law 30871
subst 30864 25705 591 30870 30872
refl 10870
law 30874
subst 30863 10870 591 30873 30875
subst 30862 10870 10858 10875 30876
refl 10003
law 30878
subst 30861 591 10858 30877 30879
subst 30840 30841 30661 30860 30880
refl 10004
law 30882
subst 30839 10003 30661 30881 30883
subst 30784 30821 30785 30838 30884
subst 30784 30785 30662 30820 30885
refl 30781
law 30887
subst 30783 10004 30662 30886 30888
= 30528 27122
refl 30524
law 30891
subst 30890 8 13 6381 30892
subst 30660 30781 30663 30889 30893
subst 30660 30663 30560 30780 30894
refl 30525
law 30896
subst 30659 30524 30560 30895 30897
subst 30555 30561 30553 30658 30898
subst 30554 30525 30553 30899 30897
+ 30550 30669
+ 18499 142
+ 30563 30902
+ 17 30903
+ 30904 30672
= 30905 1
+ 11725 30549
+ 30546 30907
+ 1 30908
+ 5 30909
+ 2126 30903
+ 30562 30911
+ 5 30912
+ 17 30913
= 30914 1
+ 5 30908
+ 1 30916
+ 17 30912
+ 5 30918
= 30919 8
= 30918 1
+ 5 30907
+ 30546 30922
+ 17 30911
+ 30562 30924
= 30925 30581
+ 17 30588
+ 2126 25
= 30927 30928
spec 6218 11725 6219
spec 30929 30549 30930
refl 30923
law 30932
subst 30926 30922 30551 30931 30933
+ 17 30581
+ 30562 25
= 30935 30936
spec 6218 30546 6219
spec 30937 30907 30938
subst 30921 30923 30552 30934 30939
refl 30917
law 30941
subst 30920 30916 30552 30940 30942
spec 32 30908 6220
subst 30915 30917 30553 30943 30944
+ 30549 30669
+ 5 30946
+ 30903 30672
+ 17 30948
= 30949 25
= 30948 1
+ 11725 30548
+ 30546 30952
+ 1 30953
+ 30547 30954
+ 2126 30902
+ 30562 30956
+ 5 30957
+ 30563 30958
= 30959 1
+ 30547 30953
+ 1 30961
+ 30563 30957
+ 5 30963
= 30964 8
= 30963 1
+ 30547 30952
+ 30546 30967
+ 30563 30956
+ 30562 30969
= 30970 30581
+ 30563 30588
+ 30563 1
+ 2126 30973
= 30972 30974
+ 30601 1
+ 5 30976
= 30604 30977
all 30978
spec 34 30547 4142
spec 30979 11725 30980
spec 30975 30548 30981
refl 30968
law 30983
subst 30971 30967 30907 30982 30984
+ 30563 30581
+ 30562 30973
= 30986 30987
spec 30979 30546 30980
spec 30988 30952 30989
subst 30966 30968 30908 30985 30990
refl 30962
law 30992
subst 30965 30961 30908 30991 30993
+ 30563 8
+ 5 30973
= 30995 30996
spec 30979 1 30980
spec 30997 30953 30998
subst 30960 30962 30909 30994 30999
+ 30548 30669
+ 30547 31001
+ 30902 30672
+ 30563 31003
= 31004 30973
= 31003 1
+ 11725 127
+ 30546 31007
+ 1 31008
+ 1971 31009
+ 2126 142
+ 30562 31011
+ 5 31012
+ 18499 31013
= 31014 1
+ 1971 31008
+ 1 31016
+ 18499 31012
+ 5 31018
= 31019 8
= 31018 1
+ 1971 31007
+ 30546 31022
+ 18499 31011
+ 30562 31024
= 31025 30581
+ 18499 30588
+ 2126 30597
= 31027 31028
+ 5705 8
+ 5705 1
+ 5 31031
= 31030 31032
all 31033
spec 34 1971 4142
spec 31034 11725 31035
spec 31029 127 31036
refl 31023
law 31038
subst 31026 31022 30952 31037 31039
+ 18499 30581
+ 30562 30597
= 31041 31042
spec 31034 30546 31035
spec 31043 31007 31044
subst 31021 31023 30953 31040 31045
refl 31017
law 31047
subst 31020 31016 30953 31046 31048
+ 18499 8
+ 5 30597
= 31050 31051
spec 31034 1 31035
spec 31052 31008 31053
subst 31015 31017 30954 31049 31054
+ 127 30669
+ 1971 31056
+ 142 30672
+ 18499 31058
= 31059 30597
= 31058 1
+ 127 30668
+ 1 31062
+ 142 30671
+ 5 31064
= 31065 8
= 31064 1
+ 127 11725
+ 30546 31068
+ 142 2126
+ 30562 31070
= 31071 30581
spec 11111 11725 11112
refl 31069
law 31074
subst 31072 31068 31007 31073 31075
+ 142 30581
+ 30562 143
= 31077 31078
spec 11123 30546 11124
spec 31079 11725 31080
subst 31067 31069 31008 31076 31081
refl 31063
law 31083
subst 31066 31062 31008 31082 31084
spec 11123 1 11124
spec 10865 30668 31086
subst 31061 31063 31009 31085 31087
refl 31057
law 31089
subst 31060 31056 31009 31088 31090
+ 30902 1
+ 18499 143
= 31092 31093
+ 5705 5
+ 31095 1
= 31096 31030
all 31097
spec 23 1971 4142
spec 31098 127 31099
spec 31094 30669 31100
subst 31006 31057 31010 31091 31101
subst 31006 31010 30954 31055 31102
refl 31002
law 31104
subst 31005 31001 30954 31103 31105
+ 30903 1
+ 30563 31092
= 31107 31108
spec 30606 30548 30607
spec 31109 30669 31110
subst 30951 31002 30955 31106 31111
subst 30951 30955 30909 31000 31112
refl 30947
law 31114
subst 30950 30946 30909 31113 31115
+ 30904 1
+ 17 31107
= 31117 31118
spec 26241 30549 26242
spec 31119 30669 31120
subst 30906 30947 30910 31116 31121
subst 30906 30910 30553 30945 31122
+ 30550 29439
+ 30904 30538
= 31125 31117
= 30538 1
* 30662 1
* 30665 5
= 31129 1
* 30661 1
+ 55 31131
* 30664 5
+ 1952 31133
= 31134 1
+ 1 31131
+ 5 31133
= 31137 8
= 31133 1
+ 21146 1588
* 8349 5
+ 31141 5166
= 31142 1
+ 30546 1588
+ 30562 5166
= 31145 30581
= 2719 17990
spec 66 394 4142
spec 31147 1 31148
refl 31144
law 31150
subst 31146 1588 11725 31149 31151
= 31142 23825
= 31141 1
* 142 11725
* 394 2126
= 31156 1
* 7416 394
* 1971 1
* 5 1588
= 31159 31160
spec 85 142 18098
spec 31161 394 31162
* 1620 394
* 1586 542
= 31165 17990
spec 11726 1 11727
refl 31164
law 31168
subst 31166 1620 7416 31167 31169
= 1 31165
spec 26430 1 26431
spec 18112 394 31172
subst 31171 31164 31155 31173 31169
subst 31157 31164 31158 31170 31174
subst 31157 31158 30546 31163 31175
* 394 5166
= 31177 1588
refl 21147
law 31179
subst 31178 1588 11725 31149 31180
* 8349 1
* 394 2719
= 31182 31183
spec 26430 394 26431
spec 31184 1 31185
subst 31154 21147 31155 31181 31186
subst 31154 31155 30546 31176 31187
refl 31140
law 31189
subst 31153 21146 30546 31188 31190
subst 31143 31144 30668 31152 31191
* 30664 1
+ 31182 2719
= 31193 31194
* 30812 1
* 30600 1
+ 31197 59
= 31196 31198
all 31199
spec 80 5028 4142
spec 31200 394 31201
spec 31195 1 31202
subst 31139 31140 30668 31192 31203
refl 31136
law 31205
subst 31138 31131 30668 31204 31206
+ 1 31133
= 31134 31208
refl 31132
law 31210
subst 31209 55 1 25410 31211
subst 31135 31136 30669 31207 31212
* 30665 1
+ 55 31193
= 31214 31215
spec 5100 30661 5101
spec 31216 1 31217
subst 31130 31132 30669 31213 31218
= 30538 64
subst 31220 10004 30662 30886 30541
subst 31127 31128 30669 31219 31221
refl 31124
law 31223
subst 31126 29439 30669 31222 31224
+ 1 30538
= 30544 31226
= 30535 1
= 30535 11110
= 30534 1
= 30534 70
refl 30531
law 31232
subst 31231 10004 30662 30886 31233
subst 31230 30695 30557 30738 31234
refl 30532
law 31236
subst 31229 30531 30557 31235 31237
subst 31228 30584 30550 30618 31238
+ 30532 29439
refl 31240
law 31241
subst 31227 30532 30550 31239 31242
subst 30545 31124 30901 31225 31243
subst 30545 30901 30553 31123 31244
subst 30545 30553 30525 30900 31245
subst 30537 29439 17 30543 31246
subst 30530 30532 542 30533 31247
mp 30526 30527 31248
intro 31249
mp 30523 4142 31250
intro 31251
gen 31252
mp 30518 4142 31253
intro 31254
dne 31255
mp 30515 4142 31256
intro 31257
gen 31258
mp 495 30510 31259
intro 31260
dne 31261
mp 509 30504 31262
intro 31263
intro 31264
intro 31265
gen 31266
gen 31267
gen 31268
gen 31269
gen 31270
mp 519 30497 31271
intro 31272
* 696 752
+ 127 31274
= 31275 1
* 1 7000
* 17 24774
* 1 31278
+ 17 929
+ 5 31280
+ 31279 31281
+ 21198 31282
+ 31277 31283
+ 64 31284
* 5 752
+ 31286 127
* 31287 591
+ 31288 17
= 1 31289
= 31289 1
+ 31279 31280
+ 21198 31292
+ 31277 31293
+ 64 31294
+ 31295 5
* 5 945
* 127 24822
* 5 31298
+ 127 3373
+ 31299 31300
+ 21107 31301
+ 31297 31302
+ 1069 31303
+ 31304 17
= 31305 1
+ 31294 5
+ 64 31307
+ 31303 17
+ 1069 31309
= 31310 6354
= 31309 1
+ 31293 5
+ 31277 31313
+ 31302 17
+ 31297 31315
+ 31297 1
= 31316 31317
= 31315 1
+ 31292 5
+ 21198 31320
+ 31301 17
+ 21107 31322
+ 21107 1
= 31323 31324
= 31322 1
+ 31280 5
+ 31279 31327
+ 31300 17
+ 31299 31329
+ 31299 1
= 31330 31331
= 31329 1
+ 5 929
+ 17 31334
+ 127 25
+ 17 128
= 31336 31337
spec 10866 5 10867
spec 31338 929 31339
+ 17 6396
+ 3373 17
+ 127 31342
= 31343 128
+ 3373 1
+ 1 3373
= 31345 31346
spec 15 929 4142
spec 31347 5 31348
refl 31341
law 31350
subst 31344 6396 31334 31349 31351
+ 31300 1
+ 127 31345
= 31353 31354
spec 10885 929 10886
spec 31355 5 31356
subst 31333 31341 31335 31352 31357
subst 31333 31335 31281 31340 31358
refl 31328
law 31360
subst 31332 31327 31281 31359 31361
+ 31301 1
+ 31299 31353
= 31363 31364
* 142 24914
* 17 31366
+ 31367 5
+ 31368 1
+ 31367 8
= 31369 31370
all 31371
spec 23 31279 4142
spec 31372 31280 31373
spec 31365 5 31374
subst 31326 31328 31282 31362 31375
refl 31321
law 31377
subst 31325 31320 31282 31376 31378
+ 31302 1
+ 21107 31363
= 31380 31381
* 17 5028
+ 31383 5
+ 31384 1
+ 31383 8
= 31385 31386
all 31387
spec 23 21198 4142
spec 31388 31292 31389
spec 31382 5 31390
subst 31319 31321 31283 31379 31391
refl 31314
law 31393
subst 31318 31313 31283 31392 31394
+ 31303 1
+ 31297 31380
= 31396 31397
* 17 2086
+ 31399 5
+ 31400 1
+ 31399 8
= 31401 31402
all 31403
spec 23 31277 4142
spec 31404 31293 31405
spec 31398 5 31406
subst 31312 31314 31284 31395 31407
refl 31308
law 31409
subst 31311 31307 31284 31408 31410
+ 31304 1
+ 1069 31396
= 31412 31413
spec 6399 31294 6400
spec 31414 5 31415
subst 31306 31308 31285 31411 31416
= 31289 42
= 31288 1
+ 21198 17
+ 64 31420
* 31421 10807
+ 21107 127
+ 1069 31423
* 31424 10858
= 31425 1
+ 64 31277
+ 31427 31293
+ 1069 31297
+ 31429 1
+ 1069 31317
= 31430 31431
spec 6399 31277 6400
spec 31432 31293 31433
* 64 10807
* 31420 10807
+ 31435 31436
* 1069 10858
* 31423 10858
+ 31438 31439
= 31440 1
+ 31427 31436
+ 31429 31439
= 31443 31430
= 31439 1
+ 21198 31279
+ 31446 31280
+ 21107 31299
+ 31448 1
+ 21107 31331
= 31449 31450
spec 31388 31279 31389
spec 31451 31280 31452
* 21198 10807
* 17 10807
+ 31454 31455
* 21107 10858
* 127 10858
+ 31457 31458
= 31459 1
+ 31446 31455
+ 31448 31458
= 31462 31449
= 31458 1
+ 20679 929
* 127 51
+ 31466 3373
= 31467 31346
refl 31465
law 31469
subst 31468 20679 17 20680 31470
* 127 246
+ 31466 268
= 31472 31473
= 11350 11355
all 31475
spec 74 17 4142
spec 31476 51 31477
spec 31474 127 31478
subst 31464 31465 31280 31471 31479
refl 31461
law 31481
subst 31463 31455 31280 31480 31482
+ 1 31458
= 31459 31484
= 31457 1
* 21198 51
* 21198 127
+ 31487 31488
* 21107 51
* 21107 142
+ 31490 31491
= 31492 1
+ 21198 31488
+ 21107 31491
= 31495 31324
= 31491 1
* 929 127
* 1 31498
* 3373 142
* 5 31500
= 31501 59
spec 21257 127 21258
refl 31499
law 31504
subst 31502 31498 31278 31503 31505
* 21107 1
* 5 21255
= 31507 31508
spec 85 929 18098
spec 31509 127 31510
subst 31497 31499 31279 31506 31511
refl 31494
law 31513
subst 31496 31488 31279 31512 31514
+ 1 31491
= 31492 31516
spec 53 21198 4142
refl 31489
law 31519
subst 31517 31487 21198 31518 31520
subst 31493 31494 31446 31515 31521
* 21107 246
+ 31490 31507
= 31523 31524
* 31383 8
* 31383 5
* 31383 1
+ 31527 31528
= 31526 31529
all 31530
spec 74 21198 4142
spec 31531 51 31532
spec 31525 127 31533
subst 31486 31489 31446 31522 31534
refl 31456
law 31536
subst 31485 31454 31446 31535 31537
subst 31460 31461 31447 31483 31538
* 31423 1
+ 31507 268
= 31540 31541
* 31384 1
+ 31528 59
= 31543 31544
all 31545
spec 80 21198 4142
spec 31546 17 31547
spec 31542 10807 31548
subst 31445 31456 31447 31539 31549
subst 31445 31447 31293 31453 31550
refl 31442
law 31552
subst 31444 31436 31293 31551 31553
+ 1 31439
= 31440 31555
= 31438 1
* 64 51
* 64 127
+ 31558 31559
* 1069 51
* 1069 142
+ 31561 31562
= 31563 1
+ 64 31559
+ 1069 31562
= 31566 6354
* 1069 1
* 5 70
= 31568 31569
spec 85 5 18098
spec 31570 127 31571
refl 31565
law 31573
subst 31567 31559 31277 31572 31574
+ 1 31562
= 31563 31576
spec 53 64 4142
refl 31560
law 31579
subst 31577 31558 64 31578 31580
subst 31564 31565 31427 31575 31581
* 1069 246
+ 31561 31568
= 31583 31584
* 929 8
* 929 5
+ 31587 21227
= 31586 31588
all 31589
spec 74 64 4142
spec 31590 51 31591
spec 31585 127 31592
subst 31557 31560 31427 31582 31593
refl 31437
law 31595
subst 31556 31435 31427 31594 31596
subst 31441 31442 31428 31554 31597
* 31424 1
+ 31568 31540
= 31599 31600
* 6396 1
+ 21227 59
= 31602 31603
all 31604
spec 80 64 4142
spec 31605 31420 31606
spec 31601 10807 31607
subst 31426 31437 31428 31598 31608
subst 31426 31428 31295 31434 31609
* 31421 313
* 31424 591
= 31612 31599
refl 31611
law 31614
subst 31613 313 10807 25716 31615
* 1 591
= 31288 31617
= 31287 1
+ 64 21198
+ 31620 17
+ 1069 21107
+ 31622 1
+ 1069 31324
= 31623 31624
spec 6399 21198 6400
spec 31625 17 31626
= 31287 5080
= 31286 1
* 1 31334
* 5 25
+ 1069 59
= 31631 31632
spec 73 5 6260
spec 31633 929 31634
= 31286 59
= 752 1
= 752 42
refl 475
law 31639
subst 31638 378 929 19648 31640
subst 31637 6396 31334 31349 31641
refl 478
law 31643
subst 31636 475 31334 31642 31644
subst 31629 31630 31620 31635 31645
refl 479
law 31647
subst 31628 478 31620 31646 31648
subst 31619 31621 31421 31627 31649
refl 480
law 31651
subst 31618 479 31421 31650 31652
subst 31419 31611 31422 31616 31653
subst 31419 31422 31295 31610 31654
refl 481
law 31656
subst 31418 480 31295 31655 31657
subst 31291 31296 31285 31417 31658
subst 31290 481 31285 31659 31657
+ 31279 31334
+ 21198 31661
+ 31277 31662
+ 64 31663
+ 17 31664
+ 17 3373
+ 31299 31666
+ 21107 31667
+ 31297 31668
+ 1069 31669
+ 127 31670
= 31671 1
+ 17 31663
+ 64 31673
+ 127 31669
+ 1069 31675
= 31676 6354
= 31675 1
+ 17 31662
+ 31277 31679
+ 127 31668
+ 31297 31681
= 31682 31317
= 31681 1
+ 17 31661
+ 21198 31685
+ 127 31667
+ 21107 31687
= 31688 31324
= 31687 1
+ 31279 31335
+ 127 31666
+ 31299 31692
= 31693 31331
refl 31691
law 31695
subst 31694 31335 31281 31340 31696
+ 127 31331
+ 31299 128
= 31698 31699
spec 10866 31279 10867
spec 31700 31334 31701
subst 31690 31691 31282 31697 31702
refl 31686
law 31704
subst 31689 31685 31282 31703 31705
+ 127 31324
+ 21107 128
= 31707 31708
spec 10866 21198 10867
spec 31709 31661 31710
subst 31684 31686 31283 31706 31711
refl 31680
law 31713
subst 31683 31679 31283 31712 31714
+ 127 31317
+ 31297 128
= 31716 31717
spec 10866 31277 10867
spec 31718 31662 31719
subst 31678 31680 31284 31715 31720
refl 31674
law 31722
subst 31677 31673 31284 31721 31723
+ 127 6354
+ 1069 128
= 31725 31726
spec 10866 64 10867
spec 31727 31663 31728
subst 31672 31674 31285 31724 31729
= 31275 128
= 31274 1
+ 1 2246
+ 51 31733
* 31734 31334
+ 5 18094
+ 51 31736
* 31737 31666
= 31738 1
+ 31277 31446
+ 64 31740
+ 31334 31741
+ 31297 31448
+ 1069 31743
+ 31666 31744
= 31745 1
+ 31279 929
+ 21198 31747
+ 31277 31748
+ 64 31749
+ 5 31750
+ 31299 3373
+ 21107 31752
+ 31297 31753
+ 1069 31754
+ 17 31755
= 31756 1
+ 5 31749
+ 64 31758
+ 17 31754
+ 1069 31760
= 31761 6354
= 31760 1
+ 5 31748
+ 31277 31764
+ 17 31753
+ 31297 31766
= 31767 31317
= 31766 1
+ 5 31747
+ 21198 31770
+ 17 31752
+ 21107 31772
= 31773 31324
+ 17 31331
+ 31299 25
= 31775 31776
spec 6218 31279 6219
spec 31777 929 31778
refl 31771
law 31780
subst 31774 31770 31661 31779 31781
+ 17 31324
+ 21107 25
= 31783 31784
spec 6218 21198 6219
spec 31785 31747 31786
subst 31769 31771 31662 31782 31787
refl 31765
law 31789
subst 31768 31764 31662 31788 31790
+ 17 31317
+ 31297 25
= 31792 31793
spec 6218 31277 6219
spec 31794 31748 31795
subst 31763 31765 31663 31791 31796
refl 31759
law 31798
subst 31762 31758 31663 31797 31799
+ 17 6354
= 31801 6394
spec 6218 64 6219
spec 31802 31749 31803
subst 31757 31759 31664 31800 31804
+ 929 31741
+ 5 31806
+ 3373 31744
+ 17 31808
= 31809 25
= 31808 1
+ 929 31740
+ 64 31812
+ 3373 31743
+ 1069 31814
= 31815 6354
= 31814 1
+ 929 31446
+ 31277 31818
+ 3373 31448
+ 31297 31820
= 31821 31317
= 31820 1
+ 929 31279
+ 21198 31824
+ 3373 31299
+ 21107 31826
= 31827 31324
spec 31347 31279 31348
refl 31825
law 31830
subst 31828 31824 31747 31829 31831
+ 3373 31324
+ 21107 31345
= 31833 31834
+ 5028 8
+ 5028 1
+ 5 31837
= 31836 31838
all 31839
spec 34 929 4142
spec 31840 21198 31841
spec 31835 31279 31842
subst 31823 31825 31748 31832 31843
refl 31819
law 31845
subst 31822 31818 31748 31844 31846
+ 3373 31317
+ 31297 31345
= 31848 31849
spec 31840 31277 31841
spec 31850 31446 31851
subst 31817 31819 31749 31847 31852
refl 31813
law 31854
subst 31816 31812 31749 31853 31855
+ 3373 6354
+ 1069 31345
= 31857 31858
spec 31840 64 31841
spec 31859 31740 31860
subst 31811 31813 31750 31856 31861
refl 31807
law 31863
subst 31810 31806 31750 31862 31864
+ 31666 1
+ 17 31345
= 31866 31867
spec 26241 929 26242
spec 31868 31741 31869
subst 31746 31807 31751 31865 31870
subst 31746 31751 31664 31805 31871
* 51 31334
* 31733 31334
+ 31873 31874
* 51 31666
* 31736 31666
+ 31876 31877
= 31878 1
+ 31334 31874
+ 31666 31877
= 31881 31866
= 31877 1
+ 31277 31279
+ 31620 31884
+ 31297 31299
+ 31622 31886
= 31887 1
+ 21198 31884
+ 64 31889
+ 21107 31886
+ 1069 31891
= 31892 6354
+ 21107 31317
+ 31297 31324
= 31894 31895
+ 31383 1
+ 5 31897
= 31386 31898
all 31899
spec 34 21198 4142
spec 31900 31277 31901
spec 31896 31279 31902
refl 31890
law 31904
subst 31893 31889 31740 31903 31905
spec 31625 31884 31626
subst 31888 31890 31741 31906 31907
* 2246 31334
+ 31630 31909
* 5 31666
* 18094 31666
+ 31911 31912
= 31913 1
+ 31620 31909
+ 31622 31912
= 31916 31623
= 31912 1
* 2246 5
* 2246 929
+ 31919 31920
* 18094 17
* 18094 3373
+ 31922 31923
= 31924 1
+ 31277 31920
+ 31297 31923
= 31927 31317
= 31923 1
* 127 929
* 1 31930
* 142 3373
* 5 31932
= 31933 59
= 31932 1
* 378 127
* 751 142
= 31937 7416
refl 31936
law 31939
subst 31938 378 929 19648 31940
= 1 31937
* 142 268
= 21185 31943
spec 18113 17 18114
spec 31944 127 31945
subst 31942 31936 31930 31946 31940
subst 31935 31936 31498 31941 31947
subst 31935 31498 31278 31503 31948
refl 31931
law 31950
subst 31934 31930 31278 31949 31951
spec 18097 929 18099
subst 31929 31931 31279 31952 31953
refl 31926
law 31955
subst 31928 31920 31279 31954 31956
+ 1 31923
= 31924 31958
= 31922 1
* 1 163
* 5 161
= 31962 59
refl 31961
law 31964
subst 31963 163 7000 7419 31965
spec 18097 5 18099
subst 31960 31961 31277 31966 31967
refl 31921
law 31969
subst 31959 31919 31277 31968 31970
subst 31925 31926 31884 31957 31971
* 18094 25
+ 31922 18095
= 31973 31974
* 1787 8
* 1787 5
* 1787 1
+ 31977 31978
= 31976 31979
all 31980
spec 74 2246 4142
spec 31981 5 31982
spec 31975 929 31983
subst 31918 31921 31884 31972 31984
refl 31915
law 31986
subst 31917 31909 31884 31985 31987
+ 1 31912
= 31913 31989
refl 31910
law 31991
subst 31990 31630 31620 31635 31992
subst 31914 31915 31885 31988 31993
* 31736 1
+ 59 18095
= 31995 31996
spec 79 2246 30776
spec 31997 31334 31998
subst 31883 31910 31885 31994 31999
subst 31883 31885 31741 31908 32000
refl 31880
law 32002
subst 31882 31874 31741 32001 32003
+ 1 31877
= 31878 32005
= 31876 1
* 51 929
+ 1952 32008
* 51 3373
+ 5084 32010
= 32011 1
+ 5 32008
+ 17 32010
= 32014 25
spec 56 929 4142
refl 32013
law 32017
subst 32015 32008 929 32016 32018
+ 1 32010
= 32011 32020
refl 32009
law 32022
subst 32021 1952 5 6276 32023
subst 32012 32013 31334 32019 32024
* 51 25
+ 5084 55
= 32026 32027
spec 6293 5 6294
spec 32028 929 32029
subst 32007 32009 31334 32025 32030
refl 31875
law 32032
subst 32006 31873 31334 32031 32033
subst 31879 31880 31742 32004 32034
* 31737 1
+ 55 31995
= 32036 32037
spec 5100 31733 5101
spec 32038 31334 32039
subst 31739 31875 31742 32035 32040
subst 31739 31742 31664 31872 32041
* 31734 475
* 31737 752
= 32044 32036
refl 32043
law 32046
subst 32045 475 31334 31642 32047
* 1 752
= 31274 32049
= 696 1
+ 31733 51
+ 31736 51
= 32053 1
+ 51 2246
+ 1 32055
spec 7439 2246 7441
+ 2246 51
+ 1 32058
+ 18094 51
+ 5 32060
= 32061 8
+ 18094 1
+ 1 18094
= 32063 32064
spec 15 2246 4142
spec 32065 51 32066
refl 32059
law 32068
subst 32062 32058 32055 32067 32069
+ 31736 1
+ 5 32063
= 32071 32072
spec 22 2246 7454
spec 32073 51 32074
subst 32054 32059 32056 32070 32075
subst 32054 32056 31734 32057 32076
s 31733
= 1 32053
+ 31733 0
s 32080
+ 31736 0
s 32082
= 32083 208
add0 31733
law 32085
refl 32081
law 32087
subst 32084 32080 31733 32086 32088
addS 31733 0
law 32090
subst 32054 32081 32078 32089 32091
refl 32052
law 32093
subst 32079 32052 32078 32092 32094
= 696 208
= 598 1
* 10807 1
* 10858 5
= 32099 1
+ 55 268
+ 1952 761
= 32102 1
+ 1 268
+ 5 761
= 32105 8
refl 32104
law 32107
subst 32106 268 2246 18102 32108
+ 1 761
= 32102 32110
refl 32101
law 32112
subst 32111 55 1 25410 32113
subst 32103 32104 31733 32109 32114
spec 25696 1 25697
subst 32100 32101 31733 32115 32116
= 598 64
refl 318
law 32119
subst 32118 313 10807 25716 32120
subst 32097 32098 31733 32117 32121
refl 474
law 32123
subst 32096 318 31733 32122 32124
subst 32051 32078 32052 32095 32125
subst 32051 32052 31734 32077 32126
refl 476
law 32128
subst 32050 474 31734 32127 32129
subst 31732 32043 31735 32048 32130
subst 31732 31735 31664 32042 32131
refl 477
law 32133
subst 31731 476 31664 32132 32134
subst 31276 31665 31285 31730 32135
subst 31276 31285 481 31660 32136
gen 32137
gen 32138
gen 32139
gen 32140
mp 486 31273 32141
intro 32142
imp 453 30136
all 32144
imp 32145 89
all 32146
imp 32147 89
imp 219 32148
all 32149
spec 32149 1 4142
mp 107 32151 25463
intro 32152
imp 317 30136
all 32154
imp 32155 89
all 32156
imp 32157 89
imp 409 32158
imp 32149 32159
all 32160
imp 19772 464
all 32162
imp 32163 89
all 32164
imp 32165 89
imp 112 32166
ind 32149
s 10035
* 32169 1
* 333 0
s 32171
= 32170 32172
imp 32173 89
all 32174
imp 32175 89
imp 19772 32176
all 32177
spec 32164 0 4142
imp 112 201
imp 1970 32180
spec 7926 0 7927
spec 32181 1 32182
mp 19772 32183 4142
mp 112 32184 22206
mp 195 26460 32185
intro 32186
dne 32187
intro 32188
gen 32189
mp 32178 32179 32190
intro 32191
intro 32192
mp 32167 32168 32193
spec 29399 5 29400
mp 117 32195 7932
mp 409 32196 4142
mp 219 4142 32197
* 27117 17
s 32199
= 30144 32200
imp 32201 89
all 32202
imp 32203 89
imp 19930 32204
all 32205
imp 32206 89
all 32207
imp 32208 89
= 9883 30317
imp 32210 89
all 32211
imp 32212 89
imp 32213 89
all 32214
* 544 5
= 32216 30328
imp 32217 89
all 32218
imp 32219 89
imp 32220 89
all 32221
imp 32222 89
imp 786 32223
imp 24933 32224
imp 29053 32225
imp 4019 32226
imp 28323 3081
imp 259 32228
all 32229
* 715 5
s 30353
= 32231 32232
imp 32233 89
all 32234
imp 32235 89
imp 32236 89
all 32237
imp 32238 89
imp 409 32239
imp 21380 32240
imp 32230 32241
imp 21469 32242
all 32243
imp 393 2998
imp 259 32245
all 32246
* 2008 5
* 1043 1
s 32249
= 32248 32250
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
all 32255
imp 32256 89
imp 409 32257
imp 405 32258
imp 32247 32259
imp 21506 32260
all 32261
all 32262
spec 430 127 4142
spec 32263 17 32264
spec 32244 17 32265
spec 32227 5 32266
mp 389 32267 4142
mp 401 32268 4142
mp 19720 32269 19722
mp 2029 32270 4142
* 30439 17
s 32272
= 30465 32273
imp 32274 89
all 32275
imp 32276 89
imp 19974 32277
all 32278
imp 32279 89
all 32280
imp 32281 89
* 19932 1
* 29288 17
s 32284
= 32283 32285
imp 32286 89
all 32287
imp 32288 89
imp 20357 32289
all 32290
imp 32291 89
all 32292
imp 32293 89
* 142 32273
+ 32295 17
* 30439 32296
s 32297
= 30465 32298
imp 32299 89
all 32300
imp 32301 89
imp 19974 32302
all 32303
* 17 30317
+ 32305 1
spec 32292 32306 4142
* 2008 1
= 32308 5
imp 32309 89
all 32310
imp 32311 89
s 30538
* 30193 32313
* 127 32313
+ 32315 5
* 27117 32316
s 32317
= 1 32298
* 30439 1
s 32320
* 142 32321
+ 32322 1
* 30439 32323
s 32324
* 30441 32321
= 32325 32326
* 29288 1
s 32328
* 5 32329
+ 32330 1
* 29288 32331
s 32332
* 29288 5
s 32334
* 32335 32329
= 32333 32336
all 32337
spec 441 27117 4142
spec 32338 127 32339
spec 32327 5 32340
refl 32318
law 32342
subst 32319 32318 32314 32341 32343
imp 3894 89
* 30441 32273
= 30465 32346
imp 32347 89
all 32348
imp 32349 89
* 29288 394
s 32351
= 32308 32352
imp 32353 89
all 32354
imp 32355 89
* 32352 5
= 32308 32357
imp 32358 89
all 32359
imp 32360 89
imp 32356 32361
= 30398 17
imp 32363 89
all 32364
imp 32365 89
= 30398 69
imp 32367 89
all 32368
imp 32369 89
imp 32366 32370
all 32371
* 208 542
s 32373
spec 279 32374 4142
spec 32372 30193 32375
spec 32362 32313 32376
= 32283 32352
imp 32378 89
all 32379
imp 32380 89
imp 6588 32381
spec 32382 1 4142
spec 224 142 25149
spec 281 142 21390
mp 19974 32385 4142
mp 15587 32384 32386
mp 32345 32387 4142
mp 760 32383 32388
mp 30469 32377 32389
mp 32350 4142 32390
intro 32391
* 29288 127
s 32393
* 32352 32394
= 32283 32395
imp 32396 89
all 32397
imp 32398 89
subst 1205 1 142 4142 12219
* 14716 1
= 32401 5
imp 32402 89
all 32403
imp 32404 89
* 32313 30193
= 1 32346
* 30441 1
* 1 30441
= 32408 32409
spec 66 30193 4142
spec 32410 32313 32411
refl 32314
law 32413
subst 32407 32314 32406 32412 32414
* 14679 1
= 32416 32273
imp 32417 89
all 32418
imp 32419 89
= 32401 32394
imp 32421 89
all 32422
imp 32423 89
* 32394 5
= 32401 32425
imp 32426 89
all 32427
imp 32428 89
imp 32424 32429
* 2470 896
s 32431
* 32432 1
= 32433 17
imp 32434 89
all 32435
imp 32436 89
= 32433 69
imp 32438 89
all 32439
imp 32440 89
imp 32437 32441
all 32442
spec 279 2845 4142
spec 32443 32313 32444
spec 32430 30193 32445
* 2845 17
= 32447 32313
spec 32418 17 4142
mp 32448 32449 4142
intro 32450
mp 32420 32446 32451
subst 32405 32406 32314 32415 32452
subst 32399 142 1 32400 32453
mp 32350 4142 32454
intro 32455
mp 32345 32392 32456
intro 32457
dne 32458
subst 32312 32314 32318 32344 32459
intro 32460
gen 32461
mp 32304 32307 32462
intro 32463
mp 32294 4142 32464
intro 32465
gen 32466
mp 32212 4142 32467
intro 32468
dne 32469
mp 32282 4142 32470
intro 32471
gen 32472
mp 32215 32271 32473
intro 32474
dne 32475
mp 32209 4142 32476
intro 32477
gen 32478
mp 32147 32198 32479
intro 32480
dne 32481
intro 32482
intro 32483
gen 32484
mp 32161 32194 32485
mp 32150 32153 32486
intro 32487
intro 32488
gen 32489
gen 32490
mp 473 32143 32491
intro 32492
* 17 6993
+ 32494 5
* 127 32495
s 32496
= 32497 1
* 5 1361
* 1 32499
+ 2552 1069
+ 32500 32501
+ 51 32502
s 378
* 32504 6993
= 1 32505
= 32505 1
+ 51 1069
* 32508 6995
+ 51 929
* 32510 7437
= 32511 1
+ 32500 1069
+ 6995 32513
* 5 31278
+ 32515 929
+ 7437 32516
= 32517 1
+ 2552 32513
+ 51 32519
+ 7000 32516
+ 51 32521
= 32522 246
+ 32515 1
+ 7000 32524
+ 32515 7001
= 32525 32526
+ 945 8
= 32528 7452
all 32529
spec 34 2552 4142
spec 32530 32500 32531
spec 32527 1069 32532
refl 32520
law 32534
subst 32523 32519 32502 32533 32535
+ 7437 1
= 32537 7342
spec 6232 2552 6233
spec 32538 32513 32539
subst 32518 32520 32503 32536 32540
* 51 6995
* 1069 6995
+ 32542 32543
* 51 7437
* 929 7437
+ 32545 32546
= 32547 1
+ 6995 32543
+ 7437 32546
= 32550 32537
= 32546 1
+ 1069 32500
= 930 5088
spec 15 1069 4142
spec 32554 32500 32555
* 1069 2552
+ 31561 32557
* 929 51
* 929 7000
+ 32559 32560
= 32561 1
+ 1069 32557
+ 929 32560
= 32564 930
= 32560 1
* 1 1361
* 5 32567
* 5 24774
* 17 32569
= 32570 1
* 64 1361
spec 31570 1361 31571
* 59 1361
* 69 24774
* 1 24774
= 32575 32576
refl 32574
law 32578
subst 32577 59 64 20582 32579
= 1 32575
spec 21122 1 21123
spec 84 1361 32582
subst 32581 32574 32568 32583 32579
subst 32571 32574 32572 32580 32584
subst 32571 32572 32500 32573 32585
* 17 2552
* 5 32587
* 127 7000
* 17 32589
= 32590 70
= 32589 1
* 2552 17
spec 21234 17 21235
* 70 17
* 163 127
= 32596 2246
refl 32595
law 32598
subst 32597 70 2552 7009 32599
= 1 32596
spec 21121 17 21245
subst 32601 32595 32587 32602 32599
subst 32592 32595 32593 32600 32603
subst 32592 32593 32567 32594 32604
refl 32588
law 32606
subst 32591 32587 32567 32605 32607
spec 22854 2552 22855
subst 32566 32588 32568 32608 32609
subst 32566 32568 32500 32586 32610
refl 32563
law 32612
subst 32565 32557 32500 32611 32613
+ 1 32560
= 32561 32615
spec 53 1069 4142
refl 32558
law 32618
subst 32616 31561 1069 32617 32619
subst 32562 32563 32553 32614 32620
* 929 246
+ 32559 21227
= 32622 32623
* 3373 8
+ 21109 21255
= 32625 32626
all 32627
spec 74 1069 4142
spec 32628 51 32629
spec 32624 2552 32630
subst 32552 32558 32553 32621 32631
subst 32552 32553 32513 32556 32632
refl 32549
law 32634
subst 32551 32543 32513 32633 32635
+ 1 32546
= 32547 32637
= 32545 1
* 51 2552
+ 1233 32640
* 51 7000
+ 1233 32642
= 32643 1
+ 51 32640
+ 51 32642
= 32646 246
spec 56 2552 4142
refl 32645
law 32649
subst 32647 32640 2552 32648 32650
+ 1 32642
= 32643 32652
refl 32641
law 32654
subst 32653 1233 51 6282 32655
subst 32644 32645 6995 32651 32656
spec 6289 2552 6295
subst 32639 32641 6995 32657 32658
refl 32544
law 32660
subst 32638 32542 6995 32659 32661
subst 32548 32549 32514 32636 32662
* 32510 1
+ 55 21227
= 32664 32665
spec 5100 1069 5101
spec 32666 6995 32667
subst 32512 32544 32514 32663 32668
subst 32512 32514 32503 32541 32669
* 32508 432
* 32510 6993
= 32672 32664
refl 32671
law 32674
subst 32673 432 6995 7040 32675
* 1 6993
= 32505 32677
= 32504 1
+ 1069 51
spec 32554 51 32555
+ 929 51
= 1 32682
= 32682 1
+ 1069 0
s 32685
+ 929 0
s 32687
= 32688 208
add0 1069
law 32690
refl 32686
law 32692
subst 32689 32685 1069 32691 32693
addS 1069 0
law 32695
subst 32684 32686 1070 32694 32696
refl 32680
law 32698
subst 32683 32680 1070 32697 32699
= 32504 208
refl 437
law 32702
subst 32701 69 1069 11923 32703
subst 32679 1070 32680 32700 32704
subst 32679 32680 32508 32681 32705
refl 438
law 32707
subst 32678 437 32508 32706 32708
subst 32507 32671 32509 32676 32709
subst 32507 32509 32503 32670 32710
subst 32506 438 32503 32711 32708
+ 32502 51
+ 7000 929
+ 32515 32714
+ 32715 51
= 32716 1
+ 51 32501
+ 32500 32718
+ 32515 246
+ 51 32524
= 32720 32721
* 17 31298
+ 32723 8
+ 32723 1
+ 5 32725
= 32724 32726
all 32727
spec 34 32500 4142
spec 32728 51 32729
spec 32722 32501 32730
+ 32501 51
+ 32500 32732
+ 32714 51
+ 32515 32734
= 32735 32524
= 32734 1
+ 2552 32508
= 7336 7342
spec 32530 51 32531
spec 32739 1069 32740
+ 2552 32680
+ 7000 32682
= 32743 7001
refl 32742
law 32745
subst 32744 32680 32508 32681 32746
+ 32714 1
+ 7000 930
= 32748 32749
+ 7343 1
= 32751 32528
all 32752
spec 23 2552 4142
spec 32753 1069 32754
spec 32750 51 32755
subst 32737 32742 32738 32747 32756
subst 32737 32738 32718 32741 32757
refl 32733
law 32759
subst 32736 32732 32718 32758 32760
+ 32715 1
+ 32515 32748
= 32762 32763
+ 32723 5
+ 32765 1
= 32766 32724
all 32767
spec 23 32500 4142
spec 32768 32501 32769
spec 32764 51 32770
subst 32717 32733 32719 32761 32771
subst 32717 32719 32503 32731 32772
s 32502
= 1 32716
+ 32502 0
s 32776
+ 32715 0
s 32778
= 32779 208
add0 32502
law 32781
refl 32777
law 32783
subst 32780 32776 32502 32782 32784
addS 32502 0
law 32786
subst 32717 32777 32774 32785 32787
refl 32713
law 32789
subst 32775 32713 32774 32788 32790
= 32497 208
= 32496 1
* 1 1069
+ 32794 5
+ 1 32795
* 17 32796
* 5 929
+ 32798 17
+ 5 32799
* 127 32800
= 32801 1
* 17 32795
+ 70 32803
* 127 32799
+ 163 32805
= 32806 1
+ 2552 32803
+ 7000 32805
= 32809 7001
= 32805 1
* 17 32794
+ 32812 69
* 127 32798
+ 32814 378
= 32815 1
+ 32500 69
+ 32515 378
= 32818 32524
refl 32817
law 32820
subst 32819 69 1069 11923 32821
+ 1 378
= 32815 32823
= 32814 1
* 17 1069
* 1 32826
* 5 31930
= 32828 59
= 31930 1
* 1069 17
spec 22854 17 22855
* 69 17
= 31936 2246
refl 32833
law 32835
subst 32834 69 1069 11923 32836
= 1 31936
spec 22864 17 22865
subst 32838 32833 32826 32839 32836
subst 32830 32833 32831 32837 32840
subst 32830 32831 32499 32832 32841
refl 32827
law 32843
subst 32829 32826 32499 32842 32844
* 2552 1069
spec 21234 1069 21235
* 70 1069
* 163 929
= 32849 21198
refl 32848
law 32851
subst 32850 70 2552 7009 32852
= 1 32849
spec 21121 1069 21245
subst 32854 32848 32812 32855 32852
subst 32825 32848 32846 32853 32856
subst 32825 32846 32827 32847 32857
subst 32825 32827 32500 32845 32858
refl 32813
law 32860
subst 32824 32812 32500 32859 32861
subst 32816 32817 32513 32822 32862
+ 32798 1
* 127 32864
+ 32814 268
= 32865 32866
spec 31476 32794 31477
spec 32867 5 32868
subst 32811 32813 32513 32863 32869
refl 32808
law 32871
subst 32810 32803 32513 32870 32872
+ 1 32805
= 32806 32874
refl 32804
law 32876
subst 32875 70 2552 7009 32877
subst 32807 32808 32519 32873 32878
spec 31476 1 31477
spec 30719 32795 32880
subst 32802 32804 32519 32879 32881
subst 32802 32519 32502 32533 32882
= 32496 268
= 32495 1
+ 32795 1
+ 32799 5
= 32887 1
+ 32794 13
+ 32798 8
+ 5 32864
= 32890 32891
* 17 3373
+ 32893 8
+ 32893 1
+ 5 32895
= 32894 32896
all 32897
spec 34 32794 4142
spec 32898 1 32899
spec 32892 5 32900
+ 32794 8
+ 32798 18
= 32903 32864
refl 32902
law 32905
subst 32904 8 13 6381 32906
+ 32799 1
+ 32798 25
= 32908 32909
+ 32893 5
+ 32911 1
= 32912 32894
all 32913
spec 23 32794 4142
spec 32914 5 32915
spec 32910 1 32916
subst 32888 32902 32889 32907 32917
subst 32888 32889 32796 32901 32918
= 32495 13
= 32494 1
* 5 6995
* 17 7437
= 32923 1
+ 5 32794
spec 4945 32794 4946
* 5 2552
+ 6249 32927
* 17 7000
+ 20679 32929
= 32930 1
+ 5 32927
+ 17 32929
= 32933 25
= 32929 1
* 64 17
spec 31570 17 31571
* 59 17
* 69 127
= 32939 2246
refl 32938
law 32941
subst 32940 59 64 20582 32942
= 1 32939
spec 84 17 32582
subst 32944 32938 32927 32945 32942
subst 32935 32938 32936 32943 32946
subst 32935 32936 32794 32937 32947
refl 32932
law 32949
subst 32934 32927 32794 32948 32950
+ 1 32929
= 32930 32952
refl 32928
law 32954
subst 32953 6249 5 17933 32955
subst 32931 32932 32925 32951 32956
spec 30735 2552 30736
subst 32924 32928 32925 32957 32958
subst 32924 32925 32795 32926 32959
= 32494 70
refl 433
law 32962
subst 32961 432 6995 7040 32963
subst 32921 32922 32795 32960 32964
refl 434
law 32966
subst 32920 433 32795 32965 32967
subst 32885 32886 32796 32919 32968
refl 435
law 32970
subst 32884 434 32796 32969 32971
subst 32793 32797 32502 32883 32972
refl 436
law 32974
subst 32792 435 32502 32973 32975
subst 32498 32774 32713 32791 32976
subst 32498 32713 32503 32773 32977
subst 32498 32503 438 32712 32978
gen 32979
gen 32980
gen 32981
mp 442 32493 32982
intro 32983
* 878 5
* 2845 1
s 32986
= 32985 32987
imp 32988 89
all 32989
imp 32990 89
imp 32991 89
all 32992
imp 32993 89
= 58 394
imp 32995 89
all 32996
spec 29052 208 4142
spec 250 1 4142
mp 250 32998 32999
spec 21397 127 21398
= 8513 17
spec 451 5 4142
+ 183 5
= 1 33004
= 33004 1
+ 5076 5
= 33007 1
spec 6228 1 6234
subst 33008 6230 6343 6384 33009
= 33004 13
refl 7
law 33012
subst 33011 6 4020 4967 33013
subst 33006 6229 6343 33010 33014
subst 33005 7 6343 33015 33013
subst 8516 6343 7 33016 8523
subst 8516 7 17 4142 33017
mp 33002 33003 33018
intro 33019
mp 453 33001 33020
mp 24841 33021 4142
mp 786 33000 33022
* 14694 5
s 32416
= 33024 33025
imp 33026 89
all 33027
imp 33028 89
imp 33029 89
all 33030
imp 33031 89
* 878 1
* 877 877
* 877 33034
s 33035
= 33033 33036
imp 33037 89
all 33038
= 246 877
imp 33040 89
all 33041
imp 33042 89
spec 376 410 4142
= 246 598
imp 33045 89
all 33046
imp 33047 89
imp 259 33048
imp 28286 33049
spec 266 183 4142
spec 33050 394 33051
mp 28282 33052 30295
mp 21469 33053 4142
mp 33043 33044 33054
* 14731 5
s 32401
= 33056 33057
imp 33058 89
all 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
* 591 14693
* 25088 33065
+ 33066 5
* 14694 33067
= 33068 33025
imp 33069 89
all 33070
imp 33071 89
* 313 877
* 9957 33073
+ 33074 1
spec 33062 33075 4142
* 878 33075
* 2845 33074
s 33078
= 33077 33079
spec 33070 33074 4142
= 33068 1
* 878 33074
+ 33083 33033
* 14694 33066
+ 33085 33024
= 33086 1
+ 33083 33036
* 14693 14693
* 14693 33089
s 33090
+ 33085 33091
= 33092 1
* 543 33074
s 33094
+ 33083 33095
* 913 33066
s 33097
+ 33085 33098
= 33099 1
+ 878 543
* 33101 33074
s 33102
+ 14694 913
* 33104 33066
s 33105
* 1 33066
s 33107
= 33106 33108
= 1 14679
= 14679 1
+ 313 183
* 33112 542
s 33113
+ 591 313
* 33115 549
s 33116
= 33117 1
+ 877 543
s 33119
= 1 33104
+ 14694 1
+ 14693 1
s 33123
= 33122 33124
spec 11 877 4142
spec 33125 543 33126
refl 33101
law 33128
subst 33121 33101 33120 33127 33129
= 33117 208
* 33115 1
+ 601 318
= 33132 33133
+ 593 5
* 33135 1
+ 29600 59
= 33136 33137
all 33138
spec 80 313 4142
spec 33139 183 33140
spec 33134 542 33141
refl 33114
law 33143
subst 33131 33113 33119 33142 33144
subst 33118 33120 33101 33130 33145
s 8353
= 14679 33147
+ 313 17
s 33149
= 1 33115
addS 313 17
law 33152
refl 33112
law 33154
subst 33151 33112 33150 33153 33155
= 593 208
+ 591 127
= 1 33158
refl 33149
law 33160
subst 33159 33149 142 4142 33161
refl 591
law 33163
subst 33157 142 33149 33162 33164
subst 30862 33150 33112 33156 33165
refl 2845
law 33167
subst 33148 591 33112 33166 33168
subst 33111 33114 33101 33146 33169
subst 33110 2845 33101 33170 33168
refl 33103
law 33172
subst 33109 33101 2845 33171 33173
+ 33083 33094
s 33175
+ 33085 33097
s 33177
= 33178 208
= 1 33105
* 33104 1
* 14694 1
* 913 1
+ 33182 33183
= 33181 33184
+ 14731 5
* 33186 1
* 14731 1
+ 33188 59
= 33187 33189
all 33190
spec 80 878 4142
spec 33191 543 33192
spec 33185 33074 33193
refl 33102
law 33195
subst 33180 33102 33175 33194 33196
refl 33176
law 33198
subst 33179 33175 33102 33197 33199
addS 33083 33094
law 33201
subst 33100 33176 33103 33200 33202
subst 33100 33103 33079 33174 33203
+ 33085 208
= 33092 33205
= 1 33097
= 33097 1
* 183 9957
* 542 33073
* 33209 33210
* 549 33065
* 1 33212
= 33213 33090
* 313 25088
= 1 33215
= 33215 1
* 313 28339
* 591 25079
= 33219 601
refl 33218
law 33221
subst 33220 28339 542 4142 33222
+ 32798 7000
+ 1069 33224
+ 5 33225
= 1 33219
= 33219 1
* 10807 6198
* 10858 31280
= 33230 1
+ 6198 33224
+ 31280 1
+ 17 930
= 33233 33234
spec 26241 1069 26242
spec 33235 33224 33236
* 51 6198
* 127 6198
+ 33238 33239
* 51 31280
* 142 31280
+ 33241 33242
= 33243 1
+ 6198 33239
+ 31280 33242
= 33246 33233
= 33242 1
+ 7000 32798
spec 7348 32798 7349
* 127 1069
+ 163 33251
* 142 929
+ 161 33253
= 33254 1
+ 7000 33251
+ 945 33253
= 33257 7346
= 33253 1
* 5 378
* 17 751
= 33261 70
refl 33260
law 33263
subst 33262 378 929 19648 33264
* 7000 17
spec 21118 17 21124
* 163 17
* 161 127
= 33269 2246
refl 33268
law 33271
subst 33270 163 7000 7419 33272
= 1 33269
spec 21133 17 21134
subst 33274 33268 33251 33275 33272
subst 33259 33268 33266 33273 33276
subst 33259 33266 33260 33267 33277
subst 33259 33260 32798 33265 33278
refl 33256
law 33280
subst 33258 33251 32798 33279 33281
+ 1 33253
= 33254 33283
refl 33252
law 33285
subst 33284 163 7000 7419 33286
subst 33255 33256 33249 33282 33287
* 142 25
+ 161 1620
= 33289 33290
* 394 8
+ 1586 1588
= 33292 33293
all 33294
spec 74 127 4142
spec 33295 5 33296
spec 33291 1069 33297
subst 33248 33252 33249 33288 33298
subst 33248 33249 33224 33250 33299
refl 33245
law 33301
subst 33247 33239 33224 33300 33302
+ 1 33242
= 33243 33304
= 33241 1
* 51 1069
+ 1952 33307
+ 5084 32008
= 33309 1
+ 5 33307
+ 17 32008
= 33312 25
spec 56 1069 4142
refl 33311
law 33315
subst 33313 33307 1069 33314 33316
+ 1 32008
= 33309 33318
refl 33308
law 33320
subst 33319 1952 5 6276 33321
subst 33310 33311 6198 33317 33322
spec 32028 1069 32029
subst 33306 33308 6198 33323 33324
refl 33240
law 33326
subst 33305 33238 6198 33325 33327
subst 33244 33245 33232 33303 33328
spec 25696 6198 25697
subst 33231 33240 33232 33329 33330
subst 33231 33232 33226 33237 33331
* 10807 28339
* 10858 25079
= 33334 25694
= 25079 1
* 5076 5
* 10807 17
= 33338 1
+ 1952 69
+ 5084 378
= 33341 1
+ 5 69
+ 17 378
= 33344 25
refl 33343
law 33346
subst 33345 69 1069 11923 33347
= 33341 32823
refl 33340
law 33350
subst 33349 1952 5 6276 33351
subst 33342 33343 6198 33348 33352
= 32098 32101
spec 5100 17 5101
spec 33354 5 33355
subst 33339 33340 6198 33353 33356
= 25079 2552
refl 28339
law 33359
subst 33358 183 5076 10848 33360
subst 33336 33337 6198 33357 33361
refl 33333
law 33363
subst 33335 28339 6198 33362 33364
* 1 25079
= 33219 33366
subst 33367 313 10807 25716 33222
subst 33228 33333 33229 33365 33368
subst 33228 33229 33226 33332 33369
subst 33227 33218 33226 33370 33222
* 5076 25673
+ 17 945
* 10807 33373
= 33374 1
+ 1069 32798
+ 25673 33376
+ 929 32893
+ 33373 33378
= 33379 1
+ 7000 33376
+ 5 33381
+ 945 33378
+ 17 33383
= 33384 25
= 33383 1
+ 1069 33249
+ 945 32893
+ 929 33388
= 33389 930
refl 33387
law 33391
subst 33390 33249 33224 33250 33392
+ 945 930
+ 929 7346
= 33394 33395
spec 7361 1069 7362
spec 33396 32798 33397
subst 33386 33387 33225 33393 33398
refl 33382
law 33400
subst 33385 33381 33225 33399 33401
+ 33373 1
+ 17 7346
= 33403 33404
spec 26241 7000 26242
spec 33405 33376 33406
subst 33380 33382 33226 33402 33407
* 51 25673
* 17 25673
+ 33409 33410
* 51 33373
* 127 33373
+ 33412 33413
= 33414 1
+ 25673 33410
+ 33373 33413
= 33417 33403
= 33413 1
+ 69 32929
* 127 945
+ 378 33421
= 33422 1
+ 1069 32929
+ 929 33421
= 33425 930
= 33421 1
* 1069 127
spec 22854 127 22855
* 378 142
= 33430 7416
refl 32939
law 33432
subst 33431 69 1069 11923 33433
= 1 33430
spec 22864 127 22865
subst 33435 32939 32929 33436 33433
subst 33427 32939 33428 33434 33437
subst 33427 33428 32798 33429 33438
refl 33424
law 33440
subst 33426 32929 32798 33439 33441
+ 1 33421
= 33422 33443
refl 33420
law 33445
subst 33444 69 1069 11923 33446
subst 33423 33424 33376 33442 33447
* 127 25
+ 378 268
= 33449 33450
spec 31476 5 31477
spec 33451 7000 33452
subst 33419 33420 33376 33448 33453
refl 33416
law 33455
subst 33418 33410 33376 33454 33456
+ 1 33413
= 33414 33458
= 33412 1
+ 1952 32642
* 51 945
+ 5084 33462
= 33463 1
+ 5 32642
+ 17 33462
= 33466 25
spec 56 7000 4142
refl 33465
law 33469
subst 33467 32642 7000 33468 33470
+ 1 33462
= 33463 33472
refl 33461
law 33474
subst 33473 1952 5 6276 33475
subst 33464 33465 25673 33471 33476
spec 32028 7000 32029
subst 33460 33461 25673 33477 33478
refl 33411
law 33480
subst 33459 33409 25673 33479 33481
subst 33415 33416 33377 33457 33482
spec 33354 25673 33355
subst 33375 33411 33377 33483 33484
subst 33375 33377 33226 33408 33485
* 5076 9957
* 10807 25088
= 33488 32098
refl 33487
law 33490
subst 33489 9957 25673 25720 33491
* 1 25088
= 33215 33493
refl 33209
law 33495
subst 33494 183 5076 10848 33496
subst 33217 33487 33372 33492 33497
subst 33217 33372 33226 33486 33498
subst 33217 33226 33218 33371 33499
subst 33217 33218 877 33223 33500
subst 33216 33209 877 33501 33496
* 14693 1
= 33503 33090
= 1 33212
= 33212 1
* 542 313
* 33507 877
* 549 591
* 33509 14693
* 1 14693
= 33510 33511
spec 8354 313 8355
refl 33508
law 33514
subst 33512 33507 877 33513 33515
= 1 33510
* 33509 1
* 549 601
= 33518 33519
spec 22761 313 22762
spec 33520 877 33521
subst 33517 33508 33210 33522 33515
subst 33506 33508 33034 33516 33523
refl 33210
law 33525
subst 33505 33210 33034 33524 33526
refl 33035
law 33528
subst 33504 33034 33210 33527 33529
subst 33214 877 33209 33502 33530
* 25088 1
* 913 33532
* 33215 4750
= 33533 33534
* 19327 59
* 598 4844
= 33536 33537
all 33538
* 12460 59
* 2219 70
= 33540 33541
all 33542
all 33543
spec 384 183 4142
spec 33544 542 33545
spec 33539 9957 33546
spec 33535 33073 33547
subst 33208 33211 33035 33531 33548
refl 33094
law 33550
subst 33207 33094 33035 33549 33551
refl 33088
law 33553
subst 33206 33035 33094 33552 33554
subst 33093 33096 33079 33204 33555
+ 33085 1
= 33086 33557
refl 33084
law 33559
subst 33558 33033 33036 4142 33560
subst 33087 33088 33079 33556 33561
+ 33066 1
* 14694 33563
+ 33085 33182
= 33564 33565
* 14731 8
+ 33056 33188
= 33567 33568
all 33569
spec 74 878 4142
spec 33570 33074 33571
spec 33566 1 33572
subst 33082 33084 33079 33562 33573
mp 33080 33081 33574
intro 33575
mp 33072 33076 33576
intro 33577
mp 33064 4142 33578
intro 33579
gen 33580
mp 33039 33055 33581
intro 33582
dne 33583
mp 33032 4142 33584
intro 33585
gen 33586
mp 32997 33023 33587
intro 33588
dne 33589
mp 32994 4142 33590
intro 33591
gen 33592
mp 408 4142 33593
intro 33594
dne 33595
intro 33596
intro 33597
intro 33598
intro 33599
gen 33600
gen 33601
gen 33602
gen 33603
mp 431 32984 33604
intro 33605
* 751 69
= 33607 1
* 127 83
* 127 69
* 142 33610
= 33611 1
* 127 31569
* 161 163
= 1 33614
spec 21133 70 21134
refl 380
law 33617
subst 33615 380 33613 33616 33618
= 33611 1620
= 33610 1
* 17 163
= 1 33622
= 33622 1
= 33622 70
refl 31569
law 33626
subst 33625 70 2552 7009 33627
subst 33624 32927 32794 32948 33628
subst 33623 31569 32794 33629 33627
* 17 64
= 33251 1
* 1 69
= 33260 59
refl 33633
law 33635
subst 33634 69 1069 11923 33636
* 2552 5
spec 21234 5 21235
* 70 5
= 33268 2552
refl 33640
law 33642
subst 33641 70 2552 7009 33643
= 1 33268
spec 21121 5 21245
subst 33645 33640 33631 33646 33643
subst 33632 33640 33638 33644 33647
subst 33632 33638 33633 33639 33648
subst 33632 33633 32794 33637 33649
= 33610 268
refl 83
law 33652
subst 33651 59 64 20582 33653
subst 33621 33631 32794 33650 33654
subst 33621 32794 31569 33630 33655
refl 33609
law 33657
subst 33620 83 31569 33656 33658
subst 33612 33613 380 33619 33659
spec 31944 59 31945
subst 33608 33609 380 33660 33661
gen 33662
gen 33663
gen 33664
gen 33665
mp 385 33606 33666
intro 33667
* 17 1361
s 33669
= 24074 33670
imp 33671 89
all 33672
imp 33673 89
s 59
* 6 33675
= 33676 371
spec 33672 33675 4142
s 64
* 208 33679
* 1 24584
s 33681
= 33680 33682
* 6 5
s 33684
* 2946 33685
= 33686 1
+ 24584 33681
+ 24584 33688
+ 24584 33689
+ 1 33690
+ 1 33691
+ 1 33692
+ 51 33693
+ 51 33694
* 208 25039
s 33696
* 6 1243
s 33698
= 1 33699
= 33699 1
+ 33694 51
+ 369 370
+ 369 33703
+ 369 33704
+ 5 33705
+ 5 33706
+ 5 33707
+ 51 33708
+ 33709 51
= 33710 1
+ 33693 51
+ 51 33712
+ 33708 51
+ 51 33714
= 33715 246
= 33714 1
+ 51 33692
+ 1 33718
spec 7439 33692 7441
+ 33692 51
+ 1 33721
+ 33707 51
+ 5 33723
= 33724 8
= 33723 1
+ 51 33691
+ 1 33727
spec 7439 33691 7441
+ 33691 51
+ 1 33730
+ 33706 51
+ 5 33732
= 33733 8
= 33732 1
+ 51 33690
+ 1 33736
spec 7439 33690 7441
+ 33690 51
+ 1 33739
+ 33705 51
+ 5 33741
= 33742 8
= 33741 1
+ 51 33689
+ 24584 33745
+ 369 246
= 33747 26046
spec 26037 51 26038
spec 33748 33689 33749
+ 33689 51
+ 24584 33751
+ 33704 51
+ 369 33753
= 33754 1249
= 33753 1
+ 51 33688
+ 24584 33757
spec 33748 33688 33749
+ 33688 51
+ 24584 33760
+ 33703 51
+ 369 33762
= 33763 1249
= 33762 1
+ 51 33681
+ 24584 33766
spec 33748 33681 33749
+ 33681 51
+ 24584 33769
+ 370 51
+ 369 33771
= 33772 1249
+ 370 1
+ 1 370
= 33774 33775
spec 15 33681 4142
spec 33776 51 33777
refl 33770
law 33779
subst 33773 33769 33766 33778 33780
+ 33703 1
+ 369 33774
= 33782 33783
+ 1361 5
+ 33785 1
= 33786 26034
all 33787
spec 23 24584 4142
spec 33788 33681 33789
spec 33784 51 33790
subst 33765 33770 33767 33781 33791
subst 33765 33767 33757 33768 33792
refl 33761
law 33794
subst 33764 33760 33757 33793 33795
+ 33704 1
+ 369 33782
= 33797 33798
spec 33788 33688 33789
spec 33799 51 33800
subst 33756 33761 33758 33796 33801
subst 33756 33758 33745 33759 33802
refl 33752
law 33804
subst 33755 33751 33745 33803 33805
+ 33705 1
+ 369 33797
= 33807 33808
spec 33788 33689 33789
spec 33809 51 33810
subst 33744 33752 33746 33806 33811
subst 33744 33746 33736 33750 33812
refl 33740
law 33814
subst 33743 33739 33736 33813 33815
+ 33706 1
+ 5 33807
= 33817 33818
spec 22 33690 7454
spec 33819 51 33820
subst 33735 33740 33737 33816 33821
subst 33735 33737 33727 33738 33822
refl 33731
law 33824
subst 33734 33730 33727 33823 33825
+ 33707 1
+ 5 33817
= 33827 33828
spec 22 33691 7454
spec 33829 51 33830
subst 33726 33731 33728 33826 33831
subst 33726 33728 33718 33729 33832
refl 33722
law 33834
subst 33725 33721 33718 33833 33835
+ 33708 1
+ 5 33827
= 33837 33838
spec 22 33692 7454
spec 33839 51 33840
subst 33717 33722 33719 33836 33841
subst 33717 33719 33694 33720 33842
refl 33713
law 33844
subst 33716 33712 33694 33843 33845
+ 33709 1
+ 51 33837
= 33847 33848
spec 6232 33693 6233
spec 33849 51 33850
subst 33711 33713 33695 33846 33851
s 33694
= 1 33710
+ 33694 0
s 33855
+ 33709 0
s 33857
= 33858 208
add0 33694
law 33860
refl 33856
law 33862
subst 33859 33855 33694 33861 33863
addS 33694 0
law 33865
subst 33711 33856 33853 33864 33866
refl 33702
law 33868
subst 33854 33702 33853 33867 33869
= 33699 208
= 33698 1
* 246 25943
+ 5 369
+ 5 33874
+ 51 33875
* 4020 33876
= 33877 1
+ 1 33689
+ 25943 33879
+ 5 33704
+ 33876 33881
= 33882 1
+ 25942 33879
+ 51 33884
+ 33875 33881
+ 51 33886
= 33887 246
= 33886 1
+ 25941 33879
+ 1 33890
+ 33874 33881
+ 5 33892
= 33893 8
= 33892 1
+ 24584 33879
+ 1 33896
+ 369 33881
+ 5 33898
= 33899 8
spec 26033 33689 26039
refl 33897
law 33902
subst 33900 33896 33691 33901 33903
+ 33874 1
= 33905 26032
spec 22 24584 7454
spec 33906 33879 33907
subst 33895 33897 33692 33904 33908
refl 33891
law 33910
subst 33894 33890 33692 33909 33911
+ 33875 1
+ 5 33905
= 33913 33914
spec 22 25941 7454
spec 33915 33879 33916
subst 33889 33891 33693 33912 33917
refl 33885
law 33919
subst 33888 33884 33693 33918 33920
+ 33876 1
+ 51 33913
= 33922 33923
spec 6232 25942 6233
spec 33924 33879 33925
subst 33883 33885 33694 33921 33926
* 51 25943
* 1 25943
+ 33928 33929
* 51 33876
* 5 33876
+ 33931 33932
= 33933 1
+ 25943 33929
+ 33876 33932
= 33936 33922
= 33932 1
* 1 25942
+ 52 33939
* 5 33875
+ 6249 33941
= 33942 1
+ 1 33939
+ 5 33941
= 33945 8
= 33941 1
* 1 25941
+ 24584 33948
* 5 33874
+ 369 33950
= 33951 1249
* 5 8
+ 369 59
= 33953 33954
spec 73 1 6260
spec 33955 24584 33956
refl 33949
law 33958
subst 33952 33948 33688 33957 33959
spec 33955 25941 33956
subst 33947 33949 33689 33960 33961
refl 33944
law 33963
subst 33946 33939 33689 33962 33964
+ 1 33941
= 33942 33966
refl 33940
law 33968
subst 33967 52 1 6253 33969
subst 33943 33944 33879 33965 33970
spec 6259 25942 6261
subst 33938 33940 33879 33971 33972
refl 33935
law 33974
subst 33937 33929 33879 33973 33975
+ 1 33932
= 33933 33977
= 33931 1
* 51 25942
+ 1233 33980
* 51 33875
+ 1233 33982
= 33983 1
+ 51 33980
+ 51 33982
= 33986 246
= 33982 1
* 51 25941
+ 55 33989
* 51 33874
+ 1952 33991
= 33992 1
+ 1 33989
+ 5 33991
= 33995 8
= 33991 1
* 51 24584
+ 55 33998
* 51 369
+ 1952 34000
= 34001 1
+ 1 33998
+ 5 34000
= 34004 8
spec 56 24584 4142
refl 34003
law 34007
subst 34005 33998 24584 34006 34008
+ 1 34000
= 34001 34010
refl 33999
law 34012
subst 34011 55 1 25410 34013
subst 34002 34003 25941 34009 34014
spec 6293 1 6294
spec 6292 24584 34016
subst 33997 33999 25941 34015 34017
refl 33994
law 34019
subst 33996 33989 25941 34018 34020
+ 1 33991
= 33992 34022
refl 33990
law 34024
subst 34023 55 1 25410 34025
subst 33993 33994 25942 34021 34026
spec 6292 25941 34016
subst 33988 33990 25942 34027 34028
refl 33985
law 34030
subst 33987 33980 25942 34029 34031
+ 1 33982
= 33983 34033
refl 33981
law 34035
subst 34034 1233 51 6282 34036
subst 33984 33985 25943 34032 34037
spec 6289 25942 6295
subst 33979 33981 25943 34038 34039
refl 33930
law 34041
subst 33978 33928 25943 34040 34042
subst 33934 33935 33880 33976 34043
spec 5099 25943 6302
subst 33878 33930 33880 34044 34045
subst 33878 33880 33694 33927 34046
* 246 25039
* 4020 1243
= 34049 5097
refl 34048
law 34051
subst 34050 25039 25943 26007 34052
* 1 1243
= 33698 34054
refl 33696
law 34056
subst 34055 208 246 6333 34057
subst 33872 34048 33873 34053 34058
subst 33872 33873 33694 34047 34059
refl 33697
law 34061
subst 33871 33696 33694 34060 34062
subst 33701 33853 33702 33870 34063
subst 33701 33702 33695 33852 34064
subst 33700 33697 33695 34065 34062
+ 51 25941
* 7331 34067
+ 51 33874
* 7333 34069
= 34070 1
+ 1 33879
+ 51 34072
+ 34067 34073
+ 5 33881
+ 51 34075
+ 34069 34076
= 34077 1
+ 25941 34073
+ 51 34079
+ 33874 34076
+ 51 34081
= 34082 246
= 34081 1
+ 24584 34073
+ 1 34085
+ 369 34076
+ 5 34087
= 34088 8
= 34087 1
+ 24584 34072
+ 51 34091
+ 369 34075
+ 51 34093
= 34094 246
= 34093 1
spec 26033 33879 26039
subst 34096 33897 33692 33904 34097
refl 34092
law 34099
subst 34095 34091 33692 34098 34100
spec 33748 34072 33749
subst 34090 34092 33718 34101 34102
refl 34086
law 34104
subst 34089 34085 33718 34103 34105
spec 33906 34073 33907
subst 34084 34086 33719 34106 34107
subst 34084 33719 33694 33720 34108
refl 34080
law 34110
subst 34083 34079 33694 34109 34111
+ 34069 1
+ 51 33905
= 34113 34114
spec 6232 25941 6233
spec 34115 34073 34116
subst 34078 34080 33695 34112 34117
* 51 34067
* 246 34067
+ 34119 34120
* 51 34069
* 4020 34069
+ 34122 34123
= 34124 1
+ 34067 34120
+ 34069 34123
= 34127 34113
= 34123 1
+ 1 33688
+ 34067 34130
+ 5 33703
+ 34069 34132
= 34133 1
+ 25941 34130
+ 51 34135
+ 33874 34132
+ 51 34137
= 34138 246
= 34137 1
+ 24584 34130
+ 1 34141
+ 369 34132
+ 5 34143
= 34144 8
spec 26033 33688 26039
refl 34142
law 34147
subst 34145 34141 33879 34146 34148
spec 33906 34130 33907
subst 34140 34142 34072 34149 34150
refl 34136
law 34152
subst 34139 34135 34072 34151 34153
spec 34115 34130 34116
subst 34134 34136 34073 34154 34155
* 1 34067
+ 34119 34157
* 5 34069
+ 34122 34159
= 34160 1
+ 34067 34157
+ 34069 34159
= 34163 34113
= 34159 1
+ 52 33948
+ 6249 33950
= 34167 1
+ 1 33948
+ 5 33950
= 34170 8
refl 34169
law 34172
subst 34171 33948 33688 33957 34173
+ 1 33950
= 34167 34175
refl 34166
law 34177
subst 34176 52 1 6253 34178
subst 34168 34169 34130 34174 34179
spec 6259 25941 6261
subst 34165 34166 34130 34180 34181
refl 34162
law 34183
subst 34164 34157 34130 34182 34184
+ 1 34159
= 34160 34186
= 34122 1
+ 1233 33989
+ 1233 33991
= 34190 1
+ 51 33989
+ 51 33991
= 34193 246
refl 34192
law 34195
subst 34194 33989 25941 34018 34196
= 34190 34022
refl 34189
law 34199
subst 34198 1233 51 6282 34200
subst 34191 34192 34067 34197 34201
spec 6289 25941 6295
subst 34188 34189 34067 34202 34203
refl 34158
law 34205
subst 34187 34119 34067 34204 34206
subst 34161 34162 34131 34185 34207
spec 5099 34067 6302
subst 34129 34158 34131 34208 34209
subst 34129 34131 34073 34156 34210
refl 34126
law 34212
subst 34128 34120 34073 34211 34213
+ 1 34123
= 34124 34215
refl 34121
law 34217
subst 34216 34119 34067 34204 34218
subst 34125 34126 34074 34214 34219
* 7333 1
+ 55 5097
= 34221 34222
spec 5100 246 5101
spec 34223 34067 34224
subst 34071 34121 34074 34220 34225
subst 34071 34074 33695 34118 34226
* 208 1
s 34228
* 7331 34229
* 7333 33685
= 34231 34221
= 33685 1
+ 25941 51
+ 33874 51
= 34235 1
+ 1 26009
spec 7439 24584 7441
+ 1 26054
+ 5 26056
= 34240 8
refl 34239
law 34242
subst 34241 26054 26009 26055 34243
spec 33906 51 33907
subst 34236 34239 34237 34244 34245
subst 34236 34237 34067 34238 34246
s 25941
= 1 34235
+ 25941 0
s 34250
+ 33874 0
s 34252
= 34253 208
add0 25941
law 34255
refl 34251
law 34257
subst 34254 34250 25941 34256 34258
addS 25941 0
law 34260
subst 34236 34251 34248 34259 34261
refl 34234
law 34263
subst 34249 34234 34248 34262 34264
= 33685 208
= 33684 1
* 246 1
* 4020 5
= 34269 1
+ 55 24584
+ 1952 369
= 34272 25961
refl 34271
law 34274
subst 34273 55 1 25410 34275
spec 5099 1 6302
subst 34270 34271 25941 34276 34277
= 33684 64
refl 34228
law 34280
subst 34279 208 246 6333 34281
subst 34267 34268 25941 34278 34282
refl 34229
law 34284
subst 34266 34228 25941 34283 34285
subst 34233 34248 34234 34265 34286
subst 34233 34234 34067 34247 34287
refl 34230
law 34289
subst 34232 34229 34067 34288 34290
* 1 33685
= 33686 34292
* 7321 34229
refl 34294
law 34295
subst 34293 7321 7331 7410 34296
subst 33687 34230 34068 34291 34297
subst 33687 34068 33695 34227 34298
subst 33687 33695 33697 34066 34299
subst 33683 208 5 24069 34300
mp 33677 33678 34301
intro 34302
mp 33674 4142 34303
intro 34304
gen 34305
mp 211 24062 34306
intro 34307
dne 34308
intro 34309
gen 34310
mp 377 33668 34311
intro 34312
spec 213 1 4142
mp 207 34314 22272
intro 34315
gen 34316
mp 368 34313 34317
intro 34318
imp 346 89
all 34320
= 29419 17
imp 34322 89
all 34323
imp 34324 89
imp 34325 89
imp 646 34326
imp 34327 89
imp 34328 89
all 34329
imp 34330 89
spec 330 6413 4142
spec 34331 17 34332
imp 654 89
all 34334
imp 34335 89
spec 34334 1 4142
imp 29426 654
* 411 1
+ 34339 5
= 34340 542
imp 34341 89
all 34342
imp 34343 89
imp 34344 89
imp 1032 34345
imp 34346 89
imp 34347 1041
all 34348
= 339 549
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
imp 337 34354
imp 34355 89
= 549 348
imp 34357 89
all 34358
imp 34359 89
imp 34360 89
imp 337 34361
imp 34362 89
imp 34356 34363
all 34364
all 34365
spec 359 127 4142
spec 34366 17 34367
spec 34349 5 34368
spec 34338 1 34369
mp 346 34370 4142
mp 355 34337 34371
intro 34372
mp 34336 4142 34373
intro 34374
gen 34375
mp 34321 34333 34376
intro 34377
dne 34378
gen 34379
gen 34380
gen 34381
mp 366 34319 34382
intro 34383
mp 345 4142 29549
intro 34385
dne 34386
mp 337 4142 34387
mp 343 4142 4142
intro 34389
intro 34390
mp 345 4142 34391
intro 34392
dne 34393
spec 494 1 4142
= 1 29562
subst 34396 339 142 4142 29570
subst 16854 339 348 29571 34397
mp 349 34395 34398
intro 34399
mp 496 4142 34400
intro 34401
gen 34402
mp 342 34394 34403
intro 34404
dne 34405
mp 352 34388 34406
intro 34407
intro 34408
gen 34409
gen 34410
gen 34411
gen 34412
mp 360 34384 34413
intro 34414
= 319 183
imp 34416 89
all 34417
imp 34418 89
imp 34419 89
imp 317 34420
imp 34421 89
imp 34422 89
all 34423
imp 34424 89
imp 329 34425
all 34426
= 24075 0
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
imp 24073 34432
imp 34433 89
imp 34434 89
all 34435
imp 34436 89
ind 329
+ 58 0
= 34439 0
imp 34440 89
all 34441
imp 34442 89
imp 34443 89
imp 250 34444
imp 34445 89
spec 34435 0 4142
mp 250 4142 32999
* 208 0
+ 34449 0
= 34450 0
spec 34441 0 4142
* 6 0
+ 34453 0
= 34454 1
mul0 208
law 34456
add0 34449
law 34458
subst 34455 34449 0 34457 34459
mp 34451 34452 34460
intro 34461
mp 34443 34448 34462
intro 34463
mp 34446 34447 34464
intro 34465
mp 34437 34438 34466
+ 601 5
= 34468 313
imp 34469 89
all 34470
imp 34471 89
imp 34472 89
imp 19930 34473
imp 34474 89
imp 34475 89
all 34476
imp 34477 89
mp 323 4142 4142
intro 34479
intro 34480
mp 325 4142 34481
intro 34482
dne 34483
+ 29600 5
= 34485 591
imp 34486 89
all 34487
imp 34488 89
imp 34489 89
imp 19974 34490
imp 34491 89
imp 34492 89
all 34493
imp 34494 89
= 6 313
imp 34496 89
= 7783 591
imp 34498 89
all 34499
imp 34500 89
+ 601 183
= 34502 313
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
imp 34501 34507
imp 34508 89
spec 34493 6 4142
imp 4915 89
imp 34511 7808
imp 7923 34512
spec 225 6 4142
spec 34513 313 34514
mp 26524 34515 4142
mp 34497 34516 4142
mp 34501 4142 34517
+ 318 6
= 34519 183
spec 34504 1 4142
+ 598 183
= 34522 1
s 319
s 29592
= 34525 208
refl 34524
law 34527
subst 34526 319 17 4142 34528
addS 318 5
law 34530
subst 34523 34524 183 34529 34531
mp 34520 34521 34532
intro 34533
mp 34506 34518 34534
intro 34535
mp 34509 34510 34536
intro 34537
mp 34495 4142 34538
intro 34539
+ 601 0
= 34541 313
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
imp 28286 34546
imp 34547 89
spec 34493 0 4142
spec 250 127 4142
mp 28286 4142 34550
* 313 208
+ 34552 0
= 34553 183
spec 34543 208 4142
+ 30003 0
= 34556 1
+ 318 313
= 29850 1
+ 64 1
+ 64 183
= 34560 34561
= 1 591
subst 5067 6 313 4142 5069
refl 313
law 34565
subst 34563 313 6 34564 34566
+ 58 6
refl 34568
law 34569
subst 34562 6 313 34567 34570
subst 34559 34519 183 34532 34571
mulS 313 1
law 34573
add0 34552
law 34575
subst 34557 34552 34558 34574 34576
subst 34557 34558 183 34572 34577
mp 34554 34555 34578
intro 34579
mp 34545 34551 34580
intro 34581
mp 34548 34549 34582
intro 34583
mp 34495 4142 34584
intro 34585
mp 34497 34540 34586
intro 34587
dne 34588
mp 34495 4142 34589
intro 34590
gen 34591
mp 322 34484 34592
intro 34593
dne 34594
intro 34595
mp 325 4142 29742
intro 34597
dne 34598
mp 317 34596 34599
mp 34478 4142 34600
intro 34601
gen 34602
mp 328 4142 34603
intro 34604
dne 34605
intro 34606
gen 34607
mp 34427 34467 34608
gen 34609
mp 331 34415 34610
intro 34611
imp 25871 298
imp 259 34613
all 34614
imp 34615 302
imp 34616 89
imp 34617 89
imp 259 34618
imp 34619 89
imp 34620 89
all 34621
imp 34622 89
imp 310 34623
all 34624
imp 1479 298
imp 259 34626
all 34627
imp 34628 215
imp 34629 89
imp 34630 89
imp 259 34631
imp 34632 89
imp 34633 89
all 34634
imp 34635 89
ind 310
= 59 183
imp 34638 89
all 34639
imp 34640 89
imp 1479 34641
imp 259 34642
all 34643
imp 117 89
imp 34644 34645
imp 34646 89
imp 34647 89
imp 250 34648
imp 34649 89
spec 34634 208 4142
= 246 0
imp 34652 89
all 34653
imp 34654 89
spec 196 0 4142
spec 4930 1 4931
spec 4929 0 34657
mp 259 34658 4142
mp 1479 34659 4142
mp 34655 34656 34660
intro 34661
dne 34662
intro 34663
intro 34664
gen 34665
mp 34644 4142 34666
mp 117 34667 7932
intro 34668
mp 34647 34448 34669
intro 34670
mp 34650 34651 34671
intro 34672
mp 34636 34637 34673
= 8 591
imp 34675 89
all 34676
imp 34677 89
imp 34678 298
imp 259 34679
all 34680
imp 34681 24868
imp 34682 89
imp 34683 89
imp 259 34684
imp 34685 89
imp 34686 89
all 34687
imp 34688 89
* 5 183
= 246 34690
imp 34691 89
all 34692
imp 34693 89
* 17 313
= 59 34695
imp 34696 89
all 34697
imp 34698 89
imp 25871 34699
imp 259 34700
all 34701
= 128 34690
imp 34703 89
all 34704
imp 34705 89
imp 34706 89
imp 34702 34707
imp 34708 89
imp 34709 89
imp 34694 34710
imp 34711 89
spec 34687 26001 4142
spec 266 1 4142
spec 265 6 34714
mp 259 34715 4142
spec 250 5 4142
mp 24022 34716 34717
mp 34694 4142 34718
imp 5067 89
spec 20664 183 20666
imp 393 446
imp 259 34722
spec 34723 1 4142
mp 259 34724 4142
spec 281 17 21390
spec 224 183 25149
mp 25871 34727 4142
mp 34720 34728 4142
mp 317 34726 34729
mp 294 34725 34730
mp 298 34721 34731
mp 34699 4142 34732
intro 34733
= 64 34690
spec 34697 5 4142
= 2552 34695
subst 1205 1 183 4142 12219
* 1 313
= 318 34739
spec 66 183 4142
spec 34740 5 34741
subst 34737 183 1 34738 34742
mp 34735 34736 34743
intro 34744
mp 34699 4142 34745
intro 34746
mp 34720 34734 34747
intro 34748
dne 34749
intro 34750
intro 34751
gen 34752
mp 34702 4142 34753
= 8 34690
imp 34755 89
all 34756
imp 34757 89
spec 14913 26001 14926
mp 136 34759 4142
spec 289 1 4142
spec 288 6 34761
mp 24022 34762 34717
mp 34758 34760 34763
mp 34706 34754 34764
intro 34765
mp 34709 34719 34766
intro 34767
mp 34712 34713 34768
intro 34769
intro 34770
mp 136 4142 4142
intro 34772
intro 34773
mp 303 4142 34774
intro 34775
dne 34776
mp 136 34771 34777
intro 34778
mp 301 4142 4142
intro 34780
intro 34781
mp 303 4142 34782
intro 34783
dne 34784
mp 301 34779 34785
intro 34786
mp 304 4142 4142
intro 34788
intro 34789
mp 306 4142 34790
intro 34791
dne 34792
mp 304 34787 34793
intro 34794
mp 306 4142 28935
intro 34796
dne 34797
mp 259 34795 34798
intro 34799
mp 307 34800 4142
mp 34689 4142 34801
intro 34802
gen 34803
mp 309 4142 34804
intro 34805
dne 34806
intro 34807
gen 34808
mp 34625 34674 34809
gen 34810
mp 312 34612 34811
intro 34812
+ 20679 1
= 34814 69
imp 34815 89
all 34816
imp 34817 89
= 25 20679
imp 34819 89
all 34820
imp 34821 89
= 128 31466
imp 34823 89
all 34824
imp 34825 89
+ 31466 1
= 34827 5
imp 34828 89
all 34829
imp 34830 89
imp 34831 136
imp 34826 34832
spec 30229 6249 30230
spec 34833 59 34834
= 5 6249
spec 30094 6249 30095
= 1 20679
refl 6249
law 34839
subst 34838 6249 5 17933 34840
mp 34836 34837 34841
mp 34822 34835 34842
= 34827 163
imp 34844 89
all 34845
imp 34846 89
imp 259 34847
imp 19720 34848
= 162 761
imp 34850 89
all 34851
imp 34852 89
imp 123 34853
imp 24933 34854
all 34855
spec 24862 5 24863
spec 34856 51 34857
spec 34849 1 34858
mp 21286 34859 21304
mp 259 34860 4142
mp 34818 34843 34861
intro 34862
gen 34863
gen 34864
mp 290 34813 34865
intro 34866
+ 4948 1
= 34868 4944
imp 34869 89
all 34870
imp 34871 89
= 10883 18
imp 34873 89
all 34874
imp 34875 89
imp 34876 2503
all 34877
spec 181 5 4142
spec 34878 1 34879
spec 179 51 34880
= 184 4944
imp 34882 89
all 34883
imp 34884 89
= 34868 183
imp 34886 89
all 34887
imp 34888 89
+ 10834 1
= 34890 313
imp 34891 89
all 34892
imp 34893 89
= 34890 5
imp 34895 89
all 34896
imp 34897 89
imp 7923 34898
imp 34894 34899
+ 10870 1
= 34901 17
imp 34902 89
all 34903
imp 34904 89
= 34901 5
imp 34906 89
all 34907
imp 34908 89
imp 123 34909
imp 34905 34910
all 34911
spec 140 4944 4142
spec 34912 6 34913
spec 34900 6314 34914
= 4944 6
imp 4950 34898
spec 125 4944 4142
spec 34917 6 34918
subst 5067 6 4020 4967 5069
subst 4950 4020 6 34920 4947
mp 34916 34919 34921
mp 34889 34915 34922
= 7 4944
imp 34924 89
all 34925
imp 34926 89
spec 24695 6314 24696
mp 188 34928 4142
= 208 6314
spec 6797 6314 6798
subst 6317 6314 246 6316 6331
subst 6313 246 6314 34932 6333
mp 34930 34931 34933
mp 34927 34929 34934
mp 34885 34923 34935
mp 34872 34881 34936
intro 34937
gen 34938
gen 34939
mp 283 34867 34940
intro 34941
= 1620 378
imp 34943 89
all 34944
imp 34945 89
* 127 64
= 34947 69
spec 34944 64 4142
* 142 1069
= 34950 1
* 268 5
* 761 17
= 34953 2552
refl 34952
law 34955
subst 34954 268 17 4142 34956
= 1 34953
spec 18109 5 18115
subst 34958 34952 34947 34959 34956
subst 34951 34952 69 34957 34960
mp 34948 34949 34961
intro 34962
mp 34946 4142 34963
intro 34964
gen 34965
mp 271 4142 34966
intro 34967
dne 34968
intro 34969
gen 34970
gen 34971
gen 34972
mp 280 34942 34973
intro 34974
+ 1233 1
= 34976 69
imp 34977 89
all 34978
imp 34979 89
= 34976 5
imp 34981 89
all 34982
imp 34983 89
imp 34984 259
imp 1237 34985
spec 4930 1233 4931
spec 34986 59 34987
= 51 1233
imp 9193 259
spec 125 51 4142
spec 34990 1233 34991
mp 34989 34992 26105
mp 1237 34988 34993
= 34976 163
imp 34995 89
all 34996
imp 34997 89
imp 259 34998
imp 523 34999
= 30275 761
imp 35001 89
all 35002
imp 35003 89
imp 123 35004
imp 389 35005
all 35006
spec 30290 5 30291
spec 35007 51 35008
spec 35000 1 35009
mp 255 35010 4142
mp 259 35011 4142
mp 34980 34994 35012
intro 35013
intro 35014
gen 35015
gen 35016
mp 267 34975 35017
intro 35018
gen 24030
mp 251 35019 35020
intro 35021
= 236 235
= 235 19632
imp 35024 21439
imp 24841 35025
= 19632 236
imp 35027 767
imp 2503 35028
all 35029
spec 241 5 4142
spec 35030 17 35031
spec 35026 1 35032
mp 405 35033 24872
= 1 6177
refl 235
law 35036
subst 35035 235 236 4142 35037
mp 35023 35034 35038
subst 1399 5 17 35039 6003
mp 37 4142 35040
intro 35041
imp 147 19634
imp 14917 19638
all 35044
spec 241 17 4142
spec 35045 5 35046
spec 35043 1 35047
mp 132 35048 4142
mp 237 35049 4142
mp 37 4142 35050
intro 35051
mp 24867 35042 35052
intro 35053
dne 35054
intro 35055
gen 35056
gen 35057
gen 35058
mp 245 35022 35059
intro 35060
= 26001 0
= 142 143
= 1 25704
refl 10488
law 35065
subst 35064 10488 127 21771 35066
subst 35063 0 1 22270 35067
subst 12315 128 17 4142 35068
intro 35069
= 34560 0
= 6354 0
imp 35072 206
spec 233 64 4142
spec 35073 1 35074
+ 1069 5
= 35076 1
= 1 34690
mulS 1 5
law 35079
refl 26001
law 35081
subst 35078 26001 34560 35080 35082
subst 35077 26001 0 4142 35083
mp 35071 35075 35084
mp 206 35070 35085
intro 35086
+ 6177 26001
+ 6177 0
= 35088 35089
+ 1 34690
= 35091 6319
= 34690 0
imp 35092 35093
+ 1 34695
= 35095 13
= 34695 5
imp 35096 35097
all 35098
spec 46 26001 4142
spec 35099 0 35100
spec 35094 6177 35101
* 142 183
+ 35103 34690
= 35104 1
* 128 6
* 10882 183
= 35107 1
* 17 6
* 127 183
= 35110 1
+ 35103 0
= 1 35112
add0 6177
law 35114
refl 35089
law 35116
subst 35113 35089 6177 35115 35117
= 1 35103
refl 6177
law 35120
subst 35119 6177 35109 4142 35121
subst 35111 6177 35089 35118 35122
= 35107 6179
refl 35106
law 35125
subst 35124 128 17 4142 35126
subst 35108 35109 35089 35123 35127
+ 7000 127
+ 64 35129
+ 1 35130
= 1 35107
* 5080 4020
* 11135 5076
= 35134 1
+ 6196 35129
+ 6198 1
= 35137 6355
spec 22 64 7454
spec 35138 35129 35139
* 127 4020
+ 6238 35141
* 142 5076
+ 6241 35143
= 35144 1
+ 6196 35141
+ 6198 35143
= 35147 35137
= 35143 1
spec 11111 7000 11112
+ 31466 163
+ 20707 161
= 35152 1
+ 127 163
+ 142 161
= 35155 143
refl 35154
law 35157
subst 35156 163 7000 7419 35158
= 35152 25688
spec 53 127 4142
refl 35151
law 35162
subst 35160 31466 127 35161 35163
subst 35153 35154 10032 35159 35164
* 142 246
+ 20707 1620
= 35166 35167
spec 33295 51 33296
spec 35168 5 35169
subst 35149 35151 10032 35165 35170
subst 35149 10032 35129 35150 35171
refl 35146
law 35173
subst 35148 35141 35129 35172 35174
+ 1 35143
= 35144 35176
refl 35142
law 35178
subst 35177 6238 6196 6263 35179
subst 35145 35146 35136 35175 35180
* 11135 1
+ 59 1620
= 35182 35183
spec 79 127 30776
spec 35184 4020 35185
subst 35135 35142 35136 35181 35186
subst 35135 35136 35131 35140 35187
* 5080 6
* 11135 183
= 35190 35182
refl 35189
law 35192
subst 35191 6 4020 4967 35193
subst 35124 128 5080 11113 35126
subst 35108 35189 35133 35194 35195
subst 35108 35133 35131 35188 35196
subst 35132 35106 35131 35197 35126
+ 35129 6196
+ 945 142
+ 35200 6198
= 35201 1
+ 64 127
+ 1 35203
+ 7000 35204
+ 1069 142
+ 5 35206
+ 945 35207
= 35208 1
+ 7000 35203
+ 1 35210
+ 945 35206
+ 5 35212
= 35213 8
+ 945 6354
+ 1069 7346
= 35215 35216
spec 7361 64 7362
spec 35217 127 35218
refl 35211
law 35220
subst 35214 35210 35130 35219 35221
spec 7361 1 7362
spec 32529 35203 35223
subst 35209 35211 35131 35222 35224
+ 127 6196
+ 7000 35226
+ 142 6198
+ 945 35228
= 35229 7346
= 35228 1
+ 127 64
+ 1 35232
+ 142 1069
+ 5 35234
= 35235 8
spec 11111 64 11112
refl 35233
law 35238
subst 35236 35232 35203 35237 35239
spec 10865 64 31086
subst 35231 35233 35204 35240 35241
refl 35227
law 35243
subst 35230 35226 35204 35242 35244
+ 35200 1
+ 945 143
= 35246 35247
+ 2086 5
+ 35249 1
= 35250 7357
all 35251
spec 23 7000 4142
spec 35252 127 35253
spec 35248 6196 35254
subst 35202 35227 35205 35245 35255
subst 35202 35205 35131 35225 35256
+ 35129 26001
+ 35200 34690
= 35259 35246
= 34690 1
= 34690 59
subst 35262 6 4020 4967 35082
subst 35261 6238 6196 6263 35263
refl 35258
law 35265
subst 35260 26001 6196 35264 35266
= 35104 35091
= 35103 1
= 35103 1620
subst 35270 6 4020 4967 35121
subst 35269 35141 35129 35172 35271
refl 35088
law 35273
subst 35268 6177 35129 35272 35274
subst 35105 35258 35199 35267 35275
subst 35105 35199 35131 35257 35276
subst 35105 35131 35106 35198 35277
subst 35105 35106 35089 35128 35278
mp 35090 35102 35279
mp 35062 35087 35280
mp 12314 4142 35281
intro 35282
gen 35283
mp 131 4142 35284
intro 35285
dne 35286
intro 35287
intro 35288
gen 35289
gen 35290
gen 35291
mp 242 35061 35292
intro 35293
= 9499 0
= 208 0
imp 35295 35296
imp 232 35297
all 35298
= 6319 0
imp 35300 2638
ind 232
mp 35301 35302 22266
= 9 0
nz 8
law 35305
addS 5 1
law 35307
subst 9501 9499 9 35308 9505
subst 9498 9499 0 4142 35309
mp 35304 35306 35310
intro 35311
dne 35312
intro 35313
intro 35314
gen 35315
mp 35299 35303 35316
gen 35317
mp 234 35294 35318
intro 35319
spec 12734 1 12735
spec 7925 5 35321
spec 13855 1 13856
mp 123 35323 4142
mp 202 35324 4142
mp 201 35322 35325
mp 219 35326 4142
mp 14556 14557 35327
intro 35328
dne 35329
intro 35330
intro 35331
gen 35332
gen 35333
mp 230 35320 35334
intro 35335
mp 207 34314 4142
spec 1292 1 4142
+ 591 5
= 35339 1
= 1 148
refl 150
law 35342
subst 35341 150 17 4142 35343
subst 1501 17 150 35344 6038
= 35339 143
+ 10807 1
+ 10858 5
= 35348 1
+ 10858 1
= 35350 11118
spec 6232 127 6233
spec 35351 1 35352
subst 35349 10861 11102 11116 35353
= 35339 13
refl 695
law 35356
subst 35355 313 10807 25716 35357
subst 35340 35347 11102 35354 35358
subst 35340 11102 11099 11133 35359
subst 35346 208 5 24069 35360
subst 35340 150 17 35345 35361
mp 7916 35338 35362
intro 35363
mp 1294 4142 35364
intro 35365
gen 35366
mp 211 35337 35367
intro 35368
dne 35369
mp 7919 4142 35370
intro 35371
= 127 128
subst 35373 0 1 22270 10494
subst 4530 25 5 4142 35374
mp 37 4142 35375
intro 35376
dne 35377
mp 7919 4142 35378
intro 35379
mp 207 35372 35380
intro 35381
dne 35382
mp 7919 4142 35383
intro 35384
gen 35385
mp 122 4142 35386
intro 35387
dne 35388
intro 35389
intro 35390
gen 35391
gen 35392
mp 226 35336 35393
intro 35394
= 8 183
imp 35396 89
all 35397
imp 35398 89
imp 1160 35399
all 35400
imp 221 35401
all 35402
imp 112 89
imp 35404 1479
all 35405
ind 221
mp 112 4142 22206
intro 35408
dne 35409
intro 35410
gen 35411
mp 35406 35407 35412
spec 189 17 7930
spec 24869 1 4142
imp 665 28308
spec 190 17 4142
spec 35416 1 35417
mp 136 35418 4142
subst 12731 208 5 24069 35419
mp 7919 4142 35420
intro 35421
mp 302 35415 35422
mp 294 35414 35423
subst 34678 208 5 24069 35424
mp 21313 4142 35425
intro 35426
gen 35427
mp 211 35337 35428
intro 35429
dne 35430
mp 35399 4142 35431
intro 35432
spec 112 6 4142
subst 25871 0 1 22270 35434
mp 35399 4142 35435
intro 35436
mp 207 35433 35437
intro 35438
dne 35439
intro 35440
gen 35441
intro 35442
gen 35443
mp 35403 35413 35444
mp 222 35395 35445
intro 35446
imp 35296 89
= 6 208
imp 35449 89
all 35450
imp 35451 89
imp 35448 35452
imp 213 35453
all 35454
= 0 208
imp 35456 89
all 35457
imp 35458 89
imp 2647 35459
ind 213
dne 16399
intro 35462
mp 35460 35461 35463
= 208 208
spec 35450 1 4142
refl 208
law 35467
mp 35465 35466 35468
intro 35469
intro 35470
intro 35471
gen 35472
mp 35455 35464 35473
mp 214 35447 35474
intro 35475
mp 201 35322 4142
spec 125 1 4142
spec 124 5 35478
subst 1399 5 1 4142 6003
mp 1205 35479 35480
mp 219 35477 35481
mp 14556 14557 35482
intro 35483
intro 35484
gen 35485
gen 35486
mp 205 35476 35487
intro 35488
nz 1
law 35490
= 9499 4951
= 6411 6319
imp 35493 7827
+ 1 183
= 35495 13
= 183 5
imp 35496 35497
all 35498
spec 46 208 4142
spec 35499 0 35500
spec 35494 5 35501
subst 33006 5 4951 10498 4142
subst 9502 6343 7 33016 9507
subst 9502 7 4951 35503 35504
mp 35492 35502 35505
mp 35296 35491 35506
mp 89 4142 35507
intro 35508
gen 35509
mp 194 4142 35510
intro 35511
dne 35512
intro 35513
gen 35514
mp 197 35489 35515
intro 35516
spec 24691 1 4142
+ 313 5
= 35519 208
= 1 150
refl 25
law 35522
subst 35521 25 5 4142 35523
subst 1399 5 25 35524 6003
= 35519 1
+ 51 42
s 25
s 150
= 1 35529
= 35529 1
+ 42 51
+ 5063 51
= 35533 1
+ 1 5076
spec 7439 17 7441
+ 1 4948
+ 5 10834
= 35538 8
refl 35537
law 35540
subst 35539 4948 5076 10833 35541
+ 5063 1
= 35543 6216
spec 22 17 7454
spec 35544 51 35545
subst 35534 35537 35535 35542 35546
subst 35534 35535 35527 35536 35547
s 42
= 1 35533
+ 42 0
s 35551
+ 5063 0
s 35553
= 35554 208
add0 42
law 35556
refl 35552
law 35558
subst 35555 35551 42 35557 35559
addS 42 0
law 35561
subst 35534 35552 35549 35560 35562
refl 35532
law 35564
subst 35550 35532 35549 35563 35565
= 35529 208
refl 35528
law 35568
subst 35567 25 42 23121 35569
subst 35531 35549 35532 35566 35570
subst 35531 35532 35527 35548 35571
subst 35530 35528 35527 35572 35569
+ 10807 5
= 35574 1
+ 51 150
= 35576 246
refl 6227
law 35578
subst 35577 25 42 23121 35579
= 35347 10861
spec 6232 17 6233
spec 35581 1 35582
subst 35575 6227 35527 35580 35583
= 35519 13
refl 184
law 35586
subst 35585 183 5076 10848 35587
subst 35526 6226 35527 35584 35588
subst 35526 35527 35528 35573 35589
subst 35520 25 5 35525 35590
mp 185 35518 35591
intro 35592
mp 24693 4142 35593
intro 35594
gen 35595
mp 122 4142 35596
intro 35597
dne 35598
intro 35599
gen 35600
gen 35601
mp 191 35517 35602
intro 35603
spec 145 1 4142
+ 128 5
= 35606 18
= 10883 128
= 10882 127
imp 35608 35609
= 28520 8
= 28519 5
imp 35611 35612
all 35613
spec 40 128 4142
spec 35614 17 35615
spec 35610 5 35616
+ 10882 17
= 35618 1
+ 1 5063
+ 148 5
= 1 35621
= 35621 1
+ 10801 5
= 35624 1
+ 5 5080
spec 32 127 6220
+ 17 10882
= 35628 25
refl 6216
law 35630
subst 35629 128 5080 11113 35631
+ 10801 1
+ 17 143
= 35633 35634
spec 26241 127 26242
spec 35635 1 35636
subst 35625 6216 35626 35632 35637
subst 35625 35626 35620 35627 35638
= 35621 13
refl 174
law 35641
subst 35640 150 5063 23404 35642
subst 35623 35543 35620 35639 35643
subst 35622 174 35620 35644 35642
+ 5080 5
+ 11135 17
= 35647 1
+ 1 150
+ 5 148
= 35650 8
refl 35649
law 35652
subst 35651 150 5063 23404 35653
spec 11148 5 11149
subst 35648 35649 35620 35654 35655
= 35618 42
refl 35606
law 35658
subst 35657 128 5080 11113 35659
subst 35619 35646 35620 35656 35660
subst 35619 35620 174 35645 35661
subst 35619 174 18 4142 35662
mp 35607 35617 35663
mp 129 35605 35664
intro 35665
mp 147 4142 35666
intro 35667
gen 35668
mp 177 4142 35669
intro 35670
dne 35671
intro 35672
gen 35673
gen 35674
gen 35675
mp 182 35604 35676
intro 35677
= 25619 161
imp 35679 89
all 35680
imp 35681 89
= 25631 2326
imp 35683 89
all 35684
imp 35685 89
+ 7000 1620
+ 2326 35687
= 35688 161
spec 35684 35687 4142
+ 945 64
+ 5235 35691
= 35692 2246
= 1 30511
refl 505
law 35695
subst 35694 505 142 4142 35696
subst 4664 142 505 35697 5072
* 30511 5
+ 945 35699
+ 5235 35700
* 30511 1
= 35701 35702
= 1 10882
subst 35704 128 17 4142 10955
subst 1501 17 128 35705 6038
= 35701 1
+ 7000 2086
+ 11725 35708
+ 64 35709
* 505 128
* 30511 10882
= 1 35712
= 35712 1
+ 5 394
* 35715 5080
+ 17 542
* 35717 11135
= 35718 1
+ 64 7000
+ 11725 2086
+ 35720 35721
+ 1069 945
+ 2126 9464
+ 35723 35724
= 35725 1
+ 7000 35721
+ 64 35727
+ 945 35724
+ 1069 35729
= 35730 6354
+ 945 30588
+ 2126 7346
= 35732 35733
spec 7361 11725 7362
spec 35734 2086 35735
refl 35728
law 35737
subst 35731 35727 35709 35736 35738
+ 35723 1
= 35740 35216
spec 6399 7000 6400
spec 35741 35721 35742
subst 35726 35728 35710 35739 35743
* 5 5080
* 394 5080
+ 35745 35746
* 17 11135
* 542 11135
+ 35748 35749
= 35750 1
+ 35720 35746
+ 35723 35749
= 35753 35740
= 35749 1
+ 1588 2326
+ 5166 5235
= 35757 1
+ 11725 2326
+ 2126 5235
= 35760 30588
spec 31147 127 31148
refl 35759
law 35763
subst 35761 2326 2086 35762 35764
+ 1 5235
= 35757 35766
refl 35756
law 35768
subst 35767 1588 11725 31149 35769
subst 35758 35759 35721 35765 35770
spec 23854 1 23855
spec 11374 127 35772
subst 35755 35756 35721 35771 35773
refl 35752
law 35775
subst 35754 35746 35721 35774 35776
+ 1 35749
= 35750 35778
= 35748 1
+ 59 7000
+ 69 945
= 35782 7347
refl 35781
law 35784
subst 35783 59 64 20582 35785
spec 30720 1 30721
spec 72 127 35787
subst 35780 35781 35720 35786 35788
refl 35747
law 35790
subst 35779 35745 35720 35789 35791
subst 35751 35752 35722 35777 35792
* 35717 1
+ 70 2719
= 35794 35795
* 150 1
+ 268 59
= 35797 35798
all 35799
spec 80 5 4142
spec 35800 394 35801
spec 35796 5080 35802
subst 35719 35747 35722 35793 35803
subst 35719 35722 35710 35744 35804
* 35715 128
* 35717 10882
= 35807 35794
refl 35806
law 35809
subst 35808 128 5080 11113 35810
* 1 10882
= 35712 35812
spec 23190 5 23191
refl 35711
law 35815
subst 35813 505 35715 35814 35816
subst 35714 35806 35716 35811 35817
subst 35714 35716 35710 35805 35818
subst 35713 35711 35710 35819 35816
+ 11725 7000
+ 64 35821
+ 2086 35822
+ 2126 945
+ 1069 35824
+ 9464 35825
= 35826 1
+ 2086 35821
+ 64 35828
+ 9464 35824
+ 1069 35830
= 35831 6354
= 35830 1
+ 2086 7000
+ 11725 35834
+ 9464 945
+ 2126 35836
= 35837 30588
+ 9464 1
+ 1 9464
= 35839 35840
spec 15 2086 4142
spec 35841 7000 35842
refl 35835
law 35844
subst 35838 35834 35708 35843 35845
+ 9464 30588
+ 2126 35839
= 35847 35848
+ 3365 8
+ 3365 1
+ 5 35851
= 35850 35852
all 35853
spec 34 2086 4142
spec 35854 11725 35855
spec 35849 7000 35856
subst 35833 35835 35709 35846 35857
refl 35829
law 35859
subst 35832 35828 35709 35858 35860
+ 9464 6354
+ 1069 35839
= 35862 35863
spec 35854 64 35855
spec 35864 35821 35865
subst 35827 35829 35710 35861 35866
* 505 1
+ 7000 35868
+ 2086 35869
+ 9464 35700
= 35871 35839
= 35700 1
+ 64 11725
+ 7000 35874
+ 1069 2126
+ 945 35876
= 35877 1
+ 7000 11725
+ 64 35879
+ 945 2126
+ 1069 35881
= 35882 6354
spec 7348 11725 7349
refl 35880
law 35885
subst 35883 35879 35821 35884 35886
spec 35217 11725 35218
subst 35878 35880 35822 35887 35888
= 35700 7346
= 35699 1
* 35715 1
* 35717 5
= 35893 1
+ 59 1588
+ 69 5166
= 35896 1
+ 64 1588
+ 1069 5166
= 35899 6354
refl 35898
law 35901
subst 35900 1588 11725 31149 35902
= 35896 23825
refl 35895
law 35905
subst 35904 59 64 20582 35906
subst 35897 35898 35874 35903 35907
spec 35796 1 35802
subst 35894 35895 35874 35908 35909
= 35699 64
refl 35868
law 35912
subst 35911 505 35715 35814 35913
subst 35891 35892 35874 35910 35914
refl 35869
law 35916
subst 35890 35868 35874 35915 35917
subst 35873 35875 35822 35889 35918
refl 35870
law 35920
subst 35872 35869 35822 35919 35921
+ 1 35700
= 35701 35923
+ 2326 35869
refl 35925
law 35926
subst 35924 2326 2086 35762 35927
subst 35707 35870 35823 35922 35928
subst 35707 35823 35710 35867 35929
subst 35707 35710 35711 35820 35930
subst 35703 128 17 35706 35931
subst 35693 505 142 35698 35932
mp 35689 35690 35933
intro 35934
mp 35686 4142 35935
intro 35936
gen 35937
mp 131 4142 35938
intro 35939
dne 35940
mp 35682 4142 35941
intro 35942
gen 35943
mp 146 4142 35944
intro 35945
dne 35946
intro 35947
intro 35948
gen 35949
gen 35950
gen 35951
gen 35952
mp 173 35678 35953
intro 35954
+ 3332 1
= 35956 148
imp 35957 89
all 35958
imp 35959 89
+ 2329 1
= 35961 3332
imp 35962 89
all 35963
imp 35964 89
+ 3332 8
= 35966 148
spec 35963 8 4142
+ 2329 18
= 35969 5080
+ 30511 1
= 35969 35971
= 35969 1
+ 5 10855
+ 1 35974
+ 505 128
+ 30511 10882
= 1 35977
= 35977 1
+ 35715 5080
+ 35717 11135
= 35981 1
+ 1 10855
+ 5 35983
spec 32 10855 6220
+ 394 5080
+ 5 35986
+ 542 11135
+ 17 35988
= 35989 25
= 35988 1
+ 1 3332
+ 5 2329
= 35993 8
spec 23190 127 23191
refl 35992
law 35996
subst 35994 3332 10855 35995 35997
+ 549 8
+ 5 12708
= 35999 36000
all 36001
spec 34 394 4142
spec 36002 1 36003
spec 10825 127 36004
subst 35991 35992 35983 35998 36005
refl 35987
law 36007
subst 35990 35986 35983 36006 36008
+ 35717 1
+ 17 2669
= 36010 36011
spec 26241 394 26242
spec 36012 5080 36013
subst 35982 35987 35984 36009 36014
subst 35982 35984 35975 35985 36015
+ 35715 128
+ 35717 10882
= 36018 36010
refl 36017
law 36020
subst 36019 128 5080 11113 36021
+ 1 10882
= 35977 36023
refl 35976
law 36025
subst 36024 505 35715 35814 36026
subst 35979 36017 35980 36022 36027
subst 35979 35980 35975 36016 36028
subst 35978 35976 35975 36029 36026
+ 10855 13
+ 142 542
+ 36032 5330
= 36033 1
+ 1 35715
+ 127 36035
+ 5 35717
+ 142 36037
= 36038 1
+ 127 35715
+ 1 36040
+ 142 35717
+ 5 36042
= 36043 8
+ 142 25
= 36045 35634
spec 11123 5 11124
spec 36046 394 36047
refl 36041
law 36049
subst 36044 36040 35974 36048 36050
spec 10865 35715 31086
subst 36039 36041 35975 36051 36052
+ 394 13
+ 127 36054
+ 542 5330
+ 142 36056
= 36057 143
= 36056 1
+ 1 505
+ 5 30511
= 36061 8
refl 36060
law 36063
subst 36062 505 35715 35814 36064
spec 10825 5 36004
subst 36059 36060 36035 36065 36066
refl 36055
law 36068
subst 36058 36054 36035 36067 36069
+ 36032 1
+ 142 2669
= 36071 36072
= 23585 11120
all 36074
spec 23 127 4142
spec 36075 394 36076
spec 36073 13 36077
subst 36034 36055 36036 36070 36078
subst 36034 36036 35975 36053 36079
+ 10855 8
+ 36032 18
= 36082 36071
refl 36081
law 36084
subst 36083 8 13 6381 36085
+ 1 18
= 35969 36087
refl 35966
law 36089
subst 36088 3332 10855 35995 36090
subst 35973 36081 36031 36086 36091
subst 35973 36031 35975 36080 36092
subst 35973 35975 35976 36030 36093
subst 35972 128 17 35706 36094
subst 35970 505 142 35698 36095
mp 35967 35968 36096
intro 36097
mp 35965 4142 36098
intro 36099
gen 36100
mp 131 4142 36101
intro 36102
dne 36103
mp 35960 4142 36104
intro 36105
gen 36106
mp 146 4142 36107
intro 36108
dne 36109
intro 36110
intro 36111
gen 36112
gen 36113
gen 36114
gen 36115
mp 160 35955 36116
intro 36117
= 10863 17
spec 15653 8 4142
+ 394 18
= 36121 1
= 36121 13
= 1 28519
subst 36124 10882 127 4142 28636
subst 3894 127 10882 36125 6182
+ 1 11135
+ 28519 5
= 1 36128
= 36128 1
+ 28798 5
= 36131 1
+ 5 11110
spec 32 142 6220
+ 17 505
= 36135 25
spec 10814 1 10815
refl 10864
law 36138
subst 36136 143 11110 36137 36139
+ 28798 1
+ 17 2518
= 36141 36142
spec 26241 142 26242
spec 36143 1 36144
subst 36132 10864 36133 36140 36145
subst 36132 36133 36127 36134 36146
= 36128 13
spec 10814 5 10815
refl 10883
law 36150
subst 36148 10882 11135 36149 36151
subst 36130 11147 36127 36147 36152
subst 36129 10883 36127 36153 36151
+ 142 13
+ 394 5330
= 36156 1
+ 5 28519
= 36158 8
refl 36023
law 36160
subst 36159 10882 11135 36149 36161
spec 10826 1 10827
spec 11122 5 36163
subst 36157 36023 36127 36162 36164
= 36121 2518
refl 10863
law 36167
subst 36166 8 13 6381 36168
subst 36122 36155 36127 36165 36169
subst 36122 36127 10883 36154 36170
subst 36123 10882 127 36126 36171
subst 36122 128 17 35706 36172
mp 36119 36120 36173
intro 36174
mp 15655 4142 36175
intro 36176
gen 36177
mp 131 4142 36178
intro 36179
dne 36180
mp 2503 4142 36181
intro 36182
gen 36183
mp 131 4142 36184
intro 36185
dne 36186
intro 36187
intro 36188
gen 36189
gen 36190
gen 36191
mp 141 36118 36192
intro 36193
= 4951 1
spec 121 0 4142
= 4953 1
subst 36197 5 1 4142 4957
mp 36195 36196 36198
intro 36199
intro 36200
gen 36201
gen 36202
mp 126 36194 36203
intro 36204
= 6314 208
spec 115 51 4142
subst 3222 208 246 6333 35468
subst 6318 246 208 36208 6316
mp 36206 36207 36209
intro 36210
gen 36211
mp 118 36205 36212
intro 36213
spec 110 1 4142
mp 3 36215 6005
intro 36216
gen 36217
mp 113 36214 36218
intro 36219
= 6319 1
spec 105 0 4142
mp 36221 36222 6323
intro 36223
gen 36224
mp 108 36220 36225
intro 36226
* 1 0
= 36228 0
spec 100 0 4142
mul0 1
law 36231
mp 36229 36230 36232
intro 36233
gen 36234
mp 103 36227 36235
intro 36236
spec 95 1 4142
mp 56 36238 25410
intro 36239
gen 36240
mp 98 36237 36241
intro 36242
spec 90 51 4142
mp 53 36244 6253
intro 36245
gen 36246
mp 93 36243 36247
intro 36248
* 69 208
* 17 236
= 36250 36251
imp 84 36252
all 36253
* 59 0
* 5 36228
= 36255 36256
ind 84
* 69 0
= 36259 1
= 5961 70
= 1 5960
refl 36228
law 36263
subst 36262 36228 0 36232 36264
subst 36261 0 36228 36265 5966
subst 6022 5960 36256 36266 5967
mul0 59
law 36268
subst 36260 0 36256 36267 36269
mp 36257 36258 36270
* 378 6
= 36272 1
+ 82 69
* 378 5
+ 36275 378
= 36276 1
+ 83 69
+ 33610 378
= 36279 1
+ 59 5
* 17 36281
+ 69 17
* 127 36283
= 36284 268
= 1 35109
mulS 5 1
law 36287
refl 236
law 36289
subst 36286 236 36281 36288 36290
refl 36282
law 36292
subst 36285 36281 236 36291 36293
= 1 36284
* 127 818
+ 33610 268
= 36296 36297
spec 31476 59 31477
spec 36298 5 36299
subst 36295 36282 36278 36300 36293
subst 36280 36282 36251 36294 36301
= 36276 32823
refl 36274
law 36304
subst 36303 82 83 4142 36305
subst 36277 36278 36251 36302 36306
mulS 69 1
law 36308
subst 36273 36274 36251 36307 36309
intro 36310
gen 36311
mp 36254 36271 36312
gen 36313
gen 36314
mp 87 36249 36315
intro 36316
* 3300 5
= 36318 1
* 1 18
* 5 3300
= 36321 1
+ 2552 64
+ 7000 1069
= 36324 1
+ 70 64
+ 163 1069
= 36327 800
spec 66 1 4142
spec 65 5 36329
refl 36326
law 36331
subst 36328 64 59 36330 36332
= 36324 6251
spec 65 17 36329
refl 36323
law 36336
subst 36334 2552 70 36335 36337
subst 36325 36326 77 36333 36338
* 5 128
+ 7000 59
= 36340 36341
spec 73 17 6260
spec 36342 5 36343
subst 36322 36323 77 36339 36344
* 3300 1
* 1 3300
= 36346 36347
spec 66 18 4142
spec 36348 1 36349
subst 36319 36320 77 36345 36350
gen 36351
gen 36352
gen 36353
mp 81 36317 36354
intro 36355
* 17 9499
+ 69 235
= 36357 36358
imp 72 36359
all 36360
* 5 6319
+ 59 5960
= 36362 36363
ind 72
* 17 4951
= 36366 1
= 69 1
+ 59 0
+ 69 0
= 36370 818
refl 36369
law 36372
subst 36371 0 5960 5967 36373
= 1 36370
add0 59
law 36376
subst 36375 36369 59 36377 36373
subst 36368 36369 36363 36374 36378
= 36366 70
refl 36362
law 36381
subst 36380 6319 1 6323 36382
subst 36367 59 36363 36379 36383
mp 36364 36365 36384
* 127 9500
= 36386 1
* 17 9
* 127 9487
= 36389 1
+ 68 17
* 127 18
+ 36392 127
= 36393 1
+ 71 17
+ 378 163
+ 36396 127
= 36397 1
+ 70 17
+ 69 36399
+ 163 127
+ 378 36401
= 36402 787
mulS 17 1
law 36404
subst 35035 235 36399 36405 35037
refl 36400
law 36407
subst 36403 36399 235 36406 36408
+ 36396 1
+ 378 800
= 36410 36411
+ 22014 1
+ 751 8
= 36413 36414
all 36415
spec 23 69 4142
spec 36416 70 36417
spec 36412 17 36418
subst 36398 36400 36358 36409 36419
= 36393 5080
refl 36391
law 36422
subst 36421 68 71 4142 36423
subst 36394 36395 36358 36420 36424
mulS 17 8
law 36426
subst 36390 36391 36358 36425 36427
= 36386 268
refl 36357
law 36430
subst 36429 9499 9 35308 36431
subst 36387 36388 36358 36428 36432
intro 36433
gen 36434
mp 36361 36385 36435
gen 36436
gen 36437
mp 75 36356 36438
intro 36439
= 236 6413
imp 65 36441
all 36442
= 36228 48
ind 65
= 5960 1
subst 36446 0 48 9995 36232
mp 36444 36445 36447
= 35109 1
= 36283 1
spec 62 1 4142
spec 61 5 36451
subst 10097 6413 6186 36452 6427
= 36283 42
refl 36281
law 36455
subst 36454 59 64 4142 36456
subst 36450 6186 6413 36453 36457
subst 36449 36281 6413 36458 36288
intro 36459
gen 36460
mp 36443 36448 36461
gen 36462
mp 67 36440 36463
intro 36464
* 6 208
+ 236 208
= 36466 36467
imp 61 36468
all 36469
+ 36228 0
= 34449 36471
ind 61
= 34453 1
+ 5960 0
= 1 36475
add0 36228
law 36477
refl 36471
law 36479
subst 36476 36471 36228 36478 36480
subst 6022 36228 36471 36481 36265
subst 36474 0 36471 36482 34457
mp 36472 36473 36483
* 183 6
= 36485 1
+ 28339 183
= 36487 1
+ 60 6
+ 69 5
+ 36490 183
= 36491 1
+ 60 5
s 36493
+ 36490 17
s 36495
= 36496 1
+ 36281 1
s 36498
+ 36283 5
s 36500
= 36501 1
+ 36281 208
+ 36283 6
= 36504 6411
refl 36503
law 36506
subst 36505 36281 236 36291 36507
= 1 36504
addS 36281 1
law 36510
subst 36509 36503 36499 36511 36507
subst 36502 36503 36467 36508 36512
= 36496 208
+ 36490 1
+ 818 5
= 36515 36516
+ 475 1
+ 787 5
= 36518 36519
all 36520
spec 29 59 4142
spec 36521 1 36522
spec 36517 5 36523
refl 36494
law 36525
subst 36514 36493 36498 36524 36526
subst 36497 36499 36467 36513 36527
addS 60 5
law 36529
subst 36492 36494 36467 36528 36530
= 36487 35495
subst 36532 58 60 4142 34570
subst 36488 36489 36467 36531 36533
mulS 6 1
law 36535
subst 36486 34568 36467 36534 36536
intro 36537
gen 36538
mp 36470 36484 36539
gen 36540
mp 63 36465 36541
intro 36542
* 51 208
= 36544 208
imp 56 36545
all 36546
= 14434 0
ind 56
mp 36548 36549 14514
* 51 6
= 36551 1
+ 55 51
+ 1952 51
= 36554 1
+ 55 0
s 36556
+ 1952 0
s 36558
= 36559 1
subst 25409 55 1 4142 25412
= 36559 208
add0 55
law 36563
refl 36557
law 36565
subst 36562 36556 55 36564 36566
subst 36560 25402 208 36561 36567
addS 55 0
law 36569
subst 36555 36557 208 36568 36570
mulS 51 1
law 36572
subst 36552 36553 208 36571 36573
intro 36574
gen 36575
mp 36547 36550 36576
mp 57 36543 36577
intro 36578
= 6249 1
+ 36228 1
+ 5960 5
= 36582 1
= 36582 13
refl 36581
law 36585
subst 36584 36228 0 36232 36586
subst 36583 2 1 6005 36587
mulS 1 0
law 36589
subst 36580 36581 1 36588 36590
gen 36591
mp 54 36579 36592
intro 36593
* 0 208
= 36595 0
imp 49 36596
all 36597
= 1227 0
ind 49
mp 36599 36600 26092
* 0 6
= 36602 1
+ 48 0
+ 9984 0
= 36605 1
add0 48
law 36607
subst 36606 48 0 4142 36608
mulS 0 1
law 36610
subst 36603 36604 0 36609 36611
intro 36612
gen 36613
mp 36598 36601 36614
mp 50 36594 36615
intro 36616
= 128 25
imp 36618 12314
= 143 8
imp 36620 19637
all 36621
spec 40 17 4142
spec 36622 5 36623
spec 36619 1 36624
= 150 1
spec 14 5 6315
subst 5064 13 8 36627 4142
subst 36626 42 8 36628 23121
mp 36 36625 36629
intro 36630
gen 36631
gen 36632
gen 36633
mp 47 36617 36634
intro 36635
+ 17 208
= 36637 9499
imp 36638 37
imp 38 36639
all 36640
= 4951 6319
imp 36642 119
ind 38
subst 36197 6319 1 6323 4142
subst 768 4951 1 36645 10498
intro 36646
mp 36643 36644 36647
= 35528 9
inj 25 8
law 36650
+ 127 6
= 36652 1
subst 36653 9499 9 35308 4142
= 1 36652
addS 17 1
law 36656
refl 36637
law 36658
subst 36655 36637 35528 36657 36659
subst 35531 36637 9 36654 36660
mp 36649 36651 36661
mp 36 4142 36662
intro 36663
intro 36664
gen 36665
mp 36641 36648 36666
gen 36667
gen 36668
mp 41 36636 36669
intro 36670
+ 127 18
= 36672 1
+ 3300 5
= 36674 1
+ 23633 1
= 36676 31337
spec 26241 17 26242
spec 36677 1 36678
= 36674 13
spec 5081 5 5082
refl 19
law 36682
subst 36680 18 5330 36681 36683
subst 36675 8536 31 36679 36684
= 1 36674
+ 3300 1
= 36687 31336
spec 10885 5 10886
spec 36688 1 36689
subst 36686 19 20 36690 36683
subst 36673 19 31 36685 36691
gen 36692
gen 36693
gen 36694
mp 35 36671 36695
intro 36696
+ 17 13
+ 150 17
= 1 36699
spec 10885 1 10886
spec 26240 5 36701
refl 26
law 36703
subst 36700 26 36698 36702 36704
= 36672 128
refl 20
law 36707
subst 36706 8 13 6381 36708
subst 36673 36698 26 36705 36709
subst 36675 20 26 36710 36690
gen 36711
gen 36712
gen 36713
mp 30 36697 36714
intro 36715
+ 18 208
+ 17 9499
= 36717 36718
imp 21 36719
all 36720
+ 8 0
+ 5 6319
= 36722 36723
ind 21
+ 18 0
= 36726 1
= 1 4951
refl 6319
law 36729
subst 36728 6319 1 6323 36730
subst 9258 1 6319 36731 6008
add0 8
law 36733
subst 36727 8 36723 36732 36734
mp 36724 36725 36735
+ 3300 6
= 36737 1
s 19
s 36674
= 36740 1
s 20
s 36672
= 36743 1
+ 17 9
+ 127 9487
= 36746 128
refl 36745
law 36748
subst 36747 9 9499 35309 36749
= 1 36746
addS 17 8
law 36752
subst 36751 36745 36742 36753 36749
subst 36744 36745 36718 36750 36754
= 36740 208
refl 36739
law 36757
subst 36756 19 20 4142 36758
subst 36741 36742 36718 36755 36759
addS 18 1
law 36761
subst 36738 36739 36718 36760 36762
intro 36763
gen 36764
mp 36721 36736 36765
gen 36766
gen 36767
mp 24 36716 36768
intro 36769
= 9499 8513
imp 14 36771
all 36772
= 6319 2
ind 14
= 1 23575
refl 2
law 36777
subst 36776 2 1 6005 36778
subst 36195 1 2 36779 6323
mp 36774 36775 36780
spec 11 1 4142
spec 10 5 36782
subst 8515 8513 8455 36783 8521
subst 9509 8 13 4142 9511
subst 9498 8455 8513 36784 36785
subst 9502 9 8513 36786 35308
intro 36787
gen 36788
mp 36773 36781 36789
gen 36790
mp 16 36770 36791
intro 36792
+ 6 208
s 9499
= 36794 36795
imp 10 36796
all 36797
+ 208 0
= 36799 6320
ind 10
+ 6 0
= 36802 1
subst 35449 1 6319 36731 35468
add0 208
law 36805
subst 36803 208 6320 36804 36806
mp 36800 36801 36807
+ 183 6
= 36809 1
s 7
s 33004
= 36812 1
s 9
s 9487
= 36815 208
refl 36814
law 36817
subst 36816 9 9499 35309 36818
= 36812 208
refl 36811
law 36821
subst 36820 7 9 4142 36822
subst 36813 36814 36795 36819 36823
addS 6 1
law 36825
subst 36810 36811 36795 36824 36826
intro 36827
gen 36828
mp 36798 36808 36829
gen 36830
mp 12 36793 36831
intro 36832
+ 0 208
= 36834 208
imp 3 36835
all 36836
= 14531 0
ind 3
mp 36838 36839 14533
+ 0 6
= 36841 1
s 2
s 23575
= 36844 208
refl 36843
law 36846
subst 36845 2 1 4142 36847
addS 0 1
law 36849
subst 36842 36843 208 36848 36850
intro 36851
gen 36852
mp 36837 36840 36853
mp 4 36833 36854"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 5
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 9
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 3
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 8
theorem result22 : part22.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part22.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 6 result17
    (link Peanis.Theory.pa target part17.rest 5 result18
    (link Peanis.Theory.pa target part18.rest 9 result19
    (link Peanis.Theory.pa target part19.rest 3 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 8 result22 bodyOk)))))))))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n0 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 * n4)))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = 0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = 0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = (n0 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (n2 = (n3 * n4)))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = 0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = 0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)))))))) → (n0 = 0)))))))) :=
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
