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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
v n2
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
s 3
+ 31 1
= 32 11
imp 30 33
= 14 25
imp 35 5
all 36
imp 37 5
= 1 19
imp 38 39
imp 40 5
imp 34 41
imp 42 5
s 1
= 9 44
s 9
+ 46 1
= 47 11
imp 48 5
all 49
imp 50 5
+ 0 44
= 26 52
imp 51 53
all 54
imp 55 5
imp 45 56
imp 57 5
imp 30 58
imp 43 59
imp 24 60
all 61
all 62
all 63
all 64"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
imp 163 93
imp 97 176
all 177
all 178
= 28 101
imp 180 83
all 181
imp 182 83
imp 183 160
imp 106 150
imp 185 83
imp 184 186
imp 187 83
imp 188 184
all 189
all 190
all 191
= 10 20
imp 193 83
all 194
imp 195 83
imp 159 196
all 197
all 198
imp 171 83
imp 200 163
all 201
all 202
= 101 8
= 20 0
+ 101 20
= 206 11
imp 205 207
imp 204 208
all 209
all 210
all 211
all 212
+ 54 0
= 152 214
all 215
* 1 20
+ 217 0
= 8 218
imp 93 219
all 220
all 221
all 222
v n6
v n5
+ 224 225
= 226 20
+ 116 101
= 228 8
* 224 0
+ 230 116
* 225 0
+ 232 101
+ 231 233
+ 70 8
= 234 235
imp 229 236
imp 227 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
= 124 20
s 101
+ 247 0
= 248 20
imp 249 153
imp 246 250
all 251
all 252
all 253
all 254
s 116
+ 256 0
+ 116 152
= 257 258
imp 196 259
all 260
hyp
= 122 101
= 257 101
= 20 152
imp 264 265
imp 263 266
+ 225 8
= 268 116
s 225
+ 270 0
= 271 116
imp 272 153
imp 269 273
all 274
+ 224 8
= 276 20
s 224
+ 278 0
= 279 20
imp 280 153
imp 277 281
all 282
all 283
spec 254 101 262
spec 284 20 285
spec 275 8 286
spec 267 0 287
mp 246 288 262
mp 249 289 262
intro 290
imp 264 83
all 292
imp 293 83
imp 294 249
= 102 256
imp 296 83
all 297
imp 298 83
imp 299 150
imp 300 83
imp 295 301
imp 302 83
imp 272 83
all 304
imp 305 83
imp 306 264
= 117 270
imp 308 83
all 309
imp 310 83
imp 311 150
imp 312 83
imp 307 313
imp 314 83
imp 315 307
= 28 225
imp 317 83
all 318
imp 319 83
= 11 116
imp 320 321
+ 225 0
= 323 20
imp 324 83
all 325
imp 326 83
imp 327 150
imp 328 83
imp 322 329
imp 330 83
imp 331 322
all 332
spec 191 20 262
spec 333 247 334
spec 316 0 335
mp 303 336 262
mp 294 337 262
mp 249 291 338
intro 339
imp 121 246
= 102 116
imp 342 83
all 343
imp 344 83
= 8 1
imp 345 346
imp 347 83
imp 341 348
imp 349 83
= 323 116
imp 351 83
all 352
imp 353 83
imp 354 118
= 117 225
imp 356 83
all 357
imp 358 83
imp 359 150
imp 360 83
imp 355 361
imp 362 83
imp 363 355
spec 333 101 334
spec 364 8 365
mp 350 366 262
= 117 256
imp 368 83
all 369
imp 370 83
= 323 270
imp 372 83
all 373
imp 374 83
= 271 8
imp 376 83
all 377
imp 378 83
= 323 8
imp 380 83
all 381
imp 382 83
imp 379 383
imp 375 384
+ 224 0
= 386 20
imp 387 83
all 388
imp 389 83
= 386 8
imp 391 83
all 392
imp 393 83
imp 97 394
imp 390 395
all 396
spec 114 101 262
spec 397 247 398
spec 385 20 399
spec 91 101 262
mp 371 400 401
mp 294 402 262
mp 121 367 403
mp 246 340 404
mp 153 262 405
+ 270 8
= 407 0
+ 0 116
+ 54 409
+ 225 9
= 0 411
= 411 0
+ 116 214
+ 54 8
+ 225 415
= 416 0
+ 54 117
+ 54 268
= 419 214
+ 0 225
= 323 421
spec 18 116 262
spec 422 0 423
refl 418
law 425
subst 420 117 409 424 426
+ 225 214
+ 54 323
= 428 429
+ 224 11
+ 8 386
= 431 432
all 433
spec 37 116 262
spec 434 54 435
spec 430 0 436
subst 417 418 410 427 437
= 411 323
= 9 0
+ 0 54
spec 18 0 262
spec 17 54 442
+ 8 54
= 0 444
= 444 0
s 2
+ 8 1
s 448
= 449 152
add0 0
law 451
refl 447
law 453
subst 450 2 0 452 454
addS 0 1
law 456
subst 446 447 152 455 457
refl 441
law 459
subst 445 441 152 458 460
subst 440 441 214 443 461
refl 258
law 463
subst 439 152 214 462 464
subst 413 414 410 438 465
subst 412 258 410 466 464
+ 54 116
+ 468 0
+ 54 225
+ 470 8
= 471 0
+ 470 0
= 473 429
+ 415 0
+ 54 11
= 475 476
all 477
spec 26 54 262
spec 478 116 479
spec 474 0 480
subst 472 418 410 427 481
= 407 16
= 270 0
+ 116 54
spec 422 54 423
+ 225 54
= 0 487
= 487 0
+ 116 1
s 490
+ 225 1
s 492
= 493 152
add0 116
law 495
refl 491
law 497
subst 494 490 116 496 498
addS 116 1
law 500
subst 489 491 256 499 501
refl 485
law 503
subst 488 485 256 502 504
subst 484 485 468 486 505
refl 257
law 507
subst 483 256 468 506 508
subst 408 469 410 482 509
subst 408 410 258 467 510
intro 511
gen 512
mp 261 406 513
intro 514
intro 515
intro 516
intro 517
gen 518
gen 519
gen 520
gen 521
intro 522
= 28 9
imp 524 83
all 525
imp 526 83
= 11 101
imp 528 83
all 529
imp 530 83
imp 531 205
imp 110 532
spec 178 8 262
spec 533 152 534
s 9
+ 536 0
= 537 20
imp 538 83
all 539
imp 540 83
imp 541 83
s 135
+ 543 0
= 544 8
imp 545 83
all 546
imp 547 83
imp 548 83
= 11 135
imp 550 83
all 551
imp 552 83
imp 549 553
spec 202 152 262
spec 554 8 555
+ 256 8
+ 101 557
+ 558 20
s 559
+ 560 0
= 561 559
imp 562 83
all 563
imp 564 83
+ 20 248
+ 566 8
spec 148 567 262
+ 122 101
+ 569 536
+ 570 0
= 571 559
imp 572 83
all 573
imp 574 83
= 561 570
imp 576 83
all 577
imp 578 83
+ 270 20
+ 116 580
+ 581 101
s 582
+ 583 0
+ 225 101
+ 585 116
+ 586 543
= 584 587
imp 588 83
all 589
imp 590 83
+ 587 0
= 592 8
imp 593 83
all 594
imp 595 83
= 584 8
imp 597 83
all 598
imp 599 83
imp 596 600
imp 591 601
+ 278 101
+ 225 603
+ 604 116
s 605
+ 606 0
= 607 20
imp 608 83
all 609
imp 610 83
= 607 8
imp 612 83
all 613
imp 614 83
imp 97 615
imp 611 616
all 617
+ 124 20
s 152
+ 619 620
s 567
spec 114 622 262
spec 618 621 623
spec 602 567 624
+ 622 1
= 626 621
spec 577 1 262
+ 560 1
= 629 0
* 54 8
* 54 20
* 54 101
s 54
+ 633 634
+ 632 635
+ 631 636
+ 55 637
= 0 570
= 570 0
+ 633 1
+ 632 641
+ 631 642
+ 51 643
* 1 8
* 1 101
+ 646 634
+ 217 647
+ 645 648
+ 55 649
+ 644 650
+ 643 649
= 652 637
+ 1 54
= 654 54
* 54 116
+ 656 1
+ 633 657
+ 632 658
* 1 116
+ 660 634
+ 646 661
+ 217 662
+ 659 663
+ 656 634
+ 633 665
+ 632 666
= 664 667
+ 51 659
+ 55 663
+ 669 670
+ 55 667
= 671 672
imp 668 673
imp 655 674
* 54 225
+ 676 1
+ 656 677
+ 633 678
* 1 225
+ 680 634
+ 660 681
+ 646 682
+ 679 683
= 684 8
+ 51 679
+ 55 683
+ 686 687
+ 55 8
= 688 689
imp 685 690
imp 655 691
all 692
= 654 20
* 54 224
+ 695 1
+ 676 696
+ 656 697
* 1 224
+ 699 634
+ 680 700
+ 660 701
+ 698 702
= 703 8
+ 51 698
+ 55 702
+ 705 706
= 707 235
imp 704 708
imp 694 709
all 710
all 711
v n7
* 54 713
+ 714 1
+ 695 715
+ 676 716
+ 717 101
= 718 8
+ 51 717
+ 55 101
+ 720 721
= 722 235
imp 719 723
imp 694 724
all 725
all 726
all 727
+ 51 116
+ 729 721
= 730 235
imp 229 731
imp 694 732
all 733
all 734
all 735
all 736
+ 1 225
= 738 20
+ 729 233
= 740 235
imp 229 741
imp 739 742
all 743
all 744
all 745
all 746
all 747
spec 244 1 262
spec 748 54 749
spec 737 643 750
spec 728 649 751
spec 712 54 752
spec 693 637 753
spec 675 0 754
spec 6 54 262
mp 655 755 756
+ 642 648
= 758 636
+ 54 1
= 760 54
+ 658 662
= 762 666
+ 55 658
+ 51 662
+ 764 765
+ 55 666
= 766 767
imp 763 768
imp 761 769
+ 678 682
= 771 8
+ 55 678
+ 51 682
+ 773 774
= 775 689
imp 772 776
imp 761 777
all 778
= 760 20
+ 697 701
= 781 8
+ 55 697
+ 51 701
+ 783 784
= 785 235
imp 782 786
imp 780 787
all 788
all 789
+ 716 101
= 791 8
+ 55 716
+ 51 101
+ 793 794
= 795 235
imp 792 796
imp 780 797
all 798
all 799
all 800
+ 55 116
+ 802 794
= 803 235
imp 229 804
imp 780 805
all 806
all 807
all 808
all 809
= 470 20
+ 802 233
= 812 235
imp 229 813
imp 811 814
all 815
all 816
all 817
all 818
all 819
spec 244 54 262
spec 820 1 821
spec 810 642 822
spec 801 648 823
spec 790 54 824
spec 779 636 825
spec 770 8 826
spec 3 54 262
mp 761 827 828
+ 641 647
= 830 635
+ 657 661
= 832 665
+ 55 657
+ 51 661
+ 834 835
+ 55 665
= 836 837
imp 833 838
imp 761 839
+ 677 681
= 841 8
+ 55 677
+ 51 681
+ 843 844
= 845 689
imp 842 846
imp 761 847
all 848
+ 696 700
= 850 8
+ 55 696
+ 51 700
+ 852 853
= 854 235
imp 851 855
imp 780 856
all 857
all 858
+ 715 101
= 860 8
+ 55 715
+ 862 794
= 863 235
imp 861 864
imp 780 865
all 866
all 867
all 868
spec 810 641 822
spec 869 647 870
spec 859 54 871
spec 849 635 872
spec 840 20 873
mp 761 874 828
+ 1 634
= 876 634
+ 55 1
+ 51 634
+ 878 879
+ 55 634
= 880 881
imp 877 882
imp 761 883
= 876 8
= 880 689
imp 885 886
imp 761 887
all 888
= 880 235
imp 885 890
imp 780 891
all 892
all 893
+ 1 101
= 895 8
+ 878 794
= 897 235
imp 896 898
imp 780 899
all 900
all 901
all 902
spec 810 1 822
spec 903 634 904
spec 894 54 905
spec 889 634 906
spec 884 101 907
mp 761 908 828
spec 6 634 262
mp 877 909 910
mp 831 875 911
mp 759 829 912
mp 653 757 913
= 620 650
= 619 644
+ 645 659
= 569 917
= 536 0
+ 917 0
= 570 920
imp 919 921
imp 918 922
= 586 8
= 543 0
= 587 11
imp 925 926
imp 924 927
all 928
+ 224 116
+ 930 225
= 931 8
+ 931 20
= 933 11
imp 205 934
imp 932 935
all 936
all 937
spec 212 619 262
spec 938 620 939
spec 929 644 940
spec 923 650 941
= 569 0
+ 217 641
+ 631 944
+ 51 945
+ 646 1
+ 632 947
+ 645 948
+ 51 949
+ 946 950
+ 945 949
= 952 643
+ 1 1
= 954 1
+ 646 657
+ 632 956
+ 660 1
+ 633 958
+ 217 959
+ 957 960
= 961 659
+ 51 957
+ 51 960
+ 963 964
= 965 669
imp 962 966
imp 955 967
+ 660 677
+ 633 969
+ 680 1
+ 656 971
+ 646 972
+ 970 973
= 974 8
+ 51 970
+ 51 973
+ 976 977
+ 51 8
= 978 979
imp 975 980
imp 955 981
all 982
= 954 20
+ 680 696
+ 656 985
+ 699 1
+ 676 987
+ 660 988
+ 986 989
= 990 8
+ 51 986
+ 51 989
+ 992 993
= 994 235
imp 991 995
imp 984 996
all 997
all 998
+ 699 715
+ 676 1000
+ 1001 101
= 1002 8
+ 51 1001
+ 1004 794
= 1005 235
imp 1003 1006
imp 984 1007
all 1008
all 1009
all 1010
+ 729 794
= 1012 235
imp 229 1013
imp 984 1014
all 1015
all 1016
all 1017
all 1018
spec 748 1 749
spec 1019 945 1020
spec 1011 949 1021
spec 999 1 1022
spec 983 643 1023
spec 968 0 1024
spec 3 1 262
mp 955 1025 1026
+ 944 948
= 1028 642
+ 956 959
= 1030 658
+ 55 956
+ 51 959
+ 1032 1033
= 1034 764
imp 1031 1035
imp 761 1036
+ 969 972
= 1038 8
+ 55 969
+ 51 972
+ 1040 1041
= 1042 689
imp 1039 1043
imp 761 1044
all 1045
+ 985 988
= 1047 8
+ 55 985
+ 51 988
+ 1049 1050
= 1051 235
imp 1048 1052
imp 780 1053
all 1054
all 1055
+ 1000 101
= 1057 8
+ 55 1000
+ 1059 794
= 1060 235
imp 1058 1061
imp 780 1062
all 1063
all 1064
all 1065
spec 810 944 822
spec 1066 948 1067
spec 1056 54 1068
spec 1046 642 1069
spec 1037 8 1070
mp 761 1071 828
+ 641 947
= 1073 641
+ 657 958
= 1075 657
+ 51 657
+ 55 958
+ 1077 1078
= 1079 834
imp 1076 1080
imp 655 1081
+ 677 971
= 1083 8
+ 51 677
+ 55 971
+ 1085 1086
= 1087 689
imp 1084 1088
imp 655 1089
all 1090
+ 696 987
= 1092 8
+ 51 696
+ 55 987
+ 1094 1095
= 1096 235
imp 1093 1097
imp 694 1098
all 1099
all 1100
+ 51 715
+ 1102 721
= 1103 235
imp 861 1104
imp 694 1105
all 1106
all 1107
all 1108
spec 737 641 750
spec 1109 947 1110
spec 1101 54 1111
spec 1091 641 1112
spec 1082 20 1113
mp 655 1114 756
+ 51 1
+ 878 1116
= 1117 878
imp 955 1118
imp 761 1119
= 954 8
= 1117 689
imp 1121 1122
imp 761 1123
all 1124
= 1117 235
imp 1121 1126
imp 780 1127
all 1128
all 1129
spec 903 1 904
spec 1130 54 1131
spec 1125 1 1132
spec 1120 101 1133
mp 761 1134 828
mp 955 1135 1026
mp 1074 1115 1136
mp 1029 1072 1137
mp 953 1027 1138
= 20 950
= 124 946
+ 645 957
= 122 1142
= 101 0
+ 1142 0
= 569 1145
imp 1144 1146
imp 1143 1147
= 585 8
= 116 0
= 586 11
imp 1150 1151
imp 1149 1152
all 1153
= 930 8
+ 930 20
= 1156 11
imp 205 1157
imp 1155 1158
all 1159
all 1160
spec 212 124 262
spec 1161 20 1162
spec 1154 946 1163
spec 1148 950 1164
= 122 0
+ 645 944
+ 51 1167
+ 217 947
+ 631 1169
+ 51 1170
+ 1168 1171
+ 1167 1170
= 1173 945
+ 217 956
+ 646 958
+ 632 1176
+ 1175 1177
= 1178 957
+ 51 1175
+ 51 1177
+ 1180 1181
= 1182 963
imp 1179 1183
imp 955 1184
+ 646 969
+ 660 971
+ 633 1187
+ 1186 1188
= 1189 8
+ 51 1186
+ 51 1188
+ 1191 1192
= 1193 979
imp 1190 1194
imp 955 1195
all 1196
+ 660 985
+ 680 987
+ 656 1199
+ 1198 1200
= 1201 8
+ 51 1198
+ 51 1200
+ 1203 1204
= 1205 235
imp 1202 1206
imp 984 1207
all 1208
all 1209
+ 680 1000
+ 1211 101
= 1212 8
+ 51 1211
+ 1214 794
= 1215 235
imp 1213 1216
imp 984 1217
all 1218
all 1219
all 1220
spec 1019 1167 1020
spec 1221 1170 1222
spec 1210 1 1223
spec 1197 945 1224
spec 1185 0 1225
mp 955 1226 1026
+ 944 1169
= 1228 944
+ 956 1176
= 1230 956
+ 51 956
+ 55 1176
+ 1232 1233
= 1234 1032
imp 1231 1235
imp 655 1236
+ 969 1187
= 1238 8
+ 51 969
+ 55 1187
+ 1240 1241
= 1242 689
imp 1239 1243
imp 655 1244
all 1245
+ 985 1199
= 1247 8
+ 51 985
+ 55 1199
+ 1249 1250
= 1251 235
imp 1248 1252
imp 694 1253
all 1254
all 1255
+ 51 1000
+ 1257 721
= 1258 235
imp 1058 1259
imp 694 1260
all 1261
all 1262
all 1263
spec 737 944 750
spec 1264 1169 1265
spec 1256 54 1266
spec 1246 944 1267
spec 1237 8 1268
mp 655 1269 756
+ 51 958
+ 1077 1271
= 1272 1077
imp 1076 1273
imp 955 1274
+ 51 971
+ 1085 1276
= 1277 979
imp 1084 1278
imp 955 1279
all 1280
+ 51 987
+ 1094 1282
= 1283 235
imp 1093 1284
imp 984 1285
all 1286
all 1287
+ 1102 794
= 1289 235
imp 861 1290
imp 984 1291
all 1292
all 1293
all 1294
spec 1019 641 1020
spec 1295 947 1296
spec 1288 1 1297
spec 1281 641 1298
spec 1275 20 1299
mp 955 1300 1026
mp 1074 1301 1136
mp 1229 1270 1302
mp 1174 1227 1303
= 8 1171
= 101 1168
+ 645 1175
= 116 1307
+ 1307 0
= 122 1309
imp 205 1310
imp 1308 1311
= 225 8
= 585 11
imp 1144 1314
imp 1313 1315
all 1316
= 224 8
+ 224 20
= 1319 11
imp 205 1320
imp 1318 1321
all 1322
all 1323
spec 212 101 262
spec 1324 8 1325
spec 1317 1168 1326
spec 1312 1171 1327
= 0 1307
= 1307 0
spec 6 101 262
+ 1 1167
+ 1 1175
= 1333 5
= 1175 0
+ 1 944
+ 1 956
= 1337 5
= 956 0
+ 1 641
+ 1 657
= 1341 5
= 657 0
+ 101 1
add0 101
law 1345
= 657 2
spec 56 101 262
refl 641
law 1349
subst 1347 633 101 1348 1350
subst 1343 1344 101 1346 1351
refl 1340
law 1353
subst 1342 641 101 1352 1354
+ 0 657
= 956 1356
spec 52 20 262
refl 944
law 1359
subst 1357 217 1 1358 1360
subst 1339 1340 895 1355 1361
subst 1339 895 101 1331 1362
refl 1336
law 1364
subst 1338 944 101 1363 1365
+ 0 956
= 1175 1367
spec 52 8 262
refl 1167
law 1370
subst 1368 645 1 1369 1371
subst 1335 1336 895 1366 1372
subst 1335 895 101 1331 1373
refl 1332
law 1375
subst 1334 1167 101 1374 1376
+ 0 1175
= 1307 1378
spec 52 0 262
refl 1168
law 1381
subst 1379 51 1 1380 1382
subst 1330 1332 895 1377 1383
subst 1330 895 101 1331 1384
subst 1329 1168 101 1385 1382
mp 1306 1328 1386
+ 645 1177
= 0 1388
= 1388 0
+ 1 8
spec 6 8 262
+ 1 1170
+ 1 1177
= 1394 5
= 1177 0
add0 8
law 1397
+ 8 1169
+ 20 1176
= 1400 28
= 1176 0
add0 1
law 1403
+ 1 947
+ 1 958
= 1406 5
= 958 0
= 958 2
spec 52 101 262
refl 947
law 1411
subst 1409 646 1 1410 1412
subst 1408 954 1 1404 1413
refl 1405
law 1415
subst 1407 947 1 1414 1416
+ 0 958
= 1176 1418
refl 1169
law 1420
subst 1419 217 1 1358 1421
subst 1402 1405 954 1417 1422
subst 1402 954 1 1404 1423
refl 1399
law 1425
subst 1401 1169 1 1424 1426
+ 0 1176
= 1177 1428
spec 56 8 262
refl 1170
law 1431
subst 1429 631 8 1430 1432
subst 1396 1399 448 1427 1433
subst 1396 448 8 1398 1434
refl 1393
law 1436
subst 1395 1170 8 1435 1437
+ 0 1177
= 1388 1439
refl 1171
law 1441
subst 1440 51 1 1380 1442
subst 1390 1393 1391 1438 1443
subst 1390 1391 8 1392 1444
subst 1389 1171 8 1445 1442
mp 1305 1387 1446
subst 1166 1172 946 1304 1447
mp 1141 1165 1448
+ 645 960
= 0 1450
= 1450 0
+ 1 20
spec 6 20 262
+ 1 949
+ 1 960
= 1456 5
= 960 0
+ 1 948
+ 1 959
= 1460 5
= 959 0
+ 20 1
add0 20
law 1464
+ 20 947
+ 101 958
= 1467 102
refl 1466
law 1469
subst 1468 947 1 1414 1470
= 959 1418
spec 56 20 262
refl 948
law 1474
subst 1472 632 20 1473 1475
subst 1462 1466 1463 1471 1476
subst 1462 1463 20 1465 1477
refl 1459
law 1479
subst 1461 948 20 1478 1480
+ 0 959
= 960 1482
refl 949
law 1484
subst 1483 645 1 1369 1485
subst 1458 1459 1453 1481 1486
subst 1458 1453 20 1454 1487
refl 1455
law 1489
subst 1457 949 20 1488 1490
+ 0 960
= 1450 1492
refl 950
law 1494
subst 1493 51 1 1380 1495
subst 1452 1455 1453 1491 1496
subst 1452 1453 20 1454 1497
subst 1451 950 20 1498 1495
mp 1140 1449 1499
subst 943 951 644 1139 1500
mp 916 942 1501
+ 54 152
+ 54 9
= 1504 0
+ 646 54
+ 217 1506
+ 645 1507
+ 51 1508
+ 55 1508
+ 1509 1510
+ 1508 1508
= 1512 649
+ 660 54
+ 646 1514
+ 217 1515
+ 1516 1516
= 1517 663
+ 51 1516
+ 55 1516
+ 1519 1520
= 1521 670
imp 1518 1522
imp 655 1523
+ 680 54
+ 660 1525
+ 646 1526
+ 1527 1527
= 1528 8
+ 51 1527
+ 55 1527
+ 1530 1531
= 1532 689
imp 1529 1533
imp 655 1534
all 1535
+ 699 54
+ 680 1537
+ 660 1538
+ 1539 1539
= 1540 8
+ 51 1539
+ 55 1539
+ 1542 1543
= 1544 235
imp 1541 1545
imp 694 1546
all 1547
all 1548
* 1 713
+ 1550 54
+ 699 1551
+ 680 1552
+ 1553 101
= 1554 8
+ 51 1553
+ 1556 721
= 1557 235
imp 1555 1558
imp 694 1559
all 1560
all 1561
all 1562
spec 737 1508 750
spec 1563 1508 1564
spec 1549 54 1565
spec 1536 649 1566
spec 1524 0 1567
mp 655 1568 756
+ 1507 1507
= 1570 648
+ 1515 1515
= 1572 662
+ 51 1515
+ 1574 1574
= 1575 765
imp 1573 1576
imp 955 1577
+ 1526 1526
= 1579 8
+ 51 1526
+ 1581 1581
= 1582 979
imp 1580 1583
imp 955 1584
all 1585
+ 1538 1538
= 1587 8
+ 51 1538
+ 1589 1589
= 1590 235
imp 1588 1591
imp 984 1592
all 1593
all 1594
+ 1552 101
= 1596 8
+ 51 1552
+ 1598 794
= 1599 235
imp 1597 1600
imp 984 1601
all 1602
all 1603
all 1604
spec 1019 1507 1020
spec 1605 1507 1606
spec 1595 1 1607
spec 1586 648 1608
spec 1578 8 1609
mp 955 1610 1026
+ 1506 1506
= 1612 647
+ 1514 1514
= 1614 661
+ 51 1514
+ 1616 1616
= 1617 835
imp 1615 1618
imp 955 1619
+ 1525 1525
= 1621 8
+ 51 1525
+ 1623 1623
= 1624 979
imp 1622 1625
imp 955 1626
all 1627
+ 1537 1537
= 1629 8
+ 51 1537
+ 1631 1631
= 1632 235
imp 1630 1633
imp 984 1634
all 1635
all 1636
+ 1551 101
= 1638 8
+ 51 1551
+ 1640 794
= 1641 235
imp 1639 1642
imp 984 1643
all 1644
all 1645
all 1646
spec 1019 1506 1020
spec 1647 1506 1648
spec 1637 1 1649
spec 1628 647 1650
spec 1620 20 1651
mp 955 1652 1026
+ 54 54
= 1654 634
+ 51 54
+ 1656 1656
= 1657 879
imp 1655 1658
imp 955 1659
= 1654 8
= 1657 979
imp 1661 1662
imp 955 1663
all 1664
= 1657 235
imp 1661 1666
imp 984 1667
all 1668
all 1669
+ 54 101
= 1671 8
+ 1656 794
= 1673 235
imp 1672 1674
imp 984 1675
all 1676
all 1677
all 1678
spec 1019 54 1020
spec 1679 54 1680
spec 1670 1 1681
spec 1665 634 1682
spec 1660 101 1683
mp 955 1684 1026
= 1654 0
s 760
= 1687 152
refl 1687
law 1689
subst 1688 760 54 828 1690
addS 54 1
law 1692
subst 1686 1687 634 1691 1693
mp 1655 1685 1694
mp 1613 1653 1695
mp 1571 1611 1696
mp 1513 1569 1697
= 152 1510
= 54 1509
+ 645 1516
= 54 1701
+ 1701 0
= 1504 1703
imp 440 1704
imp 1702 1705
= 54 8
= 135 0
+ 54 135
= 1709 11
imp 1708 1710
imp 1707 1711
all 1712
+ 54 20
= 1714 11
imp 205 1715
imp 1707 1716
all 1717
all 1718
spec 212 54 262
spec 1719 152 1720
spec 1713 1509 1721
spec 1706 1510 1722
= 54 1508
= 54 0
+ 645 0
= 54 1726
imp 1725 1727
spec 222 0 262
spec 221 54 1729
spec 1728 1508 1730
= 54 1507
= 54 218
imp 1725 1733
+ 646 0
= 8 1735
imp 93 1736
all 1737
spec 222 8 262
spec 1738 54 1739
spec 1734 1507 1740
= 54 1506
= 54 1735
imp 1725 1743
+ 660 0
= 8 1745
imp 93 1746
all 1747
spec 222 20 262
spec 1748 54 1749
spec 1744 1506 1750
= 54 54
= 54 1745
imp 1725 1753
+ 680 0
= 8 1755
imp 93 1756
all 1757
spec 222 101 262
spec 1758 54 1759
spec 1754 54 1760
refl 54
law 1762
mp 1752 1761 1763
mp 1742 1751 1764
mp 1732 1741 1765
mp 1724 1731 1766
mp 1700 1723 1767
= 415 0
+ 645 1169
+ 55 1770
+ 1509 1771
+ 1508 1770
= 1773 1508
+ 217 1176
+ 1516 1775
= 1776 1516
+ 55 1775
+ 1519 1778
= 1779 1520
imp 1777 1780
imp 655 1781
+ 646 1187
+ 1527 1783
= 1784 8
+ 55 1783
+ 1530 1786
= 1787 689
imp 1785 1788
imp 655 1789
all 1790
+ 660 1199
+ 1539 1792
= 1793 8
+ 55 1792
+ 1542 1795
= 1796 235
imp 1794 1797
imp 694 1798
all 1799
all 1800
spec 1563 1770 1564
spec 1801 54 1802
spec 1791 1508 1803
spec 1782 0 1804
mp 655 1805 756
+ 1507 1169
= 1807 1507
+ 1515 1176
= 1809 1515
+ 51 1176
+ 1574 1811
= 1812 1574
imp 1810 1813
imp 955 1814
+ 1526 1187
= 1816 8
+ 51 1187
+ 1581 1818
= 1819 979
imp 1817 1820
imp 955 1821
all 1822
+ 1538 1199
= 1824 8
+ 51 1199
+ 1589 1826
= 1827 235
imp 1825 1828
imp 984 1829
all 1830
all 1831
spec 1605 1169 1606
spec 1832 1 1833
spec 1823 1507 1834
spec 1815 8 1835
mp 955 1836 1026
+ 1506 947
= 1838 1506
+ 1514 958
= 1840 1514
+ 1616 1271
= 1842 1616
imp 1841 1843
imp 955 1844
+ 1525 971
= 1846 8
+ 1623 1276
= 1848 979
imp 1847 1849
imp 955 1850
all 1851
+ 1537 987
= 1853 8
+ 1631 1282
= 1855 235
imp 1854 1856
imp 984 1857
all 1858
all 1859
spec 1647 947 1648
spec 1860 1 1861
spec 1852 1506 1862
spec 1845 20 1863
mp 955 1864 1026
+ 1656 1116
= 1866 1656
imp 761 1867
imp 955 1868
= 760 8
= 1866 979
imp 1870 1871
imp 955 1872
all 1873
= 1866 235
imp 1870 1875
imp 984 1876
all 1877
all 1878
spec 1679 1 1680
spec 1879 1 1880
spec 1874 54 1881
spec 1869 101 1882
mp 955 1883 1026
mp 761 1884 828
mp 1839 1865 1885
mp 1808 1837 1886
mp 1774 1806 1887
= 0 1771
= 415 1703
imp 93 1890
imp 1702 1891
spec 1719 0 1720
spec 1718 1509 1893
spec 1892 1771 1894
mp 1700 1895 1767
+ 631 1775
= 0 1897
= 1897 0
+ 0 1770
+ 8 1775
= 1901 11
= 1775 0
+ 1 1169
+ 1 1176
= 1905 5
refl 1904
law 1907
subst 1906 1169 1 1424 1908
= 1775 1428
refl 1770
law 1911
subst 1910 645 1 1369 1912
subst 1903 1904 954 1909 1913
subst 1903 954 1 1404 1914
refl 1900
law 1916
subst 1902 1770 1 1915 1917
+ 0 1775
= 1897 1919
spec 56 0 262
refl 1771
law 1922
subst 1920 55 0 1921 1923
subst 1899 1900 2 1918 1924
subst 1899 2 0 452 1925
subst 1898 1771 0 1926 1923
mp 1889 1896 1927
subst 1769 1772 1510 1888 1928
spec 215 0 262
subst 440 214 1510 1929 1930
mp 1699 1768 1931
subst 1505 1511 650 1698 1932
spec 215 152 262
subst 919 1503 650 1933 1934
mp 915 1502 1935
subst 640 651 638 914 1936
refl 621
law 1938
subst 639 621 638 1937 1939
+ 51 1770
+ 638 1941
+ 637 1770
= 1943 637
+ 667 1775
= 1945 667
+ 51 1775
+ 672 1947
= 1948 672
imp 1946 1949
imp 761 1950
+ 676 634
+ 656 1952
+ 633 1953
+ 1954 1783
= 1955 8
+ 55 1954
+ 51 1783
+ 1957 1958
= 1959 689
imp 1956 1960
imp 761 1961
all 1962
+ 695 634
+ 676 1964
+ 656 1965
+ 1966 1792
= 1967 8
+ 55 1966
+ 51 1792
+ 1969 1970
= 1971 235
imp 1968 1972
imp 780 1973
all 1974
all 1975
+ 714 634
+ 695 1977
+ 676 1978
+ 1979 101
= 1980 8
+ 55 1979
+ 1982 794
= 1983 235
imp 1981 1984
imp 780 1985
all 1986
all 1987
all 1988
spec 810 637 822
spec 1989 1770 1990
spec 1976 54 1991
spec 1963 637 1992
spec 1951 0 1993
mp 761 1994 828
+ 636 1169
= 1996 636
+ 666 1176
= 1998 666
+ 767 1811
= 2000 767
imp 1999 2001
imp 761 2002
+ 1953 1187
= 2004 8
+ 55 1953
+ 2006 1818
= 2007 689
imp 2005 2008
imp 761 2009
all 2010
+ 1965 1199
= 2012 8
+ 55 1965
+ 2014 1826
= 2015 235
imp 2013 2016
imp 780 2017
all 2018
all 2019
+ 1978 101
= 2021 8
+ 55 1978
+ 2023 794
= 2024 235
imp 2022 2025
imp 780 2026
all 2027
all 2028
all 2029
spec 810 636 822
spec 2030 1169 2031
spec 2020 54 2032
spec 2011 636 2033
spec 2003 8 2034
mp 761 2035 828
+ 635 947
= 2037 635
+ 665 958
= 2039 665
+ 837 1271
= 2041 837
imp 2040 2042
imp 761 2043
+ 1952 971
= 2045 8
+ 55 1952
+ 2047 1276
= 2048 689
imp 2046 2049
imp 761 2050
all 2051
+ 1964 987
= 2053 8
+ 55 1964
+ 2055 1282
= 2056 235
imp 2054 2057
imp 780 2058
all 2059
all 2060
+ 1977 101
= 2062 8
+ 55 1977
+ 2064 794
= 2065 235
imp 2063 2066
imp 780 2067
all 2068
all 2069
all 2070
spec 810 635 822
spec 2071 947 2072
spec 2061 54 2073
spec 2052 635 2074
spec 2044 20 2075
mp 761 2076 828
+ 634 1
= 2078 634
+ 881 1116
= 2080 881
imp 2079 2081
imp 761 2082
= 2078 8
= 2080 689
imp 2084 2085
imp 761 2086
all 2087
= 2080 235
imp 2084 2089
imp 780 2090
all 2091
all 2092
+ 634 101
= 2094 8
+ 881 794
= 2096 235
imp 2095 2097
imp 780 2098
all 2099
all 2100
all 2101
spec 810 634 822
spec 2102 1 2103
spec 2093 54 2104
spec 2088 634 2105
spec 2083 101 2106
mp 761 2107 828
spec 3 634 262
mp 2079 2108 2109
mp 2038 2077 2110
mp 1997 2036 2111
mp 1944 1995 2112
= 1 1941
= 622 638
+ 631 667
= 560 2116
= 1 0
+ 2116 0
= 629 2119
imp 2118 2120
imp 2117 2121
= 583 8
+ 583 1
= 2124 11
imp 2118 2125
imp 2123 2126
all 2127
= 606 8
+ 606 20
= 2130 11
imp 205 2131
imp 2129 2132
all 2133
all 2134
spec 212 622 262
spec 2135 1 2136
spec 2128 638 2137
spec 2122 1941 2138
= 560 0
+ 54 567
+ 54 559
= 2142 0
+ 633 54
+ 632 2144
+ 631 2145
+ 55 2146
+ 1509 2147
+ 1508 2146
= 2149 637
+ 656 54
+ 633 2151
+ 632 2152
+ 1516 2153
= 2154 667
+ 55 2153
+ 1519 2156
= 2157 672
imp 2155 2158
imp 655 2159
+ 676 54
+ 656 2161
+ 633 2162
+ 1527 2163
= 2164 8
+ 55 2163
+ 1530 2166
= 2167 689
imp 2165 2168
imp 655 2169
all 2170
+ 695 54
+ 676 2172
+ 656 2173
+ 1539 2174
= 2175 8
+ 55 2174
+ 1542 2177
= 2178 235
imp 2176 2179
imp 694 2180
all 2181
all 2182
spec 1563 2146 1564
spec 2183 54 2184
spec 2171 637 2185
spec 2160 0 2186
mp 655 2187 756
+ 1507 2145
= 2189 636
+ 1515 2152
= 2191 666
+ 55 2152
+ 1574 2193
= 2194 767
imp 2192 2195
imp 655 2196
+ 1526 2162
= 2198 8
+ 55 2162
+ 1581 2200
= 2201 689
imp 2199 2202
imp 655 2203
all 2204
+ 1538 2173
= 2206 8
+ 55 2173
+ 1589 2208
= 2209 235
imp 2207 2210
imp 694 2211
all 2212
all 2213
+ 1598 721
= 2215 235
imp 1597 2216
imp 694 2217
all 2218
all 2219
all 2220
spec 737 1507 750
spec 2221 2145 2222
spec 2214 54 2223
spec 2205 636 2224
spec 2197 8 2225
mp 655 2226 756
+ 1506 2144
= 2228 635
+ 1514 2151
= 2230 665
+ 55 2151
+ 1616 2232
= 2233 837
imp 2231 2234
imp 655 2235
+ 1525 2161
= 2237 8
+ 55 2161
+ 1623 2239
= 2240 689
imp 2238 2241
imp 655 2242
all 2243
+ 1537 2172
= 2245 8
+ 55 2172
+ 1631 2247
= 2248 235
imp 2246 2249
imp 694 2250
all 2251
all 2252
+ 1640 721
= 2254 235
imp 1639 2255
imp 694 2256
all 2257
all 2258
all 2259
spec 737 1506 750
spec 2260 2144 2261
spec 2253 54 2262
spec 2244 635 2263
spec 2236 20 2264
mp 655 2265 756
+ 55 54
+ 1656 2267
= 2268 881
imp 1655 2269
imp 655 2270
= 2268 689
imp 1661 2272
imp 655 2273
all 2274
= 2268 235
imp 1661 2276
imp 694 2277
all 2278
all 2279
+ 1656 721
= 2281 235
imp 1672 2282
imp 694 2283
all 2284
all 2285
all 2286
spec 737 54 750
spec 2287 54 2288
spec 2280 54 2289
spec 2275 634 2290
spec 2271 101 2291
mp 655 2292 756
mp 1655 2293 1694
mp 2229 2266 2294
mp 2190 2227 2295
mp 2150 2188 2296
= 567 2147
= 559 0
= 2142 1703
imp 2299 2300
imp 1702 2301
= 582 0
+ 54 582
= 2304 11
imp 2303 2305
imp 1707 2306
all 2307
spec 1719 567 1720
spec 2308 1509 2309
spec 2302 2147 2310
mp 1700 2311 1767
+ 645 2145
+ 55 2313
+ 2314 1171
+ 2313 1170
= 2316 2146
+ 217 2152
+ 2318 1177
= 2319 2153
+ 55 2318
+ 2321 1181
= 2322 2156
imp 2320 2323
imp 761 2324
+ 646 2162
+ 2326 1188
= 2327 8
+ 55 2326
+ 2329 1192
= 2330 689
imp 2328 2331
imp 761 2332
all 2333
+ 660 2173
+ 2335 1200
= 2336 8
+ 55 2335
+ 2338 1204
= 2339 235
imp 2337 2340
imp 780 2341
all 2342
all 2343
+ 714 54
+ 695 2345
+ 680 2346
+ 2347 101
= 2348 8
+ 55 2347
+ 2350 794
= 2351 235
imp 2349 2352
imp 780 2353
all 2354
all 2355
all 2356
spec 810 2313 822
spec 2357 1170 2358
spec 2344 54 2359
spec 2334 2146 2360
spec 2325 0 2361
mp 761 2362 828
+ 2145 1169
= 2364 2145
+ 2152 1176
= 2366 2152
+ 51 2152
+ 2368 1233
= 2369 2193
imp 2367 2370
imp 655 2371
+ 2162 1187
= 2373 8
+ 51 2162
+ 2375 1241
= 2376 689
imp 2374 2377
imp 655 2378
all 2379
+ 2173 1199
= 2381 8
+ 51 2173
+ 2383 1250
= 2384 235
imp 2382 2385
imp 694 2386
all 2387
all 2388
+ 2346 101
= 2390 8
+ 51 2346
+ 2392 721
= 2393 235
imp 2391 2394
imp 694 2395
all 2396
all 2397
all 2398
spec 737 2145 750
spec 2399 1169 2400
spec 2389 54 2401
spec 2380 2145 2402
spec 2372 8 2403
mp 655 2404 756
+ 2144 947
= 2406 2144
+ 2151 958
= 2408 2151
+ 2232 1271
= 2410 2232
imp 2409 2411
imp 761 2412
+ 2161 971
= 2414 8
+ 2239 1276
= 2416 689
imp 2415 2417
imp 761 2418
all 2419
+ 2172 987
= 2421 8
+ 2247 1282
= 2423 235
imp 2422 2424
imp 780 2425
all 2426
all 2427
+ 2345 101
= 2429 8
+ 55 2345
+ 2431 794
= 2432 235
imp 2430 2433
imp 780 2434
all 2435
all 2436
all 2437
spec 810 2144 822
spec 2438 947 2439
spec 2428 54 2440
spec 2420 2144 2441
spec 2413 20 2442
mp 761 2443 828
+ 2267 1116
= 2445 2267
imp 761 2446
imp 761 2447
= 2445 689
imp 1870 2449
imp 761 2450
all 2451
= 2445 235
imp 1870 2453
imp 780 2454
all 2455
all 2456
+ 2267 794
= 2458 235
imp 1672 2459
imp 780 2460
all 2461
all 2462
all 2463
spec 810 54 822
spec 2464 1 2465
spec 2457 54 2466
spec 2452 54 2467
spec 2448 101 2468
mp 761 2469 828
mp 761 2470 828
mp 2407 2444 2471
mp 2365 2405 2472
mp 2317 2363 2473
= 566 2314
+ 631 2318
= 558 2476
+ 2476 0
= 559 2478
imp 205 2479
imp 2477 2480
= 581 8
= 582 11
imp 1144 2483
imp 2482 2484
all 2485
= 604 8
+ 604 20
= 2488 11
imp 205 2489
imp 2487 2490
all 2491
all 2492
spec 212 566 262
spec 2493 8 2494
spec 2486 2314 2495
spec 2481 1171 2496
= 558 0
+ 217 2144
+ 645 2499
+ 55 2500
+ 950 2501
+ 949 2500
= 2503 2313
+ 646 2151
+ 217 2505
+ 960 2506
= 2507 2318
+ 55 2506
+ 964 2509
= 2510 2321
imp 2508 2511
imp 655 2512
+ 660 2161
+ 646 2514
+ 973 2515
= 2516 8
+ 55 2515
+ 977 2518
= 2519 689
imp 2517 2520
imp 655 2521
all 2522
+ 680 2172
+ 660 2524
+ 989 2525
= 2526 8
+ 55 2525
+ 993 2528
= 2529 235
imp 2527 2530
imp 694 2531
all 2532
all 2533
+ 1550 1
+ 695 2535
+ 680 2536
+ 2537 101
= 2538 8
+ 51 2537
+ 2540 721
= 2541 235
imp 2539 2542
imp 694 2543
all 2544
all 2545
all 2546
spec 737 949 750
spec 2547 2500 2548
spec 2534 54 2549
spec 2523 2313 2550
spec 2513 0 2551
mp 655 2552 756
+ 948 2499
= 2554 2145
+ 959 2505
= 2556 2152
+ 51 2505
+ 1033 2558
= 2559 2368
imp 2557 2560
imp 955 2561
+ 972 2514
= 2563 8
+ 51 2514
+ 1041 2565
= 2566 979
imp 2564 2567
imp 955 2568
all 2569
+ 988 2524
= 2571 8
+ 51 2524
+ 1050 2573
= 2574 235
imp 2572 2575
imp 984 2576
all 2577
all 2578
+ 2536 101
= 2580 8
+ 51 2536
+ 2582 794
= 2583 235
imp 2581 2584
imp 984 2585
all 2586
all 2587
all 2588
spec 1019 948 1020
spec 2589 2499 2590
spec 2579 1 2591
spec 2570 2145 2592
spec 2562 8 2593
mp 955 2594 1026
+ 947 2144
= 2596 2144
+ 958 2151
= 2598 2151
+ 51 2151
+ 1078 2600
= 2601 2232
imp 2599 2602
imp 761 2603
+ 971 2161
= 2605 8
+ 51 2161
+ 1086 2607
= 2608 689
imp 2606 2609
imp 761 2610
all 2611
+ 987 2172
= 2613 8
+ 51 2172
+ 1095 2615
= 2616 235
imp 2614 2617
imp 780 2618
all 2619
all 2620
+ 2535 101
= 2622 8
+ 55 2535
+ 2624 794
= 2625 235
imp 2623 2626
imp 780 2627
all 2628
all 2629
all 2630
spec 810 947 822
spec 2631 2144 2632
spec 2621 54 2633
spec 2612 2144 2634
spec 2604 20 2635
mp 761 2636 828
+ 1116 2267
= 2638 2267
imp 655 2639
imp 655 2640
= 654 8
= 2638 689
imp 2642 2643
imp 655 2644
all 2645
= 2638 235
imp 2642 2647
imp 694 2648
all 2649
all 2650
+ 1116 721
= 2652 235
imp 896 2653
imp 694 2654
all 2655
all 2656
all 2657
spec 737 1 750
spec 2658 54 2659
spec 2651 54 2660
spec 2646 54 2661
spec 2641 101 2662
mp 655 2663 756
mp 655 2664 756
mp 2597 2637 2665
mp 2555 2595 2666
mp 2504 2553 2667
= 248 2501
= 101 1450
= 557 0
+ 1450 0
= 558 2672
imp 2671 2673
imp 2670 2674
= 116 8
= 580 0
= 581 11
imp 2677 2678
imp 2676 2679
all 2680
+ 225 20
= 2682 11
imp 205 2683
imp 1313 2684
all 2685
all 2686
spec 212 20 262
spec 2687 248 2688
spec 2681 950 2689
spec 2675 2501 2690
mp 1140 2691 1499
+ 51 2500
+ 2693 1771
+ 2500 1770
= 2695 2500
+ 2506 1775
= 2697 2506
+ 51 2506
+ 2699 1778
= 2700 2509
imp 2698 2701
imp 655 2702
+ 2515 1783
= 2704 8
+ 51 2515
+ 2706 1786
= 2707 689
imp 2705 2708
imp 655 2709
all 2710
+ 2525 1792
= 2712 8
+ 51 2525
+ 2714 1795
= 2715 235
imp 2713 2716
imp 694 2717
all 2718
all 2719
+ 699 2345
+ 680 2721
+ 2722 101
= 2723 8
+ 51 2722
+ 2725 721
= 2726 235
imp 2724 2727
imp 694 2728
all 2729
all 2730
all 2731
spec 737 2500 750
spec 2732 1770 2733
spec 2720 54 2734
spec 2711 2500 2735
spec 2703 0 2736
mp 655 2737 756
+ 2499 1169
= 2739 2499
+ 2505 1176
= 2741 2505
+ 2558 1811
= 2743 2558
imp 2742 2744
imp 955 2745
+ 2514 1187
= 2747 8
+ 2565 1818
= 2749 979
imp 2748 2750
imp 955 2751
all 2752
+ 2524 1199
= 2754 8
+ 2573 1826
= 2756 235
imp 2755 2757
imp 984 2758
all 2759
all 2760
+ 2721 101
= 2762 8
+ 51 2721
+ 2764 794
= 2765 235
imp 2763 2766
imp 984 2767
all 2768
all 2769
all 2770
spec 1019 2499 1020
spec 2771 1169 2772
spec 2761 1 2773
spec 2753 2499 2774
spec 2746 8 2775
mp 955 2776 1026
+ 2600 1271
= 2778 2600
imp 2409 2779
imp 955 2780
+ 2607 1276
= 2782 979
imp 2415 2783
imp 955 2784
all 2785
+ 2615 1282
= 2787 235
imp 2422 2788
imp 984 2789
all 2790
all 2791
+ 51 2345
+ 2793 794
= 2794 235
imp 2430 2795
imp 984 2796
all 2797
all 2798
all 2799
spec 1019 2144 1020
spec 2800 947 2801
spec 2792 1 2802
spec 2786 2144 2803
spec 2781 20 2804
mp 955 2805 1026
mp 2407 2806 2471
mp 2740 2777 2807
mp 2696 2738 2808
= 247 2693
+ 645 2506
= 256 2811
+ 2811 0
= 557 2813
imp 93 2814
imp 2812 2815
= 270 8
= 580 11
imp 205 2818
imp 2817 2819
all 2820
= 278 8
+ 278 20
= 2823 11
imp 205 2824
imp 2822 2825
all 2826
all 2827
spec 212 247 262
spec 2828 0 2829
spec 2821 2693 2830
spec 2816 1771 2831
= 256 0
= 468 0
+ 1509 1168
+ 1508 1167
= 2836 2500
+ 1516 1175
= 2838 2506
+ 1519 1180
= 2840 2699
imp 2839 2841
imp 955 2842
+ 1527 1186
= 2844 8
+ 1530 1191
= 2846 979
imp 2845 2847
imp 955 2848
all 2849
+ 1539 1198
= 2851 8
+ 1542 1203
= 2853 235
imp 2852 2854
imp 984 2855
all 2856
all 2857
+ 1556 794
= 2859 235
imp 1555 2860
imp 984 2861
all 2862
all 2863
all 2864
spec 1019 1508 1020
spec 2865 1167 2866
spec 2858 1 2867
spec 2850 2500 2868
spec 2843 0 2869
mp 955 2870 1026
+ 1507 944
= 2872 2499
+ 1515 956
= 2874 2505
+ 1574 1232
= 2876 2558
imp 2875 2877
imp 955 2878
+ 1526 969
= 2880 8
+ 1581 1240
= 2882 979
imp 2881 2883
imp 955 2884
all 2885
+ 1538 985
= 2887 8
+ 1589 1249
= 2889 235
imp 2888 2890
imp 984 2891
all 2892
all 2893
spec 1605 944 1606
spec 2894 1 2895
spec 2886 2499 2896
spec 2879 8 2897
mp 955 2898 1026
+ 1506 641
= 2900 2144
+ 1514 657
= 2902 2151
+ 1616 1077
= 2904 2600
imp 2903 2905
imp 955 2906
+ 1525 677
= 2908 8
+ 1623 1085
= 2910 979
imp 2909 2911
imp 955 2912
all 2913
+ 1537 696
= 2915 8
+ 1631 1094
= 2917 235
imp 2916 2918
imp 984 2919
all 2920
all 2921
spec 1647 641 1648
spec 2922 1 2923
spec 2914 2144 2924
spec 2907 20 2925
mp 955 2926 1026
+ 1656 878
= 2928 2267
imp 761 2929
imp 655 2930
= 2928 689
imp 1870 2932
imp 655 2933
all 2934
= 2928 235
imp 1870 2936
imp 694 2937
all 2938
all 2939
spec 2287 1 2288
spec 2940 54 2941
spec 2935 54 2942
spec 2931 101 2943
mp 655 2944 756
mp 761 2945 828
mp 2901 2927 2946
mp 2873 2899 2947
mp 2837 2871 2948
= 468 1703
imp 1150 2950
imp 1702 2951
= 225 0
= 470 11
imp 2953 2954
imp 1707 2955
all 2956
spec 1719 101 1720
spec 2957 1509 2958
spec 2952 1168 2959
mp 1700 2960 1767
mp 1306 2961 1386
subst 2834 2835 2693 2949 2962
spec 215 101 262
subst 2833 1671 2693 2963 2964
mp 2810 2832 2965
mp 1889 2966 1927
subst 2671 2694 2501 2809 2967
mp 2669 2692 2968
subst 2498 2502 2314 2668 2969
mp 2475 2497 2970
mp 1305 2971 1446
subst 2299 2315 2147 2474 2972
mp 2298 2312 2973
subst 2143 2148 638 2297 2974
spec 215 567 262
subst 2140 2141 638 2975 2976
mp 2115 2139 2977
= 1 1770
= 1 1726
imp 2118 2980
spec 221 1 1729
spec 2981 1770 2982
= 1 1169
= 1 218
imp 2118 2985
spec 1738 1 1739
spec 2986 1169 2987
= 1 947
= 1 1735
imp 2118 2990
spec 1748 1 1749
spec 2991 947 2992
= 1 1
= 1 1745
imp 2118 2995
spec 1758 1 1759
spec 2996 1 2997
refl 1
law 2999
mp 2994 2998 3000
mp 2989 2993 3001
mp 2984 2988 3002
mp 2979 2983 3003
mp 2114 2978 3004
subst 630 1942 638 2113 3005
subst 630 638 621 1940 3006
mp 627 628 3007
intro 3008
mp 579 625 3009
+ 569 0
= 3011 558
imp 3012 83
all 3013
imp 3014 83
+ 586 0
= 3016 581
imp 3017 83
all 3018
imp 3019 83
+ 581 8
= 592 3021
imp 3022 83
all 3023
imp 3024 83
imp 548 3025
imp 3020 3026
+ 931 0
= 3028 604
imp 3029 83
all 3030
imp 3031 83
+ 933 0
+ 604 8
= 3033 3034
imp 3035 83
all 3036
imp 3037 83
imp 97 3038
imp 3032 3039
all 3040
+ 713 225
+ 3042 224
+ 3043 0
= 3044 101
imp 3045 83
all 3046
imp 3047 83
+ 3043 20
+ 3049 0
= 3050 124
imp 3051 83
all 3052
imp 3053 83
imp 97 3054
imp 3048 3055
all 3056
all 3057
spec 133 619 262
spec 3058 566 3059
spec 3041 620 3060
spec 3027 8 3061
= 102 557
imp 3063 83
all 3064
imp 3065 83
= 123 101
imp 3067 83
all 3068
imp 3069 83
+ 585 0
= 3071 116
imp 3072 83
all 3073
imp 3074 83
= 117 8
imp 3076 83
all 3077
imp 3078 83
+ 116 8
= 3016 3080
imp 3081 83
all 3082
imp 3083 83
imp 3079 3084
imp 3075 3085
+ 930 0
= 3087 225
imp 3088 83
all 3089
imp 3090 83
+ 1156 0
= 3092 268
imp 3093 83
all 3094
imp 3095 83
imp 97 3096
imp 3091 3097
all 3098
+ 3042 0
= 3100 101
imp 3101 83
all 3102
imp 3103 83
+ 3042 20
+ 3105 0
= 3106 124
imp 3107 83
all 3108
imp 3109 83
imp 97 3110
imp 3104 3111
all 3112
all 3113
spec 133 124 262
spec 3114 20 3115
spec 3099 20 3116
spec 3086 248 3117
= 3071 8
imp 3119 83
all 3120
imp 3121 83
imp 1166 3122
spec 99 124 262
spec 3123 20 3124
mp 246 3125 262
mp 3070 3118 3126
= 20 248
imp 1144 3079
spec 99 20 262
spec 3129 248 3130
= 0 557
refl 248
law 3133
subst 3132 248 20 262 3134
mp 3128 3131 3135
mp 3066 3127 3136
mp 3015 3062 3137
mp 541 3138 262
mp 575 3010 3139
mp 565 568 3140
intro 3141
mp 542 556 3142
mp 527 535 3143
imp 140 83
= 248 8
imp 3146 83
all 3147
imp 3148 83
imp 3149 83
imp 3150 531
spec 202 8 262
spec 3151 152 3152
+ 569 9
s 3154
+ 3155 0
= 3156 3154
imp 3157 83
all 3158
imp 3159 83
+ 619 152
spec 148 3161 262
+ 558 135
+ 3163 0
= 3164 3154
imp 3165 83
all 3166
imp 3167 83
= 3156 3163
imp 3169 83
all 3170
imp 3171 83
+ 586 135
s 3173
+ 3174 0
+ 581 247
= 3175 3176
imp 3177 83
all 3178
imp 3179 83
+ 3176 0
= 3181 8
imp 3182 83
all 3183
imp 3184 83
= 3175 8
imp 3186 83
all 3187
imp 3188 83
imp 3185 3189
imp 3180 3190
+ 931 247
s 3192
+ 3193 0
= 3194 20
imp 3195 83
all 3196
imp 3197 83
= 3194 8
imp 3199 83
all 3200
imp 3201 83
imp 97 3202
imp 3198 3203
all 3204
+ 566 9
s 3161
spec 114 3207 262
spec 3205 3206 3208
spec 3191 3161 3209
+ 3207 1
= 3211 3206
spec 3170 1 262
+ 3155 1
= 3214 0
= 0 3163
= 3163 0
+ 631 1507
+ 51 3218
+ 2314 3219
+ 2313 3218
= 3221 637
+ 632 1515
+ 2318 3223
= 3224 667
+ 51 3223
+ 2321 3226
= 3227 672
imp 3225 3228
imp 761 3229
+ 633 1526
+ 2326 3231
= 3232 8
+ 51 3231
+ 2329 3234
= 3235 689
imp 3233 3236
imp 761 3237
all 3238
+ 656 1538
+ 2335 3240
= 3241 8
+ 51 3240
+ 2338 3243
= 3244 235
imp 3242 3245
imp 780 3246
all 3247
all 3248
spec 2357 3218 2358
spec 3249 54 3250
spec 3239 637 3251
spec 3230 0 3252
mp 761 3253 828
+ 2145 1507
= 3255 636
+ 2152 1515
= 3257 666
+ 55 1515
+ 2368 3259
= 3260 767
imp 3258 3261
imp 655 3262
+ 2162 1526
= 3264 8
+ 55 1526
+ 2375 3266
= 3267 689
imp 3265 3268
imp 655 3269
all 3270
+ 2173 1538
= 3272 8
+ 55 1538
+ 2383 3274
= 3275 235
imp 3273 3276
imp 694 3277
all 3278
all 3279
spec 2399 1507 2400
spec 3280 54 3281
spec 3271 636 3282
spec 3263 8 3283
mp 655 3284 756
+ 2144 1506
= 3286 635
+ 2151 1514
= 3288 665
+ 2232 1616
= 3290 837
imp 3289 3291
imp 761 3292
+ 2161 1525
= 3294 8
+ 2239 1623
= 3296 689
imp 3295 3297
imp 761 3298
all 3299
+ 2172 1537
= 3301 8
+ 2247 1631
= 3303 235
imp 3302 3304
imp 780 3305
all 3306
all 3307
spec 2438 1506 2439
spec 3308 54 3309
spec 3300 635 3310
spec 3293 20 3311
mp 761 3312 828
+ 2267 1656
= 3314 881
imp 1655 3315
imp 761 3316
= 3314 689
imp 1661 3318
imp 761 3319
all 3320
= 3314 235
imp 1661 3322
imp 780 3323
all 3324
all 3325
spec 2464 54 2465
spec 3326 54 3327
spec 3321 634 3328
spec 3317 101 3329
mp 761 3330 828
mp 1655 3331 1694
mp 3287 3313 3332
mp 3256 3285 3333
mp 3222 3254 3334
= 9 3219
= 3163 2478
imp 1708 3337
imp 2477 3338
= 247 0
= 3176 11
imp 3340 3341
imp 2482 3342
all 3343
spec 2493 9 2494
spec 3344 2314 3345
spec 3339 3219 3346
mp 2475 3347 2970
= 1714 0
+ 1509 1171
+ 1508 1170
= 3351 3218
+ 1516 1177
= 3353 3223
+ 1519 1181
= 3355 3226
imp 3354 3356
imp 955 3357
+ 1527 1188
= 3359 8
+ 1530 1192
= 3361 979
imp 3360 3362
imp 955 3363
all 3364
+ 1539 1200
= 3366 8
+ 1542 1204
= 3368 235
imp 3367 3369
imp 984 3370
all 3371
all 3372
spec 2865 1170 2866
spec 3373 1 3374
spec 3365 3218 3375
spec 3358 0 3376
mp 955 3377 1026
+ 1574 1233
= 3379 3259
imp 1810 3380
imp 655 3381
+ 1581 1241
= 3383 689
imp 1817 3384
imp 655 3385
all 3386
+ 1589 1250
= 3388 235
imp 1825 3389
imp 694 3390
all 3391
all 3392
spec 2221 1169 2222
spec 3393 54 3394
spec 3387 1507 3395
spec 3382 8 3396
mp 655 3397 756
mp 1808 3398 1886
mp 3352 3378 3399
= 1714 1703
imp 205 3401
imp 1702 3402
= 1671 11
imp 1144 3404
imp 1707 3405
all 3406
spec 1719 8 1720
spec 3407 1509 3408
spec 3403 1171 3409
mp 1700 3410 1767
mp 1305 3411 1446
subst 3349 3350 3219 3400 3412
spec 215 8 262
subst 1708 415 3219 3413 3414
mp 3336 3348 3415
subst 3217 3220 638 3335 3416
refl 3206
law 3418
subst 3216 3206 638 3417 3419
= 3207 638
= 3155 2116
= 3214 2119
imp 2118 3423
imp 3422 3424
= 3174 8
+ 3174 1
= 3427 11
imp 2118 3428
imp 3426 3429
all 3430
= 3193 8
+ 3193 20
= 3433 11
imp 205 3434
imp 3432 3435
all 3436
all 3437
spec 212 3207 262
spec 3438 1 3439
spec 3431 638 3440
spec 3425 1941 3441
= 3155 0
+ 54 3161
+ 54 3154
= 3445 0
= 3161 2147
= 3154 0
= 3445 1703
imp 3448 3449
imp 1702 3450
= 3173 0
+ 54 3173
= 3453 11
imp 3452 3454
imp 1707 3455
all 3456
spec 1719 3161 1720
spec 3457 1509 3458
spec 3451 2147 3459
mp 1700 3460 1767
+ 644 1510
+ 643 1508
= 3463 2146
+ 659 1516
= 3465 2153
+ 669 1520
= 3467 2156
imp 3466 3468
imp 655 3469
+ 679 1527
= 3471 8
+ 686 1531
= 3473 689
imp 3472 3474
imp 655 3475
all 3476
+ 698 1539
= 3478 8
+ 705 1543
= 3480 235
imp 3479 3481
imp 694 3482
all 3483
all 3484
spec 728 1508 751
spec 3485 54 3486
spec 3477 2146 3487
spec 3470 0 3488
mp 655 3489 756
+ 642 1507
= 3491 2145
+ 658 1515
= 3493 2152
+ 764 1574
= 3495 2193
imp 3494 3496
imp 761 3497
+ 678 1526
= 3499 8
+ 773 1581
= 3501 689
imp 3500 3502
imp 761 3503
all 3504
+ 697 1538
= 3506 8
+ 783 1589
= 3508 235
imp 3507 3509
imp 780 3510
all 3511
all 3512
spec 801 1507 823
spec 3513 54 3514
spec 3505 2145 3515
spec 3498 8 3516
mp 761 3517 828
+ 641 1506
= 3519 2144
+ 657 1514
= 3521 2151
+ 834 1616
= 3523 2232
imp 3522 3524
imp 761 3525
+ 677 1525
= 3527 8
+ 843 1623
= 3529 689
imp 3528 3530
imp 761 3531
all 3532
+ 696 1537
= 3534 8
+ 852 1631
= 3536 235
imp 3535 3537
imp 780 3538
all 3539
all 3540
spec 869 1506 870
spec 3541 54 3542
spec 3533 2144 3543
spec 3526 20 3544
mp 761 3545 828
+ 878 1656
= 3547 2267
imp 655 3548
imp 761 3549
= 3547 689
imp 2642 3551
imp 761 3552
all 3553
= 3547 235
imp 2642 3555
imp 780 3556
all 3557
all 3558
spec 903 54 904
spec 3559 54 3560
spec 3554 54 3561
spec 3550 101 3562
mp 761 3563 828
mp 655 3564 756
mp 3520 3546 3565
mp 3492 3518 3566
mp 3464 3490 3567
= 3154 920
imp 440 3569
imp 918 3570
= 3173 11
imp 1708 3572
imp 924 3573
all 3574
spec 938 152 939
spec 3575 644 3576
spec 3571 1510 3577
mp 916 3578 1501
mp 1699 3579 1931
subst 3448 3462 2147 3568 3580
mp 3447 3461 3581
subst 3446 2148 638 2297 3582
spec 215 3161 262
subst 3443 3444 638 3583 3584
mp 3421 3442 3585
mp 2114 3586 3004
subst 3215 1942 638 2113 3587
subst 3215 638 3206 3420 3588
mp 3212 3213 3589
intro 3590
mp 3172 3210 3591
+ 558 0
= 3593 569
imp 3594 83
all 3595
imp 3596 83
+ 581 0
= 3598 586
imp 3599 83
all 3600
imp 3601 83
+ 586 8
= 3181 3603
imp 3604 83
all 3605
imp 3606 83
imp 3149 3607
imp 3602 3608
+ 604 0
= 3610 931
imp 3611 83
all 3612
imp 3613 83
+ 2488 0
+ 931 8
= 3615 3616
imp 3617 83
all 3618
imp 3619 83
imp 97 3620
imp 3614 3621
all 3622
s 713
+ 3624 116
+ 224 3625
+ 3626 0
= 3627 101
imp 3628 83
all 3629
imp 3630 83
+ 3626 20
+ 3632 0
= 3633 124
imp 3634 83
all 3635
imp 3636 83
imp 97 3637
imp 3631 3638
all 3639
all 3640
spec 133 566 262
spec 3641 619 3642
spec 3623 9 3643
spec 3609 152 3644
+ 557 0
= 3646 101
imp 3647 83
all 3648
imp 3649 83
= 102 122
imp 3651 83
all 3652
imp 3653 83
= 117 585
imp 3655 83
all 3656
imp 3657 83
+ 580 0
= 3659 8
imp 3660 83
all 3661
imp 3662 83
+ 585 8
= 3598 3664
imp 3665 83
all 3666
imp 3667 83
imp 3663 3668
imp 3658 3669
= 323 930
imp 3671 83
all 3672
imp 3673 83
+ 2682 0
+ 930 8
= 3675 3676
imp 3677 83
all 3678
imp 3679 83
imp 97 3680
imp 3674 3681
all 3682
= 386 101
imp 3684 83
all 3685
imp 3686 83
+ 1319 0
= 3688 124
imp 3689 83
all 3690
imp 3691 83
imp 97 3692
imp 3687 3693
all 3694
all 3695
spec 133 20 262
spec 3696 124 3697
spec 3683 248 3698
spec 3670 20 3699
= 20 124
spec 3129 124 3130
= 0 122
refl 124
law 3704
subst 3703 124 20 262 3705
mp 3701 3702 3706
mp 3654 3700 3707
imp 2671 3663
spec 99 248 262
spec 3709 20 3710
mp 249 3711 262
mp 3650 3708 3712
mp 3597 3645 3713
mp 140 3714 262
mp 3168 3592 3715
mp 3160 3162 3716
intro 3717
mp 3145 3153 3718
mp 196 3144 3719
intro 3720
intro 3721
gen 3722
gen 3723
gen 3724
gen 3725
mp 255 523 3726
intro 3727
* 713 8
+ 3729 225
* 224 8
+ 3731 116
+ 3730 3732
= 3733 0
* 226 0
+ 3735 228
+ 713 224
* 3737 8
+ 225 116
+ 3738 3739
= 3740 0
+ 70 228
* 101 8
+ 3743 3739
+ 3743 0
= 3744 3745
refl 3742
law 3747
subst 3746 228 8 262 3748
+ 64 3739
= 3740 3750
refl 3736
law 3752
subst 3751 226 20 262 3753
subst 3741 3742 235 3749 3754
* 0 225
* 0 224
+ 101 116
+ 3757 3758
+ 3756 3759
= 0 3740
+ 3756 3757
+ 3762 3758
* 8 224
* 8 713
+ 3764 3765
+ 3766 0
+ 3765 0
+ 3764 3768
= 3767 3769
* 20 713
+ 3771 8
+ 3772 0
+ 3771 11
= 3773 3774
all 3775
spec 26 3756 262
spec 3776 3757 3777
spec 3770 3758 3778
+ 3762 228
+ 3766 3739
= 3781 3767
spec 422 101 423
refl 3780
law 3784
subst 3782 228 3758 3783 3785
+ 0 3739
= 3740 3787
= 3738 0
+ 225 224
* 3790 0
+ 224 713
* 3792 8
= 3793 0
+ 232 230
+ 3731 3729
= 3796 0
+ 3756 230
+ 3764 3729
+ 3764 0
= 3799 3800
* 713 0
* 0 713
= 3802 3803
spec 66 224 262
spec 3804 0 3805
refl 3798
law 3807
subst 3801 230 3757 3806 3808
+ 0 3729
= 3796 3810
= 230 3757
spec 66 225 262
spec 3812 0 3813
refl 3795
law 3815
subst 3811 232 3756 3814 3816
subst 3797 3798 3762 3809 3817
* 3792 0
+ 230 3802
= 3819 3820
+ 713 8
* 3822 0
+ 3802 59
= 3823 3824
all 3825
spec 80 225 262
spec 3826 224 3827
spec 3821 0 3828
subst 3794 3795 3762 3818 3829
= 3738 64
+ 713 0
+ 0 713
= 3832 3833
spec 18 224 262
spec 3834 225 3835
refl 3735
law 3837
subst 3831 226 3790 3836 3838
subst 3789 3791 3762 3830 3839
subst 3788 3735 3762 3840 3753
subst 3741 3780 3763 3786 3841
subst 3741 3763 3760 3779 3842
subst 3761 3736 3760 3843 3753
+ 3757 116
+ 3756 101
+ 3845 3846
+ 3765 225
+ 3764 116
+ 3848 3849
= 3850 0
+ 3756 3758
+ 3757 3852
+ 3765 3800
= 3854 3769
v n8
* 20 3856
+ 3857 11
+ 3857 0
+ 8 3859
= 3858 3860
all 3861
spec 37 3757 262
spec 3862 3756 3863
spec 3855 3758 3864
+ 116 3846
+ 3757 3866
+ 225 3849
+ 3765 3868
= 3869 3768
= 3868 0
+ 3756 228
+ 3764 3739
= 3873 3800
refl 3872
law 3875
subst 3874 228 3758 3783 3876
+ 225 3800
+ 3764 323
= 3878 3879
spec 434 3756 435
spec 3880 101 3881
subst 3871 3872 3852 3877 3882
refl 3867
law 3884
subst 3870 3866 3852 3883 3885
+ 3848 0
+ 3765 323
= 3887 3888
+ 3857 8
+ 3890 0
= 3891 3858
all 3892
spec 26 3757 262
spec 3893 116 3894
spec 3889 3846 3895
subst 3851 3867 3853 3886 3896
subst 3851 3853 3760 3865 3897
+ 3845 233
+ 3848 3732
= 3900 3887
= 3732 409
refl 233
law 3903
subst 3902 232 3756 3814 3904
refl 3899
law 3906
subst 3901 233 3846 3905 3907
+ 0 3732
= 3733 3909
= 3730 421
refl 231
law 3912
subst 3911 230 3757 3806 3913
refl 234
law 3915
subst 3910 231 3845 3914 3916
subst 3734 3899 3847 3908 3917
subst 3734 3847 3760 3898 3918
subst 3734 3760 3736 3844 3919
subst 3734 3736 235 3755 3920
intro 3921
intro 3922
gen 3923
gen 3924
gen 3925
gen 3926
gen 3927
gen 3928
gen 3929
mp 245 3728 3930
intro 3931
+ 646 8
= 0 3933
= 3933 0
spec 6 0 262
= 3933 16
refl 218
law 3938
subst 3937 217 1 1358 3939
subst 3935 5 0 3936 3940
subst 3934 218 0 3941 3939
subst 205 0 218 3942 262
intro 3943
gen 3944
gen 3945
gen 3946
mp 223 3932 3947
intro 3948
gen 462
mp 216 3949 3950
intro 3951
= 228 0
+ 8 20
+ 20 101
= 3955 28
refl 3954
law 3957
subst 3956 20 0 262 3958
+ 0 101
= 228 3960
refl 206
law 3962
subst 3961 101 8 262 3963
subst 3953 3954 11 3959 3964
intro 3965
intro 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 213 3952 3971
intro 3972
imp 163 83
spec 198 0 262
spec 197 8 3975
mp 3974 3976 262
mp 171 262 3977
intro 3978
dne 3979
intro 3980
gen 3981
gen 3982
mp 203 3973 3983
intro 3984
= 0 8
imp 3986 83
spec 174 0 262
spec 173 8 3988
imp 110 83
imp 3990 531
spec 165 8 262
spec 3991 0 3992
mp 159 3993 262
mp 163 3989 3994
imp 205 110
spec 99 8 262
spec 3996 0 3997
refl 0
law 3999
subst 3986 0 8 262 4000
mp 93 3998 4001
mp 97 262 4002
intro 4003
mp 3987 3995 4004
intro 4005
gen 4006
gen 4007
mp 199 3985 4008
intro 4009
mp 184 262 262
intro 4011
intro 4012
mp 187 262 4013
intro 4014
dne 4015
mp 183 4016 262
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
mp 192 4010 4022
intro 4023
= 136 20
imp 4025 83
all 4026
imp 4027 83
spec 148 8 262
imp 249 83
all 4030
imp 4031 83
imp 97 3149
imp 4032 4033
= 257 20
imp 4035 83
all 4036
imp 4037 83
= 257 8
imp 4039 83
all 4040
imp 4041 83
imp 97 4042
imp 4038 4043
all 4044
spec 114 9 262
spec 4045 0 4046
spec 4034 8 4047
imp 205 83
imp 4049 3149
imp 110 4050
spec 174 8 262
spec 4051 0 4052
mp 97 4053 262
mp 167 4054 262
mp 171 4048 4055
mp 163 4056 262
mp 4028 4029 4057
intro 4058
dne 4059
intro 4060
intro 4061
gen 4062
gen 4063
mp 179 4024 4064
intro 4065
spec 157 0 262
mp 151 4067 262
spec 292 0 262
= 0 101
refl 20
law 4071
subst 4070 20 124 3706 4072
= 557 117
= 0 20
refl 8
law 4076
subst 4075 8 152 262 4077
+ 54 3960
+ 101 152
+ 116 9
= 0 4081
= 4081 0
+ 101 214
+ 116 415
= 4085 0
+ 54 102
+ 54 3080
= 4088 214
= 117 409
spec 18 101 262
spec 4090 0 4091
refl 4087
law 4093
subst 4089 102 3960 4092 4094
= 414 418
+ 225 11
+ 8 323
= 4097 4098
all 4099
spec 37 101 262
spec 4100 54 4101
spec 4096 0 4102
subst 4086 4087 4079 4095 4103
= 4081 117
refl 4080
law 4106
subst 4105 152 214 462 4107
subst 4083 4084 4079 4104 4108
subst 4082 4080 4079 4109 4107
+ 1671 0
+ 468 8
= 4112 0
= 469 418
spec 478 101 479
spec 4114 0 4115
subst 4113 4087 4079 4095 4116
= 557 16
+ 101 54
spec 4090 54 4091
= 0 485
= 485 0
s 1344
= 491 152
refl 4123
law 4125
subst 4124 1344 101 1346 4126
addS 101 1
law 4128
subst 4122 4123 247 4127 4129
refl 4119
law 4131
subst 4121 4119 247 4130 4132
subst 2833 4119 1671 4120 4133
subst 4118 247 1671 4134 3134
subst 2671 4111 4079 4117 4135
subst 2671 4079 4080 4110 4136
subst 4074 152 8 4078 4137
subst 2671 124 20 4073 4138
mp 249 4069 4139
intro 4140
mp 294 262 4141
intro 4142
gen 4143
mp 155 4068 4144
intro 4145
dne 4146
mp 4032 262 4147
intro 4148
= 101 102
subst 3986 0 1 262 4000
= 0 1344
refl 1463
law 4153
subst 4152 1463 20 1465 4154
subst 4150 1 0 4151 4155
subst 1144 28 8 262 4156
mp 40 262 4157
intro 4158
dne 4159
mp 4032 262 4160
intro 4161
mp 151 4149 4162
intro 4163
dne 4164
mp 4032 262 4165
intro 4166
gen 4167
mp 96 262 4168
intro 4169
dne 4170
intro 4171
intro 4172
gen 4173
gen 4174
mp 175 4066 4175
intro 4176
imp 200 553
all 4178
imp 165 4179
all 4180
imp 86 83
= 11 1
imp 4183 83
all 4184
imp 4185 83
imp 4182 4186
all 4187
ind 165
spec 86 0 262
mp 86 262 4190
intro 4191
dne 4192
intro 4193
gen 4194
mp 4188 4189 4195
= 28 247
imp 4197 83
all 4198
imp 4199 83
= 11 256
imp 4201 83
all 4202
imp 4203 83
spec 142 0 262
spec 141 20 4205
imp 3079 83
imp 321 83
all 4208
imp 4209 83
imp 4207 4210
spec 4211 0 262
= 257 9
imp 4213 83
all 4214
imp 4215 83
imp 3079 4216
spec 142 20 262
spec 4217 0 4218
mp 110 4219 262
subst 4042 152 8 4078 4220
mp 4032 262 4221
intro 4222
mp 3990 4212 4223
mp 531 4206 4224
subst 4204 152 8 4078 4225
mp 4200 262 4226
intro 4227
gen 4228
mp 155 4068 4229
intro 4230
dne 4231
mp 553 262 4232
intro 4233
= 11 247
imp 4235 83
all 4236
imp 4237 83
spec 86 9 262
subst 4238 1 0 4151 4239
mp 553 262 4240
intro 4241
mp 151 4234 4242
intro 4243
dne 4244
intro 4245
gen 4246
intro 4247
gen 4248
mp 4181 4196 4249
mp 166 4177 4250
intro 4251
= 152 1
imp 4253 83
= 9 152
imp 4255 83
all 4256
imp 4257 83
imp 4254 4258
imp 157 4259
all 4260
imp 2994 83
= 1 152
imp 4263 83
all 4264
imp 4265 83
imp 4262 4266
ind 157
mp 2994 262 3000
intro 4269
dne 4270
intro 4271
mp 4267 4268 4272
= 152 152
spec 4256 0 262
refl 152
law 4276
mp 4274 4275 4277
intro 4278
intro 4279
intro 4280
gen 4281
mp 4261 4273 4282
mp 158 4252 4283
intro 4284
nz 0
law 4286
+ 8 152
= 4288 448
+ 0 9
= 4290 2
= 9 1
imp 4291 4292
+ 0 135
= 4294 16
= 135 8
imp 4295 4296
all 4297
spec 49 152 262
spec 4298 1 4299
spec 4293 8 4300
+ 20 9
= 4302 0
+ 135 8
= 4304 0
= 0 1463
refl 448
law 4307
subst 4306 448 8 1398 4308
subst 4305 8 448 4309 262
+ 54 16
= 0 4304
+ 1714 8
= 4313 0
+ 54 21
= 4315 214
= 28 45
spec 18 8 262
spec 4317 0 4318
refl 476
law 4320
subst 4316 11 16 4319 4321
+ 1714 0
+ 54 28
= 4323 4324
spec 478 8 479
spec 4325 0 4326
subst 4314 476 4311 4322 4327
= 4304 16
spec 4317 54 4318
+ 20 54
= 0 4331
= 4331 0
s 1463
= 4334 152
refl 449
law 4336
subst 4335 448 8 1398 4337
addS 8 1
law 4339
subst 4333 449 9 4338 4340
refl 444
law 4342
subst 4332 444 9 4341 4343
subst 1708 444 415 4330 4344
refl 10
law 4346
subst 4329 9 415 4345 4347
subst 4305 475 4311 4328 4348
subst 4312 10 4311 4349 4347
+ 8 214
+ 20 415
= 4352 0
+ 20 214
= 4354 4324
+ 101 11
+ 8 102
= 4356 4357
all 4358
spec 37 8 262
spec 4359 54 4360
spec 4355 0 4361
subst 4353 476 4311 4322 4362
= 4302 28
refl 4288
law 4365
subst 4364 152 214 462 4366
subst 4303 4351 4311 4363 4367
subst 4303 4311 10 4350 4368
subst 4303 10 448 4310 4369
mp 4289 4301 4370
mp 4253 4287 4371
mp 83 262 4372
intro 4373
gen 4374
mp 146 262 4375
intro 4376
dne 4377
intro 4378
gen 4379
mp 149 4285 4380
intro 4381
= 248 135
imp 4383 83
all 4384
imp 4385 83
spec 4384 0 262
+ 247 8
= 4388 152
= 0 124
refl 28
law 4391
subst 4390 28 8 262 4392
subst 4075 8 28 4393 4077
= 4388 0
+ 54 45
s 28
s 124
= 0 4398
= 4398 0
+ 45 54
+ 8 101
+ 4402 54
= 4403 0
+ 0 1714
= 4351 476
spec 37 0 262
spec 36 54 4407
spec 4406 20 4408
+ 0 4331
+ 8 4119
= 4411 11
= 102 3960
spec 18 20 262
spec 4413 54 4414
refl 4410
law 4416
subst 4412 4331 1714 4415 4417
+ 4402 0
= 4419 4357
spec 26 0 262
spec 25 20 4421
spec 4420 54 4422
subst 4404 4410 4405 4418 4423
subst 4404 4405 4396 4409 4424
s 45
= 0 4403
+ 45 1
s 4428
+ 4402 1
s 4430
= 4431 152
add0 45
law 4433
refl 4429
law 4435
subst 4432 4428 45 4434 4436
addS 45 1
law 4438
subst 4404 4429 4426 4437 4439
refl 4401
law 4441
subst 4427 4401 4426 4440 4442
= 4398 152
spec 4413 0 4414
refl 4397
law 4446
subst 4444 28 45 4445 4447
subst 4400 4426 4401 4443 4448
subst 4400 4401 4396 4425 4449
subst 4399 4397 4396 4450 4447
+ 1671 8
= 4452 0
+ 54 124
= 4454 214
refl 4324
law 4456
subst 4455 28 45 4445 4457
= 4111 4087
spec 478 20 479
spec 4459 0 4460
subst 4453 4324 4396 4458 4461
= 4388 16
= 0 4119
= 4119 0
= 4123 152
refl 4334
law 4467
subst 4466 1463 20 1465 4468
addS 20 1
law 4470
subst 4465 4334 135 4469 4471
refl 4331
law 4473
subst 4464 4331 135 4472 4474
subst 3340 4331 1714 4415 4475
refl 136
law 4477
subst 4463 135 1714 4476 4478
subst 4395 4323 4396 4462 4479
subst 4395 4396 4397 4451 4480
subst 4389 28 8 4394 4481
mp 137 4387 4482
intro 4483
mp 4386 262 4484
intro 4485
gen 4486
mp 96 262 4487
intro 4488
dne 4489
intro 4490
gen 4491
gen 4492
mp 143 4382 4493
intro 4494
= 3071 122
imp 4496 83
all 4497
imp 4498 83
= 3087 585
imp 4500 83
all 4501
imp 4502 83
+ 585 11
= 4504 122
spec 4501 11 262
+ 930 21
= 4507 3960
= 0 225
= 0 1319
refl 268
law 4511
subst 4510 268 116 262 4512
refl 116
law 4514
subst 4509 116 268 4513 4515
= 4507 3688
= 0 3080
refl 102
law 4519
subst 4518 102 20 262 4520
subst 4070 20 102 4521 4072
= 4507 0
+ 101 225
+ 8 4524
+ 0 4525
+ 268 102
+ 1319 3080
= 0 4528
= 4528 0
+ 8 225
+ 4531 3960
+ 20 224
+ 8 116
+ 4533 4534
= 4535 0
+ 0 4524
+ 8 4537
spec 4359 0 4360
spec 35 4524 4539
+ 225 3960
+ 8 4541
+ 224 4534
+ 20 4543
= 4544 28
= 4543 0
+ 0 585
+ 8 930
= 4548 11
+ 0 224
= 386 4550
spec 18 225 262
spec 4551 101 4552
refl 4547
law 4554
subst 4549 585 4524 4553 4555
+ 713 11
+ 8 3832
= 4557 4558
all 4559
spec 37 225 262
spec 4560 0 4561
spec 433 101 4562
subst 4546 4547 4537 4556 4563
refl 4542
law 4565
subst 4545 4541 4537 4564 4566
+ 4533 0
+ 20 386
= 4568 4569
+ 124 0
= 4571 4356
all 4572
spec 26 8 262
spec 4573 225 4574
spec 4570 3960 4575
subst 4536 4542 4538 4567 4576
subst 4536 4538 4526 4540 4577
+ 4531 102
+ 4533 3080
= 4580 4568
refl 4579
law 4582
subst 4581 102 3960 4092 4583
+ 0 3080
= 4528 4585
spec 4551 8 4552
refl 4527
law 4588
subst 4586 268 4531 4587 4589
subst 4530 4579 4532 4584 4590
subst 4530 4532 4526 4578 4591
subst 4529 4527 4526 4592 4589
+ 4524 16
+ 116 224
+ 4595 3954
= 4596 0
+ 0 4531
+ 101 4598
+ 8 4533
+ 116 4600
= 4601 0
+ 101 4531
+ 0 4603
+ 116 4533
+ 8 4605
= 4606 11
+ 116 28
+ 20 117
= 4608 4609
spec 4100 8 4101
spec 4610 225 4611
refl 4604
law 4613
subst 4607 4603 4525 4612 4614
+ 116 11
+ 8 117
= 4616 4617
spec 4100 0 4101
spec 4618 4531 4619
subst 4602 4604 4526 4615 4620
+ 225 16
+ 101 4622
+ 224 3954
+ 116 4624
= 4625 117
= 4624 0
+ 0 268
+ 8 1319
= 4629 11
refl 4628
law 4631
subst 4630 268 4531 4587 4632
spec 433 8 4562
subst 4627 4628 4598 4633 4634
refl 4623
law 4636
subst 4626 4622 4598 4635 4637
+ 4595 0
+ 116 386
= 4639 4640
+ 268 0
= 4642 4097
all 4643
spec 26 101 262
spec 4644 225 4645
spec 4641 16 4646
subst 4597 4623 4599 4638 4647
subst 4597 4599 4526 4621 4648
+ 4524 11
+ 4595 21
= 4651 4639
refl 4650
law 4653
subst 4652 11 16 4319 4654
+ 0 21
= 4507 4656
refl 4504
law 4658
subst 4657 585 4524 4553 4659
subst 4523 4650 4594 4655 4660
subst 4523 4594 4526 4649 4661
subst 4523 4526 4527 4593 4662
subst 4517 102 20 4522 4663
subst 4508 268 116 4516 4664
mp 4505 4506 4665
intro 4666
mp 4503 262 4667
intro 4668
gen 4669
mp 105 262 4670
intro 4671
dne 4672
mp 4499 262 4673
intro 4674
gen 4675
mp 120 262 4676
intro 4677
dne 4678
intro 4679
intro 4680
gen 4681
gen 4682
gen 4683
gen 4684
mp 134 4495 4685
intro 4686
= 117 20
imp 4688 83
all 4689
imp 4690 83
= 323 101
imp 4692 83
all 4693
imp 4694 83
= 4616 20
spec 4693 11 262
+ 225 21
= 4698 0
= 4698 16
= 0 116
= 0 2682
refl 3080
law 4703
subst 4702 3080 101 262 4704
refl 101
law 4706
subst 4701 101 3080 4705 4707
+ 0 4534
+ 3080 0
+ 2682 8
= 0 4711
= 4711 0
+ 4534 0
+ 20 225
+ 4715 8
= 4716 0
+ 8 409
spec 35 116 4539
+ 20 268
= 4720 28
refl 4617
law 4722
subst 4721 117 409 424 4723
+ 4715 0
+ 20 323
= 4725 4726
spec 4573 116 4574
spec 4727 0 4728
subst 4717 4617 4718 4724 4729
subst 4717 4718 4709 4719 4730
= 4711 16
spec 422 8 423
refl 4710
law 4734
subst 4732 3080 4534 4733 4735
subst 4713 4714 4709 4731 4736
subst 4712 4710 4709 4737 4735
+ 116 16
+ 225 3954
= 4740 0
+ 8 2682
= 4742 11
refl 4585
law 4744
subst 4743 3080 4534 4733 4745
spec 434 0 435
spec 4099 8 4747
subst 4741 4585 4709 4746 4748
= 4698 323
refl 4616
law 4751
subst 4750 11 16 4319 4752
subst 4699 4739 4709 4749 4753
subst 4699 4709 4710 4738 4754
subst 4700 3080 101 4708 4755
subst 4699 102 20 4522 4756
mp 4696 4697 4757
intro 4758
mp 4695 262 4759
intro 4760
gen 4761
mp 105 262 4762
intro 4763
dne 4764
mp 4691 262 4765
intro 4766
gen 4767
mp 105 262 4768
intro 4769
dne 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
mp 115 4687 4776
intro 4777
= 448 0
spec 95 1 262
= 1463 0
subst 4781 8 0 262 1398
mp 4779 4780 4782
intro 4783
intro 4784
gen 4785
gen 4786
mp 100 4778 4787
intro 4788
= 441 152
spec 89 54 262
= 0 9
subst 4792 152 214 462 4277
subst 446 214 152 4793 443
mp 4790 4791 4794
intro 4795
gen 4796
mp 92 4789 4797
intro 4798
spec 84 0 262
mp 6 4800 3936
intro 4801
gen 4802
mp 87 4799 4803
intro 4804
* 206 8
= 4806 0
* 0 21
* 8 206
= 4809 0
* 0 20
+ 4811 64
* 8 101
* 8 20
+ 4813 4814
= 4815 0
+ 70 64
+ 3743 4814
= 4818 3745
spec 66 0 262
spec 65 8 4820
refl 4817
law 4822
subst 4819 64 59 4821 4823
+ 0 4814
= 4815 4825
spec 65 20 4820
refl 4812
law 4828
subst 4826 4811 70 4827 4829
subst 4816 4817 77 4824 4830
* 8 102
+ 4813 59
= 4832 4833
spec 74 0 262
spec 73 20 4835
spec 4834 8 4836
subst 4810 4812 77 4831 4837
* 206 0
* 0 206
= 4839 4840
spec 66 21 262
spec 4841 0 4842
subst 4807 4808 77 4838 4843
gen 4844
gen 4845
gen 4846
mp 81 4805 4847
intro 4848
* 20 4288
* 20 152
+ 69 4851
= 4850 4852
imp 72 4853
all 4854
* 8 2
* 8 1
+ 59 4857
= 4856 4858
ind 72
* 20 448
= 4861 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4865 4866
* 20 1
= 0 4868
mul0 8
law 4870
refl 4857
law 4872
subst 4869 4857 1 4871 4873
refl 4864
law 4875
subst 4867 1 4857 4874 4876
= 0 4865
add0 59
law 4879
subst 4878 4864 59 4880 4876
subst 4863 4864 4858 4877 4881
= 4861 70
refl 4856
law 4884
subst 4883 2 0 452 4885
subst 4862 59 4858 4882 4886
mp 4859 4860 4887
* 101 4302
= 4889 0
* 20 12
s 21
* 101 4892
= 4893 0
+ 68 20
* 101 21
+ 4896 101
= 4897 0
+ 71 20
* 101 20
+ 4900 3743
+ 4901 101
= 4902 0
+ 70 20
+ 69 4904
+ 3743 101
+ 4900 4906
+ 4900 0
= 4907 4908
* 101 9
= 0 4910
mulS 20 0
law 4912
refl 4851
law 4914
subst 4911 4851 4904 4913 4915
refl 4905
law 4917
subst 4909 4904 4851 4916 4918
+ 4901 0
+ 4900 3745
= 4920 4921
* 116 101
+ 4923 8
+ 4924 0
+ 4923 11
= 4925 4926
all 4927
spec 26 69 262
spec 4928 70 4929
spec 4922 20 4930
subst 4903 4905 4852 4919 4931
= 4897 3960
refl 4895
law 4934
subst 4933 68 71 262 4935
subst 4898 4899 4852 4932 4936
mulS 20 11
law 4938
subst 4894 4895 4852 4937 4939
* 101 0
= 4889 4941
addS 8 0
law 4943
refl 4850
law 4945
subst 4942 4288 12 4944 4946
subst 4890 4891 4852 4940 4947
intro 4948
gen 4949
mp 4855 4888 4950
gen 4951
gen 4952
mp 75 4849 4953
intro 4954
* 8 152
* 152 8
= 4956 4957
imp 65 4958
all 4959
* 0 1
= 4961 51
ind 65
= 4857 0
= 0 645
refl 51
law 4966
subst 4965 51 1 1380 4967
mul0 0
law 4969
subst 4964 1 51 4968 4970
mp 4962 4963 4971
* 20 9
= 4973 0
+ 59 8
+ 69 20
= 4976 0
+ 64 8
* 9 20
= 0 4979
spec 62 0 262
spec 61 8 4981
refl 4957
law 4983
subst 4980 4957 4978 4982 4984
= 4976 45
refl 4975
law 4987
subst 4986 59 64 262 4988
subst 4977 4978 4957 4985 4989
mulS 8 0
law 4991
subst 4974 4975 4957 4990 4992
intro 4993
gen 4994
mp 4960 4972 4995
gen 4996
mp 67 4955 4997
intro 4998
* 9 152
+ 4956 152
= 5000 5001
imp 61 5002
all 5003
* 152 1
+ 4961 1
= 5005 5006
ind 61
* 9 1
= 5009 0
+ 4857 1
= 0 5011
add0 4961
law 5013
refl 5006
law 5015
subst 5012 5006 4961 5014 5016
= 0 4857
refl 4961
law 5019
subst 5018 4961 1 4970 5020
subst 2118 4961 5006 5017 5021
mul0 152
law 5023
subst 5010 1 5006 5022 5024
mp 5007 5008 5025
* 135 9
= 5027 0
+ 58 9
* 135 8
+ 5030 135
= 5031 0
+ 60 9
+ 69 8
+ 5034 135
= 5035 0
+ 60 8
s 5037
+ 5034 20
s 5039
= 5040 0
+ 4975 0
s 5042
+ 4976 8
s 5044
= 5045 0
+ 4975 152
+ 4976 9
= 5048 4290
= 0 4973
refl 4956
law 5051
subst 5050 4956 4975 4992 5052
refl 5047
law 5054
subst 5049 4975 4956 5053 5055
= 0 5048
addS 4975 0
law 5058
subst 5057 5047 5043 5059 5055
subst 5046 5047 5001 5056 5060
= 5040 152
+ 5034 0
+ 4866 8
= 5063 5064
+ 4900 8
+ 5066 0
+ 4908 8
= 5067 5068
all 5069
spec 32 59 262
spec 5070 0 5071
spec 5065 8 5072
refl 5038
law 5074
subst 5062 5037 5042 5073 5075
subst 5041 5043 5001 5061 5076
addS 60 8
law 5078
subst 5036 5038 5001 5077 5079
= 5031 4294
refl 5029
law 5082
subst 5081 58 60 262 5083
subst 5032 5033 5001 5080 5084
mulS 9 0
law 5086
subst 5028 5029 5001 5085 5087
intro 5088
gen 5089
mp 5004 5026 5090
gen 5091
mp 63 4999 5092
intro 5093
* 54 152
= 5095 152
imp 56 5096
all 5097
* 54 1
= 5099 1
ind 56
mul0 54
law 5102
mp 5100 5101 5103
* 54 9
= 5105 0
+ 631 54
= 5107 0
s 878
+ 631 1
s 5110
= 5111 0
s 55
s 631
= 5114 152
refl 5113
law 5116
subst 5115 55 0 262 5117
= 5111 152
add0 55
law 5120
refl 5109
law 5122
subst 5119 878 55 5121 5123
subst 5112 5113 152 5118 5124
addS 55 1
law 5126
subst 5108 5109 152 5125 5127
mulS 54 0
law 5129
subst 5106 2267 152 5128 5130
intro 5131
gen 5132
mp 5098 5104 5133
mp 57 5094 5134
intro 5135
* 1 152
= 5137 1
imp 52 5138
all 5139
* 1 1
= 5141 1
ind 52
mul0 1
law 5144
mp 5142 5143 5145
* 1 9
= 5147 0
+ 645 1
= 5149 0
add0 51
law 5151
subst 5150 51 1 262 5152
mulS 1 0
law 5154
subst 5148 1116 1 5153 5155
intro 5156
gen 5157
mp 5140 5146 5158
mp 53 5136 5159
intro 5160
= 102 28
= 101 20
imp 5162 5163
= 117 11
imp 5165 2676
all 5166
spec 43 20 262
spec 5167 8 5168
spec 5164 0 5169
= 124 0
= 4402 0
spec 17 8 442
subst 5172 16 11 5173 262
subst 5171 45 11 5174 4445
mp 39 5170 5175
intro 5176
gen 5177
gen 5178
gen 5179
mp 50 5161 5180
intro 5181
+ 20 152
= 5183 4288
imp 5184 40
imp 41 5185
all 5186
= 448 2
imp 5188 93
ind 41
subst 4781 2 0 452 262
subst 205 448 0 5191 4309
intro 5192
mp 5189 5190 5193
= 4397 12
inj 28 11
law 5196
+ 101 9
= 5198 0
subst 5199 4288 12 4944 262
= 0 5198
addS 20 0
law 5202
refl 5183
law 5204
subst 5201 5183 4397 5203 5205
subst 4400 5183 12 5200 5206
mp 5195 5197 5207
mp 39 262 5208
intro 5209
intro 5210
gen 5211
mp 5187 5194 5212
gen 5213
gen 5214
mp 44 5182 5215
intro 5216
+ 101 21
= 5218 0
+ 206 8
= 5220 0
+ 3954 0
+ 3955 0
+ 20 102
= 5223 5224
spec 4573 20 4574
spec 5225 0 5226
= 5220 16
spec 4413 8 4414
refl 22
law 5230
subst 5228 21 3954 5229 5231
subst 5221 5222 34 5227 5232
= 0 5220
+ 206 0
+ 101 28
= 5235 5236
= 4710 4616
all 5238
spec 26 20 262
spec 5239 8 5240
spec 5237 0 5241
subst 5234 22 23 5242 5231
subst 5219 22 34 5233 5243
gen 5244
gen 5245
gen 5246
mp 38 5217 5247
intro 5248
+ 20 16
= 0 619
spec 5239 0 5240
spec 4572 8 5252
refl 29
law 5254
subst 5251 29 5250 5253 5255
= 5218 102
refl 23
law 5258
subst 5257 11 16 4319 5259
subst 5219 5250 29 5256 5260
subst 5221 23 29 5261 5242
gen 5262
gen 5263
gen 5264
mp 33 5249 5265
intro 5266
+ 21 152
+ 20 4288
= 5268 5269
imp 24 5270
all 5271
+ 11 1
+ 8 2
= 5273 5274
ind 24
+ 21 1
= 5277 0
= 21 28
= 0 448
refl 2
law 5281
subst 5280 2 0 452 5282
refl 11
law 5284
subst 5279 0 2 5283 5285
add0 11
law 5287
subst 5278 11 5274 5286 5288
mp 5275 5276 5289
+ 206 9
= 5291 0
s 22
s 5220
= 5294 0
s 23
s 5218
= 5297 0
+ 20 12
+ 101 4892
= 5300 102
= 0 4302
subst 5302 4288 12 4944 4366
refl 5299
law 5304
subst 5301 12 4288 5303 5305
= 0 5300
addS 20 11
law 5308
subst 5307 5299 5296 5309 5305
subst 5298 5299 5269 5306 5310
= 5294 152
refl 5293
law 5313
subst 5312 22 23 262 5314
subst 5295 5296 5269 5311 5315
addS 21 0
law 5317
subst 5292 5293 5269 5316 5318
intro 5319
gen 5320
mp 5272 5290 5321
gen 5322
gen 5323
mp 27 5267 5324
intro 5325
+ 152 8
= 4288 5327
imp 17 5328
all 5329
= 2 5
ind 17
= 0 1391
refl 5
law 5334
subst 5333 5 0 3936 5335
subst 4779 0 5 5336 452
mp 5331 5332 5337
= 4892 0
s 16
+ 9 20
= 0 5341
spec 14 0 262
spec 13 8 5343
refl 5327
law 5345
subst 5342 5327 5340 5344 5346
= 4892 152
refl 12
law 5349
subst 5348 11 16 262 5350
subst 5339 5340 5327 5347 5351
subst 4303 12 5327 5352 4944
intro 5353
gen 5354
mp 5330 5338 5355
gen 5356
mp 19 5326 5357
intro 5358
+ 9 152
s 4288
= 5360 5361
imp 13 5362
all 5363
+ 152 1
= 5365 447
ind 13
+ 9 1
= 5368 0
subst 4255 0 2 5283 4277
add0 152
law 5371
subst 5369 152 447 5370 5372
mp 5366 5367 5373
+ 135 9
= 5375 0
s 10
s 4304
= 5378 0
s 12
s 4892
= 5381 152
refl 5380
law 5383
subst 5382 12 4288 5303 5384
= 5378 152
refl 5377
law 5387
subst 5386 10 12 262 5388
subst 5379 5380 5361 5385 5389
addS 9 0
law 5391
subst 5376 5377 5361 5390 5392
intro 5393
gen 5394
mp 5364 5374 5395
gen 5396
mp 15 5359 5397
intro 5398
+ 1 152
= 5400 152
imp 6 5401
all 5402
ind 6
mp 955 5404 1404
+ 1 9
= 5406 0
s 5
s 1391
= 5409 152
refl 5408
law 5411
subst 5410 5 0 262 5412
addS 1 0
law 5414
subst 5407 5408 152 5413 5415
intro 5416
gen 5417
mp 5403 5405 5418
mp 7 5399 5419
intro 5420
gen 452
mp 4 5421 5422"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((Nat.succ n0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((n2 = (Nat.succ n3)) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((Nat.succ n0) + n4) = (n0 + (Nat.succ n4))))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (((Nat.succ n0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 = (Nat.succ n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((Nat.succ n0) + n4) = (n0 + (Nat.succ n4))))))))))))) :=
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
