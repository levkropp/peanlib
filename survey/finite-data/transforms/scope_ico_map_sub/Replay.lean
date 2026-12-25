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
  peanis_table% "v n7
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 3 9
v n5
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
+ 11 1
= 25 0
imp 26 5
all 27
imp 28 5
v n4
v n1
+ 30 31
= 32 3
imp 29 33
= 2 11
imp 35 5
all 36
imp 37 5
= 31 19
imp 38 39
imp 40 5
imp 34 41
imp 42 5
= 25 3
imp 44 5
all 45
imp 46 5
+ 30 1
= 48 11
imp 47 49
= 14 11
imp 51 5
all 52
imp 53 5
= 1 19
imp 54 55
imp 56 5
imp 50 57
imp 58 5
v n2
+ 60 1
= 61 31
imp 62 5
all 63
imp 64 5
+ 31 60
= 66 1
imp 65 67
+ 31 1
= 69 60
imp 70 5
all 71
imp 72 5
= 60 19
imp 73 74
imp 75 5
imp 68 76
imp 77 5
= 9 60
s 31
+ 80 1
= 81 11
imp 82 5
all 83
imp 84 5
v n9
+ 86 60
= 2 87
imp 88 5
all 89
imp 90 5
v n8
+ 92 31
= 14 93
imp 91 94
+ 87 1
= 96 0
imp 97 5
all 98
imp 99 5
imp 100 55
imp 101 5
imp 95 102
imp 103 5
+ 9 31
= 1 105
imp 104 106
all 107
imp 85 108
all 109
imp 110 5
imp 79 111
imp 112 5
imp 29 113
imp 78 114
imp 59 115
imp 43 116
imp 24 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124"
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
= 21 116
+ 225 0
= 247 116
imp 248 83
all 249
imp 250 83
imp 251 97
imp 180 252
imp 246 253
all 254
all 255
all 256
all 257
all 258
= 21 224
= 28 225
+ 224 116
= 262 225
+ 8 101
= 264 0
= 116 101
imp 265 266
imp 263 267
imp 261 268
imp 260 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
imp 188 185
all 278
all 279
all 280
= 117 225
imp 282 83
all 283
imp 284 83
imp 285 163
imp 180 286
imp 246 287
all 288
all 289
all 290
all 291
all 292
= 11 101
imp 294 83
all 295
imp 296 83
= 11 206
imp 298 83
all 299
imp 300 83
imp 297 301
all 302
all 303
all 304
= 206 116
+ 116 8
= 102 307
= 0 21
imp 308 309
imp 306 310
all 311
all 312
all 313
all 314
all 315
= 307 224
= 10 225
imp 318 83
all 319
imp 320 83
v n7
+ 322 0
v n9
+ 324 20
= 323 325
imp 326 83
all 327
imp 328 83
+ 224 0
v n8
+ 331 8
= 330 332
imp 329 333
+ 325 0
= 335 322
imp 336 83
all 337
imp 338 83
imp 339 150
imp 340 83
imp 334 341
imp 342 83
= 0 124
imp 343 344
all 345
imp 321 346
all 347
= 101 20
hyp
= 330 322
imp 351 83
all 352
imp 353 83
imp 354 83
= 323 224
imp 356 83
all 357
imp 358 83
= 247 224
imp 360 83
all 361
imp 362 83
+ 224 101
= 364 225
+ 8 20
= 366 0
+ 225 20
= 368 322
+ 322 116
= 370 224
+ 20 101
= 372 0
imp 373 266
imp 371 374
imp 360 375
imp 369 376
+ 224 8
= 378 331
+ 331 225
= 380 322
+ 8 116
= 382 0
= 225 116
imp 383 384
imp 381 385
imp 351 386
imp 379 387
all 388
= 21 324
= 28 331
+ 324 224
= 392 331
+ 8 225
= 394 0
= 224 225
imp 395 396
imp 393 397
imp 391 398
imp 390 399
all 400
all 401
v n10
= 21 403
= 28 324
+ 403 322
= 406 324
= 322 101
imp 265 408
imp 407 409
imp 405 410
imp 404 411
all 412
all 413
all 414
v n11
= 21 416
= 28 403
+ 416 116
= 419 403
imp 420 267
imp 418 421
imp 417 422
all 423
all 424
all 425
all 426
v n12
= 21 428
+ 428 116
= 430 225
imp 431 267
imp 261 432
imp 429 433
all 434
all 435
all 436
all 437
all 438
spec 276 224 350
spec 439 225 440
spec 427 101 441
spec 415 20 442
spec 402 116 443
spec 389 8 444
spec 377 0 445
mp 317 446 350
mp 282 447 350
mp 365 448 350
mp 367 449 350
intro 450
imp 97 367
= 20 1
imp 163 453
imp 454 83
imp 452 455
imp 456 83
imp 106 94
imp 183 150
imp 459 83
imp 458 460
imp 461 83
imp 462 458
spec 191 0 350
spec 190 8 464
spec 463 20 465
mp 457 466 350
+ 331 0
= 468 322
imp 469 83
all 470
imp 471 83
imp 472 110
imp 360 473
imp 369 474
+ 324 0
= 476 331
imp 477 83
all 478
imp 479 83
imp 480 97
imp 351 481
imp 379 482
all 483
+ 403 0
= 485 324
imp 486 83
all 487
imp 488 83
imp 489 97
imp 391 490
imp 390 491
all 492
all 493
+ 416 0
= 495 116
imp 496 83
all 497
imp 498 83
imp 499 97
imp 180 500
imp 404 501
all 502
all 503
all 504
spec 258 224 350
spec 505 225 506
spec 494 116 507
spec 484 8 508
spec 475 0 509
mp 317 510 350
mp 282 511 350
mp 359 512 350
mp 97 467 513
mp 367 451 514
intro 515
imp 359 365
= 101 1
imp 354 518
imp 519 83
imp 517 520
imp 521 83
imp 472 356
= 323 331
imp 524 83
all 525
imp 526 83
imp 527 150
imp 528 83
imp 523 529
imp 530 83
imp 531 523
imp 391 83
all 533
imp 534 83
= 11 322
imp 535 536
= 468 20
imp 538 83
all 539
imp 540 83
imp 541 150
imp 542 83
imp 537 543
imp 544 83
imp 545 537
all 546
spec 191 225 350
spec 547 224 548
spec 532 101 549
mp 522 550 350
mp 359 551 350
mp 365 516 552
intro 553
imp 363 282
= 330 225
imp 556 83
all 557
imp 558 83
imp 559 150
imp 560 83
imp 555 561
imp 562 83
imp 354 360
imp 359 150
imp 565 83
imp 564 566
imp 567 83
imp 568 564
spec 547 116 548
spec 569 0 570
mp 563 571 350
mp 363 572 350
mp 282 554 573
intro 574
= 247 322
imp 576 83
all 577
imp 578 83
= 330 331
imp 580 83
all 581
imp 582 83
= 468 8
imp 584 83
all 585
imp 586 83
= 330 8
imp 588 83
all 589
imp 590 83
imp 587 591
imp 583 592
= 323 20
imp 594 83
all 595
imp 596 83
= 323 8
imp 598 83
all 599
imp 600 83
imp 97 601
imp 597 602
all 603
spec 114 116 350
spec 604 224 605
spec 593 225 606
mp 579 607 350
mp 359 608 350
mp 363 575 609
intro 610
s 322
+ 612 0
= 613 224
imp 614 83
all 615
imp 616 83
= 323 612
imp 618 83
all 619
imp 620 83
s 331
= 468 622
imp 623 83
all 624
imp 625 83
+ 622 0
= 627 8
imp 628 83
all 629
imp 630 83
imp 631 587
imp 626 632
= 476 20
imp 634 83
all 635
imp 636 83
= 476 8
imp 638 83
all 639
imp 640 83
imp 97 641
imp 637 642
all 643
s 224
spec 114 224 350
spec 644 645 646
spec 633 225 647
spec 91 224 350
mp 621 648 649
imp 601 83
= 10 322
imp 652 83
all 653
imp 654 83
imp 651 655
spec 198 225 350
spec 656 224 657
mp 355 658 350
mp 617 650 659
mp 359 611 660
mp 349 350 661
intro 662
imp 363 83
= 116 0
= 0 101
imp 462 459
spec 280 0 350
spec 279 8 668
spec 667 20 669
mp 457 670 350
= 0 8
refl 0
law 673
subst 672 0 1 350 674
spec 86 8 350
subst 297 1 0 675 676
mp 163 671 677
refl 20
law 679
subst 666 20 1 678 680
subst 665 1 20 681 350
intro 682
imp 568 565
imp 545 542
all 685
spec 280 225 350
spec 686 116 687
spec 684 0 688
mp 563 689 350
+ 645 0
= 691 225
imp 692 83
all 693
imp 694 83
= 330 645
imp 696 83
all 697
imp 698 83
= 613 8
imp 700 83
all 701
imp 702 83
imp 703 601
imp 621 704
imp 97 587
imp 541 706
all 707
s 225
spec 114 225 350
spec 708 709 710
spec 705 116 711
spec 91 225 350
mp 699 712 713
imp 591 83
= 10 224
imp 716 83
all 717
imp 718 83
imp 715 719
spec 198 116 350
spec 720 225 721
mp 664 722 350
mp 695 714 723
mp 559 690 724
mp 150 683 725
mp 349 350 726
intro 727
imp 527 297
imp 360 729
imp 369 730
= 468 324
imp 732 83
all 733
imp 734 83
imp 735 163
imp 351 736
imp 379 737
all 738
= 476 403
imp 740 83
all 741
imp 742 83
imp 743 163
imp 391 744
imp 390 745
all 746
all 747
= 117 416
imp 749 83
all 750
imp 751 83
imp 752 163
imp 180 753
imp 404 754
all 755
all 756
all 757
spec 292 224 350
spec 758 225 759
spec 748 116 760
spec 739 8 761
spec 731 0 762
mp 317 763 350
mp 282 764 350
mp 354 765 350
mp 163 671 766
subst 666 20 1 767 680
subst 665 1 20 768 350
intro 769
mp 282 770 573
mp 349 350 771
intro 772
mp 664 728 773
intro 774
dne 775
intro 776
imp 531 528
spec 686 224 687
spec 778 101 779
mp 522 780 350
mp 354 781 350
mp 518 777 782
mp 349 350 783
intro 784
mp 355 663 785
intro 786
dne 787
mp 349 350 788
= 364 331
= 370 324
= 0 122
imp 326 792
imp 791 793
= 380 403
+ 403 8
= 468 796
+ 225 8
= 0 798
imp 797 799
imp 795 800
all 801
= 325 416
+ 416 8
= 476 804
imp 805 309
imp 803 806
all 807
all 808
= 206 428
+ 428 8
= 102 811
imp 812 309
imp 810 813
all 814
all 815
all 816
spec 315 331 350
spec 817 224 818
spec 809 101 819
spec 802 8 820
spec 794 0 821
mp 790 822 350
mp 333 823 350
intro 824
+ 403 101
= 468 826
imp 827 83
all 828
imp 829 83
imp 830 326
+ 826 0
= 832 331
imp 833 83
all 834
imp 835 83
imp 836 150
imp 837 83
imp 831 838
imp 839 83
imp 840 831
= 28 419
imp 842 83
all 843
imp 844 83
= 11 826
imp 845 846
+ 419 0
= 848 20
imp 849 83
all 850
imp 851 83
imp 852 150
imp 853 83
imp 847 854
imp 855 83
imp 856 847
all 857
spec 191 332 350
spec 858 224 859
spec 841 0 860
mp 343 861 350
= 323 324
imp 863 83
all 864
imp 865 83
= 11 403
imp 867 83
all 868
imp 869 83
imp 846 83
all 871
imp 872 83
imp 870 873
= 11 416
imp 875 83
all 876
imp 877 83
+ 416 20
= 11 879
imp 880 83
all 881
imp 882 83
imp 878 883
all 884
spec 304 331 350
spec 885 8 886
spec 874 224 887
mp 866 888 350
mp 329 862 889
mp 333 825 890
intro 891
gen 892
intro 893
gen 894
mp 348 789 895
intro 896
intro 897
imp 579 317
= 323 225
imp 900 83
all 901
imp 902 83
= 8 1
imp 903 904
imp 905 83
imp 899 906
imp 907 83
imp 583 576
= 468 224
imp 910 83
all 911
imp 912 83
imp 913 150
imp 914 83
imp 909 915
imp 916 83
imp 917 909
imp 405 83
all 919
imp 920 83
= 11 331
imp 921 922
imp 637 150
imp 924 83
imp 923 925
imp 926 83
imp 927 923
all 928
spec 191 224 350
spec 929 116 930
spec 918 8 931
mp 908 932 350
mp 579 933 350
mp 317 898 934
intro 935
intro 936
intro 937
intro 938
intro 939
gen 940
gen 941
gen 942
gen 943
gen 944
gen 945
gen 946
intro 947
+ 206 0
= 949 8
imp 950 83
all 951
imp 952 83
spec 178 0 350
spec 177 21 954
s 206
+ 956 0
= 957 8
imp 958 83
all 959
imp 960 83
imp 961 83
s 228
+ 963 0
= 964 8
imp 965 83
all 966
imp 967 83
imp 968 83
= 11 228
imp 970 83
all 971
imp 972 83
imp 969 973
spec 202 21 350
spec 974 0 975
+ 228 368
+ 977 8
s 978
+ 979 0
= 980 978
imp 981 83
all 982
imp 983 83
+ 206 307
+ 985 0
spec 148 986 350
+ 225 307
+ 988 956
+ 989 0
= 990 978
imp 991 83
all 992
imp 993 83
= 980 989
imp 995 83
all 996
imp 997 83
+ 225 116
+ 999 364
+ 1000 20
s 1001
+ 1002 0
+ 224 368
+ 1004 963
= 1003 1005
imp 1006 83
all 1007
imp 1008 83
+ 1005 0
= 1010 8
imp 1011 83
all 1012
imp 1013 83
= 1003 8
imp 1015 83
all 1016
imp 1017 83
imp 1014 1018
imp 1009 1019
+ 226 370
+ 1021 101
s 1022
+ 1023 0
= 1024 20
imp 1025 83
all 1026
imp 1027 83
= 1024 8
imp 1029 83
all 1030
imp 1031 83
imp 97 1032
imp 1028 1033
all 1034
+ 116 102
s 21
+ 1036 1037
s 986
spec 114 1039 350
spec 1035 1038 1040
spec 1020 986 1041
+ 1039 1
= 1043 1038
spec 996 1 350
+ 979 1
= 1046 0
* 54 8
* 54 20
* 54 101
* 54 116
+ 1051 54
+ 1050 1052
+ 1049 1053
+ 1048 1054
+ 55 1055
= 0 989
= 989 0
* 1 8
+ 1051 1
+ 1050 1060
+ 217 1061
+ 1059 1062
+ 55 1063
* 1 101
* 1 116
+ 1066 54
+ 1065 1067
+ 1049 1068
+ 1048 1069
+ 51 1070
+ 1064 1071
+ 1063 1070
= 1073 1055
+ 54 1
= 1075 54
* 54 225
+ 1077 1
+ 1051 1078
+ 1065 1079
+ 217 1080
* 1 225
+ 1082 54
+ 1066 1083
+ 1050 1084
+ 1049 1085
+ 1081 1086
+ 1077 54
+ 1051 1088
+ 1050 1089
+ 1049 1090
= 1087 1091
+ 55 1081
+ 51 1086
+ 1093 1094
+ 55 1091
= 1095 1096
imp 1092 1097
imp 1076 1098
* 54 224
+ 1100 1
+ 1077 1101
+ 1066 1102
+ 1065 1103
* 1 224
+ 1105 54
+ 1082 1106
+ 1051 1107
+ 1050 1108
+ 1104 1109
= 1110 8
+ 55 1104
+ 51 1109
+ 1112 1113
+ 55 8
= 1114 1115
imp 1111 1116
imp 1076 1117
all 1118
= 1075 20
* 54 322
+ 1121 1
+ 1100 1122
+ 1082 1123
+ 1066 1124
* 1 322
+ 1126 54
+ 1105 1127
+ 1077 1128
+ 1051 1129
+ 1125 1130
= 1131 8
+ 55 1125
+ 51 1130
+ 1133 1134
= 1135 235
imp 1132 1136
imp 1120 1137
all 1138
all 1139
* 54 331
+ 1141 1
+ 1121 1142
+ 1105 1143
+ 1082 1144
+ 1145 101
= 1146 8
+ 55 1145
+ 51 101
+ 1148 1149
= 1150 235
imp 1147 1151
imp 1120 1152
all 1153
all 1154
all 1155
+ 55 116
+ 1157 1149
= 1158 235
imp 229 1159
imp 1120 1160
all 1161
all 1162
all 1163
all 1164
+ 54 225
= 1166 20
+ 1157 233
= 1168 235
imp 229 1169
imp 1167 1170
all 1171
all 1172
all 1173
all 1174
all 1175
spec 244 54 350
spec 1176 1 1177
spec 1165 1063 1178
spec 1156 1070 1179
spec 1140 54 1180
spec 1119 1055 1181
spec 1099 0 1182
spec 3 54 350
mp 1076 1183 1184
+ 1062 1069
= 1186 1054
+ 1 54
= 1188 54
+ 1080 1085
= 1190 1090
+ 51 1080
+ 55 1085
+ 1192 1193
+ 55 1090
= 1194 1195
imp 1191 1196
imp 1189 1197
+ 1103 1108
= 1199 8
+ 51 1103
+ 55 1108
+ 1201 1202
= 1203 1115
imp 1200 1204
imp 1189 1205
all 1206
= 1188 20
+ 1124 1129
= 1209 8
+ 51 1124
+ 55 1129
+ 1211 1212
= 1213 235
imp 1210 1214
imp 1208 1215
all 1216
all 1217
+ 1144 101
= 1219 8
+ 51 1144
+ 55 101
+ 1221 1222
= 1223 235
imp 1220 1224
imp 1208 1225
all 1226
all 1227
all 1228
+ 51 116
+ 1230 1222
= 1231 235
imp 229 1232
imp 1208 1233
all 1234
all 1235
all 1236
all 1237
+ 1 225
= 1239 20
+ 1230 233
= 1241 235
imp 229 1242
imp 1240 1243
all 1244
all 1245
all 1246
all 1247
all 1248
spec 244 1 350
spec 1249 54 1250
spec 1238 1062 1251
spec 1229 1069 1252
spec 1218 54 1253
spec 1207 1054 1254
spec 1198 8 1255
spec 6 54 350
mp 1189 1256 1257
+ 1061 1068
= 1259 1053
+ 1079 1084
= 1261 1089
+ 51 1079
+ 55 1084
+ 1263 1264
+ 55 1089
= 1265 1266
imp 1262 1267
imp 1189 1268
+ 1102 1107
= 1270 8
+ 51 1102
+ 55 1107
+ 1272 1273
= 1274 1115
imp 1271 1275
imp 1189 1276
all 1277
+ 1123 1128
= 1279 8
+ 51 1123
+ 55 1128
+ 1281 1282
= 1283 235
imp 1280 1284
imp 1208 1285
all 1286
all 1287
+ 1143 101
= 1289 8
+ 51 1143
+ 1291 1222
= 1292 235
imp 1290 1293
imp 1208 1294
all 1295
all 1296
all 1297
spec 1238 1061 1251
spec 1298 1068 1299
spec 1288 54 1300
spec 1278 1053 1301
spec 1269 20 1302
mp 1189 1303 1257
+ 1060 1067
= 1305 1052
+ 1078 1083
= 1307 1088
+ 55 1078
+ 51 1083
+ 1309 1310
+ 55 1088
= 1311 1312
imp 1308 1313
imp 1076 1314
+ 1101 1106
= 1316 8
+ 55 1101
+ 51 1106
+ 1318 1319
= 1320 1115
imp 1317 1321
imp 1076 1322
all 1323
+ 1122 1127
= 1325 8
+ 55 1122
+ 51 1127
+ 1327 1328
= 1329 235
imp 1326 1330
imp 1120 1331
all 1332
all 1333
+ 1142 101
= 1335 8
+ 55 1142
+ 1337 1149
= 1338 235
imp 1336 1339
imp 1120 1340
all 1341
all 1342
all 1343
spec 1165 1060 1178
spec 1344 1067 1345
spec 1334 54 1346
spec 1324 1052 1347
spec 1315 101 1348
mp 1076 1349 1184
+ 55 1
+ 51 54
+ 1351 1352
+ 55 54
= 1353 1354
imp 1189 1355
imp 1076 1356
= 1188 8
= 1353 1115
imp 1358 1359
imp 1076 1360
all 1361
= 1353 235
imp 1358 1363
imp 1120 1364
all 1365
all 1366
+ 1 101
= 1368 8
+ 1351 1149
= 1370 235
imp 1369 1371
imp 1120 1372
all 1373
all 1374
all 1375
spec 1165 1 1178
spec 1376 54 1377
spec 1367 54 1378
spec 1362 54 1379
spec 1357 116 1380
mp 1076 1381 1184
mp 1189 1382 1257
mp 1306 1350 1383
mp 1260 1304 1384
mp 1187 1258 1385
mp 1074 1185 1386
= 1037 1071
= 1036 1064
+ 1048 1081
= 988 1390
= 956 0
+ 1390 0
= 989 1393
imp 1392 1394
imp 1391 1395
= 1004 8
= 963 0
= 1005 11
imp 1398 1399
imp 1397 1400
all 1401
+ 322 364
= 1403 8
+ 1403 20
= 1405 11
imp 205 1406
imp 1404 1407
all 1408
all 1409
spec 212 1036 350
spec 1410 1037 1411
spec 1402 1064 1412
spec 1396 1071 1413
= 988 0
+ 1065 1060
+ 217 1416
+ 1059 1417
+ 51 1418
+ 1066 1
+ 1050 1420
+ 217 1421
+ 1059 1422
+ 55 1423
+ 1419 1424
+ 1418 1423
= 1426 1063
+ 1066 1078
+ 1065 1428
+ 217 1429
+ 1082 1
+ 1051 1431
+ 1065 1432
+ 217 1433
+ 1430 1434
= 1435 1081
+ 51 1430
+ 55 1434
+ 1437 1438
= 1439 1093
imp 1436 1440
imp 1189 1441
+ 1082 1101
+ 1066 1443
+ 1065 1444
+ 1105 1
+ 1077 1446
+ 1066 1447
+ 1065 1448
+ 1445 1449
= 1450 8
+ 51 1445
+ 55 1449
+ 1452 1453
= 1454 1115
imp 1451 1455
imp 1189 1456
all 1457
+ 1105 1122
+ 1082 1459
+ 1066 1460
+ 1126 1
+ 1100 1462
+ 1082 1463
+ 1066 1464
+ 1461 1465
= 1466 8
+ 51 1461
+ 55 1465
+ 1468 1469
= 1470 235
imp 1467 1471
imp 1208 1472
all 1473
all 1474
+ 1126 1142
+ 1105 1476
+ 1082 1477
+ 1478 101
= 1479 8
+ 51 1478
+ 1481 1222
= 1482 235
imp 1480 1483
imp 1208 1484
all 1485
all 1486
all 1487
spec 1238 1418 1251
spec 1488 1423 1489
spec 1475 54 1490
spec 1458 1063 1491
spec 1442 0 1492
mp 1189 1493 1257
+ 1417 1422
= 1495 1062
+ 1 1
= 1497 1
+ 1429 1433
= 1499 1080
+ 51 1429
+ 51 1433
+ 1501 1502
= 1503 1192
imp 1500 1504
imp 1498 1505
+ 1444 1448
= 1507 8
+ 51 1444
+ 51 1448
+ 1509 1510
+ 51 8
= 1511 1512
imp 1508 1513
imp 1498 1514
all 1515
= 1497 20
+ 1460 1464
= 1518 8
+ 51 1460
+ 51 1464
+ 1520 1521
= 1522 235
imp 1519 1523
imp 1517 1524
all 1525
all 1526
+ 1477 101
= 1528 8
+ 51 1477
+ 1530 1149
= 1531 235
imp 1529 1532
imp 1517 1533
all 1534
all 1535
all 1536
+ 1230 1149
= 1538 235
imp 229 1539
imp 1517 1540
all 1541
all 1542
all 1543
all 1544
spec 1249 1 1250
spec 1545 1417 1546
spec 1537 1422 1547
spec 1527 1 1548
spec 1516 1062 1549
spec 1506 8 1550
spec 3 1 350
mp 1498 1551 1552
+ 1416 1421
= 1554 1061
+ 1428 1432
= 1556 1079
+ 51 1428
+ 51 1432
+ 1558 1559
= 1560 1263
imp 1557 1561
imp 1498 1562
+ 1443 1447
= 1564 8
+ 51 1443
+ 51 1447
+ 1566 1567
= 1568 1512
imp 1565 1569
imp 1498 1570
all 1571
+ 1459 1463
= 1573 8
+ 51 1459
+ 51 1463
+ 1575 1576
= 1577 235
imp 1574 1578
imp 1517 1579
all 1580
all 1581
+ 1476 101
= 1583 8
+ 51 1476
+ 1585 1149
= 1586 235
imp 1584 1587
imp 1517 1588
all 1589
all 1590
all 1591
spec 1545 1416 1546
spec 1592 1421 1593
spec 1582 1 1594
spec 1572 1061 1595
spec 1563 20 1596
mp 1498 1597 1552
+ 1060 1420
= 1599 1060
+ 1078 1431
= 1601 1078
+ 51 1078
+ 55 1431
+ 1603 1604
= 1605 1309
imp 1602 1606
imp 1189 1607
+ 1101 1446
= 1609 8
+ 51 1101
+ 55 1446
+ 1611 1612
= 1613 1115
imp 1610 1614
imp 1189 1615
all 1616
+ 1122 1462
= 1618 8
+ 51 1122
+ 55 1462
+ 1620 1621
= 1622 235
imp 1619 1623
imp 1208 1624
all 1625
all 1626
+ 51 1142
+ 1628 1222
= 1629 235
imp 1336 1630
imp 1208 1631
all 1632
all 1633
all 1634
spec 1238 1060 1251
spec 1635 1420 1636
spec 1627 54 1637
spec 1617 1060 1638
spec 1608 101 1639
mp 1189 1640 1257
+ 51 1
+ 1351 1642
= 1643 1351
imp 1498 1644
imp 1076 1645
= 1497 8
= 1643 1115
imp 1647 1648
imp 1076 1649
all 1650
= 1643 235
imp 1647 1652
imp 1120 1653
all 1654
all 1655
spec 1376 1 1377
spec 1656 54 1657
spec 1651 1 1658
spec 1646 116 1659
mp 1076 1660 1184
mp 1498 1661 1552
mp 1600 1641 1662
mp 1555 1598 1663
mp 1496 1553 1664
mp 1427 1494 1665
= 102 1424
= 116 1419
+ 1059 1430
= 225 1669
= 307 0
+ 1669 0
= 988 1672
imp 1671 1673
imp 1670 1674
= 224 8
= 368 0
= 1004 11
imp 1677 1678
imp 1676 1679
all 1680
= 322 8
+ 322 20
= 1683 11
imp 205 1684
imp 1682 1685
all 1686
all 1687
spec 212 116 350
spec 1688 102 1689
spec 1681 1419 1690
spec 1675 1424 1691
= 0 1669
= 1669 0
+ 1 116
spec 6 116 350
+ 1 1418
+ 1 1430
= 1698 5
= 1430 0
+ 1 1417
+ 1 1429
= 1702 5
= 1429 0
+ 1 1416
+ 1 1428
= 1706 5
= 1428 0
+ 1 1060
+ 1 1078
= 1710 5
= 1078 0
+ 116 1
add0 116
law 1714
= 1078 2
spec 56 116 350
refl 1060
law 1718
subst 1716 1051 116 1717 1719
subst 1712 1713 116 1715 1720
refl 1709
law 1722
subst 1711 1060 116 1721 1723
+ 0 1078
= 1428 1725
spec 52 101 350
refl 1416
law 1728
subst 1726 1065 1 1727 1729
subst 1708 1709 1695 1724 1730
subst 1708 1695 116 1696 1731
refl 1705
law 1733
subst 1707 1416 116 1732 1734
+ 0 1428
= 1429 1736
spec 52 20 350
refl 1417
law 1739
subst 1737 217 1 1738 1740
subst 1704 1705 1695 1735 1741
subst 1704 1695 116 1696 1742
refl 1701
law 1744
subst 1703 1417 116 1743 1745
+ 0 1429
= 1430 1747
spec 52 8 350
refl 1418
law 1750
subst 1748 1059 1 1749 1751
subst 1700 1701 1695 1746 1752
subst 1700 1695 116 1696 1753
refl 1697
law 1755
subst 1699 1418 116 1754 1756
+ 0 1430
= 1669 1758
spec 52 0 350
refl 1419
law 1761
subst 1759 51 1 1760 1762
subst 1694 1697 1695 1757 1763
subst 1694 1695 116 1696 1764
subst 1693 1419 116 1765 1762
mp 1668 1692 1766
+ 51 1423
+ 1065 1420
+ 217 1769
+ 1059 1770
+ 55 1771
+ 1768 1772
+ 1423 1771
= 1774 1423
+ 1066 1431
+ 1065 1776
+ 217 1777
+ 1434 1778
= 1779 1434
+ 51 1434
+ 55 1778
+ 1781 1782
= 1783 1438
imp 1780 1784
imp 1189 1785
+ 1082 1446
+ 1066 1787
+ 1065 1788
+ 1449 1789
= 1790 8
+ 51 1449
+ 55 1789
+ 1792 1793
= 1794 1115
imp 1791 1795
imp 1189 1796
all 1797
+ 1105 1462
+ 1082 1799
+ 1066 1800
+ 1465 1801
= 1802 8
+ 51 1465
+ 55 1801
+ 1804 1805
= 1806 235
imp 1803 1807
imp 1208 1808
all 1809
all 1810
* 1 331
+ 1812 1
+ 1121 1813
+ 1105 1814
+ 1082 1815
+ 1816 101
= 1817 8
+ 51 1816
+ 1819 1222
= 1820 235
imp 1818 1821
imp 1208 1822
all 1823
all 1824
all 1825
spec 1238 1423 1251
spec 1826 1771 1827
spec 1811 54 1828
spec 1798 1423 1829
spec 1786 0 1830
mp 1189 1831 1257
+ 1422 1770
= 1833 1422
+ 1433 1777
= 1835 1433
+ 51 1777
+ 1502 1837
= 1838 1502
imp 1836 1839
imp 1498 1840
+ 1448 1788
= 1842 8
+ 51 1788
+ 1510 1844
= 1845 1512
imp 1843 1846
imp 1498 1847
all 1848
+ 1464 1800
= 1850 8
+ 51 1800
+ 1521 1852
= 1853 235
imp 1851 1854
imp 1517 1855
all 1856
all 1857
+ 1815 101
= 1859 8
+ 51 1815
+ 1861 1149
= 1862 235
imp 1860 1863
imp 1517 1864
all 1865
all 1866
all 1867
spec 1545 1422 1546
spec 1868 1770 1869
spec 1858 1 1870
spec 1849 1422 1871
spec 1841 8 1872
mp 1498 1873 1552
+ 1421 1769
= 1875 1421
+ 1432 1776
= 1877 1432
+ 51 1776
+ 1559 1879
= 1880 1559
imp 1878 1881
imp 1498 1882
+ 1447 1787
= 1884 8
+ 51 1787
+ 1567 1886
= 1887 1512
imp 1885 1888
imp 1498 1889
all 1890
+ 1463 1799
= 1892 8
+ 51 1799
+ 1576 1894
= 1895 235
imp 1893 1896
imp 1517 1897
all 1898
all 1899
+ 1814 101
= 1901 8
+ 51 1814
+ 1903 1149
= 1904 235
imp 1902 1905
imp 1517 1906
all 1907
all 1908
all 1909
spec 1545 1421 1546
spec 1910 1769 1911
spec 1900 1 1912
spec 1891 1421 1913
spec 1883 20 1914
mp 1498 1915 1552
+ 1420 1420
= 1917 1420
+ 1431 1431
= 1919 1431
+ 51 1431
+ 1604 1921
= 1922 1604
imp 1920 1923
imp 1076 1924
+ 1446 1446
= 1926 8
+ 51 1446
+ 1612 1928
= 1929 1115
imp 1927 1930
imp 1076 1931
all 1932
+ 1462 1462
= 1934 8
+ 51 1462
+ 1621 1936
= 1937 235
imp 1935 1938
imp 1120 1939
all 1940
all 1941
+ 1813 101
= 1943 8
+ 55 1813
+ 1945 1149
= 1946 235
imp 1944 1947
imp 1120 1948
all 1949
all 1950
all 1951
spec 1165 1420 1178
spec 1952 1420 1953
spec 1942 54 1954
spec 1933 1420 1955
spec 1925 101 1956
mp 1076 1957 1184
+ 1642 1642
= 1959 1642
imp 1498 1960
imp 1498 1961
= 1959 1512
imp 1647 1963
imp 1498 1964
all 1965
= 1959 235
imp 1647 1967
imp 1517 1968
all 1969
all 1970
+ 1642 1149
= 1972 235
imp 1369 1973
imp 1517 1974
all 1975
all 1976
all 1977
spec 1545 1 1546
spec 1978 1 1979
spec 1971 1 1980
spec 1966 1 1981
spec 1962 116 1982
mp 1498 1983 1552
mp 1498 1984 1552
mp 1918 1958 1985
mp 1876 1916 1986
mp 1834 1874 1987
mp 1775 1832 1988
= 0 1772
= 101 1768
+ 1059 1434
= 116 1992
+ 1992 0
= 307 1994
imp 93 1995
imp 1993 1996
= 225 8
= 368 11
imp 205 1999
imp 1998 2000
all 2001
+ 224 20
= 2003 11
imp 205 2004
imp 1676 2005
all 2006
all 2007
spec 212 101 350
spec 2008 0 2009
spec 2002 1768 2010
spec 1997 1772 2011
= 0 1992
= 1992 0
spec 6 101 350
+ 1 1423
+ 1 1434
= 2017 5
= 1434 0
+ 1 1422
+ 1 1433
= 2021 5
= 1433 0
+ 1 1421
+ 1 1432
= 2025 5
= 1432 0
+ 101 1
add0 101
law 2029
+ 101 1420
+ 116 1431
= 2032 117
= 1431 0
add0 1
law 2035
= 1431 2
spec 52 116 350
refl 1420
law 2039
subst 2037 1066 1 2038 2040
subst 2034 1497 1 2036 2041
refl 2031
law 2043
subst 2033 1420 1 2042 2044
+ 0 1431
= 1432 2046
spec 56 101 350
refl 1421
law 2049
subst 2047 1050 101 2048 2050
subst 2027 2031 2028 2045 2051
subst 2027 2028 101 2030 2052
refl 2024
law 2054
subst 2026 1421 101 2053 2055
+ 0 1432
= 1433 2057
refl 1422
law 2059
subst 2058 217 1 1738 2060
subst 2023 2024 1368 2056 2061
subst 2023 1368 101 2015 2062
refl 2020
law 2064
subst 2022 1422 101 2063 2065
+ 0 1433
= 1434 2067
refl 1423
law 2069
subst 2068 1059 1 1749 2070
subst 2019 2020 1368 2066 2071
subst 2019 1368 101 2015 2072
refl 2016
law 2074
subst 2018 1423 101 2073 2075
+ 0 1434
= 1992 2077
refl 1768
law 2079
subst 2078 51 1 1760 2080
subst 2014 2016 1368 2076 2081
subst 2014 1368 101 2015 2082
subst 2013 1768 101 2083 2080
mp 1991 2012 2084
+ 1048 1778
= 0 2086
= 2086 0
add0 0
law 2089
+ 0 1771
+ 8 1778
= 2092 11
= 1778 0
+ 1 1770
+ 1 1777
= 2096 5
= 1777 0
+ 1 1769
+ 1 1776
= 2100 5
= 1776 0
+ 1 1420
+ 1 1431
= 2104 5
refl 2103
law 2106
subst 2105 1420 1 2042 2107
= 1776 2046
refl 1769
law 2110
subst 2109 1065 1 1727 2111
subst 2102 2103 1497 2108 2112
subst 2102 1497 1 2036 2113
refl 2099
law 2115
subst 2101 1769 1 2114 2116
+ 0 1776
= 1777 2118
refl 1770
law 2120
subst 2119 217 1 1738 2121
subst 2098 2099 1497 2117 2122
subst 2098 1497 1 2036 2123
refl 2095
law 2125
subst 2097 1770 1 2124 2126
+ 0 1777
= 1778 2128
refl 1771
law 2130
subst 2129 1059 1 1749 2131
subst 2094 2095 1497 2127 2132
subst 2094 1497 1 2036 2133
refl 2091
law 2135
subst 2093 1771 1 2134 2136
+ 0 1778
= 2086 2138
spec 56 0 350
refl 1772
law 2141
subst 2139 55 0 2140 2142
subst 2088 2091 2 2137 2143
subst 2088 2 0 2090 2144
subst 2087 1772 0 2145 2142
mp 1990 2085 2146
subst 1671 1773 1424 1989 2147
mp 1667 1767 2148
subst 1415 1425 1064 1666 2149
mp 1389 1414 2150
+ 54 21
+ 54 206
= 2153 0
+ 217 1068
+ 1059 2155
+ 51 2156
+ 1049 1769
+ 1048 2158
+ 51 2159
+ 2157 2160
+ 2156 2159
= 2162 1070
+ 1065 1084
+ 217 2164
+ 1050 1776
+ 1049 2166
+ 2165 2167
= 2168 1086
+ 51 2165
+ 51 2167
+ 2170 2171
= 2172 1094
imp 2169 2173
imp 1498 2174
+ 1066 1107
+ 1065 2176
+ 1051 1787
+ 1050 2178
+ 2177 2179
= 2180 8
+ 51 2177
+ 51 2179
+ 2182 2183
= 2184 1512
imp 2181 2185
imp 1498 2186
all 2187
+ 1082 1128
+ 1066 2189
+ 1077 1799
+ 1051 2191
+ 2190 2192
= 2193 8
+ 51 2190
+ 51 2192
+ 2195 2196
= 2197 235
imp 2194 2198
imp 1517 2199
all 2200
all 2201
+ 1812 54
+ 1126 2203
+ 1105 2204
+ 1082 2205
+ 2206 101
= 2207 8
+ 51 2206
+ 2209 1149
= 2210 235
imp 2208 2211
imp 1517 2212
all 2213
all 2214
all 2215
spec 1545 2156 1546
spec 2216 2159 2217
spec 2202 1 2218
spec 2188 1070 2219
spec 2175 0 2220
mp 1498 2221 1552
+ 2155 2158
= 2223 1069
+ 2164 2166
= 2225 1085
+ 51 2164
+ 55 2166
+ 2227 2228
= 2229 1193
imp 2226 2230
imp 1189 2231
+ 2176 2178
= 2233 8
+ 51 2176
+ 55 2178
+ 2235 2236
= 2237 1115
imp 2234 2238
imp 1189 2239
all 2240
+ 2189 2191
= 2242 8
+ 51 2189
+ 55 2191
+ 2244 2245
= 2246 235
imp 2243 2247
imp 1208 2248
all 2249
all 2250
+ 2205 101
= 2252 8
+ 51 2205
+ 2254 1222
= 2255 235
imp 2253 2256
imp 1208 2257
all 2258
all 2259
all 2260
spec 1238 2155 1251
spec 2261 2158 2262
spec 2251 54 2263
spec 2241 1069 2264
spec 2232 8 2265
mp 1189 2266 1257
+ 1068 1769
= 2268 1068
+ 1084 1776
= 2270 1084
+ 51 1084
+ 55 1776
+ 2272 2273
= 2274 1264
imp 2271 2275
imp 1189 2276
+ 1107 1787
= 2278 8
+ 51 1107
+ 55 1787
+ 2280 2281
= 2282 1115
imp 2279 2283
imp 1189 2284
all 2285
+ 1128 1799
= 2287 8
+ 51 1128
+ 55 1799
+ 2289 2290
= 2291 235
imp 2288 2292
imp 1208 2293
all 2294
all 2295
+ 2204 101
= 2297 8
+ 51 2204
+ 2299 1222
= 2300 235
imp 2298 2301
imp 1208 2302
all 2303
all 2304
all 2305
spec 1238 1068 1251
spec 2306 1769 2307
spec 2296 54 2308
spec 2286 1068 2309
spec 2277 20 2310
mp 1189 2311 1257
+ 1067 1420
= 2313 1067
+ 1083 1431
= 2315 1083
+ 1310 1921
= 2317 1310
imp 2316 2318
imp 1498 2319
+ 1106 1446
= 2321 8
+ 1319 1928
= 2323 1512
imp 2322 2324
imp 1498 2325
all 2326
+ 1127 1462
= 2328 8
+ 1328 1936
= 2330 235
imp 2329 2331
imp 1517 2332
all 2333
all 2334
+ 2203 101
= 2336 8
+ 51 2203
+ 2338 1149
= 2339 235
imp 2337 2340
imp 1517 2341
all 2342
all 2343
all 2344
spec 1545 1067 1546
spec 2345 1420 2346
spec 2335 1 2347
spec 2327 1067 2348
spec 2320 101 2349
mp 1498 2350 1552
+ 1352 1642
= 2352 1352
imp 1076 2353
imp 1498 2354
= 1075 8
= 2352 1512
imp 2356 2357
imp 1498 2358
all 2359
= 2352 235
imp 2356 2361
imp 1517 2362
all 2363
all 2364
+ 54 101
= 2366 8
+ 1352 1149
= 2368 235
imp 2367 2369
imp 1517 2370
all 2371
all 2372
all 2373
spec 1545 54 1546
spec 2374 1 2375
spec 2365 1 2376
spec 2360 54 2377
spec 2355 116 2378
mp 1498 2379 1552
mp 1076 2380 1184
mp 2314 2351 2381
mp 2269 2312 2382
mp 2224 2267 2383
mp 2163 2222 2384
= 21 2160
= 54 2157
+ 1059 2165
= 54 2388
= 206 0
+ 2388 0
= 2153 2391
imp 2390 2392
imp 2389 2393
= 54 8
= 228 0
+ 54 228
= 2397 11
imp 2396 2398
imp 2395 2399
all 2400
+ 54 20
= 2402 11
imp 205 2403
imp 2395 2404
all 2405
all 2406
spec 212 54 350
spec 2407 21 2408
spec 2401 2157 2409
spec 2394 2160 2410
= 54 2156
= 54 0
+ 1059 0
= 54 2414
imp 2413 2415
spec 222 0 350
spec 221 54 2417
spec 2416 2156 2418
= 54 2155
= 54 218
imp 2413 2421
+ 1065 0
= 8 2423
imp 93 2424
all 2425
spec 222 8 350
spec 2426 54 2427
spec 2422 2155 2428
= 54 1068
= 54 2423
imp 2413 2431
+ 1066 0
= 8 2433
imp 93 2434
all 2435
spec 222 20 350
spec 2436 54 2437
spec 2432 1068 2438
= 54 1067
= 54 2433
imp 2413 2441
+ 1082 0
= 8 2443
imp 93 2444
all 2445
spec 222 101 350
spec 2446 54 2447
spec 2442 1067 2448
= 54 54
= 54 2443
imp 2413 2451
+ 1105 0
= 8 2453
imp 93 2454
all 2455
spec 222 116 350
spec 2456 54 2457
spec 2452 54 2458
refl 54
law 2460
mp 2450 2459 2461
mp 2440 2449 2462
mp 2430 2439 2463
mp 2420 2429 2464
mp 2412 2419 2465
mp 2387 2411 2466
+ 1059 2158
+ 51 2468
+ 1048 1770
+ 51 2470
+ 2469 2471
+ 2468 2470
= 2473 2159
+ 217 2166
+ 1049 1777
+ 2475 2476
= 2477 2167
+ 51 2475
+ 51 2476
+ 2479 2480
= 2481 2171
imp 2478 2482
imp 1498 2483
+ 1065 2178
+ 1050 1788
+ 2485 2486
= 2487 8
+ 51 2485
+ 51 2486
+ 2489 2490
= 2491 1512
imp 2488 2492
imp 1498 2493
all 2494
+ 1066 2191
+ 1051 1800
+ 2496 2497
= 2498 8
+ 51 2496
+ 51 2497
+ 2500 2501
= 2502 235
imp 2499 2503
imp 1517 2504
all 2505
all 2506
+ 1126 1813
+ 1100 2508
+ 1082 2509
+ 2510 101
= 2511 8
+ 51 2510
+ 2513 1149
= 2514 235
imp 2512 2515
imp 1517 2516
all 2517
all 2518
all 2519
spec 1545 2468 1546
spec 2520 2470 2521
spec 2507 1 2522
spec 2495 2159 2523
spec 2484 0 2524
mp 1498 2525 1552
+ 2158 1770
= 2527 2158
+ 2166 1777
= 2529 2166
+ 51 2166
+ 55 1777
+ 2531 2532
= 2533 2228
imp 2530 2534
imp 1189 2535
+ 2178 1788
= 2537 8
+ 51 2178
+ 55 1788
+ 2539 2540
= 2541 1115
imp 2538 2542
imp 1189 2543
all 2544
+ 2191 1800
= 2546 8
+ 51 2191
+ 55 1800
+ 2548 2549
= 2550 235
imp 2547 2551
imp 1208 2552
all 2553
all 2554
+ 2509 101
= 2556 8
+ 51 2509
+ 2558 1222
= 2559 235
imp 2557 2560
imp 1208 2561
all 2562
all 2563
all 2564
spec 1238 2158 1251
spec 2565 1770 2566
spec 2555 54 2567
spec 2545 2158 2568
spec 2536 8 2569
mp 1189 2570 1257
+ 1769 1769
= 2572 1769
+ 1776 1776
= 2574 1776
+ 2273 1879
= 2576 2273
imp 2575 2577
imp 1076 2578
+ 1787 1787
= 2580 8
+ 2281 1886
= 2582 1115
imp 2581 2583
imp 1076 2584
all 2585
+ 1799 1799
= 2587 8
+ 2290 1894
= 2589 235
imp 2588 2590
imp 1120 2591
all 2592
all 2593
+ 2508 101
= 2595 8
+ 55 2508
+ 2597 1149
= 2598 235
imp 2596 2599
imp 1120 2600
all 2601
all 2602
all 2603
spec 1165 1769 1178
spec 2604 1769 2605
spec 2594 54 2606
spec 2586 1769 2607
spec 2579 20 2608
mp 1076 2609 1184
+ 1921 1921
= 2611 1921
imp 1920 2612
imp 1498 2613
+ 1928 1928
= 2615 1512
imp 1927 2616
imp 1498 2617
all 2618
+ 1936 1936
= 2620 235
imp 1935 2621
imp 1517 2622
all 2623
all 2624
+ 51 1813
+ 2626 1149
= 2627 235
imp 1944 2628
imp 1517 2629
all 2630
all 2631
all 2632
spec 1545 1420 1546
spec 2633 1420 2634
spec 2625 1 2635
spec 2619 1420 2636
spec 2614 101 2637
mp 1498 2638 1552
mp 1918 2639 1985
mp 2573 2610 2640
mp 2528 2571 2641
mp 2474 2526 2642
= 8 2471
= 20 2469
+ 1059 2475
= 101 2646
+ 2646 0
= 206 2648
imp 205 2649
imp 2647 2650
= 116 8
= 101 0
= 228 11
imp 2653 2654
imp 2652 2655
all 2656
all 2002
spec 212 20 350
spec 2658 8 2659
spec 2657 2469 2660
spec 2651 2471 2661
= 0 2646
= 2646 0
+ 1 20
spec 6 20 350
+ 1 2468
+ 1 2475
= 2668 5
= 2475 0
+ 1 2158
+ 1 2166
= 2672 5
= 2166 0
+ 20 1
add0 20
law 2676
+ 20 1769
+ 101 1776
= 2679 102
refl 2678
law 2681
subst 2680 1769 1 2114 2682
= 2166 2118
spec 56 20 350
refl 2158
law 2686
subst 2684 1049 20 2685 2687
subst 2674 2678 2675 2683 2688
subst 2674 2675 20 2677 2689
refl 2671
law 2691
subst 2673 2158 20 2690 2692
+ 0 2166
= 2475 2694
refl 2468
law 2696
subst 2695 1059 1 1749 2697
subst 2670 2671 2665 2693 2698
subst 2670 2665 20 2666 2699
refl 2667
law 2701
subst 2669 2468 20 2700 2702
+ 0 2475
= 2646 2704
refl 2469
law 2706
subst 2705 51 1 1760 2707
subst 2664 2667 2665 2703 2708
subst 2664 2665 20 2666 2709
subst 2663 2469 20 2710 2707
mp 2645 2662 2711
+ 1059 2476
= 0 2713
= 2713 0
+ 1 8
spec 6 8 350
+ 1 2470
+ 1 2476
= 2719 5
= 2476 0
+ 8 1
add0 8
law 2723
+ 8 1770
+ 20 1777
= 2726 28
refl 2725
law 2728
subst 2727 1770 1 2124 2729
= 2476 2128
spec 56 8 350
refl 2470
law 2733
subst 2731 1048 8 2732 2734
subst 2721 2725 2722 2730 2735
subst 2721 2722 8 2724 2736
refl 2718
law 2738
subst 2720 2470 8 2737 2739
+ 0 2476
= 2713 2741
refl 2471
law 2743
subst 2742 51 1 1760 2744
subst 2715 2718 2716 2740 2745
subst 2715 2716 8 2717 2746
subst 2714 2471 8 2747 2744
mp 2644 2712 2748
subst 2390 2472 2160 2643 2749
mp 2386 2467 2750
subst 2154 2161 1071 2385 2751
spec 215 21 350
subst 1392 2152 1071 2752 2753
mp 1388 2151 2754
subst 1058 1072 1056 1387 2755
refl 1038
law 2757
subst 1057 1038 1056 2756 2758
+ 51 1771
+ 1056 2760
+ 1055 1771
= 2762 1055
+ 1091 1778
= 2764 1091
+ 51 1778
+ 1096 2766
= 2767 1096
imp 2765 2768
imp 1076 2769
+ 1100 54
+ 1077 2771
+ 1051 2772
+ 1050 2773
+ 2774 1789
= 2775 8
+ 55 2774
+ 51 1789
+ 2777 2778
= 2779 1115
imp 2776 2780
imp 1076 2781
all 2782
+ 1121 54
+ 1100 2784
+ 1077 2785
+ 1051 2786
+ 2787 1801
= 2788 8
+ 55 2787
+ 51 1801
+ 2790 2791
= 2792 235
imp 2789 2793
imp 1120 2794
all 2795
all 2796
+ 1141 54
+ 1121 2798
+ 1100 2799
+ 1077 2800
+ 2801 101
= 2802 8
+ 55 2801
+ 2804 1149
= 2805 235
imp 2803 2806
imp 1120 2807
all 2808
all 2809
all 2810
spec 1165 1055 1178
spec 2811 1771 2812
spec 2797 54 2813
spec 2783 1055 2814
spec 2770 0 2815
mp 1076 2816 1184
+ 1054 1770
= 2818 1054
+ 1090 1777
= 2820 1090
+ 1195 1837
= 2822 1195
imp 2821 2823
imp 1076 2824
+ 2773 1788
= 2826 8
+ 55 2773
+ 2828 1844
= 2829 1115
imp 2827 2830
imp 1076 2831
all 2832
+ 2786 1800
= 2834 8
+ 55 2786
+ 2836 1852
= 2837 235
imp 2835 2838
imp 1120 2839
all 2840
all 2841
+ 2800 101
= 2843 8
+ 55 2800
+ 2845 1149
= 2846 235
imp 2844 2847
imp 1120 2848
all 2849
all 2850
all 2851
spec 1165 1054 1178
spec 2852 1770 2853
spec 2842 54 2854
spec 2833 1054 2855
spec 2825 8 2856
mp 1076 2857 1184
+ 1053 1769
= 2859 1053
+ 1089 1776
= 2861 1089
+ 1266 1879
= 2863 1266
imp 2862 2864
imp 1076 2865
+ 2772 1787
= 2867 8
+ 55 2772
+ 2869 1886
= 2870 1115
imp 2868 2871
imp 1076 2872
all 2873
+ 2785 1799
= 2875 8
+ 55 2785
+ 2877 1894
= 2878 235
imp 2876 2879
imp 1120 2880
all 2881
all 2882
+ 2799 101
= 2884 8
+ 55 2799
+ 2886 1149
= 2887 235
imp 2885 2888
imp 1120 2889
all 2890
all 2891
all 2892
spec 1165 1053 1178
spec 2893 1769 2894
spec 2883 54 2895
spec 2874 1053 2896
spec 2866 20 2897
mp 1076 2898 1184
+ 1052 1420
= 2900 1052
+ 1088 1431
= 2902 1088
+ 1312 1921
= 2904 1312
imp 2903 2905
imp 1076 2906
+ 2771 1446
= 2908 8
+ 55 2771
+ 2910 1928
= 2911 1115
imp 2909 2912
imp 1076 2913
all 2914
+ 2784 1462
= 2916 8
+ 55 2784
+ 2918 1936
= 2919 235
imp 2917 2920
imp 1120 2921
all 2922
all 2923
+ 2798 101
= 2925 8
+ 55 2798
+ 2927 1149
= 2928 235
imp 2926 2929
imp 1120 2930
all 2931
all 2932
all 2933
spec 1165 1052 1178
spec 2934 1420 2935
spec 2924 54 2936
spec 2915 1052 2937
spec 2907 101 2938
mp 1076 2939 1184
+ 1354 1642
= 2941 1354
imp 1076 2942
imp 1076 2943
= 2941 1115
imp 2356 2945
imp 1076 2946
all 2947
= 2941 235
imp 2356 2949
imp 1120 2950
all 2951
all 2952
+ 1354 1149
= 2954 235
imp 2367 2955
imp 1120 2956
all 2957
all 2958
all 2959
spec 1165 54 1178
spec 2960 1 2961
spec 2953 54 2962
spec 2948 54 2963
spec 2944 116 2964
mp 1076 2965 1184
mp 1076 2966 1184
mp 2901 2940 2967
mp 2860 2899 2968
mp 2819 2858 2969
mp 2763 2817 2970
= 1 2760
= 1039 1056
+ 1048 1091
= 979 2974
= 1 0
+ 2974 0
= 1046 2977
imp 2976 2978
imp 2975 2979
= 1002 8
+ 1002 1
= 2982 11
imp 2976 2983
imp 2981 2984
all 2985
= 1023 8
+ 1023 20
= 2988 11
imp 205 2989
imp 2987 2990
all 2991
all 2992
spec 212 1039 350
spec 2993 1 2994
spec 2986 1056 2995
spec 2980 2760 2996
= 979 0
+ 54 986
+ 54 978
= 3000 0
+ 1049 1061
+ 1048 3002
+ 55 3003
+ 2157 3004
+ 2156 3003
= 3006 1055
+ 1050 1079
+ 1049 3008
+ 2165 3009
= 3010 1091
+ 55 3009
+ 2170 3012
= 3013 1096
imp 3011 3014
imp 1189 3015
+ 1051 1102
+ 1050 3017
+ 2177 3018
= 3019 8
+ 55 3018
+ 2182 3021
= 3022 1115
imp 3020 3023
imp 1189 3024
all 3025
+ 1077 1123
+ 1051 3027
+ 2190 3028
= 3029 8
+ 55 3028
+ 2195 3031
= 3032 235
imp 3030 3033
imp 1208 3034
all 3035
all 3036
+ 2209 1222
= 3038 235
imp 2208 3039
imp 1208 3040
all 3041
all 3042
all 3043
spec 1238 2156 1251
spec 3044 3003 3045
spec 3037 54 3046
spec 3026 1055 3047
spec 3016 0 3048
mp 1189 3049 1257
+ 2155 3002
= 3051 1054
+ 2164 3008
= 3053 1090
+ 55 3008
+ 2227 3055
= 3056 1195
imp 3054 3057
imp 1189 3058
+ 2176 3017
= 3060 8
+ 55 3017
+ 2235 3062
= 3063 1115
imp 3061 3064
imp 1189 3065
all 3066
+ 2189 3027
= 3068 8
+ 55 3027
+ 2244 3070
= 3071 235
imp 3069 3072
imp 1208 3073
all 3074
all 3075
spec 2261 3002 2262
spec 3076 54 3077
spec 3067 1054 3078
spec 3059 8 3079
mp 1189 3080 1257
+ 1068 1061
= 3082 1053
+ 1084 1079
= 3084 1089
+ 55 1079
+ 2272 3086
= 3087 1266
imp 3085 3088
imp 1189 3089
+ 1107 1102
= 3091 8
+ 55 1102
+ 2280 3093
= 3094 1115
imp 3092 3095
imp 1189 3096
all 3097
+ 1128 1123
= 3099 8
+ 55 1123
+ 2289 3101
= 3102 235
imp 3100 3103
imp 1208 3104
all 3105
all 3106
spec 2306 1061 2307
spec 3107 54 3108
spec 3098 1053 3109
spec 3090 20 3110
mp 1189 3111 1257
+ 1067 1060
= 3113 1052
+ 1083 1078
= 3115 1088
+ 1310 1309
= 3117 1312
imp 3116 3118
imp 1189 3119
+ 1106 1101
= 3121 8
+ 1319 1318
= 3123 1115
imp 3122 3124
imp 1189 3125
all 3126
+ 1127 1122
= 3128 8
+ 1328 1327
= 3130 235
imp 3129 3131
imp 1208 3132
all 3133
all 3134
+ 2338 1222
= 3136 235
imp 2337 3137
imp 1208 3138
all 3139
all 3140
all 3141
spec 1238 1067 1251
spec 3142 1060 3143
spec 3135 54 3144
spec 3127 1052 3145
spec 3120 101 3146
mp 1189 3147 1257
+ 1352 1351
= 3149 1354
imp 1076 3150
imp 1189 3151
= 3149 1115
imp 2356 3153
imp 1189 3154
all 3155
= 3149 235
imp 2356 3157
imp 1208 3158
all 3159
all 3160
+ 1352 1222
= 3162 235
imp 2367 3163
imp 1208 3164
all 3165
all 3166
all 3167
spec 1238 54 1251
spec 3168 1 3169
spec 3161 54 3170
spec 3156 54 3171
spec 3152 116 3172
mp 1189 3173 1257
mp 1076 3174 1184
mp 3114 3148 3175
mp 3083 3112 3176
mp 3052 3081 3177
mp 3007 3050 3178
= 986 3004
= 978 0
= 3000 2391
imp 3181 3182
imp 2389 3183
= 1001 0
+ 54 1001
= 3186 11
imp 3185 3187
imp 2395 3188
all 3189
spec 2407 986 2408
spec 3190 2157 3191
spec 3184 3004 3192
mp 2387 3193 2466
+ 51 3003
+ 3195 1772
+ 3003 1771
= 3197 3003
+ 3009 1778
= 3199 3009
+ 51 3009
+ 3201 1782
= 3202 3012
imp 3200 3203
imp 1189 3204
+ 3018 1789
= 3206 8
+ 51 3018
+ 3208 1793
= 3209 1115
imp 3207 3210
imp 1189 3211
all 3212
+ 3028 1801
= 3214 8
+ 51 3028
+ 3216 1805
= 3217 235
imp 3215 3218
imp 1208 3219
all 3220
all 3221
+ 1100 1143
+ 1077 3223
+ 3224 101
= 3225 8
+ 51 3224
+ 3227 1222
= 3228 235
imp 3226 3229
imp 1208 3230
all 3231
all 3232
all 3233
spec 1238 3003 1251
spec 3234 1771 3235
spec 3222 54 3236
spec 3213 3003 3237
spec 3205 0 3238
mp 1189 3239 1257
+ 3002 1770
= 3241 3002
+ 3008 1777
= 3243 3008
+ 3055 1837
= 3245 3055
imp 3244 3246
imp 1076 3247
+ 3017 1788
= 3249 8
+ 3062 1844
= 3251 1115
imp 3250 3252
imp 1076 3253
all 3254
+ 3027 1800
= 3256 8
+ 3070 1852
= 3258 235
imp 3257 3259
imp 1120 3260
all 3261
all 3262
+ 3223 101
= 3264 8
+ 55 3223
+ 3266 1149
= 3267 235
imp 3265 3268
imp 1120 3269
all 3270
all 3271
all 3272
spec 1165 3002 1178
spec 3273 1770 3274
spec 3263 54 3275
spec 3255 3002 3276
spec 3248 8 3277
mp 1076 3278 1184
+ 1061 1769
= 3280 1061
+ 1079 1776
= 3282 1079
+ 3086 1879
= 3284 3086
imp 3283 3285
imp 1076 3286
+ 1102 1787
= 3288 8
+ 3093 1886
= 3290 1115
imp 3289 3291
imp 1076 3292
all 3293
+ 1123 1799
= 3295 8
+ 3101 1894
= 3297 235
imp 3296 3298
imp 1120 3299
all 3300
all 3301
+ 55 1143
+ 3303 1149
= 3304 235
imp 1290 3305
imp 1120 3306
all 3307
all 3308
all 3309
spec 1165 1061 1178
spec 3310 1769 3311
spec 3302 54 3312
spec 3294 1061 3313
spec 3287 20 3314
mp 1076 3315 1184
+ 1309 1921
= 3317 1309
imp 1602 3318
imp 1076 3319
+ 1318 1928
= 3321 1115
imp 1610 3322
imp 1076 3323
all 3324
+ 1327 1936
= 3326 235
imp 1619 3327
imp 1120 3328
all 3329
all 3330
spec 1344 1420 1345
spec 3331 54 3332
spec 3325 1060 3333
spec 3320 101 3334
mp 1076 3335 1184
mp 1600 3336 1662
mp 3281 3316 3337
mp 3242 3279 3338
mp 3198 3240 3339
= 985 3195
+ 1059 3009
= 977 3342
+ 3342 0
= 978 3344
imp 93 3345
imp 3343 3346
= 1000 8
= 1001 11
imp 205 3349
imp 3348 3350
all 3351
= 1021 8
+ 1021 20
= 3354 11
imp 205 3355
imp 3353 3356
all 3357
all 3358
spec 212 985 350
spec 3359 0 3360
spec 3352 3195 3361
spec 3347 1772 3362
= 977 0
+ 1049 1421
+ 1059 3365
+ 51 3366
+ 1048 1417
+ 51 3368
+ 3367 3369
+ 3366 3368
= 3371 3003
+ 1050 1432
+ 217 3373
+ 1049 1429
+ 3374 3375
= 3376 3009
+ 51 3374
+ 51 3375
+ 3378 3379
= 3380 3201
imp 3377 3381
imp 1498 3382
+ 1051 1447
+ 1065 3384
+ 1050 1444
+ 3385 3386
= 3387 8
+ 51 3385
+ 51 3386
+ 3389 3390
= 3391 1512
imp 3388 3392
imp 1498 3393
all 3394
+ 1077 1463
+ 1066 3396
+ 1051 1460
+ 3397 3398
= 3399 8
+ 51 3397
+ 51 3398
+ 3401 3402
= 3403 235
imp 3400 3404
imp 1517 3405
all 3406
all 3407
+ 1100 1814
+ 1082 3409
+ 3410 101
= 3411 8
+ 51 3410
+ 3413 1149
= 3414 235
imp 3412 3415
imp 1517 3416
all 3417
all 3418
all 3419
spec 1545 3366 1546
spec 3420 3368 3421
spec 3408 1 3422
spec 3395 3003 3423
spec 3383 0 3424
mp 1498 3425 1552
+ 3365 1417
= 3427 3002
+ 3373 1429
= 3429 3008
+ 51 3373
+ 55 1429
+ 3431 3432
= 3433 3055
imp 3430 3434
imp 1189 3435
+ 3384 1444
= 3437 8
+ 51 3384
+ 55 1444
+ 3439 3440
= 3441 1115
imp 3438 3442
imp 1189 3443
all 3444
+ 3396 1460
= 3446 8
+ 51 3396
+ 55 1460
+ 3448 3449
= 3450 235
imp 3447 3451
imp 1208 3452
all 3453
all 3454
+ 3409 101
= 3456 8
+ 51 3409
+ 3458 1222
= 3459 235
imp 3457 3460
imp 1208 3461
all 3462
all 3463
all 3464
spec 1238 3365 1251
spec 3465 1417 3466
spec 3455 54 3467
spec 3445 3002 3468
spec 3436 8 3469
mp 1189 3470 1257
+ 1421 1416
= 3472 1061
+ 1432 1428
= 3474 1079
+ 55 1432
+ 3476 1558
= 3477 3086
imp 3475 3478
imp 1076 3479
+ 1447 1443
= 3481 8
+ 55 1447
+ 3483 1566
= 3484 1115
imp 3482 3485
imp 1076 3486
all 3487
+ 1463 1459
= 3489 8
+ 55 1463
+ 3491 1575
= 3492 235
imp 3490 3493
imp 1120 3494
all 3495
all 3496
+ 55 1814
+ 3498 1149
= 3499 235
imp 1902 3500
imp 1120 3501
all 3502
all 3503
all 3504
spec 1165 1421 1178
spec 3505 1416 3506
spec 3497 54 3507
spec 3488 1061 3508
spec 3480 20 3509
mp 1076 3510 1184
+ 1420 1060
= 3512 1060
+ 1431 1078
= 3514 1078
+ 1604 1603
= 3516 1309
imp 3515 3517
imp 1076 3518
+ 1446 1101
= 3520 8
+ 1612 1611
= 3522 1115
imp 3521 3523
imp 1076 3524
all 3525
+ 1462 1122
= 3527 8
+ 1621 1620
= 3529 235
imp 3528 3530
imp 1120 3531
all 3532
all 3533
spec 1952 1060 1953
spec 3534 54 3535
spec 3526 1060 3536
spec 3519 101 3537
mp 1076 3538 1184
+ 1642 1351
= 3540 1351
imp 1498 3541
imp 1189 3542
= 3540 1115
imp 1647 3544
imp 1189 3545
all 3546
= 3540 235
imp 1647 3548
imp 1208 3549
all 3550
all 3551
+ 1642 1222
= 3553 235
imp 1369 3554
imp 1208 3555
all 3556
all 3557
all 3558
spec 1238 1 1251
spec 3559 1 3560
spec 3552 54 3561
spec 3547 1 3562
spec 3543 116 3563
mp 1189 3564 1257
mp 1498 3565 1552
mp 3513 3539 3566
mp 3473 3511 3567
mp 3428 3471 3568
mp 3372 3426 3569
= 307 3369
= 206 3367
+ 1059 3374
= 228 3573
+ 3573 0
= 977 3575
imp 1677 3576
imp 3574 3577
= 999 8
= 364 0
= 1000 11
imp 3580 3581
imp 3579 3582
all 3583
= 226 8
+ 226 20
= 3586 11
imp 205 3587
imp 3585 3588
all 3589
all 3590
spec 212 206 350
spec 3591 307 3592
spec 3584 3367 3593
spec 3578 3369 3594
+ 1768 2469
+ 1423 2468
= 3597 3366
+ 1434 2475
= 3599 3374
+ 1781 2479
= 3601 3378
imp 3600 3602
imp 1498 3603
+ 1449 2485
= 3605 8
+ 1792 2489
= 3607 1512
imp 3606 3608
imp 1498 3609
all 3610
+ 1465 2496
= 3612 8
+ 1804 2500
= 3614 235
imp 3613 3615
imp 1517 3616
all 3617
all 3618
+ 1819 1149
= 3620 235
imp 1818 3621
imp 1517 3622
all 3623
all 3624
all 3625
spec 1545 1423 1546
spec 3626 2468 3627
spec 3619 1 3628
spec 3611 3366 3629
spec 3604 0 3630
mp 1498 3631 1552
+ 1422 2158
= 3633 3365
+ 1433 2166
= 3635 3373
+ 1502 2531
= 3637 3431
imp 3636 3638
imp 1498 3639
+ 1448 2178
= 3641 8
+ 1510 2539
= 3643 1512
imp 3642 3644
imp 1498 3645
all 3646
+ 1464 2191
= 3648 8
+ 1521 2548
= 3650 235
imp 3649 3651
imp 1517 3652
all 3653
all 3654
spec 1868 2158 1869
spec 3655 1 3656
spec 3647 3365 3657
spec 3640 8 3658
mp 1498 3659 1552
+ 1559 2273
= 3661 3476
imp 1878 3662
imp 1189 3663
+ 1567 2281
= 3665 1115
imp 1885 3666
imp 1189 3667
all 3668
+ 1576 2290
= 3670 235
imp 1893 3671
imp 1208 3672
all 3673
all 3674
+ 1903 1222
= 3676 235
imp 1902 3677
imp 1208 3678
all 3679
all 3680
all 3681
spec 1238 1421 1251
spec 3682 1769 3683
spec 3675 54 3684
spec 3669 1421 3685
spec 3664 20 3686
mp 1189 3687 1257
mp 1876 3688 1986
mp 3634 3660 3689
mp 3598 3632 3690
= 228 1994
imp 2653 3692
imp 1993 3693
= 999 11
imp 665 3695
imp 1998 3696
all 3697
spec 2008 20 2009
spec 3698 1768 3699
spec 3694 2469 3700
mp 1991 3701 2084
mp 2645 3702 2711
subst 2396 3596 3367 3691 3703
mp 3572 3595 3704
+ 1419 2471
+ 1418 2470
= 3707 3368
+ 1430 2476
= 3709 3375
+ 1437 2480
= 3711 3379
imp 3710 3712
imp 1498 3713
+ 1445 2486
= 3715 8
+ 1452 2490
= 3717 1512
imp 3716 3718
imp 1498 3719
all 3720
+ 1461 2497
= 3722 8
+ 1468 2501
= 3724 235
imp 3723 3725
imp 1517 3726
all 3727
all 3728
+ 1481 1149
= 3730 235
imp 1480 3731
imp 1517 3732
all 3733
all 3734
all 3735
spec 1545 1418 1546
spec 3736 2470 3737
spec 3729 1 3738
spec 3721 3368 3739
spec 3714 0 3740
mp 1498 3741 1552
+ 1417 1770
= 3743 1417
+ 1429 1777
= 3745 1429
+ 1501 2532
= 3747 3432
imp 3746 3748
imp 1189 3749
+ 1444 1788
= 3751 8
+ 1509 2540
= 3753 1115
imp 3752 3754
imp 1189 3755
all 3756
+ 1460 1800
= 3758 8
+ 1520 2549
= 3760 235
imp 3759 3761
imp 1208 3762
all 3763
all 3764
+ 1530 1222
= 3766 235
imp 1529 3767
imp 1208 3768
all 3769
all 3770
all 3771
spec 1238 1417 1251
spec 3772 1770 3773
spec 3765 54 3774
spec 3757 1417 3775
spec 3750 8 3776
mp 1189 3777 1257
+ 1416 1769
= 3779 1416
+ 1428 1776
= 3781 1428
+ 1558 1879
= 3783 1558
imp 3782 3784
imp 1498 3785
+ 1443 1787
= 3787 8
+ 1566 1886
= 3789 1512
imp 3788 3790
imp 1498 3791
all 3792
+ 1459 1799
= 3794 8
+ 1575 1894
= 3796 235
imp 3795 3797
imp 1517 3798
all 3799
all 3800
spec 1592 1769 1593
spec 3801 1 3802
spec 3793 1416 3803
spec 3786 20 3804
mp 1498 3805 1552
+ 1603 1921
= 3807 1603
imp 1602 3808
imp 1498 3809
+ 1611 1928
= 3811 1512
imp 1610 3812
imp 1498 3813
all 3814
+ 1620 1936
= 3816 235
imp 1619 3817
imp 1517 3818
all 3819
all 3820
+ 1628 1149
= 3822 235
imp 1336 3823
imp 1517 3824
all 3825
all 3826
all 3827
spec 1545 1060 1546
spec 3828 1420 3829
spec 3821 1 3830
spec 3815 1060 3831
spec 3810 101 3832
mp 1498 3833 1552
mp 1600 3834 1662
mp 3780 3806 3835
mp 3744 3778 3836
mp 3708 3742 3837
= 368 1672
imp 205 3839
imp 1670 3840
= 364 11
imp 2653 3842
imp 1676 3843
all 3844
spec 1688 8 1689
spec 3845 1419 3846
spec 3841 2471 3847
mp 1668 3848 1766
mp 2644 3849 2748
subst 1677 3706 3369 3838 3850
mp 3571 3705 3851
subst 3364 3370 3195 3570 3852
mp 3341 3363 3853
mp 1990 3854 2146
subst 3181 3196 3004 3340 3855
mp 3180 3194 3856
subst 3001 3005 1056 3179 3857
spec 215 986 350
subst 2998 2999 1056 3858 3859
mp 2973 2997 3860
= 1 1771
= 1 2414
imp 2976 3863
spec 221 1 2417
spec 3864 1771 3865
= 1 1770
= 1 218
imp 2976 3868
spec 2426 1 2427
spec 3869 1770 3870
= 1 1769
= 1 2423
imp 2976 3873
spec 2436 1 2437
spec 3874 1769 3875
= 1 1420
= 1 2433
imp 2976 3878
spec 2446 1 2447
spec 3879 1420 3880
= 1 1
= 1 2443
imp 2976 3883
spec 2456 1 2457
spec 3884 1 3885
refl 1
law 3887
mp 3882 3886 3888
mp 3877 3881 3889
mp 3872 3876 3890
mp 3867 3871 3891
mp 3862 3866 3892
mp 2972 3861 3893
subst 1047 2761 1056 2971 3894
subst 1047 1056 1038 2759 3895
mp 1044 1045 3896
intro 3897
mp 998 1042 3898
+ 988 0
= 3900 977
imp 3901 83
all 3902
imp 3903 83
+ 1004 0
= 3905 1000
imp 3906 83
all 3907
imp 3908 83
+ 1000 8
= 1010 3910
imp 3911 83
all 3912
imp 3913 83
imp 968 3914
imp 3909 3915
+ 1403 0
= 3917 1021
imp 3918 83
all 3919
imp 3920 83
+ 1405 0
+ 1021 8
= 3922 3923
imp 3924 83
all 3925
imp 3926 83
imp 97 3927
imp 3921 3928
all 3929
+ 331 370
+ 3931 0
= 3932 101
imp 3933 83
all 3934
imp 3935 83
+ 3931 20
+ 3937 0
= 3938 124
imp 3939 83
all 3940
imp 3941 83
imp 97 3942
imp 3936 3943
all 3944
all 3945
spec 133 1036 350
spec 3946 985 3947
spec 3930 1037 3948
spec 3916 0 3949
+ 307 0
= 3951 368
imp 3952 83
all 3953
imp 3954 83
= 247 228
imp 3956 83
all 3957
imp 3958 83
= 330 999
imp 3960 83
all 3961
imp 3962 83
+ 368 0
= 3964 8
imp 3965 83
all 3966
imp 3967 83
+ 999 8
= 3905 3969
imp 3970 83
all 3971
imp 3972 83
imp 3968 3973
imp 3963 3974
= 323 226
imp 3976 83
all 3977
imp 3978 83
+ 1683 0
+ 226 8
= 3980 3981
imp 3982 83
all 3983
imp 3984 83
imp 97 3985
imp 3979 3986
all 3987
= 468 101
imp 3989 83
all 3990
imp 3991 83
+ 331 20
+ 3993 0
= 3994 124
imp 3995 83
all 3996
imp 3997 83
imp 97 3998
imp 3992 3999
all 4000
all 4001
spec 133 116 350
spec 4002 206 4003
spec 3988 102 4004
spec 3975 307 4005
= 116 206
= 225 0
imp 4008 591
spec 99 116 350
spec 4009 206 4010
= 0 228
refl 206
law 4013
subst 4012 206 116 350 4014
mp 4007 4011 4015
mp 3959 4006 4016
imp 1671 3968
spec 99 102 350
spec 4018 307 4019
mp 308 4020 350
mp 3955 4017 4021
mp 3904 3950 4022
mp 961 4023 350
mp 994 3899 4024
mp 984 987 4025
intro 4026
mp 962 976 4027
mp 301 955 4028
= 10 206
imp 4030 83
all 4031
imp 4032 83
imp 4033 83
spec 202 0 350
spec 201 21 4035
+ 988 206
s 4037
+ 4038 0
= 4039 4037
imp 4040 83
all 4041
imp 4042 83
+ 1036 21
spec 148 4044 350
+ 977 9
+ 4046 0
= 4047 4037
imp 4048 83
all 4049
imp 4050 83
= 4039 4046
imp 4052 83
all 4053
imp 4054 83
+ 1004 228
s 4056
+ 4057 0
+ 1000 135
= 4058 4059
imp 4060 83
all 4061
imp 4062 83
+ 4059 0
= 4064 8
imp 4065 83
all 4066
imp 4067 83
= 4058 8
imp 4069 83
all 4070
imp 4071 83
imp 4068 4072
imp 4063 4073
+ 1403 999
s 4075
+ 4076 0
= 4077 20
imp 4078 83
all 4079
imp 4080 83
= 4077 8
imp 4082 83
all 4083
imp 4084 83
imp 97 4085
imp 4081 4086
all 4087
+ 985 152
s 4044
spec 114 4090 350
spec 4088 4089 4091
spec 4074 4044 4092
+ 4090 1
= 4094 4089
spec 4053 1 350
+ 4038 1
= 4097 0
= 0 4046
= 4046 0
+ 55 2156
+ 3195 4101
+ 3003 2156
= 4103 1055
+ 3009 2165
= 4105 1091
+ 55 2165
+ 3201 4107
= 4108 1096
imp 4106 4109
imp 1189 4110
+ 3018 2177
= 4112 8
+ 55 2177
+ 3208 4114
= 4115 1115
imp 4113 4116
imp 1189 4117
all 4118
+ 3028 2190
= 4120 8
+ 55 2190
+ 3216 4122
= 4123 235
imp 4121 4124
imp 1208 4125
all 4126
all 4127
spec 3234 2156 3235
spec 4128 54 4129
spec 4119 1055 4130
spec 4111 0 4131
mp 1189 4132 1257
+ 3002 2155
= 4134 1054
+ 3008 2164
= 4136 1090
+ 3055 2227
= 4138 1195
imp 4137 4139
imp 1076 4140
+ 3017 2176
= 4142 8
+ 3062 2235
= 4144 1115
imp 4143 4145
imp 1076 4146
all 4147
+ 3027 2189
= 4149 8
+ 3070 2244
= 4151 235
imp 4150 4152
imp 1120 4153
all 4154
all 4155
spec 3273 2155 3274
spec 4156 54 4157
spec 4148 1054 4158
spec 4141 8 4159
mp 1076 4160 1184
+ 3086 2272
= 4162 1266
imp 1262 4163
imp 1076 4164
+ 3093 2280
= 4166 1115
imp 1271 4167
imp 1076 4168
all 4169
+ 3101 2289
= 4171 235
imp 1280 4172
imp 1120 4173
all 4174
all 4175
spec 3310 1068 3311
spec 4176 54 4177
spec 4170 1053 4178
spec 4165 20 4179
mp 1076 4180 1184
mp 1260 4181 1384
mp 4135 4161 4182
mp 4104 4133 4183
= 152 4101
= 9 0
= 4046 3344
imp 4186 4187
imp 3343 4188
= 135 0
= 4059 11
imp 4190 4191
imp 3348 4192
all 4193
spec 3359 152 3360
spec 4194 3195 4195
spec 4189 4101 4196
mp 3341 4197 3853
+ 54 8
= 4199 0
+ 2157 1772
+ 2156 1771
= 4202 2156
+ 2165 1778
= 4204 2165
+ 2170 1782
= 4206 4107
imp 4205 4207
imp 1189 4208
+ 2177 1789
= 4210 8
+ 2182 1793
= 4212 1115
imp 4211 4213
imp 1189 4214
all 4215
+ 2190 1801
= 4217 8
+ 2195 1805
= 4219 235
imp 4218 4220
imp 1208 4221
all 4222
all 4223
spec 3044 1771 3045
spec 4224 54 4225
spec 4216 2156 4226
spec 4209 0 4227
mp 1189 4228 1257
+ 2155 1770
= 4230 2155
+ 2164 1777
= 4232 2164
+ 2227 1837
= 4234 2227
imp 4233 4235
imp 1498 4236
+ 2176 1788
= 4238 8
+ 2235 1844
= 4240 1512
imp 4239 4241
imp 1498 4242
all 4243
+ 2189 1800
= 4245 8
+ 2244 1852
= 4247 235
imp 4246 4248
imp 1517 4249
all 4250
all 4251
+ 2254 1149
= 4253 235
imp 2253 4254
imp 1517 4255
all 4256
all 4257
all 4258
spec 1545 2155 1546
spec 4259 1770 4260
spec 4252 1 4261
spec 4244 2155 4262
spec 4237 8 4263
mp 1498 4264 1552
+ 2272 1879
= 4266 2272
imp 2271 4267
imp 1498 4268
+ 2280 1886
= 4270 1512
imp 2279 4271
imp 1498 4272
all 4273
+ 2289 1894
= 4275 235
imp 2288 4276
imp 1517 4277
all 4278
all 4279
+ 2299 1149
= 4281 235
imp 2298 4282
imp 1517 4283
all 4284
all 4285
all 4286
spec 1545 1068 1546
spec 4287 1769 4288
spec 4280 1 4289
spec 4274 1068 4290
spec 4269 20 4291
mp 1498 4292 1552
mp 2269 4293 2382
mp 4231 4265 4294
mp 4203 4229 4295
= 4199 2391
imp 93 4297
imp 2389 4298
spec 2407 0 2408
spec 2406 2157 4300
spec 4299 1772 4301
mp 2387 4302 2466
mp 1990 4303 2146
subst 4200 4201 4101 4296 4304
spec 215 0 350
subst 4186 214 4101 4305 4306
mp 4185 4198 4307
subst 4100 4102 1056 4184 4308
refl 4089
law 4310
subst 4099 4089 1056 4309 4311
= 4090 1056
= 4038 2974
= 4097 2977
imp 2976 4315
imp 4314 4316
= 4057 8
+ 4057 1
= 4319 11
imp 2976 4320
imp 4318 4321
all 4322
= 4076 8
+ 4076 20
= 4325 11
imp 205 4326
imp 4324 4327
all 4328
all 4329
spec 212 4090 350
spec 4330 1 4331
spec 4323 1056 4332
spec 4317 2760 4333
= 4038 0
+ 54 4044
+ 54 4037
= 4337 0
= 4044 3004
= 4037 0
= 4337 2391
imp 4340 4341
imp 2389 4342
= 4056 0
+ 54 4056
= 4345 11
imp 4344 4346
imp 2395 4347
all 4348
spec 2407 4044 2408
spec 4349 2157 4350
spec 4343 3004 4351
mp 2387 4352 2466
+ 1064 2160
+ 1063 2159
= 4355 3003
+ 1081 2167
= 4357 3009
+ 1093 2171
= 4359 3012
imp 4358 4360
imp 1076 4361
+ 1104 2179
= 4363 8
+ 1112 2183
= 4365 1115
imp 4364 4366
imp 1076 4367
all 4368
+ 1125 2192
= 4370 8
+ 1133 2196
= 4372 235
imp 4371 4373
imp 1120 4374
all 4375
all 4376
spec 1156 2159 1179
spec 4377 54 4378
spec 4369 3003 4379
spec 4362 0 4380
mp 1076 4381 1184
+ 1062 2158
= 4383 3002
+ 1080 2166
= 4385 3008
+ 1192 2228
= 4387 3055
imp 4386 4388
imp 1189 4389
+ 1103 2178
= 4391 8
+ 1201 2236
= 4393 1115
imp 4392 4394
imp 1189 4395
all 4396
+ 1124 2191
= 4398 8
+ 1211 2245
= 4400 235
imp 4399 4401
imp 1208 4402
all 4403
all 4404
spec 1229 2158 1252
spec 4405 54 4406
spec 4397 3002 4407
spec 4390 8 4408
mp 1189 4409 1257
+ 1263 2273
= 4411 3086
imp 3283 4412
imp 1189 4413
+ 1272 2281
= 4415 1115
imp 3289 4416
imp 1189 4417
all 4418
+ 1281 2290
= 4420 235
imp 3296 4421
imp 1208 4422
all 4423
all 4424
spec 1298 1769 1299
spec 4425 54 4426
spec 4419 1061 4427
spec 4414 20 4428
mp 1189 4429 1257
mp 3281 4430 3337
mp 4384 4410 4431
mp 4356 4382 4432
= 4037 1393
imp 2390 4434
imp 1391 4435
= 4056 11
imp 2396 4437
imp 1397 4438
all 4439
spec 1410 21 1411
spec 4440 1064 4441
spec 4436 2160 4442
mp 1389 4443 2150
mp 2386 4444 2750
subst 4340 4354 3004 4433 4445
mp 4339 4353 4446
subst 4338 3005 1056 3179 4447
spec 215 4044 350
subst 4335 4336 1056 4448 4449
mp 4313 4334 4450
mp 2972 4451 3893
subst 4098 2761 1056 2971 4452
subst 4098 1056 4089 4312 4453
mp 4095 4096 4454
intro 4455
mp 4055 4093 4456
+ 977 0
= 4458 988
imp 4459 83
all 4460
imp 4461 83
+ 1000 0
= 4463 1004
imp 4464 83
all 4465
imp 4466 83
+ 1004 8
= 4064 4468
imp 4469 83
all 4470
imp 4471 83
imp 171 4472
imp 4467 4473
+ 1021 0
= 4475 1403
imp 4476 83
all 4477
imp 4478 83
+ 3354 0
+ 1403 8
= 4480 4481
imp 4482 83
all 4483
imp 4484 83
imp 97 4485
imp 4479 4486
all 4487
+ 322 224
+ 4489 380
+ 4490 0
= 4491 101
imp 4492 83
all 4493
imp 4494 83
+ 4490 20
+ 4496 0
= 4497 124
imp 4498 83
all 4499
imp 4500 83
imp 97 4501
imp 4495 4502
all 4503
all 4504
spec 133 985 350
spec 4505 1036 4506
spec 4488 152 4507
spec 4474 21 4508
= 3964 307
imp 4510 83
all 4511
imp 4512 83
+ 228 0
= 4514 225
imp 4515 83
all 4516
imp 4517 83
+ 999 0
= 4519 224
imp 4520 83
all 4521
imp 4522 83
+ 364 0
= 4524 8
imp 4525 83
all 4526
imp 4527 83
= 4463 378
imp 4529 83
all 4530
imp 4531 83
imp 4528 4532
imp 4523 4533
+ 226 0
= 4535 322
imp 4536 83
all 4537
imp 4538 83
+ 3586 0
+ 322 8
= 4540 4541
imp 4542 83
all 4543
imp 4544 83
imp 97 4545
imp 4539 4546
all 4547
+ 4489 0
= 4549 101
imp 4550 83
all 4551
imp 4552 83
+ 4489 20
+ 4554 0
= 4555 124
imp 4556 83
all 4557
imp 4558 83
imp 97 4559
imp 4553 4560
all 4561
all 4562
spec 133 206 350
spec 4563 116 4564
spec 4548 307 4565
spec 4534 102 4566
= 4519 8
imp 4568 83
all 4569
imp 4570 83
imp 2396 4571
spec 99 206 350
spec 4572 116 4573
mp 306 4574 350
mp 4518 4567 4575
= 307 102
imp 1677 4528
spec 99 307 350
spec 4578 102 4579
= 0 307
refl 102
law 4582
subst 4581 102 307 350 4583
mp 4577 4580 4584
mp 4513 4576 4585
mp 4462 4509 4586
mp 4033 4587 350
mp 4051 4457 4588
mp 4043 4045 4589
intro 4590
mp 4034 4036 4591
mp 953 4029 4592
intro 4593
intro 4594
gen 4595
gen 4596
gen 4597
gen 4598
gen 4599
mp 316 948 4600
intro 4601
s 124
+ 4603 0
= 4604 124
imp 4605 83
all 4606
imp 4607 83
spec 148 28 350
+ 8 956
+ 4610 0
= 4611 124
imp 4612 83
all 4613
imp 4614 83
= 4604 4610
imp 4616 83
all 4617
imp 4618 83
s 122
+ 4620 0
+ 20 963
= 4621 4622
imp 4623 83
all 4624
imp 4625 83
+ 4622 0
= 4627 8
imp 4628 83
all 4629
imp 4630 83
= 4621 8
imp 4632 83
all 4633
imp 4634 83
imp 4631 4635
imp 4626 4636
+ 225 101
s 4638
+ 4639 0
= 4640 20
imp 4641 83
all 4642
imp 4643 83
= 4640 8
imp 4645 83
all 4646
imp 4647 83
imp 97 4648
imp 4644 4649
all 4650
+ 0 1037
s 28
spec 114 4653 350
spec 4651 4652 4654
spec 4637 28 4655
+ 4653 8
= 4657 4652
spec 4617 8 350
+ 4603 20
= 4660 0
+ 1049 54
+ 1048 4662
+ 55 4663
= 0 4610
= 4610 0
+ 217 1
+ 1059 4667
+ 55 4668
+ 51 4663
+ 4669 4670
+ 4668 4663
= 4672 4663
+ 1065 1
+ 217 4674
+ 1050 54
+ 1049 4676
+ 4675 4677
= 4678 4677
+ 55 4675
+ 51 4677
+ 4680 4681
+ 55 4677
= 4682 4683
imp 4679 4684
imp 1076 4685
+ 1769 1053
= 4687 8
+ 55 1769
+ 51 1053
+ 4689 4690
= 4691 1115
imp 4688 4692
imp 1076 4693
all 4694
+ 1776 1089
= 4696 8
+ 51 1089
+ 2273 4698
= 4699 235
imp 4697 4700
imp 1120 4701
all 4702
all 4703
+ 1787 101
= 4705 8
+ 2281 1149
= 4707 235
imp 4706 4708
imp 1120 4709
all 4710
all 4711
all 4712
spec 1165 4668 1178
spec 4713 4663 4714
spec 4704 54 4715
spec 4695 4663 4716
spec 4686 0 4717
mp 1076 4718 1184
+ 4667 4662
= 4720 4662
+ 4674 4676
= 4722 4676
+ 51 4674
+ 55 4676
+ 4724 4725
= 4726 4725
imp 4723 4727
imp 1189 4728
+ 1420 1052
= 4730 8
+ 51 1420
+ 55 1052
+ 4732 4733
= 4734 1115
imp 4731 4735
imp 1189 4736
all 4737
+ 1431 1088
= 4739 8
+ 1921 1312
= 4741 235
imp 4740 4742
imp 1208 4743
all 4744
all 4745
+ 1446 101
= 4747 8
+ 1928 1222
= 4749 235
imp 4748 4750
imp 1208 4751
all 4752
all 4753
all 4754
spec 1238 4667 1251
spec 4755 4662 4756
spec 4746 54 4757
spec 4738 4662 4758
spec 4729 8 4759
mp 1189 4760 1257
+ 1642 1354
= 4762 1354
imp 1189 4763
imp 1189 4764
= 4762 1115
imp 1358 4766
imp 1189 4767
all 4768
= 4762 235
imp 1358 4770
imp 1208 4771
all 4772
all 4773
spec 3559 54 3560
spec 4774 54 4775
spec 4769 54 4776
spec 4765 20 4777
mp 1189 4778 1257
mp 1189 4779 1257
mp 4721 4761 4780
mp 4673 4719 4781
= 1037 4670
= 0 4669
+ 1048 4675
= 8 4785
+ 4785 0
= 4610 4787
imp 1392 4788
imp 4786 4789
= 4622 11
imp 1398 4791
imp 40 4792
all 4793
spec 212 0 350
spec 211 1037 4795
spec 4794 4669 4796
spec 4790 4670 4797
= 0 4785
= 4785 0
+ 0 4668
+ 8 4675
= 4802 11
= 4675 0
+ 1 4667
+ 1 4674
= 4806 5
= 4674 0
= 4674 2
refl 4667
law 4810
subst 4809 217 1 1738 4811
subst 4808 1497 1 2036 4812
refl 4805
law 4814
subst 4807 4667 1 4813 4815
+ 0 4674
= 4675 4817
refl 4668
law 4819
subst 4818 1059 1 1749 4820
subst 4804 4805 1497 4816 4821
subst 4804 1497 1 2036 4822
refl 4801
law 4824
subst 4803 4668 1 4823 4825
+ 0 4675
= 4785 4827
refl 4669
law 4829
subst 4828 55 0 2140 4830
subst 4800 4801 2 4826 4831
subst 4800 2 0 2090 4832
subst 4799 4669 0 4833 4830
mp 4784 4798 4834
+ 217 54
+ 1059 4836
+ 51 4837
+ 1049 1
+ 1048 4839
+ 51 4840
+ 4838 4841
+ 4837 4840
= 4843 4663
+ 1065 54
+ 217 4845
+ 1050 1
+ 1049 4847
+ 4846 4848
= 4849 4677
+ 51 4846
+ 51 4848
+ 4851 4852
= 4853 4681
imp 4850 4854
imp 1498 4855
= 3082 8
+ 51 1068
+ 51 1061
+ 4858 4859
= 4860 1512
imp 4857 4861
imp 1498 4862
all 4863
= 3084 8
+ 2272 1263
= 4866 235
imp 4865 4867
imp 1517 4868
all 4869
all 4870
+ 1107 101
= 4872 8
+ 2280 1149
= 4874 235
imp 4873 4875
imp 1517 4876
all 4877
all 4878
all 4879
spec 1545 4837 1546
spec 4880 4840 4881
spec 4871 1 4882
spec 4864 4663 4883
spec 4856 0 4884
mp 1498 4885 1552
+ 4836 4839
= 4887 4662
+ 4845 4847
= 4889 4676
+ 51 4845
+ 55 4847
+ 4891 4892
= 4893 4725
imp 4890 4894
imp 1189 4895
= 3113 8
+ 51 1067
+ 55 1060
+ 4898 4899
= 4900 1115
imp 4897 4901
imp 1189 4902
all 4903
= 3115 8
= 3117 235
imp 4905 4906
imp 1208 4907
all 4908
all 4909
+ 1106 101
= 4911 8
+ 1319 1222
= 4913 235
imp 4912 4914
imp 1208 4915
all 4916
all 4917
all 4918
spec 1238 4836 1251
spec 4919 4839 4920
spec 4910 54 4921
spec 4904 4662 4922
spec 4896 8 4923
mp 1189 4924 1257
spec 3152 20 3172
mp 1189 4926 1257
mp 1076 4927 1184
mp 4888 4925 4928
mp 4844 4886 4929
= 21 4841
= 54 4838
+ 1059 4846
= 54 4933
+ 4933 0
= 2153 4935
imp 2390 4936
imp 4934 4937
spec 2401 4838 2409
spec 4938 4841 4939
= 54 4837
spec 2416 4837 2418
= 54 4836
spec 2422 4836 2428
spec 2432 54 2438
mp 2450 4945 2461
mp 4943 4944 4946
mp 4941 4942 4947
mp 4932 4940 4948
+ 1059 4839
+ 51 4950
+ 1048 4667
+ 51 4952
+ 4951 4953
+ 4950 4952
= 4955 4840
+ 217 4847
+ 1049 4674
+ 4957 4958
= 4959 4848
+ 51 4957
+ 51 4958
+ 4961 4962
= 4963 4852
imp 4960 4964
imp 1498 4965
= 1554 8
+ 51 1416
+ 51 1421
+ 4968 4969
= 4970 1512
imp 4967 4971
imp 1498 4972
all 4973
= 1556 8
= 1560 235
imp 4975 4976
imp 1517 4977
all 4978
all 4979
+ 1443 101
= 4981 8
+ 1566 1149
= 4983 235
imp 4982 4984
imp 1517 4985
all 4986
all 4987
all 4988
spec 1545 4950 1546
spec 4989 4952 4990
spec 4980 1 4991
spec 4974 4840 4992
spec 4966 0 4993
mp 1498 4994 1552
+ 4839 4667
= 4996 4839
+ 4847 4674
= 4998 4847
+ 51 4847
+ 55 4674
+ 5000 5001
= 5002 4892
imp 4999 5003
imp 1189 5004
= 1599 8
+ 51 1060
+ 55 1420
+ 5007 5008
= 5009 1115
imp 5006 5010
imp 1189 5011
all 5012
= 1601 8
= 1605 235
imp 5014 5015
imp 1208 5016
all 5017
all 5018
+ 1101 101
= 5020 8
+ 1611 1222
= 5022 235
imp 5021 5023
imp 1208 5024
all 5025
all 5026
all 5027
spec 1238 4839 1251
spec 5028 4667 5029
spec 5019 54 5030
spec 5013 4839 5031
spec 5005 8 5032
mp 1189 5033 1257
spec 1646 20 1659
mp 1076 5035 1184
mp 1498 5036 1552
mp 4997 5034 5037
mp 4956 4995 5038
= 8 4953
= 20 4951
+ 1059 4957
= 101 5042
+ 5042 0
= 206 5044
imp 205 5045
imp 5043 5046
spec 2657 4951 2660
spec 5047 4953 5048
= 0 5042
= 5042 0
+ 1 4950
+ 1 4957
= 5053 5
= 4957 0
+ 1 4839
+ 1 4847
= 5057 5
= 4847 0
= 4847 2
refl 4839
law 5061
subst 5060 1049 20 2685 5062
subst 5059 2675 20 2677 5063
refl 5056
law 5065
subst 5058 4839 20 5064 5066
+ 0 4847
= 4957 5068
refl 4950
law 5070
subst 5069 1059 1 1749 5071
subst 5055 5056 2665 5067 5072
subst 5055 2665 20 2666 5073
refl 5052
law 5075
subst 5054 4950 20 5074 5076
+ 0 4957
= 5042 5078
refl 4951
law 5080
subst 5079 51 1 1760 5081
subst 5051 5052 2665 5077 5082
subst 5051 2665 20 2666 5083
subst 5050 4951 20 5084 5081
mp 5041 5049 5085
+ 1059 4958
= 0 5087
= 5087 0
+ 1 4952
+ 1 4958
= 5091 5
= 4958 0
+ 8 4667
+ 20 4674
= 5095 28
refl 5094
law 5097
subst 5096 4667 1 4813 5098
= 4958 4817
refl 4952
law 5101
subst 5100 1048 8 2732 5102
subst 5093 5094 2722 5099 5103
subst 5093 2722 8 2724 5104
refl 5090
law 5106
subst 5092 4952 8 5105 5107
+ 0 4958
= 5087 5109
refl 4953
law 5111
subst 5110 51 1 1760 5112
subst 5089 5090 2716 5108 5113
subst 5089 2716 8 2717 5114
subst 5088 4953 8 5115 5112
mp 5040 5086 5116
subst 2390 4954 4841 5039 5117
mp 4931 4949 5118
subst 2154 4842 4670 4930 5119
subst 1392 2152 4670 5120 2753
mp 4783 4835 5121
subst 4666 4671 4664 4782 5122
refl 4652
law 5124
subst 4665 4652 4664 5123 5125
+ 1059 4662
+ 55 5127
+ 5128 4953
+ 5127 4952
= 5130 4663
+ 217 4676
+ 5132 4958
= 5133 4677
+ 55 5132
+ 5135 4962
= 5136 4683
imp 5134 5137
imp 1076 5138
+ 1065 1052
+ 5140 1421
= 5141 8
+ 55 5140
+ 5143 4969
= 5144 1115
imp 5142 5145
imp 1076 5146
all 5147
+ 1066 1088
+ 5149 1432
= 5150 8
+ 55 5149
+ 5152 1559
= 5153 235
imp 5151 5154
imp 1120 5155
all 5156
all 5157
+ 1082 2771
+ 5159 101
= 5160 8
+ 55 5159
+ 5162 1149
= 5163 235
imp 5161 5164
imp 1120 5165
all 5166
all 5167
all 5168
spec 1165 5127 1178
spec 5169 4952 5170
spec 5158 54 5171
spec 5148 4663 5172
spec 5139 0 5173
mp 1076 5174 1184
+ 4662 4667
= 5176 4662
+ 4676 4674
= 5178 4676
+ 51 4676
+ 5180 5001
= 5181 4725
imp 5179 5182
imp 1189 5183
= 2900 8
+ 51 1052
+ 5186 5008
= 5187 1115
imp 5185 5188
imp 1189 5189
all 5190
= 2902 8
+ 51 1088
+ 5193 1604
= 5194 235
imp 5192 5195
imp 1208 5196
all 5197
all 5198
+ 2771 101
= 5200 8
+ 51 2771
+ 5202 1222
= 5203 235
imp 5201 5204
imp 1208 5205
all 5206
all 5207
all 5208
spec 1238 4662 1251
spec 5209 4667 5210
spec 5199 54 5211
spec 5191 4662 5212
spec 5184 8 5213
mp 1189 5214 1257
spec 2944 20 2964
mp 1076 5216 1184
mp 1076 5217 1184
mp 5177 5215 5218
mp 5131 5175 5219
= 4653 5128
+ 1048 5132
= 4603 5222
+ 5222 0
= 4660 5224
imp 205 5225
imp 5223 5226
= 4620 8
+ 4620 101
= 5229 11
imp 2653 5230
imp 5228 5231
all 5232
= 4639 8
+ 4639 20
= 5235 11
imp 205 5236
imp 5234 5237
all 5238
all 5239
spec 212 4653 350
spec 5240 8 5241
spec 5233 5128 5242
spec 5227 4953 5243
= 4603 0
+ 54 28
+ 54 124
= 5247 0
+ 55 4950
+ 4838 5249
+ 4837 4950
= 5251 5127
+ 4846 4957
= 5253 5132
+ 55 4957
+ 4851 5255
= 5256 5135
imp 5254 5257
imp 1189 5258
+ 1068 1416
= 5260 8
+ 55 1416
+ 4858 5262
= 5263 1115
imp 5261 5264
imp 1189 5265
all 5266
+ 1084 1428
= 5268 8
+ 55 1428
+ 2272 5270
= 5271 235
imp 5269 5272
imp 1208 5273
all 5274
all 5275
+ 2280 1222
= 5277 235
imp 4873 5278
imp 1208 5279
all 5280
all 5281
all 5282
spec 1238 4837 1251
spec 5283 4950 5284
spec 5276 54 5285
spec 5267 5127 5286
spec 5259 0 5287
mp 1189 5288 1257
+ 4891 5000
= 5290 5180
imp 4890 5291
imp 1498 5292
+ 4898 5007
= 5294 1512
imp 4897 5295
imp 1498 5296
all 5297
+ 1310 1603
= 5299 235
imp 4905 5300
imp 1517 5301
all 5302
all 5303
+ 1319 1149
= 5305 235
imp 4912 5306
imp 1517 5307
all 5308
all 5309
all 5310
spec 1545 4836 1546
spec 5311 4839 5312
spec 5304 1 5313
spec 5298 4662 5314
spec 5293 8 5315
mp 1498 5316 1552
mp 4888 5317 4928
mp 5252 5289 5318
= 28 5249
= 124 0
= 5247 4935
imp 5321 5322
imp 4934 5323
= 122 0
+ 54 122
= 5326 11
imp 5325 5327
imp 2395 5328
all 5329
spec 2407 28 2408
spec 5330 4838 5331
spec 5324 5249 5332
mp 4932 5333 4948
+ 4951 4669
+ 4950 4668
= 5336 4950
+ 4957 4675
= 5338 4957
+ 4961 4680
= 5340 5255
imp 5339 5341
imp 1189 5342
= 3779 8
+ 4968 4689
= 5345 1115
imp 5344 5346
imp 1189 5347
all 5348
= 3781 8
+ 1558 2273
= 5351 235
imp 5350 5352
imp 1208 5353
all 5354
all 5355
+ 1566 1222
= 5357 235
imp 4982 5358
imp 1208 5359
all 5360
all 5361
all 5362
spec 1238 4950 1251
spec 5363 4668 5364
spec 5356 54 5365
spec 5349 4950 5366
spec 5343 0 5367
mp 1189 5368 1257
+ 5000 4724
= 5370 5000
imp 4999 5371
imp 1498 5372
+ 5007 4732
= 5374 1512
imp 5006 5375
imp 1498 5376
all 5377
= 3807 235
imp 5014 5379
imp 1517 5380
all 5381
all 5382
+ 1611 1149
= 5384 235
imp 5021 5385
imp 1517 5386
all 5387
all 5388
all 5389
spec 1545 4839 1546
spec 5390 4667 5391
spec 5383 1 5392
spec 5378 4839 5393
spec 5373 8 5394
mp 1498 5395 1552
mp 4997 5396 5037
mp 5337 5369 5397
= 124 5044
imp 93 5399
imp 5043 5400
= 122 11
imp 205 5402
imp 2652 5403
all 5404
spec 2658 0 2659
spec 5405 4951 5406
spec 5401 4669 5407
mp 5041 5408 5085
mp 4784 5409 4834
subst 5321 5335 5249 5398 5410
mp 5320 5334 5411
subst 5248 5250 5128 5319 5412
spec 215 28 350
subst 5245 5246 5128 5413 5414
mp 5221 5244 5415
mp 5040 5416 5116
subst 4661 5129 4664 5220 5417
subst 4661 4664 4652 5126 5418
mp 4658 4659 5419
intro 5420
mp 4619 4656 5421
= 28 116
imp 5423 83
all 5424
imp 5425 83
= 4627 307
imp 5427 83
all 5428
imp 5429 83
imp 968 5430
imp 5426 5431
= 102 225
imp 5433 83
all 5434
imp 5435 83
= 949 798
imp 5437 83
all 5438
imp 5439 83
imp 97 5440
imp 5436 5441
all 5442
spec 133 0 350
spec 132 20 5444
spec 5443 1037 5445
spec 5432 0 5446
mp 297 5447 350
mp 961 5448 350
mp 4615 5422 5449
mp 4608 4609 5450
intro 5451
mp 962 976 5452
intro 5453
gen 5454
gen 5455
gen 5456
mp 305 4602 5457
intro 5458
s 101
+ 5460 0
= 5461 8
imp 5462 83
all 5463
imp 5464 83
imp 5465 83
imp 5466 297
spec 202 8 350
spec 5467 0 5468
+ 206 116
+ 5470 225
+ 5471 8
s 5472
+ 5473 0
= 5474 5472
imp 5475 83
all 5476
imp 5477 83
+ 21 101
+ 5479 116
+ 5480 0
spec 148 5481 350
+ 225 124
+ 5483 116
+ 5484 135
+ 5485 0
= 5486 5472
imp 5487 83
all 5488
imp 5489 83
= 5474 5485
imp 5491 83
all 5492
imp 5493 83
+ 228 225
+ 5495 224
+ 5496 20
s 5497
+ 5498 0
+ 224 122
+ 5500 225
+ 5501 5460
= 5499 5502
imp 5503 83
all 5504
imp 5505 83
+ 5502 0
= 5507 8
imp 5508 83
all 5509
imp 5510 83
= 5499 8
imp 5512 83
all 5513
imp 5514 83
imp 5511 5515
imp 5506 5516
+ 999 224
+ 5518 322
+ 5519 101
s 5520
+ 5521 0
= 5522 20
imp 5523 83
all 5524
imp 5525 83
= 5522 8
imp 5527 83
all 5528
imp 5529 83
imp 97 5530
imp 5526 5531
all 5532
+ 116 28
+ 5534 101
+ 5535 9
s 5481
spec 114 5537 350
spec 5533 5536 5538
spec 5517 5481 5539
+ 5537 1
= 5541 5536
spec 5492 1 350
+ 5473 1
= 5544 0
= 0 5485
= 5485 0
+ 1059 3002
+ 55 5548
+ 1048 2155
+ 51 5550
+ 5549 5551
+ 5548 5550
= 5553 1055
+ 217 3008
+ 1049 2164
+ 5555 5556
= 5557 1091
+ 55 5555
+ 51 5556
+ 5559 5560
= 5561 1096
imp 5558 5562
imp 1076 5563
+ 1065 3017
+ 1050 2176
+ 5565 5566
= 5567 8
+ 55 5565
+ 51 5566
+ 5569 5570
= 5571 1115
imp 5568 5572
imp 1076 5573
all 5574
+ 1066 3027
+ 1051 2189
+ 5576 5577
= 5578 8
+ 55 5576
+ 51 5577
+ 5580 5581
= 5582 235
imp 5579 5583
imp 1120 5584
all 5585
all 5586
+ 1082 3223
+ 5588 101
= 5589 8
+ 55 5588
+ 5591 1149
= 5592 235
imp 5590 5593
imp 1120 5594
all 5595
all 5596
all 5597
spec 1165 5548 1178
spec 5598 5550 5599
spec 5587 54 5600
spec 5575 1055 5601
spec 5564 0 5602
mp 1076 5603 1184
+ 51 3008
+ 55 2164
+ 5605 5606
= 5607 1195
imp 4137 5608
imp 1189 5609
+ 51 3017
+ 55 2176
+ 5611 5612
= 5613 1115
imp 4143 5614
imp 1189 5615
all 5616
+ 51 3027
+ 55 2189
+ 5618 5619
= 5620 235
imp 4150 5621
imp 1208 5622
all 5623
all 5624
+ 51 3223
+ 5626 1222
= 5627 235
imp 3265 5628
imp 1208 5629
all 5630
all 5631
all 5632
spec 1238 3002 1251
spec 5633 2155 5634
spec 5625 54 5635
spec 5617 1054 5636
spec 5610 8 5637
mp 1189 5638 1257
mp 4135 5639 4182
mp 5554 5604 5640
= 9 5551
= 5535 5549
+ 1048 5555
= 5484 5644
+ 5644 0
= 5485 5646
imp 4190 5647
imp 5645 5648
= 5501 8
= 5460 0
= 5502 11
imp 5651 5652
imp 5650 5653
all 5654
+ 322 4638
+ 5656 224
= 5657 8
+ 5657 20
= 5659 11
imp 205 5660
imp 5658 5661
all 5662
all 5663
spec 212 5535 350
spec 5664 9 5665
spec 5655 5549 5666
spec 5649 5551 5667
= 5484 0
+ 1049 1416
+ 1059 5670
+ 55 5671
+ 5672 1768
+ 5671 1423
= 5674 5548
+ 1050 1428
+ 217 5676
+ 5677 1434
= 5678 5555
+ 55 5677
+ 5680 1781
= 5681 5559
imp 5679 5682
imp 1076 5683
+ 1051 1443
+ 1065 5685
+ 5686 1449
= 5687 8
+ 55 5686
+ 5689 1792
= 5690 1115
imp 5688 5691
imp 1076 5692
all 5693
+ 1077 1459
+ 1066 5695
+ 5696 1465
= 5697 8
+ 55 5696
+ 5699 1804
= 5700 235
imp 5698 5701
imp 1120 5702
all 5703
all 5704
+ 1100 1476
+ 1082 5706
+ 5707 101
= 5708 8
+ 55 5707
+ 5710 1149
= 5711 235
imp 5709 5712
imp 1120 5713
all 5714
all 5715
all 5716
spec 1165 5671 1178
spec 5717 1423 5718
spec 5705 54 5719
spec 5694 5548 5720
spec 5684 0 5721
mp 1076 5722 1184
+ 5670 1422
= 5724 3002
+ 5676 1433
= 5726 3008
+ 51 5676
+ 5728 1502
= 5729 5605
imp 5727 5730
imp 1498 5731
+ 5685 1448
= 5733 8
+ 51 5685
+ 5735 1510
= 5736 1512
imp 5734 5737
imp 1498 5738
all 5739
+ 5695 1464
= 5741 8
+ 51 5695
+ 5743 1521
= 5744 235
imp 5742 5745
imp 1517 5746
all 5747
all 5748
+ 5706 101
= 5750 8
+ 51 5706
+ 5752 1149
= 5753 235
imp 5751 5754
imp 1517 5755
all 5756
all 5757
all 5758
spec 1545 5670 1546
spec 5759 1422 5760
spec 5749 1 5761
spec 5740 3002 5762
spec 5732 8 5763
mp 1498 5764 1552
+ 5270 1559
= 5766 3086
imp 1557 5767
imp 1076 5768
+ 55 1443
+ 5770 1567
= 5771 1115
imp 1565 5772
imp 1076 5773
all 5774
+ 55 1459
+ 5776 1576
= 5777 235
imp 1574 5778
imp 1120 5779
all 5780
all 5781
+ 55 1476
+ 5783 1149
= 5784 235
imp 1584 5785
imp 1120 5786
all 5787
all 5788
all 5789
spec 1165 1416 1178
spec 5790 1421 5791
spec 5782 54 5792
spec 5775 1061 5793
spec 5769 20 5794
mp 1076 5795 1184
mp 1555 5796 1663
mp 5725 5765 5797
mp 5675 5723 5798
= 5534 5672
+ 1048 5677
= 5483 5801
+ 5801 0
= 5484 5803
imp 665 5804
imp 5802 5805
= 5500 8
= 5501 11
imp 4008 5808
imp 5807 5809
all 5810
= 5656 8
+ 5656 20
= 5813 11
imp 205 5814
imp 5812 5815
all 5816
all 5817
spec 212 5534 350
spec 5818 101 5819
spec 5811 5672 5820
spec 5806 1768 5821
= 5483 0
+ 55 2468
+ 1419 5824
+ 1418 2468
= 5826 5671
+ 1430 2475
= 5828 5677
+ 55 2475
+ 1437 5830
= 5831 5680
imp 5829 5832
imp 1189 5833
+ 1445 2485
= 5835 8
+ 55 2485
+ 1452 5837
= 5838 1115
imp 5836 5839
imp 1189 5840
all 5841
+ 1461 2496
= 5843 8
+ 55 2496
+ 1468 5845
= 5846 235
imp 5844 5847
imp 1208 5848
all 5849
all 5850
spec 1488 2468 1489
spec 5851 54 5852
spec 5842 5671 5853
spec 5834 0 5854
mp 1189 5855 1257
+ 1417 2158
= 5857 5670
+ 1429 2166
= 5859 5676
+ 1501 2531
= 5861 5728
imp 5860 5862
imp 1498 5863
+ 1444 2178
= 5865 8
+ 1509 2539
= 5867 1512
imp 5866 5868
imp 1498 5869
all 5870
+ 1460 2191
= 5872 8
+ 1520 2548
= 5874 235
imp 5873 5875
imp 1517 5876
all 5877
all 5878
spec 1537 2158 1547
spec 5879 1 5880
spec 5871 5670 5881
spec 5864 8 5882
mp 1498 5883 1552
= 5351 5270
imp 3782 5885
imp 1189 5886
+ 1566 2281
= 5888 1115
imp 3788 5889
imp 1189 5890
all 5891
+ 1575 2290
= 5893 235
imp 3795 5894
imp 1208 5895
all 5896
all 5897
+ 1585 1222
= 5899 235
imp 1584 5900
imp 1208 5901
all 5902
all 5903
all 5904
spec 1238 1416 1251
spec 5905 1769 5906
spec 5898 54 5907
spec 5892 1416 5908
spec 5887 20 5909
mp 1189 5910 1257
mp 3780 5911 3835
mp 5858 5884 5912
mp 5827 5856 5913
= 28 5824
= 5483 1672
imp 5321 5916
imp 1670 5917
= 5500 11
imp 5325 5919
imp 1676 5920
all 5921
spec 1688 28 1689
spec 5922 1419 5923
spec 5918 5824 5924
mp 1668 5925 1766
+ 2469 1772
+ 2468 1771
= 5928 2468
+ 2475 1778
= 5930 2475
+ 2479 1782
= 5932 5830
imp 5931 5933
imp 1189 5934
+ 2485 1789
= 5936 8
+ 2489 1793
= 5938 1115
imp 5937 5939
imp 1189 5940
all 5941
+ 2496 1801
= 5943 8
+ 2500 1805
= 5945 235
imp 5944 5946
imp 1208 5947
all 5948
all 5949
+ 2513 1222
= 5951 235
imp 2512 5952
imp 1208 5953
all 5954
all 5955
all 5956
spec 1238 2468 1251
spec 5957 1771 5958
spec 5950 54 5959
spec 5942 2468 5960
spec 5935 0 5961
mp 1189 5962 1257
+ 2531 1837
= 5964 2531
imp 2530 5965
imp 1498 5966
+ 2539 1844
= 5968 1512
imp 2538 5969
imp 1498 5970
all 5971
+ 2548 1852
= 5973 235
imp 2547 5974
imp 1517 5975
all 5976
all 5977
+ 2558 1149
= 5979 235
imp 2557 5980
imp 1517 5981
all 5982
all 5983
all 5984
spec 1545 2158 1546
spec 5985 1770 5986
spec 5978 1 5987
spec 5972 2158 5988
spec 5967 8 5989
mp 1498 5990 1552
mp 2528 5991 2641
mp 5929 5963 5992
= 124 2648
imp 93 5994
imp 2647 5995
spec 5405 2469 5406
spec 5996 1772 5997
mp 2645 5998 2711
mp 1990 5999 2146
subst 5321 5927 5824 5993 6000
mp 5915 5926 6001
subst 5823 5825 5672 5914 6002
mp 5800 5822 6003
mp 1991 6004 2084
subst 5669 5673 5549 5799 6005
mp 5643 5668 6006
= 2402 0
+ 2157 2471
+ 2156 2470
= 6010 5550
+ 2165 2476
= 6012 5556
+ 2170 2480
= 6014 5560
imp 6013 6015
imp 1498 6016
+ 2177 2486
= 6018 8
+ 2182 2490
= 6020 1512
imp 6019 6021
imp 1498 6022
all 6023
+ 2190 2497
= 6025 8
+ 2195 2501
= 6027 235
imp 6026 6028
imp 1517 6029
all 6030
all 6031
spec 2216 2470 2217
spec 6032 1 6033
spec 6024 5550 6034
spec 6017 0 6035
mp 1498 6036 1552
+ 2227 2532
= 6038 5606
imp 4233 6039
imp 1189 6040
+ 2235 2540
= 6042 1115
imp 4239 6043
imp 1189 6044
all 6045
+ 2244 2549
= 6047 235
imp 4246 6048
imp 1208 6049
all 6050
all 6051
spec 2261 1770 2262
spec 6052 54 6053
spec 6046 2155 6054
spec 6041 8 6055
mp 1189 6056 1257
mp 4231 6057 4294
mp 6011 6037 6058
= 2402 2391
imp 205 6060
imp 2389 6061
= 2366 11
imp 2653 6063
imp 2395 6064
all 6065
spec 2407 8 2408
spec 6066 2157 6067
spec 6062 2471 6068
mp 2387 6069 2466
mp 2644 6070 2748
subst 6008 6009 5551 6059 6071
spec 215 8 350
subst 4190 4199 5551 6072 6073
mp 5642 6007 6074
subst 5547 5552 1056 5641 6075
refl 5536
law 6077
subst 5546 5536 1056 6076 6078
= 5537 1056
= 5473 2974
= 5544 2977
imp 2976 6082
imp 6081 6083
= 5498 8
+ 5498 1
= 6086 11
imp 2976 6087
imp 6085 6088
all 6089
= 5521 8
+ 5521 20
= 6092 11
imp 205 6093
imp 6091 6094
all 6095
all 6096
spec 212 5537 350
spec 6097 1 6098
spec 6090 1056 6099
spec 6084 2760 6100
= 5473 0
+ 54 5481
+ 54 5472
= 6104 0
= 5481 3004
= 5472 0
= 6104 2391
imp 6107 6108
imp 2389 6109
= 5497 0
+ 54 5497
= 6112 11
imp 6111 6113
imp 2395 6114
all 6115
spec 2407 5481 2408
spec 6116 2157 6117
spec 6110 3004 6118
mp 2387 6119 2466
= 5480 3195
= 5471 3342
= 5472 3344
imp 93 6123
imp 6122 6124
= 5496 8
= 5497 11
imp 205 6127
imp 6126 6128
all 6129
= 5519 8
+ 5519 20
= 6132 11
imp 205 6133
imp 6131 6134
all 6135
all 6136
spec 212 5480 350
spec 6137 0 6138
spec 6130 3195 6139
spec 6125 1772 6140
= 5471 0
+ 1048 3365
+ 51 6143
+ 6144 1419
+ 6143 1418
= 6146 3003
+ 1049 3373
+ 6148 1430
= 6149 3009
+ 51 6148
+ 6151 1437
= 6152 3201
imp 6150 6153
imp 1498 6154
+ 1050 3384
+ 6156 1445
= 6157 8
+ 51 6156
+ 6159 1452
= 6160 1512
imp 6158 6161
imp 1498 6162
all 6163
+ 1051 3396
+ 6165 1461
= 6166 8
+ 51 6165
+ 6168 1468
= 6169 235
imp 6167 6170
imp 1517 6171
all 6172
all 6173
+ 1077 3409
+ 6175 101
= 6176 8
+ 51 6175
+ 6178 1149
= 6179 235
imp 6177 6180
imp 1517 6181
all 6182
all 6183
all 6184
spec 1545 6143 1546
spec 6185 1418 6186
spec 6174 1 6187
spec 6164 3003 6188
spec 6155 0 6189
mp 1498 6190 1552
+ 55 3373
+ 6192 1501
= 6193 3055
imp 3430 6194
imp 1076 6195
+ 55 3384
+ 6197 1509
= 6198 1115
imp 3438 6199
imp 1076 6200
all 6201
+ 55 3396
+ 6203 1520
= 6204 235
imp 3447 6205
imp 1120 6206
all 6207
all 6208
+ 55 3409
+ 6210 1149
= 6211 235
imp 3457 6212
imp 1120 6213
all 6214
all 6215
all 6216
spec 1165 3365 1178
spec 6217 1417 6218
spec 6209 54 6219
spec 6202 3002 6220
spec 6196 8 6221
mp 1076 6222 1184
mp 3428 6223 3568
mp 6147 6191 6224
= 5479 6144
+ 1059 6148
= 5470 6227
+ 6227 0
= 5471 6229
imp 4008 6230
imp 6228 6231
= 5495 8
= 224 0
= 5496 11
imp 6234 6235
imp 6233 6236
all 6237
= 5518 8
+ 5518 20
= 6240 11
imp 205 6241
imp 6239 6242
all 6243
all 6244
spec 212 5479 350
spec 6245 116 6246
spec 6238 6144 6247
spec 6232 1419 6248
= 5470 0
+ 2160 1768
+ 2159 1423
= 6252 6143
+ 2167 1434
= 6254 6148
+ 2171 1781
= 6256 6151
imp 6255 6257
imp 1498 6258
+ 2179 1449
= 6260 8
+ 2183 1792
= 6262 1512
imp 6261 6263
imp 1498 6264
all 6265
+ 2192 1465
= 6267 8
+ 2196 1804
= 6269 235
imp 6268 6270
imp 1517 6271
all 6272
all 6273
+ 1077 2509
+ 6275 101
= 6276 8
+ 51 6275
+ 6278 1149
= 6279 235
imp 6277 6280
imp 1517 6281
all 6282
all 6283
all 6284
spec 1545 2159 1546
spec 6285 1423 6286
spec 6274 1 6287
spec 6266 6143 6288
spec 6259 0 6289
mp 1498 6290 1552
+ 2158 1422
= 6292 3365
+ 2166 1433
= 6294 3373
+ 2228 1502
= 6296 6192
imp 6295 6297
imp 1076 6298
+ 2178 1448
= 6300 8
+ 2236 1510
= 6302 1115
imp 6301 6303
imp 1076 6304
all 6305
+ 2191 1464
= 6307 8
+ 2245 1521
= 6309 235
imp 6308 6310
imp 1120 6311
all 6312
all 6313
+ 55 2509
+ 6315 1149
= 6316 235
imp 2557 6317
imp 1120 6318
all 6319
all 6320
all 6321
spec 1165 2158 1178
spec 6322 1422 6323
spec 6314 54 6324
spec 6306 3365 6325
spec 6299 8 6326
mp 1076 6327 1184
+ 1769 1421
= 6329 1421
+ 1776 1432
= 6331 1432
+ 2273 1559
= 6333 3476
imp 6332 6334
imp 1076 6335
+ 1787 1447
= 6337 8
+ 2281 1567
= 6339 1115
imp 6338 6340
imp 1076 6341
all 6342
+ 1799 1463
= 6344 8
+ 2290 1576
= 6346 235
imp 6345 6347
imp 1120 6348
all 6349
all 6350
spec 2604 1421 2605
spec 6351 54 6352
spec 6343 1421 6353
spec 6336 20 6354
mp 1076 6355 1184
+ 1921 1604
= 6357 1604
imp 1920 6358
imp 1189 6359
+ 1928 1612
= 6361 1115
imp 1927 6362
imp 1189 6363
all 6364
+ 1936 1621
= 6366 235
imp 1935 6367
imp 1208 6368
all 6369
all 6370
+ 2626 1222
= 6372 235
imp 1944 6373
imp 1208 6374
all 6375
all 6376
all 6377
spec 1238 1420 1251
spec 6378 1420 6379
spec 6371 54 6380
spec 6365 1420 6381
spec 6360 101 6382
mp 1189 6383 1257
mp 1918 6384 1985
mp 6330 6356 6385
mp 6293 6328 6386
mp 6253 6291 6387
+ 1059 2167
= 206 6389
+ 6389 0
= 5470 6391
imp 665 6392
imp 6390 6393
= 5495 11
imp 4008 6395
imp 229 6396
all 6397
+ 999 20
= 6399 11
imp 205 6400
imp 3579 6401
all 6402
all 6403
spec 212 21 350
spec 6404 101 6405
spec 6398 2160 6406
spec 6394 1768 6407
mp 2386 6408 2750
mp 1991 6409 2084
subst 6250 6251 6144 6388 6410
mp 6226 6249 6411
mp 1668 6412 1766
subst 6142 6145 3195 6225 6413
mp 6121 6141 6414
mp 1990 6415 2146
subst 6107 3196 3004 3340 6416
mp 6106 6120 6417
subst 6105 3005 1056 3179 6418
spec 215 5481 350
subst 6102 6103 1056 6419 6420
mp 6080 6101 6421
mp 2972 6422 3893
subst 5545 2761 1056 2971 6423
subst 5545 1056 5536 6079 6424
mp 5542 5543 6425
intro 6426
mp 5494 5540 6427
+ 5484 0
= 6429 5471
imp 6430 83
all 6431
imp 6432 83
+ 5501 0
= 6434 5496
imp 6435 83
all 6436
imp 6437 83
+ 5496 8
= 5507 6439
imp 6440 83
all 6441
imp 6442 83
imp 5465 6443
imp 6438 6444
+ 5657 0
= 6446 5519
imp 6447 83
all 6448
imp 6449 83
+ 5659 0
+ 5519 8
= 6451 6452
imp 6453 83
all 6454
imp 6455 83
imp 97 6456
imp 6450 6457
all 6458
+ 331 262
+ 6460 322
+ 6461 0
= 6462 101
imp 6463 83
all 6464
imp 6465 83
+ 6461 20
+ 6467 0
= 6468 124
imp 6469 83
all 6470
imp 6471 83
imp 97 6472
imp 6466 6473
all 6474
all 6475
spec 133 5535 350
spec 6476 5480 6477
spec 6459 9 6478
spec 6445 0 6479
+ 5483 0
= 6481 5470
imp 6482 83
all 6483
imp 6484 83
+ 5500 0
= 6486 5495
imp 6487 83
all 6488
imp 6489 83
= 247 8
imp 6491 83
all 6492
imp 6493 83
+ 5495 8
= 6434 6495
imp 6496 83
all 6497
imp 6498 83
imp 6494 6499
imp 6490 6500
+ 5656 0
= 6502 5518
imp 6503 83
all 6504
imp 6505 83
+ 5813 0
+ 5518 8
= 6507 6508
imp 6509 83
all 6510
imp 6511 83
imp 97 6512
imp 6506 6513
all 6514
+ 6460 0
= 6516 101
imp 6517 83
all 6518
imp 6519 83
+ 6460 20
+ 6521 0
= 6522 124
imp 6523 83
all 6524
imp 6525 83
imp 97 6526
imp 6520 6527
all 6528
all 6529
spec 133 5534 350
spec 6530 5479 6531
spec 6515 101 6532
spec 6501 116 6533
+ 124 0
= 6535 116
imp 6536 83
all 6537
imp 6538 83
= 247 206
imp 6540 83
all 6541
imp 6542 83
= 330 228
imp 6544 83
all 6545
imp 6546 83
= 123 8
imp 6548 83
all 6549
imp 6550 83
+ 228 8
= 6486 6552
imp 6553 83
all 6554
imp 6555 83
imp 6551 6556
imp 6547 6557
= 323 999
imp 6559 83
all 6560
imp 6561 83
= 3980 3969
imp 6563 83
all 6564
imp 6565 83
imp 97 6566
imp 6562 6567
all 6568
spec 4002 21 4003
spec 6569 28 6570
spec 6558 101 6571
= 116 21
spec 4009 21 4010
= 0 206
refl 21
law 6576
subst 6575 21 116 350 6577
mp 6573 6574 6578
mp 6543 6572 6579
imp 5321 6551
spec 99 28 350
spec 6581 101 6582
mp 180 6583 350
mp 6539 6580 6584
mp 6485 6534 6585
mp 285 6586 350
mp 6433 6480 6587
mp 171 6588 350
mp 5490 6428 6589
mp 5478 5482 6590
intro 6591
mp 200 5469 6592
intro 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
gen 6599
gen 6600
mp 293 5459 6601
intro 6602
mp 185 350 350
intro 6604
intro 6605
mp 187 350 6606
intro 6607
dne 6608
mp 106 6609 350
intro 6610
intro 6611
gen 6612
gen 6613
gen 6614
mp 281 6603 6615
intro 6616
= 11 224
imp 6618 83
all 6619
imp 6620 83
imp 6621 4008
imp 591 6622
spec 178 116 350
spec 6623 101 6624
s 116
+ 6626 0
= 6627 225
imp 6628 83
all 6629
imp 6630 83
imp 6631 83
+ 709 0
= 6633 8
imp 6634 83
all 6635
imp 6636 83
imp 6637 83
= 11 225
imp 6639 83
all 6640
imp 6641 83
imp 6638 6642
spec 202 101 350
spec 6643 116 6644
+ 322 124
+ 6646 224
+ 20 116
+ 6647 6648
+ 6649 225
s 6650
+ 6651 0
= 6652 6650
imp 6653 83
all 6654
imp 6655 83
+ 224 28
+ 6657 225
+ 6658 264
+ 6659 116
spec 148 6660 350
+ 206 224
+ 322 225
+ 6662 6663
+ 6664 8
+ 6665 6626
+ 6666 0
= 6667 6650
imp 6668 83
all 6669
imp 6670 83
= 6652 6666
imp 6672 83
all 6673
imp 6674 83
+ 331 122
+ 6676 322
+ 101 225
+ 6677 6678
+ 6679 224
s 6680
+ 6681 0
+ 228 322
+ 331 224
+ 6683 6684
+ 6685 20
+ 6686 709
= 6682 6687
imp 6688 83
all 6689
imp 6690 83
+ 6687 0
= 6692 8
imp 6693 83
all 6694
imp 6695 83
= 6682 8
imp 6697 83
all 6698
imp 6699 83
imp 6696 6700
imp 6691 6701
+ 324 4638
+ 6703 331
+ 116 224
+ 6704 6705
+ 6706 322
s 6707
+ 6708 0
= 6709 20
imp 6710 83
all 6711
imp 6712 83
= 6709 8
imp 6714 83
all 6715
imp 6716 83
imp 97 6717
imp 6713 6718
all 6719
+ 21 225
+ 6721 262
+ 6722 0
+ 6723 5460
s 6660
spec 114 6725 350
spec 6720 6724 6726
spec 6702 6660 6727
+ 6725 1
= 6729 6724
spec 6673 1 350
+ 6651 1
= 6732 0
+ 1049 2774
+ 1048 6734
+ 55 6735
= 0 6666
= 6666 0
+ 1049 5565
+ 1048 6739
+ 55 6740
+ 217 5566
+ 1059 6742
+ 51 6743
+ 6741 6744
+ 6740 6743
= 6746 6735
+ 1050 5576
+ 1049 6748
+ 1065 5577
+ 217 6750
+ 6749 6751
+ 1050 2787
+ 1049 6753
= 6752 6754
+ 55 6749
+ 51 6751
+ 6756 6757
+ 55 6754
= 6758 6759
imp 6755 6760
imp 1076 6761
+ 1051 5588
+ 1050 6763
+ 1077 2205
+ 1066 6765
+ 1065 6766
+ 6764 6767
= 6768 8
+ 55 6764
+ 51 6767
+ 6770 6771
= 6772 1115
imp 6769 6773
imp 1076 6774
all 6775
* 54 324
+ 6777 1
+ 1141 6778
+ 1121 6779
+ 1105 6780
+ 1077 6781
+ 1051 6782
* 1 324
+ 6784 54
+ 1812 6785
+ 1126 6786
+ 1100 6787
+ 1082 6788
+ 1066 6789
+ 6783 6790
= 6791 8
+ 55 6783
+ 51 6790
+ 6793 6794
= 6795 235
imp 6792 6796
imp 1120 6797
all 6798
all 6799
* 54 403
+ 6801 1
+ 6777 6802
+ 1141 6803
+ 1126 6804
+ 1100 6805
+ 1077 6806
+ 6807 101
= 6808 8
+ 55 6807
+ 6810 1149
= 6811 235
imp 6809 6812
imp 1120 6813
all 6814
all 6815
all 6816
spec 1165 6740 1178
spec 6817 6743 6818
spec 6800 54 6819
spec 6776 6735 6820
spec 6762 0 6821
mp 1076 6822 1184
+ 6739 6742
= 6824 6734
+ 6748 6750
= 6826 6753
+ 55 6748
+ 51 6750
+ 6828 6829
+ 55 6753
= 6830 6831
imp 6827 6832
imp 1076 6833
+ 6763 6766
= 6835 8
+ 55 6763
+ 51 6766
+ 6837 6838
= 6839 1115
imp 6836 6840
imp 1076 6841
all 6842
+ 6782 6789
= 6844 8
+ 55 6782
+ 51 6789
+ 6846 6847
= 6848 235
imp 6845 6849
imp 1120 6850
all 6851
all 6852
+ 6806 101
= 6854 8
+ 55 6806
+ 6856 1149
= 6857 235
imp 6855 6858
imp 1120 6859
all 6860
all 6861
all 6862
spec 1165 6739 1178
spec 6863 6742 6864
spec 6853 54 6865
spec 6843 6734 6866
spec 6834 8 6867
mp 1076 6868 1184
= 5567 2774
= 5578 2787
= 5582 2790
imp 6871 6872
imp 1076 6873
+ 5588 6765
= 6875 8
+ 51 6765
+ 5591 6877
= 6878 1115
imp 6876 6879
imp 1076 6880
all 6881
+ 6781 6788
= 6883 8
+ 55 6781
+ 51 6788
+ 6885 6886
= 6887 235
imp 6884 6888
imp 1120 6889
all 6890
all 6891
+ 6805 101
= 6893 8
+ 55 6805
+ 6895 1149
= 6896 235
imp 6894 6897
imp 1120 6898
all 6899
all 6900
all 6901
spec 1165 5565 1178
spec 6902 5566 6903
spec 6892 54 6904
spec 6882 2774 6905
spec 6874 20 6906
mp 1076 6907 1184
= 4142 2773
= 4149 2786
= 5620 2836
imp 6910 6911
imp 1189 6912
+ 3223 2205
= 6914 8
+ 55 2205
+ 5626 6916
= 6917 1115
imp 6915 6918
imp 1189 6919
all 6920
+ 6780 6787
= 6922 8
+ 51 6780
+ 55 6787
+ 6924 6925
= 6926 235
imp 6923 6927
imp 1208 6928
all 6929
all 6930
+ 6804 101
= 6932 8
+ 51 6804
+ 6934 1222
= 6935 235
imp 6933 6936
imp 1208 6937
all 6938
all 6939
all 6940
spec 1238 3017 1251
spec 6941 2176 6942
spec 6931 54 6943
spec 6921 2773 6944
spec 6913 101 6945
mp 1189 6946 1257
= 1270 2772
= 1279 2785
= 4171 2877
imp 6949 6950
imp 1076 6951
+ 1143 2204
= 6953 8
+ 3303 2299
= 6955 1115
imp 6954 6956
imp 1076 6957
all 6958
+ 6779 6786
= 6960 8
+ 55 6779
+ 51 6786
+ 6962 6963
= 6964 235
imp 6961 6965
imp 1120 6966
all 6967
all 6968
+ 6803 101
= 6970 8
+ 55 6803
+ 6972 1149
= 6973 235
imp 6971 6974
imp 1120 6975
all 6976
all 6977
all 6978
spec 1165 1102 1178
spec 6979 1107 6980
spec 6969 54 6981
spec 6959 2772 6982
spec 6952 116 6983
mp 1076 6984 1184
= 1316 2771
= 1325 2784
= 1329 2918
imp 6987 6988
imp 1076 6989
+ 1142 2203
= 6991 8
+ 1337 2338
= 6993 1115
imp 6992 6994
imp 1076 6995
all 6996
+ 6778 6785
= 6998 8
+ 55 6778
+ 51 6785
+ 7000 7001
= 7002 235
imp 6999 7003
imp 1120 7004
all 7005
all 7006
+ 6802 101
= 7008 8
+ 55 6802
+ 7010 1149
= 7011 235
imp 7009 7012
imp 1120 7013
all 7014
all 7015
all 7016
spec 1165 1101 1178
spec 7017 1106 7018
spec 7007 54 7019
spec 6997 2771 7020
spec 6990 225 7021
mp 1076 7022 1184
spec 1357 224 1380
mp 1076 7024 1184
mp 1189 7025 1257
mp 6986 7023 7026
mp 6948 6985 7027
mp 6909 6947 7028
mp 6870 6908 7029
mp 6825 6869 7030
mp 6747 6823 7031
= 5460 6744
= 6723 6741
+ 1048 6749
= 6665 7035
= 6626 0
+ 7035 0
= 6666 7038
imp 7037 7039
imp 7036 7040
= 6686 8
= 709 0
= 6687 11
imp 7043 7044
imp 7042 7045
all 7046
+ 999 331
+ 324 322
+ 7048 7049
+ 7050 101
= 7051 8
+ 7051 20
= 7053 11
imp 205 7054
imp 7052 7055
all 7056
all 7057
spec 212 6723 350
spec 7058 5460 7059
spec 7047 6741 7060
spec 7041 6744 7061
= 6665 0
+ 51 6740
+ 217 1789
+ 1059 7065
+ 55 7066
+ 7064 7067
+ 6740 7066
= 7069 6740
+ 1065 1801
+ 217 7071
+ 6749 7072
= 7073 6749
+ 51 6749
+ 55 7072
+ 7075 7076
= 7077 6756
imp 7074 7078
imp 1189 7079
+ 1105 2508
+ 1082 7081
+ 1066 7082
+ 1065 7083
+ 6764 7084
= 7085 8
+ 51 6764
+ 55 7084
+ 7087 7088
= 7089 1115
imp 7086 7090
imp 1189 7091
all 7092
+ 6784 1
+ 1812 7094
+ 1126 7095
+ 1105 7096
+ 1082 7097
+ 1066 7098
+ 6783 7099
= 7100 8
+ 51 6783
+ 55 7099
+ 7102 7103
= 7104 235
imp 7101 7105
imp 1208 7106
all 7107
all 7108
+ 51 6807
+ 7110 1222
= 7111 235
imp 6809 7112
imp 1208 7113
all 7114
all 7115
all 7116
spec 1238 6740 1251
spec 7117 7066 7118
spec 7109 54 7119
spec 7093 6740 7120
spec 7080 0 7121
mp 1189 7122 1257
+ 6739 7065
= 7124 6739
+ 6748 7071
= 7126 6748
+ 51 7071
+ 6828 7128
= 7129 6828
imp 7127 7130
imp 1076 7131
+ 6763 7083
= 7133 8
+ 51 7083
+ 6837 7135
= 7136 1115
imp 7134 7137
imp 1076 7138
all 7139
+ 6782 7098
= 7141 8
+ 51 7098
+ 6846 7143
= 7144 235
imp 7142 7145
imp 1120 7146
all 7147
all 7148
spec 6863 7065 6864
spec 7149 54 7150
spec 7140 6739 7151
spec 7132 8 7152
mp 1076 7153 1184
+ 5565 1789
= 7155 5565
+ 5576 1801
= 7157 5576
+ 5580 2791
= 7159 5580
imp 7158 7160
imp 1076 7161
+ 5588 7082
= 7163 8
+ 51 7082
+ 5591 7165
= 7166 1115
imp 7164 7167
imp 1076 7168
all 7169
+ 6781 7097
= 7171 8
+ 51 7097
+ 6885 7173
= 7174 235
imp 7172 7175
imp 1120 7176
all 7177
all 7178
spec 6902 1789 6903
spec 7179 54 7180
spec 7170 5565 7181
spec 7162 20 7182
mp 1076 7183 1184
= 3249 3017
= 3256 3027
+ 5618 1852
= 7187 5618
imp 7186 7188
imp 1498 7189
+ 3223 7081
= 7191 8
+ 51 7081
+ 5626 7193
= 7194 1512
imp 7192 7195
imp 1498 7196
all 7197
+ 6780 7096
= 7199 8
+ 51 7096
+ 6924 7201
= 7202 235
imp 7200 7203
imp 1517 7204
all 7205
all 7206
+ 6934 1149
= 7208 235
imp 6933 7209
imp 1517 7210
all 7211
all 7212
all 7213
spec 1545 3017 1546
spec 7214 1788 7215
spec 7207 1 7216
spec 7198 3017 7217
spec 7190 101 7218
mp 1498 7219 1552
= 3288 1102
= 3295 1123
= 3297 3101
imp 7222 7223
imp 1076 7224
+ 1143 2508
= 7226 8
+ 51 2508
+ 3303 7228
= 7229 1115
imp 7227 7230
imp 1076 7231
all 7232
+ 6779 7095
= 7234 8
+ 51 7095
+ 6962 7236
= 7237 235
imp 7235 7238
imp 1120 7239
all 7240
all 7241
spec 6979 1787 6980
spec 7242 54 7243
spec 7233 1102 7244
spec 7225 116 7245
mp 1076 7246 1184
= 1609 1101
= 1618 1122
= 3326 1327
imp 7249 7250
imp 1076 7251
+ 1142 1813
= 7253 8
+ 1337 2626
= 7255 1115
imp 7254 7256
imp 1076 7257
all 7258
+ 6778 7094
= 7260 8
+ 51 7094
+ 7000 7262
= 7263 235
imp 7261 7264
imp 1120 7265
all 7266
all 7267
spec 7017 1446 7018
spec 7268 54 7269
spec 7259 1101 7270
spec 7252 225 7271
mp 1076 7272 1184
spec 1646 224 1659
mp 1076 7274 1184
mp 1498 7275 1552
mp 7248 7273 7276
mp 7221 7247 7277
mp 7185 7220 7278
mp 7156 7184 7279
mp 7125 7154 7280
mp 7070 7123 7281
= 0 7067
= 6722 7064
+ 1059 6749
= 6664 7285
+ 7285 0
= 6665 7287
imp 93 7288
imp 7286 7289
= 6685 8
= 6686 11
imp 205 7292
imp 7291 7293
all 7294
= 7050 8
+ 7050 20
= 7297 11
imp 205 7298
imp 7296 7299
all 7300
all 7301
spec 212 6722 350
spec 7302 0 7303
spec 7295 7064 7304
spec 7290 7067 7305
= 6664 0
+ 1049 1449
+ 1048 7308
+ 51 7309
+ 217 5686
+ 1059 7311
+ 51 7312
+ 7310 7313
+ 7309 7312
= 7315 6740
+ 1050 1465
+ 1049 7317
+ 1065 5696
+ 217 7319
+ 7318 7320
= 7321 6749
+ 51 7318
+ 51 7320
+ 7323 7324
= 7325 7075
imp 7322 7326
imp 1498 7327
+ 1051 1816
+ 1050 7329
+ 1066 5707
+ 1065 7331
+ 7330 7332
= 7333 8
+ 51 7330
+ 51 7332
+ 7335 7336
= 7337 1512
imp 7334 7338
imp 1498 7339
all 7340
+ 1141 7094
+ 1126 7342
+ 1105 7343
+ 1077 7344
+ 1051 7345
+ 1812 6778
+ 1121 7347
+ 1105 7348
+ 1082 7349
+ 1066 7350
+ 7346 7351
= 7352 8
+ 51 7346
+ 51 7351
+ 7354 7355
= 7356 235
imp 7353 7357
imp 1517 7358
all 7359
all 7360
* 1 403
+ 7362 1
+ 6777 7363
+ 1812 7364
+ 1126 7365
+ 1100 7366
+ 1077 7367
+ 7368 101
= 7369 8
+ 51 7368
+ 7371 1149
= 7372 235
imp 7370 7373
imp 1517 7374
all 7375
all 7376
all 7377
spec 1545 7309 1546
spec 7378 7312 7379
spec 7361 1 7380
spec 7341 6740 7381
spec 7328 0 7382
mp 1498 7383 1552
+ 7308 7311
= 7385 6739
+ 7317 7319
= 7387 6748
+ 55 7317
+ 51 7319
+ 7389 7390
= 7391 6828
imp 7388 7392
imp 1076 7393
+ 7329 7331
= 7395 8
+ 55 7329
+ 51 7331
+ 7397 7398
= 7399 1115
imp 7396 7400
imp 1076 7401
all 7402
+ 7345 7350
= 7404 8
+ 55 7345
+ 51 7350
+ 7406 7407
= 7408 235
imp 7405 7409
imp 1120 7410
all 7411
all 7412
+ 7367 101
= 7414 8
+ 55 7367
+ 7416 1149
= 7417 235
imp 7415 7418
imp 1120 7419
all 7420
all 7421
all 7422
spec 1165 7308 1178
spec 7423 7311 7424
spec 7413 54 7425
spec 7403 6739 7426
spec 7394 8 7427
mp 1076 7428 1184
+ 1449 5686
= 7430 5565
+ 1465 5696
= 7432 5576
+ 51 5696
+ 1469 7434
= 7435 5580
imp 7433 7436
imp 1076 7437
+ 1816 5707
= 7439 8
+ 55 1816
+ 51 5707
+ 7441 7442
= 7443 1115
imp 7440 7444
imp 1076 7445
all 7446
+ 7344 7349
= 7448 8
+ 55 7344
+ 51 7349
+ 7450 7451
= 7452 235
imp 7449 7453
imp 1120 7454
all 7455
all 7456
+ 7366 101
= 7458 8
+ 55 7366
+ 7460 1149
= 7461 235
imp 7459 7462
imp 1120 7463
all 7464
all 7465
all 7466
spec 1165 1449 1178
spec 7467 5686 7468
spec 7457 54 7469
spec 7447 5565 7470
spec 7438 20 7471
mp 1076 7472 1184
+ 1448 5685
= 7474 3017
+ 1464 5695
= 7476 3027
+ 1521 5743
= 7478 5618
imp 7477 7479
imp 1498 7480
+ 1815 5706
= 7482 8
+ 1861 5752
= 7484 1512
imp 7483 7485
imp 1498 7486
all 7487
+ 7343 7348
= 7489 8
+ 51 7343
+ 51 7348
+ 7491 7492
= 7493 235
imp 7490 7494
imp 1517 7495
all 7496
all 7497
+ 7365 101
= 7499 8
+ 51 7365
+ 7501 1149
= 7502 235
imp 7500 7503
imp 1517 7504
all 7505
all 7506
all 7507
spec 1545 1448 1546
spec 7508 5685 7509
spec 7498 1 7510
spec 7488 3017 7511
spec 7481 101 7512
mp 1498 7513 1552
= 3481 1102
= 3489 1123
+ 1576 5776
= 7517 3101
imp 7516 7518
imp 1189 7519
+ 1814 1476
= 7521 8
+ 1903 5783
= 7523 1115
imp 7522 7524
imp 1189 7525
all 7526
+ 7342 7347
= 7528 8
+ 51 7342
+ 55 7347
+ 7530 7531
= 7532 235
imp 7529 7533
imp 1208 7534
all 7535
all 7536
+ 7364 101
= 7538 8
+ 51 7364
+ 7540 1222
= 7541 235
imp 7539 7542
imp 1208 7543
all 7544
all 7545
all 7546
spec 1238 1447 1251
spec 7547 1443 7548
spec 7537 54 7549
spec 7527 1102 7550
spec 7520 116 7551
mp 1189 7552 1257
= 3520 1101
= 3527 1122
= 3529 1327
imp 7555 7556
imp 1076 7557
+ 1813 1142
= 7559 8
+ 1945 1628
= 7561 1115
imp 7560 7562
imp 1076 7563
all 7564
+ 7094 6778
= 7566 8
+ 55 7094
+ 51 6778
+ 7568 7569
= 7570 235
imp 7567 7571
imp 1120 7572
all 7573
all 7574
+ 7363 101
= 7576 8
+ 55 7363
+ 7578 1149
= 7579 235
imp 7577 7580
imp 1120 7581
all 7582
all 7583
all 7584
spec 1165 1446 1178
spec 7585 1101 7586
spec 7575 54 7587
spec 7565 1101 7588
spec 7558 225 7589
mp 1076 7590 1184
spec 3543 224 3563
mp 1189 7592 1257
mp 1498 7593 1552
mp 7554 7591 7594
mp 7515 7553 7595
mp 7475 7514 7596
mp 7431 7473 7597
mp 7386 7429 7598
mp 7316 7384 7599
= 262 7313
= 6721 7310
+ 1059 7318
= 6662 7603
= 6663 0
+ 7603 0
= 6664 7606
imp 7605 7607
imp 7604 7608
= 6683 8
= 6684 0
= 6685 11
imp 7611 7612
imp 7610 7613
all 7614
= 7048 8
+ 7048 20
= 7617 11
imp 205 7618
imp 7616 7619
all 7620
all 7621
spec 212 6721 350
spec 7622 262 7623
spec 7615 7310 7624
spec 7609 7313 7625
= 6662 0
+ 1049 1789
+ 1048 7628
+ 51 7629
+ 217 1449
+ 1059 7631
+ 51 7632
+ 7630 7633
+ 7629 7632
= 7635 7309
+ 1050 1801
+ 1049 7637
+ 1065 1465
+ 217 7639
+ 7638 7640
= 7641 7318
+ 51 7638
+ 51 7640
+ 7643 7644
= 7645 7323
imp 7642 7646
imp 1498 7647
+ 1051 7082
+ 1050 7649
+ 1066 1816
+ 1065 7651
+ 7650 7652
= 7653 8
+ 51 7650
+ 51 7652
+ 7655 7656
= 7657 1512
imp 7654 7658
imp 1498 7659
all 7660
+ 1077 7097
+ 1051 7662
+ 1082 7344
+ 1066 7664
+ 7663 7665
= 7666 8
+ 51 7663
+ 51 7665
+ 7668 7669
= 7670 235
imp 7667 7671
imp 1517 7672
all 7673
all 7674
+ 6784 7363
+ 1812 7676
+ 1126 7677
+ 1100 7678
+ 1077 7679
+ 7680 101
= 7681 8
+ 51 7680
+ 7683 1149
= 7684 235
imp 7682 7685
imp 1517 7686
all 7687
all 7688
all 7689
spec 1545 7629 1546
spec 7690 7632 7691
spec 7675 1 7692
spec 7661 7309 7693
spec 7648 0 7694
mp 1498 7695 1552
+ 7628 7631
= 7697 7308
+ 7637 7639
= 7699 7317
+ 55 7637
+ 51 7639
+ 7701 7702
= 7703 7389
imp 7700 7704
imp 1076 7705
+ 7649 7651
= 7707 8
+ 55 7649
+ 51 7651
+ 7709 7710
= 7711 1115
imp 7708 7712
imp 1076 7713
all 7714
+ 7662 7664
= 7716 8
+ 55 7662
+ 51 7664
+ 7718 7719
= 7720 235
imp 7717 7721
imp 1120 7722
all 7723
all 7724
+ 7679 101
= 7726 8
+ 55 7679
+ 7728 1149
= 7729 235
imp 7727 7730
imp 1120 7731
all 7732
all 7733
all 7734
spec 1165 7628 1178
spec 7735 7631 7736
spec 7725 54 7737
spec 7715 7308 7738
spec 7706 8 7739
mp 1076 7740 1184
+ 1789 1449
= 7742 1449
+ 1801 1465
= 7744 1465
+ 1805 1804
= 7746 1469
imp 7745 7747
imp 1076 7748
+ 7082 1816
= 7750 8
+ 55 7082
+ 7752 1819
= 7753 1115
imp 7751 7754
imp 1076 7755
all 7756
+ 7097 7344
= 7758 8
+ 55 7097
+ 51 7344
+ 7760 7761
= 7762 235
imp 7759 7763
imp 1120 7764
all 7765
all 7766
+ 7678 101
= 7768 8
+ 55 7678
+ 7770 1149
= 7771 235
imp 7769 7772
imp 1120 7773
all 7774
all 7775
all 7776
spec 1165 1789 1178
spec 7777 1449 7778
spec 7767 54 7779
spec 7757 1449 7780
spec 7749 20 7781
mp 1076 7782 1184
+ 1788 1448
= 7784 1448
+ 1800 1464
= 7786 1464
+ 1852 1521
= 7788 1521
imp 7787 7789
imp 1498 7790
+ 7081 1815
= 7792 8
+ 7193 1861
= 7794 1512
imp 7793 7795
imp 1498 7796
all 7797
+ 7096 7343
= 7799 8
+ 7201 7491
= 7801 235
imp 7800 7802
imp 1517 7803
all 7804
all 7805
+ 7677 101
= 7807 8
+ 51 7677
+ 7809 1149
= 7810 235
imp 7808 7811
imp 1517 7812
all 7813
all 7814
all 7815
spec 1545 1788 1546
spec 7816 1448 7817
spec 7806 1 7818
spec 7798 1448 7819
spec 7791 101 7820
mp 1498 7821 1552
= 6337 1447
= 6344 1463
+ 1894 1576
= 7825 1576
imp 7824 7826
imp 1498 7827
+ 2508 1814
= 7829 8
+ 7228 1903
= 7831 1512
imp 7830 7832
imp 1498 7833
all 7834
+ 7095 7342
= 7836 8
+ 7236 7530
= 7838 235
imp 7837 7839
imp 1517 7840
all 7841
all 7842
+ 7676 101
= 7844 8
+ 51 7676
+ 7846 1149
= 7847 235
imp 7845 7848
imp 1517 7849
all 7850
all 7851
all 7852
spec 1545 1787 1546
spec 7853 1447 7854
spec 7843 1 7855
spec 7835 1447 7856
spec 7828 116 7857
mp 1498 7858 1552
= 1926 1446
= 1934 1462
= 6366 1621
imp 7861 7862
imp 1189 7863
+ 1813 1813
= 7865 8
+ 2626 1945
= 7867 1115
imp 7866 7868
imp 1189 7869
all 7870
+ 7094 7094
= 7872 8
+ 7262 7568
= 7874 235
imp 7873 7875
imp 1208 7876
all 7877
all 7878
+ 51 7363
+ 7880 1222
= 7881 235
imp 7577 7882
imp 1208 7883
all 7884
all 7885
all 7886
spec 1238 1446 1251
spec 7887 1446 7888
spec 7879 54 7889
spec 7871 1446 7890
spec 7864 225 7891
mp 1189 7892 1257
spec 1962 224 1982
mp 1498 7894 1552
mp 1498 7895 1552
mp 7860 7893 7896
mp 7823 7859 7897
mp 7785 7822 7898
mp 7743 7783 7899
mp 7698 7741 7900
mp 7636 7696 7901
= 225 7633
= 21 7630
+ 1059 7638
= 206 7905
+ 7905 0
= 6662 7907
imp 6234 7908
imp 7906 7909
= 322 0
= 6683 11
imp 7911 7912
imp 229 7913
all 7914
spec 6404 225 6405
spec 7915 7630 7916
spec 7910 7633 7917
+ 1059 7628
+ 51 7919
+ 1048 7065
+ 51 7921
+ 7920 7922
+ 7919 7921
= 7924 7629
+ 217 7637
+ 1049 7071
+ 7926 7927
= 7928 7638
+ 51 7926
+ 51 7927
+ 7930 7931
= 7932 7643
imp 7929 7933
imp 1498 7934
+ 1065 7649
+ 1050 7083
+ 7936 7937
= 7938 8
+ 51 7936
+ 51 7937
+ 7940 7941
= 7942 1512
imp 7939 7943
imp 1498 7944
all 7945
+ 1066 7662
+ 1051 7098
+ 7947 7948
= 7949 8
+ 51 7947
+ 51 7948
+ 7951 7952
= 7953 235
imp 7950 7954
imp 1517 7955
all 7956
all 7957
+ 1082 7679
+ 7959 101
= 7960 8
+ 51 7959
+ 7962 1149
= 7963 235
imp 7961 7964
imp 1517 7965
all 7966
all 7967
all 7968
spec 1545 7919 1546
spec 7969 7921 7970
spec 7958 1 7971
spec 7946 7629 7972
spec 7935 0 7973
mp 1498 7974 1552
+ 7628 7065
= 7976 7628
+ 7637 7071
= 7978 7637
+ 51 7637
+ 55 7071
+ 7980 7981
= 7982 7701
imp 7979 7983
imp 1189 7984
+ 7649 7083
= 7986 8
+ 51 7649
+ 55 7083
+ 7988 7989
= 7990 1115
imp 7987 7991
imp 1189 7992
all 7993
+ 7662 7098
= 7995 8
+ 51 7662
+ 55 7098
+ 7997 7998
= 7999 235
imp 7996 8000
imp 1208 8001
all 8002
all 8003
+ 51 7679
+ 8005 1222
= 8006 235
imp 7727 8007
imp 1208 8008
all 8009
all 8010
all 8011
spec 1238 7628 1251
spec 8012 7065 8013
spec 8004 54 8014
spec 7994 7628 8015
spec 7985 8 8016
mp 1189 8017 1257
+ 1789 1789
= 8019 1789
+ 1801 1801
= 8021 1801
+ 1805 2791
= 8023 1805
imp 8022 8024
imp 1076 8025
+ 7082 7082
= 8027 8
+ 7752 7165
= 8029 1115
imp 8028 8030
imp 1076 8031
all 8032
+ 7097 7097
= 8034 8
+ 7760 7173
= 8036 235
imp 8035 8037
imp 1120 8038
all 8039
all 8040
spec 7777 1789 7778
spec 8041 54 8042
spec 8033 1789 8043
spec 8026 20 8044
mp 1076 8045 1184
+ 1788 1788
= 8047 1788
+ 1800 1800
= 8049 1800
+ 1852 1852
= 8051 1852
imp 8050 8052
imp 1498 8053
+ 7081 7081
= 8055 8
+ 7193 7193
= 8057 1512
imp 8056 8058
imp 1498 8059
all 8060
+ 7096 7096
= 8062 8
+ 7201 7201
= 8064 235
imp 8063 8065
imp 1517 8066
all 8067
all 8068
spec 7816 1788 7817
spec 8069 1 8070
spec 8061 1788 8071
spec 8054 101 8072
mp 1498 8073 1552
= 2580 1787
= 2587 1799
+ 1894 1894
= 8077 1894
imp 8076 8078
imp 1498 8079
+ 2508 2508
= 8081 8
+ 7228 7228
= 8083 1512
imp 8082 8084
imp 1498 8085
all 8086
+ 7095 7095
= 8088 8
+ 7236 7236
= 8090 235
imp 8089 8091
imp 1517 8092
all 8093
all 8094
spec 7853 1787 7854
spec 8095 1 8096
spec 8087 1787 8097
spec 8080 116 8098
mp 1498 8099 1552
= 2620 1936
imp 7861 8101
imp 1498 8102
+ 2626 2626
= 8104 1512
imp 7866 8105
imp 1498 8106
all 8107
+ 7262 7262
= 8109 235
imp 7873 8110
imp 1517 8111
all 8112
all 8113
+ 7880 1149
= 8115 235
imp 7577 8116
imp 1517 8117
all 8118
all 8119
all 8120
spec 1545 1446 1546
spec 8121 1446 8122
spec 8114 1 8123
spec 8108 1446 8124
spec 8103 225 8125
mp 1498 8126 1552
mp 7860 8127 7896
mp 8075 8100 8128
mp 8048 8074 8129
mp 8020 8046 8130
mp 7977 8018 8131
mp 7925 7975 8132
= 8 7922
= 20 7920
+ 1059 7926
= 101 8136
+ 8136 0
= 206 8138
imp 205 8139
imp 8137 8140
spec 2657 7920 2660
spec 8141 7922 8142
= 0 8136
= 8136 0
+ 1 7919
+ 1 7926
= 8147 5
= 7926 0
+ 1 7628
+ 1 7637
= 8151 5
= 7637 0
+ 20 1789
+ 101 1801
= 8155 102
= 1801 0
+ 1 1788
+ 1 1800
= 8159 5
= 1800 0
+ 1 1787
+ 1 1799
= 8163 5
= 1799 0
+ 1 1446
+ 1 1462
= 8167 5
= 1462 0
= 1462 2
spec 52 224 350
refl 1446
law 8172
subst 8170 1105 1 8171 8173
subst 8169 1497 1 2036 8174
refl 8166
law 8176
subst 8168 1446 1 8175 8177
+ 0 1462
= 1799 8179
spec 52 225 350
refl 1787
law 8182
subst 8180 1082 1 8181 8183
subst 8165 8166 1497 8178 8184
subst 8165 1497 1 2036 8185
refl 8162
law 8187
subst 8164 1787 1 8186 8188
+ 0 1799
= 1800 8190
refl 1788
law 8192
subst 8191 1066 1 2038 8193
subst 8161 8162 1497 8189 8194
subst 8161 1497 1 2036 8195
refl 8158
law 8197
subst 8160 1788 1 8196 8198
+ 0 1800
= 1801 8200
refl 1789
law 8202
subst 8201 1065 1 1727 8203
subst 8157 8158 1497 8199 8204
subst 8157 1497 1 2036 8205
refl 8154
law 8207
subst 8156 1789 1 8206 8208
+ 0 1801
= 7637 8210
refl 7628
law 8212
subst 8211 1049 20 2685 8213
subst 8153 8154 2675 8209 8214
subst 8153 2675 20 2677 8215
refl 8150
law 8217
subst 8152 7628 20 8216 8218
+ 0 7637
= 7926 8220
refl 7919
law 8222
subst 8221 1059 1 1749 8223
subst 8149 8150 2665 8219 8224
subst 8149 2665 20 2666 8225
refl 8146
law 8227
subst 8148 7919 20 8226 8228
+ 0 7926
= 8136 8230
refl 7920
law 8232
subst 8231 51 1 1760 8233
subst 8145 8146 2665 8229 8234
subst 8145 2665 20 2666 8235
subst 8144 7920 20 8236 8233
mp 8135 8143 8237
+ 1059 7927
= 0 8239
= 8239 0
+ 1 7921
+ 1 7927
= 8243 5
= 7927 0
+ 8 7065
+ 20 7071
= 8247 28
= 7071 0
+ 1 1789
+ 1 1801
= 8251 5
refl 8250
law 8253
subst 8252 1789 1 8206 8254
= 7071 8210
refl 7065
law 8257
subst 8256 217 1 1738 8258
subst 8249 8250 1497 8255 8259
subst 8249 1497 1 2036 8260
refl 8246
law 8262
subst 8248 7065 1 8261 8263
+ 0 7071
= 7927 8265
refl 7921
law 8267
subst 8266 1048 8 2732 8268
subst 8245 8246 2722 8264 8269
subst 8245 2722 8 2724 8270
refl 8242
law 8272
subst 8244 7921 8 8271 8273
+ 0 7927
= 8239 8275
refl 7922
law 8277
subst 8276 51 1 1760 8278
subst 8241 8242 2716 8274 8279
subst 8241 2716 8 2717 8280
subst 8240 7922 8 8281 8278
mp 8134 8238 8282
subst 2390 7923 7630 8133 8283
mp 7904 7918 8284
+ 1059 7640
= 0 8286
= 8286 0
spec 6 225 350
+ 1 7632
+ 1 7640
= 8291 5
= 7640 0
+ 1 7631
+ 1 7639
= 8295 5
= 7639 0
+ 1 1449
+ 1 1465
= 8299 5
= 1465 0
+ 1 1448
+ 1 1464
= 8303 5
= 1464 0
+ 1 1447
+ 1 1463
= 8307 5
= 1463 0
+ 225 1
add0 225
law 8311
+ 225 1446
+ 224 1462
= 8314 330
refl 8313
law 8316
subst 8315 1446 1 8175 8317
= 1463 8179
spec 56 225 350
refl 1447
law 8321
subst 8319 1077 225 8320 8322
subst 8309 8313 8310 8318 8323
subst 8309 8310 225 8312 8324
refl 8306
law 8326
subst 8308 1447 225 8325 8327
+ 0 1463
= 1464 8329
refl 1448
law 8331
subst 8330 1066 1 2038 8332
subst 8305 8306 1239 8328 8333
subst 8305 1239 225 8289 8334
refl 8302
law 8336
subst 8304 1448 225 8335 8337
+ 0 1464
= 1465 8339
refl 1449
law 8341
subst 8340 1065 1 1727 8342
subst 8301 8302 1239 8338 8343
subst 8301 1239 225 8289 8344
refl 8298
law 8346
subst 8300 1449 225 8345 8347
+ 0 1465
= 7639 8349
refl 7631
law 8351
subst 8350 217 1 1738 8352
subst 8297 8298 1239 8348 8353
subst 8297 1239 225 8289 8354
refl 8294
law 8356
subst 8296 7631 225 8355 8357
+ 0 7639
= 7640 8359
refl 7632
law 8361
subst 8360 1059 1 1749 8362
subst 8293 8294 1239 8358 8363
subst 8293 1239 225 8289 8364
refl 8290
law 8366
subst 8292 7632 225 8365 8367
+ 0 7640
= 8286 8369
refl 7633
law 8371
subst 8370 51 1 1760 8372
subst 8288 8290 1239 8368 8373
subst 8288 1239 225 8289 8374
subst 8287 7633 225 8375 8372
mp 7903 8285 8376
subst 7627 7634 7310 7902 8377
mp 7602 7626 8378
+ 217 1445
+ 1059 8380
+ 51 8381
+ 217 2485
+ 1059 8383
+ 51 8384
+ 8382 8385
+ 8381 8384
= 8387 7312
+ 1065 1461
+ 217 8389
+ 1065 2496
+ 217 8391
+ 8390 8392
= 8393 7320
+ 51 8390
+ 51 8392
+ 8395 8396
= 8397 7324
imp 8394 8398
imp 1498 8399
+ 1066 1478
+ 1065 8401
+ 1066 2510
+ 1065 8403
+ 8402 8404
= 8405 8
+ 51 8402
+ 51 8404
+ 8407 8408
= 8409 1512
imp 8406 8410
imp 1498 8411
all 8412
+ 1126 7347
+ 1105 8414
+ 1082 8415
+ 1066 8416
+ 1121 7095
+ 1105 8418
+ 1082 8419
+ 1066 8420
+ 8417 8421
= 8422 8
+ 51 8417
+ 51 8421
+ 8424 8425
= 8426 235
imp 8423 8427
imp 1517 8428
all 8429
all 8430
+ 6784 6802
+ 1812 8432
+ 1126 8433
+ 1105 8434
+ 1082 8435
+ 8436 101
= 8437 8
+ 51 8436
+ 8439 1149
= 8440 235
imp 8438 8441
imp 1517 8442
all 8443
all 8444
all 8445
spec 1545 8381 1546
spec 8446 8384 8447
spec 8431 1 8448
spec 8413 7312 8449
spec 8400 0 8450
mp 1498 8451 1552
+ 8380 8383
= 8453 7311
+ 8389 8391
= 8455 7319
+ 51 8389
+ 51 8391
+ 8457 8458
= 8459 7390
imp 8456 8460
imp 1498 8461
+ 8401 8403
= 8463 8
+ 51 8401
+ 51 8403
+ 8465 8466
= 8467 1512
imp 8464 8468
imp 1498 8469
all 8470
+ 8416 8420
= 8472 8
+ 51 8416
+ 51 8420
+ 8474 8475
= 8476 235
imp 8473 8477
imp 1517 8478
all 8479
all 8480
+ 8435 101
= 8482 8
+ 51 8435
+ 8484 1149
= 8485 235
imp 8483 8486
imp 1517 8487
all 8488
all 8489
all 8490
spec 1545 8380 1546
spec 8491 8383 8492
spec 8481 1 8493
spec 8471 7311 8494
spec 8462 8 8495
mp 1498 8496 1552
= 5835 5686
= 5843 5696
+ 1468 2500
= 8500 7434
imp 8499 8501
imp 1498 8502
+ 1478 2510
= 8504 8
+ 1481 2513
= 8506 1512
imp 8505 8507
imp 1498 8508
all 8509
+ 8415 8419
= 8511 8
+ 51 8415
+ 51 8419
+ 8513 8514
= 8515 235
imp 8512 8516
imp 1517 8517
all 8518
all 8519
+ 8434 101
= 8521 8
+ 51 8434
+ 8523 1149
= 8524 235
imp 8522 8525
imp 1517 8526
all 8527
all 8528
all 8529
spec 1545 1445 1546
spec 8530 2485 8531
spec 8520 1 8532
spec 8510 5686 8533
spec 8503 20 8534
mp 1498 8535 1552
= 5865 5685
= 5872 5695
= 5874 5743
imp 8538 8539
imp 1498 8540
+ 1477 2509
= 8542 8
+ 1530 2558
= 8544 1512
imp 8543 8545
imp 1498 8546
all 8547
+ 8414 8418
= 8549 8
+ 51 8414
+ 51 8418
+ 8551 8552
= 8553 235
imp 8550 8554
imp 1517 8555
all 8556
all 8557
+ 8433 101
= 8559 8
+ 51 8433
+ 8561 1149
= 8562 235
imp 8560 8563
imp 1517 8564
all 8565
all 8566
all 8567
spec 1545 1444 1546
spec 8568 2178 8569
spec 8558 1 8570
spec 8548 5685 8571
spec 8541 101 8572
mp 1498 8573 1552
= 3787 1443
= 3794 1459
= 5893 5776
imp 8576 8577
imp 1189 8578
+ 1476 2508
= 8580 8
+ 1585 2597
= 8582 1115
imp 8581 8583
imp 1189 8584
all 8585
+ 7347 7095
= 8587 8
+ 51 7347
+ 55 7095
+ 8589 8590
= 8591 235
imp 8588 8592
imp 1208 8593
all 8594
all 8595
+ 8432 101
= 8597 8
+ 51 8432
+ 8599 1222
= 8600 235
imp 8598 8601
imp 1208 8602
all 8603
all 8604
all 8605
spec 1238 1443 1251
spec 8606 1787 8607
spec 8596 54 8608
spec 8586 1443 8609
spec 8579 116 8610
mp 1189 8611 1257
= 3816 1620
imp 7249 8613
imp 1498 8614
+ 1628 2626
= 8616 1512
imp 7254 8617
imp 1498 8618
all 8619
+ 7569 7262
= 8621 235
imp 7261 8622
imp 1517 8623
all 8624
all 8625
+ 51 6802
+ 8627 1149
= 8628 235
imp 7009 8629
imp 1517 8630
all 8631
all 8632
all 8633
spec 1545 1101 1546
spec 8634 1446 8635
spec 8626 1 8636
spec 8620 1101 8637
spec 8615 225 8638
mp 1498 8639 1552
mp 7248 8640 7276
mp 8575 8612 8641
mp 8537 8574 8642
mp 8498 8536 8643
mp 8454 8497 8644
mp 8388 8452 8645
= 116 8385
= 224 8382
+ 1059 8390
= 322 8649
+ 8649 0
= 6663 8651
imp 4008 8652
imp 8650 8653
= 331 8
= 6684 11
imp 6234 8656
imp 8655 8657
all 8658
= 324 8
= 325 11
imp 205 8661
imp 8660 8662
all 8663
all 8664
spec 212 224 350
spec 8665 116 8666
spec 8659 8382 8667
spec 8654 8385 8668
= 0 8649
= 8649 0
+ 1 224
spec 6 224 350
+ 1 8381
+ 1 8390
= 8675 5
= 8390 0
+ 1 8380
+ 1 8389
= 8679 5
= 8389 0
+ 1 1445
+ 1 1461
= 8683 5
= 1461 0
+ 1 1444
+ 1 1460
= 8687 5
= 1460 0
+ 1 1443
+ 1 1459
= 8691 5
= 1459 0
+ 1 1101
+ 1 1122
= 8695 5
= 1122 0
+ 224 1
add0 224
law 8699
= 1122 2
spec 56 224 350
refl 1101
law 8703
subst 8701 1100 224 8702 8704
subst 8697 8698 224 8700 8705
refl 8694
law 8707
subst 8696 1101 224 8706 8708
+ 0 1122
= 1459 8710
refl 1443
law 8712
subst 8711 1082 1 8181 8713
subst 8693 8694 8672 8709 8714
subst 8693 8672 224 8673 8715
refl 8690
law 8717
subst 8692 1443 224 8716 8718
+ 0 1459
= 1460 8720
refl 1444
law 8722
subst 8721 1066 1 2038 8723
subst 8689 8690 8672 8719 8724
subst 8689 8672 224 8673 8725
refl 8686
law 8727
subst 8688 1444 224 8726 8728
+ 0 1460
= 1461 8730
refl 1445
law 8732
subst 8731 1065 1 1727 8733
subst 8685 8686 8672 8729 8734
subst 8685 8672 224 8673 8735
refl 8682
law 8737
subst 8684 1445 224 8736 8738
+ 0 1461
= 8389 8740
refl 8380
law 8742
subst 8741 217 1 1738 8743
subst 8681 8682 8672 8739 8744
subst 8681 8672 224 8673 8745
refl 8678
law 8747
subst 8680 8380 224 8746 8748
+ 0 8389
= 8390 8750
refl 8381
law 8752
subst 8751 1059 1 1749 8753
subst 8677 8678 8672 8749 8754
subst 8677 8672 224 8673 8755
refl 8674
law 8757
subst 8676 8381 224 8756 8758
+ 0 8390
= 8649 8760
refl 8382
law 8762
subst 8761 51 1 1760 8763
subst 8671 8674 8672 8759 8764
subst 8671 8672 224 8673 8765
subst 8670 8382 224 8766 8763
mp 8648 8669 8767
+ 1059 8392
= 0 8769
= 8769 0
+ 1 8384
+ 1 8392
= 8773 5
= 8392 0
+ 1 8383
+ 1 8391
= 8777 5
= 8391 0
+ 1 2485
+ 1 2496
= 8781 5
= 2496 0
+ 1 2178
+ 1 2191
= 8785 5
= 2191 0
+ 116 1787
+ 225 1799
= 8789 247
refl 8788
law 8791
subst 8790 1787 1 8186 8792
= 2191 8190
refl 2178
law 8795
subst 8794 1051 116 1717 8796
subst 8787 8788 1713 8793 8797
subst 8787 1713 116 1715 8798
refl 8784
law 8800
subst 8786 2178 116 8799 8801
+ 0 2191
= 2496 8803
refl 2485
law 8805
subst 8804 1065 1 1727 8806
subst 8783 8784 1695 8802 8807
subst 8783 1695 116 1696 8808
refl 8780
law 8810
subst 8782 2485 116 8809 8811
+ 0 2496
= 8391 8813
refl 8383
law 8815
subst 8814 217 1 1738 8816
subst 8779 8780 1695 8812 8817
subst 8779 1695 116 1696 8818
refl 8776
law 8820
subst 8778 8383 116 8819 8821
+ 0 8391
= 8392 8823
refl 8384
law 8825
subst 8824 1059 1 1749 8826
subst 8775 8776 1695 8822 8827
subst 8775 1695 116 1696 8828
refl 8772
law 8830
subst 8774 8384 116 8829 8831
+ 0 8392
= 8769 8833
refl 8385
law 8835
subst 8834 51 1 1760 8836
subst 8771 8772 1695 8832 8837
subst 8771 1695 116 1696 8838
subst 8770 8385 116 8839 8836
mp 8647 8768 8840
subst 7605 8386 7313 8646 8841
mp 7601 8379 8842
subst 7307 7314 7064 7600 8843
mp 7284 7306 8844
+ 1048 7072
= 0 8846
= 8846 0
+ 0 7066
+ 8 7072
= 8850 11
= 7072 0
+ 1 7065
+ 1 7071
= 8854 5
refl 8853
law 8856
subst 8855 7065 1 8261 8857
= 7072 8265
refl 7066
law 8860
subst 8859 1059 1 1749 8861
subst 8852 8853 1497 8858 8862
subst 8852 1497 1 2036 8863
refl 8849
law 8865
subst 8851 7066 1 8864 8866
+ 0 7072
= 8846 8868
refl 7067
law 8870
subst 8869 55 0 2140 8871
subst 8848 8849 2 8867 8872
subst 8848 2 0 2090 8873
subst 8847 7067 0 8874 8871
mp 7283 8845 8875
subst 7063 7068 6741 7282 8876
mp 7034 7062 8877
+ 54 116
= 8879 0
+ 217 2177
+ 1059 8881
+ 51 8882
+ 217 2486
+ 1059 8884
+ 51 8885
+ 8883 8886
+ 8882 8885
= 8888 6743
+ 1065 2190
+ 217 8890
+ 1065 2497
+ 217 8892
+ 8891 8893
= 8894 6751
+ 51 8891
+ 51 8893
+ 8896 8897
= 8898 6757
imp 8895 8899
imp 1498 8900
+ 1066 2206
+ 1065 8902
+ 1077 7081
+ 1066 8904
+ 1065 8905
+ 8903 8906
= 8907 8
+ 51 8903
+ 51 8906
+ 8909 8910
= 8911 1512
imp 8908 8912
imp 1498 8913
all 8914
+ 1105 6787
+ 1082 8916
+ 1066 8917
+ 1100 7096
+ 1082 8919
+ 1066 8920
+ 8918 8921
= 8922 8
+ 51 8918
+ 51 8921
+ 8924 8925
= 8926 235
imp 8923 8927
imp 1517 8928
all 8929
all 8930
+ 7362 54
+ 6784 8932
+ 1812 8933
+ 1126 8934
+ 1105 8935
+ 1082 8936
+ 8937 101
= 8938 8
+ 51 8937
+ 8940 1149
= 8941 235
imp 8939 8942
imp 1517 8943
all 8944
all 8945
all 8946
spec 1545 8882 1546
spec 8947 8885 8948
spec 8931 1 8949
spec 8915 6743 8950
spec 8901 0 8951
mp 1498 8952 1552
+ 8881 8884
= 8954 6742
+ 8890 8892
= 8956 6750
+ 51 8890
+ 51 8892
+ 8958 8959
= 8960 6829
imp 8957 8961
imp 1498 8962
+ 8902 8905
= 8964 8
+ 51 8902
+ 51 8905
+ 8966 8967
= 8968 1512
imp 8965 8969
imp 1498 8970
all 8971
+ 8917 8920
= 8973 8
+ 51 8917
+ 51 8920
+ 8975 8976
= 8977 235
imp 8974 8978
imp 1517 8979
all 8980
all 8981
+ 8936 101
= 8983 8
+ 51 8936
+ 8985 1149
= 8986 235
imp 8984 8987
imp 1517 8988
all 8989
all 8990
all 8991
spec 1545 8881 1546
spec 8992 8884 8993
spec 8982 1 8994
spec 8972 6742 8995
spec 8963 8 8996
mp 1498 8997 1552
= 6018 5566
= 6025 5577
= 6027 5581
imp 9000 9001
imp 1498 9002
+ 2206 8904
= 9004 8
+ 51 8904
+ 2209 9006
= 9007 1512
imp 9005 9008
imp 1498 9009
all 9010
+ 8916 8919
= 9012 8
+ 51 8916
+ 51 8919
+ 9014 9015
= 9016 235
imp 9013 9017
imp 1517 9018
all 9019
all 9020
+ 8935 101
= 9022 8
+ 51 8935
+ 9024 1149
= 9025 235
imp 9023 9026
imp 1517 9027
all 9028
all 9029
all 9030
spec 1545 2177 1546
spec 9031 2486 9032
spec 9021 1 9033
spec 9011 5566 9034
spec 9003 20 9035
mp 1498 9036 1552
= 4238 2176
= 4245 2189
= 6047 5619
imp 9039 9040
imp 1189 9041
+ 2205 7081
= 9043 8
+ 55 7081
+ 2254 9045
= 9046 1115
imp 9044 9047
imp 1189 9048
all 9049
+ 6787 7096
= 9051 8
+ 51 6787
+ 55 7096
+ 9053 9054
= 9055 235
imp 9052 9056
imp 1208 9057
all 9058
all 9059
+ 8934 101
= 9061 8
+ 51 8934
+ 9063 1222
= 9064 235
imp 9062 9065
imp 1208 9066
all 9067
all 9068
all 9069
spec 1238 2176 1251
spec 9070 1788 9071
spec 9060 54 9072
spec 9050 2176 9073
spec 9042 101 9074
mp 1189 9075 1257
= 2278 1107
= 2287 1128
= 4275 2289
imp 9078 9079
imp 1498 9080
+ 2204 2508
= 9082 8
+ 2299 7228
= 9084 1512
imp 9083 9085
imp 1498 9086
all 9087
+ 6786 7095
= 9089 8
+ 6963 7236
= 9091 235
imp 9090 9092
imp 1517 9093
all 9094
all 9095
+ 8933 101
= 9097 8
+ 51 8933
+ 9099 1149
= 9100 235
imp 9098 9101
imp 1517 9102
all 9103
all 9104
all 9105
spec 1545 1107 1546
spec 9106 1787 9107
spec 9096 1 9108
spec 9088 1107 9109
spec 9081 116 9110
mp 1498 9111 1552
= 2321 1106
= 2328 1127
= 2330 1328
imp 9114 9115
imp 1498 9116
+ 2203 1813
= 9118 8
+ 2338 2626
= 9120 1512
imp 9119 9121
imp 1498 9122
all 9123
+ 6785 7094
= 9125 8
+ 7001 7262
= 9127 235
imp 9126 9128
imp 1517 9129
all 9130
all 9131
+ 8932 101
= 9133 8
+ 51 8932
+ 9135 1149
= 9136 235
imp 9134 9137
imp 1517 9138
all 9139
all 9140
all 9141
spec 1545 1106 1546
spec 9142 1446 9143
spec 9132 1 9144
spec 9124 1106 9145
spec 9117 225 9146
mp 1498 9147 1552
spec 2355 224 2378
mp 1498 9149 1552
mp 1076 9150 1184
mp 9113 9148 9151
mp 9077 9112 9152
mp 9038 9076 9153
mp 8999 9037 9154
mp 8955 8998 9155
mp 8889 8953 9156
= 101 8886
= 54 8883
+ 1059 8891
= 54 9160
+ 9160 0
= 8879 9162
imp 665 9163
imp 9161 9164
= 1166 11
imp 4008 9166
imp 2395 9167
all 9168
spec 2407 101 2408
spec 9169 8883 9170
spec 9165 8886 9171
= 54 8882
spec 2416 8882 2418
= 54 8881
spec 2422 8881 2428
= 54 2177
spec 2432 2177 2438
= 54 2176
spec 2442 2176 2448
= 54 1107
spec 2452 1107 2458
= 54 1106
= 54 2453
imp 2413 9184
+ 1126 0
= 8 9186
imp 93 9187
all 9188
spec 222 225 350
spec 9189 54 9190
spec 9185 1106 9191
= 54 9186
imp 2413 9193
+ 1812 0
= 8 9195
imp 93 9196
all 9197
spec 222 224 350
spec 9198 54 9199
spec 9194 54 9200
mp 2450 9201 2461
mp 9183 9192 9202
mp 9181 9182 9203
mp 9179 9180 9204
mp 9177 9178 9205
mp 9175 9176 9206
mp 9173 9174 9207
mp 9159 9172 9208
+ 1059 8893
= 0 9210
= 9210 0
+ 1 8885
+ 1 8893
= 9214 5
= 8893 0
+ 1 8884
+ 1 8892
= 9218 5
= 8892 0
+ 1 2486
+ 1 2497
= 9222 5
= 2497 0
+ 101 1788
+ 116 1800
= 9226 117
refl 9225
law 9228
subst 9227 1788 1 8196 9229
= 2497 8200
refl 2486
law 9232
subst 9231 1050 101 2048 9233
subst 9224 9225 2028 9230 9234
subst 9224 2028 101 2030 9235
refl 9221
law 9237
subst 9223 2486 101 9236 9238
+ 0 2497
= 8892 9240
refl 8884
law 9242
subst 9241 217 1 1738 9243
subst 9220 9221 1368 9239 9244
subst 9220 1368 101 2015 9245
refl 9217
law 9247
subst 9219 8884 101 9246 9248
+ 0 8892
= 8893 9250
refl 8885
law 9252
subst 9251 1059 1 1749 9253
subst 9216 9217 1368 9249 9254
subst 9216 1368 101 2015 9255
refl 9213
law 9257
subst 9215 8885 101 9256 9258
+ 0 8893
= 9210 9260
refl 8886
law 9262
subst 9261 51 1 1760 9263
subst 9212 9213 1368 9259 9264
subst 9212 1368 101 2015 9265
subst 9211 8886 101 9266 9263
mp 9158 9209 9267
subst 8880 8887 6744 9157 9268
spec 215 101 350
subst 7037 2366 6744 9269 9270
mp 7033 8878 9271
subst 6738 6745 6736 7032 9272
refl 6724
law 9274
subst 6737 6724 6736 9273 9275
+ 51 7066
+ 6736 9277
+ 6735 7066
= 9279 6735
+ 6754 7072
= 9281 6754
+ 51 7072
+ 6759 9283
= 9284 6759
imp 9282 9285
imp 1076 9286
+ 1051 2801
+ 1050 9288
+ 9289 7084
= 9290 8
+ 55 9289
+ 51 7084
+ 9292 9293
= 9294 1115
imp 9291 9295
imp 1076 9296
all 9297
+ 6777 54
+ 1141 9299
+ 1121 9300
+ 1100 9301
+ 1077 9302
+ 1051 9303
+ 9304 7099
= 9305 8
+ 55 9304
+ 51 7099
+ 9307 9308
= 9309 235
imp 9306 9310
imp 1120 9311
all 9312
all 9313
+ 6801 54
+ 6777 9315
+ 1141 9316
+ 1121 9317
+ 1100 9318
+ 1077 9319
+ 9320 101
= 9321 8
+ 55 9320
+ 9323 1149
= 9324 235
imp 9322 9325
imp 1120 9326
all 9327
all 9328
all 9329
spec 1165 6735 1178
spec 9330 7066 9331
spec 9314 54 9332
spec 9298 6735 9333
spec 9287 0 9334
mp 1076 9335 1184
+ 6734 7065
= 9337 6734
+ 6753 7071
= 9339 6753
+ 6831 7128
= 9341 6831
imp 9340 9342
imp 1076 9343
+ 9288 7083
= 9345 8
+ 55 9288
+ 9347 7135
= 9348 1115
imp 9346 9349
imp 1076 9350
all 9351
+ 9303 7098
= 9353 8
+ 55 9303
+ 9355 7143
= 9356 235
imp 9354 9357
imp 1120 9358
all 9359
all 9360
+ 9319 101
= 9362 8
+ 55 9319
+ 9364 1149
= 9365 235
imp 9363 9366
imp 1120 9367
all 9368
all 9369
all 9370
spec 1165 6734 1178
spec 9371 7065 9372
spec 9361 54 9373
spec 9352 6734 9374
spec 9344 8 9375
mp 1076 9376 1184
= 2775 2774
= 2788 2787
= 2792 2790
imp 9379 9380
imp 1076 9381
+ 2801 7082
= 9383 8
+ 2804 7165
= 9385 1115
imp 9384 9386
imp 1076 9387
all 9388
+ 9302 7097
= 9390 8
+ 55 9302
+ 9392 7173
= 9393 235
imp 9391 9394
imp 1120 9395
all 9396
all 9397
+ 9318 101
= 9399 8
+ 55 9318
+ 9401 1149
= 9402 235
imp 9400 9403
imp 1120 9404
all 9405
all 9406
all 9407
spec 1165 2774 1178
spec 9408 1789 9409
spec 9398 54 9410
spec 9389 2774 9411
spec 9382 20 9412
mp 1076 9413 1184
= 2826 2773
= 2834 2786
= 2837 2836
imp 9416 9417
imp 1076 9418
+ 2800 7081
= 9420 8
+ 2845 7193
= 9422 1115
imp 9421 9423
imp 1076 9424
all 9425
+ 9301 7096
= 9427 8
+ 55 9301
+ 9429 7201
= 9430 235
imp 9428 9431
imp 1120 9432
all 9433
all 9434
+ 9317 101
= 9436 8
+ 55 9317
+ 9438 1149
= 9439 235
imp 9437 9440
imp 1120 9441
all 9442
all 9443
all 9444
spec 1165 2773 1178
spec 9445 1788 9446
spec 9435 54 9447
spec 9426 2773 9448
spec 9419 101 9449
mp 1076 9450 1184
= 2867 2772
= 2875 2785
= 2878 2877
imp 9453 9454
imp 1076 9455
+ 2799 2508
= 9457 8
+ 2886 7228
= 9459 1115
imp 9458 9460
imp 1076 9461
all 9462
+ 9300 7095
= 9464 8
+ 55 9300
+ 9466 7236
= 9467 235
imp 9465 9468
imp 1120 9469
all 9470
all 9471
+ 9316 101
= 9473 8
+ 55 9316
+ 9475 1149
= 9476 235
imp 9474 9477
imp 1120 9478
all 9479
all 9480
all 9481
spec 1165 2772 1178
spec 9482 1787 9483
spec 9472 54 9484
spec 9463 2772 9485
spec 9456 116 9486
mp 1076 9487 1184
= 2908 2771
= 2916 2784
= 2919 2918
imp 9490 9491
imp 1076 9492
+ 2798 1813
= 9494 8
+ 2927 2626
= 9496 1115
imp 9495 9497
imp 1076 9498
all 9499
+ 9299 7094
= 9501 8
+ 55 9299
+ 9503 7262
= 9504 235
imp 9502 9505
imp 1120 9506
all 9507
all 9508
+ 9315 101
= 9510 8
+ 55 9315
+ 9512 1149
= 9513 235
imp 9511 9514
imp 1120 9515
all 9516
all 9517
all 9518
spec 1165 2771 1178
spec 9519 1446 9520
spec 9509 54 9521
spec 9500 2771 9522
spec 9493 225 9523
mp 1076 9524 1184
spec 2944 224 2964
mp 1076 9526 1184
mp 1076 9527 1184
mp 9489 9525 9528
mp 9452 9488 9529
mp 9415 9451 9530
mp 9378 9414 9531
mp 9338 9377 9532
mp 9280 9336 9533
= 1 9277
= 6725 6736
+ 1048 6754
= 6651 9537
+ 9537 0
= 6732 9539
imp 2976 9540
imp 9538 9541
= 6681 8
+ 6681 1
= 9544 11
imp 2976 9545
imp 9543 9546
all 9547
= 6708 8
+ 6708 20
= 9550 11
imp 205 9551
imp 9549 9552
all 9553
all 9554
spec 212 6725 350
spec 9555 1 9556
spec 9548 6736 9557
spec 9542 9277 9558
= 6651 0
+ 54 6660
+ 54 6650
= 9562 0
+ 1049 3018
+ 1048 9564
+ 55 9565
+ 8883 9566
+ 8882 9565
= 9568 6735
+ 1050 3028
+ 1049 9570
+ 8891 9571
= 9572 6754
+ 55 9571
+ 8896 9574
= 9575 6759
imp 9573 9576
imp 1189 9577
+ 1051 3224
+ 1050 9579
+ 8903 9580
= 9581 8
+ 55 9580
+ 8909 9583
= 9584 1115
imp 9582 9585
imp 1189 9586
all 9587
+ 1100 6780
+ 1077 9589
+ 1051 9590
+ 8918 9591
= 9592 8
+ 55 9591
+ 8924 9594
= 9595 235
imp 9593 9596
imp 1208 9597
all 9598
all 9599
+ 8940 1222
= 9601 235
imp 8939 9602
imp 1208 9603
all 9604
all 9605
all 9606
spec 1238 8882 1251
spec 9607 9565 9608
spec 9600 54 9609
spec 9588 6735 9610
spec 9578 0 9611
mp 1189 9612 1257
+ 8881 9564
= 9614 6734
+ 8890 9570
= 9616 6753
+ 55 9570
+ 8958 9618
= 9619 6831
imp 9617 9620
imp 1189 9621
+ 8902 9579
= 9623 8
+ 55 9579
+ 8966 9625
= 9626 1115
imp 9624 9627
imp 1189 9628
all 9629
+ 8917 9590
= 9631 8
+ 55 9590
+ 8975 9633
= 9634 235
imp 9632 9635
imp 1208 9636
all 9637
all 9638
+ 8985 1222
= 9640 235
imp 8984 9641
imp 1208 9642
all 9643
all 9644
all 9645
spec 1238 8881 1251
spec 9646 9564 9647
spec 9639 54 9648
spec 9630 6734 9649
spec 9622 8 9650
mp 1189 9651 1257
= 3019 2774
= 3029 2787
= 3032 2790
imp 9654 9655
imp 1189 9656
+ 2206 3224
= 9658 8
+ 55 3224
+ 2209 9660
= 9661 1115
imp 9659 9662
imp 1189 9663
all 9664
+ 8916 9589
= 9666 8
+ 55 9589
+ 9014 9668
= 9669 235
imp 9667 9670
imp 1208 9671
all 9672
all 9673
+ 9024 1222
= 9675 235
imp 9023 9676
imp 1208 9677
all 9678
all 9679
all 9680
spec 1238 2177 1251
spec 9681 3018 9682
spec 9674 54 9683
spec 9665 2774 9684
spec 9657 20 9685
mp 1189 9686 1257
= 3060 2773
= 3068 2786
= 3071 2836
imp 9689 9690
imp 1189 9691
+ 2205 3223
= 9693 8
+ 2254 3266
= 9695 1115
imp 9694 9696
imp 1189 9697
all 9698
+ 6787 6780
= 9700 8
+ 55 6780
+ 9053 9702
= 9703 235
imp 9701 9704
imp 1208 9705
all 9706
all 9707
spec 9070 3017 9071
spec 9708 54 9709
spec 9699 2773 9710
spec 9692 101 9711
mp 1189 9712 1257
= 3091 2772
= 3099 2785
= 3102 2877
imp 9715 9716
imp 1189 9717
+ 2204 1143
= 9719 8
+ 2299 3303
= 9721 1115
imp 9720 9722
imp 1189 9723
all 9724
+ 6786 6779
= 9726 8
+ 6963 6962
= 9728 235
imp 9727 9729
imp 1208 9730
all 9731
all 9732
+ 9099 1222
= 9734 235
imp 9098 9735
imp 1208 9736
all 9737
all 9738
all 9739
spec 1238 1107 1251
spec 9740 1102 9741
spec 9733 54 9742
spec 9725 2772 9743
spec 9718 116 9744
mp 1189 9745 1257
= 3121 2771
= 3128 2784
= 3130 2918
imp 9748 9749
imp 1189 9750
+ 2203 1142
= 9752 8
+ 2338 1337
= 9754 1115
imp 9753 9755
imp 1189 9756
all 9757
+ 6785 6778
= 9759 8
+ 7001 7000
= 9761 235
imp 9760 9762
imp 1208 9763
all 9764
all 9765
+ 9135 1222
= 9767 235
imp 9134 9768
imp 1208 9769
all 9770
all 9771
all 9772
spec 1238 1106 1251
spec 9773 1101 9774
spec 9766 54 9775
spec 9758 2771 9776
spec 9751 225 9777
mp 1189 9778 1257
spec 3152 224 3172
mp 1189 9780 1257
mp 1076 9781 1184
mp 9747 9779 9782
mp 9714 9746 9783
mp 9688 9713 9784
mp 9653 9687 9785
mp 9615 9652 9786
mp 9569 9613 9787
= 6660 9566
= 6650 0
= 9562 9162
imp 9790 9791
imp 9161 9792
= 6680 0
+ 54 6680
= 9795 11
imp 9794 9796
imp 2395 9797
all 9798
spec 2407 6660 2408
spec 9799 8883 9800
spec 9793 9566 9801
mp 9159 9802 9208
+ 1050 1103
+ 1049 9804
+ 1048 9805
+ 55 9806
+ 9807 8385
+ 9806 8384
= 9809 9565
+ 1051 1124
+ 1050 9811
+ 1049 9812
+ 9813 8392
= 9814 9571
+ 55 9813
+ 9816 8396
= 9817 9574
imp 9815 9818
imp 1076 9819
+ 1077 1144
+ 1051 9821
+ 1050 9822
+ 9823 8404
= 9824 8
+ 55 9823
+ 9826 8408
= 9827 1115
imp 9825 9828
imp 1076 9829
all 9830
+ 1126 6779
+ 1100 9832
+ 1077 9833
+ 1051 9834
+ 9835 8421
= 9836 8
+ 55 9835
+ 9838 8425
= 9839 235
imp 9837 9840
imp 1120 9841
all 9842
all 9843
+ 1812 6803
+ 1121 9845
+ 1100 9846
+ 1077 9847
+ 9848 101
= 9849 8
+ 55 9848
+ 9851 1149
= 9852 235
imp 9850 9853
imp 1120 9854
all 9855
all 9856
all 9857
spec 1165 9806 1178
spec 9858 8384 9859
spec 9844 54 9860
spec 9831 9565 9861
spec 9820 0 9862
mp 1076 9863 1184
+ 9805 8383
= 9865 9564
+ 9812 8391
= 9867 9570
+ 55 9812
+ 9869 8458
= 9870 9618
imp 9868 9871
imp 1076 9872
+ 9822 8403
= 9874 8
+ 55 9822
+ 9876 8466
= 9877 1115
imp 9875 9878
imp 1076 9879
all 9880
+ 9834 8420
= 9882 8
+ 55 9834
+ 9884 8475
= 9885 235
imp 9883 9886
imp 1120 9887
all 9888
all 9889
+ 9847 101
= 9891 8
+ 55 9847
+ 9893 1149
= 9894 235
imp 9892 9895
imp 1120 9896
all 9897
all 9898
all 9899
spec 1165 9805 1178
spec 9900 8383 9901
spec 9890 54 9902
spec 9881 9564 9903
spec 9873 8 9904
mp 1076 9905 1184
+ 9804 2485
= 9907 3018
+ 9811 2496
= 9909 3028
+ 55 9811
+ 9911 2500
= 9912 3031
imp 9910 9913
imp 1076 9914
+ 9821 2510
= 9916 8
+ 55 9821
+ 9918 2513
= 9919 1115
imp 9917 9920
imp 1076 9921
all 9922
+ 9833 8419
= 9924 8
+ 55 9833
+ 9926 8514
= 9927 235
imp 9925 9928
imp 1120 9929
all 9930
all 9931
+ 9846 101
= 9933 8
+ 55 9846
+ 9935 1149
= 9936 235
imp 9934 9937
imp 1120 9938
all 9939
all 9940
all 9941
spec 1165 9804 1178
spec 9942 2485 9943
spec 9932 54 9944
spec 9923 3018 9945
spec 9915 20 9946
mp 1076 9947 1184
= 4391 3017
= 4398 3027
+ 55 1124
+ 9951 2548
= 9952 3070
imp 9950 9953
imp 1076 9954
+ 1144 2509
= 9956 8
+ 55 1144
+ 9958 2558
= 9959 1115
imp 9957 9960
imp 1076 9961
all 9962
+ 9832 8418
= 9964 8
+ 55 9832
+ 9966 8552
= 9967 235
imp 9965 9968
imp 1120 9969
all 9970
all 9971
+ 9845 101
= 9973 8
+ 55 9845
+ 9975 1149
= 9976 235
imp 9974 9977
imp 1120 9978
all 9979
all 9980
all 9981
spec 1165 1103 1178
spec 9982 2178 9983
spec 9972 54 9984
spec 9963 3017 9985
spec 9955 101 9986
mp 1076 9987 1184
= 4420 3101
imp 7222 9989
imp 1189 9990
+ 1291 2597
= 9992 1115
imp 7227 9993
imp 1189 9994
all 9995
+ 51 6779
+ 9997 8590
= 9998 235
imp 7235 9999
imp 1208 10000
all 10001
all 10002
+ 51 6803
+ 10004 1222
= 10005 235
imp 6971 10006
imp 1208 10007
all 10008
all 10009
all 10010
spec 1238 1102 1251
spec 10011 1787 10012
spec 10003 54 10013
spec 9996 1102 10014
spec 9991 116 10015
mp 1189 10016 1257
mp 7221 10017 7277
mp 9949 9988 10018
mp 9908 9948 10019
mp 9866 9906 10020
mp 9810 9864 10021
= 6659 9807
+ 1048 9813
= 6649 10024
+ 10024 0
= 6650 10026
imp 4008 10027
imp 10025 10028
= 6679 8
= 6680 11
imp 6234 10031
imp 10030 10032
all 10033
= 6706 8
+ 6706 20
= 10036 11
imp 205 10037
imp 10035 10038
all 10039
all 10040
spec 212 6659 350
spec 10041 116 10042
spec 10034 9807 10043
spec 10029 8385 10044
= 6649 0
+ 1049 1104
+ 1059 10047
+ 55 10048
+ 1048 8884
+ 51 10050
+ 10049 10051
+ 10048 10050
= 10053 9806
+ 1050 1125
+ 217 10055
+ 1049 8892
+ 10056 10057
= 10058 9813
+ 55 10056
+ 51 10057
+ 10060 10061
= 10062 9816
imp 10059 10063
imp 1076 10064
+ 1051 1145
+ 1065 10066
+ 1050 8905
+ 10067 10068
= 10069 8
+ 55 10067
+ 51 10068
+ 10071 10072
= 10073 1115
imp 10070 10074
imp 1076 10075
all 10076
+ 1105 9832
+ 1077 10078
+ 1066 10079
+ 1051 8920
+ 10080 10081
= 10082 8
+ 55 10080
+ 51 10081
+ 10084 10085
= 10086 235
imp 10083 10087
imp 1120 10088
all 10089
all 10090
+ 1126 9845
+ 1100 10092
+ 1082 10093
+ 10094 101
= 10095 8
+ 55 10094
+ 10097 1149
= 10098 235
imp 10096 10099
imp 1120 10100
all 10101
all 10102
all 10103
spec 1165 10048 1178
spec 10104 10050 10105
spec 10091 54 10106
spec 10077 9806 10107
spec 10065 0 10108
mp 1076 10109 1184
+ 10047 8884
= 10111 9805
+ 10055 8892
= 10113 9812
+ 51 10055
+ 55 8892
+ 10115 10116
= 10117 9869
imp 10114 10118
imp 1189 10119
+ 10066 8905
= 10121 8
+ 51 10066
+ 55 8905
+ 10123 10124
= 10125 1115
imp 10122 10126
imp 1189 10127
all 10128
+ 10079 8920
= 10130 8
+ 51 10079
+ 55 8920
+ 10132 10133
= 10134 235
imp 10131 10135
imp 1208 10136
all 10137
all 10138
+ 10093 101
= 10140 8
+ 51 10093
+ 10142 1222
= 10143 235
imp 10141 10144
imp 1208 10145
all 10146
all 10147
all 10148
spec 1238 10047 1251
spec 10149 8884 10150
spec 10139 54 10151
spec 10129 9805 10152
spec 10120 8 10153
mp 1189 10154 1257
+ 1104 2486
= 10156 9804
+ 1125 2497
= 10158 9811
+ 1133 2501
= 10160 9911
imp 10159 10161
imp 1076 10162
+ 1145 8904
= 10164 8
+ 1148 9006
= 10166 1115
imp 10165 10167
imp 1076 10168
all 10169
+ 10078 8919
= 10171 8
+ 55 10078
+ 10173 9015
= 10174 235
imp 10172 10175
imp 1120 10176
all 10177
all 10178
+ 10092 101
= 10180 8
+ 55 10092
+ 10182 1149
= 10183 235
imp 10181 10184
imp 1120 10185
all 10186
all 10187
all 10188
spec 1165 1104 1178
spec 10189 2486 10190
spec 10179 54 10191
spec 10170 9804 10192
spec 10163 20 10193
mp 1076 10194 1184
+ 1103 1788
= 10196 1103
+ 1124 1800
= 10198 1124
+ 1211 2549
= 10200 9951
imp 10199 10201
imp 1189 10202
+ 1144 7081
= 10204 8
+ 1221 9045
= 10206 1115
imp 10205 10207
imp 1189 10208
all 10209
+ 9832 7096
= 10211 8
+ 51 9832
+ 10213 9054
= 10214 235
imp 10212 10215
imp 1208 10216
all 10217
all 10218
+ 51 9845
+ 10220 1222
= 10221 235
imp 9974 10222
imp 1208 10223
all 10224
all 10225
all 10226
spec 1238 1103 1251
spec 10227 1788 10228
spec 10219 54 10229
spec 10210 1103 10230
spec 10203 101 10231
mp 1189 10232 1257
+ 1281 1894
= 10234 1281
imp 7222 10235
imp 1498 10236
+ 1291 7228
= 10238 1512
imp 7227 10239
imp 1498 10240
all 10241
+ 9997 7236
= 10243 235
imp 7235 10244
imp 1517 10245
all 10246
all 10247
+ 10004 1149
= 10249 235
imp 6971 10250
imp 1517 10251
all 10252
all 10253
all 10254
spec 1545 1102 1546
spec 10255 1787 10256
spec 10248 1 10257
spec 10242 1102 10258
spec 10237 116 10259
mp 1498 10260 1552
mp 7221 10261 7277
mp 10197 10233 10262
mp 10157 10195 10263
mp 10112 10155 10264
mp 10054 10110 10265
= 264 10051
= 6658 10049
+ 1048 10056
= 6647 10269
= 6648 0
+ 10269 0
= 6649 10272
imp 10271 10273
imp 10270 10274
= 6677 8
= 6678 0
= 6679 11
imp 10277 10278
imp 10276 10279
all 10280
= 6704 8
+ 6704 20
= 10283 11
imp 205 10284
imp 10282 10285
all 10286
all 10287
spec 212 6658 350
spec 10288 264 10289
spec 10281 10049 10290
spec 10275 10051 10291
= 6647 0
+ 1049 1445
+ 1059 10294
+ 55 10295
+ 10296 7633
+ 10295 7632
= 10298 10048
+ 1050 1461
+ 217 10300
+ 10301 7640
= 10302 10056
+ 55 10301
+ 10304 7644
= 10305 10060
imp 10303 10306
imp 1076 10307
+ 1051 1478
+ 1065 10309
+ 10310 7652
= 10311 8
+ 55 10310
+ 10313 7656
= 10314 1115
imp 10312 10315
imp 1076 10316
all 10317
+ 1077 8415
+ 1066 10319
+ 10320 7665
= 10321 8
+ 55 10320
+ 10323 7669
= 10324 235
imp 10322 10325
imp 1120 10326
all 10327
all 10328
+ 1100 8434
+ 1082 10330
+ 10331 101
= 10332 8
+ 55 10331
+ 10334 1149
= 10335 235
imp 10333 10336
imp 1120 10337
all 10338
all 10339
all 10340
spec 1165 10295 1178
spec 10341 7632 10342
spec 10329 54 10343
spec 10318 10048 10344
spec 10308 0 10345
mp 1076 10346 1184
+ 10294 7631
= 10348 10047
+ 10300 7639
= 10350 10055
+ 51 10300
+ 10352 7702
= 10353 10115
imp 10351 10354
imp 1498 10355
+ 10309 7651
= 10357 8
+ 51 10309
+ 10359 7710
= 10360 1512
imp 10358 10361
imp 1498 10362
all 10363
+ 10319 7664
= 10365 8
+ 51 10319
+ 10367 7719
= 10368 235
imp 10366 10369
imp 1517 10370
all 10371
all 10372
+ 10330 101
= 10374 8
+ 51 10330
+ 10376 1149
= 10377 235
imp 10375 10378
imp 1517 10379
all 10380
all 10381
all 10382
spec 1545 10294 1546
spec 10383 7631 10384
spec 10373 1 10385
spec 10364 10047 10386
spec 10356 8 10387
mp 1498 10388 1552
= 1450 1104
= 1466 1125
+ 55 1461
+ 10392 1804
= 10393 1133
imp 10391 10394
imp 1076 10395
+ 1478 1816
= 10397 8
+ 55 1478
+ 10399 1819
= 10400 1115
imp 10398 10401
imp 1076 10402
all 10403
+ 8415 7344
= 10405 8
+ 55 8415
+ 10407 7761
= 10408 235
imp 10406 10409
imp 1120 10410
all 10411
all 10412
+ 55 8434
+ 10414 1149
= 10415 235
imp 8522 10416
imp 1120 10417
all 10418
all 10419
all 10420
spec 1165 1445 1178
spec 10421 1449 10422
spec 10413 54 10423
spec 10404 1104 10424
spec 10396 20 10425
mp 1076 10426 1184
= 1507 1103
= 1518 1124
= 1522 1211
imp 10429 10430
imp 1498 10431
+ 1477 1815
= 10433 8
+ 1530 1861
= 10435 1512
imp 10434 10436
imp 1498 10437
all 10438
+ 8414 7343
= 10440 8
+ 8551 7491
= 10442 235
imp 10441 10443
imp 1517 10444
all 10445
all 10446
spec 8568 1448 8569
spec 10447 1 10448
spec 10439 1103 10449
spec 10432 101 10450
mp 1498 10451 1552
= 1564 1102
= 1573 1123
= 1577 1281
imp 10454 10455
imp 1498 10456
+ 1476 1814
= 10458 8
+ 1585 1903
= 10460 1512
imp 10459 10461
imp 1498 10462
all 10463
+ 7347 7342
= 10465 8
+ 8589 7530
= 10467 235
imp 10466 10468
imp 1517 10469
all 10470
all 10471
+ 8599 1149
= 10473 235
imp 8598 10474
imp 1517 10475
all 10476
all 10477
all 10478
spec 1545 1443 1546
spec 10479 1447 10480
spec 10472 1 10481
spec 10464 1102 10482
spec 10457 116 10483
mp 1498 10484 1552
= 1622 1327
imp 7249 10486
imp 1189 10487
+ 1628 1945
= 10489 1115
imp 7254 10490
imp 1189 10491
all 10492
+ 7569 7568
= 10494 235
imp 7261 10495
imp 1208 10496
all 10497
all 10498
+ 8627 1222
= 10500 235
imp 7009 10501
imp 1208 10502
all 10503
all 10504
all 10505
spec 1238 1101 1251
spec 10506 1446 10507
spec 10499 54 10508
spec 10493 1101 10509
spec 10488 225 10510
mp 1189 10511 1257
mp 7248 10512 7276
mp 10453 10485 10513
mp 10428 10452 10514
mp 10390 10427 10515
mp 10349 10389 10516
mp 10299 10347 10517
= 6657 10296
+ 1048 10301
= 6646 10520
+ 10520 0
= 6647 10522
imp 6234 10523
imp 10521 10524
= 6676 8
= 6677 11
imp 7911 10527
imp 10526 10528
all 10529
= 6703 8
+ 6703 20
= 10532 11
imp 205 10533
imp 10531 10534
all 10535
all 10536
spec 212 6657 350
spec 10537 225 10538
spec 10530 10296 10539
spec 10525 7633 10540
= 6646 0
+ 55 7919
+ 8382 10543
+ 8381 7919
= 10545 10295
+ 8390 7926
= 10547 10301
+ 55 7926
+ 8395 10549
= 10550 10304
imp 10548 10551
imp 1189 10552
+ 8402 7936
= 10554 8
+ 55 7936
+ 8407 10556
= 10557 1115
imp 10555 10558
imp 1189 10559
all 10560
+ 8417 7947
= 10562 8
+ 55 7947
+ 8424 10564
= 10565 235
imp 10563 10566
imp 1208 10567
all 10568
all 10569
+ 8439 1222
= 10571 235
imp 8438 10572
imp 1208 10573
all 10574
all 10575
all 10576
spec 1238 8381 1251
spec 10577 7919 10578
spec 10570 54 10579
spec 10561 10295 10580
spec 10553 0 10581
mp 1189 10582 1257
+ 8380 7628
= 10584 10294
+ 8389 7637
= 10586 10300
+ 8457 7980
= 10588 10352
imp 10587 10589
imp 1498 10590
+ 8401 7649
= 10592 8
+ 8465 7988
= 10594 1512
imp 10593 10595
imp 1498 10596
all 10597
+ 8416 7662
= 10599 8
+ 8474 7997
= 10601 235
imp 10600 10602
imp 1517 10603
all 10604
all 10605
spec 8491 7628 8492
spec 10606 1 10607
spec 10598 10294 10608
spec 10591 8 10609
mp 1498 10610 1552
+ 1445 1789
= 10612 1445
+ 1461 1801
= 10614 1461
+ 1468 1805
= 10616 10392
imp 10615 10617
imp 1189 10618
+ 1478 7082
= 10620 8
+ 1481 7752
= 10622 1115
imp 10621 10623
imp 1189 10624
all 10625
+ 8415 7097
= 10627 8
+ 8513 7760
= 10629 235
imp 10628 10630
imp 1208 10631
all 10632
all 10633
+ 8523 1222
= 10635 235
imp 8522 10636
imp 1208 10637
all 10638
all 10639
all 10640
spec 1238 1445 1251
spec 10641 1789 10642
spec 10634 54 10643
spec 10626 1445 10644
spec 10619 20 10645
mp 1189 10646 1257
= 3751 1444
= 3758 1460
+ 1520 1852
= 10650 1520
imp 10649 10651
imp 1498 10652
+ 1477 7081
= 10654 8
+ 1530 7193
= 10656 1512
imp 10655 10657
imp 1498 10658
all 10659
+ 8414 7096
= 10661 8
+ 8551 7201
= 10663 235
imp 10662 10664
imp 1517 10665
all 10666
all 10667
spec 8568 1788 8569
spec 10668 1 10669
spec 10660 1444 10670
spec 10653 101 10671
mp 1498 10672 1552
= 3796 1575
imp 8576 10674
imp 1498 10675
+ 1585 7228
= 10677 1512
imp 8581 10678
imp 1498 10679
all 10680
+ 8589 7236
= 10682 235
imp 8588 10683
imp 1517 10684
all 10685
all 10686
spec 10479 1787 10480
spec 10687 1 10688
spec 10681 1443 10689
spec 10676 116 10690
mp 1498 10691 1552
mp 8575 10692 8641
mp 10648 10673 10693
mp 10613 10647 10694
mp 10585 10611 10695
mp 10546 10583 10696
= 28 10543
= 6646 8651
imp 5321 10699
imp 8650 10700
= 6676 11
imp 5325 10702
imp 8655 10703
all 10704
spec 8665 28 8666
spec 10705 8382 10706
spec 10701 10543 10707
mp 8648 10708 8767
+ 7920 7067
+ 7919 7066
= 10711 7919
+ 7926 7072
= 10713 7926
+ 7930 7076
= 10715 10549
imp 10714 10716
imp 1189 10717
+ 7936 7084
= 10719 8
+ 7940 7088
= 10721 1115
imp 10720 10722
imp 1189 10723
all 10724
+ 7947 7099
= 10726 8
+ 7951 7103
= 10728 235
imp 10727 10729
imp 1208 10730
all 10731
all 10732
+ 7962 1222
= 10734 235
imp 7961 10735
imp 1208 10736
all 10737
all 10738
all 10739
spec 1238 7919 1251
spec 10740 7066 10741
spec 10733 54 10742
spec 10725 7919 10743
spec 10718 0 10744
mp 1189 10745 1257
+ 7980 7128
= 10747 7980
imp 7979 10748
imp 1498 10749
+ 7988 7135
= 10751 1512
imp 7987 10752
imp 1498 10753
all 10754
+ 7997 7143
= 10756 235
imp 7996 10757
imp 1517 10758
all 10759
all 10760
+ 8005 1149
= 10762 235
imp 7727 10763
imp 1517 10764
all 10765
all 10766
all 10767
spec 1545 7628 1546
spec 10768 7065 10769
spec 10761 1 10770
spec 10755 7628 10771
spec 10750 8 10772
mp 1498 10773 1552
mp 7977 10774 8131
mp 10712 10746 10775
= 124 8138
imp 93 10777
imp 8137 10778
spec 5405 7920 5406
spec 10779 7067 10780
mp 8135 10781 8237
mp 7283 10782 8875
subst 5321 10710 10543 10776 10783
mp 10698 10709 10784
subst 10542 10544 10296 10697 10785
mp 10519 10541 10786
mp 7903 10787 8376
subst 10293 10297 10049 10518 10788
mp 10268 10292 10789
+ 7922 8886
+ 7921 8885
= 10792 10050
+ 7927 8893
= 10794 10057
+ 7931 8897
= 10796 10061
imp 10795 10797
imp 1498 10798
+ 7937 8906
= 10800 8
+ 7941 8910
= 10802 1512
imp 10801 10803
imp 1498 10804
all 10805
+ 7948 8921
= 10807 8
+ 7952 8925
= 10809 235
imp 10808 10810
imp 1517 10811
all 10812
all 10813
+ 1105 7678
+ 1077 10815
+ 10816 101
= 10817 8
+ 51 10816
+ 10819 1149
= 10820 235
imp 10818 10821
imp 1517 10822
all 10823
all 10824
all 10825
spec 1545 7921 1546
spec 10826 8885 10827
spec 10814 1 10828
spec 10806 10050 10829
spec 10799 0 10830
mp 1498 10831 1552
+ 7065 8884
= 10833 8884
+ 7071 8892
= 10835 8892
+ 7981 8959
= 10837 10116
imp 10836 10838
imp 1076 10839
+ 7083 8905
= 10841 8
+ 7989 8967
= 10843 1115
imp 10842 10844
imp 1076 10845
all 10846
+ 7098 8920
= 10848 8
+ 7998 8976
= 10850 235
imp 10849 10851
imp 1120 10852
all 10853
all 10854
+ 10815 101
= 10856 8
+ 55 10815
+ 10858 1149
= 10859 235
imp 10857 10860
imp 1120 10861
all 10862
all 10863
all 10864
spec 1165 7065 1178
spec 10865 8884 10866
spec 10855 54 10867
spec 10847 8884 10868
spec 10840 8 10869
mp 1076 10870 1184
+ 1789 2486
= 10872 2486
+ 1801 2497
= 10874 2497
+ 2791 2501
= 10876 2501
imp 10875 10877
imp 1498 10878
+ 7082 8904
= 10880 8
+ 7165 9006
= 10882 1512
imp 10881 10883
imp 1498 10884
all 10885
+ 7097 8919
= 10887 8
+ 7173 9015
= 10889 235
imp 10888 10890
imp 1517 10891
all 10892
all 10893
+ 51 7678
+ 10895 1149
= 10896 235
imp 7769 10897
imp 1517 10898
all 10899
all 10900
all 10901
spec 1545 1789 1546
spec 10902 2486 10903
spec 10894 1 10904
spec 10886 2486 10905
spec 10879 20 10906
mp 1498 10907 1552
+ 1852 2549
= 10909 2549
imp 8050 10910
imp 1189 10911
+ 7193 9045
= 10913 1115
imp 8056 10914
imp 1189 10915
all 10916
+ 7201 9054
= 10918 235
imp 8063 10919
imp 1208 10920
all 10921
all 10922
+ 7809 1222
= 10924 235
imp 7808 10925
imp 1208 10926
all 10927
all 10928
all 10929
spec 1238 1788 1251
spec 10930 1788 10931
spec 10923 54 10932
spec 10917 1788 10933
spec 10912 101 10934
mp 1189 10935 1257
mp 8048 10936 8129
mp 10873 10908 10937
mp 10834 10871 10938
mp 10793 10832 10939
= 20 8239
+ 8239 0
= 6648 10942
imp 665 10943
imp 10941 10944
= 6678 11
imp 4008 10946
imp 204 10947
all 10948
all 5405
spec 212 8 350
spec 10950 101 10951
spec 10949 7922 10952
spec 10945 8886 10953
mp 8134 10954 8282
mp 9158 10955 9267
subst 10271 10791 10051 10940 10956
mp 10267 10790 10957
subst 10046 10052 9807 10266 10958
mp 10023 10045 10959
mp 8647 10960 8840
subst 9790 9808 9566 10022 10961
mp 9789 9803 10962
subst 9563 9567 6736 9788 10963
spec 215 6660 350
subst 9560 9561 6736 10964 10965
mp 9536 9559 10966
= 1 7066
spec 3864 7066 3865
= 1 7065
spec 3869 7065 3870
= 1 1789
spec 3874 1789 3875
= 1 1788
spec 3879 1788 3880
= 1 1787
spec 3884 1787 3885
= 1 1446
= 1 2453
imp 2976 10979
spec 9189 1 9190
spec 10980 1446 10981
= 1 9186
imp 2976 10983
spec 9198 1 9199
spec 10984 1 10985
mp 3882 10986 3888
mp 10978 10982 10987
mp 10976 10977 10988
mp 10974 10975 10989
mp 10972 10973 10990
mp 10970 10971 10991
mp 10968 10969 10992
mp 9535 10967 10993
subst 6733 9278 6736 9534 10994
subst 6733 6736 6724 9276 10995
mp 6730 6731 10996
intro 10997
mp 6675 6728 10998
+ 6665 0
= 11000 6649
imp 11001 83
all 11002
imp 11003 83
+ 6686 0
= 11005 6679
imp 11006 83
all 11007
imp 11008 83
+ 6679 8
= 6692 11010
imp 11011 83
all 11012
imp 11013 83
imp 6637 11014
imp 11009 11015
+ 7051 0
= 11017 6706
imp 11018 83
all 11019
imp 11020 83
+ 7053 0
+ 6706 8
= 11022 11023
imp 11024 83
all 11025
imp 11026 83
imp 97 11027
imp 11021 11028
all 11029
+ 226 324
+ 403 331
+ 11031 11032
+ 11033 116
+ 11034 0
= 11035 101
imp 11036 83
all 11037
imp 11038 83
+ 11034 20
+ 11040 0
= 11041 124
imp 11042 83
all 11043
imp 11044 83
imp 97 11045
imp 11039 11046
all 11047
all 11048
spec 133 6723 350
spec 11049 6659 11050
spec 11030 5460 11051
spec 11016 116 11052
= 11 6648
imp 11054 83
all 11055
imp 11056 83
+ 6664 0
= 11058 6647
imp 11059 83
all 11060
imp 11061 83
+ 6685 0
= 11063 6677
imp 11064 83
all 11065
imp 11066 83
+ 6677 8
= 11005 11068
imp 11069 83
all 11070
imp 11071 83
imp 97 11072
imp 11067 11073
+ 7050 0
= 11075 6704
imp 11076 83
all 11077
imp 11078 83
+ 7297 0
+ 6704 8
= 11080 11081
imp 11082 83
all 11083
imp 11084 83
imp 97 11085
imp 11079 11086
all 11087
+ 11033 0
= 11089 101
imp 11090 83
all 11091
imp 11092 83
+ 11033 20
+ 11094 0
= 11095 124
imp 11096 83
all 11097
imp 11098 83
imp 97 11099
imp 11093 11100
all 11101
all 11102
spec 133 6722 350
spec 11103 6658 11104
spec 11088 0 11105
spec 11074 264 11106
+ 6663 0
= 11108 224
imp 11109 83
all 11110
imp 11111 83
+ 6662 0
= 11113 6646
imp 11114 83
all 11115
imp 11116 83
+ 6683 0
= 11118 6676
imp 11119 83
all 11120
imp 11121 83
+ 6684 0
= 11123 8
imp 11124 83
all 11125
imp 11126 83
+ 6676 8
= 11063 11128
imp 11129 83
all 11130
imp 11131 83
imp 11127 11132
imp 11122 11133
+ 7048 0
= 11135 6703
imp 11136 83
all 11137
imp 11138 83
+ 7617 0
+ 6703 8
= 11140 11141
imp 11142 83
all 11143
imp 11144 83
imp 97 11145
imp 11139 11146
all 11147
+ 11031 0
= 11149 101
imp 11150 83
all 11151
imp 11152 83
+ 11031 20
+ 11154 0
= 11155 124
imp 11156 83
all 11157
imp 11158 83
imp 97 11159
imp 11153 11160
all 11161
all 11162
spec 133 6721 350
spec 11163 6657 11164
spec 11148 262 11165
spec 11134 225 11166
= 330 124
imp 11168 83
all 11169
imp 11170 83
= 949 322
imp 11172 83
all 11173
imp 11174 83
= 4514 331
imp 11176 83
all 11177
imp 11178 83
= 11118 332
imp 11180 83
all 11181
imp 11182 83
imp 601 11183
imp 11179 11184
= 4519 324
imp 11186 83
all 11187
imp 11188 83
+ 6399 0
+ 324 8
= 11190 11191
imp 11192 83
all 11193
imp 11194 83
imp 97 11195
imp 11189 11196
all 11197
= 4535 101
imp 11199 83
all 11200
imp 11201 83
= 4540 124
imp 11203 83
all 11204
imp 11205 83
imp 97 11206
imp 11202 11207
all 11208
all 11209
spec 133 21 350
spec 11210 224 11211
spec 11198 225 11212
spec 11185 28 11213
= 4514 8
imp 11215 83
all 11216
imp 11217 83
imp 2390 11218
spec 99 21 350
spec 11219 224 11220
mp 260 11221 350
mp 11175 11214 11222
= 225 28
imp 6234 601
spec 99 225 350
spec 11225 28 11226
refl 28
law 11228
subst 344 28 225 350 11229
mp 11224 11227 11230
mp 11171 11223 11231
mp 11117 11167 11232
imp 7605 11127
spec 99 262 350
spec 11234 225 11235
mp 263 11236 350
mp 11112 11233 11237
mp 11062 11107 11238
= 0 264
spec 99 0 350
spec 98 264 11241
= 0 6648
refl 264
law 11244
subst 11243 264 0 350 11245
mp 11240 11242 11246
mp 11057 11239 11247
mp 11004 11053 11248
mp 6631 11249 350
mp 6671 10999 11250
mp 6656 6661 11251
intro 11252
mp 6632 6645 11253
mp 251 6625 11254
= 6633 116
imp 11256 83
all 11257
imp 11258 83
imp 11259 83
= 691 8
imp 11261 83
all 11262
imp 11263 83
imp 11264 83
imp 11265 6621
spec 202 116 350
spec 11266 101 11267
+ 6665 116
s 11269
+ 11270 0
= 11271 11269
imp 11272 83
all 11273
imp 11274 83
+ 6723 101
spec 148 11276 350
+ 6649 709
+ 11278 0
= 11279 11269
imp 11280 83
all 11281
imp 11282 83
= 11271 11278
imp 11284 83
all 11285
imp 11286 83
+ 6686 225
s 11288
+ 11289 0
+ 6679 645
= 11290 11291
imp 11292 83
all 11293
imp 11294 83
+ 11291 0
= 11296 8
imp 11297 83
all 11298
imp 11299 83
= 11290 8
imp 11301 83
all 11302
imp 11303 83
imp 11300 11304
imp 11295 11305
+ 7051 224
s 11307
+ 11308 0
= 11309 20
imp 11310 83
all 11311
imp 11312 83
= 11309 8
imp 11314 83
all 11315
imp 11316 83
imp 97 11317
imp 11313 11318
all 11319
+ 6659 6626
s 11276
spec 114 11322 350
spec 11320 11321 11323
spec 11306 11276 11324
+ 11322 1
= 11326 11321
spec 11285 1 350
+ 11270 1
= 11329 0
= 0 11278
= 11278 0
+ 1065 1108
+ 217 11333
+ 1059 11334
+ 51 11335
+ 9807 11336
+ 9806 11335
= 11338 6735
+ 1066 1129
+ 1065 11340
+ 217 11341
+ 9813 11342
= 11343 6754
+ 51 11342
+ 9816 11345
= 11346 6759
imp 11344 11347
imp 1076 11348
+ 1100 2204
+ 1082 11350
+ 1066 11351
+ 1065 11352
+ 9823 11353
= 11354 8
+ 51 11353
+ 9826 11356
= 11357 1115
imp 11355 11358
imp 1076 11359
all 11360
+ 1121 6786
+ 1105 11362
+ 1082 11363
+ 1066 11364
+ 9835 11365
= 11366 8
+ 51 11365
+ 9838 11368
= 11369 235
imp 11367 11370
imp 1120 11371
all 11372
all 11373
spec 9858 11335 9859
spec 11374 54 11375
spec 11361 6735 11376
spec 11349 0 11377
mp 1076 11378 1184
+ 9805 11334
= 11380 6734
+ 9812 11341
= 11382 6753
+ 51 11341
+ 9869 11384
= 11385 6831
imp 11383 11386
imp 1076 11387
+ 9822 11352
= 11389 8
+ 51 11352
+ 9876 11391
= 11392 1115
imp 11390 11393
imp 1076 11394
all 11395
+ 9834 11364
= 11397 8
+ 51 11364
+ 9884 11399
= 11400 235
imp 11398 11401
imp 1120 11402
all 11403
all 11404
spec 9900 11334 9901
spec 11405 54 11406
spec 11396 6734 11407
spec 11388 8 11408
mp 1076 11409 1184
+ 9804 11333
= 11411 2774
+ 9811 11340
= 11413 2787
+ 51 11340
+ 9911 11415
= 11416 2790
imp 11414 11417
imp 1076 11418
+ 9821 11351
= 11420 8
+ 51 11351
+ 9918 11422
= 11423 1115
imp 11421 11424
imp 1076 11425
all 11426
+ 9833 11363
= 11428 8
+ 51 11363
+ 9926 11430
= 11431 235
imp 11429 11432
imp 1120 11433
all 11434
all 11435
spec 9942 11333 9943
spec 11436 54 11437
spec 11427 2774 11438
spec 11419 20 11439
mp 1076 11440 1184
= 1199 2773
= 1209 2786
+ 51 1129
+ 9951 11444
= 11445 2836
imp 11443 11446
imp 1076 11447
+ 1144 11350
= 11449 8
+ 51 11350
+ 9958 11451
= 11452 1115
imp 11450 11453
imp 1076 11454
all 11455
+ 9832 11362
= 11457 8
+ 51 11362
+ 9966 11459
= 11460 235
imp 11458 11461
imp 1120 11462
all 11463
all 11464
spec 9982 1108 9983
spec 11465 54 11466
spec 11456 2773 11467
spec 11448 101 11468
mp 1076 11469 1184
= 1283 2877
imp 6949 11471
imp 1189 11472
+ 55 2204
+ 1291 11474
= 11475 1115
imp 6954 11476
imp 1189 11477
all 11478
+ 55 6786
+ 9997 11480
= 11481 235
imp 6961 11482
imp 1208 11483
all 11484
all 11485
spec 10011 1107 10012
spec 11486 54 11487
spec 11479 2772 11488
spec 11473 116 11489
mp 1189 11490 1257
mp 6948 11491 7027
mp 11442 11470 11492
mp 11412 11441 11493
mp 11381 11410 11494
mp 11339 11379 11495
= 6626 11336
= 11278 10026
imp 7043 11498
imp 10025 11499
= 645 0
= 11291 11
imp 11501 11502
imp 10030 11503
all 11504
spec 10041 6626 10042
spec 11505 9807 11506
spec 11500 11336 11507
mp 10023 11508 10959
= 1166 0
+ 8883 8385
+ 8882 8384
= 11512 11335
+ 8891 8392
= 11514 11342
+ 8896 8396
= 11516 11345
imp 11515 11517
imp 1498 11518
+ 8903 8404
= 11520 8
+ 8909 8408
= 11522 1512
imp 11521 11523
imp 1498 11524
all 11525
+ 8918 8421
= 11527 8
+ 8924 8425
= 11529 235
imp 11528 11530
imp 1517 11531
all 11532
all 11533
spec 8947 8384 8948
spec 11534 1 11535
spec 11526 11335 11536
spec 11519 0 11537
mp 1498 11538 1552
+ 8881 8383
= 11540 11334
+ 8890 8391
= 11542 11341
+ 8958 8458
= 11544 11384
imp 11543 11545
imp 1498 11546
+ 8902 8403
= 11548 8
+ 8966 8466
= 11550 1512
imp 11549 11551
imp 1498 11552
all 11553
+ 8917 8420
= 11555 8
+ 8975 8475
= 11557 235
imp 11556 11558
imp 1517 11559
all 11560
all 11561
spec 8992 8383 8993
spec 11562 1 11563
spec 11554 11334 11564
spec 11547 8 11565
mp 1498 11566 1552
+ 2177 2485
= 11568 11333
+ 2190 2496
= 11570 11340
+ 2195 2500
= 11572 11415
imp 11571 11573
imp 1498 11574
+ 2206 2510
= 11576 8
+ 2209 2513
= 11578 1512
imp 11577 11579
imp 1498 11580
all 11581
+ 8916 8419
= 11583 8
+ 9014 8514
= 11585 235
imp 11584 11586
imp 1517 11587
all 11588
all 11589
spec 9031 2485 9032
spec 11590 1 11591
spec 11582 11333 11592
spec 11575 20 11593
mp 1498 11594 1552
= 2233 1108
= 2242 1129
+ 2244 2548
= 11598 11444
imp 11597 11599
imp 1498 11600
+ 2205 2509
= 11602 8
+ 2254 2558
= 11604 1512
imp 11603 11605
imp 1498 11606
all 11607
+ 6787 8418
= 11609 8
+ 9053 8552
= 11611 235
imp 11610 11612
imp 1517 11613
all 11614
all 11615
+ 9063 1149
= 11617 235
imp 9062 11618
imp 1517 11619
all 11620
all 11621
all 11622
spec 1545 2176 1546
spec 11623 2178 11624
spec 11616 1 11625
spec 11608 1108 11626
spec 11601 101 11627
mp 1498 11628 1552
= 2291 1282
imp 9078 11630
imp 1189 11631
+ 2299 2597
= 11633 1115
imp 9083 11634
imp 1189 11635
all 11636
+ 6963 8590
= 11638 235
imp 9090 11639
imp 1208 11640
all 11641
all 11642
spec 9740 1787 9741
spec 11643 54 11644
spec 11637 1107 11645
spec 11632 116 11646
mp 1189 11647 1257
mp 9077 11648 9152
mp 11596 11629 11649
mp 11569 11595 11650
mp 11541 11567 11651
mp 11513 11539 11652
= 1166 9162
imp 4008 11654
imp 9161 11655
+ 54 224
= 11657 11
imp 6234 11658
imp 2395 11659
all 11660
spec 2407 116 2408
spec 11661 8883 11662
spec 11656 8385 11663
mp 9159 11664 9208
mp 8647 11665 8840
subst 11510 11511 11336 11653 11666
spec 215 116 350
subst 7043 8879 11336 11667 11668
mp 11497 11509 11669
subst 11332 11337 6736 11496 11670
refl 11321
law 11672
subst 11331 11321 6736 11671 11673
= 11322 6736
= 11270 9537
= 11329 9539
imp 2976 11677
imp 11676 11678
= 11289 8
+ 11289 1
= 11681 11
imp 2976 11682
imp 11680 11683
all 11684
= 11308 8
+ 11308 20
= 11687 11
imp 205 11688
imp 11686 11689
all 11690
all 11691
spec 212 11322 350
spec 11692 1 11693
spec 11685 6736 11694
spec 11679 9277 11695
= 11270 0
+ 54 11276
+ 54 11269
= 11699 0
= 11276 9566
= 11269 0
= 11699 9162
imp 11702 11703
imp 9161 11704
= 11288 0
+ 54 11288
= 11707 11
imp 11706 11708
imp 2395 11709
all 11710
spec 2407 11276 2408
spec 11711 8883 11712
spec 11705 9566 11713
mp 9159 11714 9208
+ 6741 8886
+ 6740 8885
= 11717 9565
+ 6749 8893
= 11719 9571
+ 6756 8897
= 11721 9574
imp 11720 11722
imp 1076 11723
+ 6764 8906
= 11725 8
+ 6770 8910
= 11727 1115
imp 11726 11728
imp 1076 11729
all 11730
+ 6783 8921
= 11732 8
+ 6793 8925
= 11734 235
imp 11733 11735
imp 1120 11736
all 11737
all 11738
spec 6817 8885 6818
spec 11739 54 11740
spec 11731 9565 11741
spec 11724 0 11742
mp 1076 11743 1184
+ 6739 8884
= 11745 9564
+ 6748 8892
= 11747 9570
+ 6828 8959
= 11749 9618
imp 11748 11750
imp 1076 11751
+ 6763 8905
= 11753 8
+ 6837 8967
= 11755 1115
imp 11754 11756
imp 1076 11757
all 11758
+ 6782 8920
= 11760 8
+ 6846 8976
= 11762 235
imp 11761 11763
imp 1120 11764
all 11765
all 11766
spec 6863 8884 6864
spec 11767 54 11768
spec 11759 9564 11769
spec 11752 8 11770
mp 1076 11771 1184
+ 5565 2486
= 11773 3018
+ 5576 2497
= 11775 3028
+ 5580 2501
= 11777 3031
imp 11776 11778
imp 1076 11779
+ 5588 8904
= 11781 8
+ 5591 9006
= 11783 1115
imp 11782 11784
imp 1076 11785
all 11786
+ 6781 8919
= 11788 8
+ 6885 9015
= 11790 235
imp 11789 11791
imp 1120 11792
all 11793
all 11794
spec 6902 2486 6903
spec 11795 54 11796
spec 11787 3018 11797
spec 11780 20 11798
mp 1076 11799 1184
+ 5618 2549
= 11801 3070
imp 7186 11802
imp 1189 11803
+ 5626 9045
= 11805 1115
imp 7192 11806
imp 1189 11807
all 11808
+ 6924 9054
= 11810 235
imp 7200 11811
imp 1208 11812
all 11813
all 11814
spec 6941 1788 6942
spec 11815 54 11816
spec 11809 3017 11817
spec 11804 101 11818
mp 1189 11819 1257
mp 7185 11820 7278
mp 11774 11800 11821
mp 11746 11772 11822
mp 11718 11744 11823
= 11269 7038
imp 665 11825
imp 7036 11826
= 11288 11
imp 4008 11828
imp 7042 11829
all 11830
spec 7058 101 7059
spec 11831 6741 11832
spec 11827 8886 11833
mp 7034 11834 8877
mp 9158 11835 9267
subst 11702 11716 9566 11824 11836
mp 11701 11715 11837
subst 11700 9567 6736 9788 11838
spec 215 11276 350
subst 11697 11698 6736 11839 11840
mp 11675 11696 11841
mp 9535 11842 10993
subst 11330 9278 6736 9534 11843
subst 11330 6736 11321 11674 11844
mp 11327 11328 11845
intro 11846
mp 11287 11325 11847
+ 6649 0
= 11849 6665
imp 11850 83
all 11851
imp 11852 83
+ 6679 0
= 11854 6686
imp 11855 83
all 11856
imp 11857 83
+ 6686 8
= 11296 11859
imp 11860 83
all 11861
imp 11862 83
imp 11264 11863
imp 11858 11864
+ 6706 0
= 11866 7051
imp 11867 83
all 11868
imp 11869 83
+ 10036 0
+ 7051 8
= 11871 11872
imp 11873 83
all 11874
imp 11875 83
imp 97 11876
imp 11870 11877
all 11878
+ 403 262
+ 11880 324
+ 225 322
+ 11881 11882
+ 11883 0
= 11884 101
imp 11885 83
all 11886
imp 11887 83
+ 11883 20
+ 11889 0
= 11890 124
imp 11891 83
all 11892
imp 11893 83
imp 97 11894
imp 11888 11895
all 11896
all 11897
spec 133 6659 350
spec 11898 6723 11899
spec 11879 6626 11900
spec 11865 101 11901
+ 6648 0
= 11903 8
imp 11904 83
all 11905
imp 11906 83
+ 6647 0
= 11908 6664
imp 11909 83
all 11910
imp 11911 83
+ 6677 0
= 11913 6685
imp 11914 83
all 11915
imp 11916 83
+ 6678 0
= 11918 8
imp 11919 83
all 11920
imp 11921 83
+ 6685 8
= 11854 11923
imp 11924 83
all 11925
imp 11926 83
imp 11922 11927
imp 11917 11928
+ 6704 0
= 11930 7050
imp 11931 83
all 11932
imp 11933 83
+ 10283 0
+ 7050 8
= 11935 11936
imp 11937 83
all 11938
imp 11939 83
imp 97 11940
imp 11934 11941
all 11942
+ 11881 0
= 11944 101
imp 11945 83
all 11946
imp 11947 83
+ 11881 20
+ 11949 0
= 11950 124
imp 11951 83
all 11952
imp 11953 83
imp 97 11954
imp 11948 11955
all 11956
all 11957
spec 133 6658 350
spec 11958 6722 11959
spec 11943 264 11960
spec 11929 0 11961
= 330 6663
imp 11963 83
all 11964
imp 11965 83
+ 6646 0
= 11967 6662
imp 11968 83
all 11969
imp 11970 83
+ 6676 0
= 11972 6683
imp 11973 83
all 11974
imp 11975 83
+ 6683 8
= 11913 11977
imp 11978 83
all 11979
imp 11980 83
imp 601 11981
imp 11976 11982
+ 6703 0
= 11984 7048
imp 11985 83
all 11986
imp 11987 83
+ 10532 0
+ 7048 8
= 11989 11990
imp 11991 83
all 11992
imp 11993 83
imp 97 11994
imp 11988 11995
all 11996
+ 11880 0
= 11998 101
imp 11999 83
all 12000
imp 12001 83
+ 11880 20
+ 12003 0
= 12004 124
imp 12005 83
all 12006
imp 12007 83
imp 97 12008
imp 12002 12009
all 12010
all 12011
spec 133 6657 350
spec 12012 6721 12013
spec 11997 225 12014
spec 11983 262 12015
= 6535 224
imp 12017 83
all 12018
imp 12019 83
= 323 206
imp 12021 83
all 12022
imp 12023 83
= 468 228
imp 12025 83
all 12026
imp 12027 83
= 11972 6552
imp 12029 83
all 12030
imp 12031 83
imp 6551 12032
imp 12028 12033
= 476 999
imp 12035 83
all 12036
imp 12037 83
= 335 3969
imp 12039 83
all 12040
imp 12041 83
imp 97 12042
imp 12038 12043
all 12044
= 485 101
imp 12046 83
all 12047
imp 12048 83
+ 403 20
+ 12050 0
= 12051 124
imp 12052 83
all 12053
imp 12054 83
imp 97 12055
imp 12049 12056
all 12057
all 12058
spec 133 224 350
spec 12059 21 12060
spec 12045 28 12061
spec 12034 225 12062
= 224 21
imp 7911 587
spec 99 224 350
spec 12065 21 12066
subst 6575 21 224 350 6577
mp 12064 12067 12068
mp 12024 12063 12069
spec 6581 225 6582
mp 261 12071 350
mp 12020 12070 12072
mp 11971 12016 12073
= 225 262
spec 11225 262 11226
= 0 6663
refl 262
law 12078
subst 12077 262 225 350 12079
mp 12075 12076 12080
mp 11966 12074 12081
mp 11912 11962 12082
imp 10271 11922
spec 99 264 350
spec 12084 0 12085
mp 265 12086 350
mp 11907 12083 12087
mp 11853 11902 12088
mp 11259 12089 350
mp 11283 11848 12090
mp 11275 11277 12091
intro 12092
mp 11260 11268 12093
mp 285 11255 12094
intro 12095
intro 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
gen 12102
gen 12103
gen 12104
gen 12105
mp 277 6617 12106
intro 12107
imp 196 83
spec 201 8 4035
+ 5484 20
s 12111
+ 12112 0
= 12113 12111
imp 12114 83
all 12115
imp 12116 83
+ 5535 8
spec 148 12118 350
+ 5471 9
+ 12120 0
= 12121 12111
imp 12122 83
all 12123
imp 12124 83
= 12113 12120
imp 12126 83
all 12127
imp 12128 83
+ 5501 101
s 12130
+ 12131 0
+ 5496 135
= 12132 12133
imp 12134 83
all 12135
imp 12136 83
+ 12133 0
= 12138 8
imp 12139 83
all 12140
imp 12141 83
= 12132 8
imp 12143 83
all 12144
imp 12145 83
imp 12142 12146
imp 12137 12147
+ 5657 116
s 12149
+ 12150 0
= 12151 20
imp 12152 83
all 12153
imp 12154 83
= 12151 8
imp 12156 83
all 12157
imp 12158 83
imp 97 12159
imp 12155 12160
all 12161
+ 5480 152
s 12118
spec 114 12164 350
spec 12162 12163 12165
spec 12148 12118 12166
+ 12164 1
= 12168 12163
spec 12127 1 350
+ 12112 1
= 12171 0
= 0 12120
= 12120 0
= 12120 3344
imp 4186 12175
imp 6122 12176
= 12133 11
imp 4190 12178
imp 6126 12179
all 12180
spec 6137 152 6138
spec 12181 3195 12182
spec 12177 4101 12183
mp 6121 12184 6414
mp 4185 12185 4307
subst 12174 4102 1056 4184 12186
refl 12163
law 12188
subst 12173 12163 1056 12187 12189
= 12164 1056
= 12112 2974
= 12171 2977
imp 2976 12193
imp 12192 12194
= 12131 8
+ 12131 1
= 12197 11
imp 2976 12198
imp 12196 12199
all 12200
= 12150 8
+ 12150 20
= 12203 11
imp 205 12204
imp 12202 12205
all 12206
all 12207
spec 212 12164 350
spec 12208 1 12209
spec 12201 1056 12210
spec 12195 2760 12211
= 12112 0
+ 54 12118
+ 54 12111
= 12215 0
= 12118 3004
= 12111 0
= 12215 2391
imp 12218 12219
imp 2389 12220
= 12130 0
+ 54 12130
= 12223 11
imp 12222 12224
imp 2395 12225
all 12226
spec 2407 12118 2408
spec 12227 2157 12228
spec 12221 3004 12229
mp 2387 12230 2466
+ 5549 2471
+ 5548 2470
= 12233 3003
+ 5555 2476
= 12235 3009
+ 5559 2480
= 12237 3012
imp 12236 12238
imp 1076 12239
= 11773 8
+ 5569 2490
= 12242 1115
imp 12241 12243
imp 1076 12244
all 12245
= 11775 8
= 11777 235
imp 12247 12248
imp 1120 12249
all 12250
all 12251
spec 5598 2470 5599
spec 12252 54 12253
spec 12246 3003 12254
spec 12240 0 12255
mp 1076 12256 1184
+ 5605 2532
= 12258 3055
imp 3244 12259
imp 1189 12260
+ 5611 2540
= 12262 1115
imp 3250 12263
imp 1189 12264
all 12265
= 11801 235
imp 3257 12267
imp 1208 12268
all 12269
all 12270
spec 5633 1770 5634
spec 12271 54 12272
spec 12266 3002 12273
spec 12261 8 12274
mp 1189 12275 1257
mp 3242 12276 3338
mp 12234 12257 12277
= 12111 5646
imp 205 12279
imp 5645 12280
= 12130 11
imp 2653 12282
imp 5650 12283
all 12284
spec 5664 8 5665
spec 12285 5549 12286
spec 12281 2471 12287
mp 5643 12288 6006
mp 2644 12289 2748
subst 12218 12232 3004 12278 12290
mp 12217 12231 12291
subst 12216 3005 1056 3179 12292
spec 215 12118 350
subst 12213 12214 1056 12293 12294
mp 12191 12212 12295
mp 2972 12296 3893
subst 12172 2761 1056 2971 12297
subst 12172 1056 12163 12190 12298
mp 12169 12170 12299
intro 12300
mp 12129 12167 12301
+ 5471 0
= 12303 5484
imp 12304 83
all 12305
imp 12306 83
+ 5496 0
= 12308 5501
imp 12309 83
all 12310
imp 12311 83
+ 5501 8
= 12138 12313
imp 12314 83
all 12315
imp 12316 83
imp 171 12317
imp 12312 12318
+ 5519 0
= 12320 5657
imp 12321 83
all 12322
imp 12323 83
+ 6132 0
+ 5657 8
= 12325 12326
imp 12327 83
all 12328
imp 12329 83
imp 97 12330
imp 12324 12331
all 12332
+ 226 322
+ 12334 331
+ 12335 0
= 12336 101
imp 12337 83
all 12338
imp 12339 83
+ 12335 20
+ 12341 0
= 12342 124
imp 12343 83
all 12344
imp 12345 83
imp 97 12346
imp 12340 12347
all 12348
all 12349
spec 133 5480 350
spec 12350 5535 12351
spec 12333 152 12352
spec 12319 8 12353
+ 5470 0
= 12355 5483
imp 12356 83
all 12357
imp 12358 83
+ 5495 0
= 12360 5500
imp 12361 83
all 12362
imp 12363 83
+ 5500 8
= 12308 12365
imp 12366 83
all 12367
imp 12368 83
imp 591 12369
imp 12364 12370
+ 5518 0
= 12372 5656
imp 12373 83
all 12374
imp 12375 83
+ 6240 0
+ 5656 8
= 12377 12378
imp 12379 83
all 12380
imp 12381 83
imp 97 12382
imp 12376 12383
all 12384
+ 12334 0
= 12386 101
imp 12387 83
all 12388
imp 12389 83
+ 12334 20
+ 12391 0
= 12392 124
imp 12393 83
all 12394
imp 12395 83
imp 97 12396
imp 12390 12397
all 12398
all 12399
spec 133 5479 350
spec 12400 5534 12401
spec 12385 116 12402
spec 12371 101 12403
= 117 124
imp 12405 83
all 12406
imp 12407 83
= 949 225
imp 12409 83
all 12410
imp 12411 83
= 4514 224
imp 12413 83
all 12414
imp 12415 83
= 12360 378
imp 12417 83
all 12418
imp 12419 83
imp 6494 12420
imp 12416 12421
= 4519 322
imp 12423 83
all 12424
imp 12425 83
= 11190 4541
imp 12427 83
all 12428
imp 12429 83
imp 97 12430
imp 12426 12431
all 12432
spec 11210 116 11211
spec 12433 101 12434
spec 12422 28 12435
spec 11219 116 11220
mp 246 12437 350
mp 12412 12436 12438
= 101 28
imp 665 6494
spec 99 101 350
spec 12441 28 12442
subst 344 28 101 350 11229
mp 12440 12443 12444
mp 12408 12439 12445
mp 12359 12404 12446
mp 251 12447 350
mp 12307 12354 12448
mp 196 12449 350
mp 12125 12302 12450
mp 12117 12119 12451
intro 12452
mp 12109 12110 12453
intro 12454
intro 12455
intro 12456
gen 12457
gen 12458
gen 12459
gen 12460
gen 12461
mp 259 12108 12462
intro 12463
* 322 8
+ 12465 225
* 224 8
+ 12467 116
+ 12466 12468
= 12469 0
* 226 0
+ 12471 228
* 4489 8
+ 12473 999
= 12474 0
+ 70 228
* 101 8
+ 12477 999
+ 12477 0
= 12478 12479
refl 12476
law 12481
subst 12480 228 8 350 12482
+ 64 999
= 12474 12484
refl 12472
law 12486
subst 12485 226 20 350 12487
subst 12475 12476 235 12483 12488
* 0 225
* 0 224
+ 101 116
+ 12491 12492
+ 12490 12493
= 0 12474
+ 12490 12491
+ 12496 12492
* 8 224
* 8 322
+ 12498 12499
+ 12500 0
+ 12499 0
+ 12498 12502
= 12501 12503
* 20 322
+ 12505 8
+ 12506 0
+ 12505 11
= 12507 12508
all 12509
spec 26 12490 350
spec 12510 12491 12511
spec 12504 12492 12512
+ 12496 228
+ 12500 999
= 12515 12501
+ 0 225
= 247 12517
spec 18 116 350
spec 12518 101 12519
refl 12514
law 12521
subst 12516 228 12492 12520 12522
+ 0 999
= 12474 12524
= 12473 0
+ 225 224
* 12527 0
+ 224 322
* 12529 8
= 12530 0
+ 232 230
+ 12467 12465
= 12533 0
+ 12490 230
+ 12498 12465
+ 12498 0
= 12536 12537
* 322 0
* 0 322
= 12539 12540
spec 66 224 350
spec 12541 0 12542
refl 12535
law 12544
subst 12538 230 12491 12543 12545
+ 0 12465
= 12533 12547
= 230 12491
spec 66 225 350
spec 12549 0 12550
refl 12532
law 12552
subst 12548 232 12490 12551 12553
subst 12534 12535 12496 12546 12554
* 12529 0
+ 230 12539
= 12556 12557
* 4541 0
+ 12539 59
= 12559 12560
all 12561
spec 80 225 350
spec 12562 224 12563
spec 12558 0 12564
subst 12531 12532 12496 12555 12565
= 12473 64
+ 0 322
= 323 12568
spec 18 224 350
spec 12569 225 12570
refl 12471
law 12572
subst 12567 226 12527 12571 12573
subst 12526 12528 12496 12566 12574
subst 12525 12471 12496 12575 12487
subst 12475 12514 12497 12523 12576
subst 12475 12497 12494 12513 12577
subst 12495 12472 12494 12578 12487
+ 12491 116
+ 12490 101
+ 12580 12581
+ 12499 225
+ 12498 116
+ 12583 12584
= 12585 0
+ 12490 12492
+ 12491 12587
+ 12499 12537
= 12589 12503
* 20 331
+ 12591 11
+ 12591 0
+ 8 12593
= 12592 12594
all 12595
spec 37 12491 350
spec 12596 12490 12597
spec 12590 12492 12598
+ 116 12581
+ 12491 12600
+ 225 12584
+ 12499 12602
= 12603 12502
= 12602 0
+ 12490 228
+ 12498 999
= 12607 12537
refl 12606
law 12609
subst 12608 228 12492 12520 12610
+ 225 12537
+ 12498 247
= 12612 12613
+ 224 11
+ 8 330
= 12615 12616
all 12617
spec 37 116 350
spec 12618 12490 12619
spec 12614 101 12620
subst 12605 12606 12587 12611 12621
refl 12601
law 12623
subst 12604 12600 12587 12622 12624
+ 12583 0
+ 12499 247
= 12626 12627
+ 12591 8
+ 12629 0
= 12630 12592
all 12631
spec 26 12491 350
spec 12632 116 12633
spec 12628 12581 12634
subst 12586 12601 12588 12625 12635
subst 12586 12588 12494 12599 12636
+ 12580 233
+ 12583 12468
= 12639 12626
+ 0 116
= 12468 12641
refl 233
law 12643
subst 12642 232 12490 12551 12644
refl 12638
law 12646
subst 12640 233 12581 12645 12647
+ 0 12468
= 12469 12649
= 12466 12517
refl 231
law 12652
subst 12651 230 12491 12543 12653
refl 234
law 12655
subst 12650 231 12580 12654 12656
subst 12470 12638 12582 12648 12657
subst 12470 12582 12494 12637 12658
subst 12470 12494 12472 12579 12659
subst 12470 12472 235 12489 12660
intro 12661
intro 12662
gen 12663
gen 12664
gen 12665
gen 12666
gen 12667
gen 12668
gen 12669
mp 245 12464 12670
intro 12671
+ 1065 8
= 0 12673
= 12673 0
spec 6 0 350
= 12673 16
refl 218
law 12678
subst 12677 217 1 1738 12679
subst 12675 5 0 12676 12680
subst 12674 218 0 12681 12679
subst 205 0 218 12682 350
intro 12683
gen 12684
gen 12685
gen 12686
mp 223 12672 12687
intro 12688
+ 0 54
spec 18 0 350
spec 17 54 12691
+ 8 54
= 0 12693
= 12693 0
s 2
s 2722
= 12697 152
refl 12696
law 12699
subst 12698 2 0 2090 12700
addS 0 1
law 12702
subst 12695 12696 152 12701 12703
refl 12690
law 12705
subst 12694 12690 152 12704 12706
subst 4186 12690 214 12692 12707
gen 12708
mp 216 12689 12709
intro 12710
= 372 28
refl 366
law 12713
subst 12712 20 0 350 12714
+ 0 101
= 228 12716
subst 12717 101 8 350 4014
subst 2396 366 11 12715 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
gen 12724
mp 213 12711 12725
intro 12726
imp 163 83
spec 198 0 350
spec 197 8 12729
mp 12728 12730 350
mp 171 350 12731
intro 12732
dne 12733
intro 12734
gen 12735
gen 12736
mp 203 12727 12737
intro 12738
imp 672 83
spec 174 0 350
spec 173 8 12741
imp 110 83
imp 12743 297
spec 165 8 350
spec 12744 0 12745
mp 159 12746 350
mp 163 12742 12747
imp 205 110
spec 99 8 350
spec 12749 0 12750
subst 672 0 8 350 674
mp 93 12751 12752
mp 97 350 12753
intro 12754
mp 12740 12748 12755
intro 12756
gen 12757
gen 12758
mp 199 12739 12759
intro 12760
mp 184 350 350
intro 12762
intro 12763
mp 187 350 12764
intro 12765
dne 12766
mp 183 12767 350
intro 12768
intro 12769
gen 12770
gen 12771
gen 12772
mp 192 12761 12773
intro 12774
= 136 20
imp 12776 83
all 12777
imp 12778 83
spec 148 8 350
= 5461 20
imp 12781 83
all 12782
imp 12783 83
imp 97 5465
imp 12784 12785
= 6627 20
imp 12787 83
all 12788
imp 12789 83
= 6627 8
imp 12791 83
all 12792
imp 12793 83
imp 97 12794
imp 12790 12795
all 12796
spec 114 9 350
spec 12797 0 12798
spec 12786 8 12799
imp 205 83
imp 12801 5465
imp 110 12802
spec 174 8 350
spec 12803 0 12804
mp 97 12805 350
mp 167 12806 350
mp 171 12800 12807
mp 163 12808 350
mp 12779 12780 12809
intro 12810
dne 12811
intro 12812
intro 12813
gen 12814
gen 12815
mp 179 12775 12816
intro 12817
spec 157 0 350
mp 151 12819 350
= 6627 101
imp 12821 83
all 12822
imp 12823 83
spec 12822 0 350
+ 6626 8
= 12826 0
refl 124
law 12828
subst 792 124 20 350 12829
subst 666 20 124 12830 680
= 12826 117
= 0 20
refl 8
law 12834
subst 12833 8 152 350 12835
+ 54 12716
+ 101 152
+ 116 9
= 0 12839
= 12839 0
+ 101 214
+ 116 4199
= 12843 0
+ 54 102
+ 54 307
= 12846 214
= 117 12641
spec 18 101 350
spec 12848 0 12849
refl 12845
law 12851
subst 12847 102 12716 12850 12852
+ 116 214
+ 54 117
= 12854 12855
+ 225 11
+ 8 247
= 12857 12858
all 12859
spec 37 101 350
spec 12860 54 12861
spec 12856 0 12862
subst 12844 12845 12837 12853 12863
= 12839 117
refl 12838
law 12866
subst 12865 152 214 12708 12867
subst 12841 12842 12837 12864 12868
subst 12840 12838 12837 12869 12867
+ 2366 0
+ 8879 8
= 12872 0
+ 8879 0
= 12874 12855
+ 4199 0
+ 54 11
= 12876 12877
all 12878
spec 26 54 350
spec 12879 101 12880
spec 12875 0 12881
subst 12873 12845 12837 12853 12882
= 12826 16
+ 101 54
spec 12848 54 12849
+ 116 54
= 0 12887
= 12887 0
s 2028
s 1713
= 12891 152
refl 12890
law 12893
subst 12892 2028 101 2030 12894
addS 101 1
law 12896
subst 12889 12890 5460 12895 12897
refl 12885
law 12899
subst 12888 12885 5460 12898 12900
subst 7037 12885 2366 12886 12901
refl 5461
law 12903
subst 12884 5460 2366 12902 12904
subst 12827 12871 12837 12883 12905
subst 12827 12837 12838 12870 12906
subst 12832 152 8 12836 12907
subst 12827 124 20 12831 12908
mp 12781 12825 12909
intro 12910
mp 12824 350 12911
intro 12912
gen 12913
mp 155 12820 12914
intro 12915
dne 12916
mp 12784 350 12917
intro 12918
= 101 102
= 0 2028
refl 2675
law 12922
subst 12921 2675 20 2677 12923
subst 12920 1 0 675 12924
subst 2653 28 8 350 12925
mp 40 350 12926
intro 12927
dne 12928
mp 12784 350 12929
intro 12930
mp 151 12919 12931
intro 12932
dne 12933
mp 12784 350 12934
intro 12935
gen 12936
mp 96 350 12937
intro 12938
dne 12939
intro 12940
intro 12941
gen 12942
gen 12943
mp 175 12818 12944
intro 12945
= 11 135
imp 12947 83
all 12948
imp 12949 83
imp 200 12950
all 12951
imp 165 12952
all 12953
imp 86 83
= 11 1
imp 12956 83
all 12957
imp 12958 83
imp 12955 12959
all 12960
ind 165
spec 86 0 350
mp 86 350 12963
intro 12964
dne 12965
intro 12966
gen 12967
mp 12961 12962 12968
= 28 5460
imp 12970 83
all 12971
imp 12972 83
= 11 6626
imp 12974 83
all 12975
imp 12976 83
spec 142 0 350
spec 141 20 12978
= 117 8
imp 12980 83
all 12981
imp 12982 83
imp 12983 83
= 11 116
imp 12985 83
all 12986
imp 12987 83
imp 12984 12988
spec 12989 0 350
= 6627 9
imp 12991 83
all 12992
imp 12993 83
imp 12983 12994
spec 142 20 350
spec 12995 0 12996
mp 110 12997 350
subst 12794 152 8 12836 12998
mp 12784 350 12999
intro 13000
mp 12743 12990 13001
mp 297 12979 13002
subst 12977 152 8 12836 13003
mp 12973 350 13004
intro 13005
gen 13006
mp 155 12820 13007
intro 13008
dne 13009
mp 12950 350 13010
intro 13011
= 11 5460
imp 13013 83
all 13014
imp 13015 83
spec 86 9 350
subst 13016 1 0 675 13017
mp 12950 350 13018
intro 13019
mp 151 13012 13020
intro 13021
dne 13022
intro 13023
gen 13024
intro 13025
gen 13026
mp 12954 12969 13027
mp 166 12946 13028
intro 13029
= 152 1
imp 13031 83
= 9 152
imp 13033 83
all 13034
imp 13035 83
imp 13032 13036
imp 157 13037
all 13038
imp 3882 83
= 1 152
imp 13041 83
all 13042
imp 13043 83
imp 13040 13044
ind 157
mp 3882 350 3888
intro 13047
dne 13048
intro 13049
mp 13045 13046 13050
= 152 152
spec 13034 0 350
refl 152
law 13054
mp 13052 13053 13055
intro 13056
intro 13057
intro 13058
gen 13059
mp 13039 13051 13060
mp 158 13030 13061
intro 13062
nz 0
law 13064
+ 8 152
= 13066 2722
+ 0 9
= 13068 2
= 9 1
imp 13069 13070
+ 0 135
= 13072 16
= 135 8
imp 13073 13074
all 13075
spec 49 152 350
spec 13076 1 13077
spec 13071 8 13078
+ 20 9
= 13080 0
+ 135 8
= 13082 0
= 0 2675
refl 2722
law 13085
subst 13084 2722 8 2724 13086
subst 13083 8 2722 13087 350
+ 54 16
= 0 13082
+ 2402 8
= 13091 0
= 2152 214
= 28 45
spec 18 8 350
spec 13094 0 13095
refl 12877
law 13097
subst 13093 11 16 13096 13098
+ 2402 0
= 13100 5246
spec 12879 8 12880
spec 13101 0 13102
subst 13092 12877 13089 13099 13103
= 13082 16
spec 13094 54 13095
+ 20 54
= 0 13107
= 13107 0
s 2675
= 13110 152
refl 12697
law 13112
subst 13111 2722 8 2724 13113
addS 8 1
law 13115
subst 13109 12697 9 13114 13116
refl 12693
law 13118
subst 13108 12693 9 13117 13119
subst 4190 12693 4199 13106 13120
refl 10
law 13122
subst 13105 9 4199 13121 13123
subst 13083 12876 13089 13104 13124
subst 13090 10 13089 13125 13123
+ 8 214
+ 20 4199
= 13128 0
+ 20 214
= 13130 5246
+ 101 11
+ 8 102
= 13132 13133
all 13134
spec 37 8 350
spec 13135 54 13136
spec 13131 0 13137
subst 13129 12877 13089 13099 13138
= 13080 28
refl 13066
law 13141
subst 13140 152 214 12708 13142
subst 13081 13127 13089 13139 13143
subst 13081 13089 10 13126 13144
subst 13081 10 2722 13088 13145
mp 13067 13079 13146
mp 13031 13065 13147
mp 83 350 13148
intro 13149
gen 13150
mp 146 350 13151
intro 13152
dne 13153
intro 13154
gen 13155
mp 149 13063 13156
intro 13157
= 5461 135
imp 13159 83
all 13160
imp 13161 83
spec 13160 0 350
+ 5460 8
= 13164 152
subst 344 28 8 350 11229
subst 12833 8 28 13166 12835
= 13164 0
+ 54 45
= 0 4603
+ 45 54
+ 264 54
= 13172 0
+ 0 2402
= 13127 12877
spec 37 0 350
spec 36 54 13176
spec 13175 20 13177
+ 0 13107
+ 8 12885
= 13180 11
= 102 12716
spec 18 20 350
spec 13182 54 13183
refl 13179
law 13185
subst 13181 13107 2402 13184 13186
+ 264 0
= 13188 13133
spec 26 0 350
spec 25 20 13190
spec 13189 54 13191
subst 13173 13179 13174 13187 13192
subst 13173 13174 13169 13178 13193
s 45
= 0 13172
+ 45 1
s 13197
+ 264 1
s 13199
= 13200 152
add0 45
law 13202
refl 13198
law 13204
subst 13201 13197 45 13203 13205
addS 45 1
law 13207
subst 13173 13198 13195 13206 13208
refl 13171
law 13210
subst 13196 13171 13195 13209 13211
= 4603 152
spec 13182 0 13183
refl 4653
law 13215
subst 13213 28 45 13214 13216
subst 5245 13195 13171 13212 13217
subst 5245 13171 13169 13194 13218
subst 13170 4653 13169 13219 13216
+ 2366 8
= 13221 0
= 5247 214
refl 5246
law 13224
subst 13223 28 45 13214 13225
= 12871 12845
spec 12879 20 12880
spec 13227 0 13228
subst 13222 5246 13169 13226 13229
= 13164 16
= 0 12885
= 12885 0
= 12890 152
refl 13110
law 13235
subst 13234 2675 20 2677 13236
addS 20 1
law 13238
subst 13233 13110 135 13237 13239
refl 13107
law 13241
subst 13232 13107 135 13240 13242
subst 5651 13107 2402 13184 13243
refl 136
law 13245
subst 13231 135 2402 13244 13246
subst 13168 13100 13169 13230 13247
subst 13168 13169 4653 13220 13248
subst 13165 28 8 13167 13249
mp 137 13163 13250
intro 13251
mp 13162 350 13252
intro 13253
gen 13254
mp 96 350 13255
intro 13256
dne 13257
intro 13258
gen 13259
gen 13260
mp 143 13158 13261
intro 13262
+ 4638 0
= 13264 122
imp 13265 83
all 13266
imp 13267 83
+ 262 0
= 13269 4638
imp 13270 83
all 13271
imp 13272 83
+ 4638 11
= 13274 122
spec 13271 11 350
+ 262 21
= 13277 12716
= 0 225
= 0 2003
refl 798
law 13281
subst 13280 798 116 350 13282
refl 116
law 13284
subst 13279 116 798 13283 13285
+ 2003 0
= 13277 13287
subst 4581 102 20 350 4583
subst 666 20 102 13289 680
= 13277 0
+ 8 6678
+ 0 13292
+ 798 102
+ 2003 307
= 0 13295
= 13295 0
+ 394 12716
+ 20 224
+ 13299 382
= 13300 0
+ 0 6678
+ 8 13302
spec 13135 0 13136
spec 35 6678 13304
+ 225 12716
+ 8 13306
+ 224 382
+ 20 13308
= 13309 28
= 13308 0
+ 0 4638
+ 8 262
= 13313 11
+ 0 224
= 330 13315
spec 18 225 350
spec 13316 101 13317
refl 13312
law 13319
subst 13314 4638 6678 13318 13320
+ 322 11
+ 8 323
= 13322 13323
all 13324
spec 37 225 350
spec 13325 0 13326
spec 12617 101 13327
subst 13311 13312 13302 13321 13328
refl 13307
law 13330
subst 13310 13306 13302 13329 13331
+ 13299 0
+ 20 330
= 13333 13334
= 6535 13132
all 13336
spec 26 8 350
spec 13337 225 13338
spec 13335 12716 13339
subst 13301 13307 13303 13332 13340
subst 13301 13303 13293 13305 13341
+ 394 102
+ 13299 307
= 13344 13333
refl 13343
law 13346
subst 13345 102 12716 12850 13347
+ 0 307
= 13295 13349
spec 13316 8 13317
refl 13294
law 13352
subst 13350 798 394 13351 13353
subst 13297 13343 13298 13348 13354
subst 13297 13298 13293 13342 13355
subst 13296 13294 13293 13356 13353
+ 6678 16
+ 6705 366
= 13359 0
+ 0 394
+ 101 13361
+ 8 13299
+ 116 13363
= 13364 0
+ 101 394
+ 0 13366
+ 116 13299
+ 8 13368
= 13369 11
+ 20 117
= 5534 13371
spec 12860 8 12861
spec 13372 225 13373
refl 13367
law 13375
subst 13370 13366 13292 13374 13376
+ 116 11
+ 8 117
= 13378 13379
spec 12860 0 12861
spec 13380 394 13381
subst 13365 13367 13293 13377 13382
+ 225 16
+ 101 13384
+ 224 366
+ 116 13386
= 13387 117
= 13386 0
+ 0 798
+ 8 2003
= 13391 11
refl 13390
law 13393
subst 13392 798 394 13351 13394
spec 12617 8 13327
subst 13389 13390 13361 13395 13396
refl 13385
law 13398
subst 13388 13384 13361 13397 13399
+ 6705 0
+ 116 330
= 13401 13402
+ 798 0
= 13404 12857
all 13405
spec 26 101 350
spec 13406 225 13407
spec 13403 16 13408
subst 13360 13385 13362 13400 13409
subst 13360 13362 13293 13383 13410
+ 6678 11
+ 6705 21
= 13413 13401
refl 13412
law 13415
subst 13414 11 16 13096 13416
+ 0 21
= 13277 13418
refl 13274
law 13420
subst 13419 4638 6678 13318 13421
subst 13291 13412 13358 13417 13422
subst 13291 13358 13293 13411 13423
subst 13291 13293 13294 13357 13424
subst 13288 102 20 13290 13425
subst 13278 798 116 13286 13426
mp 13275 13276 13427
intro 13428
mp 13273 350 13429
intro 13430
gen 13431
mp 105 350 13432
intro 13433
dne 13434
mp 13268 350 13435
intro 13436
gen 13437
mp 120 350 13438
intro 13439
dne 13440
intro 13441
intro 13442
gen 13443
gen 13444
gen 13445
gen 13446
mp 134 13263 13447
intro 13448
= 117 20
imp 13450 83
all 13451
imp 13452 83
= 247 101
imp 13454 83
all 13455
imp 13456 83
= 13378 20
spec 13455 11 350
+ 225 21
= 13460 0
= 13460 16
= 0 116
= 0 368
refl 307
law 13465
subst 13464 307 101 350 13466
refl 101
law 13468
subst 13463 101 307 13467 13469
+ 0 382
+ 368 8
= 0 13472
= 13472 0
+ 382 0
+ 20 225
+ 13476 8
= 13477 0
+ 8 12641
spec 35 116 13304
+ 20 798
= 13481 28
spec 12518 0 12519
refl 13379
law 13484
subst 13482 117 12641 13483 13485
+ 13476 0
+ 20 247
= 13487 13488
spec 13337 116 13338
spec 13489 0 13490
subst 13478 13379 13479 13486 13491
subst 13478 13479 13471 13480 13492
= 13472 16
spec 12518 8 12519
refl 3951
law 13496
subst 13494 307 382 13495 13497
subst 13474 13475 13471 13493 13498
subst 13473 3951 13471 13499 13497
+ 116 16
+ 225 366
= 13502 0
+ 8 368
= 13504 11
refl 13349
law 13506
subst 13505 307 382 13495 13507
spec 12618 0 12619
spec 12859 8 13509
subst 13503 13349 13471 13508 13510
= 13460 247
refl 13378
law 13513
subst 13512 11 16 13096 13514
subst 13461 13501 13471 13511 13515
subst 13461 13471 3951 13500 13516
subst 13462 307 101 13470 13517
subst 13461 102 20 13290 13518
mp 13458 13459 13519
intro 13520
mp 13457 350 13521
intro 13522
gen 13523
mp 105 350 13524
intro 13525
dne 13526
mp 13453 350 13527
intro 13528
gen 13529
mp 105 350 13530
intro 13531
dne 13532
intro 13533
intro 13534
gen 13535
gen 13536
gen 13537
mp 115 13449 13538
intro 13539
= 2722 0
spec 95 1 350
= 2675 0
subst 13543 8 0 350 2724
mp 13541 13542 13544
intro 13545
intro 13546
gen 13547
gen 13548
mp 100 13540 13549
intro 13550
= 12690 152
spec 89 54 350
= 0 9
subst 13554 152 214 12708 13055
subst 12695 214 152 13555 12692
mp 13552 13553 13556
intro 13557
gen 13558
mp 92 13551 13559
intro 13560
spec 84 0 350
mp 6 13562 12676
intro 13563
gen 13564
mp 87 13561 13565
intro 13566
* 206 8
= 13568 0
* 0 21
* 8 206
= 13571 0
* 0 20
+ 13573 64
* 8 101
* 8 20
+ 13575 13576
= 13577 0
+ 70 64
+ 12477 13576
= 13580 12479
spec 66 0 350
spec 65 8 13582
refl 13579
law 13584
subst 13581 64 59 13583 13585
+ 0 13576
= 13577 13587
spec 65 20 13582
refl 13574
law 13590
subst 13588 13573 70 13589 13591
subst 13578 13579 77 13586 13592
* 8 102
+ 13575 59
= 13594 13595
spec 74 0 350
spec 73 20 13597
spec 13596 8 13598
subst 13572 13574 77 13593 13599
* 206 0
* 0 206
= 13601 13602
spec 66 21 350
spec 13603 0 13604
subst 13569 13570 77 13600 13605
gen 13606
gen 13607
gen 13608
mp 81 13567 13609
intro 13610
* 20 13066
* 20 152
+ 69 13613
= 13612 13614
imp 72 13615
all 13616
* 8 2
* 8 1
+ 59 13619
= 13618 13620
ind 72
* 20 2722
= 13623 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 13627 13628
* 20 1
= 0 13630
mul0 8
law 13632
refl 13619
law 13634
subst 13631 13619 1 13633 13635
refl 13626
law 13637
subst 13629 1 13619 13636 13638
= 0 13627
add0 59
law 13641
subst 13640 13626 59 13642 13638
subst 13625 13626 13620 13639 13643
= 13623 70
refl 13618
law 13646
subst 13645 2 0 2090 13647
subst 13624 59 13620 13644 13648
mp 13621 13622 13649
* 101 13080
= 13651 0
* 20 12
* 101 1037
= 13654 0
+ 68 20
* 101 21
+ 13657 101
= 13658 0
+ 71 20
* 101 20
+ 13661 12477
+ 13662 101
= 13663 0
+ 70 20
+ 69 13665
+ 12477 101
+ 13661 13667
+ 13661 0
= 13668 13669
* 101 9
= 0 13671
mulS 20 0
law 13673
refl 13613
law 13675
subst 13672 13613 13665 13674 13676
refl 13666
law 13678
subst 13670 13665 13613 13677 13679
+ 13662 0
+ 13661 12479
= 13681 13682
* 116 101
+ 13684 8
+ 13685 0
+ 13684 11
= 13686 13687
all 13688
spec 26 69 350
spec 13689 70 13690
spec 13683 20 13691
subst 13664 13666 13614 13680 13692
= 13658 12716
refl 13656
law 13695
subst 13694 68 71 350 13696
subst 13659 13660 13614 13693 13697
mulS 20 11
law 13699
subst 13655 13656 13614 13698 13700
* 101 0
= 13651 13702
addS 8 0
law 13704
refl 13612
law 13706
subst 13703 13066 12 13705 13707
subst 13652 13653 13614 13701 13708
intro 13709
gen 13710
mp 13617 13650 13711
gen 13712
gen 13713
mp 75 13611 13714
intro 13715
* 8 152
* 152 8
= 13717 13718
imp 65 13719
all 13720
* 0 1
= 13722 51
ind 65
= 13619 0
= 0 1059
refl 51
law 13727
subst 13726 51 1 1760 13728
mul0 0
law 13730
subst 13725 1 51 13729 13731
mp 13723 13724 13732
* 20 9
= 13734 0
+ 59 8
+ 69 20
= 13737 0
+ 64 8
* 9 20
= 0 13740
spec 62 0 350
spec 61 8 13742
refl 13718
law 13744
subst 13741 13718 13739 13743 13745
= 13737 45
refl 13736
law 13748
subst 13747 59 64 350 13749
subst 13738 13739 13718 13746 13750
mulS 8 0
law 13752
subst 13735 13736 13718 13751 13753
intro 13754
gen 13755
mp 13721 13733 13756
gen 13757
mp 67 13716 13758
intro 13759
* 9 152
+ 13717 152
= 13761 13762
imp 61 13763
all 13764
* 152 1
+ 13722 1
= 13766 13767
ind 61
* 9 1
= 13770 0
+ 13619 1
= 0 13772
add0 13722
law 13774
refl 13767
law 13776
subst 13773 13767 13722 13775 13777
= 0 13619
refl 13722
law 13780
subst 13779 13722 1 13731 13781
subst 2976 13722 13767 13778 13782
mul0 152
law 13784
subst 13771 1 13767 13783 13785
mp 13768 13769 13786
* 135 9
= 13788 0
+ 58 9
* 135 8
+ 13791 135
= 13792 0
+ 60 9
+ 69 8
+ 13795 135
= 13796 0
+ 60 8
s 13798
+ 13795 20
s 13800
= 13801 0
+ 13736 0
s 13803
+ 13737 8
s 13805
= 13806 0
+ 13736 152
+ 13737 9
= 13809 13068
= 0 13734
refl 13717
law 13812
subst 13811 13717 13736 13753 13813
refl 13808
law 13815
subst 13810 13736 13717 13814 13816
= 0 13809
addS 13736 0
law 13819
subst 13818 13808 13804 13820 13816
subst 13807 13808 13762 13817 13821
= 13801 152
+ 13795 0
+ 13628 8
= 13824 13825
+ 13661 8
+ 13827 0
+ 13669 8
= 13828 13829
all 13830
spec 32 59 350
spec 13831 0 13832
spec 13826 8 13833
refl 13799
law 13835
subst 13823 13798 13803 13834 13836
subst 13802 13804 13762 13822 13837
addS 60 8
law 13839
subst 13797 13799 13762 13838 13840
= 13792 13072
refl 13790
law 13843
subst 13842 58 60 350 13844
subst 13793 13794 13762 13841 13845
mulS 9 0
law 13847
subst 13789 13790 13762 13846 13848
intro 13849
gen 13850
mp 13765 13787 13851
gen 13852
mp 63 13760 13853
intro 13854
* 54 152
= 13856 152
imp 56 13857
all 13858
* 54 1
= 13860 1
ind 56
mul0 54
law 13863
mp 13861 13862 13864
* 54 9
= 13866 0
+ 1048 54
= 13868 0
s 1351
+ 1048 1
s 13871
= 13872 0
s 55
s 1048
= 13875 152
refl 13874
law 13877
subst 13876 55 0 350 13878
= 13872 152
add0 55
law 13881
refl 13870
law 13883
subst 13880 1351 55 13882 13884
subst 13873 13874 152 13879 13885
addS 55 1
law 13887
subst 13869 13870 152 13886 13888
mulS 54 0
law 13890
subst 13867 1354 152 13889 13891
intro 13892
gen 13893
mp 13859 13865 13894
mp 57 13855 13895
intro 13896
* 1 152
= 13898 1
imp 52 13899
all 13900
* 1 1
= 13902 1
ind 52
mul0 1
law 13905
mp 13903 13904 13906
* 1 9
= 13908 0
+ 1059 1
= 13910 0
add0 51
law 13912
subst 13911 51 1 350 13913
mulS 1 0
law 13915
subst 13909 1642 1 13914 13916
intro 13917
gen 13918
mp 13901 13907 13919
mp 53 13897 13920
intro 13921
= 102 28
imp 13923 349
= 117 11
imp 13925 2652
all 13926
spec 43 20 350
spec 13927 8 13928
spec 13924 0 13929
spec 17 8 12691
subst 265 16 11 13931 350
subst 5321 45 11 13932 13214
mp 39 13930 13933
intro 13934
gen 13935
gen 13936
gen 13937
mp 50 13922 13938
intro 13939
+ 20 152
= 13941 13066
imp 13942 40
imp 41 13943
all 13944
= 2722 2
imp 13946 93
ind 41
subst 13543 2 0 2090 350
subst 205 2722 0 13949 13087
intro 13950
mp 13947 13948 13951
= 4653 12
inj 28 11
law 13954
+ 101 9
= 13956 0
subst 13957 13066 12 13705 350
= 0 13956
addS 20 0
law 13960
refl 13941
law 13962
subst 13959 13941 4653 13961 13963
subst 5245 13941 12 13958 13964
mp 13953 13955 13965
mp 39 350 13966
intro 13967
intro 13968
gen 13969
mp 13945 13952 13970
gen 13971
gen 13972
mp 44 13940 13973
intro 13974
+ 101 21
= 13976 0
+ 206 8
= 13978 0
+ 366 0
+ 372 0
+ 20 102
= 13981 13982
spec 13337 20 13338
spec 13983 0 13984
= 13978 16
spec 13182 8 13183
refl 22
law 13988
subst 13986 21 366 13987 13989
subst 13979 13980 34 13985 13990
= 0 13978
+ 101 28
= 949 13993
= 3951 13378
all 13995
spec 26 20 350
spec 13996 8 13997
spec 13994 0 13998
subst 13992 22 23 13999 13989
subst 13977 22 34 13991 14000
gen 14001
gen 14002
gen 14003
mp 38 13975 14004
intro 14005
+ 20 16
+ 124 20
= 0 14008
spec 13996 0 13997
spec 13336 8 14010
refl 29
law 14012
subst 14009 29 14007 14011 14013
= 13976 102
refl 23
law 14016
subst 14015 11 16 13096 14017
subst 13977 14007 29 14014 14018
subst 13979 23 29 14019 13999
gen 14020
gen 14021
gen 14022
mp 33 14006 14023
intro 14024
+ 21 152
+ 20 13066
= 14026 14027
imp 24 14028
all 14029
+ 11 1
+ 8 2
= 14031 14032
ind 24
+ 21 1
= 14035 0
= 21 28
= 0 2722
refl 2
law 14039
subst 14038 2 0 2090 14040
refl 11
law 14042
subst 14037 0 2 14041 14043
add0 11
law 14045
subst 14036 11 14032 14044 14046
mp 14033 14034 14047
+ 206 9
= 14049 0
s 22
s 13978
= 14052 0
s 23
s 13976
= 14055 0
+ 20 12
+ 101 1037
= 14058 102
= 0 13080
subst 14060 13066 12 13705 13142
refl 14057
law 14062
subst 14059 12 13066 14061 14063
= 0 14058
addS 20 11
law 14066
subst 14065 14057 14054 14067 14063
subst 14056 14057 14027 14064 14068
= 14052 152
refl 14051
law 14071
subst 14070 22 23 350 14072
subst 14053 14054 14027 14069 14073
addS 21 0
law 14075
subst 14050 14051 14027 14074 14076
intro 14077
gen 14078
mp 14030 14048 14079
gen 14080
gen 14081
mp 27 14025 14082
intro 14083
+ 152 8
= 13066 14085
imp 17 14086
all 14087
= 2 5
ind 17
= 0 2716
refl 5
law 14092
subst 14091 5 0 12676 14093
subst 13541 0 5 14094 2090
mp 14089 14090 14095
= 1037 0
s 16
+ 9 20
= 0 14099
spec 14 0 350
spec 13 8 14101
refl 14085
law 14103
subst 14100 14085 14098 14102 14104
= 1037 152
refl 12
law 14107
subst 14106 11 16 350 14108
subst 14097 14098 14085 14105 14109
subst 13081 12 14085 14110 13705
intro 14111
gen 14112
mp 14088 14096 14113
gen 14114
mp 19 14084 14115
intro 14116
+ 9 152
s 13066
= 14118 14119
imp 13 14120
all 14121
+ 152 1
= 14123 12696
ind 13
+ 9 1
= 14126 0
subst 13033 0 2 14041 13055
add0 152
law 14129
subst 14127 152 12696 14128 14130
mp 14124 14125 14131
+ 135 9
= 14133 0
s 10
s 13082
= 14136 0
s 12
s 1037
= 14139 152
refl 14138
law 14141
subst 14140 12 13066 14061 14142
= 14136 152
refl 14135
law 14145
subst 14144 10 12 350 14146
subst 14137 14138 14119 14143 14147
addS 9 0
law 14149
subst 14134 14135 14119 14148 14150
intro 14151
gen 14152
mp 14122 14132 14153
gen 14154
mp 15 14117 14155
intro 14156
+ 1 152
= 14158 152
imp 6 14159
all 14160
ind 6
mp 1498 14162 2036
+ 1 9
= 14164 0
s 5
s 2716
= 14167 152
refl 14166
law 14169
subst 14168 5 0 350 14170
addS 1 0
law 14172
subst 14165 14166 152 14171 14173
intro 14174
gen 14175
mp 14161 14163 14176
mp 7 14157 14177
intro 14178
gen 2090
mp 4 14179 14180"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → ((n2 + n5) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n2) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n2 + n7) = n1) → False)) → False) → ((n2 + n6) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False) → ((n5 + n4) = n6)) → ((((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → (((n3 = n4) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → (∀ n8 : Nat, ((((((∀ n9 : Nat, (((n2 + n9) = (n0 + n7)) → False)) → False) → ((n2 + n8) = (n0 + n7))) → ((((∀ n9 : Nat, ((((n0 + n7) + n9) = n2) → False)) → False) → (n8 = 0)) → False)) → False) → (n8 = (n5 + n7)))))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n0 + n7) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n3 = 0))) → ((((∃ n7 : Nat, ((n2 + n7) = n0)) → ((n2 + n5) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n2)) → (n5 = 0))) → ((((∃ n7 : Nat, ((n2 + n7) = n1)) → ((n2 + n6) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n2)) → (n6 = 0))) → ((((∃ n7 : Nat, ((n5 + n7) = n6)) → ((n5 + n4) = n6)) ∧ ((∃ n7 : Nat, ((n6 + n7) = n5)) → (n4 = 0))) → ((∃ n7 : Nat, ((n2 + n7) = n0)) → ((n3 = n4) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∀ n8 : Nat, ((((∃ n9 : Nat, ((n2 + n9) = (n0 + n7))) → ((n2 + n8) = (n0 + n7))) ∧ ((∃ n9 : Nat, (((n0 + n7) + n9) = n2)) → (n8 = 0))) → (n8 = (n5 + n7))))))))))))))))))) :=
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
