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
s 3
= 2 25
imp 26 5
all 27
imp 28 5
s 11
= 14 30
imp 29 31
+ 25 1
= 33 0
imp 34 5
all 35
imp 36 5
= 1 19
imp 37 38
imp 39 5
imp 32 40
imp 41 5
s 9
= 43 1
imp 12 5
imp 44 45
imp 46 5
imp 8 47
imp 42 48
imp 24 49
all 50
all 51
all 52
all 53"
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
= 102 135
= 9 0
imp 247 248
imp 246 249
all 250
all 251
all 252
all 253
hyp
= 122 101
s 101
= 117 257
= 135 0
imp 258 259
imp 256 260
+ 225 8
= 262 116
+ 225 0
s 116
= 264 265
imp 266 248
imp 263 267
all 268
+ 224 8
= 270 20
+ 224 0
= 272 135
imp 273 248
imp 271 274
all 275
all 276
spec 253 101 255
spec 277 20 278
spec 269 8 279
spec 261 0 280
mp 246 281 255
mp 247 282 255
mp 248 255 283
mp 246 284 255
intro 285
intro 286
imp 258 83
all 288
imp 289 83
imp 290 247
+ 257 0
= 292 116
imp 293 83
all 294
imp 295 83
imp 296 150
imp 297 83
imp 291 298
imp 299 83
imp 266 83
all 301
imp 302 83
imp 303 258
+ 265 0
= 305 225
imp 306 83
all 307
imp 308 83
imp 309 150
imp 310 83
imp 304 311
imp 312 83
imp 313 304
s 225
= 28 315
imp 316 83
all 317
imp 318 83
= 11 265
imp 319 320
+ 315 0
= 322 20
imp 323 83
all 324
imp 325 83
imp 326 150
imp 327 83
imp 321 328
imp 329 83
imp 330 321
all 331
spec 191 135 255
spec 332 101 333
spec 314 0 334
mp 300 335 255
= 102 257
imp 337 83
all 338
imp 339 83
= 264 116
imp 341 83
all 342
imp 343 83
= 117 8
imp 345 83
all 346
imp 347 83
= 264 8
imp 349 83
all 350
imp 351 83
imp 348 352
imp 344 353
= 272 20
imp 355 83
all 356
imp 357 83
= 272 8
imp 359 83
all 360
imp 361 83
imp 97 362
imp 358 363
all 364
spec 114 101 255
spec 365 20 366
spec 354 135 367
mp 121 368 255
spec 91 20 255
mp 340 369 370
mp 290 336 371
mp 247 287 372
intro 373
imp 121 246
= 102 116
imp 376 83
all 377
imp 378 83
= 8 1
imp 379 380
imp 381 83
imp 375 382
imp 383 83
imp 344 118
= 117 225
imp 386 83
all 387
imp 388 83
imp 389 150
imp 390 83
imp 385 391
imp 392 83
imp 393 385
= 28 225
imp 395 83
all 396
imp 397 83
= 11 116
imp 398 399
= 264 20
imp 401 83
all 402
imp 403 83
imp 404 150
imp 405 83
imp 400 406
imp 407 83
imp 408 400
all 409
spec 191 20 255
spec 410 101 411
spec 394 8 412
mp 384 413 255
mp 121 414 255
mp 246 374 415
intro 416
intro 417
intro 418
gen 419
gen 420
gen 421
gen 422
intro 423
= 11 135
imp 425 83
all 426
imp 427 83
= 292 8
imp 429 83
all 430
imp 431 83
= 11 257
imp 433 83
all 434
imp 435 83
imp 436 259
imp 432 437
spec 178 9 255
spec 438 0 439
= 10 135
imp 441 83
all 442
imp 443 83
imp 444 83
spec 202 0 255
spec 201 9 446
+ 116 8
+ 101 448
+ 449 135
s 450
+ 451 0
= 452 450
imp 453 83
all 454
imp 455 83
+ 20 102
+ 457 9
spec 148 458 255
+ 122 257
+ 460 9
+ 461 0
= 462 450
imp 463 83
all 464
imp 465 83
= 452 461
imp 467 83
all 468
imp 469 83
+ 225 20
+ 116 471
+ 472 257
s 473
+ 474 0
+ 225 101
+ 476 265
+ 477 135
= 475 478
imp 479 83
all 480
imp 481 83
+ 478 0
= 483 8
imp 484 83
all 485
imp 486 83
= 475 8
imp 488 83
all 489
imp 490 83
imp 487 491
imp 482 492
+ 224 101
+ 225 494
+ 495 265
s 496
+ 497 0
= 498 20
imp 499 83
all 500
imp 501 83
= 498 8
imp 503 83
all 504
imp 505 83
imp 97 506
imp 502 507
all 508
+ 124 135
+ 510 152
s 458
spec 114 512 255
spec 509 511 513
spec 493 458 514
+ 512 1
= 516 511
spec 468 1 255
+ 451 1
= 519 0
* 54 8
* 54 20
* 54 101
s 54
+ 523 524
+ 522 525
+ 521 526
+ 55 527
= 0 461
= 461 0
+ 523 54
+ 522 531
+ 521 532
+ 51 533
* 1 8
* 1 101
+ 536 54
+ 217 537
+ 535 538
+ 55 539
+ 534 540
+ 533 539
= 542 527
+ 1 54
= 544 54
* 54 116
+ 546 54
+ 523 547
+ 522 548
* 1 116
+ 550 54
+ 536 551
+ 217 552
+ 549 553
+ 546 524
+ 523 555
+ 522 556
= 554 557
+ 51 549
+ 55 553
+ 559 560
+ 55 557
= 561 562
imp 558 563
imp 545 564
* 54 225
+ 566 54
+ 546 567
+ 523 568
* 1 225
+ 570 54
+ 550 571
+ 536 572
+ 569 573
= 574 8
+ 51 569
+ 55 573
+ 576 577
+ 55 8
= 578 579
imp 575 580
imp 545 581
all 582
= 544 20
* 54 224
+ 585 54
+ 566 586
+ 546 587
* 1 224
+ 589 54
+ 570 590
+ 550 591
+ 588 592
= 593 8
+ 51 588
+ 55 592
+ 595 596
= 597 235
imp 594 598
imp 584 599
all 600
all 601
v n7
* 54 603
+ 604 54
+ 585 605
+ 566 606
+ 607 101
= 608 8
+ 51 607
+ 55 101
+ 610 611
= 612 235
imp 609 613
imp 584 614
all 615
all 616
all 617
+ 51 116
+ 619 611
= 620 235
imp 229 621
imp 584 622
all 623
all 624
all 625
all 626
+ 1 225
= 628 20
+ 619 233
= 630 235
imp 229 631
imp 629 632
all 633
all 634
all 635
all 636
all 637
spec 244 1 255
spec 638 54 639
spec 627 533 640
spec 618 539 641
spec 602 54 642
spec 583 527 643
spec 565 0 644
spec 6 54 255
mp 545 645 646
+ 532 538
= 648 526
+ 54 1
= 650 54
+ 548 552
= 652 556
+ 55 548
+ 51 552
+ 654 655
+ 55 556
= 656 657
imp 653 658
imp 651 659
+ 568 572
= 661 8
+ 55 568
+ 51 572
+ 663 664
= 665 579
imp 662 666
imp 651 667
all 668
= 650 20
+ 587 591
= 671 8
+ 55 587
+ 51 591
+ 673 674
= 675 235
imp 672 676
imp 670 677
all 678
all 679
+ 606 101
= 681 8
+ 55 606
+ 51 101
+ 683 684
= 685 235
imp 682 686
imp 670 687
all 688
all 689
all 690
+ 55 116
+ 692 684
= 693 235
imp 229 694
imp 670 695
all 696
all 697
all 698
all 699
+ 54 225
= 701 20
+ 692 233
= 703 235
imp 229 704
imp 702 705
all 706
all 707
all 708
all 709
all 710
spec 244 54 255
spec 711 1 712
spec 700 532 713
spec 691 538 714
spec 680 54 715
spec 669 526 716
spec 660 8 717
spec 3 54 255
mp 651 718 719
+ 531 537
= 721 525
+ 547 551
= 723 555
+ 55 547
+ 51 551
+ 725 726
+ 55 555
= 727 728
imp 724 729
imp 651 730
+ 567 571
= 732 8
+ 55 567
+ 51 571
+ 734 735
= 736 579
imp 733 737
imp 651 738
all 739
+ 586 590
= 741 8
+ 55 586
+ 51 590
+ 743 744
= 745 235
imp 742 746
imp 670 747
all 748
all 749
+ 605 101
= 751 8
+ 55 605
+ 753 684
= 754 235
imp 752 755
imp 670 756
all 757
all 758
all 759
spec 700 531 713
spec 760 537 761
spec 750 54 762
spec 740 525 763
spec 731 20 764
mp 651 765 719
+ 54 54
= 767 524
+ 55 54
+ 51 54
+ 769 770
+ 55 524
= 771 772
imp 768 773
imp 651 774
= 767 8
= 771 579
imp 776 777
imp 651 778
all 779
= 771 235
imp 776 781
imp 670 782
all 783
all 784
+ 54 101
= 786 8
+ 769 684
= 788 235
imp 787 789
imp 670 790
all 791
all 792
all 793
spec 700 54 713
spec 794 54 795
spec 785 54 796
spec 780 524 797
spec 775 101 798
mp 651 799 719
= 767 0
s 650
= 802 152
refl 802
law 804
subst 803 650 54 719 805
addS 54 1
law 807
subst 801 802 524 806 808
mp 768 800 809
mp 722 766 810
mp 649 720 811
mp 543 647 812
= 152 540
= 510 534
+ 535 549
= 460 816
+ 816 0
= 461 818
imp 248 819
imp 817 820
= 477 8
= 478 11
imp 259 823
imp 822 824
all 825
+ 224 116
+ 827 315
= 828 8
+ 828 20
= 830 11
imp 205 831
imp 829 832
all 833
all 834
spec 212 510 255
spec 835 152 836
spec 826 534 837
spec 821 540 838
= 460 0
+ 523 1
+ 217 841
+ 521 842
+ 51 843
+ 522 537
+ 535 845
+ 51 846
+ 844 847
+ 843 846
= 849 533
+ 1 1
= 851 1
+ 546 1
+ 536 853
+ 522 854
+ 523 551
+ 217 856
+ 855 857
= 858 549
+ 51 855
+ 51 857
+ 860 861
= 862 559
imp 859 863
imp 852 864
+ 566 1
+ 550 866
+ 523 867
+ 546 571
+ 536 869
+ 868 870
= 871 8
+ 51 868
+ 51 870
+ 873 874
+ 51 8
= 875 876
imp 872 877
imp 852 878
all 879
= 851 20
+ 585 1
+ 570 882
+ 546 883
+ 566 590
+ 550 885
+ 884 886
= 887 8
+ 51 884
+ 51 886
+ 889 890
= 891 235
imp 888 892
imp 881 893
all 894
all 895
+ 604 1
+ 589 897
+ 566 898
+ 899 101
= 900 8
+ 51 899
+ 902 684
= 903 235
imp 901 904
imp 881 905
all 906
all 907
all 908
+ 619 684
= 910 235
imp 229 911
imp 881 912
all 913
all 914
all 915
all 916
spec 638 1 639
spec 917 843 918
spec 909 846 919
spec 896 1 920
spec 880 533 921
spec 865 0 922
spec 3 1 255
mp 852 923 924
+ 842 845
= 926 532
+ 854 856
= 928 548
+ 55 854
+ 51 856
+ 930 931
= 932 654
imp 929 933
imp 651 934
+ 867 869
= 936 8
+ 55 867
+ 51 869
+ 938 939
= 940 579
imp 937 941
imp 651 942
all 943
+ 883 885
= 945 8
+ 55 883
+ 51 885
+ 947 948
= 949 235
imp 946 950
imp 670 951
all 952
all 953
+ 898 101
= 955 8
+ 55 898
+ 957 684
= 958 235
imp 956 959
imp 670 960
all 961
all 962
all 963
spec 700 842 713
spec 964 845 965
spec 954 54 966
spec 944 532 967
spec 935 8 968
mp 651 969 719
+ 841 537
= 971 531
+ 853 551
= 973 547
+ 51 853
+ 55 551
+ 975 976
= 977 725
imp 974 978
imp 545 979
+ 866 571
= 981 8
+ 51 866
+ 55 571
+ 983 984
= 985 579
imp 982 986
imp 545 987
all 988
+ 882 590
= 990 8
+ 51 882
+ 55 590
+ 992 993
= 994 235
imp 991 995
imp 584 996
all 997
all 998
+ 897 101
= 1000 8
+ 51 897
+ 1002 611
= 1003 235
imp 1001 1004
imp 584 1005
all 1006
all 1007
all 1008
spec 627 841 640
spec 1009 537 1010
spec 999 54 1011
spec 989 531 1012
spec 980 20 1013
mp 545 1014 646
+ 55 1
+ 1016 770
= 1017 769
imp 545 1018
imp 651 1019
= 544 8
= 1017 579
imp 1021 1022
imp 651 1023
all 1024
= 1017 235
imp 1021 1026
imp 670 1027
all 1028
all 1029
+ 1 101
= 1031 8
+ 1016 684
= 1033 235
imp 1032 1034
imp 670 1035
all 1036
all 1037
all 1038
spec 700 1 713
spec 1039 54 1040
spec 1030 54 1041
spec 1025 54 1042
spec 1020 101 1043
mp 651 1044 719
mp 545 1045 646
mp 972 1015 1046
mp 927 970 1047
mp 850 925 1048
= 135 847
= 124 844
+ 535 855
= 122 1052
= 257 0
+ 1052 0
= 460 1055
imp 1054 1056
imp 1053 1057
= 476 8
= 265 0
= 477 11
imp 1060 1061
imp 1059 1062
all 1063
= 827 8
+ 827 20
= 1066 11
imp 205 1067
imp 1065 1068
all 1069
all 1070
spec 212 124 255
spec 1071 135 1072
spec 1064 844 1073
spec 1058 847 1074
= 122 0
+ 535 842
+ 51 1077
+ 536 1
+ 217 1079
+ 521 1080
+ 51 1081
+ 1078 1082
+ 1077 1081
= 1084 843
+ 217 854
+ 550 1
+ 536 1087
+ 522 1088
+ 1086 1089
= 1090 855
+ 51 1086
+ 51 1089
+ 1092 1093
= 1094 860
imp 1091 1095
imp 852 1096
+ 536 867
+ 570 1
+ 550 1099
+ 523 1100
+ 1098 1101
= 1102 8
+ 51 1098
+ 51 1101
+ 1104 1105
= 1106 876
imp 1103 1107
imp 852 1108
all 1109
+ 550 883
+ 589 1
+ 570 1112
+ 546 1113
+ 1111 1114
= 1115 8
+ 51 1111
+ 51 1114
+ 1117 1118
= 1119 235
imp 1116 1120
imp 881 1121
all 1122
all 1123
+ 570 898
+ 1125 101
= 1126 8
+ 51 1125
+ 1128 684
= 1129 235
imp 1127 1130
imp 881 1131
all 1132
all 1133
all 1134
spec 917 1077 918
spec 1135 1081 1136
spec 1124 1 1137
spec 1110 843 1138
spec 1097 0 1139
mp 852 1140 924
+ 842 1080
= 1142 842
+ 854 1088
= 1144 854
+ 51 854
+ 55 1088
+ 1146 1147
= 1148 930
imp 1145 1149
imp 545 1150
+ 867 1100
= 1152 8
+ 51 867
+ 55 1100
+ 1154 1155
= 1156 579
imp 1153 1157
imp 545 1158
all 1159
+ 883 1113
= 1161 8
+ 51 883
+ 55 1113
+ 1163 1164
= 1165 235
imp 1162 1166
imp 584 1167
all 1168
all 1169
+ 51 898
+ 1171 611
= 1172 235
imp 956 1173
imp 584 1174
all 1175
all 1176
all 1177
spec 627 842 640
spec 1178 1080 1179
spec 1170 54 1180
spec 1160 842 1181
spec 1151 8 1182
mp 545 1183 646
+ 841 1079
= 1185 841
+ 853 1087
= 1187 853
+ 51 1087
+ 975 1189
= 1190 975
imp 1188 1191
imp 852 1192
+ 866 1099
= 1194 8
+ 51 1099
+ 983 1196
= 1197 876
imp 1195 1198
imp 852 1199
all 1200
+ 882 1112
= 1202 8
+ 51 1112
+ 992 1204
= 1205 235
imp 1203 1206
imp 881 1207
all 1208
all 1209
+ 1002 684
= 1211 235
imp 1001 1212
imp 881 1213
all 1214
all 1215
all 1216
spec 917 841 918
spec 1217 1079 1218
spec 1210 1 1219
spec 1201 841 1220
spec 1193 20 1221
mp 852 1222 924
+ 51 1
+ 1016 1224
= 1225 1016
imp 852 1226
imp 651 1227
= 851 8
= 1225 579
imp 1229 1230
imp 651 1231
all 1232
= 1225 235
imp 1229 1234
imp 670 1235
all 1236
all 1237
spec 1039 1 1040
spec 1238 54 1239
spec 1233 1 1240
spec 1228 101 1241
mp 651 1242 719
mp 852 1243 924
mp 1186 1223 1244
mp 1143 1184 1245
mp 1085 1141 1246
= 8 1082
= 101 1078
+ 535 1086
= 116 1250
+ 1250 0
= 122 1252
imp 205 1253
imp 1251 1254
= 225 8
= 101 0
= 476 11
imp 1257 1258
imp 1256 1259
all 1260
= 224 8
+ 224 20
= 1263 11
imp 205 1264
imp 1262 1265
all 1266
all 1267
spec 212 101 255
spec 1268 8 1269
spec 1261 1078 1270
spec 1255 1082 1271
= 0 1250
= 1250 0
spec 6 101 255
+ 1 1077
+ 1 1086
= 1277 5
= 1086 0
+ 1 842
+ 1 854
= 1281 5
= 854 0
+ 1 841
+ 1 853
= 1285 5
= 853 0
+ 101 1
add0 101
law 1289
= 853 2
spec 56 101 255
refl 841
law 1293
subst 1291 523 101 1292 1294
subst 1287 1288 101 1290 1295
refl 1284
law 1297
subst 1286 841 101 1296 1298
+ 0 853
= 854 1300
spec 52 20 255
refl 842
law 1303
subst 1301 217 1 1302 1304
subst 1283 1284 1031 1299 1305
subst 1283 1031 101 1275 1306
refl 1280
law 1308
subst 1282 842 101 1307 1309
+ 0 854
= 1086 1311
spec 52 8 255
refl 1077
law 1314
subst 1312 535 1 1313 1315
subst 1279 1280 1031 1310 1316
subst 1279 1031 101 1275 1317
refl 1276
law 1319
subst 1278 1077 101 1318 1320
+ 0 1086
= 1250 1322
spec 52 0 255
refl 1078
law 1325
subst 1323 51 1 1324 1326
subst 1274 1276 1031 1321 1327
subst 1274 1031 101 1275 1328
subst 1273 1078 101 1329 1326
mp 1249 1272 1330
+ 535 1089
= 0 1332
= 1332 0
+ 1 8
spec 6 8 255
+ 1 1081
+ 1 1089
= 1338 5
= 1089 0
+ 8 1
add0 8
law 1342
+ 8 1080
+ 20 1088
= 1345 28
= 1088 0
add0 1
law 1348
+ 1 1079
+ 1 1087
= 1351 5
= 1087 0
= 1087 2
spec 52 101 255
refl 1079
law 1356
subst 1354 536 1 1355 1357
subst 1353 851 1 1349 1358
refl 1350
law 1360
subst 1352 1079 1 1359 1361
+ 0 1087
= 1088 1363
refl 1080
law 1365
subst 1364 217 1 1302 1366
subst 1347 1350 851 1362 1367
subst 1347 851 1 1349 1368
refl 1344
law 1370
subst 1346 1080 1 1369 1371
+ 0 1088
= 1089 1373
spec 56 8 255
refl 1081
law 1376
subst 1374 521 8 1375 1377
subst 1340 1344 1341 1372 1378
subst 1340 1341 8 1343 1379
refl 1337
law 1381
subst 1339 1081 8 1380 1382
+ 0 1089
= 1332 1384
refl 1082
law 1386
subst 1385 51 1 1324 1387
subst 1334 1337 1335 1383 1388
subst 1334 1335 8 1336 1389
subst 1333 1082 8 1390 1387
mp 1248 1331 1391
subst 1076 1083 844 1247 1392
mp 1051 1075 1393
+ 54 20
= 786 0
+ 51 539
+ 522 1079
+ 535 1398
+ 51 1399
+ 1397 1400
+ 539 1399
= 1402 846
+ 523 1087
+ 217 1404
+ 553 1405
= 1406 857
+ 51 553
+ 51 1405
+ 1408 1409
= 1410 861
imp 1407 1411
imp 852 1412
+ 546 1099
+ 536 1414
+ 573 1415
= 1416 8
+ 51 573
+ 51 1415
+ 1418 1419
= 1420 876
imp 1417 1421
imp 852 1422
all 1423
+ 566 1112
+ 550 1425
+ 592 1426
= 1427 8
+ 51 592
+ 51 1426
+ 1429 1430
= 1431 235
imp 1428 1432
imp 881 1433
all 1434
all 1435
* 1 603
+ 1437 54
+ 589 1438
+ 570 1439
+ 1440 101
= 1441 8
+ 51 1440
+ 1443 684
= 1444 235
imp 1442 1445
imp 881 1446
all 1447
all 1448
all 1449
spec 917 539 918
spec 1450 1399 1451
spec 1436 1 1452
spec 1424 846 1453
spec 1413 0 1454
mp 852 1455 924
+ 538 1398
= 1457 845
+ 552 1404
= 1459 856
+ 51 1404
+ 655 1461
= 1462 931
imp 1460 1463
imp 852 1464
+ 572 1414
= 1466 8
+ 51 1414
+ 664 1468
= 1469 876
imp 1467 1470
imp 852 1471
all 1472
+ 591 1425
= 1474 8
+ 51 1425
+ 674 1476
= 1477 235
imp 1475 1478
imp 881 1479
all 1480
all 1481
+ 1439 101
= 1483 8
+ 51 1439
+ 1485 684
= 1486 235
imp 1484 1487
imp 881 1488
all 1489
all 1490
all 1491
spec 917 538 918
spec 1492 1398 1493
spec 1482 1 1494
spec 1473 845 1495
spec 1465 8 1496
mp 852 1497 924
+ 537 1079
= 1499 537
+ 551 1087
= 1501 551
+ 55 1087
+ 726 1503
= 1504 976
imp 1502 1505
imp 545 1506
+ 571 1099
= 1508 8
+ 55 1099
+ 735 1510
= 1511 579
imp 1509 1512
imp 545 1513
all 1514
+ 590 1112
= 1516 8
+ 55 1112
+ 744 1518
= 1519 235
imp 1517 1520
imp 584 1521
all 1522
all 1523
+ 1438 101
= 1525 8
+ 51 1438
+ 1527 611
= 1528 235
imp 1526 1529
imp 584 1530
all 1531
all 1532
all 1533
spec 627 537 640
spec 1534 1079 1535
spec 1524 54 1536
spec 1515 537 1537
spec 1507 20 1538
mp 545 1539 646
+ 770 1224
= 1541 770
imp 651 1542
imp 852 1543
= 650 8
= 1541 876
imp 1545 1546
imp 852 1547
all 1548
= 1541 235
imp 1545 1550
imp 881 1551
all 1552
all 1553
+ 770 684
= 1555 235
imp 787 1556
imp 881 1557
all 1558
all 1559
all 1560
spec 917 54 918
spec 1561 1 1562
spec 1554 1 1563
spec 1549 54 1564
spec 1544 101 1565
mp 852 1566 924
mp 651 1567 719
mp 1500 1540 1568
mp 1458 1498 1569
mp 1403 1456 1570
= 20 1400
= 54 1397
+ 535 553
= 54 1574
+ 1574 0
= 786 1576
imp 1257 1577
imp 1575 1578
= 54 8
= 116 0
+ 54 116
= 1582 11
imp 1581 1583
imp 1580 1584
all 1585
= 1395 11
imp 205 1587
imp 1580 1588
all 1589
all 1590
spec 212 54 255
spec 1591 20 1592
spec 1586 1397 1593
spec 1579 1400 1594
= 54 539
= 54 0
+ 535 0
= 54 1598
imp 1597 1599
spec 222 0 255
spec 221 54 1601
spec 1600 539 1602
= 54 538
= 54 218
imp 1597 1605
+ 536 0
= 8 1607
imp 93 1608
all 1609
spec 222 8 255
spec 1610 54 1611
spec 1606 538 1612
= 54 537
= 54 1607
imp 1597 1615
+ 550 0
= 8 1617
imp 93 1618
all 1619
spec 222 20 255
spec 1620 54 1621
spec 1616 537 1622
= 54 54
= 54 1617
imp 1597 1625
+ 570 0
= 8 1627
imp 93 1628
all 1629
spec 222 101 255
spec 1630 54 1631
spec 1626 54 1632
refl 54
law 1634
mp 1624 1633 1635
mp 1614 1623 1636
mp 1604 1613 1637
mp 1596 1603 1638
mp 1573 1595 1639
+ 535 1405
= 0 1641
= 1641 0
+ 1 20
spec 6 20 255
+ 1 1399
+ 1 1405
= 1647 5
= 1405 0
+ 1 1398
+ 1 1404
= 1651 5
= 1404 0
+ 20 1
add0 20
law 1655
+ 20 1079
+ 101 1087
= 1658 102
refl 1657
law 1660
subst 1659 1079 1 1359 1661
= 1404 1363
spec 56 20 255
refl 1398
law 1665
subst 1663 522 20 1664 1666
subst 1653 1657 1654 1662 1667
subst 1653 1654 20 1656 1668
refl 1650
law 1670
subst 1652 1398 20 1669 1671
+ 0 1404
= 1405 1673
refl 1399
law 1675
subst 1674 535 1 1313 1676
subst 1649 1650 1644 1672 1677
subst 1649 1644 20 1645 1678
refl 1646
law 1680
subst 1648 1399 20 1679 1681
+ 0 1405
= 1641 1683
refl 1400
law 1685
subst 1684 51 1 1324 1686
subst 1643 1646 1644 1682 1687
subst 1643 1644 20 1645 1688
subst 1642 1400 20 1689 1686
mp 1572 1640 1690
subst 1396 1401 847 1571 1691
spec 215 20 255
subst 1054 1395 847 1692 1693
mp 1050 1394 1694
subst 840 848 534 1049 1695
mp 815 839 1696
+ 54 8
= 1698 0
+ 535 1080
+ 55 1700
+ 1397 1701
+ 539 1700
= 1703 539
+ 217 1088
+ 553 1705
= 1706 553
+ 55 1705
+ 1408 1708
= 1709 560
imp 1707 1710
imp 545 1711
+ 536 1100
+ 573 1713
= 1714 8
+ 55 1713
+ 1418 1716
= 1717 579
imp 1715 1718
imp 545 1719
all 1720
+ 550 1113
+ 592 1722
= 1723 8
+ 55 1722
+ 1429 1725
= 1726 235
imp 1724 1727
imp 584 1728
all 1729
all 1730
+ 1443 611
= 1732 235
imp 1442 1733
imp 584 1734
all 1735
all 1736
all 1737
spec 627 539 640
spec 1738 1700 1739
spec 1731 54 1740
spec 1721 539 1741
spec 1712 0 1742
mp 545 1743 646
+ 538 1080
= 1745 538
+ 552 1088
= 1747 552
+ 51 1088
+ 655 1749
= 1750 655
imp 1748 1751
imp 852 1752
+ 572 1100
= 1754 8
+ 51 1100
+ 664 1756
= 1757 876
imp 1755 1758
imp 852 1759
all 1760
+ 591 1113
= 1762 8
+ 51 1113
+ 674 1764
= 1765 235
imp 1763 1766
imp 881 1767
all 1768
all 1769
spec 1492 1080 1493
spec 1770 1 1771
spec 1761 538 1772
spec 1753 8 1773
mp 852 1774 924
+ 726 1189
= 1776 726
imp 1502 1777
imp 852 1778
+ 735 1196
= 1780 876
imp 1509 1781
imp 852 1782
all 1783
+ 744 1204
= 1785 235
imp 1517 1786
imp 881 1787
all 1788
all 1789
+ 1527 684
= 1791 235
imp 1526 1792
imp 881 1793
all 1794
all 1795
all 1796
spec 917 537 918
spec 1797 1079 1798
spec 1790 1 1799
spec 1784 537 1800
spec 1779 20 1801
mp 852 1802 924
mp 1500 1803 1568
mp 1746 1775 1804
mp 1704 1744 1805
= 0 1701
= 1698 1576
imp 93 1808
imp 1575 1809
spec 1591 0 1592
spec 1590 1397 1811
spec 1810 1701 1812
mp 1573 1813 1639
+ 521 1705
= 0 1815
= 1815 0
add0 0
law 1818
+ 0 1700
+ 8 1705
= 1821 11
= 1705 0
+ 1 1080
+ 1 1088
= 1825 5
refl 1824
law 1827
subst 1826 1080 1 1369 1828
= 1705 1373
refl 1700
law 1831
subst 1830 535 1 1313 1832
subst 1823 1824 851 1829 1833
subst 1823 851 1 1349 1834
refl 1820
law 1836
subst 1822 1700 1 1835 1837
+ 0 1705
= 1815 1839
spec 56 0 255
refl 1701
law 1842
subst 1840 55 0 1841 1843
subst 1817 1820 2 1838 1844
subst 1817 2 0 1819 1845
subst 1816 1701 0 1846 1843
mp 1807 1814 1847
subst 1699 1702 540 1806 1848
spec 215 0 255
subst 248 214 540 1849 1850
mp 814 1697 1851
subst 530 541 528 813 1852
refl 511
law 1854
subst 529 511 528 1853 1855
+ 51 1700
+ 528 1857
+ 527 1700
= 1859 527
+ 557 1705
= 1861 557
+ 51 1705
+ 562 1863
= 1864 562
imp 1862 1865
imp 651 1866
+ 566 524
+ 546 1868
+ 523 1869
+ 1870 1713
= 1871 8
+ 55 1870
+ 51 1713
+ 1873 1874
= 1875 579
imp 1872 1876
imp 651 1877
all 1878
+ 585 524
+ 566 1880
+ 546 1881
+ 1882 1722
= 1883 8
+ 55 1882
+ 51 1722
+ 1885 1886
= 1887 235
imp 1884 1888
imp 670 1889
all 1890
all 1891
+ 604 524
+ 585 1893
+ 566 1894
+ 1895 101
= 1896 8
+ 55 1895
+ 1898 684
= 1899 235
imp 1897 1900
imp 670 1901
all 1902
all 1903
all 1904
spec 700 527 713
spec 1905 1700 1906
spec 1892 54 1907
spec 1879 527 1908
spec 1867 0 1909
mp 651 1910 719
+ 526 1080
= 1912 526
+ 556 1088
= 1914 556
+ 657 1749
= 1916 657
imp 1915 1917
imp 651 1918
+ 1869 1100
= 1920 8
+ 55 1869
+ 1922 1756
= 1923 579
imp 1921 1924
imp 651 1925
all 1926
+ 1881 1113
= 1928 8
+ 55 1881
+ 1930 1764
= 1931 235
imp 1929 1932
imp 670 1933
all 1934
all 1935
+ 1894 101
= 1937 8
+ 55 1894
+ 1939 684
= 1940 235
imp 1938 1941
imp 670 1942
all 1943
all 1944
all 1945
spec 700 526 713
spec 1946 1080 1947
spec 1936 54 1948
spec 1927 526 1949
spec 1919 8 1950
mp 651 1951 719
+ 525 1079
= 1953 525
+ 555 1087
= 1955 555
+ 728 1189
= 1957 728
imp 1956 1958
imp 651 1959
+ 1868 1099
= 1961 8
+ 55 1868
+ 1963 1196
= 1964 579
imp 1962 1965
imp 651 1966
all 1967
+ 1880 1112
= 1969 8
+ 55 1880
+ 1971 1204
= 1972 235
imp 1970 1973
imp 670 1974
all 1975
all 1976
+ 1893 101
= 1978 8
+ 55 1893
+ 1980 684
= 1981 235
imp 1979 1982
imp 670 1983
all 1984
all 1985
all 1986
spec 700 525 713
spec 1987 1079 1988
spec 1977 54 1989
spec 1968 525 1990
spec 1960 20 1991
mp 651 1992 719
+ 524 1
= 1994 524
+ 772 1224
= 1996 772
imp 1995 1997
imp 651 1998
= 1994 8
= 1996 579
imp 2000 2001
imp 651 2002
all 2003
= 1996 235
imp 2000 2005
imp 670 2006
all 2007
all 2008
+ 524 101
= 2010 8
+ 772 684
= 2012 235
imp 2011 2013
imp 670 2014
all 2015
all 2016
all 2017
spec 700 524 713
spec 2018 1 2019
spec 2009 54 2020
spec 2004 524 2021
spec 1999 101 2022
mp 651 2023 719
spec 3 524 255
mp 1995 2024 2025
mp 1954 1993 2026
mp 1913 1952 2027
mp 1860 1911 2028
= 1 1857
= 512 528
+ 521 557
= 451 2032
= 1 0
+ 2032 0
= 519 2035
imp 2034 2036
imp 2033 2037
= 474 8
+ 474 1
= 2040 11
imp 2034 2041
imp 2039 2042
all 2043
= 497 8
+ 497 20
= 2046 11
imp 205 2047
imp 2045 2048
all 2049
all 2050
spec 212 512 255
spec 2051 1 2052
spec 2044 528 2053
spec 2038 1857 2054
= 451 0
+ 54 458
+ 54 450
= 2058 0
+ 55 533
+ 1397 2060
+ 539 533
= 2062 527
+ 553 549
= 2064 557
+ 55 549
+ 1408 2066
= 2067 562
imp 2065 2068
imp 545 2069
+ 573 569
= 2071 8
+ 55 569
+ 1418 2073
= 2074 579
imp 2072 2075
imp 545 2076
all 2077
+ 592 588
= 2079 8
+ 55 588
+ 1429 2081
= 2082 235
imp 2080 2083
imp 584 2084
all 2085
all 2086
spec 1738 533 1739
spec 2087 54 2088
spec 2078 527 2089
spec 2070 0 2090
mp 545 2091 646
+ 538 532
= 2093 526
+ 552 548
= 2095 556
+ 655 654
= 2097 657
imp 2096 2098
imp 545 2099
+ 572 568
= 2101 8
+ 664 663
= 2103 579
imp 2102 2104
imp 545 2105
all 2106
+ 591 587
= 2108 8
+ 674 673
= 2110 235
imp 2109 2111
imp 584 2112
all 2113
all 2114
+ 1485 611
= 2116 235
imp 1484 2117
imp 584 2118
all 2119
all 2120
all 2121
spec 627 538 640
spec 2122 532 2123
spec 2115 54 2124
spec 2107 526 2125
spec 2100 8 2126
mp 545 2127 646
+ 537 531
= 2129 525
+ 551 547
= 2131 555
+ 726 725
= 2133 728
imp 2132 2134
imp 545 2135
+ 571 567
= 2137 8
+ 735 734
= 2139 579
imp 2138 2140
imp 545 2141
all 2142
+ 590 586
= 2144 8
+ 744 743
= 2146 235
imp 2145 2147
imp 584 2148
all 2149
all 2150
spec 1534 531 1535
spec 2151 54 2152
spec 2143 525 2153
spec 2136 20 2154
mp 545 2155 646
+ 770 769
= 2157 772
imp 768 2158
imp 545 2159
= 2157 579
imp 776 2161
imp 545 2162
all 2163
= 2157 235
imp 776 2165
imp 584 2166
all 2167
all 2168
+ 770 611
= 2170 235
imp 787 2171
imp 584 2172
all 2173
all 2174
all 2175
spec 627 54 640
spec 2176 54 2177
spec 2169 54 2178
spec 2164 524 2179
spec 2160 101 2180
mp 545 2181 646
mp 768 2182 809
mp 2130 2156 2183
mp 2094 2128 2184
mp 2063 2092 2185
= 458 2060
= 450 0
= 2058 1576
imp 2188 2189
imp 1575 2190
= 473 0
+ 54 473
= 2193 11
imp 2192 2194
imp 1580 2195
all 2196
spec 1591 458 1592
spec 2197 1397 2198
spec 2191 2060 2199
mp 1573 2200 1639
+ 522 841
+ 535 2202
+ 55 2203
+ 521 538
+ 51 2205
+ 2204 2206
+ 2203 2205
= 2208 533
+ 523 853
+ 217 2210
+ 522 552
+ 2211 2212
= 2213 549
+ 55 2211
+ 51 2212
+ 2215 2216
= 2217 2066
imp 2214 2218
imp 651 2219
+ 546 866
+ 536 2221
+ 523 572
+ 2222 2223
= 2224 8
+ 55 2222
+ 51 2223
+ 2226 2227
= 2228 579
imp 2225 2229
imp 651 2230
all 2231
+ 566 882
+ 550 2233
+ 546 591
+ 2234 2235
= 2236 8
+ 55 2234
+ 51 2235
+ 2238 2239
= 2240 235
imp 2237 2241
imp 670 2242
all 2243
all 2244
+ 585 897
+ 570 2246
+ 2247 101
= 2248 8
+ 55 2247
+ 2250 684
= 2251 235
imp 2249 2252
imp 670 2253
all 2254
all 2255
all 2256
spec 700 2203 713
spec 2257 2205 2258
spec 2245 54 2259
spec 2232 533 2260
spec 2220 0 2261
mp 651 2262 719
+ 2202 538
= 2264 532
+ 2210 552
= 2266 548
+ 51 2210
+ 55 552
+ 2268 2269
= 2270 654
imp 2267 2271
imp 545 2272
+ 2221 572
= 2274 8
+ 51 2221
+ 55 572
+ 2276 2277
= 2278 579
imp 2275 2279
imp 545 2280
all 2281
+ 2233 591
= 2283 8
+ 51 2233
+ 55 591
+ 2285 2286
= 2287 235
imp 2284 2288
imp 584 2289
all 2290
all 2291
+ 2246 101
= 2293 8
+ 51 2246
+ 2295 611
= 2296 235
imp 2294 2297
imp 584 2298
all 2299
all 2300
all 2301
spec 627 2202 640
spec 2302 538 2303
spec 2292 54 2304
spec 2282 532 2305
spec 2273 8 2306
mp 545 2307 646
+ 55 853
+ 2309 726
= 2310 725
imp 974 2311
imp 651 2312
+ 55 866
+ 2314 735
= 2315 579
imp 982 2316
imp 651 2317
all 2318
+ 55 882
+ 2320 744
= 2321 235
imp 991 2322
imp 670 2323
all 2324
all 2325
+ 55 897
+ 2327 684
= 2328 235
imp 1001 2329
imp 670 2330
all 2331
all 2332
all 2333
spec 700 841 713
spec 2334 537 2335
spec 2326 54 2336
spec 2319 531 2337
spec 2313 20 2338
mp 651 2339 719
mp 972 2340 1046
mp 2265 2308 2341
mp 2209 2263 2342
= 9 2206
= 457 2204
+ 521 2211
= 449 2346
+ 2346 0
= 450 2348
imp 259 2349
imp 2347 2350
= 472 8
= 473 11
imp 1054 2353
imp 2352 2354
all 2355
= 495 8
+ 495 20
= 2358 11
imp 205 2359
imp 2357 2360
all 2361
all 2362
spec 212 457 255
spec 2363 9 2364
spec 2356 2204 2365
spec 2351 2206 2366
= 449 0
+ 55 1077
+ 1400 2369
+ 1399 1077
= 2371 2203
+ 1405 1086
= 2373 2211
+ 55 1086
+ 1409 2375
= 2376 2215
imp 2374 2377
imp 545 2378
+ 1415 1098
= 2380 8
+ 55 1098
+ 1419 2382
= 2383 579
imp 2381 2384
imp 545 2385
all 2386
+ 1426 1111
= 2388 8
+ 55 1111
+ 1430 2390
= 2391 235
imp 2389 2392
imp 584 2393
all 2394
all 2395
+ 1437 1
+ 585 2397
+ 570 2398
+ 2399 101
= 2400 8
+ 51 2399
+ 2402 611
= 2403 235
imp 2401 2404
imp 584 2405
all 2406
all 2407
all 2408
spec 627 1399 640
spec 2409 1077 2410
spec 2396 54 2411
spec 2387 2203 2412
spec 2379 0 2413
mp 545 2414 646
+ 1398 842
= 2416 2202
+ 1404 854
= 2418 2210
+ 1461 1146
= 2420 2268
imp 2419 2421
imp 852 2422
+ 1414 867
= 2424 8
+ 1468 1154
= 2426 876
imp 2425 2427
imp 852 2428
all 2429
+ 1425 883
= 2431 8
+ 1476 1163
= 2433 235
imp 2432 2434
imp 881 2435
all 2436
all 2437
+ 2398 101
= 2439 8
+ 51 2398
+ 2441 684
= 2442 235
imp 2440 2443
imp 881 2444
all 2445
all 2446
all 2447
spec 917 1398 918
spec 2448 842 2449
spec 2438 1 2450
spec 2430 2202 2451
spec 2423 8 2452
mp 852 2453 924
+ 1079 841
= 2455 841
+ 1087 853
= 2457 853
+ 1503 975
= 2459 2309
imp 2458 2460
imp 651 2461
+ 1099 866
= 2463 8
+ 1510 983
= 2465 579
imp 2464 2466
imp 651 2467
all 2468
+ 1112 882
= 2470 8
+ 1518 992
= 2472 235
imp 2471 2473
imp 670 2474
all 2475
all 2476
+ 2397 101
= 2478 8
+ 55 2397
+ 2480 684
= 2481 235
imp 2479 2482
imp 670 2483
all 2484
all 2485
all 2486
spec 700 1079 713
spec 2487 841 2488
spec 2477 54 2489
spec 2469 841 2490
spec 2462 20 2491
mp 651 2492 719
+ 1224 1016
= 2494 1016
imp 852 2495
imp 545 2496
= 2494 579
imp 1229 2498
imp 545 2499
all 2500
= 2494 235
imp 1229 2502
imp 584 2503
all 2504
all 2505
+ 1224 611
= 2507 235
imp 1032 2508
imp 584 2509
all 2510
all 2511
all 2512
spec 627 1 640
spec 2513 1 2514
spec 2506 54 2515
spec 2501 1 2516
spec 2497 101 2517
mp 545 2518 646
mp 852 2519 924
mp 2456 2493 2520
mp 2417 2454 2521
mp 2372 2415 2522
= 102 2369
= 101 1641
= 448 0
+ 1641 0
= 449 2527
imp 2526 2528
imp 2525 2529
= 116 8
= 471 0
= 472 11
imp 2532 2533
imp 2531 2534
all 2535
= 471 11
imp 205 2537
imp 1256 2538
all 2539
all 2540
spec 212 20 255
spec 2541 102 2542
spec 2536 1400 2543
spec 2530 2369 2544
mp 1572 2545 1690
+ 1078 1701
+ 1077 1700
= 2548 1077
+ 1086 1705
= 2550 1086
+ 1092 1708
= 2552 2375
imp 2551 2553
imp 545 2554
+ 1098 1713
= 2556 8
+ 1104 1716
= 2558 579
imp 2557 2559
imp 545 2560
all 2561
+ 1111 1722
= 2563 8
+ 1117 1725
= 2565 235
imp 2564 2566
imp 584 2567
all 2568
all 2569
+ 1128 611
= 2571 235
imp 1127 2572
imp 584 2573
all 2574
all 2575
all 2576
spec 627 1077 640
spec 2577 1700 2578
spec 2570 54 2579
spec 2562 1077 2580
spec 2555 0 2581
mp 545 2582 646
+ 1146 1749
= 2584 1146
imp 1145 2585
imp 852 2586
+ 1154 1756
= 2588 876
imp 1153 2589
imp 852 2590
all 2591
+ 1163 1764
= 2593 235
imp 1162 2594
imp 881 2595
all 2596
all 2597
+ 1171 684
= 2599 235
imp 956 2600
imp 881 2601
all 2602
all 2603
all 2604
spec 917 842 918
spec 2605 1080 2606
spec 2598 1 2607
spec 2592 842 2608
spec 2587 8 2609
mp 852 2610 924
mp 1143 2611 1245
mp 2549 2583 2612
= 448 1252
imp 93 2614
imp 1251 2615
spec 1268 0 1269
spec 2540 1078 2617
spec 2616 1701 2618
mp 1249 2619 1330
mp 1807 2620 1847
subst 2526 2547 2369 2613 2621
mp 2524 2546 2622
subst 2368 2370 2204 2523 2623
mp 2345 2367 2624
= 1395 0
+ 1397 1082
+ 539 1081
= 2628 2205
+ 553 1089
= 2630 2212
+ 1408 1093
= 2632 2216
imp 2631 2633
imp 852 2634
+ 573 1101
= 2636 8
+ 1418 1105
= 2638 876
imp 2637 2639
imp 852 2640
all 2641
+ 592 1114
= 2643 8
+ 1429 1118
= 2645 235
imp 2644 2646
imp 881 2647
all 2648
all 2649
spec 1450 1081 1451
spec 2650 1 2651
spec 2642 2205 2652
spec 2635 0 2653
mp 852 2654 924
+ 655 1147
= 2656 2269
imp 1748 2657
imp 545 2658
+ 664 1155
= 2660 579
imp 1755 2661
imp 545 2662
all 2663
+ 674 1164
= 2665 235
imp 1763 2666
imp 584 2667
all 2668
all 2669
spec 2122 1080 2123
spec 2670 54 2671
spec 2664 538 2672
spec 2659 8 2673
mp 545 2674 646
mp 1746 2675 1804
mp 2629 2655 2676
= 1395 1576
imp 205 2678
imp 1575 2679
= 786 11
imp 1257 2681
imp 1580 2682
all 2683
spec 1591 8 1592
spec 2684 1397 2685
spec 2680 1082 2686
mp 1573 2687 1639
mp 1248 2688 1391
subst 2626 2627 2206 2677 2689
spec 215 8 255
subst 259 1698 2206 2690 2691
mp 2344 2625 2692
subst 2188 2207 2060 2343 2693
mp 2187 2201 2694
subst 2059 2061 528 2186 2695
spec 215 458 255
subst 2056 2057 528 2696 2697
mp 2031 2055 2698
= 1 1700
= 1 1598
imp 2034 2701
spec 221 1 1601
spec 2702 1700 2703
= 1 1080
= 1 218
imp 2034 2706
spec 1610 1 1611
spec 2707 1080 2708
= 1 1079
= 1 1607
imp 2034 2711
spec 1620 1 1621
spec 2712 1079 2713
= 1 1
= 1 1617
imp 2034 2716
spec 1630 1 1631
spec 2717 1 2718
refl 1
law 2720
mp 2715 2719 2721
mp 2710 2714 2722
mp 2705 2709 2723
mp 2700 2704 2724
mp 2030 2699 2725
subst 520 1858 528 2029 2726
subst 520 528 511 1856 2727
mp 517 518 2728
intro 2729
mp 470 515 2730
+ 460 0
= 2732 449
imp 2733 83
all 2734
imp 2735 83
+ 477 0
= 2737 472
imp 2738 83
all 2739
imp 2740 83
+ 472 8
= 483 2742
imp 2743 83
all 2744
imp 2745 83
imp 171 2746
imp 2741 2747
+ 828 0
= 2749 495
imp 2750 83
all 2751
imp 2752 83
+ 830 0
+ 495 8
= 2754 2755
imp 2756 83
all 2757
imp 2758 83
imp 97 2759
imp 2753 2760
all 2761
+ 603 225
s 224
+ 2763 2764
+ 2765 0
= 2766 101
imp 2767 83
all 2768
imp 2769 83
+ 2765 20
+ 2771 0
= 2772 124
imp 2773 83
all 2774
imp 2775 83
imp 97 2776
imp 2770 2777
all 2778
all 2779
spec 133 510 255
spec 2780 457 2781
spec 2762 152 2782
spec 2748 9 2783
= 292 448
imp 2785 83
all 2786
imp 2787 83
= 123 101
imp 2789 83
all 2790
imp 2791 83
+ 476 0
= 2793 116
imp 2794 83
all 2795
imp 2796 83
= 305 8
imp 2798 83
all 2799
imp 2800 83
= 2737 448
imp 2802 83
all 2803
imp 2804 83
imp 2801 2805
imp 2797 2806
+ 827 0
= 2808 225
imp 2809 83
all 2810
imp 2811 83
+ 1066 0
= 2813 262
imp 2814 83
all 2815
imp 2816 83
imp 97 2817
imp 2812 2818
all 2819
+ 2763 0
= 2821 101
imp 2822 83
all 2823
imp 2824 83
+ 2763 20
+ 2826 0
= 2827 124
imp 2828 83
all 2829
imp 2830 83
imp 97 2831
imp 2825 2832
all 2833
all 2834
spec 133 124 255
spec 2835 20 2836
spec 2820 135 2837
spec 2807 102 2838
= 2793 8
imp 2840 83
all 2841
imp 2842 83
imp 1076 2843
spec 99 124 255
spec 2844 20 2845
mp 246 2846 255
mp 2792 2839 2847
= 135 102
imp 1054 2801
spec 99 135 255
spec 2850 102 2851
= 0 448
refl 102
law 2854
subst 2853 102 135 255 2855
mp 2849 2852 2856
mp 2788 2848 2857
mp 2736 2784 2858
mp 444 2859 255
mp 466 2731 2860
mp 456 459 2861
intro 2862
mp 445 447 2863
mp 171 440 2864
s 135
+ 2866 0
= 2867 8
imp 2868 83
all 2869
imp 2870 83
imp 2871 83
s 257
+ 2873 0
= 2874 8
imp 2875 83
all 2876
imp 2877 83
imp 2878 83
imp 2879 436
spec 202 9 255
spec 2880 0 2881
+ 460 8
s 2883
+ 2884 0
= 2885 2883
imp 2886 83
all 2887
imp 2888 83
+ 510 0
spec 148 2890 255
+ 449 2866
+ 2892 0
= 2893 2883
imp 2894 83
all 2895
imp 2896 83
= 2885 2892
imp 2898 83
all 2899
imp 2900 83
+ 477 20
s 2902
+ 2903 0
+ 472 2873
= 2904 2905
imp 2906 83
all 2907
imp 2908 83
+ 2905 0
= 2910 8
imp 2911 83
all 2912
imp 2913 83
= 2904 8
imp 2915 83
all 2916
imp 2917 83
imp 2914 2918
imp 2909 2919
+ 828 101
s 2921
+ 2922 0
= 2923 20
imp 2924 83
all 2925
imp 2926 83
= 2923 8
imp 2928 83
all 2929
imp 2930 83
imp 97 2931
imp 2927 2932
all 2933
s 9
+ 457 2935
s 2890
spec 114 2937 255
spec 2934 2936 2938
spec 2920 2890 2939
+ 2937 1
= 2941 2936
spec 2899 1 255
+ 2884 1
= 2944 0
= 0 2892
= 2892 0
+ 536 524
+ 217 2948
+ 521 2949
+ 51 2950
+ 2204 2951
+ 2203 2950
= 2953 527
+ 550 524
+ 536 2955
+ 522 2956
+ 2211 2957
= 2958 557
+ 51 2957
+ 2215 2960
= 2961 562
imp 2959 2962
imp 651 2963
+ 570 524
+ 550 2965
+ 523 2966
+ 2222 2967
= 2968 8
+ 51 2967
+ 2226 2970
= 2971 579
imp 2969 2972
imp 651 2973
all 2974
+ 589 524
+ 570 2976
+ 546 2977
+ 2234 2978
= 2979 8
+ 51 2978
+ 2238 2981
= 2982 235
imp 2980 2983
imp 670 2984
all 2985
all 2986
spec 2257 2950 2258
spec 2987 54 2988
spec 2975 527 2989
spec 2964 0 2990
mp 651 2991 719
+ 2202 2949
= 2993 526
+ 2210 2956
= 2995 556
+ 55 2956
+ 2268 2997
= 2998 657
imp 2996 2999
imp 545 3000
+ 2221 2966
= 3002 8
+ 55 2966
+ 2276 3004
= 3005 579
imp 3003 3006
imp 545 3007
all 3008
+ 2233 2977
= 3010 8
+ 55 2977
+ 2285 3012
= 3013 235
imp 3011 3014
imp 584 3015
all 3016
all 3017
spec 2302 2949 2303
spec 3018 54 3019
spec 3009 526 3020
spec 3001 8 3021
mp 545 3022 646
+ 841 2948
= 3024 525
+ 853 2955
= 3026 555
+ 51 2955
+ 2309 3028
= 3029 728
imp 3027 3030
imp 651 3031
+ 866 2965
= 3033 8
+ 51 2965
+ 2314 3035
= 3036 579
imp 3034 3037
imp 651 3038
all 3039
+ 882 2976
= 3041 8
+ 51 2976
+ 2320 3043
= 3044 235
imp 3042 3045
imp 670 3046
all 3047
all 3048
spec 2334 2948 2335
spec 3049 54 3050
spec 3040 525 3051
spec 3032 20 3052
mp 651 3053 719
+ 1 524
= 3055 524
+ 51 524
+ 1016 3057
= 3058 772
imp 3056 3059
imp 651 3060
= 3055 8
= 3058 579
imp 3062 3063
imp 651 3064
all 3065
= 3058 235
imp 3062 3067
imp 670 3068
all 3069
all 3070
spec 1039 524 1040
spec 3071 54 3072
spec 3066 524 3073
spec 3061 101 3074
mp 651 3075 719
spec 6 524 255
mp 3056 3076 3077
mp 3025 3054 3078
mp 2994 3023 3079
mp 2954 2992 3080
= 2935 2951
= 2866 0
= 2892 2348
imp 3083 3084
imp 2347 3085
= 2873 0
= 2905 11
imp 3087 3088
imp 2352 3089
all 3090
spec 2363 2935 2364
spec 3091 2204 3092
spec 3086 2951 3093
mp 2345 3094 2624
+ 54 9
+ 54 135
= 3097 0
+ 1397 2206
+ 539 2205
= 3100 2950
+ 553 2212
= 3102 2957
+ 1408 2216
= 3104 2960
imp 3103 3105
imp 852 3106
+ 573 2223
= 3108 8
+ 1418 2227
= 3110 876
imp 3109 3111
imp 852 3112
all 3113
+ 592 2235
= 3115 8
+ 1429 2239
= 3117 235
imp 3116 3118
imp 881 3119
all 3120
all 3121
spec 1450 2205 1451
spec 3122 1 3123
spec 3114 2950 3124
spec 3107 0 3125
mp 852 3126 924
+ 538 538
= 3128 2949
+ 552 552
= 3130 2956
+ 655 2269
= 3132 2997
imp 3131 3133
imp 545 3134
+ 572 572
= 3136 8
+ 664 2277
= 3138 579
imp 3137 3139
imp 545 3140
all 3141
+ 591 591
= 3143 8
+ 674 2286
= 3145 235
imp 3144 3146
imp 584 3147
all 3148
all 3149
spec 2122 538 2123
spec 3150 54 3151
spec 3142 2949 3152
spec 3135 8 3153
mp 545 3154 646
+ 537 537
= 3156 2948
+ 551 551
= 3158 2955
+ 726 726
= 3160 3028
imp 3159 3161
imp 852 3162
+ 571 571
= 3164 8
+ 735 735
= 3166 876
imp 3165 3167
imp 852 3168
all 3169
+ 590 590
= 3171 8
+ 744 744
= 3173 235
imp 3172 3174
imp 881 3175
all 3176
all 3177
spec 1797 537 1798
spec 3178 1 3179
spec 3170 2948 3180
spec 3163 20 3181
mp 852 3182 924
+ 770 770
= 3184 3057
imp 768 3185
imp 852 3186
= 3184 876
imp 776 3188
imp 852 3189
all 3190
= 3184 235
imp 776 3192
imp 881 3193
all 3194
all 3195
spec 1561 54 1562
spec 3196 1 3197
spec 3191 524 3198
spec 3187 101 3199
mp 852 3200 924
mp 768 3201 809
mp 3157 3183 3202
mp 3129 3155 3203
mp 3101 3127 3204
= 3097 1576
imp 259 3206
imp 1575 3207
+ 54 257
= 3209 11
imp 1054 3210
imp 1580 3211
all 3212
spec 1591 9 1592
spec 3213 1397 3214
spec 3208 2206 3215
mp 1573 3216 1639
mp 2344 3217 2692
subst 3098 3099 2951 3205 3218
spec 215 9 255
subst 3083 3096 2951 3219 3220
mp 3082 3095 3221
subst 2947 2952 528 3081 3222
refl 2936
law 3224
subst 2946 2936 528 3223 3225
= 2937 528
= 2884 2032
= 2944 2035
imp 2034 3229
imp 3228 3230
= 2903 8
+ 2903 1
= 3233 11
imp 2034 3234
imp 3232 3235
all 3236
= 2922 8
+ 2922 20
= 3239 11
imp 205 3240
imp 3238 3241
all 3242
all 3243
spec 212 2937 255
spec 3244 1 3245
spec 3237 528 3246
spec 3231 1857 3247
= 2884 0
+ 54 2890
+ 54 2883
= 3251 0
= 2890 2060
= 2883 0
= 3251 1576
imp 3254 3255
imp 1575 3256
= 2902 0
+ 54 2902
= 3259 11
imp 3258 3260
imp 1580 3261
all 3262
spec 1591 2890 1592
spec 3263 1397 3264
spec 3257 2060 3265
mp 1573 3266 1639
+ 534 1701
+ 533 1700
= 3269 533
+ 549 1705
= 3271 549
+ 559 1708
= 3273 2066
imp 3272 3274
imp 545 3275
+ 569 1713
= 3277 8
+ 576 1716
= 3279 579
imp 3278 3280
imp 545 3281
all 3282
+ 588 1722
= 3284 8
+ 595 1725
= 3286 235
imp 3285 3287
imp 584 3288
all 3289
all 3290
spec 618 1700 641
spec 3291 54 3292
spec 3283 533 3293
spec 3276 0 3294
mp 545 3295 646
+ 532 1080
= 3297 532
+ 548 1088
= 3299 548
+ 654 1749
= 3301 654
imp 3300 3302
imp 651 3303
+ 568 1100
= 3305 8
+ 663 1756
= 3307 579
imp 3306 3308
imp 651 3309
all 3310
+ 587 1113
= 3312 8
+ 673 1764
= 3314 235
imp 3313 3315
imp 670 3316
all 3317
all 3318
spec 691 1080 714
spec 3319 54 3320
spec 3311 532 3321
spec 3304 8 3322
mp 651 3323 719
+ 531 1079
= 3325 531
+ 547 1087
= 3327 547
+ 725 1189
= 3329 725
imp 3328 3330
imp 651 3331
+ 567 1099
= 3333 8
+ 734 1196
= 3335 579
imp 3334 3336
imp 651 3337
all 3338
+ 586 1112
= 3340 8
+ 743 1204
= 3342 235
imp 3341 3343
imp 670 3344
all 3345
all 3346
spec 760 1079 761
spec 3347 54 3348
spec 3339 531 3349
spec 3332 20 3350
mp 651 3351 719
+ 769 1224
= 3353 769
imp 651 3354
imp 651 3355
= 3353 579
imp 1545 3357
imp 651 3358
all 3359
= 3353 235
imp 1545 3361
imp 670 3362
all 3363
all 3364
spec 794 1 795
spec 3365 54 3366
spec 3360 54 3367
spec 3356 101 3368
mp 651 3369 719
mp 651 3370 719
mp 3326 3352 3371
mp 3298 3324 3372
mp 3270 3296 3373
= 2883 818
imp 93 3375
imp 817 3376
= 2902 11
imp 205 3378
imp 822 3379
all 3380
spec 835 0 836
spec 3381 534 3382
spec 3377 1701 3383
mp 815 3384 1696
mp 1807 3385 1847
subst 3254 3268 2060 3374 3386
mp 3253 3267 3387
subst 3252 2061 528 2186 3388
spec 215 2890 255
subst 3249 3250 528 3389 3390
mp 3227 3248 3391
mp 2030 3392 2725
subst 2945 1858 528 2029 3393
subst 2945 528 2936 3226 3394
mp 2942 2943 3395
intro 3396
mp 2901 2940 3397
+ 449 0
= 3399 460
imp 3400 83
all 3401
imp 3402 83
+ 472 0
= 3404 477
imp 3405 83
all 3406
imp 3407 83
+ 477 8
= 2910 3409
imp 3410 83
all 3411
imp 3412 83
imp 2878 3413
imp 3408 3414
+ 495 0
= 3416 828
imp 3417 83
all 3418
imp 3419 83
+ 2358 0
+ 828 8
= 3421 3422
imp 3423 83
all 3424
imp 3425 83
imp 97 3426
imp 3420 3427
all 3428
+ 603 116
+ 224 3430
+ 3431 0
= 3432 101
imp 3433 83
all 3434
imp 3435 83
+ 3431 20
+ 3437 0
= 3438 124
imp 3439 83
all 3440
imp 3441 83
imp 97 3442
imp 3436 3443
all 3444
all 3445
spec 133 457 255
spec 3446 510 3447
spec 3429 2935 3448
spec 3415 0 3449
+ 448 0
= 3451 257
imp 3452 83
all 3453
imp 3454 83
= 102 122
imp 3456 83
all 3457
imp 3458 83
= 117 476
imp 3460 83
all 3461
imp 3462 83
+ 471 0
= 3464 8
imp 3465 83
all 3466
imp 3467 83
+ 476 8
= 3404 3469
imp 3470 83
all 3471
imp 3472 83
imp 3468 3473
imp 3463 3474
= 264 827
imp 3476 83
all 3477
imp 3478 83
+ 827 8
= 3464 3480
imp 3481 83
all 3482
imp 3483 83
imp 97 3484
imp 3479 3485
all 3486
= 272 101
imp 3488 83
all 3489
imp 3490 83
+ 1263 0
= 3492 124
imp 3493 83
all 3494
imp 3495 83
imp 97 3496
imp 3491 3497
all 3498
all 3499
spec 133 20 255
spec 3500 124 3501
spec 3487 102 3502
spec 3475 135 3503
= 20 124
imp 1257 348
spec 99 20 255
spec 3506 124 3507
= 0 122
refl 124
law 3510
subst 3509 124 20 255 3511
mp 3505 3508 3512
mp 3459 3504 3513
imp 2526 3468
spec 99 102 255
spec 3515 135 3516
mp 247 3517 255
mp 3455 3514 3518
mp 3403 3450 3519
mp 2871 3520 255
mp 2897 3398 3521
mp 2889 2891 3522
intro 3523
mp 2872 2882 3524
mp 428 2865 3525
intro 3526
intro 3527
gen 3528
gen 3529
gen 3530
gen 3531
mp 254 424 3532
intro 3533
* 603 8
+ 3535 225
* 224 8
+ 3537 116
+ 3536 3538
= 3539 0
* 226 0
+ 3541 228
+ 603 224
* 3543 8
+ 225 116
+ 3544 3545
= 3546 0
+ 70 228
* 101 8
+ 3549 3545
+ 3549 0
= 3550 3551
refl 3548
law 3553
subst 3552 228 8 255 3554
+ 64 3545
= 3546 3556
refl 3542
law 3558
subst 3557 226 20 255 3559
subst 3547 3548 235 3555 3560
* 0 225
* 0 224
+ 101 116
+ 3563 3564
+ 3562 3565
= 0 3546
+ 3562 3563
+ 3568 3564
* 8 224
* 8 603
+ 3570 3571
+ 3572 0
+ 3571 0
+ 3570 3574
= 3573 3575
* 20 603
+ 3577 8
+ 3578 0
+ 3577 11
= 3579 3580
all 3581
spec 26 3562 255
spec 3582 3563 3583
spec 3576 3564 3584
+ 3568 228
+ 3572 3545
= 3587 3573
+ 0 225
= 264 3589
spec 18 116 255
spec 3590 101 3591
refl 3586
law 3593
subst 3588 228 3564 3592 3594
+ 0 3545
= 3546 3596
= 3544 0
+ 225 224
* 3599 0
+ 224 603
* 3601 8
= 3602 0
+ 232 230
+ 3537 3535
= 3605 0
+ 3562 230
+ 3570 3535
+ 3570 0
= 3608 3609
* 603 0
* 0 603
= 3611 3612
spec 66 224 255
spec 3613 0 3614
refl 3607
law 3616
subst 3610 230 3563 3615 3617
+ 0 3535
= 3605 3619
= 230 3563
spec 66 225 255
spec 3621 0 3622
refl 3604
law 3624
subst 3620 232 3562 3623 3625
subst 3606 3607 3568 3618 3626
* 3601 0
+ 230 3611
= 3628 3629
+ 603 8
* 3631 0
+ 3611 59
= 3632 3633
all 3634
spec 80 225 255
spec 3635 224 3636
spec 3630 0 3637
subst 3603 3604 3568 3627 3638
= 3544 64
+ 603 0
+ 0 603
= 3641 3642
spec 18 224 255
spec 3643 225 3644
refl 3541
law 3646
subst 3640 226 3599 3645 3647
subst 3598 3600 3568 3639 3648
subst 3597 3541 3568 3649 3559
subst 3547 3586 3569 3595 3650
subst 3547 3569 3566 3585 3651
subst 3567 3542 3566 3652 3559
+ 3563 116
+ 3562 101
+ 3654 3655
+ 3571 225
+ 3570 116
+ 3657 3658
= 3659 0
+ 3562 3564
+ 3563 3661
+ 3571 3609
= 3663 3575
v n8
* 20 3665
+ 3666 11
+ 3666 0
+ 8 3668
= 3667 3669
all 3670
spec 37 3563 255
spec 3671 3562 3672
spec 3664 3564 3673
+ 116 3655
+ 3563 3675
+ 225 3658
+ 3571 3677
= 3678 3574
= 3677 0
+ 3562 228
+ 3570 3545
= 3682 3609
refl 3681
law 3684
subst 3683 228 3564 3592 3685
+ 225 3609
+ 3570 264
= 3687 3688
+ 224 11
+ 8 272
= 3690 3691
all 3692
spec 37 116 255
spec 3693 3562 3694
spec 3689 101 3695
subst 3680 3681 3661 3686 3696
refl 3676
law 3698
subst 3679 3675 3661 3697 3699
+ 3657 0
+ 3571 264
= 3701 3702
+ 3666 8
+ 3704 0
= 3705 3667
all 3706
spec 26 3563 255
spec 3707 116 3708
spec 3703 3655 3709
subst 3660 3676 3662 3700 3710
subst 3660 3662 3566 3674 3711
+ 3654 233
+ 3657 3538
= 3714 3701
+ 0 116
= 3538 3716
refl 233
law 3718
subst 3717 232 3562 3623 3719
refl 3713
law 3721
subst 3715 233 3655 3720 3722
+ 0 3538
= 3539 3724
= 3536 3589
refl 231
law 3727
subst 3726 230 3563 3615 3728
refl 234
law 3730
subst 3725 231 3654 3729 3731
subst 3540 3713 3656 3723 3732
subst 3540 3656 3566 3712 3733
subst 3540 3566 3542 3653 3734
subst 3540 3542 235 3561 3735
intro 3736
intro 3737
gen 3738
gen 3739
gen 3740
gen 3741
gen 3742
gen 3743
gen 3744
mp 245 3534 3745
intro 3746
+ 536 8
= 0 3748
= 3748 0
spec 6 0 255
= 3748 16
refl 218
law 3753
subst 3752 217 1 1302 3754
subst 3750 5 0 3751 3755
subst 3749 218 0 3756 3754
subst 205 0 218 3757 255
intro 3758
gen 3759
gen 3760
gen 3761
mp 223 3747 3762
intro 3763
+ 0 54
spec 18 0 255
spec 17 54 3766
+ 8 54
= 0 3768
= 3768 0
s 2
s 1341
= 3772 152
refl 3771
law 3774
subst 3773 2 0 1819 3775
addS 0 1
law 3777
subst 3770 3771 152 3776 3778
refl 3765
law 3780
subst 3769 3765 152 3779 3781
subst 248 3765 214 3767 3782
gen 3783
mp 216 3764 3784
intro 3785
= 228 0
+ 8 20
+ 20 101
= 3789 28
refl 3788
law 3791
subst 3790 20 0 255 3792
+ 0 101
= 228 3794
refl 206
law 3796
subst 3795 101 8 255 3797
subst 3787 3788 11 3793 3798
intro 3799
intro 3800
gen 3801
gen 3802
gen 3803
gen 3804
mp 213 3786 3805
intro 3806
imp 163 83
spec 198 0 255
spec 197 8 3809
mp 3808 3810 255
mp 171 255 3811
intro 3812
dne 3813
intro 3814
gen 3815
gen 3816
mp 203 3807 3817
intro 3818
= 0 8
imp 3820 83
spec 174 0 255
spec 173 8 3822
imp 110 83
= 11 101
imp 3825 83
all 3826
imp 3827 83
imp 3824 3828
spec 165 8 255
spec 3829 0 3830
mp 159 3831 255
mp 163 3823 3832
imp 205 110
spec 99 8 255
spec 3834 0 3835
refl 0
law 3837
subst 3820 0 8 255 3838
mp 93 3836 3839
mp 97 255 3840
intro 3841
mp 3821 3833 3842
intro 3843
gen 3844
gen 3845
mp 199 3819 3846
intro 3847
mp 184 255 255
intro 3849
intro 3850
mp 187 255 3851
intro 3852
dne 3853
mp 183 3854 255
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
mp 192 3848 3860
intro 3861
= 136 20
imp 3863 83
all 3864
imp 3865 83
spec 148 8 255
= 292 20
imp 3868 83
all 3869
imp 3870 83
imp 97 432
imp 3871 3872
= 305 20
imp 3874 83
all 3875
imp 3876 83
imp 97 2801
imp 3877 3878
all 3879
spec 114 9 255
spec 3880 0 3881
spec 3873 8 3882
imp 205 83
imp 3884 432
imp 110 3885
spec 174 8 255
spec 3886 0 3887
mp 97 3888 255
mp 167 3889 255
mp 171 3883 3890
mp 163 3891 255
mp 3866 3867 3892
intro 3893
dne 3894
intro 3895
intro 3896
gen 3897
gen 3898
mp 179 3862 3899
intro 3900
spec 157 0 255
mp 151 3902 255
= 305 101
imp 3904 83
all 3905
imp 3906 83
spec 3905 0 255
+ 265 8
= 3909 0
= 0 101
refl 20
law 3912
subst 3911 20 124 3512 3913
= 3909 117
= 0 20
refl 8
law 3917
subst 3916 8 152 255 3918
+ 54 3794
+ 101 152
+ 116 9
= 0 3922
= 3922 0
+ 101 214
+ 116 1698
= 3926 0
+ 54 102
+ 54 448
= 3929 214
= 117 3716
spec 18 101 255
spec 3931 0 3932
refl 3928
law 3934
subst 3930 102 3794 3933 3935
+ 116 214
+ 54 117
= 3937 3938
+ 225 11
+ 8 264
= 3940 3941
all 3942
spec 37 101 255
spec 3943 54 3944
spec 3939 0 3945
subst 3927 3928 3920 3936 3946
= 3922 117
refl 3921
law 3949
subst 3948 152 214 3783 3950
subst 3924 3925 3920 3947 3951
subst 3923 3921 3920 3952 3950
+ 786 0
+ 1582 8
= 3955 0
+ 1582 0
= 3957 3938
+ 1698 0
+ 54 11
= 3959 3960
all 3961
spec 26 54 255
spec 3962 101 3963
spec 3958 0 3964
subst 3956 3928 3920 3936 3965
= 3909 16
+ 101 54
spec 3931 54 3932
+ 116 54
= 0 3970
= 3970 0
s 1288
+ 116 1
s 3974
= 3975 152
refl 3973
law 3977
subst 3976 1288 101 1290 3978
addS 101 1
law 3980
subst 3972 3973 257 3979 3981
refl 3968
law 3983
subst 3971 3968 257 3982 3984
subst 1060 3968 786 3969 3985
refl 292
law 3987
subst 3967 257 786 3986 3988
subst 3910 3954 3920 3966 3989
subst 3910 3920 3921 3953 3990
subst 3915 152 8 3919 3991
subst 3910 124 20 3914 3992
mp 3868 3908 3993
intro 3994
mp 3907 255 3995
intro 3996
gen 3997
mp 155 3903 3998
intro 3999
dne 4000
mp 3871 255 4001
intro 4002
= 101 102
subst 3820 0 1 255 3838
= 0 1288
refl 1654
law 4007
subst 4006 1654 20 1656 4008
subst 4004 1 0 4005 4009
subst 1257 28 8 255 4010
mp 40 255 4011
intro 4012
dne 4013
mp 3871 255 4014
intro 4015
mp 151 4003 4016
intro 4017
dne 4018
mp 3871 255 4019
intro 4020
gen 4021
mp 96 255 4022
intro 4023
dne 4024
intro 4025
intro 4026
gen 4027
gen 4028
mp 175 3901 4029
intro 4030
imp 200 428
all 4032
imp 165 4033
all 4034
imp 86 83
= 11 1
imp 4037 83
all 4038
imp 4039 83
imp 4036 4040
all 4041
ind 165
spec 86 0 255
mp 86 255 4044
intro 4045
dne 4046
intro 4047
gen 4048
mp 4042 4043 4049
= 28 257
imp 4051 83
all 4052
imp 4053 83
imp 320 83
all 4055
imp 4056 83
spec 142 0 255
spec 141 20 4058
imp 348 83
imp 399 83
all 4061
imp 4062 83
imp 4060 4063
spec 4064 0 255
= 305 9
imp 4066 83
all 4067
imp 4068 83
imp 348 4069
spec 142 20 255
spec 4070 0 4071
mp 110 4072 255
subst 2801 152 8 3919 4073
mp 3871 255 4074
intro 4075
mp 3824 4065 4076
mp 3828 4059 4077
subst 4057 152 8 3919 4078
mp 4054 255 4079
intro 4080
gen 4081
mp 155 3903 4082
intro 4083
dne 4084
mp 428 255 4085
intro 4086
spec 86 9 255
subst 436 1 0 4005 4088
mp 428 255 4089
intro 4090
mp 151 4087 4091
intro 4092
dne 4093
intro 4094
gen 4095
intro 4096
gen 4097
mp 4035 4050 4098
mp 166 4031 4099
intro 4100
= 152 1
imp 4102 83
= 9 152
imp 4104 83
all 4105
imp 4106 83
imp 4103 4107
imp 157 4108
all 4109
imp 2715 83
= 1 152
imp 4112 83
all 4113
imp 4114 83
imp 4111 4115
ind 157
mp 2715 255 2721
intro 4118
dne 4119
intro 4120
mp 4116 4117 4121
= 152 152
spec 4105 0 255
refl 152
law 4125
mp 4123 4124 4126
intro 4127
intro 4128
intro 4129
gen 4130
mp 4110 4122 4131
mp 158 4101 4132
intro 4133
nz 0
law 4135
+ 8 152
= 4137 1341
+ 0 9
= 4139 2
= 9 1
imp 4140 4141
+ 0 135
= 4143 16
= 135 8
imp 4144 4145
all 4146
spec 49 152 255
spec 4147 1 4148
spec 4142 8 4149
+ 20 9
= 4151 0
+ 135 8
= 4153 0
= 0 1654
refl 1341
law 4156
subst 4155 1341 8 1343 4157
subst 4154 8 1341 4158 255
+ 54 16
= 0 4153
+ 1395 8
= 4162 0
+ 54 21
= 4164 214
= 28 45
spec 18 8 255
spec 4166 0 4167
refl 3960
law 4169
subst 4165 11 16 4168 4170
+ 1395 0
+ 54 28
= 4172 4173
spec 3962 8 3963
spec 4174 0 4175
subst 4163 3960 4160 4171 4176
= 4153 16
spec 4166 54 4167
+ 20 54
= 0 4180
= 4180 0
s 1654
= 4183 152
refl 3772
law 4185
subst 4184 1341 8 1343 4186
addS 8 1
law 4188
subst 4182 3772 9 4187 4189
refl 3768
law 4191
subst 4181 3768 9 4190 4192
subst 259 3768 1698 4179 4193
refl 10
law 4195
subst 4178 9 1698 4194 4196
subst 4154 3959 4160 4177 4197
subst 4161 10 4160 4198 4196
+ 8 214
+ 20 1698
= 4201 0
+ 20 214
= 4203 4173
+ 101 11
+ 8 102
= 4205 4206
all 4207
spec 37 8 255
spec 4208 54 4209
spec 4204 0 4210
subst 4202 3960 4160 4171 4211
= 4151 28
refl 4137
law 4214
subst 4213 152 214 3783 4215
subst 4152 4200 4160 4212 4216
subst 4152 4160 10 4199 4217
subst 4152 10 1341 4159 4218
mp 4138 4150 4219
mp 4102 4136 4220
mp 83 255 4221
intro 4222
gen 4223
mp 146 255 4224
intro 4225
dne 4226
intro 4227
gen 4228
mp 149 4134 4229
intro 4230
= 292 135
imp 4232 83
all 4233
imp 4234 83
spec 4233 0 255
+ 257 8
= 4237 152
= 0 124
refl 28
law 4240
subst 4239 28 8 255 4241
subst 3916 8 28 4242 3918
= 4237 0
+ 54 45
s 28
s 124
= 0 4247
= 4247 0
+ 45 54
+ 8 101
+ 4251 54
= 4252 0
+ 0 1395
= 4200 3960
spec 37 0 255
spec 36 54 4256
spec 4255 20 4257
+ 0 4180
+ 8 3968
= 4260 11
= 102 3794
spec 18 20 255
spec 4262 54 4263
refl 4259
law 4265
subst 4261 4180 1395 4264 4266
+ 4251 0
= 4268 4206
spec 26 0 255
spec 25 20 4270
spec 4269 54 4271
subst 4253 4259 4254 4267 4272
subst 4253 4254 4245 4258 4273
s 45
= 0 4252
+ 45 1
s 4277
+ 4251 1
s 4279
= 4280 152
add0 45
law 4282
refl 4278
law 4284
subst 4281 4277 45 4283 4285
addS 45 1
law 4287
subst 4253 4278 4275 4286 4288
refl 4250
law 4290
subst 4276 4250 4275 4289 4291
= 4247 152
spec 4262 0 4263
refl 4246
law 4295
subst 4293 28 45 4294 4296
subst 4249 4275 4250 4292 4297
subst 4249 4250 4245 4274 4298
subst 4248 4246 4245 4299 4296
+ 786 8
= 4301 0
+ 54 124
= 4303 214
refl 4173
law 4305
subst 4304 28 45 4294 4306
= 3954 3928
spec 3962 20 3963
spec 4308 0 4309
subst 4302 4173 4245 4307 4310
= 4237 16
= 0 3968
= 3968 0
= 3973 152
refl 4183
law 4316
subst 4315 1654 20 1656 4317
addS 20 1
law 4319
subst 4314 4183 135 4318 4320
refl 4180
law 4322
subst 4313 4180 135 4321 4323
subst 1054 4180 1395 4264 4324
refl 136
law 4326
subst 4312 135 1395 4325 4327
subst 4244 4172 4245 4311 4328
subst 4244 4245 4246 4300 4329
subst 4238 28 8 4243 4330
mp 137 4236 4331
intro 4332
mp 4235 255 4333
intro 4334
gen 4335
mp 96 255 4336
intro 4337
dne 4338
intro 4339
gen 4340
gen 4341
mp 143 4231 4342
intro 4343
= 2793 122
imp 4345 83
all 4346
imp 4347 83
= 2808 476
imp 4349 83
all 4350
imp 4351 83
+ 476 11
= 4353 122
spec 4350 11 255
+ 827 21
= 4356 3794
= 0 225
= 0 1263
refl 262
law 4360
subst 4359 262 116 255 4361
refl 116
law 4363
subst 4358 116 262 4362 4364
= 4356 3492
subst 2853 102 20 255 2855
subst 3911 20 102 4367 3913
= 4356 0
+ 101 225
+ 8 4370
+ 0 4371
+ 262 102
+ 1263 448
= 0 4374
= 4374 0
+ 8 225
+ 4377 3794
+ 20 224
+ 8 116
+ 4379 4380
= 4381 0
+ 0 4370
+ 8 4383
spec 4208 0 4209
spec 35 4370 4385
+ 225 3794
+ 8 4387
+ 224 4380
+ 20 4389
= 4390 28
= 4389 0
+ 0 476
+ 8 827
= 4394 11
+ 0 224
= 272 4396
spec 18 225 255
spec 4397 101 4398
refl 4393
law 4400
subst 4395 476 4370 4399 4401
+ 603 11
+ 8 3641
= 4403 4404
all 4405
spec 37 225 255
spec 4406 0 4407
spec 3692 101 4408
subst 4392 4393 4383 4402 4409
refl 4388
law 4411
subst 4391 4387 4383 4410 4412
+ 4379 0
+ 20 272
= 4414 4415
+ 124 0
= 4417 4205
all 4418
spec 26 8 255
spec 4419 225 4420
spec 4416 3794 4421
subst 4382 4388 4384 4413 4422
subst 4382 4384 4372 4386 4423
+ 4377 102
+ 4379 448
= 4426 4414
refl 4425
law 4428
subst 4427 102 3794 3933 4429
+ 0 448
= 4374 4431
spec 4397 8 4398
refl 4373
law 4434
subst 4432 262 4377 4433 4435
subst 4376 4425 4378 4430 4436
subst 4376 4378 4372 4424 4437
subst 4375 4373 4372 4438 4435
+ 4370 16
+ 116 224
+ 4441 3788
= 4442 0
+ 0 4377
+ 101 4444
+ 8 4379
+ 116 4446
= 4447 0
+ 101 4377
+ 0 4449
+ 116 4379
+ 8 4451
= 4452 11
+ 116 28
+ 20 117
= 4454 4455
spec 3943 8 3944
spec 4456 225 4457
refl 4450
law 4459
subst 4453 4449 4371 4458 4460
+ 116 11
+ 8 117
= 4462 4463
spec 3943 0 3944
spec 4464 4377 4465
subst 4448 4450 4372 4461 4466
+ 225 16
+ 101 4468
+ 224 3788
+ 116 4470
= 4471 117
= 4470 0
+ 0 262
+ 8 1263
= 4475 11
refl 4474
law 4477
subst 4476 262 4377 4433 4478
spec 3692 8 4408
subst 4473 4474 4444 4479 4480
refl 4469
law 4482
subst 4472 4468 4444 4481 4483
+ 4441 0
+ 116 272
= 4485 4486
+ 262 0
= 4488 3940
all 4489
spec 26 101 255
spec 4490 225 4491
spec 4487 16 4492
subst 4443 4469 4445 4484 4493
subst 4443 4445 4372 4467 4494
+ 4370 11
+ 4441 21
= 4497 4485
refl 4496
law 4499
subst 4498 11 16 4168 4500
+ 0 21
= 4356 4502
refl 4353
law 4504
subst 4503 476 4370 4399 4505
subst 4369 4496 4440 4501 4506
subst 4369 4440 4372 4495 4507
subst 4369 4372 4373 4439 4508
subst 4366 102 20 4368 4509
subst 4357 262 116 4365 4510
mp 4354 4355 4511
intro 4512
mp 4352 255 4513
intro 4514
gen 4515
mp 105 255 4516
intro 4517
dne 4518
mp 4348 255 4519
intro 4520
gen 4521
mp 120 255 4522
intro 4523
dne 4524
intro 4525
intro 4526
gen 4527
gen 4528
gen 4529
gen 4530
mp 134 4344 4531
intro 4532
= 117 20
imp 4534 83
all 4535
imp 4536 83
= 264 101
imp 4538 83
all 4539
imp 4540 83
= 4462 20
spec 4539 11 255
+ 225 21
= 4544 0
= 4544 16
= 0 116
= 0 471
refl 448
law 4549
subst 4548 448 101 255 4550
refl 101
law 4552
subst 4547 101 448 4551 4553
+ 0 4380
+ 471 8
= 0 4556
= 4556 0
+ 4380 0
+ 20 225
+ 4560 8
= 4561 0
+ 8 3716
spec 35 116 4385
+ 20 262
= 4565 28
spec 3590 0 3591
refl 4463
law 4568
subst 4566 117 3716 4567 4569
+ 4560 0
+ 20 264
= 4571 4572
spec 4419 116 4420
spec 4573 0 4574
subst 4562 4463 4563 4570 4575
subst 4562 4563 4555 4564 4576
= 4556 16
spec 3590 8 3591
refl 3451
law 4580
subst 4578 448 4380 4579 4581
subst 4558 4559 4555 4577 4582
subst 4557 3451 4555 4583 4581
+ 116 16
+ 225 3788
= 4586 0
+ 8 471
= 4588 11
refl 4431
law 4590
subst 4589 448 4380 4579 4591
spec 3693 0 3694
spec 3942 8 4593
subst 4587 4431 4555 4592 4594
= 4544 264
refl 4462
law 4597
subst 4596 11 16 4168 4598
subst 4545 4585 4555 4595 4599
subst 4545 4555 3451 4584 4600
subst 4546 448 101 4554 4601
subst 4545 102 20 4368 4602
mp 4542 4543 4603
intro 4604
mp 4541 255 4605
intro 4606
gen 4607
mp 105 255 4608
intro 4609
dne 4610
mp 4537 255 4611
intro 4612
gen 4613
mp 105 255 4614
intro 4615
dne 4616
intro 4617
intro 4618
gen 4619
gen 4620
gen 4621
mp 115 4533 4622
intro 4623
= 1341 0
spec 95 1 255
= 1654 0
subst 4627 8 0 255 1343
mp 4625 4626 4628
intro 4629
intro 4630
gen 4631
gen 4632
mp 100 4624 4633
intro 4634
= 3765 152
spec 89 54 255
= 0 9
subst 4638 152 214 3783 4126
subst 3770 214 152 4639 3767
mp 4636 4637 4640
intro 4641
gen 4642
mp 92 4635 4643
intro 4644
spec 84 0 255
mp 6 4646 3751
intro 4647
gen 4648
mp 87 4645 4649
intro 4650
* 206 8
= 4652 0
* 0 21
* 8 206
= 4655 0
* 0 20
+ 4657 64
* 8 101
* 8 20
+ 4659 4660
= 4661 0
+ 70 64
+ 3549 4660
= 4664 3551
spec 66 0 255
spec 65 8 4666
refl 4663
law 4668
subst 4665 64 59 4667 4669
+ 0 4660
= 4661 4671
spec 65 20 4666
refl 4658
law 4674
subst 4672 4657 70 4673 4675
subst 4662 4663 77 4670 4676
* 8 102
+ 4659 59
= 4678 4679
spec 74 0 255
spec 73 20 4681
spec 4680 8 4682
subst 4656 4658 77 4677 4683
* 206 0
* 0 206
= 4685 4686
spec 66 21 255
spec 4687 0 4688
subst 4653 4654 77 4684 4689
gen 4690
gen 4691
gen 4692
mp 81 4651 4693
intro 4694
* 20 4137
* 20 152
+ 69 4697
= 4696 4698
imp 72 4699
all 4700
* 8 2
* 8 1
+ 59 4703
= 4702 4704
ind 72
* 20 1341
= 4707 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4711 4712
* 20 1
= 0 4714
mul0 8
law 4716
refl 4703
law 4718
subst 4715 4703 1 4717 4719
refl 4710
law 4721
subst 4713 1 4703 4720 4722
= 0 4711
add0 59
law 4725
subst 4724 4710 59 4726 4722
subst 4709 4710 4704 4723 4727
= 4707 70
refl 4702
law 4730
subst 4729 2 0 1819 4731
subst 4708 59 4704 4728 4732
mp 4705 4706 4733
* 101 4151
= 4735 0
* 20 12
s 21
* 101 4738
= 4739 0
+ 68 20
* 101 21
+ 4742 101
= 4743 0
+ 71 20
* 101 20
+ 4746 3549
+ 4747 101
= 4748 0
+ 70 20
+ 69 4750
+ 3549 101
+ 4746 4752
+ 4746 0
= 4753 4754
* 101 9
= 0 4756
mulS 20 0
law 4758
refl 4697
law 4760
subst 4757 4697 4750 4759 4761
refl 4751
law 4763
subst 4755 4750 4697 4762 4764
+ 4747 0
+ 4746 3551
= 4766 4767
* 116 101
+ 4769 8
+ 4770 0
+ 4769 11
= 4771 4772
all 4773
spec 26 69 255
spec 4774 70 4775
spec 4768 20 4776
subst 4749 4751 4698 4765 4777
= 4743 3794
refl 4741
law 4780
subst 4779 68 71 255 4781
subst 4744 4745 4698 4778 4782
mulS 20 11
law 4784
subst 4740 4741 4698 4783 4785
* 101 0
= 4735 4787
addS 8 0
law 4789
refl 4696
law 4791
subst 4788 4137 12 4790 4792
subst 4736 4737 4698 4786 4793
intro 4794
gen 4795
mp 4701 4734 4796
gen 4797
gen 4798
mp 75 4695 4799
intro 4800
* 8 152
* 152 8
= 4802 4803
imp 65 4804
all 4805
* 0 1
= 4807 51
ind 65
= 4703 0
= 0 535
refl 51
law 4812
subst 4811 51 1 1324 4813
mul0 0
law 4815
subst 4810 1 51 4814 4816
mp 4808 4809 4817
* 20 9
= 4819 0
+ 59 8
+ 69 20
= 4822 0
+ 64 8
* 9 20
= 0 4825
spec 62 0 255
spec 61 8 4827
refl 4803
law 4829
subst 4826 4803 4824 4828 4830
= 4822 45
refl 4821
law 4833
subst 4832 59 64 255 4834
subst 4823 4824 4803 4831 4835
mulS 8 0
law 4837
subst 4820 4821 4803 4836 4838
intro 4839
gen 4840
mp 4806 4818 4841
gen 4842
mp 67 4801 4843
intro 4844
* 9 152
+ 4802 152
= 4846 4847
imp 61 4848
all 4849
* 152 1
+ 4807 1
= 4851 4852
ind 61
* 9 1
= 4855 0
+ 4703 1
= 0 4857
add0 4807
law 4859
refl 4852
law 4861
subst 4858 4852 4807 4860 4862
= 0 4703
refl 4807
law 4865
subst 4864 4807 1 4816 4866
subst 2034 4807 4852 4863 4867
mul0 152
law 4869
subst 4856 1 4852 4868 4870
mp 4853 4854 4871
* 135 9
= 4873 0
+ 58 9
* 135 8
+ 4876 135
= 4877 0
+ 60 9
+ 69 8
+ 4880 135
= 4881 0
+ 60 8
s 4883
+ 4880 20
s 4885
= 4886 0
+ 4821 0
s 4888
+ 4822 8
s 4890
= 4891 0
+ 4821 152
+ 4822 9
= 4894 4139
= 0 4819
refl 4802
law 4897
subst 4896 4802 4821 4838 4898
refl 4893
law 4900
subst 4895 4821 4802 4899 4901
= 0 4894
addS 4821 0
law 4904
subst 4903 4893 4889 4905 4901
subst 4892 4893 4847 4902 4906
= 4886 152
+ 4880 0
+ 4712 8
= 4909 4910
+ 4746 8
+ 4912 0
+ 4754 8
= 4913 4914
all 4915
spec 32 59 255
spec 4916 0 4917
spec 4911 8 4918
refl 4884
law 4920
subst 4908 4883 4888 4919 4921
subst 4887 4889 4847 4907 4922
addS 60 8
law 4924
subst 4882 4884 4847 4923 4925
= 4877 4143
refl 4875
law 4928
subst 4927 58 60 255 4929
subst 4878 4879 4847 4926 4930
mulS 9 0
law 4932
subst 4874 4875 4847 4931 4933
intro 4934
gen 4935
mp 4850 4872 4936
gen 4937
mp 63 4845 4938
intro 4939
* 54 152
= 4941 152
imp 56 4942
all 4943
* 54 1
= 4945 1
ind 56
mul0 54
law 4948
mp 4946 4947 4949
* 54 9
= 4951 0
+ 521 54
= 4953 0
s 1016
+ 521 1
s 4956
= 4957 0
s 55
s 521
= 4960 152
refl 4959
law 4962
subst 4961 55 0 255 4963
= 4957 152
add0 55
law 4966
refl 4955
law 4968
subst 4965 1016 55 4967 4969
subst 4958 4959 152 4964 4970
addS 55 1
law 4972
subst 4954 4955 152 4971 4973
mulS 54 0
law 4975
subst 4952 769 152 4974 4976
intro 4977
gen 4978
mp 4944 4950 4979
mp 57 4940 4980
intro 4981
* 1 152
= 4983 1
imp 52 4984
all 4985
* 1 1
= 4987 1
ind 52
mul0 1
law 4990
mp 4988 4989 4991
* 1 9
= 4993 0
+ 535 1
= 4995 0
add0 51
law 4997
subst 4996 51 1 255 4998
mulS 1 0
law 5000
subst 4994 1224 1 4999 5001
intro 5002
gen 5003
mp 4986 4992 5004
mp 53 4982 5005
intro 5006
= 102 28
= 101 20
imp 5008 5009
= 117 11
imp 5011 2531
all 5012
spec 43 20 255
spec 5013 8 5014
spec 5010 0 5015
= 124 0
= 4251 0
spec 17 8 3766
subst 5018 16 11 5019 255
subst 5017 45 11 5020 4294
mp 39 5016 5021
intro 5022
gen 5023
gen 5024
gen 5025
mp 50 5007 5026
intro 5027
+ 20 152
= 5029 4137
imp 5030 40
imp 41 5031
all 5032
= 1341 2
imp 5034 93
ind 41
subst 4627 2 0 1819 255
subst 205 1341 0 5037 4158
intro 5038
mp 5035 5036 5039
= 4246 12
inj 28 11
law 5042
+ 101 9
= 5044 0
subst 5045 4137 12 4790 255
= 0 5044
addS 20 0
law 5048
refl 5029
law 5050
subst 5047 5029 4246 5049 5051
subst 4249 5029 12 5046 5052
mp 5041 5043 5053
mp 39 255 5054
intro 5055
intro 5056
gen 5057
mp 5033 5040 5058
gen 5059
gen 5060
mp 44 5028 5061
intro 5062
+ 101 21
= 5064 0
+ 206 8
= 5066 0
+ 3788 0
+ 3789 0
= 5069 457
spec 4419 20 4420
spec 5070 0 5071
= 5066 16
spec 4262 8 4263
refl 22
law 5075
subst 5073 21 3788 5074 5076
subst 5067 5068 34 5072 5077
= 0 5066
+ 206 0
+ 101 28
= 5080 5081
= 3451 4462
all 5083
spec 26 20 255
spec 5084 8 5085
spec 5082 0 5086
subst 5079 22 23 5087 5076
subst 5065 22 34 5078 5088
gen 5089
gen 5090
gen 5091
mp 38 5063 5092
intro 5093
+ 20 16
+ 124 20
= 0 5096
spec 5084 0 5085
spec 4418 8 5098
refl 29
law 5100
subst 5097 29 5095 5099 5101
= 5064 102
refl 23
law 5104
subst 5103 11 16 4168 5105
subst 5065 5095 29 5102 5106
subst 5067 23 29 5107 5087
gen 5108
gen 5109
gen 5110
mp 33 5094 5111
intro 5112
+ 21 152
+ 20 4137
= 5114 5115
imp 24 5116
all 5117
+ 11 1
+ 8 2
= 5119 5120
ind 24
+ 21 1
= 5123 0
= 21 28
= 0 1341
refl 2
law 5127
subst 5126 2 0 1819 5128
refl 11
law 5130
subst 5125 0 2 5129 5131
add0 11
law 5133
subst 5124 11 5120 5132 5134
mp 5121 5122 5135
+ 206 9
= 5137 0
s 22
s 5066
= 5140 0
s 23
s 5064
= 5143 0
+ 20 12
+ 101 4738
= 5146 102
= 0 4151
subst 5148 4137 12 4790 4215
refl 5145
law 5150
subst 5147 12 4137 5149 5151
= 0 5146
addS 20 11
law 5154
subst 5153 5145 5142 5155 5151
subst 5144 5145 5115 5152 5156
= 5140 152
refl 5139
law 5159
subst 5158 22 23 255 5160
subst 5141 5142 5115 5157 5161
addS 21 0
law 5163
subst 5138 5139 5115 5162 5164
intro 5165
gen 5166
mp 5118 5136 5167
gen 5168
gen 5169
mp 27 5113 5170
intro 5171
+ 152 8
= 4137 5173
imp 17 5174
all 5175
= 2 5
ind 17
= 0 1335
refl 5
law 5180
subst 5179 5 0 3751 5181
subst 4625 0 5 5182 1819
mp 5177 5178 5183
= 4738 0
s 16
+ 9 20
= 0 5187
spec 14 0 255
spec 13 8 5189
refl 5173
law 5191
subst 5188 5173 5186 5190 5192
= 4738 152
refl 12
law 5195
subst 5194 11 16 255 5196
subst 5185 5186 5173 5193 5197
subst 4152 12 5173 5198 4790
intro 5199
gen 5200
mp 5176 5184 5201
gen 5202
mp 19 5172 5203
intro 5204
+ 9 152
s 4137
= 5206 5207
imp 13 5208
all 5209
+ 152 1
= 5211 3771
ind 13
+ 9 1
= 5214 0
subst 4104 0 2 5129 4126
add0 152
law 5217
subst 5215 152 3771 5216 5218
mp 5212 5213 5219
+ 135 9
= 5221 0
s 10
s 4153
= 5224 0
s 12
s 4738
= 5227 152
refl 5226
law 5229
subst 5228 12 4137 5149 5230
= 5224 152
refl 5223
law 5233
subst 5232 10 12 255 5234
subst 5225 5226 5207 5231 5235
addS 9 0
law 5237
subst 5222 5223 5207 5236 5238
intro 5239
gen 5240
mp 5210 5220 5241
gen 5242
mp 15 5205 5243
intro 5244
+ 1 152
= 5246 152
imp 6 5247
all 5248
ind 6
mp 852 5250 1349
+ 1 9
= 5252 0
s 5
s 1335
= 5255 152
refl 5254
law 5257
subst 5256 5 0 255 5258
addS 1 0
law 5260
subst 5253 5254 152 5259 5261
intro 5262
gen 5263
mp 5249 5251 5264
mp 7 5245 5265
intro 5266
gen 1819
mp 4 5267 5268"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ n1)) → False)) → False) → ((n0 + n3) = (Nat.succ n1))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((((Nat.succ n2) = n3) → (((n0 + n2) = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ n1))) → ((n0 + n3) = (Nat.succ n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = 0))) → ((∃ n4 : Nat, ((n0 + n4) = n1)) → (((Nat.succ n2) = n3) ∧ ((n0 + n2) = n1))))))))) :=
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
