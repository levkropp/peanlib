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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n1
= 10 11
imp 12 6
all 13
imp 14 6
= 3 11
imp 16 6
all 17
imp 18 6
imp 15 19
imp 9 20
all 21
all 22
all 23
+ 0 2
= 25 4
imp 26 6
all 27
imp 28 6
* 0 11
+ 30 2
* 4 11
= 31 32
imp 33 6
all 34
imp 35 6
imp 29 36
all 37
all 38
all 39
v n4
s 41
+ 42 2
= 43 30
imp 44 6
all 45
imp 46 6
= 43 32
imp 48 6
all 49
imp 50 6
imp 29 51
imp 47 52
all 53
all 54
all 55
all 56
= 3 32
imp 58 6
all 59
imp 60 6
z
s 62
+ 63 2
= 64 11
imp 65 6
all 66
imp 67 6
imp 61 68
all 69
all 70
all 71
v n5
= 3 73
imp 74 6
all 75
imp 76 6
* 41 0
+ 78 4
= 79 73
imp 80 6
imp 77 81
imp 82 6
s 11
+ 84 2
= 85 73
imp 86 6
all 87
imp 88 6
* 41 11
+ 90 2
= 91 73
imp 92 6
imp 89 93
imp 94 6
= 4 2
imp 95 96
imp 83 97
all 98
all 99
all 100
all 101
all 102
all 103
imp 104 6
imp 72 105
imp 106 6
imp 107 6
imp 57 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
imp 24 114
imp 115 6"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 94
+ 189 1
= 190 17
imp 191 76
all 192
imp 193 76
= 190 5
imp 195 76
all 196
imp 197 76
imp 90 198
imp 194 199
all 200
all 201
all 202
+ 130 1
= 204 62
imp 205 76
all 206
imp 207 76
imp 99 208
all 209
all 210
all 211
s 109
+ 213 1
= 214 130
imp 215 76
all 216
imp 217 76
= 214 62
imp 219 76
all 220
imp 221 76
imp 99 222
imp 218 223
all 224
all 225
all 226
all 227
= 190 62
imp 229 76
all 230
imp 231 76
s 0
+ 233 1
= 234 5
imp 235 76
all 236
imp 237 76
imp 232 238
all 239
all 240
all 241
imp 238 170
all 243
= 7 17
imp 245 76
all 246
imp 247 76
imp 173 248
all 249
all 250
v n5
s 252
= 214 253
imp 254 76
all 255
imp 256 76
* 213 5
+ 258 94
= 259 252
* 213 1
+ 261 17
= 262 252
imp 263 177
imp 260 264
imp 257 265
all 266
all 267
all 268
all 269
all 270
all 271
= 190 252
imp 273 76
all 274
imp 275 76
* 109 94
+ 277 17
= 278 252
imp 279 76
imp 276 280
imp 281 76
= 7 252
imp 283 76
all 284
imp 285 76
* 109 5
+ 287 1
= 288 252
imp 289 76
imp 286 290
imp 291 76
= 94 5
= 17 1
imp 294 76
imp 293 295
imp 296 76
imp 292 297
imp 282 298
all 299
all 300
all 301
all 302
all 303
all 304
imp 292 294
imp 282 306
all 307
all 308
all 309
all 310
all 311
all 312
imp 313 76
imp 242 314
imp 315 76
imp 316 76
imp 228 317
imp 318 76
imp 319 76
imp 212 320
imp 321 76
hyp
mp 203 323 323
mp 212 323 323
mp 228 323 323
mp 242 323 323
mp 313 327 323
intro 328
mp 316 326 329
intro 330
mp 319 325 331
intro 332
mp 322 324 333
intro 334
intro 335
v n6
= 214 337
imp 338 76
all 339
imp 340 76
* 252 109
+ 342 94
= 343 337
imp 344 76
imp 341 345
imp 346 76
= 7 337
imp 348 76
all 349
imp 350 76
* 252 17
+ 352 1
= 353 337
imp 354 76
imp 351 355
imp 356 76
= 109 17
= 94 1
imp 359 76
imp 358 360
imp 361 76
imp 357 362
imp 347 363
+ 253 1
v n7
= 365 366
imp 367 76
all 368
imp 369 76
* 337 252
+ 371 109
= 372 366
imp 373 76
imp 370 374
imp 375 76
= 7 366
imp 377 76
all 378
imp 379 76
* 337 5
+ 381 1
= 382 366
imp 383 76
imp 380 384
imp 385 76
= 252 5
= 109 1
imp 388 76
imp 387 389
imp 390 76
imp 386 391
imp 376 392
all 393
v n8
= 190 395
imp 396 76
all 397
imp 398 76
* 366 337
+ 400 17
= 401 395
imp 402 76
imp 399 403
imp 404 76
= 7 395
imp 406 76
all 407
imp 408 76
* 366 5
+ 410 1
= 411 395
imp 412 76
imp 409 413
imp 414 76
= 337 5
imp 416 295
imp 417 76
imp 415 418
imp 405 419
all 420
all 421
v n9
= 190 423
imp 424 76
all 425
imp 426 76
* 395 94
+ 428 17
= 429 423
imp 430 76
imp 427 431
imp 432 76
= 7 423
imp 434 76
all 435
imp 436 76
* 395 5
+ 438 1
= 439 423
imp 440 76
imp 437 441
imp 442 76
imp 443 297
imp 433 444
all 445
all 446
all 447
v n10
= 278 449
imp 450 76
imp 276 451
imp 452 76
= 288 449
imp 454 76
imp 286 455
imp 456 76
imp 457 297
imp 453 458
all 459
all 460
all 461
all 462
spec 304 252 323
spec 463 109 464
spec 448 94 465
spec 422 17 466
spec 394 5 467
spec 364 1 468
mp 282 469 323
mp 292 470 323
mp 294 323 323
intro 472
intro 473
mp 296 471 474
intro 475
dne 476
intro 477
intro 478
gen 479
gen 480
gen 481
gen 482
gen 483
gen 484
mp 313 336 485
intro 486
= 252 166
imp 488 76
all 489
= 234 252
imp 491 76
all 492
imp 493 76
spec 243 109 323
= 234 189
imp 496 76
all 497
imp 498 76
= 234 213
imp 500 76
all 501
imp 502 76
= 214 5
imp 504 76
all 505
imp 506 76
imp 507 238
imp 503 508
= 234 17
imp 510 76
all 511
imp 512 76
imp 90 238
imp 513 514
all 515
spec 107 233 323
spec 516 141 517
spec 509 109 518
= 2 94
imp 520 76
all 521
imp 522 76
= 234 6
imp 524 76
all 525
imp 526 76
imp 84 527
spec 148 0 323
spec 528 17 529
spec 84 17 323
mp 523 530 531
mp 499 519 532
mp 276 323 323
intro 534
intro 535
mp 281 323 536
intro 537
dne 538
mp 276 533 539
mp 494 495 540
imp 293 76
imp 358 542
imp 543 76
= 214 6
imp 545 76
all 546
imp 547 76
* 166 109
+ 549 94
= 550 337
imp 551 76
imp 548 552
imp 553 76
* 166 17
+ 555 5
= 556 337
imp 557 76
imp 146 558
imp 559 76
= 95 252
imp 561 76
all 562
imp 563 76
+ 252 1
= 565 94
imp 566 76
all 567
imp 568 76
+ 337 1
= 570 5
imp 571 76
all 572
imp 573 76
= 8 337
imp 575 76
all 576
imp 577 76
= 252 1
imp 578 579
imp 574 580
spec 187 109 323
spec 581 17 582
= 190 141
imp 584 76
all 585
imp 586 76
* 6 94
+ 588 17
= 589 366
+ 51 109
= 591 366
= 8 109
imp 593 76
all 594
imp 595 76
imp 592 596
imp 590 597
imp 587 598
= 214 189
imp 600 76
all 601
imp 602 76
* 141 5
+ 604 94
= 605 395
* 141 1
+ 607 252
= 608 395
imp 609 177
imp 606 610
imp 603 611
all 612
= 365 213
imp 614 76
all 615
imp 616 76
* 189 5
+ 618 109
= 619 423
* 189 1
+ 621 17
= 622 423
imp 623 177
imp 620 624
imp 617 625
all 626
all 627
= 259 449
= 262 449
imp 630 177
imp 629 631
imp 257 632
all 633
all 634
all 635
v n11
= 259 637
= 262 637
imp 639 177
imp 638 640
imp 257 641
all 642
all 643
all 644
all 645
spec 271 337 323
spec 646 1 647
spec 636 5 648
spec 628 94 649
spec 613 17 650
spec 599 109 651
mp 146 652 323
mp 557 653 323
mp 551 654 323
mp 569 583 655
= 365 141
imp 657 76
all 658
imp 659 76
* 6 252
+ 661 109
= 662 366
+ 51 17
= 664 366
imp 665 578
imp 663 666
imp 660 667
s 337
+ 669 1
= 670 189
imp 671 76
all 672
imp 673 76
+ 604 252
= 675 395
+ 607 94
= 677 395
imp 678 177
imp 676 679
imp 674 680
all 681
s 366
+ 683 1
= 684 213
imp 685 76
all 686
imp 687 76
+ 618 337
= 689 423
imp 690 624
imp 688 691
all 692
all 693
spec 636 94 648
spec 694 5 695
spec 682 109 696
spec 668 17 697
mp 548 698 323
mp 551 699 323
mp 557 700 323
mp 564 656 701
mp 358 323 702
+ 549 5
= 550 704
+ 1 109
= 706 42
imp 707 358
+ 1 252
= 709 13
imp 710 387
all 711
spec 46 94 323
spec 712 5 713
spec 708 549 714
= 662 1
= 366 1
= 589 664
= 1 252
refl 109
law 720
subst 719 109 17 702 721
refl 556
law 723
subst 718 17 109 722 724
= 1 589
subst 726 556 337 323 724
subst 717 556 704 725 727
subst 716 337 704 728 323
mp 705 715 729
mp 293 703 730
intro 731
intro 732
mp 557 323 323
intro 734
intro 735
mp 559 323 736
intro 737
dne 738
mp 557 733 739
intro 740
mp 146 323 323
intro 742
intro 743
mp 559 323 744
intro 745
dne 746
mp 146 741 747
intro 748
* 1 94
+ 750 17
= 751 366
imp 752 76
imp 198 753
imp 754 76
subst 755 252 166 323 323
mp 560 749 756
intro 757
mp 551 323 323
intro 759
intro 760
mp 553 323 761
intro 762
dne 763
mp 551 758 764
intro 765
mp 548 323 323
intro 767
intro 768
mp 553 323 769
intro 770
dne 771
mp 548 766 772
intro 773
= 365 5
imp 775 76
all 776
imp 777 76
* 1 252
+ 779 109
= 780 366
imp 781 76
imp 778 782
imp 783 76
subst 784 252 166 323 323
mp 554 774 785
mp 544 323 786
intro 787
gen 788
mp 490 541 789
intro 790
dne 791
intro 792
intro 793
gen 794
gen 795
gen 796
gen 797
gen 798
gen 799
mp 305 487 800
intro 801
* 253 17
+ 803 109
s 804
+ 805 1
= 806 804
imp 807 76
all 808
imp 809 76
spec 154 259 323
* 253 5
+ 812 94
+ 813 1
= 814 804
imp 815 76
all 816
imp 817 76
= 806 813
imp 819 76
all 820
imp 821 76
* 669 94
+ 823 252
s 824
+ 825 1
* 669 17
+ 827 109
= 826 828
imp 829 76
all 830
imp 831 76
+ 828 1
= 833 5
imp 834 76
all 835
imp 836 76
= 826 5
imp 838 76
all 839
imp 840 76
imp 837 841
imp 832 842
* 683 109
+ 844 337
s 845
+ 846 1
= 847 17
imp 848 76
all 849
imp 850 76
= 847 5
imp 852 76
all 853
imp 854 76
imp 90 855
imp 851 856
all 857
s 259
spec 107 859 323
spec 858 262 860
spec 843 259 861
+ 803 253
+ 863 1
= 864 813
imp 865 76
all 866
imp 867 76
= 806 863
imp 869 76
all 870
imp 871 76
+ 823 669
= 826 873
imp 874 76
all 875
imp 876 76
+ 873 1
= 878 5
imp 879 76
all 880
imp 881 76
imp 882 841
imp 877 883
+ 258 213
spec 858 885 860
spec 884 262 886
+ 803 213
+ 888 1
= 889 863
imp 890 76
all 891
imp 892 76
= 806 888
imp 894 76
all 895
imp 896 76
+ 823 253
= 826 898
imp 899 76
all 900
imp 901 76
+ 898 1
= 903 5
imp 904 76
all 905
imp 906 76
imp 907 841
imp 902 908
+ 258 189
spec 858 910 860
spec 909 885 911
= 859 910
= 805 1
imp 914 841
spec 92 859 323
spec 915 910 916
= 1 888
addS 258 94
law 919
refl 910
law 921
subst 918 910 859 920 922
mp 913 917 923
mp 897 912 924
+ 803 1
= 926 803
imp 927 76
all 928
imp 929 76
+ 823 1
= 931 823
imp 932 76
all 933
imp 934 76
+ 823 5
= 903 936
imp 937 76
all 938
imp 939 76
imp 778 940
imp 935 941
+ 844 1
= 943 844
imp 944 76
all 945
imp 946 76
+ 844 17
+ 948 1
+ 844 5
= 949 950
imp 951 76
all 952
imp 953 76
imp 90 954
imp 947 955
all 956
s 395
* 958 252
+ 959 1
= 960 94
imp 961 76
all 962
imp 963 76
+ 959 17
+ 965 1
= 966 117
imp 967 76
all 968
imp 969 76
imp 90 970
imp 964 971
all 972
all 973
spec 126 258 323
spec 974 258 975
spec 957 189 976
spec 942 213 977
spec 79 258 323
mp 930 978 979
mp 257 980 323
mp 893 925 981
mp 872 887 982
+ 812 1
= 984 813
imp 985 76
all 986
imp 987 76
= 864 812
imp 989 76
all 990
imp 991 76
= 878 827
imp 993 76
all 994
imp 995 76
+ 827 1
= 997 5
imp 998 76
all 999
imp 1000 76
imp 1001 882
imp 996 1002
+ 844 683
+ 1004 1
= 1005 17
imp 1006 76
all 1007
imp 1008 76
= 1005 5
imp 1010 76
all 1011
imp 1012 76
imp 90 1013
imp 1009 1014
all 1015
spec 107 885 323
spec 1016 261 1017
spec 1003 262 1018
* 253 141
+ 1020 1
= 1021 812
imp 1022 76
all 1023
imp 1024 76
= 864 1020
imp 1026 76
all 1027
imp 1028 76
* 669 189
= 878 1030
imp 1031 76
all 1032
imp 1033 76
+ 1030 1
= 1035 5
imp 1036 76
all 1037
imp 1038 76
imp 1039 882
imp 1034 1040
* 213 6
spec 1016 1042 1017
spec 1041 261 1043
= 885 1042
= 863 1
imp 1046 882
spec 92 885 323
spec 1047 1042 1048
= 1 1020
mulS 213 5
law 1051
refl 1042
law 1053
subst 1050 1042 885 1052 1054
mp 1045 1049 1055
mp 1029 1044 1056
= 365 253
imp 1058 76
all 1059
imp 1060 76
= 670 669
imp 1062 76
all 1063
imp 1064 76
* 669 5
= 1035 1066
imp 1067 76
all 1068
imp 1069 76
imp 198 1070
imp 1065 1071
= 684 683
imp 1073 76
all 1074
imp 1075 76
* 683 17
+ 1077 1
* 683 5
= 1078 1079
imp 1080 76
all 1081
imp 1082 76
imp 90 1083
imp 1076 1084
all 1085
+ 958 1
= 1087 94
imp 1088 76
all 1089
imp 1090 76
* 958 17
+ 1092 1
= 1093 130
imp 1094 76
all 1095
imp 1096 76
imp 90 1097
imp 1091 1098
all 1099
all 1100
spec 139 213 323
spec 1101 213 1102
spec 1086 6 1103
spec 1072 1 1104
spec 79 213 323
mp 1061 1105 1106
mp 159 1107 323
mp 1025 1057 1108
mp 992 1019 1109
= 262 262
spec 986 17 323
refl 262
law 1113
mp 1111 1112 1114
intro 1115
mp 988 1110 1116
mp 868 983 1117
mp 822 862 1118
= 262 259
= 813 1
imp 1121 837
spec 92 262 323
spec 1122 259 1123
= 1 804
refl 259
law 1126
subst 1125 259 252 323 1127
subst 1121 252 259 1128 323
mp 1120 1124 1129
mp 818 1119 1130
mp 810 811 1131
intro 1132
imp 177 76
spec 250 1 323
spec 249 5 1135
mp 1134 1136 323
mp 159 1133 1137
intro 1138
dne 1139
intro 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
gen 1146
gen 1147
gen 1148
mp 272 802 1149
intro 1150
= 1 5
imp 1152 76
spec 183 1 323
spec 182 5 1154
imp 103 76
= 8 94
imp 1157 76
all 1158
imp 1159 76
imp 1156 1160
spec 179 5 323
spec 1161 1 1162
mp 173 1163 323
mp 177 1155 1164
imp 294 103
spec 92 5 323
spec 1166 1 1167
refl 1
law 1169
subst 1152 1 5 323 1170
mp 86 1168 1171
mp 90 323 1172
intro 1173
mp 1153 1165 1174
intro 1175
gen 1176
gen 1177
mp 251 1151 1178
intro 1179
spec 171 1 323
= 0 1
imp 1182 76
imp 238 1183
spec 162 0 323
spec 1184 1 1185
mp 238 1186 323
subst 1152 1 0 323 1170
mp 1182 1187 1188
intro 1189
mp 165 1181 1190
intro 1191
gen 1192
mp 244 1180 1193
intro 1194
imp 1183 238
imp 84 1196
spec 183 0 323
spec 1197 1 1198
spec 84 1 323
mp 84 1199 1200
= 190 94
imp 1202 76
all 1203
imp 1204 76
spec 154 17 323
+ 62 1
= 1207 94
imp 1208 76
all 1209
imp 1210 76
* 94 17
= 214 1212
imp 1213 76
all 1214
imp 1215 76
+ 1212 1
= 1217 5
imp 1218 76
all 1219
imp 1220 76
imp 1221 507
imp 1216 1222
= 365 17
imp 1224 76
all 1225
imp 1226 76
imp 90 778
imp 1227 1228
all 1229
spec 107 141 323
spec 1230 52 1231
spec 1223 17 1232
mp 232 1233 323
= 1207 0
imp 1235 76
all 1236
imp 1237 76
= 1217 0
imp 1239 76
all 1240
imp 1241 76
imp 84 1221
imp 1242 1243
+ 277 1
= 1245 17
imp 1246 76
all 1247
imp 1248 76
= 1245 5
imp 1250 76
all 1251
imp 1252 76
imp 90 1253
imp 1249 1254
all 1255
spec 107 52 323
spec 1256 0 1257
spec 1244 17 1258
= 52 0
= 62 1
imp 1261 1221
spec 92 52 323
spec 1262 0 1263
= 63 0
refl 0
law 1266
subst 164 0 1 323 1267
subst 1152 1 0 1268 1170
mul0 5
law 1270
subst 1265 0 1 1269 1271
mp 1260 1264 1272
mp 1238 1259 1273
mp 523 1274 531
mp 1211 1234 1275
mp 1205 1206 1276
intro 1277
mp 1183 1201 1278
intro 1279
gen 1280
gen 1281
gen 1282
mp 242 1195 1283
intro 1284
= 365 128
imp 1286 76
all 1287
imp 1288 76
= 129 5
imp 1290 76
all 1291
imp 1292 76
imp 1293 778
imp 1289 1294
= 670 17
imp 1296 76
all 1297
imp 1298 76
= 670 5
imp 1300 76
all 1301
imp 1302 76
imp 90 1303
imp 1299 1304
all 1305
spec 107 189 323
spec 1306 63 1307
spec 1295 52 1308
mp 218 1309 323
= 565 109
imp 1311 76
all 1312
imp 1313 76
= 353 287
imp 1315 76
all 1316
imp 1317 76
imp 90 1318
imp 1314 1319
all 1320
= 570 94
imp 1322 76
all 1323
imp 1324 76
* 337 17
+ 1326 1
= 1327 130
imp 1328 76
all 1329
imp 1330 76
imp 90 1331
imp 1325 1332
all 1333
all 1334
spec 139 17 323
spec 1335 5 1336
spec 1321 1 1337
spec 136 1 1338
mp 99 1339 323
spec 79 1 323
mp 79 1340 1341
mp 208 1310 1342
intro 1343
intro 1344
gen 1345
gen 1346
gen 1347
gen 1348
mp 228 1285 1349
intro 1350
intro 1342
gen 1352
gen 1353
gen 1354
mp 212 1351 1355
intro 1356
= 214 94
imp 1358 76
all 1359
imp 1360 76
imp 103 507
imp 1361 1362
spec 1230 5 1231
spec 1363 1 1364
mp 194 1365 323
mp 90 1366 323
intro 1367
intro 1368
gen 1369
gen 1370
gen 1371
mp 203 1357 1372
intro 1373
= 142 17
imp 1375 76
all 1376
imp 1377 76
spec 154 5 323
= 214 17
imp 1380 76
all 1381
imp 1382 76
imp 90 507
imp 1383 1384
all 1385
spec 107 6 323
spec 1386 1 1387
spec 200 5 1388
imp 295 198
imp 103 1390
spec 183 5 323
spec 1391 1 1392
mp 90 1393 323
mp 160 1394 323
mp 159 1389 1395
mp 177 1396 323
mp 1378 1379 1397
intro 1398
dne 1399
intro 1400
intro 1401
gen 1402
gen 1403
mp 188 1374 1404
intro 1405
mp 165 1181 323
spec 1359 1 323
+ 213 5
= 1409 1
= 1 94
= 1 115
refl 117
law 1413
subst 1412 117 17 323 1414
refl 17
law 1416
subst 1411 17 117 1415 1417
= 1409 110
= 1 17
refl 5
law 1421
subst 1420 5 166 323 1422
+ 1 94
+ 233 1424
+ 94 166
+ 109 6
= 1 1427
= 1427 1
+ 94 234
+ 233 5
+ 109 1431
= 1432 1
+ 233 95
+ 109 5
+ 233 1435
= 1436 234
= 110 706
spec 15 94 323
spec 1438 1 1439
refl 1434
law 1441
subst 1437 95 1424 1440 1442
+ 109 234
+ 233 110
= 1444 1445
+ 252 8
+ 5 565
= 1447 1448
all 1449
spec 34 94 323
spec 1450 233 1451
spec 1446 1 1452
subst 1433 1434 1425 1443 1453
= 1427 110
= 6 1
+ 1 233
spec 15 1 323
spec 14 233 1458
+ 5 233
= 1 1460
= 1460 1
+ 1 0
s 1463
+ 5 0
s 1465
= 1466 166
add0 1
law 1468
refl 1464
law 1470
subst 1467 1463 1 1469 1471
addS 1 0
law 1473
subst 1462 1464 166 1472 1474
refl 1457
law 1476
subst 1461 1457 166 1475 1477
subst 1456 1457 234 1459 1478
refl 1426
law 1480
subst 1455 166 234 1479 1481
subst 1429 1430 1425 1454 1482
subst 1428 1426 1425 1483 1481
+ 233 94
+ 1485 1
+ 233 109
+ 1487 5
= 1488 1
+ 1487 1
= 1490 1445
+ 1431 1
+ 233 8
= 1492 1493
all 1494
spec 23 233 323
spec 1495 94 1496
spec 1491 1 1497
subst 1489 1434 1425 1443 1498
= 1409 13
= 213 1
+ 94 233
spec 1438 233 1439
+ 109 233
= 1 1504
= 1504 1
+ 94 0
s 1507
+ 109 0
s 1509
= 1510 166
add0 94
law 1512
refl 1508
law 1514
subst 1511 1507 94 1513 1515
addS 94 0
law 1517
subst 1506 1508 189 1516 1518
refl 1502
law 1520
subst 1505 1502 189 1519 1521
subst 1501 1502 1485 1503 1522
refl 190
law 1524
subst 1500 189 1485 1523 1525
subst 1410 1486 1425 1499 1526
subst 1410 1425 1426 1484 1527
subst 1419 166 5 1423 1528
subst 1410 117 17 1418 1529
mp 191 1408 1530
intro 1531
mp 1361 323 1532
intro 1533
gen 1534
mp 169 1407 1535
intro 1536
dne 1537
mp 194 323 1538
intro 1539
= 94 95
= 1 1507
+ 17 0
add0 17
law 1544
refl 1543
law 1546
subst 1542 1543 17 1545 1547
subst 1541 0 1 1188 1548
subst 359 25 5 323 1549
mp 37 323 1550
intro 1551
dne 1552
mp 194 323 1553
intro 1554
mp 165 1540 1555
intro 1556
dne 1557
mp 194 323 1558
intro 1559
gen 1560
mp 89 323 1561
intro 1562
dne 1563
intro 1564
intro 1565
gen 1566
gen 1567
mp 184 1406 1568
intro 1569
imp 159 76
= 8 141
imp 1572 76
all 1573
imp 1574 76
imp 1571 1575
all 1576
imp 179 1577
all 1578
imp 84 76
= 8 0
imp 1581 76
all 1582
imp 1583 76
imp 1580 1584
all 1585
ind 179
mp 84 323 1200
intro 1588
dne 1589
intro 1590
gen 1591
mp 1586 1587 1592
= 25 189
imp 1594 76
all 1595
imp 1596 76
= 8 213
imp 1598 76
all 1599
imp 1600 76
spec 148 1 323
spec 147 17 1602
= 110 5
imp 1604 76
all 1605
imp 1606 76
imp 1607 76
imp 1608 596
spec 1609 1 323
imp 1607 548
spec 148 17 323
spec 1611 1 1612
mp 103 1613 323
subst 507 166 5 1423 1614
mp 194 323 1615
intro 1616
mp 1156 1610 1617
mp 1160 1603 1618
subst 1601 166 5 1423 1619
mp 1597 323 1620
intro 1621
gen 1622
mp 169 1407 1623
intro 1624
dne 1625
mp 1575 323 1626
intro 1627
= 8 189
imp 1629 76
all 1630
imp 1631 76
spec 84 6 323
subst 1632 0 1 1188 1633
mp 1575 323 1634
intro 1635
mp 165 1628 1636
intro 1637
dne 1638
intro 1639
gen 1640
intro 1641
gen 1642
mp 1579 1593 1643
mp 180 1570 1644
intro 1645
= 166 0
imp 1647 76
= 6 166
imp 1649 76
all 1650
imp 1651 76
imp 1648 1652
imp 171 1653
all 1654
= 0 0
imp 1656 76
= 0 166
imp 1658 76
all 1659
imp 1660 76
imp 1657 1661
ind 171
mp 1656 323 1267
intro 1664
dne 1665
intro 1666
mp 1662 1663 1667
= 166 166
spec 1650 1 323
refl 166
law 1671
mp 1669 1670 1672
intro 1673
intro 1674
intro 1675
gen 1676
mp 1655 1668 1677
mp 172 1646 1678
intro 1679
mp 159 1389 323
spec 92 1 323
spec 91 5 1682
subst 1420 5 1 323 1422
mp 1152 1683 1684
mp 177 1681 1685
mp 1378 1379 1686
intro 1687
intro 1688
gen 1689
gen 1690
mp 163 1680 1691
intro 1692
nz 1
law 1694
+ 5 166
= 1696 1465
+ 1 6
= 1698 1463
= 6 0
imp 1699 1700
+ 1 141
= 1702 13
= 141 5
imp 1703 1704
all 1705
spec 46 166 323
spec 1706 0 1707
spec 1701 5 1708
+ 17 6
= 1710 1
+ 141 5
= 1712 1
= 1 1543
add0 5
law 1715
refl 1465
law 1717
subst 1714 1465 5 1716 1718
subst 1713 5 1465 1719 323
+ 233 13
= 1 1712
+ 233 17
+ 1723 5
= 1724 1
+ 233 18
= 1726 234
= 25 42
spec 15 5 323
spec 1728 1 1729
refl 1493
law 1731
subst 1727 8 13 1730 1732
+ 1723 1
+ 233 25
= 1734 1735
spec 1495 5 1496
spec 1736 1 1737
subst 1725 1493 1721 1733 1738
= 1712 13
= 141 1
spec 1728 233 1729
+ 17 233
= 1 1743
= 1743 1
s 1543
= 1746 166
refl 1466
law 1748
subst 1747 1465 5 1716 1749
addS 5 0
law 1751
subst 1745 1466 6 1750 1752
refl 1460
law 1754
subst 1744 1460 6 1753 1755
subst 1741 1460 1431 1742 1756
refl 7
law 1758
subst 1740 6 1431 1757 1759
subst 1713 1492 1721 1739 1760
subst 1722 7 1721 1761 1759
+ 5 234
+ 17 1431
= 1764 1
+ 17 234
= 1766 1735
+ 94 8
+ 5 95
= 1768 1769
all 1770
spec 34 5 323
spec 1771 233 1772
spec 1767 1 1773
subst 1765 1493 1721 1733 1774
= 1710 25
refl 1696
law 1777
subst 1776 166 234 1479 1778
subst 1711 1763 1721 1775 1779
subst 1711 1721 7 1762 1780
subst 1711 7 1465 1720 1781
mp 1697 1709 1782
mp 1647 1695 1783
mp 76 323 1784
intro 1785
gen 1786
mp 152 323 1787
intro 1788
dne 1789
intro 1790
gen 1791
mp 155 1693 1792
intro 1793
spec 585 1 323
+ 189 5
= 1796 166
= 1 117
refl 25
law 1799
subst 1798 25 5 323 1800
subst 1420 5 25 1801 1422
= 1796 1
+ 233 42
s 25
s 117
= 1 1806
= 1806 1
+ 42 233
+ 5 94
+ 1810 233
= 1811 1
+ 1 1723
= 1763 1493
spec 34 1 323
spec 33 233 1815
spec 1814 17 1816
+ 1 1743
+ 5 1502
= 1819 8
= 95 1424
spec 15 17 323
spec 1821 233 1822
refl 1818
law 1824
subst 1820 1743 1723 1823 1825
+ 1810 1
= 1827 1769
spec 23 1 323
spec 22 17 1829
spec 1828 233 1830
subst 1812 1818 1813 1826 1831
subst 1812 1813 1804 1817 1832
s 42
= 1 1811
+ 42 0
s 1836
+ 1810 0
s 1838
= 1839 166
add0 42
law 1841
refl 1837
law 1843
subst 1840 1836 42 1842 1844
addS 42 0
law 1846
subst 1812 1837 1834 1845 1847
refl 1809
law 1849
subst 1835 1809 1834 1848 1850
= 1806 166
spec 1821 1 1822
refl 1805
law 1854
subst 1852 25 42 1853 1855
subst 1808 1834 1809 1851 1856
subst 1808 1809 1804 1833 1857
subst 1807 1805 1804 1858 1855
+ 1485 5
= 1860 1
+ 233 117
= 1862 234
refl 1735
law 1864
subst 1863 25 42 1853 1865
= 1486 1434
spec 1495 17 1496
spec 1867 1 1868
subst 1861 1735 1804 1866 1869
= 1796 13
= 189 1
= 1 1502
= 1502 1
= 1508 166
refl 1746
law 1876
subst 1875 1543 17 1545 1877
addS 17 0
law 1879
subst 1874 1746 141 1878 1880
refl 1743
law 1882
subst 1873 1743 141 1881 1883
subst 1872 1743 1723 1823 1884
refl 142
law 1886
subst 1871 141 1723 1885 1887
subst 1803 1734 1804 1870 1888
subst 1803 1804 1805 1859 1889
subst 1797 25 5 1802 1890
mp 143 1795 1891
intro 1892
mp 587 323 1893
intro 1894
gen 1895
mp 89 323 1896
intro 1897
dne 1898
intro 1899
gen 1900
gen 1901
mp 149 1794 1902
intro 1903
* 252 94
+ 1905 1
= 1906 128
imp 1907 76
all 1908
imp 1909 76
* 337 109
+ 1911 1
= 1912 1905
imp 1913 76
all 1914
imp 1915 76
* 5 94
* 109 1
+ 1917 1918
+ 1905 1919
= 1920 128
spec 1914 1919 323
* 17 109
+ 1923 57
+ 1911 1924
= 1925 750
+ 252 5
+ 337 17
= 1 1928
refl 1927
law 1930
subst 1929 1927 109 323 1931
subst 719 109 1927 1932 721
* 1928 5
+ 1923 1934
+ 1911 1935
* 1928 1
= 1936 1937
= 1 1435
refl 95
law 1940
subst 1939 95 17 323 1941
subst 1411 17 95 1942 1417
= 1936 1
* 94 252
+ 1917 1945
+ 779 1946
+ 57 1947
* 1927 95
* 1928 1435
= 1 1950
= 1950 1
+ 5 252
* 1953 1424
+ 17 337
+ 5 109
* 1955 1956
= 1957 1
+ 57 1917
+ 779 1945
+ 1959 1960
* 5 17
+ 1962 1923
* 5 337
* 109 337
+ 1964 1965
+ 1963 1966
= 1967 1
+ 1917 1960
+ 57 1969
+ 1923 1966
+ 1962 1971
+ 1962 1
= 1972 1973
+ 1964 1
+ 1923 1975
+ 1923 1
+ 1964 1977
= 1976 1978
+ 1945 8
+ 1945 1
+ 5 1981
= 1980 1982
all 1983
spec 34 1917 323
spec 1984 779 1985
spec 1979 1945 1986
refl 1970
law 1988
subst 1974 1969 1947 1987 1989
+ 1963 1
+ 1962 1977
= 1991 1992
* 17 94
+ 1994 5
+ 1995 1
+ 1994 8
= 1996 1997
all 1998
spec 23 57 323
spec 1999 1917 2000
spec 1993 1960 2001
subst 1968 1970 1948 1990 2002
* 5 1424
* 252 1424
+ 2004 2005
* 17 1956
* 337 1956
+ 2007 2008
= 2009 1
+ 1959 2005
+ 1963 2008
= 2012 1991
= 2008 1
* 252 1
+ 2015 1905
+ 381 1911
= 2017 1
+ 779 1905
+ 1964 1911
= 2020 1975
* 337 1
* 1 337
= 2022 2023
spec 59 252 323
spec 2024 94 2025
refl 2019
law 2027
subst 2021 1905 1945 2026 2028
+ 1 1911
= 2017 2030
spec 2024 1 2025
refl 2016
law 2033
subst 2031 2015 779 2032 2034
subst 2018 2019 1960 2029 2035
* 337 8
+ 381 2022
= 2037 2038
* 366 8
* 366 1
+ 410 2041
= 2040 2042
all 2043
spec 67 252 323
spec 2044 1 2045
spec 2039 94 2046
subst 2014 2016 1960 2036 2047
refl 2011
law 2049
subst 2013 2005 1960 2048 2050
+ 1 2008
= 2009 2052
= 2007 1
+ 52 1917
+ 62 1923
+ 1 1923
= 2056 2057
* 1 17
= 63 2059
spec 59 5 323
spec 2060 1 2061
refl 2055
law 2063
subst 2058 52 57 2062 2064
* 94 8
* 94 1
+ 130 2067
= 2066 2068
all 2069
spec 67 5 323
spec 2070 1 2071
spec 65 94 2072
subst 2054 2055 1959 2065 2073
refl 2006
law 2075
subst 2053 2004 1959 2074 2076
subst 2010 2011 1961 2051 2077
* 1955 1
+ 63 2022
= 2079 2080
* 117 1
+ 2067 52
= 2082 2083
all 2084
spec 73 5 323
spec 2085 252 2086
spec 2081 1424 2087
subst 1958 2006 1961 2078 2088
subst 1958 1961 1948 2003 2089
* 1953 95
* 1955 1435
= 2092 2079
refl 2091
law 2094
subst 2093 95 1424 1440 2095
* 1 1435
= 1950 2097
+ 1 337
= 570 2099
spec 15 252 323
spec 2100 5 2101
refl 1949
law 2103
subst 2098 1927 1953 2102 2104
subst 1952 2091 1954 2096 2105
subst 1952 1954 1948 2090 2106
subst 1951 1949 1948 2107 2104
+ 779 1917
+ 57 2109
+ 1945 2110
+ 1964 1923
+ 1962 2112
+ 1965 2113
= 2114 1
+ 1945 2109
+ 57 2116
+ 1965 2112
+ 1962 2118
= 2119 1973
= 2118 1
+ 1945 1917
+ 779 2122
+ 1965 1923
+ 1964 2124
= 2125 1975
+ 1965 1
+ 1 1965
= 2127 2128
spec 15 1945 323
spec 2129 1917 2130
refl 2123
law 2132
subst 2126 2122 1946 2131 2133
+ 1965 1975
+ 1964 2127
= 2135 2136
* 252 366
+ 2138 8
+ 2138 1
+ 5 2140
= 2139 2141
all 2142
spec 34 1945 323
spec 2143 779 2144
spec 2137 1917 2145
subst 2121 2123 1947 2134 2146
refl 2117
law 2148
subst 2120 2116 1947 2147 2149
+ 1965 1973
+ 1962 2127
= 2151 2152
spec 2143 57 2144
spec 2153 2109 2154
subst 2115 2117 1948 2150 2155
* 1927 1
+ 1917 2157
+ 1945 2158
+ 1965 1935
= 2160 2127
= 1935 1
+ 57 779
+ 1917 2163
+ 1962 1964
+ 1923 2165
= 2166 1
+ 1917 779
+ 57 2168
+ 1923 1964
+ 1962 2170
= 2171 1973
= 1977 2057
spec 15 1917 323
spec 2173 779 2174
refl 2169
law 2176
subst 2172 2168 2109 2175 2177
+ 1923 1973
= 2179 1992
spec 1984 57 1985
spec 2180 779 2181
subst 2167 2169 2110 2178 2182
= 1935 1977
= 1934 1
* 1953 1
* 1955 5
= 2187 1
+ 52 2015
+ 62 381
= 2190 1
+ 57 2015
+ 1962 381
= 2193 1973
refl 2192
law 2195
subst 2194 2015 779 2032 2196
+ 1 381
= 2190 2198
refl 2189
law 2200
subst 2199 52 57 2062 2201
subst 2191 2192 2163 2197 2202
spec 2081 1 2087
subst 2188 2189 2163 2203 2204
= 1934 57
refl 2157
law 2207
subst 2206 1927 1953 2102 2208
subst 2185 2186 2163 2205 2209
refl 2158
law 2211
subst 2184 2157 2163 2210 2212
subst 2162 2164 2110 2183 2213
refl 2159
law 2215
subst 2161 2158 2110 2214 2216
+ 1 1935
= 1936 2218
+ 1905 2158
refl 2220
law 2221
subst 2219 1905 1945 2026 2222
subst 1944 2159 2111 2217 2223
subst 1944 2111 1948 2156 2224
subst 1944 1948 1949 2108 2225
subst 1938 95 17 1943 2226
subst 1926 1927 109 1933 2227
mp 1921 1922 2228
intro 2229
mp 1916 323 2230
intro 2231
gen 2232
mp 98 323 2233
intro 2234
dne 2235
mp 1910 323 2236
intro 2237
gen 2238
mp 113 323 2239
intro 2240
dne 2241
intro 2242
intro 2243
gen 2244
gen 2245
gen 2246
gen 2247
mp 140 1904 2248
intro 2249
+ 252 94
+ 2251 1
= 2252 115
imp 2253 76
all 2254
imp 2255 76
+ 337 109
+ 2257 1
= 2258 2251
imp 2259 76
all 2260
imp 2261 76
+ 2251 8
= 2263 115
spec 2260 8 323
+ 2257 18
= 2266 1424
+ 1928 1
= 2266 2268
= 2266 1
+ 94 252
+ 5 2271
+ 1 2272
+ 1927 95
+ 1928 1435
= 1 2275
= 2275 1
+ 1953 1424
+ 1955 1956
= 2279 1
+ 1 2271
+ 5 2281
spec 1771 1 1772
spec 32 2271 2283
+ 252 1424
+ 5 2285
+ 337 1956
+ 17 2287
= 2288 25
= 2287 1
+ 1 2251
+ 5 2257
= 2292 8
spec 2100 94 2101
refl 2291
law 2295
subst 2293 2251 2271 2294 2296
+ 337 8
+ 5 570
= 2298 2299
+ 366 8
+ 366 1
+ 5 2302
= 2301 2303
all 2304
spec 34 252 323
spec 2305 1 2306
spec 2300 94 2307
subst 2290 2291 2281 2297 2308
refl 2286
law 2310
subst 2289 2285 2281 2309 2311
+ 1955 1
+ 17 570
= 2313 2314
+ 117 1
= 2316 1768
all 2317
spec 23 5 323
spec 2318 252 2319
spec 2315 1424 2320
subst 2280 2286 2282 2312 2321
subst 2280 2282 2273 2284 2322
+ 1953 95
+ 1955 1435
= 2325 2313
refl 2324
law 2327
subst 2326 95 1424 1440 2328
+ 1 1435
= 2275 2330
refl 2274
law 2332
subst 2331 1927 1953 2102 2333
subst 2277 2324 2278 2329 2334
subst 2277 2278 2273 2323 2335
subst 2276 2274 2273 2336 2333
+ 2271 13
+ 109 337
+ 5 17
+ 2339 2340
= 2341 1
+ 1 1953
+ 94 2343
+ 5 1955
+ 109 2345
= 2346 1
+ 94 1953
+ 1 2348
+ 109 1955
+ 5 2350
= 2351 8
+ 109 25
+ 17 110
= 2353 2354
spec 1450 5 1451
spec 2355 252 2356
refl 2349
law 2358
subst 2352 2348 2272 2357 2359
+ 109 8
+ 5 110
= 2361 2362
spec 1450 1 1451
spec 2363 1953 2364
subst 2347 2349 2273 2360 2365
+ 252 13
+ 94 2367
+ 337 2340
+ 109 2369
= 2370 110
= 2369 1
+ 1 1927
+ 5 1928
= 2374 8
refl 2373
law 2376
subst 2375 1927 1953 2102 2377
spec 2300 5 2307
subst 2372 2373 2343 2378 2379
refl 2368
law 2381
subst 2371 2367 2343 2380 2382
+ 2339 1
+ 109 570
= 2384 2385
+ 1927 1
= 2387 1447
all 2388
spec 23 94 323
spec 2389 252 2390
spec 2386 13 2391
subst 2342 2368 2344 2383 2392
subst 2342 2344 2273 2366 2393
+ 2271 8
+ 2339 18
= 2396 2384
refl 2395
law 2398
subst 2397 8 13 1730 2399
+ 1 18
= 2266 2401
refl 2263
law 2403
subst 2402 2251 2271 2294 2404
subst 2270 2395 2338 2400 2405
subst 2270 2338 2273 2394 2406
subst 2270 2273 2274 2337 2407
subst 2269 95 17 1943 2408
subst 2267 1927 109 1933 2409
mp 2264 2265 2410
intro 2411
mp 2262 323 2412
intro 2413
gen 2414
mp 98 323 2415
intro 2416
dne 2417
mp 2256 323 2418
intro 2419
gen 2420
mp 113 323 2421
intro 2422
dne 2423
intro 2424
intro 2425
gen 2426
gen 2427
gen 2428
gen 2429
mp 127 2250 2430
intro 2431
= 110 17
imp 2433 76
all 2434
imp 2435 76
= 2361 17
spec 567 8 323
+ 252 18
= 2439 1
= 2439 13
= 1 109
+ 252 17
= 1 2443
refl 1435
law 2445
subst 2444 1435 94 323 2446
refl 94
law 2448
subst 2442 94 1435 2447 2449
+ 1 1956
+ 1435 1
+ 2443 5
= 1 2453
= 2453 1
+ 1956 1
+ 17 252
+ 2457 5
= 2458 1
+ 5 706
spec 32 109 2283
+ 17 1927
= 2462 25
= 565 709
spec 15 109 323
spec 2464 1 2465
refl 2362
law 2467
subst 2463 110 706 2466 2468
+ 2457 1
+ 17 565
= 2470 2471
spec 2318 109 2319
spec 2472 1 2473
subst 2459 2362 2460 2469 2474
subst 2459 2460 2451 2461 2475
= 2453 13
spec 2464 5 2465
refl 2452
law 2479
subst 2477 1435 1956 2478 2480
subst 2455 2456 2451 2476 2481
subst 2454 2452 2451 2482 2480
+ 109 13
+ 252 2340
= 2485 1
+ 5 2443
= 2487 8
refl 2330
law 2489
subst 2488 1435 1956 2478 2490
all 2300
spec 34 109 323
spec 2492 1 2493
spec 1449 5 2494
subst 2486 2330 2451 2491 2495
= 2439 565
refl 2361
law 2498
subst 2497 8 13 1730 2499
subst 2440 2484 2451 2496 2500
subst 2440 2451 2452 2483 2501
subst 2441 1435 94 2450 2502
subst 2440 95 17 1943 2503
mp 2437 2438 2504
intro 2505
mp 569 323 2506
intro 2507
gen 2508
mp 98 323 2509
intro 2510
dne 2511
mp 2436 323 2512
intro 2513
gen 2514
mp 98 323 2515
intro 2516
dne 2517
intro 2518
intro 2519
gen 2520
gen 2521
gen 2522
mp 108 2432 2523
intro 2524
= 1465 1
spec 88 0 323
= 1543 1
subst 2528 5 1 323 1716
mp 2526 2527 2529
intro 2530
intro 2531
gen 2532
gen 2533
mp 93 2525 2534
intro 2535
spec 82 1 323
spec 3 1 323
mp 3 2537 2538
intro 2539
gen 2540
mp 85 2536 2541
intro 2542
= 1463 1
spec 77 0 323
mp 2544 2545 1469
intro 2546
gen 2547
mp 80 2543 2548
intro 2549
+ 94 17
* 2551 5
= 2552 1
* 1 18
* 5 2551
= 2555 1
+ 2059 57
+ 1917 1962
= 2558 1
+ 63 57
+ 130 1962
= 2561 204
spec 59 1 323
spec 58 5 2563
refl 2560
law 2565
subst 2562 57 52 2564 2566
+ 1 1962
= 2558 2568
spec 58 17 2563
refl 2557
law 2571
subst 2569 2059 63 2570 2572
subst 2559 2560 70 2567 2573
* 5 95
+ 1917 52
= 2575 2576
spec 67 1 323
spec 66 17 2578
spec 2577 5 2579
subst 2556 2557 70 2574 2580
* 2551 1
* 1 2551
= 2582 2583
spec 59 18 323
spec 2584 1 2585
subst 2553 2554 70 2581 2586
gen 2587
gen 2588
gen 2589
mp 74 2550 2590
intro 2591
* 17 1696
* 17 166
+ 62 2594
= 2593 2595
imp 65 2596
all 2597
* 5 1463
* 5 0
+ 52 2600
= 2599 2601
ind 65
* 17 1465
= 2604 1
+ 52 0
+ 62 0
= 2607 1207
* 17 0
= 1 2609
refl 2600
law 2611
subst 2610 2600 0 1271 2612
refl 2606
law 2614
subst 2608 0 2600 2613 2615
= 1 2607
add0 52
law 2618
subst 2617 2606 52 2619 2615
subst 1261 2606 2601 2616 2620
= 2604 63
refl 2599
law 2623
subst 2622 1463 1 1469 2624
subst 2605 52 2601 2621 2625
mp 2602 2603 2626
* 94 1710
= 2628 1
* 17 9
s 18
* 94 2631
= 2632 1
+ 61 17
* 94 18
+ 2635 94
= 2636 1
+ 64 17
+ 1212 130
+ 2639 94
= 2640 1
+ 63 17
+ 62 2642
+ 130 94
+ 1212 2644
= 2645 1217
* 94 6
= 1 2647
mulS 17 1
law 2649
refl 2594
law 2651
subst 2648 2594 2642 2650 2652
refl 2643
law 2654
subst 2646 2642 2594 2653 2655
+ 2639 1
+ 1212 204
= 2657 2658
+ 277 5
+ 2660 1
+ 277 8
= 2661 2662
all 2663
spec 23 62 323
spec 2664 63 2665
spec 2659 17 2666
subst 2641 2643 2595 2656 2667
= 2636 1424
refl 2634
law 2670
subst 2669 61 64 323 2671
subst 2637 2638 2595 2668 2672
mulS 17 8
law 2674
subst 2633 2634 2595 2673 2675
= 2628 2067
addS 5 1
law 2678
refl 2593
law 2680
subst 2677 1696 9 2679 2681
subst 2629 2630 2595 2676 2682
intro 2683
gen 2684
mp 2598 2627 2685
gen 2686
gen 2687
mp 68 2592 2688
intro 2689
* 5 166
* 166 5
= 2691 2692
imp 58 2693
all 2694
* 1 0
= 2696 48
ind 58
= 2600 1
* 0 5
= 1 2700
spec 49 1 323
refl 48
law 2703
subst 2701 48 0 2702 2704
mul0 1
law 2706
subst 2699 0 48 2705 2707
mp 2697 2698 2708
* 17 6
= 2710 1
+ 52 5
+ 62 17
= 2713 1
+ 57 5
* 6 17
= 1 2716
spec 55 1 323
spec 54 5 2718
refl 2692
law 2720
subst 2717 2692 2715 2719 2721
= 2713 42
refl 2712
law 2724
subst 2723 52 57 323 2725
subst 2714 2715 2692 2722 2726
mulS 5 1
law 2728
subst 2711 2712 2692 2727 2729
intro 2730
gen 2731
mp 2695 2709 2732
gen 2733
mp 60 2690 2734
intro 2735
* 6 166
+ 2691 166
= 2737 2738
imp 54 2739
all 2740
* 166 0
+ 2696 0
= 2742 2743
ind 54
* 6 0
= 2746 1
+ 2600 0
= 1 2748
add0 2696
law 2750
refl 2743
law 2752
subst 2749 2743 2696 2751 2753
= 1 2600
refl 2696
law 2756
subst 2755 2696 0 2707 2757
subst 1182 2696 2743 2754 2758
mul0 166
law 2760
subst 2747 0 2743 2759 2761
mp 2744 2745 2762
* 141 6
= 2764 1
+ 51 6
+ 604 141
= 2767 1
+ 53 6
+ 62 5
+ 2770 141
= 2771 1
+ 53 5
s 2773
+ 2770 17
s 2775
= 2776 1
+ 2712 1
s 2778
+ 2713 5
s 2780
= 2781 1
+ 2712 166
+ 2713 6
= 2784 1698
= 1 2710
refl 2691
law 2787
subst 2786 2691 2712 2729 2788
refl 2783
law 2790
subst 2785 2712 2691 2789 2791
= 1 2784
addS 2712 1
law 2794
subst 2793 2783 2779 2795 2791
subst 2782 2783 2738 2792 2796
= 2776 166
+ 2770 1
+ 1207 5
= 2799 2800
+ 1212 5
+ 2802 1
+ 1217 5
= 2803 2804
all 2805
spec 29 52 323
spec 2806 1 2807
spec 2801 5 2808
refl 2774
law 2810
subst 2798 2773 2778 2809 2811
subst 2777 2779 2738 2797 2812
addS 53 5
law 2814
subst 2772 2774 2738 2813 2815
= 2767 1702
refl 2766
law 2818
subst 2817 51 53 323 2819
subst 2768 2769 2738 2816 2820
mulS 6 1
law 2822
subst 2765 2766 2738 2821 2823
intro 2824
gen 2825
mp 2741 2763 2826
gen 2827
mp 56 2736 2828
intro 2829
* 0 166
= 2831 0
imp 49 2832
all 2833
* 0 0
= 2835 0
ind 49
mul0 0
law 2838
mp 2836 2837 2839
* 0 6
= 2841 1
+ 48 0
+ 2700 0
= 2844 1
add0 48
law 2846
subst 2845 48 0 323 2847
mulS 0 1
law 2849
subst 2842 2843 0 2848 2850
intro 2851
gen 2852
mp 2834 2840 2853
mp 50 2830 2854
intro 2855
= 95 25
= 94 17
imp 2857 2858
= 110 8
= 109 5
imp 2860 2861
all 2862
spec 40 17 323
spec 2863 5 2864
spec 2859 1 2865
= 117 1
= 1810 1
spec 14 5 1458
subst 2868 13 8 2869 323
subst 2867 42 8 2870 1853
mp 36 2866 2871
intro 2872
gen 2873
gen 2874
gen 2875
mp 47 2856 2876
intro 2877
+ 17 166
= 2879 1696
imp 2880 37
imp 38 2881
all 2882
= 1465 1463
imp 2884 86
ind 38
subst 2528 1463 1 1469 323
subst 294 1465 1 2887 1719
intro 2888
mp 2885 2886 2889
= 1805 9
inj 25 8
law 2892
+ 94 6
= 2894 1
subst 2895 1696 9 2679 323
= 1 2894
addS 17 1
law 2898
refl 2879
law 2900
subst 2897 2879 1805 2899 2901
subst 1808 2879 9 2896 2902
mp 2891 2893 2903
mp 36 323 2904
intro 2905
intro 2906
gen 2907
mp 2883 2890 2908
gen 2909
gen 2910
mp 41 2878 2911
intro 2912
+ 94 18
= 2914 1
+ 2551 5
= 2916 1
+ 2340 1
+ 17 94
+ 2919 1
+ 17 95
= 2920 2921
spec 2318 17 2319
spec 2922 1 2923
= 2916 13
spec 1821 5 1822
refl 19
law 2927
subst 2925 18 2340 2926 2928
subst 2917 2918 31 2924 2929
= 1 2916
+ 2551 1
+ 94 25
= 2932 2933
= 2452 2361
all 2935
spec 23 17 323
spec 2936 5 2937
spec 2934 1 2938
subst 2931 19 20 2939 2928
subst 2915 19 31 2930 2940
gen 2941
gen 2942
gen 2943
mp 35 2913 2944
intro 2945
+ 17 13
+ 117 17
= 1 2948
spec 2936 1 2937
spec 2317 5 2950
refl 26
law 2952
subst 2949 26 2947 2951 2953
= 2914 95
refl 20
law 2956
subst 2955 8 13 1730 2957
subst 2915 2947 26 2954 2958
subst 2917 20 26 2959 2939
gen 2960
gen 2961
gen 2962
mp 30 2946 2963
intro 2964
+ 18 166
+ 17 1696
= 2966 2967
imp 21 2968
all 2969
+ 8 0
+ 5 1463
= 2971 2972
ind 21
+ 18 0
= 2975 1
= 18 25
= 1 1465
refl 1463
law 2979
subst 2978 1463 1 1469 2980
refl 8
law 2982
subst 2977 1 1463 2981 2983
add0 8
law 2985
subst 2976 8 2972 2984 2986
mp 2973 2974 2987
+ 2551 6
= 2989 1
s 19
s 2916
= 2992 1
s 20
s 2914
= 2995 1
+ 17 9
+ 94 2631
= 2998 95
= 1 1710
subst 3000 1696 9 2679 1778
refl 2997
law 3002
subst 2999 9 1696 3001 3003
= 1 2998
addS 17 8
law 3006
subst 3005 2997 2994 3007 3003
subst 2996 2997 2967 3004 3008
= 2992 166
refl 2991
law 3011
subst 3010 19 20 323 3012
subst 2993 2994 2967 3009 3013
addS 18 1
law 3015
subst 2990 2991 2967 3014 3016
intro 3017
gen 3018
mp 2970 2988 3019
gen 3020
gen 3021
mp 24 2965 3022
intro 3023
+ 166 5
= 1696 3025
imp 14 3026
all 3027
= 1463 2
ind 14
+ 0 5
= 1 3031
refl 2
law 3033
subst 3032 2 1 2538 3034
subst 2526 1 2 3035 1469
mp 3029 3030 3036
= 2631 1
s 13
+ 6 17
= 1 3040
spec 11 1 323
spec 10 5 3042
refl 3025
law 3044
subst 3041 3025 3039 3043 3045
= 2631 166
refl 9
law 3048
subst 3047 8 13 323 3049
subst 3038 3039 3025 3046 3050
subst 1711 9 3025 3051 2679
intro 3052
gen 3053
mp 3028 3037 3054
gen 3055
mp 16 3024 3056
intro 3057
+ 6 166
s 1696
= 3059 3060
imp 10 3061
all 3062
+ 166 0
= 3064 1464
ind 10
+ 6 0
= 3067 1
subst 1649 1 1463 2981 1672
add0 166
law 3070
subst 3068 166 1464 3069 3071
mp 3065 3066 3072
+ 141 6
= 3074 1
s 7
s 1712
= 3077 1
s 9
s 2631
= 3080 166
refl 3079
law 3082
subst 3081 9 1696 3001 3083
= 3077 166
refl 3076
law 3086
subst 3085 7 9 323 3087
subst 3078 3079 3060 3084 3088
addS 6 1
law 3090
subst 3075 3076 3060 3089 3091
intro 3092
gen 3093
mp 3063 3073 3094
gen 3095
mp 12 3058 3096
intro 3097
+ 0 166
= 3099 166
imp 3 3100
all 3101
+ 0 0
= 3103 0
ind 3
add0 0
law 3106
mp 3104 3105 3107
+ 0 6
= 3109 1
s 2
s 3031
= 3112 166
refl 3111
law 3114
subst 3113 2 1 323 3115
addS 0 1
law 3117
subst 3110 3111 166 3116 3118
intro 3119
gen 3120
mp 3102 3108 3121
mp 4 3098 3122"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n2) + n3) = (n1 * n2)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n1 * n3)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n2 * n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (n1 * n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (n3 = n5))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n0 * n2) + n3) = (n1 * n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (n1 * n3))) → ((∃ n4 : Nat, ((n1 + n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (n1 * n2))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → (n3 = n5))))))))))))) :=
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
