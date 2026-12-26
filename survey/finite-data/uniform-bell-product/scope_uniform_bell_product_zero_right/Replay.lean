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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
* 83 14
s 140
= 85 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 83
= 0 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
= 32 141
imp 155 10
all 156
imp 157 10
+ 146 6
= 0 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 158 164
imp 165 10
= 2 83
imp 166 167
imp 154 168
all 169
all 170
all 171
v n5
s 173
+ 174 2
v n13
= 175 176
imp 177 10
all 178
imp 179 10
+ 83 2
v n12
* 173 182
+ 183 182
= 181 184
imp 185 10
all 186
imp 187 10
+ 83 0
v n11
* 4 190
+ 191 190
= 189 192
imp 188 193
+ 184 2
= 195 83
imp 196 10
all 197
imp 198 10
= 0 82
imp 199 200
imp 201 10
imp 194 202
imp 203 10
= 181 182
imp 205 10
all 206
imp 207 10
+ 83 14
= 209 190
imp 208 210
+ 182 2
= 212 83
imp 213 10
all 214
imp 215 10
= 14 82
imp 216 217
imp 218 10
imp 211 219
imp 220 10
+ 5 2
= 222 0
imp 223 10
all 224
imp 225 10
= 2 82
imp 226 227
+ 0 2
= 229 4
imp 230 10
all 231
imp 232 10
+ 26 0
= 234 33
= 25 182
imp 236 10
all 237
imp 238 10
imp 239 120
all 240
all 241
v n10
s 243
* 244 6
s 245
= 175 246
imp 247 10
all 248
imp 249 10
* 2 246
+ 251 173
= 14 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
imp 259 10
imp 242 260
imp 261 10
imp 262 10
imp 100 263
imp 264 10
imp 265 10
all 266
imp 267 10
imp 268 10
all 269
imp 270 10
= 25 190
imp 272 10
all 273
imp 274 10
imp 275 120
all 276
all 277
v n9
s 279
* 280 6
s 281
= 222 282
imp 283 10
all 284
imp 285 10
* 2 282
+ 287 4
= 14 288
imp 289 10
all 290
imp 291 10
imp 292 10
imp 286 293
imp 294 10
imp 295 10
imp 278 296
imp 297 10
imp 298 10
imp 100 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
= 25 40
imp 308 10
all 309
imp 310 10
imp 311 120
all 312
all 313
s 26
* 315 6
s 316
= 3 317
imp 318 10
all 319
imp 320 10
* 2 317
+ 322 0
= 14 323
imp 324 10
all 325
imp 326 10
imp 327 10
imp 321 328
imp 329 10
imp 330 10
imp 314 331
imp 332 10
imp 333 10
imp 100 334
imp 335 10
imp 336 10
all 337
imp 338 10
imp 339 10
all 340
imp 341 10
* 6 2
* 343 4
= 344 14
imp 345 10
imp 342 346
imp 347 10
imp 348 10
imp 307 349
imp 350 10
imp 351 10
imp 271 352
imp 353 10
imp 354 10
imp 235 355
imp 356 10
imp 357 10
all 358
imp 359 10
imp 360 10
all 361
imp 362 10
imp 363 10
all 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 233 369
imp 370 10
imp 228 371
imp 372 10
v n14
* 174 374
s 375
= 25 376
imp 377 10
all 378
imp 379 10
v n15
* 2 376
+ 382 14
= 381 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 380 388
imp 389 10
* 14 6
s 391
+ 392 2
s 174
* 394 374
s 395
= 393 396
imp 397 10
all 398
imp 399 10
* 2 396
+ 401 391
= 381 402
imp 403 10
all 404
imp 405 10
imp 406 10
imp 400 407
imp 408 10
imp 390 409
imp 373 410
imp 221 411
imp 204 412
imp 180 413
all 414
all 415
all 416
all 417
all 418
+ 315 2
= 420 40
imp 421 10
all 422
imp 423 10
* 26 33
+ 425 33
= 181 426
imp 427 10
all 428
imp 429 10
+ 83 4
* 173 26
+ 432 26
= 431 433
imp 430 434
+ 426 2
= 436 83
imp 437 10
all 438
imp 439 10
= 4 82
imp 440 441
imp 442 10
imp 435 443
imp 444 10
= 181 33
imp 446 10
all 447
imp 448 10
= 189 26
imp 449 450
+ 33 2
= 452 83
imp 453 10
all 454
imp 455 10
imp 456 200
imp 457 10
imp 451 458
imp 459 10
= 175 4
imp 461 10
all 462
imp 463 10
= 6 82
imp 464 465
+ 4 2
= 467 173
imp 468 10
all 469
imp 470 10
+ 33 0
= 472 40
= 25 176
imp 474 10
all 475
imp 476 10
imp 477 120
all 478
all 479
s 190
* 481 6
s 482
= 175 483
imp 484 10
all 485
imp 486 10
* 2 483
+ 488 173
= 14 489
imp 490 10
all 491
imp 492 10
imp 493 10
imp 487 494
imp 495 10
imp 496 10
imp 480 497
imp 498 10
imp 499 10
imp 100 500
imp 501 10
imp 502 10
all 503
imp 504 10
imp 505 10
all 506
imp 507 10
= 222 246
imp 509 10
all 510
imp 511 10
+ 251 4
= 14 513
imp 514 10
all 515
imp 516 10
imp 517 10
imp 512 518
imp 519 10
imp 520 10
imp 242 521
imp 522 10
imp 523 10
imp 100 524
imp 525 10
imp 526 10
all 527
imp 528 10
imp 529 10
all 530
imp 531 10
* 343 173
= 533 14
imp 534 10
imp 342 535
imp 536 10
imp 537 10
imp 532 538
imp 539 10
imp 540 10
imp 508 541
imp 542 10
imp 543 10
imp 473 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 549 10
all 550
imp 551 10
imp 552 10
all 553
imp 554 10
imp 555 10
all 556
imp 557 10
imp 471 558
imp 559 10
imp 466 560
imp 561 10
* 315 279
s 563
= 3 564
imp 565 10
all 566
imp 567 10
* 2 564
+ 569 0
= 243 570
imp 571 10
all 572
imp 573 10
imp 574 10
imp 568 575
imp 576 10
s 315
* 578 279
s 579
= 32 580
imp 581 10
all 582
imp 583 10
* 2 580
+ 585 6
= 243 586
imp 587 10
all 588
imp 589 10
imp 590 10
imp 584 591
imp 592 10
= 2 391
imp 593 594
imp 577 595
imp 562 596
imp 460 597
imp 445 598
imp 424 599
imp 419 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
all 610
+ 6 2
= 612 83
imp 613 10
all 614
imp 615 10
* 83 0
s 617
= 85 618
imp 619 10
all 620
imp 621 10
* 2 618
+ 623 83
= 4 624
imp 625 10
all 626
imp 627 10
imp 628 10
imp 622 629
imp 630 10
= 175 33
imp 632 10
all 633
imp 634 10
= 181 433
imp 636 10
all 637
imp 638 10
* 4 173
+ 640 173
= 189 641
imp 639 642
+ 433 2
= 644 83
imp 645 10
all 646
imp 647 10
imp 648 200
imp 649 10
imp 643 650
imp 651 10
= 181 26
imp 653 10
all 654
imp 655 10
= 209 173
imp 656 657
+ 26 2
= 659 83
imp 660 10
all 661
imp 662 10
imp 663 217
imp 664 10
imp 658 665
imp 666 10
* 174 40
s 668
= 25 669
imp 670 10
all 671
imp 672 10
* 2 669
+ 674 14
= 279 675
imp 676 10
all 677
imp 678 10
imp 679 10
imp 673 680
imp 681 10
* 394 40
s 683
= 393 684
imp 685 10
all 686
imp 687 10
* 2 684
+ 689 391
= 279 690
imp 691 10
all 692
imp 693 10
imp 694 10
imp 688 695
imp 696 10
imp 682 697
imp 373 698
imp 667 699
imp 652 700
imp 635 701
all 702
all 703
all 704
all 705
all 706
= 612 0
imp 708 10
all 709
imp 710 10
* 24 173
s 712
= 32 713
imp 714 10
all 715
imp 716 10
* 2 713
+ 718 6
= 26 719
imp 720 10
all 721
imp 722 10
imp 723 10
imp 717 724
imp 725 10
imp 726 167
all 727
imp 711 728
all 729
imp 707 730
imp 631 731
imp 616 732
all 733
all 734
all 735
all 736
= 175 83
imp 738 10
all 739
imp 740 10
* 173 33
+ 742 33
= 181 743
imp 744 10
all 745
imp 746 10
* 4 26
+ 748 26
= 189 749
imp 747 750
+ 743 2
= 752 83
imp 753 10
all 754
imp 755 10
imp 756 200
imp 757 10
imp 751 758
imp 759 10
= 209 26
imp 449 761
imp 456 217
imp 763 10
imp 762 764
imp 765 10
imp 766 699
imp 760 767
imp 741 768
all 769
all 770
all 771
all 772
all 773
* 84 0
s 775
= 32 776
imp 777 10
all 778
imp 779 10
* 2 776
+ 781 6
= 4 782
imp 783 10
all 784
imp 785 10
imp 786 10
imp 780 787
imp 788 10
imp 789 167
imp 774 790
imp 631 791
all 792
all 793
all 794
all 795
imp 796 10
imp 737 797
imp 798 10
imp 799 10
imp 611 800
imp 801 10
imp 802 10
imp 172 803
imp 804 10
imp 805 10
imp 139 806
imp 807 10
imp 808 10
imp 81 809
imp 810 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
* 51 17
s 890
= 733 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 51
= 112 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
= 7 891
imp 905 89
all 906
imp 907 89
+ 896 5
= 112 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
= 1 51
imp 916 917
imp 904 918
all 919
all 920
all 921
+ 578 1
v n13
= 923 924
imp 925 89
all 926
imp 927 89
v n12
* 379 929
+ 930 929
= 231 931
imp 932 89
all 933
imp 934 89
+ 51 112
v n11
* 127 937
+ 938 937
= 936 939
imp 935 940
+ 931 1
= 942 51
imp 943 89
all 944
imp 945 89
= 112 0
imp 946 947
imp 948 89
imp 941 949
imp 950 89
= 231 929
imp 952 89
all 953
imp 954 89
+ 51 17
= 956 937
imp 955 957
+ 929 1
= 959 51
imp 960 89
all 961
imp 962 89
= 17 0
imp 963 964
imp 965 89
imp 958 966
imp 967 89
= 577 112
imp 969 89
all 970
imp 971 89
imp 972 191
= 113 127
imp 974 89
all 975
imp 976 89
+ 527 112
= 978 534
= 169 929
imp 980 89
all 981
imp 982 89
imp 983 772
all 984
all 985
v n10
s 987
* 988 5
s 989
= 923 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 379
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
imp 1003 89
imp 986 1004
imp 1005 89
imp 1006 89
imp 748 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
= 169 937
imp 1016 89
all 1017
imp 1018 89
imp 1019 772
all 1020
all 1021
s 794
* 1023 5
s 1024
= 577 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 89
imp 1022 1039
imp 1040 89
imp 1041 89
imp 748 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
= 169 705
imp 1051 89
all 1052
imp 1053 89
imp 1054 772
all 1055
all 1056
* 844 5
s 1058
= 680 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 112
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
imp 1072 89
imp 1057 1073
imp 1074 89
imp 1075 89
imp 748 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
* 59 127
= 1085 17
imp 1086 89
imp 1084 1087
imp 1088 89
imp 1089 89
imp 1050 1090
imp 1091 89
imp 1092 89
imp 1015 1093
imp 1094 89
imp 1095 89
imp 979 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 977 1110
imp 1111 89
imp 973 1112
imp 1113 89
v n14
* 578 1115
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
v n15
* 1 1117
+ 1123 17
= 1122 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1121 1129
imp 1130 89
+ 422 1
s 578
* 1133 1115
s 1134
= 1132 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 69
= 1122 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1131 1148
imp 1114 1149
imp 968 1150
imp 951 1151
imp 928 1152
all 1153
all 1154
all 1155
all 1156
all 1157
+ 844 1
= 1159 705
imp 1160 89
all 1161
imp 1162 89
* 527 534
+ 1164 534
= 231 1165
imp 1166 89
all 1167
imp 1168 89
+ 51 127
* 379 527
+ 1171 527
= 1170 1172
imp 1169 1173
+ 1165 1
= 1175 51
imp 1176 89
all 1177
imp 1178 89
= 127 0
imp 1179 1180
imp 1181 89
imp 1174 1182
imp 1183 89
= 231 534
imp 1185 89
all 1186
imp 1187 89
= 936 527
imp 1188 1189
+ 534 1
= 1191 51
imp 1192 89
all 1193
imp 1194 89
imp 1195 947
imp 1196 89
imp 1190 1197
imp 1198 89
= 923 127
imp 1200 89
all 1201
imp 1202 89
= 5 0
imp 1203 1204
= 128 379
imp 1206 89
all 1207
imp 1208 89
+ 534 112
= 1210 705
= 169 924
imp 1212 89
all 1213
imp 1214 89
imp 1215 772
all 1216
all 1217
s 937
* 1219 5
s 1220
= 923 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 379
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
imp 1218 1235
imp 1236 89
imp 1237 89
imp 748 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
= 577 990
imp 1247 89
all 1248
imp 1249 89
+ 995 127
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 89
imp 986 1259
imp 1260 89
imp 1261 89
imp 748 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
* 59 379
= 1271 17
imp 1272 89
imp 1084 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 1278 89
imp 1246 1279
imp 1280 89
imp 1281 89
imp 1211 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1209 1296
imp 1297 89
imp 1205 1298
imp 1299 89
* 844 794
s 1301
= 680 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 112
= 987 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
s 844
* 1316 794
s 1317
= 7 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 5
= 987 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
= 1 69
imp 1331 1332
imp 1315 1333
imp 1300 1334
imp 1199 1335
imp 1184 1336
imp 1163 1337
imp 1158 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
imp 390 201
imp 117 191
imp 1351 89
imp 1350 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
all 1357
all 1358
= 0 0
imp 186 1360
+ 127 112
= 1362 379
= 169 987
imp 1364 89
all 1365
imp 1366 89
imp 1367 772
all 1368
all 1369
s 705
* 1371 5
s 1372
= 923 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 379
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1386 89
imp 1370 1387
imp 1388 89
imp 1389 89
imp 748 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
= 169 794
imp 1399 89
all 1400
imp 1401 89
imp 1402 772
all 1403
all 1404
s 534
* 1406 5
s 1407
= 577 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 127
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
imp 1421 89
imp 1405 1422
imp 1423 89
imp 1424 89
imp 748 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
* 59 0
= 1434 17
imp 1435 89
imp 1084 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1398 1442
imp 1443 89
imp 1444 89
imp 1363 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 204 1459
imp 1460 89
imp 1361 1461
imp 1462 89
imp 186 1463
all 1464
all 1465
+ 379 112
= 1467 527
= 923 1025
imp 1469 89
all 1470
imp 1471 89
+ 1030 379
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 89
imp 1022 1481
imp 1482 89
imp 1483 89
imp 748 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
= 577 1373
imp 1493 89
all 1494
imp 1495 89
+ 1378 127
= 17 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1496 1502
imp 1503 89
imp 1504 89
imp 1370 1505
imp 1506 89
imp 1507 89
imp 748 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
+ 1406 1
= 1517 527
imp 1518 89
all 1519
imp 1520 89
imp 1521 1180
+ 527 1
= 1523 534
imp 1524 89
all 1525
imp 1526 89
+ 794 112
= 1528 987
= 169 1122
imp 1530 89
all 1531
imp 1532 89
imp 1533 772
all 1534
all 1535
s 924
* 1537 5
s 1538
= 923 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 379
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1536 1553
imp 1554 89
imp 1555 89
imp 748 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
= 169 1115
imp 1565 89
all 1566
imp 1567 89
imp 1568 772
all 1569
all 1570
s 929
* 1572 5
s 1573
= 577 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 127
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1587 89
imp 1571 1588
imp 1589 89
imp 1590 89
imp 748 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
* 59 705
= 1600 17
imp 1601 89
imp 1084 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 1607 89
imp 1564 1608
imp 1609 89
imp 1610 89
imp 1529 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1527 1625
imp 1626 89
imp 1522 1627
imp 1628 89
imp 1086 1629
imp 1084 1630
imp 1516 1631
imp 1492 1632
imp 1468 1633
all 1634
all 1635
all 1636
all 1637
all 1638
all 1639
all 1640
= 7 0
imp 1642 89
all 1643
imp 1644 89
= 51 0
imp 1645 1646
+ 0 112
= 1648 127
= 923 1408
imp 1650 89
all 1651
imp 1652 89
+ 1413 379
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 89
imp 1405 1662
imp 1663 89
imp 1664 89
imp 748 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
= 577 735
imp 1674 89
all 1675
imp 1676 89
+ 740 127
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 1685 89
imp 775 1686
imp 1687 89
imp 1688 89
imp 748 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
* 59 51
= 1698 17
imp 1699 89
imp 1084 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 1705 89
imp 1673 1706
imp 1707 89
imp 1708 89
imp 1649 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 97 1723
imp 1724 89
imp 1647 1725
imp 1726 89
all 1727
imp 186 89
imp 1729 204
all 1730
all 1731
= 680 735
imp 1733 89
all 1734
imp 1735 89
+ 740 112
= 17 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1736 1742
imp 1743 89
imp 1744 89
imp 775 1745
imp 1746 89
imp 1747 89
imp 748 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 917
all 1757
= 680 857
imp 1759 89
all 1760
imp 1761 89
+ 862 112
= 17 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1762 1768
imp 1769 89
imp 1770 89
imp 851 1771
imp 1772 89
imp 1773 89
imp 748 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 169 534
imp 1783 89
all 1784
imp 1785 89
imp 1786 772
all 1787
all 1788
* 578 5
s 1790
= 680 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 112
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1789 1805
imp 1806 89
imp 1807 89
imp 748 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
* 168 1
= 5 1817
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1782 1824
all 1825
all 1826
= 577 1791
imp 1828 89
all 1829
imp 1830 89
+ 1796 127
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 1789 1840
imp 1841 89
imp 1842 89
imp 748 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1816 104
imp 1851 1852
all 1853
all 1854
all 1855
imp 1084 1086
imp 1516 1857
imp 1492 1858
imp 1468 1859
imp 1629 1860
all 1861
all 1862
all 1863
all 1864
all 1865
all 1866
all 1867
+ 298 17
= 1869 127
= 923 576
imp 1871 89
all 1872
imp 1873 89
imp 1874 191
= 577 379
imp 1876 89
all 1877
imp 1878 89
+ 1406 112
= 1880 705
= 169 1572
imp 1882 89
all 1883
imp 1884 89
imp 1885 772
all 1886
all 1887
s 988
* 1889 5
s 1890
= 577 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 127
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 89
imp 1888 1905
imp 1906 89
imp 1907 89
imp 748 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 1090
imp 1917 89
imp 1918 89
imp 1246 1919
imp 1920 89
imp 1921 89
imp 1881 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1879 1936
imp 1937 89
imp 1875 1938
imp 1939 89
+ 1133 1
= 1941 576
imp 1942 89
all 1943
imp 1944 89
imp 1945 216
= 1880 1371
= 169 1537
imp 1948 89
all 1949
imp 1950 89
imp 1951 772
all 1952
all 1953
s 1219
* 1955 5
s 1956
= 923 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 379
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
imp 1970 89
imp 1954 1971
imp 1972 89
imp 1973 89
imp 748 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
+ 379 127
* 59 1983
= 1984 17
imp 1985 89
imp 1084 1986
imp 1987 89
imp 1988 89
imp 1916 1989
imp 1990 89
imp 1991 89
imp 1982 1992
imp 1993 89
imp 1994 89
imp 1947 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 582 2009
imp 2010 89
imp 1946 2011
imp 2012 89
imp 1940 2013
imp 1300 2014
imp 1870 2015
all 2016
all 2017
all 2018
all 2019
all 2020
imp 843 244
all 2022
all 2023
= 680 17
imp 2025 89
all 2026
imp 2027 89
imp 2028 191
imp 1516 1090
imp 2030 89
imp 2031 89
imp 1492 2032
imp 2033 89
imp 2034 89
imp 1468 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 390 2049
imp 2050 89
imp 2029 2051
imp 2052 89
imp 2053 191
imp 2028 2054
all 2055
all 2056
all 2057
imp 972 1204
imp 1050 1276
imp 2060 89
imp 2061 89
imp 1015 2062
imp 2063 89
imp 2064 89
imp 979 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 977 2079
imp 2080 89
imp 2059 2081
imp 2082 89
imp 1114 104
imp 2083 2084
all 2085
all 2086
all 2087
all 2088
imp 180 1646
= 1362 127
imp 1433 1703
imp 2092 89
imp 2093 89
imp 1673 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 92 2111
imp 2112 89
imp 2090 2113
imp 2114 89
all 2115
= 577 298
imp 2117 89
all 2118
imp 2119 89
imp 2120 191
= 680 127
imp 2122 89
all 2123
imp 2124 89
+ 844 112
= 2126 534
= 169 1219
imp 2128 89
all 2129
imp 2130 89
imp 2131 772
all 2132
all 2133
s 1023
* 2135 5
s 2136
= 577 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 127
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2134 2151
imp 2152 89
imp 2153 89
imp 748 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 1090
imp 2163 89
imp 2164 89
imp 1015 2165
imp 2166 89
imp 2167 89
imp 2127 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2125 2182
imp 2183 89
imp 2121 2184
imp 2185 89
+ 855 1
= 2187 298
imp 2188 89
all 2189
imp 2190 89
imp 2191 216
= 680 576
imp 2193 89
all 2194
imp 2195 89
= 2126 1406
= 923 1891
imp 2198 89
all 2199
imp 2200 89
+ 1896 379
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 2209 89
imp 1888 2210
imp 2211 89
imp 2212 89
imp 748 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2162 1989
imp 2222 89
imp 2223 89
imp 2221 2224
imp 2225 89
imp 2226 89
imp 2197 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2196 2241
imp 2242 89
imp 2192 2243
imp 2244 89
imp 2186 2245
imp 2083 2246
all 2247
all 2248
all 2249
all 2250
imp 2053 89
all 2252
imp 2253 89
all 2254
all 2255
imp 752 191
= 2 17
imp 2258 89
all 2259
imp 2260 89
= 1648 379
imp 1697 1090
imp 2263 89
imp 2264 89
imp 1398 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2261 2282
imp 2283 89
imp 2257 2284
imp 2285 89
imp 2286 917
all 2287
all 2288
imp 1354 1351
all 2290
all 2291
all 2292
= 8 51
imp 2294 89
all 2295
imp 2296 89
* 51 112
s 2298
= 733 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 51
= 127 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
= 923 534
imp 2313 89
all 2314
imp 2315 89
= 231 1172
imp 2317 89
all 2318
imp 2319 89
* 127 379
+ 2321 379
= 936 2322
imp 2320 2323
+ 1172 1
= 2325 51
imp 2326 89
all 2327
imp 2328 89
imp 2329 947
imp 2330 89
imp 2324 2331
imp 2332 89
= 231 527
imp 2334 89
all 2335
imp 2336 89
= 956 379
imp 2337 2338
= 1523 51
imp 2340 89
all 2341
imp 2342 89
imp 2343 964
imp 2344 89
imp 2339 2345
imp 2346 89
* 578 705
s 2348
= 169 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 17
= 794 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
* 1133 705
s 2363
= 1132 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 69
= 794 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2362 2377
imp 1114 2378
imp 2347 2379
imp 2333 2380
imp 2316 2381
all 2382
all 2383
all 2384
all 2385
all 2386
= 7 396
imp 2388 89
all 2389
imp 2390 89
* 1 396
+ 2392 5
= 527 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 917
all 2401
imp 279 2402
all 2403
imp 2387 2404
imp 2312 2405
imp 2297 2406
all 2407
all 2408
all 2409
all 2410
= 169 17
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
= 25 17
imp 2417 89
all 2418
imp 2419 89
= 1467 379
imp 1398 2032
imp 2422 89
imp 2423 89
imp 2421 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2420 2438
imp 2439 89
imp 2416 2440
imp 2441 89
imp 2442 917
all 2443
all 2444
= 18 112
imp 977 2446
imp 132 1204
imp 2448 89
imp 2447 2449
imp 2450 89
imp 977 387
imp 132 191
imp 2453 89
imp 2452 2454
imp 2455 89
imp 2456 104
imp 2451 2457
all 2458
all 2459
all 2460
all 2461
= 923 51
imp 2463 89
all 2464
imp 2465 89
* 379 534
+ 2467 534
= 231 2468
imp 2469 89
all 2470
imp 2471 89
* 127 527
+ 2473 527
= 936 2474
imp 2472 2475
+ 2468 1
= 2477 51
imp 2478 89
all 2479
imp 2480 89
imp 2481 947
imp 2482 89
imp 2476 2483
imp 2484 89
= 956 527
imp 1188 2486
imp 1195 964
imp 2488 89
imp 2487 2489
imp 2490 89
imp 2491 2379
imp 2485 2492
imp 2466 2493
all 2494
all 2495
all 2496
all 2497
all 2498
* 732 112
s 2500
= 7 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 5
= 127 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
imp 2514 917
imp 2499 2515
imp 2312 2516
all 2517
all 2518
all 2519
all 2520
imp 2521 89
imp 2411 2522
imp 2523 89
imp 2524 89
imp 1349 2525
imp 2526 89
imp 2527 89
imp 922 2528
imp 2529 89
imp 2530 89
imp 889 2531
imp 2532 89
hyp
mp 731 2534 2534
mp 889 2534 2534
mp 922 2534 2534
mp 1349 2534 2534
mp 2411 2534 2534
mp 2521 2539 2534
intro 2540
mp 2524 2538 2541
intro 2542
mp 2527 2537 2543
intro 2544
mp 2530 2536 2545
intro 2546
mp 2533 2535 2547
intro 2548
intro 2549
* 0 112
+ 2551 112
= 231 2552
imp 2553 89
all 2554
imp 2555 89
* 0 17
+ 2557 17
= 231 2558
imp 2556 2559
+ 2552 1
= 2561 51
imp 2562 89
all 2563
imp 2564 89
imp 2565 191
imp 2566 89
imp 2560 2567
imp 2568 89
imp 2569 89
all 2570
* 0 127
+ 2572 127
= 25 2573
imp 2574 89
all 2575
imp 2576 89
= 8 2552
imp 2577 2578
+ 2573 1
= 2580 17
imp 2581 89
all 2582
imp 2583 89
imp 2584 191
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
* 0 5
+ 2592 5
spec 1358 2593 2534
spec 2591 51 2594
= 5 51
imp 374 505
= 128 51
imp 2598 89
all 2599
imp 2600 89
imp 2601 191
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
all 2606
= 25 379
imp 2608 89
all 2609
imp 2610 89
imp 2611 375
+ 379 1
= 2613 17
imp 2614 89
all 2615
imp 2616 89
imp 2617 191
imp 2618 89
imp 2612 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
spec 1358 17 2534
spec 2624 51 2625
= 17 51
= 577 17
imp 2628 89
all 2629
imp 2630 89
imp 2631 191
= 25 127
imp 2633 89
all 2634
imp 2635 89
= 1467 534
imp 1015 2032
imp 2638 89
imp 2639 89
imp 2637 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2636 2654
imp 2655 89
imp 2632 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
spec 2255 5 2534
spec 2661 1 2662
= 112 51
= 127 1
= 55 51
= 1 5
= 680 112
imp 2668 89
all 2669
imp 2670 89
imp 2671 191
= 113 112
imp 2673 89
all 2674
imp 2675 89
= 978 527
imp 1492 1093
imp 2678 89
imp 2679 89
imp 2677 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2676 2694
imp 2695 89
imp 2672 2696
imp 2697 89
imp 2698 917
spec 2444 5 2534
spec 2699 1 2700
imp 438 1204
= 978 127
imp 1673 2062
imp 2704 89
imp 2705 89
imp 2703 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 121 2720
imp 2721 89
imp 2702 2722
imp 2723 89
= 231 379
imp 2725 89
all 2726
imp 2727 89
+ 51 5
= 2729 127
imp 2728 2730
= 2613 51
imp 2732 89
all 2733
imp 2734 89
imp 2735 1204
imp 2736 89
imp 2731 2737
imp 2738 89
= 956 127
imp 2728 2740
imp 2735 964
imp 2742 89
imp 2741 2743
imp 2744 89
= 936 379
imp 2337 2746
imp 2343 947
imp 2748 89
imp 2747 2749
imp 2750 89
imp 2337 2725
imp 2343 191
imp 2753 89
imp 2752 2754
imp 2755 89
= 112 1
imp 2756 2757
imp 2751 2758
= 2729 527
imp 1188 2760
imp 1195 1204
imp 2762 89
imp 2761 2763
imp 2764 89
imp 1188 2334
imp 1195 191
imp 2767 89
imp 2766 2768
imp 2769 89
imp 2770 104
imp 2765 2771
all 2772
= 113 705
imp 2774 89
all 2775
imp 2776 89
= 18 534
imp 2777 2778
+ 705 1
= 2780 112
imp 2781 89
all 2782
imp 2783 89
imp 2784 1204
imp 2785 89
imp 2779 2786
imp 2787 89
= 25 534
imp 2777 2789
imp 2784 191
imp 2791 89
imp 2790 2792
imp 2793 89
imp 2794 104
imp 2788 2795
all 2796
all 2797
spec 2461 127 2534
spec 2798 51 2799
spec 2773 17 2800
spec 2759 5 2801
= 936 1
imp 244 2803
imp 2297 947
imp 2805 89
imp 2804 2806
imp 2807 89
* 0 379
+ 2809 379
= 2810 1
+ 0 127
spec 3 127 2534
+ 1 379
= 2810 2814
spec 49 127 2534
refl 2573
law 2817
subst 2815 2572 0 2816 2818
subst 2811 2812 127 2813 2819
subst 2808 2573 127 2820 2534
mp 2745 2802 2821
mp 2739 2822 2534
subst 2724 17 5 2823 2534
mp 2442 2701 2824
refl 1
law 2826
subst 2667 1 51 2825 2827
spec 56 51 2534
subst 2666 51 1 2828 2829
+ 735 1
* 732 527
s 2832
= 2831 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 734
= 534 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
= 577 2833
imp 2847 89
all 2848
imp 2849 89
+ 2838 127
= 534 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
* 732 534
s 2859
= 923 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 379
= 705 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 7 2860
imp 2874 89
all 2875
imp 2876 89
+ 2865 5
= 705 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 2665
imp 2873 2886
* 732 705
s 2888
= 169 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 17
= 794 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
= 7 2889
imp 2903 89
all 2904
imp 2905 89
+ 2894 5
= 794 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 2914 104
imp 2902 2915
all 2916
* 298 794
s 2918
= 169 2919
imp 2920 89
all 2921
imp 2922 89
* 1 2919
+ 2924 17
= 987 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
= 7 2919
imp 2933 89
all 2934
imp 2935 89
+ 2924 5
= 987 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 104
imp 2932 2945
all 2946
all 2947
= 937 477
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 475 2953
imp 2954 89
= 937 632
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 631 2960
imp 2961 89
imp 2962 104
imp 2955 2963
all 2964
all 2965
all 2966
spec 645 527 2534
spec 2967 379 2968
spec 2948 51 2969
spec 2917 112 2970
spec 2887 55 2971
mp 2858 2972 2534
* 51 527
s 2974
= 733 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 51
= 534 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
= 231 2810
imp 2989 89
all 2990
imp 2991 89
= 956 2573
imp 2992 2993
+ 2810 1
= 2995 51
imp 2996 89
all 2997
imp 2998 89
imp 2999 964
imp 3000 89
imp 2994 3001
imp 3002 89
= 231 51
imp 3004 89
all 3005
imp 3006 89
* 0 527
+ 3008 527
= 231 3009
imp 3010 89
all 3011
imp 3012 89
= 936 2810
imp 3013 3014
+ 3009 1
= 3016 51
imp 3017 89
all 3018
imp 3019 89
imp 3020 947
imp 3021 89
imp 3015 3022
imp 3023 89
* 51 534
s 3025
= 733 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 51
= 705 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
= 2831 2860
imp 3040 89
all 3041
imp 3042 89
+ 2865 734
= 705 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3039 3051
imp 1114 3052
imp 2347 3053
imp 3024 3054
imp 3007 3055
* 0 534
+ 3057 534
= 231 3058
imp 3059 89
all 3060
imp 3061 89
= 1170 3009
imp 3062 3063
+ 3058 1
= 3065 51
imp 3066 89
all 3067
imp 3068 89
imp 3069 1180
imp 3070 89
imp 3064 3071
imp 3072 89
imp 1203 191
imp 1270 1090
imp 3075 89
imp 3076 89
imp 1246 3077
imp 3078 89
imp 3079 89
imp 1211 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 1209 3094
imp 3095 89
imp 3074 3096
imp 3097 89
* 51 705
s 3099
= 169 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 17
= 794 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
= 1132 2889
imp 3114 89
all 3115
imp 3116 89
+ 2894 69
= 794 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3113 3125
imp 3098 3126
imp 1199 3127
imp 3073 3128
imp 3007 3129
all 3130
* 0 705
+ 3132 705
= 231 3133
imp 3134 89
all 3135
imp 3136 89
+ 51 379
= 3138 3058
imp 3137 3139
+ 3133 1
= 3141 51
imp 3142 89
all 3143
imp 3144 89
= 379 0
imp 3145 3146
imp 3147 89
imp 3140 3148
imp 3149 89
= 231 705
imp 3151 89
all 3152
imp 3153 89
= 956 534
imp 3154 3155
= 2780 51
imp 3157 89
all 3158
imp 3159 89
imp 3160 964
imp 3161 89
imp 3156 3162
imp 3163 89
= 1159 112
imp 3165 89
all 3166
imp 3167 89
imp 3168 191
= 113 527
imp 3170 89
all 3171
imp 3172 89
= 978 794
= 923 1574
imp 3175 89
all 3176
imp 3177 89
+ 1579 379
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 1571 3187
imp 3188 89
imp 3189 89
imp 748 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 1093
imp 3199 89
imp 3200 89
imp 3174 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3173 3215
imp 3216 89
imp 3169 3217
imp 3218 89
* 51 794
s 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 17
= 987 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 732 794
s 3235
= 1132 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 69
= 987 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3234 3249
imp 3219 3250
imp 3164 3251
imp 3150 3252
imp 3007 3253
all 3254
all 3255
* 0 794
+ 3257 794
= 231 3258
imp 3259 89
all 3260
imp 3261 89
= 936 3133
imp 3262 3263
+ 3258 1
= 3265 51
imp 3266 89
all 3267
imp 3268 89
imp 3269 947
imp 3270 89
imp 3264 3271
imp 3272 89
= 231 794
imp 3274 89
all 3275
imp 3276 89
= 956 705
imp 3277 3278
+ 794 1
= 3280 51
imp 3281 89
all 3282
imp 3283 89
imp 3284 964
imp 3285 89
imp 3279 3286
imp 3287 89
* 51 987
s 3289
= 169 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 17
= 937 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
* 732 987
s 3304
= 1132 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 69
= 937 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
imp 3303 3318
imp 1114 3319
imp 3288 3320
imp 3273 3321
imp 3007 3322
all 3323
all 3324
all 3325
* 379 987
+ 3327 987
= 231 3328
imp 3329 89
all 3330
imp 3331 89
* 127 794
+ 3333 794
= 936 3334
imp 3332 3335
+ 3328 1
= 3337 51
imp 3338 89
all 3339
imp 3340 89
imp 3341 947
imp 3342 89
imp 3336 3343
imp 3344 89
= 231 987
imp 3346 89
all 3347
imp 3348 89
= 956 794
imp 3349 3350
+ 987 1
= 3352 51
imp 3353 89
all 3354
imp 3355 89
imp 3356 964
imp 3357 89
imp 3351 3358
imp 3359 89
* 578 937
s 3361
= 169 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 17
= 929 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
* 1133 937
s 3376
= 1132 3377
imp 3378 89
all 3379
imp 3380 89
* 1 3377
+ 3382 69
= 929 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3381 3388
imp 3389 89
imp 3375 3390
imp 1114 3391
imp 3360 3392
imp 3345 3393
imp 2466 3394
all 3395
all 3396
all 3397
all 3398
spec 3399 0 2534
spec 3326 17 3400
spec 3256 5 3401
spec 3131 51 3402
spec 3056 1 3403
spec 92 51 2534
mp 3007 3404 3405
mp 3003 3406 2534
mp 2739 3407 2534
mp 2053 3408 2534
mp 2988 3409 2534
mp 2846 2973 3410
subst 2665 55 51 2830 3411
mp 2664 2534 3412
intro 3413
gen 3414
mp 2253 2663 3415
intro 3416
dne 3417
mp 2627 2534 3418
intro 3419
gen 3420
mp 2607 2626 3421
intro 3422
dne 3423
mp 2596 2534 3424
intro 3425
gen 3426
mp 2571 2595 3427
intro 3428
dne 3429
intro 3430
intro 3431
intro 3432
gen 3433
gen 3434
gen 3435
gen 3436
mp 2521 2550 3437
intro 3438
imp 132 89
= 18 25
+ 1 112
= 3442 13
= 112 5
imp 3443 3444
all 3445
spec 46 5 2534
spec 3446 1 3447
spec 44 17 3448
+ 112 17
= 3450 1
= 1 135
mp 2452 2534 2534
intro 3453
intro 3454
mp 2455 2534 3455
intro 3456
dne 3457
= 2613 5
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
= 8 379
imp 3464 89
all 3465
imp 3466 89
imp 3463 3467
spec 206 112 2534
spec 3468 17 3469
mp 3440 3470 2534
mp 977 3458 3471
refl 25
law 3473
subst 3452 25 112 3472 3474
mp 2447 2534 2534
intro 3476
intro 3477
mp 2450 2534 3478
intro 3479
dne 3480
mp 977 3481 3471
subst 3451 112 25 3475 3482
mp 3441 3449 3483
mp 104 2534 3484
intro 3485
= 17 1
mp 2453 2534 2534
intro 3488
intro 3489
mp 2455 2534 3490
intro 3491
dne 3492
mp 132 3493 2534
subst 2667 1 0 3494 2827
mp 2448 2534 2534
intro 3496
intro 3497
mp 2450 2534 3498
intro 3499
dne 3500
mp 132 3501 2534
subst 3487 0 1 3495 3502
mp 104 2534 3503
intro 3504
mp 3440 3486 3505
intro 3506
dne 3507
intro 3508
intro 3509
gen 3510
gen 3511
gen 3512
gen 3513
mp 2462 3439 3514
intro 3515
imp 2415 1646
imp 1516 1703
imp 3518 89
imp 3519 89
imp 1398 3520
imp 3521 89
imp 3522 89
imp 2421 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 2420 3537
imp 3538 89
imp 3517 3539
imp 3540 89
imp 2671 1204
imp 1492 2062
imp 3543 89
imp 3544 89
imp 2677 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 2676 3559
imp 3560 89
imp 3542 3561
imp 3562 89
imp 2698 104
imp 3563 3564
= 577 127
imp 3566 89
all 3567
imp 3568 89
imp 3569 1204
= 128 127
imp 3571 89
all 3572
imp 3573 89
= 1210 534
imp 1015 1279
imp 3576 89
imp 3577 89
imp 3575 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3574 3592
imp 3593 89
imp 3570 3594
imp 3595 89
imp 3569 191
imp 1015 3077
imp 3598 89
imp 3599 89
imp 3575 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3574 3614
imp 3615 89
imp 3597 3616
imp 3617 89
imp 3618 104
imp 3596 3619
all 3620
= 923 112
imp 3622 89
all 3623
imp 3624 89
imp 3625 1204
= 113 379
imp 3627 89
all 3628
imp 3629 89
= 978 705
imp 1246 2062
imp 3632 89
imp 3633 89
imp 3631 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3630 3648
imp 3649 89
imp 3626 3650
imp 3651 89
imp 3625 191
imp 1246 1093
imp 3654 89
imp 3655 89
imp 3631 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3630 3670
imp 3671 89
imp 3653 3672
imp 3673 89
imp 3674 104
imp 3652 3675
all 3676
all 3677
spec 2088 5 2534
spec 3678 5 3679
spec 3621 1 3680
spec 3565 51 3681
mp 2442 3682 2534
spec 2115 5 2534
mp 3541 3683 3684
intro 3685
gen 3686
gen 3687
mp 2445 3516 3688
intro 3689
* 756 379
s 3691
= 7 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 5
= 527 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 917
all 3706
imp 438 3707
imp 2403 3708
all 3709
* 51 127
s 3711
= 7 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 5
= 379 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 917
all 3726
imp 2261 3727
ind 2403
= 733 3712
imp 3730 89
all 3731
imp 3732 89
+ 3717 51
= 379 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
* 51 379
s 3742
= 169 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 17
= 527 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
= 7 3743
imp 3757 89
all 3758
imp 3759 89
+ 3748 5
= 527 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 104
imp 3756 3769
= 169 2975
imp 3771 89
all 3772
imp 3773 89
+ 2980 17
= 534 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
= 7 2975
imp 3783 89
all 3784
imp 3785 89
+ 2980 5
= 534 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 104
imp 3782 3795
all 3796
* 298 534
s 3798
= 169 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 17
= 705 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
= 7 3799
imp 3813 89
all 3814
imp 3815 89
+ 3804 5
= 705 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 104
imp 3812 3825
all 3826
all 3827
= 794 477
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 475 3833
imp 3834 89
= 794 632
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 631 3840
imp 3841 89
imp 3842 104
imp 3835 3843
all 3844
all 3845
all 3846
spec 645 127 2534
spec 3847 112 3848
spec 3828 0 3849
spec 3797 1 3850
spec 3770 51 3851
mp 3725 3852 2534
mp 3741 3853 2534
intro 3854
gen 3855
intro 3856
mp 3728 3729 3857
* 298 527
s 3859
= 7 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 5
= 534 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
all 3874
imp 714 89
all 3876
imp 3877 89
= 794 333
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 322 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
all 3888
spec 350 379 2534
spec 3889 127 3890
spec 3878 5 3891
= 231 2322
imp 3893 89
all 3894
imp 3895 89
* 112 127
+ 3897 127
= 231 3898
imp 3896 3899
+ 2322 1
= 3901 51
imp 3902 89
all 3903
imp 3904 89
imp 3905 191
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
all 3910
= 25 1172
imp 3912 89
all 3913
imp 3914 89
= 8 2322
imp 3915 3916
= 2325 17
imp 3918 89
all 3919
imp 3920 89
imp 3921 191
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
* 17 112
+ 3929 112
spec 1358 3930 2534
spec 3928 51 3931
imp 2756 89
all 3933
imp 2789 89
all 3935
imp 3936 89
= 8 527
imp 3937 3938
= 1191 17
imp 3940 89
all 3941
imp 3942 89
imp 3943 191
imp 3944 89
imp 3939 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
spec 1358 127 2534
spec 3950 51 3951
= 127 51
= 379 1
= 64 51
= 1 127
= 577 1302
imp 3957 89
all 3958
imp 3959 89
+ 1307 127
= 987 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
* 1406 987
s 3969
= 7 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 5
= 937 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 917
= 1523 705
imp 3985 89
all 3986
imp 3987 89
= 1523 844
imp 3989 89
all 3990
imp 3991 89
= 1191 1406
imp 3993 89
all 3994
imp 3995 89
= 1517 5
imp 3997 89
all 3998
imp 3999 89
= 1191 5
imp 4001 89
all 4002
imp 4003 89
imp 4000 4004
imp 3996 4005
= 2780 17
imp 4007 89
all 4008
imp 4009 89
= 2780 5
imp 4011 89
all 4012
imp 4013 89
imp 108 4014
imp 4010 4015
all 4016
spec 125 379 2534
spec 4017 578 4018
spec 4006 534 4019
spec 102 379 2534
mp 3992 4020 4021
mp 1163 4022 2534
mp 3988 2534 4023
spec 3984 112 4024
mp 3968 4025 2534
refl 112
law 4027
subst 3956 112 51 4026 4028
= 680 0
imp 4030 89
all 4031
imp 4032 89
imp 4033 191
= 2 112
imp 4035 89
all 4036
imp 4037 89
= 1648 527
imp 1492 2265
imp 4040 89
imp 4041 89
imp 4039 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4038 4056
imp 4057 89
imp 4034 4058
imp 4059 89
= 577 0
imp 4061 89
all 4062
imp 4063 89
imp 4064 191
= 2 127
imp 4066 89
all 4067
imp 4068 89
= 1648 534
imp 1015 2265
imp 4071 89
imp 4072 89
imp 4070 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4069 4087
imp 4088 89
imp 4065 4089
imp 4090 89
imp 4091 917
spec 2288 17 2534
spec 4092 1 4093
= 577 5
imp 4095 89
all 4096
imp 4097 89
imp 4098 1204
= 1362 534
imp 1433 1276
imp 4101 89
imp 4102 89
imp 1015 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 378 4120
imp 4121 89
imp 4099 4122
imp 4123 89
imp 3154 1185
imp 3160 191
imp 4126 89
imp 4125 4127
imp 4128 89
imp 4129 4126
= 25 794
imp 4131 89
all 4132
imp 4133 89
= 8 705
imp 4134 4135
= 3280 17
imp 4137 89
all 4138
imp 4139 89
imp 4140 191
imp 4141 89
imp 4136 4142
imp 4143 89
imp 4144 4141
all 4145
spec 2292 527 2534
spec 4146 51 4147
spec 4130 5 4148
mp 2765 4149 2534
mp 1195 4150 2534
subst 4124 5 0 4151 2534
mp 4060 4094 4152
subst 2667 1 51 4153 2827
subst 2666 51 1 4154 2829
subst 3955 51 112 4029 4155
* 127 5
s 4157
+ 4158 1
= 4159 1318
imp 4160 89
all 4161
imp 4162 89
+ 1323 4157
= 987 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
= 923 1318
imp 4172 89
all 4173
imp 4174 89
+ 1323 379
= 987 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
s 1406
* 4184 987
s 4185
= 1159 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 527
= 937 4192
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
= 937 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4211 3954
imp 4199 4212
s 1371
* 4214 937
s 4215
= 169 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 17
= 929 4222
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
= 929 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
imp 4241 104
imp 4229 4242
all 4243
* 298 929
s 4245
= 169 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 17
= 924 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
= 7 4246
imp 4260 89
all 4261
imp 4262 89
+ 4251 5
= 924 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4263 4269
imp 4270 89
imp 4271 104
imp 4259 4272
all 4273
all 4274
= 1115 477
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 475 4280
imp 4281 89
= 1115 632
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 631 4287
imp 4288 89
imp 4289 104
imp 4282 4290
all 4291
all 4292
all 4293
spec 645 794 2534
spec 4294 705 4295
spec 4275 578 4296
spec 4244 127 4297
spec 4213 253 4298
mp 4183 4299 2534
= 956 1172
imp 1169 4301
imp 1179 964
imp 4303 89
imp 4302 4304
imp 4305 89
= 1517 794
imp 4307 89
all 4308
imp 4309 89
* 534 705
+ 4311 705
= 231 4312
imp 4313 89
all 4314
imp 4315 89
= 936 1165
imp 4316 4317
+ 4312 1
= 4319 51
imp 4320 89
all 4321
imp 4322 89
imp 4323 947
imp 4324 89
imp 4318 4325
imp 4326 89
= 923 3970
imp 4328 89
all 4329
imp 4330 89
+ 3975 379
= 937 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
* 379 5
s 4340
+ 4341 1
= 4342 4186
imp 4343 89
all 4344
imp 4345 89
+ 4191 4340
= 937 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4339 4354
imp 1114 4355
imp 3164 4356
imp 4327 4357
imp 4310 4358
+ 1371 1
= 4360 987
imp 4361 89
all 4362
imp 4363 89
* 705 794
+ 4365 794
= 231 4366
imp 4367 89
all 4368
imp 4369 89
= 1170 4312
imp 4370 4371
+ 4366 1
= 4373 51
imp 4374 89
all 4375
imp 4376 89
imp 4377 1180
imp 4378 89
imp 4372 4379
imp 4380 89
= 936 705
imp 3277 4382
imp 3284 947
imp 4384 89
imp 4383 4385
imp 4386 89
* 1371 937
s 4388
= 169 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 17
= 929 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
= 1132 4216
imp 4403 89
all 4404
imp 4405 89
+ 4221 69
= 929 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4402 4414
imp 3098 4415
imp 4387 4416
imp 4381 4417
imp 4364 4418
all 4419
+ 1023 1
= 4421 937
imp 4422 89
all 4423
imp 4424 89
* 794 987
+ 4426 987
= 231 4427
imp 4428 89
all 4429
imp 4430 89
= 3138 4366
imp 4431 4432
+ 4427 1
= 4434 51
imp 4435 89
all 4436
imp 4437 89
imp 4438 3146
imp 4439 89
imp 4433 4440
imp 4441 89
* 1023 929
s 4443
= 169 4444
imp 4445 89
all 4446
imp 4447 89
* 1 4444
+ 4449 17
= 924 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4448 4455
imp 4456 89
* 2135 929
s 4458
= 1132 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 69
= 924 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4457 4472
imp 3219 4473
imp 3360 4474
imp 4442 4475
imp 4425 4476
all 4477
all 4478
+ 988 1
= 4480 929
imp 4481 89
all 4482
imp 4483 89
* 987 937
+ 4485 937
= 231 4486
imp 4487 89
all 4488
imp 4489 89
= 936 4427
imp 4490 4491
+ 4486 1
= 4493 51
imp 4494 89
all 4495
imp 4496 89
imp 4497 947
imp 4498 89
imp 4492 4499
imp 4500 89
= 231 937
imp 4502 89
all 4503
imp 4504 89
= 956 987
imp 4505 4506
+ 937 1
= 4508 51
imp 4509 89
all 4510
imp 4511 89
imp 4512 964
imp 4513 89
imp 4507 4514
imp 4515 89
* 988 924
s 4517
= 169 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 17
= 1115 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
* 1889 924
s 4532
= 1132 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 69
= 1115 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4531 4546
imp 1114 4547
imp 4516 4548
imp 4501 4549
imp 4484 4550
all 4551
all 4552
all 4553
spec 1157 379 2534
spec 4554 17 4555
spec 4479 5 4556
spec 4420 112 4557
spec 4359 1 4558
mp 1163 4559 2534
mp 4306 4560 2534
mp 2765 4561 2534
mp 2053 4562 2534
mp 3968 4563 2534
mp 4171 4300 4564
subst 3954 253 51 4156 4565
mp 3953 2534 4566
intro 4567
gen 4568
mp 2253 2663 4569
intro 4570
dne 4571
mp 2664 2534 4572
intro 4573
gen 4574
mp 3934 3952 4575
intro 4576
dne 4577
mp 2627 2534 4578
intro 4579
gen 4580
mp 3911 3932 4581
intro 4582
dne 4583
mp 2596 2534 4584
intro 4585
gen 4586
mp 3875 3892 4587
intro 4588
dne 4589
intro 4590
gen 4591
intro 4592
intro 4593
gen 4594
mp 3710 3858 4595
intro 4596
intro 4597
intro 4598
gen 4599
gen 4600
gen 4601
gen 4602
mp 2411 3690 4603
intro 4604
mp 1351 2534 2534
intro 4606
intro 4607
mp 1353 2534 4608
intro 4609
dne 4610
mp 117 4611 2534
intro 4612
intro 4613
gen 4614
gen 4615
gen 4616
mp 2293 4605 4617
intro 4618
imp 752 1646
imp 1398 1706
imp 4621 89
imp 4622 89
imp 2262 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 2261 4637
imp 4638 89
imp 4620 4639
imp 4640 89
imp 4033 1204
imp 1697 1276
imp 4643 89
imp 4644 89
imp 1492 4645
imp 4646 89
imp 4647 89
imp 4039 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4038 4662
imp 4663 89
imp 4642 4664
imp 4665 89
imp 4060 104
imp 4666 4667
imp 4064 1204
imp 1015 4645
imp 4670 89
imp 4671 89
imp 4070 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4069 4686
imp 4687 89
imp 4669 4688
imp 4689 89
imp 4091 104
imp 4690 4691
all 4692
spec 3678 0 3679
spec 4693 1 4694
spec 4668 51 4695
mp 2286 4696 2534
spec 1727 5 2534
mp 4641 4697 4698
intro 4699
gen 4700
gen 4701
mp 2289 4619 4702
intro 4703
s 298
+ 4705 1
= 4706 17
imp 4707 89
all 4708
imp 4709 89
imp 4710 191
= 25 298
imp 4712 89
all 4713
imp 4714 89
= 1467 844
= 923 2137
imp 4717 89
all 4718
imp 4719 89
+ 2142 379
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 4728 89
imp 2134 4729
imp 4730 89
imp 4731 89
imp 748 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 2032
imp 4741 89
imp 4742 89
imp 4716 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4715 4757
imp 4758 89
imp 4711 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
all 4764
imp 2255 4765
all 4766
imp 240 191
= 25 0
imp 4769 89
all 4770
imp 4771 89
= 1467 0
= 923 735
imp 4774 89
all 4775
imp 4776 89
+ 740 379
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 4785 89
imp 775 4786
imp 4787 89
imp 4788 89
imp 748 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 2032
imp 4798 89
imp 4799 89
imp 4773 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4772 4814
imp 4815 89
imp 4768 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
all 4821
ind 2255
imp 244 1360
imp 216 89
all 4825
imp 4826 89
= 1362 0
imp 4797 1442
imp 4829 89
imp 4830 89
imp 4828 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4827 4845
imp 4846 89
imp 4824 4847
imp 4848 89
spec 4819 0 2534
imp 244 4849
spec 1465 0 2534
spec 4851 1 4852
= 0 1
imp 4854 89
imp 4855 244
imp 97 4856
spec 210 0 2534
spec 4857 1 4858
spec 97 1 2534
mp 97 4859 4860
refl 0
law 4862
subst 191 0 1 2534 4863
mp 191 2534 4864
intro 4865
mp 4855 4861 4866
mp 244 4853 4867
mp 4849 4850 4868
intro 4869
mp 4821 2534 4870
intro 4871
imp 244 1646
imp 4797 2094
imp 4874 89
imp 4875 89
imp 4828 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4827 4890
imp 4891 89
imp 4873 4892
imp 4893 89
spec 4819 51 2534
subst 2667 1 0 2534 2827
spec 1727 0 2534
subst 4894 0 1 4896 4897
mp 4894 4895 4898
intro 4899
mp 4821 2534 4900
intro 4901
mp 192 4872 4902
intro 4903
dne 4904
gen 4905
mp 4822 4823 4906
spec 198 1 2534
mp 192 4908 2534
= 2187 112
imp 4910 89
all 4911
imp 4912 89
imp 4913 191
= 113 576
imp 4915 89
all 4916
imp 4917 89
= 978 1406
imp 2221 1093
imp 4920 89
imp 4921 89
imp 4919 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4918 4936
imp 4937 89
imp 4914 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 923 17
imp 4944 89
all 4945
imp 4946 89
imp 4947 191
= 1467 705
imp 1246 2032
imp 4950 89
imp 4951 89
imp 4949 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 2611 4966
imp 4967 89
imp 4948 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
spec 4973 1 2534
= 1941 127
imp 4975 89
all 4976
imp 4977 89
imp 4978 191
= 128 578
imp 4980 89
all 4981
imp 4982 89
= 1210 1371
imp 1982 3077
imp 4985 89
imp 4986 89
imp 4984 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 4983 5001
imp 5002 89
imp 4979 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 923 298
imp 5009 89
all 5010
imp 5011 89
imp 5012 191
= 680 379
imp 5014 89
all 5015
imp 5016 89
= 2126 705
imp 1246 2165
imp 5019 89
imp 5020 89
imp 5018 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5017 5035
imp 5036 89
imp 5013 5037
imp 5038 89
imp 5039 89
all 5040
= 1159 17
imp 5042 89
all 5043
imp 5044 89
imp 5045 191
= 25 527
imp 5047 89
all 5048
imp 5049 89
= 1467 794
imp 3198 2032
imp 5052 89
imp 5053 89
imp 5051 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5050 5068
imp 5069 89
imp 5046 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
spec 5075 6 2534
+ 1316 1
= 5077 379
imp 5078 89
all 5079
imp 5080 89
imp 5081 191
= 2613 844
imp 5083 89
all 5084
imp 5085 89
+ 705 112
= 5087 1023
s 1115
= 169 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 772
all 5094
all 5095
s 1572
* 5097 5
s 5098
= 923 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 379
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5112 89
imp 5096 5113
imp 5114 89
imp 5115 89
imp 748 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
= 577 1221
imp 5125 89
all 5126
imp 5127 89
+ 1226 127
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 1218 5137
imp 5138 89
imp 5139 89
imp 748 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 1090
imp 5149 89
imp 5150 89
imp 5124 5151
imp 5152 89
imp 5153 89
imp 5088 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5086 5168
imp 5169 89
imp 5082 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 4978 216
imp 1270 1989
imp 5177 89
imp 5178 89
imp 1982 5179
imp 5180 89
imp 5181 89
imp 4984 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 4983 5196
imp 5197 89
imp 5176 5198
imp 5199 89
spec 5173 8 2534
= 5077 5
imp 5202 89
all 5203
imp 5204 89
= 18 0
imp 5205 5206
= 8 844
imp 5208 89
all 5209
imp 5210 89
= 1362 1023
+ 527 379
* 59 5213
= 5214 17
imp 5215 89
imp 1084 5216
imp 5217 89
imp 5218 89
imp 1433 5219
imp 5220 89
imp 5221 89
imp 5124 5222
imp 5223 89
imp 5224 89
imp 5212 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5211 5239
imp 5240 89
imp 5207 5241
imp 5242 89
subst 3956 112 168 2534 4028
= 1159 127
imp 5245 89
all 5246
imp 5247 89
imp 5248 964
= 128 527
imp 5250 89
all 5251
imp 5252 89
= 1210 794
* 59 527
= 5255 17
imp 5256 89
imp 1084 5257
imp 5258 89
imp 5259 89
imp 1270 5260
imp 5261 89
imp 5262 89
imp 3198 5263
imp 5264 89
imp 5265 89
imp 5254 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5253 5280
imp 5281 89
imp 5249 5282
imp 5283 89
= 1159 576
imp 5285 89
all 5286
imp 5287 89
imp 5288 191
= 577 527
imp 5290 89
all 5291
imp 5292 89
= 1880 794
imp 3198 1919
imp 5295 89
imp 5296 89
imp 5294 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5293 5311
imp 5312 89
imp 5289 5313
imp 5314 89
= 5077 576
imp 5316 89
all 5317
imp 5318 89
imp 5319 4769
= 577 844
imp 5321 89
all 5322
imp 5323 89
= 1880 1023
+ 527 127
* 59 5326
= 5327 17
imp 5328 89
imp 1084 5329
imp 5330 89
imp 5331 89
imp 1916 5332
imp 5333 89
imp 5334 89
imp 5124 5335
imp 5336 89
imp 5337 89
imp 5325 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5324 5352
imp 5353 89
imp 5320 5354
imp 5355 89
imp 5315 5356
imp 5284 5357
= 1517 379
imp 5359 89
all 5360
imp 5361 89
imp 5362 1204
= 2613 534
imp 5364 89
all 5365
imp 5366 89
= 5087 987
imp 5148 1276
imp 5369 89
imp 5370 89
imp 1564 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5367 5388
imp 5389 89
imp 5363 5390
imp 5391 89
= 1517 578
imp 5393 89
all 5394
imp 5395 89
imp 5396 191
+ 1371 112
= 5398 987
= 577 1957
imp 5400 89
all 5401
imp 5402 89
+ 1962 127
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5403 5409
imp 5410 89
imp 5411 89
imp 1954 5412
imp 5413 89
imp 5414 89
imp 748 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 1090
imp 5424 89
imp 5425 89
imp 1564 5426
imp 5427 89
imp 5428 89
imp 5399 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 2316 5443
imp 5444 89
imp 5397 5445
imp 5446 89
+ 4184 1
= 5448 578
imp 5449 89
all 5450
imp 5451 89
imp 5452 216
= 923 1406
imp 5454 89
all 5455
imp 5456 89
= 5398 988
s 1122
= 169 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 772
all 5464
all 5465
s 1537
* 5467 5
s 5468
= 923 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 379
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 89
imp 5466 5483
imp 5484 89
imp 5485 89
imp 748 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5423 1989
imp 5495 89
imp 5496 89
imp 5494 5497
imp 5498 89
imp 5499 89
imp 5458 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5457 5514
imp 5515 89
imp 5453 5516
imp 5517 89
imp 5447 5518
imp 5392 5519
all 5520
= 4360 112
imp 5522 89
all 5523
imp 5524 89
imp 5525 1204
= 978 937
v n16
= 169 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 772
all 5533
all 5534
* 5089 5
s 5536
= 923 5537
imp 5538 89
all 5539
imp 5540 89
* 1 5537
+ 5542 379
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
imp 5550 89
imp 5535 5551
imp 5552 89
imp 5553 89
imp 748 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 2062
imp 5563 89
imp 5564 89
imp 5527 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 2777 5579
imp 5580 89
imp 5526 5581
imp 5582 89
= 4360 298
imp 5584 89
all 5585
imp 5586 89
imp 5587 191
= 680 705
imp 5589 89
all 5590
imp 5591 89
= 2126 937
imp 5562 2165
imp 5594 89
imp 5595 89
imp 5593 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5592 5610
imp 5611 89
imp 5588 5612
imp 5613 89
+ 4214 1
= 5615 298
imp 5616 89
all 5617
imp 5618 89
imp 5619 216
= 680 1371
imp 5621 89
all 5622
imp 5623 89
= 2126 1219
s 5528
= 169 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 772
all 5631
all 5632
s 5089
* 5634 5
s 5635
= 923 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 379
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5633 5650
imp 5651 89
imp 5652 89
imp 748 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 2224
imp 5662 89
imp 5663 89
imp 5625 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5624 5678
imp 5679 89
imp 5620 5680
imp 5681 89
imp 5614 5682
imp 5583 5683
all 5684
all 5685
spec 2250 127 2534
spec 5686 17 5687
spec 5521 5 5688
spec 5358 1 5689
mp 3652 5690 2534
mp 5039 5691 2534
subst 5243 168 112 5244 5692
mp 5200 5201 5693
intro 5694
mp 5175 2534 5695
intro 5696
gen 5697
mp 5041 5076 5698
intro 5699
dne 5700
mp 5008 2534 5701
intro 5702
gen 5703
mp 2660 4974 5704
intro 5705
dne 5706
mp 4943 2534 5707
intro 5708
gen 5709
mp 196 4909 5710
intro 5711
dne 5712
mp 4764 2534 5713
intro 5714
+ 756 1
= 5716 5
imp 5717 89
all 5718
imp 5719 89
imp 5720 1646
= 8 168
imp 5722 89
all 5723
imp 5724 89
= 1362 578
= 169 988
imp 5727 89
all 5728
imp 5729 89
imp 5730 772
all 5731
all 5732
* 4214 5
s 5734
= 923 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 379
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5748 89
imp 5733 5749
imp 5750 89
imp 5751 89
imp 748 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 2094
imp 5761 89
imp 5762 89
imp 5726 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5725 5777
imp 5778 89
imp 5721 5779
imp 5780 89
spec 4762 51 2534
= 4706 5
imp 5783 89
all 5784
imp 5785 89
imp 5786 1646
= 8 298
imp 5788 89
all 5789
imp 5790 89
= 1362 844
imp 4740 2094
imp 5793 89
imp 5794 89
imp 5792 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5791 5809
imp 5810 89
imp 5787 5811
imp 5812 89
spec 1727 6 2534
subst 5813 0 1 4896 5814
mp 5781 5782 5815
intro 5816
mp 4764 2534 5817
intro 5818
mp 192 5715 5819
intro 5820
dne 5821
gen 5822
intro 5823
gen 5824
mp 4767 4907 5825
mp 2256 4704 5826
intro 5827
imp 972 89
= 112 17
imp 5830 89
= 17 112
imp 5832 89
imp 2757 89
imp 5834 4098
imp 650 5835
spec 210 17 2534
spec 5836 112 5837
= 923 5
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5843 3467
spec 1731 112 2534
spec 5844 17 5845
mp 5829 5846 2534
mp 977 5838 5847
= 1 112
refl 17
law 5850
subst 5849 17 112 2534 5851
mp 5830 2534 5852
intro 5853
mp 5833 5848 5854
imp 1945 5206
imp 1916 5219
imp 5857 89
imp 5858 89
imp 1982 5859
imp 5860 89
imp 5861 89
imp 1947 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 582 5876
imp 5877 89
imp 5856 5878
imp 5879 89
imp 1874 1204
imp 1916 1276
imp 5882 89
imp 5883 89
imp 1246 5884
imp 5885 89
imp 5886 89
imp 1881 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 1879 5901
imp 5902 89
imp 5881 5903
imp 5904 89
imp 1203 964
imp 1246 5263
imp 5907 89
imp 5908 89
imp 1211 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 1209 5923
imp 5924 89
imp 5906 5925
imp 5926 89
+ 576 5
= 5928 379
= 1159 379
imp 5930 89
all 5931
imp 5932 89
imp 5933 947
= 2613 527
imp 5935 89
all 5936
imp 5937 89
= 5087 794
* 59 534
= 5940 17
imp 5941 89
imp 1084 5942
imp 5943 89
imp 5944 89
imp 5148 5945
imp 5946 89
imp 5947 89
imp 3198 5948
imp 5949 89
imp 5950 89
imp 5939 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5938 5965
imp 5966 89
imp 5934 5967
imp 5968 89
= 1159 578
imp 5970 89
all 5971
imp 5972 89
imp 5973 191
= 923 527
imp 5975 89
all 5976
imp 5977 89
= 5398 794
imp 3198 5426
imp 5980 89
imp 5981 89
imp 5979 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5978 5996
imp 5997 89
imp 5974 5998
imp 5999 89
= 5077 578
imp 6001 89
all 6002
imp 6003 89
= 113 0
imp 6004 6005
= 923 844
imp 6007 89
all 6008
imp 6009 89
= 5398 1023
+ 534 127
* 59 6012
= 6013 17
imp 6014 89
imp 1084 6015
imp 6016 89
imp 6017 89
imp 5423 6018
imp 6019 89
imp 6020 89
imp 5124 6021
imp 6022 89
imp 6023 89
imp 6011 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6010 6038
imp 6039 89
imp 6006 6040
imp 6041 89
imp 6000 6042
imp 5969 6043
imp 5929 6044
+ 578 17
= 6046 527
imp 1521 1204
imp 1599 1276
imp 6049 89
imp 6050 89
imp 1564 6051
imp 6052 89
imp 6053 89
imp 1529 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 1527 6068
imp 6069 89
imp 6048 6070
imp 6071 89
= 1517 844
imp 6073 89
all 6074
imp 6075 89
imp 6076 191
= 1159 534
imp 6078 89
all 6079
imp 6080 89
+ 1023 112
= 6082 987
= 577 5099
imp 6084 89
all 6085
imp 6086 89
+ 5104 127
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
imp 6095 89
imp 5096 6096
imp 6097 89
imp 6098 89
imp 748 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 1090
imp 6108 89
imp 6109 89
imp 1564 6110
imp 6111 89
imp 6112 89
imp 6083 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6081 6127
imp 6128 89
imp 6077 6129
imp 6130 89
= 5448 844
imp 6132 89
all 6133
imp 6134 89
imp 6135 216
= 1159 1406
imp 6137 89
all 6138
imp 6139 89
= 6082 988
imp 6107 1989
imp 6142 89
imp 6143 89
imp 5494 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6140 6161
imp 6162 89
imp 6136 6163
imp 6164 89
imp 6131 6165
imp 6072 6166
imp 6047 6167
all 6168
+ 844 17
= 6170 534
= 4360 534
imp 6172 89
all 6173
imp 6174 89
imp 6175 1204
= 1191 705
imp 6177 89
all 6178
imp 6179 89
+ 987 112
= 6181 937
= 577 1539
imp 6183 89
all 6184
imp 6185 89
+ 1544 127
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 1536 6195
imp 6196 89
imp 6197 89
imp 748 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 1276
imp 6207 89
imp 6208 89
imp 5562 6209
imp 6210 89
imp 6211 89
imp 6182 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6180 6226
imp 6227 89
imp 6176 6228
imp 6229 89
= 4360 1406
imp 6231 89
all 6232
imp 6233 89
imp 6234 191
= 1517 705
imp 6236 89
all 6237
imp 6238 89
+ 988 112
= 6240 937
= 577 5469
imp 6242 89
all 6243
imp 6244 89
+ 5474 127
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 5466 6254
imp 6255 89
imp 6256 89
imp 748 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 1090
imp 6266 89
imp 6267 89
imp 5562 6268
imp 6269 89
imp 6270 89
imp 6241 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6239 6285
imp 6286 89
imp 6235 6287
imp 6288 89
= 5615 1406
imp 6290 89
all 6291
imp 6292 89
imp 6293 216
= 1517 1371
imp 6295 89
all 6296
imp 6297 89
= 6240 1219
imp 6265 1989
imp 6300 89
imp 6301 89
imp 5661 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6298 6319
imp 6320 89
imp 6294 6321
imp 6322 89
imp 6289 6323
imp 6230 6324
imp 6171 6325
all 6326
all 6327
= 1869 705
= 4421 127
imp 6330 89
all 6331
imp 6332 89
imp 6333 1204
= 128 794
imp 6335 89
all 6336
imp 6337 89
= 1210 929
v n17
= 169 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 772
all 6345
all 6346
* 5459 5
s 6348
= 923 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 379
= 17 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
imp 6362 89
imp 6347 6363
imp 6364 89
imp 6365 89
imp 748 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 1279
imp 6375 89
imp 6376 89
imp 6339 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6338 6391
imp 6392 89
imp 6334 6393
imp 6394 89
= 4421 576
imp 6396 89
all 6397
imp 6398 89
imp 6399 191
= 577 794
imp 6401 89
all 6402
imp 6403 89
= 1880 929
imp 6374 1919
imp 6406 89
imp 6407 89
imp 6405 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6404 6422
imp 6423 89
imp 6400 6424
imp 6425 89
+ 2135 1
= 6427 576
imp 6428 89
all 6429
imp 6430 89
imp 6431 216
= 577 1023
imp 6433 89
all 6434
imp 6435 89
= 1880 1572
s 6340
= 169 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 772
all 6443
all 6444
s 5459
* 6446 5
s 6447
= 923 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 379
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
imp 6461 89
imp 6445 6462
imp 6463 89
imp 6464 89
imp 748 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 1992
imp 6474 89
imp 6475 89
imp 6437 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6436 6490
imp 6491 89
imp 6432 6492
imp 6493 89
imp 6426 6494
imp 6395 6495
imp 6329 6496
all 6497
all 6498
all 6499
spec 2020 127 2534
spec 6500 112 6501
spec 6328 1 6502
spec 6169 17 6503
spec 6045 5 6504
mp 2122 6505 2534
mp 5927 6506 2534
mp 5905 6507 2534
mp 5880 2534 6508
intro 6509
gen 6510
mp 2124 5855 6511
intro 6512
dne 6513
mp 2245 2534 6514
intro 6515
imp 1945 191
imp 1982 1919
imp 6518 89
imp 6519 89
imp 1947 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 582 6534
imp 6535 89
imp 6517 6536
imp 6537 89
= 1 18
= 13 51
= 1 17
imp 2671 1646
imp 1050 1703
imp 6543 89
imp 6544 89
imp 1492 6545
imp 6546 89
imp 6547 89
imp 2677 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 2676 6562
imp 6563 89
imp 6542 6564
imp 6565 89
imp 3569 964
imp 1015 5263
imp 6568 89
imp 6569 89
imp 3575 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 3574 6584
imp 6585 89
imp 6567 6586
imp 6587 89
imp 3618 3487
imp 6588 6589
= 923 379
imp 6591 89
all 6592
imp 6593 89
imp 6594 1204
= 2613 379
imp 6596 89
all 6597
imp 6598 89
= 5087 705
imp 1246 5371
imp 6601 89
imp 6602 89
imp 6600 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6599 6617
imp 6618 89
imp 6595 6619
imp 6620 89
imp 6594 191
imp 1246 5151
imp 6623 89
imp 6624 89
imp 6600 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6599 6639
imp 6640 89
imp 6622 6641
imp 6642 89
imp 6643 104
imp 6621 6644
all 6645
imp 3168 1204
imp 3198 2062
imp 6648 89
imp 6649 89
imp 3174 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 3173 6664
imp 6665 89
imp 6647 6666
imp 6667 89
imp 3219 104
imp 6668 6669
all 6670
all 6671
spec 2088 17 2534
spec 6672 17 6673
spec 6646 5 6674
spec 6590 51 6675
= 7 127
imp 6677 89
all 6678
imp 6679 89
imp 6680 964
= 1210 127
imp 1673 5263
imp 6683 89
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 650 6699
imp 6700 89
imp 6681 6701
imp 6702 89
subst 6703 112 17 2534 2534
mp 3563 6676 6704
spec 2115 17 2534
mp 6566 6705 6706
refl 5
law 6708
subst 6541 5 51 6707 6709
imp 1940 191
imp 1874 6711
imp 5072 191
imp 5045 6713
all 6714
spec 2057 112 2534
spec 6715 168 6716
spec 6712 1 6717
= 7 576
imp 6719 89
all 6720
imp 6721 89
subst 3956 112 17 2534 4028
spec 92 168 2534
subst 6722 17 112 6723 6724
mp 2120 6718 6725
mp 2186 6726 2534
subst 2667 1 0 6727 2827
add0 51
law 6729
subst 3004 0 1 6728 6730
subst 6540 51 5 6710 6731
refl 8
law 6733
subst 6539 8 51 6732 6734
imp 6722 1646
= 1880 127
imp 1916 1703
imp 6738 89
imp 6739 89
imp 1673 6740
imp 6741 89
imp 6742 89
imp 6737 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 4098 6757
imp 6758 89
imp 6736 6759
imp 6760 89
= 298 193
refl 168
law 6763
subst 6762 17 112 6723 6764
spec 2115 168 2534
subst 6761 168 298 6765 6766
subst 6538 51 8 6735 6767
mp 2245 2534 6768
intro 6769
mp 5831 6516 6770
intro 6771
dne 6772
mp 2245 2534 6773
intro 6774
= 13 0
imp 3098 191
imp 1203 6777
spec 6715 17 6716
spec 6778 5 6779
mp 972 6780 2534
mp 2083 6781 2534
subst 6541 5 0 6782 6709
= 2 0
= 113 298
imp 6785 89
all 6786
imp 6787 89
imp 650 5842
imp 1203 6789
= 1159 5
imp 6791 89
all 6792
imp 6793 89
imp 108 6794
imp 5045 6795
all 6796
spec 125 298 2534
spec 6797 17 6798
spec 6790 168 6799
mp 972 6800 2534
spec 102 17 2534
mp 6788 6801 6802
mp 2120 6718 6803
mp 2186 6804 2534
subst 2667 1 0 6805 2827
add0 0
law 6807
subst 6784 0 1 6806 6808
subst 6776 0 5 6783 6809
subst 6539 8 0 6810 6734
= 1941 5
imp 6812 89
all 6813
imp 6814 89
imp 6815 1360
= 8 578
imp 6817 89
all 6818
imp 6819 89
= 1362 1371
imp 1982 1442
imp 6822 89
imp 6823 89
imp 6821 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6820 6838
imp 6839 89
imp 6816 6840
imp 6841 89
imp 6815 6842
spec 1465 298 2534
spec 6843 168 6844
= 1941 6
imp 6846 89
all 6847
imp 6848 89
imp 5842 6849
spec 175 298 2534
spec 6850 17 6851
mp 972 6852 2534
mp 2191 6845 6853
subst 6538 0 8 6811 6854
mp 2245 2534 6855
intro 6856
mp 5829 6775 6857
intro 6858
dne 6859
intro 6860
intro 6861
gen 6862
gen 6863
gen 6864
gen 6865
mp 2251 5828 6866
intro 6867
spec 888 1 2534
* 52 51
= 6870 1
+ 5 0
= 6872 5
+ 17 0
= 6874 17
= 1698 5
imp 6876 6566
imp 1756 6877
imp 1851 6878
imp 1851 6879
imp 6875 6880
+ 112 0
= 6882 112
= 923 1059
imp 6884 89
all 6885
imp 6886 89
+ 1064 379
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 1057 6896
imp 6897 89
imp 6898 89
imp 748 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 577 1059
imp 6908 89
all 6909
imp 6910 89
+ 1064 127
= 17 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6911 6917
imp 6918 89
imp 6919 89
imp 1057 6920
imp 6921 89
imp 6922 89
imp 748 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 3569 1646
imp 1270 1703
imp 6933 89
imp 6934 89
imp 1015 6935
imp 6936 89
imp 6937 89
imp 3575 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 3574 6952
imp 6953 89
imp 6932 6954
imp 6955 89
imp 1699 6956
imp 1756 6957
imp 6931 6958
imp 6907 6959
imp 6883 6960
all 6961
+ 127 0
= 6963 127
imp 6594 1646
imp 5148 1703
imp 6966 89
imp 6967 89
imp 1246 6968
imp 6969 89
imp 6970 89
imp 6600 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6599 6985
imp 6986 89
imp 6965 6987
imp 6988 89
imp 1699 6989
imp 1756 6990
imp 1433 6991
imp 1673 6992
imp 6964 6993
all 6994
all 6995
= 1159 527
imp 6997 89
all 6998
imp 6999 89
imp 7000 1646
= 1523 527
imp 7002 89
all 7003
imp 7004 89
= 1528 794
imp 1599 1703
imp 7007 89
imp 7008 89
imp 3198 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7005 7026
imp 7027 89
imp 7001 7028
imp 7029 89
imp 1699 7030
imp 1084 7031
imp 1516 7032
imp 1398 7033
imp 2421 7034
all 7035
all 7036
all 7037
= 1517 534
imp 7039 89
all 7040
imp 7041 89
imp 7042 1180
= 1191 534
imp 7044 89
all 7045
imp 7046 89
= 6181 987
imp 6206 1605
imp 7049 89
imp 7050 89
imp 1564 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7047 7068
imp 7069 89
imp 7043 7070
imp 7071 89
imp 1086 7072
imp 1084 7073
imp 1050 7074
imp 1492 7075
imp 2677 7076
all 7077
all 7078
all 7079
all 7080
= 4360 527
imp 7082 89
all 7083
imp 7084 89
imp 7085 1180
= 1528 937
imp 5562 1608
imp 7088 89
imp 7089 89
imp 7087 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 3988 7104
imp 7105 89
imp 7086 7106
imp 7107 89
imp 1086 7108
imp 1084 7109
imp 1516 7110
imp 1015 7111
imp 2637 7112
all 7113
all 7114
all 7115
all 7116
all 7117
spec 1640 5 2534
spec 7118 5 7119
spec 7081 51 7120
spec 7038 0 7121
spec 6996 1 7122
spec 6962 1 7123
spec 6881 51 7124
add0 5
law 7126
mp 6873 7125 7127
mp 843 7128 2534
mp 843 7129 2534
mp 787 7130 2534
* 5 51
* 7132 51
= 7133 1
spec 53 1 2534
= 7133 52
refl 6870
law 7137
subst 7136 52 1 7135 7138
subst 7134 52 1 7135 7139
mp 6871 7131 7140
mp 3541 2534 7141
intro 7142
gen 7143
mp 887 6869 7144
intro 7145
dne 7146
gen 7147
mp 2116 6868 7148
intro 7149
= 680 1373
imp 7151 89
all 7152
imp 7153 89
+ 1378 112
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7154 7160
imp 7161 89
imp 7162 89
imp 1370 7163
imp 7164 89
imp 7165 89
imp 748 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
spec 888 127 2534
= 127 112
imp 1084 89
all 7179
spec 888 17 2534
= 379 127
= 69 193
imp 7183 89
all 7184
= 59 0
imp 7186 89
spec 198 59 2534
= 0 59
imp 244 4855
spec 189 0 2534
spec 7190 59 7191
= 231 148
imp 7193 89
all 7194
imp 7195 89
imp 244 7196
imp 508 7197
spec 251 5 2534
spec 7198 1 7199
= 680 990
imp 7201 89
all 7202
imp 7203 89
+ 995 112
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 986 7213
imp 7214 89
imp 7215 89
imp 748 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 244
spec 2023 527 2534
spec 7225 5 7226
mp 1050 7227 2534
mp 240 7200 7228
= 680 1408
imp 7230 89
all 7231
imp 7232 89
+ 1413 112
= 17 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7233 7239
imp 7240 89
imp 7241 89
imp 1405 7242
imp 7243 89
imp 7244 89
imp 748 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 244
spec 2023 112 2534
spec 7254 1 7255
mp 1084 7256 2534
mp 244 7229 7257
mp 248 7192 7258
refl 59
law 7260
subst 1332 59 0 2534 7261
mp 7189 7259 7262
intro 7263
mp 7187 7188 7264
= 527 379
* 527 193
* 379 193
= 7267 7268
* 534 193
= 7270 7267
= 534 527
imp 7271 7272
* 705 193
= 7274 221
= 705 5
imp 7275 7276
all 7277
spec 229 527 2534
spec 7278 379 7279
spec 7273 1 7280
* 534 1
* 527 1
= 7282 7283
* 534 363
= 7285 1
* 69 527
* 379 69
* 363 534
= 7289 1
* 69 379
* 363 527
= 7292 1
* 17 379
* 5 7294
* 527 363
= 1 7296
= 7296 1
* 5 17
* 379 7299
* 527 3929
= 7301 1
* 379 17
* 5 7303
* 527 112
* 17 7305
= 7306 70
* 1 527
= 7283 7308
spec 66 379 2534
spec 7309 17 7310
refl 7304
law 7312
subst 7307 7303 7294 7311 7313
* 5 379
* 7315 17
* 17 527
* 7317 1
* 17 7283
= 7318 7319
* 148 1
* 112 59
= 7321 7322
all 7323
spec 86 5 2534
spec 7324 379 7325
spec 7320 17 7326
* 4340 17
* 527 17
* 7329 112
* 1 112
= 7330 7331
spec 7309 5 7310
refl 7328
law 7334
subst 7332 4340 7315 7333 7335
= 1 7330
* 7329 1
* 527 70
= 7338 7339
* 534 5
* 7341 1
* 534 59
= 7342 7343
all 7344
spec 86 379 2534
spec 7345 5 7346
spec 7340 17 7347
subst 7337 7328 7300 7348 7335
subst 7302 7328 7316 7336 7349
subst 7302 7316 7304 7327 7350
subst 7302 7304 7295 7314 7351
= 7296 7283
= 253 7331
spec 66 17 2534
spec 7354 5 7355
refl 7288
law 7357
subst 7353 69 7299 7356 7358
subst 7298 7300 7295 7352 7359
subst 7297 7288 7295 7360 7358
* 7299 379
* 3929 1
* 17 253
= 7363 7364
spec 7324 17 7325
spec 7365 379 7366
= 7292 7308
refl 7291
law 7369
subst 7368 69 7299 7356 7370
subst 7293 7362 7295 7367 7371
subst 7293 7295 7288 7361 7372
= 1 7292
= 1159 1221
imp 7375 89
all 7376
imp 7377 89
+ 1226 527
= 17 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
imp 7386 89
imp 1218 7387
imp 7388 89
imp 7389 89
imp 748 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
= 6012 705
= 4421 705
imp 7400 89
all 7401
imp 7402 89
imp 7403 3146
= 2780 794
imp 7405 89
all 7406
imp 7407 89
+ 937 112
= 7409 929
= 577 5537
imp 7411 89
all 7412
imp 7413 89
+ 5542 127
= 17 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
imp 7422 89
imp 5535 7423
imp 7424 89
imp 7425 89
imp 748 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
* 59 794
= 7435 17
imp 7436 89
imp 1084 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
imp 6374 7443
imp 7444 89
imp 7445 89
imp 7410 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7408 7460
imp 7461 89
imp 7404 7462
imp 7463 89
= 4480 794
imp 7465 89
all 7466
imp 7467 89
= 527 0
imp 7468 7469
= 3280 987
imp 7471 89
all 7472
imp 7473 89
+ 929 112
= 7475 924
v n18
= 169 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 772
all 7482
all 7483
* 5626 5
s 7485
= 923 7486
imp 7487 89
all 7488
imp 7489 89
* 1 7486
+ 7491 379
= 17 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7490 7497
imp 7498 89
imp 7499 89
imp 7484 7500
imp 7501 89
imp 7502 89
imp 748 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
= 577 6349
imp 7512 89
all 7513
imp 7514 89
+ 6354 127
= 17 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7515 7521
imp 7522 89
imp 7523 89
imp 6347 7524
imp 7525 89
imp 7526 89
imp 748 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
* 59 987
= 7536 17
imp 7537 89
imp 1084 7538
imp 7539 89
imp 7540 89
imp 7535 7541
imp 7542 89
imp 7543 89
imp 7511 7544
imp 7545 89
imp 7546 89
imp 7476 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7474 7561
imp 7562 89
imp 7470 7563
imp 7564 89
+ 705 379
= 7566 794
= 1517 1574
imp 7568 89
all 7569
imp 7570 89
+ 1579 534
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 89
imp 1571 7580
imp 7581 89
imp 7582 89
imp 748 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
* 253 527
= 7592 127
imp 7174 7593
imp 7398 7594
imp 7591 7595
imp 7567 7596
imp 7565 7597
+ 1219 1
= 7599 987
imp 7600 89
all 7601
imp 7602 89
= 534 0
imp 7603 7604
= 3352 937
imp 7606 89
all 7607
imp 7608 89
+ 924 112
= 7610 1115
v n19
= 169 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 772
all 7617
all 7618
* 6438 5
s 7620
= 923 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 379
= 17 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
imp 7634 89
imp 7619 7635
imp 7636 89
imp 7637 89
imp 748 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
= 577 7486
imp 7647 89
all 7648
imp 7649 89
+ 7491 127
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7658 89
imp 7484 7659
imp 7660 89
imp 7661 89
imp 748 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
* 59 937
= 7671 17
imp 7672 89
imp 1084 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
imp 7678 89
imp 7646 7679
imp 7680 89
imp 7681 89
imp 7611 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7609 7696
imp 7697 89
imp 7605 7698
imp 7699 89
+ 794 527
= 7701 987
= 4360 1539
imp 7703 89
all 7704
imp 7705 89
+ 1544 705
= 17 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7714 89
imp 1536 7715
imp 7716 89
imp 7717 89
imp 748 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
= 680 1025
imp 7727 89
all 7728
imp 7729 89
+ 1030 112
= 17 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7730 7736
imp 7737 89
imp 7738 89
imp 1022 7739
imp 7740 89
imp 7741 89
imp 748 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
= 5940 379
imp 7750 7751
imp 1599 7752
imp 7726 7753
imp 7702 7754
imp 7700 7755
all 7756
+ 1572 1
= 7758 937
imp 7759 89
all 7760
imp 7761 89
= 705 0
imp 7762 7763
= 4508 929
imp 7765 89
all 7766
imp 7767 89
+ 1115 112
= 7769 1122
v n20
= 169 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 772
all 7776
all 7777
s 7477
* 7779 5
s 7780
= 923 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 379
= 17 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
imp 7794 89
imp 7778 7795
imp 7796 89
imp 7797 89
imp 748 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
= 577 7621
imp 7807 89
all 7808
imp 7809 89
+ 7626 127
= 17 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7810 7816
imp 7817 89
imp 7818 89
imp 7619 7819
imp 7820 89
imp 7821 89
imp 748 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
* 59 929
= 7831 17
imp 7832 89
imp 1084 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
imp 7838 89
imp 7806 7839
imp 7840 89
imp 7841 89
imp 7770 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7768 7856
imp 7857 89
imp 7764 7858
imp 7859 89
+ 987 534
= 7861 937
imp 7224 1601
imp 6206 7863
imp 5562 7864
imp 7862 7865
imp 7860 7866
all 7867
all 7868
+ 1537 1
= 7870 929
imp 7871 89
all 7872
imp 7873 89
= 794 0
imp 7874 7875
= 959 924
imp 7877 89
all 7878
imp 7879 89
+ 1122 112
= 7881 5528
v n21
= 169 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 772
all 7888
all 7889
s 7612
* 7891 5
s 7892
= 923 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 379
= 17 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
imp 7906 89
imp 7890 7907
imp 7908 89
imp 7909 89
imp 748 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
= 577 7781
imp 7919 89
all 7920
imp 7921 89
+ 7786 127
= 17 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7922 7928
imp 7929 89
imp 7930 89
imp 7778 7931
imp 7932 89
imp 7933 89
imp 748 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
* 59 924
= 7943 17
imp 7944 89
imp 1084 7945
imp 7946 89
imp 7947 89
imp 7942 7948
imp 7949 89
imp 7950 89
imp 7918 7951
imp 7952 89
imp 7953 89
imp 7882 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7880 7968
imp 7969 89
imp 7876 7970
imp 7971 89
imp 1084 7436
imp 7434 7973
imp 6374 7974
imp 7410 7975
imp 7972 7976
all 7977
all 7978
all 7979
+ 5089 1
= 7981 924
imp 7982 89
all 7983
imp 7984 89
imp 7985 1180
+ 924 1
= 7987 1115
imp 7988 89
all 7989
imp 7990 89
+ 5528 112
= 7992 6340
v n22
= 169 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 772
all 7999
all 8000
s 7771
* 8002 5
s 8003
= 923 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 379
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 8001 8018
imp 8019 89
imp 8020 89
imp 748 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
= 577 7893
imp 8030 89
all 8031
imp 8032 89
+ 7898 127
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
imp 8041 89
imp 7890 8042
imp 8043 89
imp 8044 89
imp 748 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 1605
imp 8054 89
imp 8055 89
imp 8029 8056
imp 8057 89
imp 8058 89
imp 7993 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 7991 8073
imp 8074 89
imp 7986 8075
imp 8076 89
imp 7535 1857
imp 7511 8078
imp 7476 8079
imp 8077 8080
all 8081
all 8082
all 8083
all 8084
+ 5459 1
= 8086 527
imp 8087 89
all 8088
imp 8089 89
imp 8090 1180
= 1523 1122
imp 8092 89
all 8093
imp 8094 89
= 1528 7477
v n23
= 169 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 772
all 8102
all 8103
s 7883
* 8105 5
s 8106
= 923 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 379
= 17 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
imp 8120 89
imp 8104 8121
imp 8122 89
imp 8123 89
imp 748 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 1608
imp 8133 89
imp 8134 89
imp 8096 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8095 8149
imp 8150 89
imp 8091 8151
imp 8152 89
= 1467 1115
imp 7646 1858
imp 8154 8155
imp 8153 8156
all 8157
all 8158
all 8159
all 8160
all 8161
spec 1867 705 2534
spec 8162 534 8163
spec 8085 379 8164
spec 7980 127 8165
spec 7869 112 8166
spec 7757 17 8167
spec 7598 5 8168
mp 7464 8169 2534
mp 7399 8170 2534
mp 7398 8171 2534
mp 1015 8172 2534
mp 1433 8173 2534
subst 7374 7291 112 8174 7370
subst 2665 7291 7288 7373 8175
imp 7403 7469
imp 7434 7541
imp 8178 89
imp 8179 89
imp 6374 8180
imp 8181 89
imp 8182 89
imp 7410 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 7408 8197
imp 8198 89
imp 8177 8199
imp 8200 89
imp 7468 7604
imp 7535 7676
imp 8203 89
imp 8204 89
imp 7511 8205
imp 8206 89
imp 8207 89
imp 7476 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 7474 8222
imp 8223 89
imp 8202 8224
imp 8225 89
* 253 534
= 8227 127
imp 7174 8228
imp 7398 8229
imp 7591 8230
imp 7567 8231
imp 8226 8232
imp 7603 7763
imp 7670 7836
imp 8235 89
imp 8236 89
imp 7646 8237
imp 8238 89
imp 8239 89
imp 7611 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 7609 8254
imp 8255 89
imp 8234 8256
imp 8257 89
= 1600 379
imp 7750 8259
imp 1599 8260
imp 7726 8261
imp 7702 8262
imp 8258 8263
all 8264
imp 7762 7875
imp 7830 7948
imp 8267 89
imp 8268 89
imp 7806 8269
imp 8270 89
imp 8271 89
imp 7770 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 7768 8286
imp 8287 89
imp 8266 8288
imp 8289 89
imp 7224 7436
imp 6206 8291
imp 5562 8292
imp 7862 8293
imp 8290 8294
all 8295
all 8296
= 987 0
imp 7874 8298
* 59 1115
= 8300 17
imp 8301 89
imp 1084 8302
imp 8303 89
imp 8304 89
imp 7942 8305
imp 8306 89
imp 8307 89
imp 7918 8308
imp 8309 89
imp 8310 89
imp 7882 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 7880 8325
imp 8326 89
imp 8299 8327
imp 8328 89
imp 1084 7537
imp 7434 8330
imp 6374 8331
imp 7410 8332
imp 8329 8333
all 8334
all 8335
all 8336
spec 8085 527 8164
spec 8337 127 8338
spec 8297 112 8339
spec 8265 17 8340
spec 8233 5 8341
mp 8201 8342 2534
mp 7399 8343 2534
mp 7398 8344 2534
mp 1015 8345 2534
mp 1433 8346 2534
subst 7290 112 7288 8176 8347
* 5 7317
= 1 7289
* 7299 527
spec 7365 527 7366
* 1 534
= 7289 8353
refl 7287
law 8355
subst 8354 69 7299 7356 8356
subst 7290 8351 8349 8352 8357
subst 8350 7287 8349 8358 8356
* 527 7299
* 534 3929
= 8361 1
* 5 7329
* 534 112
* 17 8364
= 8365 70
= 7282 8353
spec 66 527 2534
spec 8367 17 8368
refl 8363
law 8370
subst 8366 7329 7317 8369 8371
* 5 527
* 8373 17
* 17 534
* 8375 1
* 17 7282
= 8376 8377
spec 7324 527 7325
spec 8378 17 8379
* 527 5
* 8381 17
* 534 17
* 8383 112
= 8384 7331
spec 8367 5 8368
refl 8382
law 8387
subst 8385 8381 8373 8386 8388
= 1 8384
* 8383 1
* 534 70
= 8391 8392
* 705 5
* 8394 1
* 705 59
= 8395 8396
all 8397
spec 86 527 2534
spec 8398 5 8399
spec 8393 17 8400
subst 8390 8382 8360 8401 8388
subst 8362 8382 8374 8389 8402
subst 8362 8374 8363 8380 8403
subst 8362 8363 8349 8372 8404
= 7285 7282
* 527 69
refl 8407
law 8408
subst 8406 69 7299 7356 8409
subst 7286 8360 8349 8405 8410
subst 7286 8349 7287 8359 8411
subst 7286 7287 7288 8348 8412
subst 7284 69 193 2534 8413
mp 7269 7281 8414
mp 7266 2534 8415
intro 8416
gen 8417
mp 7185 7265 8418
intro 8419
dne 8420
mp 7182 2534 8421
intro 8422
gen 8423
mp 7180 7181 8424
intro 8425
dne 8426
mp 7178 2534 8427
intro 8428
gen 8429
mp 7176 7177 8430
intro 8431
dne 8432
mp 5830 2534 8433
intro 8434
gen 8435
mp 7176 7177 8436
intro 8437
dne 8438
mp 37 2534 8439
intro 8440
gen 8441
mp 976 5847 8442
intro 8443
dne 8444
mp 104 2534 8445
intro 8446
spec 6778 1 6779
mp 972 8448 2534
mp 1114 8449 2534
subst 2667 1 0 8450 2827
subst 3487 0 1 8451 6782
mp 104 2534 8452
intro 8453
mp 5829 8447 8454
intro 8455
dne 8456
intro 8457
intro 8458
gen 8459
gen 8460
gen 8461
gen 8462
mp 2089 7150 8463
intro 8464
mp 2029 2534 2534
intro 8466
intro 8467
mp 2052 2534 8468
intro 8469
dne 8470
mp 2028 8471 2534
intro 8472
intro 8473
gen 8474
gen 8475
gen 8476
mp 2058 8465 8477
intro 8478
imp 1782 244
all 8480
imp 2023 8481
all 8482
imp 1756 244
all 8484
ind 2023
spec 1757 1 2534
mp 1756 8487 2534
subst 2667 1 51 8488 2827
spec 235 0 2534
subst 244 51 1 8489 8490
intro 8491
gen 8492
mp 8485 8486 8493
= 169 1406
imp 8495 89
all 8496
imp 8497 89
imp 8498 772
all 8499
all 8500
* 1133 5
s 8502
= 680 8503
imp 8504 89
all 8505
imp 8506 89
* 1 8503
+ 8508 112
= 17 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8507 8514
imp 8515 89
imp 8516 89
imp 8501 8517
imp 8518 89
imp 8519 89
imp 748 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
= 5 303
imp 8529 89
imp 1084 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8528 8535
spec 1826 5 2534
spec 8536 1 8537
mp 1782 8538 2534
subst 6541 5 1817 2534 6709
= 231 298
imp 8541 89
all 8542
imp 8543 89
= 231 576
imp 8545 89
all 8546
imp 8547 89
= 231 583
imp 8549 89
all 8550
imp 8551 89
imp 244 8552
imp 8548 8553
spec 251 168 2534
spec 8554 1 8555
spec 235 17 2534
mp 8544 8556 8557
imp 1084 244
spec 8559 1 2534
mp 1816 8560 2534
mp 244 8558 8561
subst 244 1817 5 8540 8562
intro 8563
mp 1818 2534 2534
intro 8565
intro 8566
mp 1820 2534 8567
intro 8568
dne 8569
mp 1818 8564 8570
intro 8571
mp 1816 2534 2534
intro 8573
intro 8574
mp 1820 2534 8575
intro 8576
dne 8577
mp 1816 8572 8578
intro 8579
mp 1821 8580 2534
mp 240 2534 8581
intro 8582
gen 8583
mp 1823 8539 8584
intro 8585
dne 8586
intro 8587
gen 8588
intro 8589
gen 8590
mp 8483 8494 8591
mp 2024 8479 8592
intro 8593
imp 6004 5206
imp 5423 5219
imp 8596 89
imp 8597 89
imp 5124 8598
imp 8599 89
imp 8600 89
imp 6011 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 6010 8615
imp 8616 89
imp 8595 8617
imp 8618 89
= 3450 0
imp 6135 8620
+ 534 527
* 59 8622
= 8623 17
imp 8624 89
imp 1084 8625
imp 8626 89
imp 8627 89
imp 6107 8628
imp 8629 89
imp 8630 89
imp 5494 8631
imp 8632 89
imp 8633 89
imp 6141 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 6140 8648
imp 8649 89
imp 8621 8650
imp 8651 89
imp 6293 4828
+ 705 534
* 59 8654
= 8655 17
imp 8656 89
imp 1084 8657
imp 8658 89
imp 8659 89
imp 6265 8660
imp 8661 89
imp 8662 89
imp 5661 8663
imp 8664 89
imp 8665 89
imp 6299 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 6298 8680
imp 8681 89
imp 8653 8682
imp 8683 89
* 578 1
* 1058 8685
* 8686 1362
* 1406 17
= 8687 8688
* 1371 112
s 8690
+ 8691 1
= 8692 5735
imp 8693 89
all 8694
imp 8695 89
+ 5740 8690
= 17 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
imp 8704 89
imp 5733 8705
imp 8706 89
imp 8707 89
imp 748 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
* 1023 127
s 8717
+ 8718 1
= 8719 2137
imp 8720 89
all 8721
imp 8722 89
+ 2142 8717
= 17 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 8731 89
imp 2134 8732
imp 8733 89
imp 8734 89
imp 748 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
* 988 379
s 8744
+ 8745 1
= 8746 1891
imp 8747 89
all 8748
imp 8749 89
+ 1896 8744
= 17 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 8758 89
imp 1888 8759
imp 8760 89
imp 8761 89
imp 748 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 844 578
= 8771 1406
+ 1406 844
= 8773 1371
* 1219 527
s 8775
+ 8776 1
= 8777 1957
imp 8778 89
all 8779
imp 8780 89
+ 1962 8775
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 89
imp 1954 8790
imp 8791 89
imp 8792 89
imp 748 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
= 680 2137
imp 8802 89
all 8803
imp 8804 89
+ 2142 112
= 17 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8805 8811
imp 8812 89
imp 8813 89
imp 2134 8814
imp 8815 89
imp 8816 89
imp 748 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
* 8688 1
* 8826 1983
= 8827 8690
= 6427 1371
imp 8829 89
all 8830
imp 8831 89
= 1983 0
imp 8832 8833
= 4360 1023
imp 8835 89
all 8836
imp 8837 89
+ 1219 112
= 8839 1572
= 577 5636
imp 8841 89
all 8842
imp 8843 89
+ 5641 127
= 17 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8844 8850
imp 8851 89
imp 8852 89
imp 5633 8853
imp 8854 89
imp 8855 89
imp 748 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
+ 794 705
* 59 8865
= 8866 17
imp 8867 89
imp 1084 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
imp 8873 89
imp 6473 8874
imp 8875 89
imp 8876 89
imp 8840 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8838 8891
imp 8892 89
imp 8834 8893
imp 8894 89
imp 8828 8895
imp 8825 8896
imp 8770 8897
imp 8801 8898
imp 8774 8899
+ 1371 1406
= 8901 1023
* 1572 534
s 8903
+ 8904 1
= 8905 5099
imp 8906 89
all 8907
imp 8908 89
+ 5104 8903
= 17 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8909 8915
imp 8916 89
imp 8917 89
imp 5096 8918
imp 8919 89
imp 8920 89
imp 748 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
= 680 1891
imp 8930 89
all 8931
imp 8932 89
+ 1896 112
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
imp 1888 8942
imp 8943 89
imp 8944 89
imp 748 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 5214 8717
+ 1889 1
= 8955 1023
imp 8956 89
all 8957
imp 8958 89
= 5213 0
imp 8959 8960
= 4421 988
imp 8962 89
all 8963
imp 8964 89
+ 1572 112
= 8966 1537
= 169 7779
imp 8968 89
all 8969
imp 8970 89
imp 8971 772
all 8972
all 8973
s 5626
* 8975 5
s 8976
= 923 8977
imp 8978 89
all 8979
imp 8980 89
* 1 8977
+ 8982 379
= 17 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8981 8988
imp 8989 89
imp 8990 89
imp 8974 8991
imp 8992 89
imp 8993 89
imp 748 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
= 577 6448
imp 9003 89
all 9004
imp 9005 89
+ 6453 127
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 9014 89
imp 6445 9015
imp 9016 89
imp 9017 89
imp 748 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
+ 987 794
* 59 9027
= 9028 17
imp 9029 89
imp 1084 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 9035 89
imp 9002 9036
imp 9037 89
imp 9038 89
imp 8967 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 8965 9053
imp 9054 89
imp 8961 9055
imp 9056 89
imp 8954 9057
imp 8953 9058
imp 5423 9059
imp 8929 9060
imp 8902 9061
all 9062
+ 1023 1371
= 9064 988
= 680 1957
imp 9066 89
all 9067
imp 9068 89
+ 1962 112
= 17 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9077 89
imp 1954 9078
imp 9079 89
imp 9080 89
imp 748 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
+ 1955 1
= 9090 988
imp 9091 89
all 9092
imp 9093 89
= 8622 0
imp 9094 9095
= 4480 1219
imp 9097 89
all 9098
imp 9099 89
+ 1537 112
= 9101 5089
= 169 7891
imp 9103 89
all 9104
imp 9105 89
imp 9106 772
all 9107
all 9108
s 6438
* 9110 5
s 9111
= 923 9112
imp 9113 89
all 9114
imp 9115 89
* 1 9112
+ 9117 379
= 17 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9116 9123
imp 9124 89
imp 9125 89
imp 9109 9126
imp 9127 89
imp 9128 89
imp 748 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
= 577 8977
imp 9138 89
all 9139
imp 9140 89
+ 8982 127
= 17 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9141 9147
imp 9148 89
imp 9149 89
imp 8974 9150
imp 9151 89
imp 9152 89
imp 748 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
+ 937 987
* 59 9162
= 9163 17
imp 9164 89
imp 1084 9165
imp 9166 89
imp 9167 89
imp 9161 9168
imp 9169 89
imp 9170 89
imp 9137 9171
imp 9172 89
imp 9173 89
imp 9102 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9100 9188
imp 9189 89
imp 9096 9190
imp 9191 89
imp 8624 9192
imp 9089 9193
imp 6107 9194
imp 5494 9195
imp 9065 9196
all 9197
all 9198
+ 5097 1
= 9200 1219
imp 9201 89
all 9202
imp 9203 89
= 8654 0
imp 9204 9205
= 7599 1572
imp 9207 89
all 9208
imp 9209 89
+ 5089 112
= 9211 5459
= 169 8002
imp 9213 89
all 9214
imp 9215 89
imp 9216 772
all 9217
all 9218
s 7779
* 9220 5
s 9221
= 923 9222
imp 9223 89
all 9224
imp 9225 89
* 1 9222
+ 9227 379
= 17 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9226 9233
imp 9234 89
imp 9235 89
imp 9219 9236
imp 9237 89
imp 9238 89
imp 748 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
= 577 9112
imp 9248 89
all 9249
imp 9250 89
+ 9117 127
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
imp 9109 9260
imp 9261 89
imp 9262 89
imp 748 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
+ 929 937
* 59 9272
= 9273 17
imp 9274 89
imp 1084 9275
imp 9276 89
imp 9277 89
imp 9271 9278
imp 9279 89
imp 9280 89
imp 9247 9281
imp 9282 89
imp 9283 89
imp 9212 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9210 9298
imp 9299 89
imp 9206 9300
imp 9301 89
imp 8656 9302
imp 1084 9303
imp 6265 9304
imp 5661 9305
imp 6299 9306
all 9307
all 9308
all 9309
+ 5467 1
= 9311 1572
imp 9312 89
all 9313
imp 9314 89
imp 9315 1180
= 7758 1537
imp 9317 89
all 9318
imp 9319 89
+ 5459 112
= 9321 5626
= 169 8105
imp 9323 89
all 9324
imp 9325 89
imp 9326 772
all 9327
all 9328
s 7891
* 9330 5
s 9331
= 923 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 379
= 17 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
imp 9345 89
imp 9329 9346
imp 9347 89
imp 9348 89
imp 748 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
= 577 9222
imp 9358 89
all 9359
imp 9360 89
+ 9227 127
= 17 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 9361 9367
imp 9368 89
imp 9369 89
imp 9219 9370
imp 9371 89
imp 9372 89
imp 748 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 1605
imp 9382 89
imp 9383 89
imp 9357 9384
imp 9385 89
imp 9386 89
imp 9322 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9320 9401
imp 9402 89
imp 9316 9403
imp 9404 89
imp 1086 9405
imp 1084 9406
imp 8864 9407
imp 6473 9408
imp 8840 9409
all 9410
all 9411
all 9412
all 9413
= 1467 1537
+ 5634 1
= 9416 527
imp 9417 89
all 9418
imp 9419 89
imp 9420 1180
= 1523 5089
imp 9422 89
all 9423
imp 9424 89
= 1528 6438
s 7994
= 169 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 772
all 9432
all 9433
s 8002
* 9435 5
s 9436
= 923 9437
imp 9438 89
all 9439
imp 9440 89
* 1 9437
+ 9442 379
= 17 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9441 9448
imp 9449 89
imp 9450 89
imp 9434 9451
imp 9452 89
imp 9453 89
imp 748 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 1608
imp 9463 89
imp 9464 89
imp 9426 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9425 9479
imp 9480 89
imp 9421 9481
imp 9482 89
imp 1086 9483
imp 1084 9484
imp 1516 9485
imp 9002 9486
imp 9415 9487
all 9488
all 9489
all 9490
all 9491
all 9492
spec 1640 1406 2534
spec 9493 844 9494
spec 9414 1362 9495
spec 9310 578 9496
spec 9199 8688 9497
spec 9063 1058 9498
spec 8900 8685 9499
= 8773 1
+ 844 379
s 9502
+ 1406 527
s 9504
= 9505 193
refl 9503
law 9507
subst 9506 9502 534 2534 9508
+ 379 527
+ 51 9510
+ 51 9511
= 1 9505
= 9505 1
+ 9511 51
+ 527 534
+ 51 9516
+ 9517 51
= 9518 1
+ 9510 51
+ 51 9520
+ 9516 51
+ 51 9522
= 9523 231
= 9522 1
+ 51 527
+ 379 9526
+ 527 231
+ 51 1523
= 9528 9529
+ 534 8
+ 5 1191
= 9531 9532
all 9533
spec 34 379 2534
spec 9534 51 9535
spec 9530 527 9536
+ 527 51
+ 379 9538
+ 534 51
+ 527 9540
= 9541 1523
+ 1 534
= 1191 9543
spec 15 527 2534
spec 9544 51 9545
refl 9539
law 9547
subst 9542 9538 9526 9546 9548
+ 9516 1
+ 527 1191
= 9550 9551
+ 534 5
+ 9553 1
= 9554 9531
all 9555
spec 23 379 2534
spec 9556 527 9557
spec 9552 51 9558
subst 9525 9539 9527 9549 9559
subst 9525 9527 9511 9537 9560
refl 9521
law 9562
subst 9524 9520 9511 9561 9563
+ 9517 1
+ 51 9550
= 9565 9566
+ 2729 1
+ 51 8
= 9568 9569
all 9570
spec 23 51 2534
spec 9571 9510 9572
spec 9567 51 9573
subst 9519 9521 9512 9564 9574
s 9511
= 1 9518
+ 9511 0
s 9578
+ 9517 0
s 9580
= 9581 193
add0 9511
law 9583
refl 9579
law 9585
subst 9582 9578 9511 9584 9586
addS 9511 0
law 9588
subst 9519 9579 9576 9587 9589
refl 9515
law 9591
subst 9577 9515 9576 9590 9592
= 9504 1
+ 9526 379
+ 51 534
+ 9596 527
= 9597 1
+ 51 5213
+ 51 8622
= 9600 231
spec 9544 379 9545
refl 9599
law 9603
subst 9601 5213 9510 9602 9604
+ 9596 1
+ 51 1191
= 9606 9607
spec 9571 527 9572
spec 9608 379 9609
subst 9598 9599 9511 9605 9610
+ 1 527
= 9504 9612
= 1406 1
= 1 9540
= 9540 1
+ 527 0
s 9617
+ 534 0
s 9619
= 9620 193
add0 527
law 9622
refl 9618
law 9624
subst 9621 9617 527 9623 9625
addS 527 0
law 9627
subst 9616 9618 844 9626 9628
refl 9538
law 9630
subst 9615 9538 844 9629 9631
subst 9614 9538 9526 9546 9632
refl 9502
law 9634
subst 9613 844 9526 9633 9635
subst 9594 9595 9511 9611 9636
subst 9506 9502 9511 9637 9508
subst 9514 9576 9515 9593 9638
subst 9514 9515 9512 9575 9639
subst 9513 9503 9512 9640 9508
+ 9526 3138
+ 9596 9526
= 9643 1
+ 527 3138
+ 51 9645
+ 534 9526
+ 51 9647
= 9648 231
= 9647 1
+ 534 231
= 9651 9607
+ 705 8
+ 5 2780
= 9653 9654
all 9655
spec 34 527 2534
spec 9656 51 9657
spec 9652 379 9658
subst 9650 9599 9511 9605 9659
refl 9646
law 9661
subst 9649 9645 9511 9660 9662
spec 9608 3138 9609
subst 9644 9646 9512 9663 9664
+ 9526 578
+ 9596 844
= 9667 9606
= 844 1
+ 379 51
= 1523 9612
spec 15 379 2534
spec 9671 51 9672
= 1 9538
= 9538 1
+ 379 0
s 9676
= 9618 193
add0 379
law 9679
refl 9677
law 9681
subst 9678 9676 379 9680 9682
addS 379 0
law 9684
subst 9675 9677 578 9683 9685
refl 9670
law 9687
subst 9674 9670 578 9686 9688
subst 9669 9670 3138 9673 9689
refl 9666
law 9691
subst 9668 578 3138 9690 9692
+ 1 844
= 8773 9694
refl 8771
law 9696
subst 9695 844 9526 9633 9697
subst 9501 9666 9642 9693 9698
subst 9501 9642 9512 9665 9699
subst 9501 9512 9503 9641 9700
subst 9501 9503 1406 9509 9701
mp 8772 9500 9702
= 680 1221
imp 9704 89
all 9705
imp 9706 89
+ 1226 112
= 17 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
imp 1218 9716
imp 9717 89
imp 9718 89
imp 748 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
* 1219 112
s 9728
+ 9729 1
= 9730 1957
imp 9731 89
all 9732
imp 9733 89
+ 1962 9728
= 17 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9734 9740
imp 9741 89
imp 9742 89
imp 1954 9743
imp 9744 89
imp 9745 89
imp 748 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9727 9754
spec 884 534 2534
spec 9755 17 9756
mp 1015 9757 2534
mp 8770 9703 9758
* 988 112
s 9760
+ 9761 1
= 9762 1891
imp 9763 89
all 9764
imp 9765 89
+ 1896 9760
= 17 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 89
imp 1888 9775
imp 9776 89
imp 9777 89
imp 748 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 7224 9786
spec 884 527 2534
spec 9787 5 9788
mp 1050 9789 2534
mp 8743 9759 9790
* 1023 112
s 9792
+ 9793 1
= 9794 2137
imp 9795 89
all 9796
imp 9797 89
+ 2142 9792
= 17 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9798 9804
imp 9805 89
imp 9806 89
imp 2134 9807
imp 9808 89
imp 9809 89
imp 748 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 7750 9818
spec 884 379 2534
spec 9819 1 9820
mp 7174 9821 2534
mp 8716 9791 9822
* 8688 1058
* 9824 1983
= 9825 1
* 5 8685
* 9827 127
* 844 9828
* 1058 1
* 9830 112
* 578 9831
+ 9829 9832
* 17 1058
* 9834 379
* 1406 9835
* 8688 5
* 9837 127
* 844 9838
+ 9836 9839
= 9840 1
* 844 17
* 578 17
+ 9842 9843
* 1406 112
* 844 112
+ 9845 9846
* 193 112
= 9847 9848
= 1 705
= 1 9504
subst 9851 9502 534 2534 9635
refl 534
law 9853
subst 9850 534 9502 9852 9854
= 9847 1
+ 7294 7317
+ 17 9857
+ 17 9858
* 9503 17
* 9505 112
= 1 9861
= 9861 1
* 9512 17
+ 51 9517
* 9865 112
= 9866 1
* 9511 17
+ 890 9868
* 9517 112
+ 2298 9870
= 9871 1
+ 17 9868
+ 112 9870
= 9874 113
= 9870 1
* 9510 17
+ 890 9877
* 9516 112
+ 2298 9879
= 9880 1
+ 17 9877
+ 112 9879
= 9883 113
= 9879 1
+ 7303 7329
+ 7305 8364
= 9887 1
+ 7294 7329
* 112 527
+ 9890 8364
+ 9890 1
= 9891 9892
refl 9889
law 9894
subst 9893 7329 7317 8369 9895
+ 1 8364
= 9887 9897
refl 9886
law 9899
subst 9898 7303 7294 7311 9900
subst 9888 9889 9857 9896 9901
* 9516 1
+ 7283 7282
= 9903 9904
* 9553 1
+ 7282 59
= 9906 9907
all 9908
spec 80 379 2534
spec 9909 527 9910
spec 9905 17 9911
subst 9885 9886 9857 9902 9912
refl 9882
law 9914
subst 9884 9877 9857 9913 9915
+ 1 9879
= 9880 9917
spec 56 17 2534
refl 9878
law 9920
subst 9918 890 17 9919 9921
subst 9881 9882 9858 9916 9922
* 9517 1
+ 55 9903
= 9924 9925
* 2729 1
+ 55 59
= 9927 9928
all 9929
spec 80 51 2534
spec 9930 9510 9931
spec 9926 17 9932
subst 9876 9878 9858 9923 9933
refl 9873
law 9935
subst 9875 9868 9858 9934 9936
+ 1 9870
= 9871 9938
refl 9869
law 9940
subst 9939 890 17 9919 9941
subst 9872 9873 9859 9937 9942
* 9865 1
+ 55 9924
= 9944 9945
spec 9930 9511 9931
spec 9946 17 9947
subst 9867 9869 9859 9943 9948
= 9861 7331
refl 9860
law 9951
subst 9950 9503 9512 9640 9952
subst 9863 9864 9859 9949 9953
subst 9862 9860 9859 9954 9952
+ 17 7317
+ 17 7294
+ 9956 9957
* 112 534
+ 112 9959
+ 112 9890
+ 9960 9961
= 9962 1
+ 7317 9957
+ 17 9964
+ 9959 9961
+ 112 9966
= 9967 113
= 9966 1
+ 7317 7294
+ 17 9970
+ 9959 9890
+ 112 9972
= 9973 113
+ 9959 1
+ 1 9959
= 9975 9976
spec 15 7317 2534
spec 9977 7294 9978
refl 9971
law 9980
subst 9974 9970 9857 9979 9981
+ 9959 113
+ 112 9975
= 9983 9984
* 127 705
+ 9986 8
+ 9986 1
+ 5 9988
= 9987 9989
all 9990
spec 34 7317 2534
spec 9991 17 9992
spec 9985 7294 9993
subst 9969 9971 9858 9982 9994
refl 9965
law 9996
subst 9968 9964 9858 9995 9997
+ 9960 1
= 9999 9984
+ 127 5
+ 10001 1
+ 127 8
= 10002 10003
all 10004
spec 23 17 2534
spec 10005 7317 10006
spec 10000 9957 10007
subst 9963 9965 9859 9998 10008
+ 9956 9843
+ 9960 9846
= 10011 9999
= 9846 1
* 3138 17
* 9526 112
= 10015 1
+ 890 7303
+ 2298 7305
= 10018 1
+ 17 7303
+ 112 7305
= 10021 113
refl 10020
law 10023
subst 10022 7303 7294 7311 10024
+ 1 7305
= 10018 10026
refl 10017
law 10028
subst 10027 890 17 9919 10029
subst 10019 10020 9957 10025 10030
* 9526 1
+ 55 7283
= 10032 10033
spec 9930 379 9931
spec 10034 17 10035
subst 10016 10017 9957 10031 10036
= 9846 7331
refl 9843
law 10039
subst 10038 578 3138 9690 10040
subst 10013 10014 9957 10037 10041
refl 10010
law 10043
subst 10012 9843 9957 10042 10044
+ 1 9846
= 9847 10046
= 9845 1
* 9526 17
* 9596 112
= 10050 1
+ 890 7329
+ 2298 8364
= 10053 1
+ 17 7329
+ 112 8364
= 10056 113
refl 10055
law 10058
subst 10057 7329 7317 8369 10059
= 10053 9897
refl 10052
law 10062
subst 10061 890 17 9919 10063
subst 10054 10055 9956 10060 10064
* 9596 1
+ 55 7282
= 10066 10067
spec 9930 527 9931
spec 10068 17 10069
subst 10051 10052 9956 10065 10070
= 9845 7331
refl 9842
law 10073
subst 10072 844 9526 9633 10074
subst 10048 10049 9956 10071 10075
refl 9844
law 10077
subst 10047 9842 9956 10076 10078
subst 9856 10010 9958 10045 10079
subst 9856 9958 9859 10009 10080
subst 9856 9859 9860 9955 10081
subst 9849 9502 534 9855 10082
* 1406 1
+ 10084 9839
= 10085 9847
= 1 9835
+ 527 578
= 10088 534
imp 6175 1180
imp 5562 7051
imp 10091 89
imp 10092 89
imp 6182 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 6180 10107
imp 10108 89
imp 10090 10109
imp 10110 89
+ 534 844
= 10112 705
* 70 379
= 10114 112
imp 8825 10115
imp 1015 10116
imp 7398 10117
imp 10113 10118
imp 7464 10119
+ 705 1406
= 10121 794
= 5255 127
imp 8953 10123
imp 5148 10124
imp 7591 10125
imp 10122 10126
imp 7565 10127
all 10128
+ 794 1371
= 10130 987
imp 9089 5941
imp 1599 10132
imp 1564 10133
imp 10131 10134
imp 7700 10135
all 10136
all 10137
imp 1084 1601
imp 6206 10139
imp 5562 10140
imp 6182 10141
imp 7860 10142
all 10143
all 10144
all 10145
imp 7874 1180
imp 7942 1605
imp 10148 89
imp 10149 89
imp 7918 10150
imp 10151 89
imp 10152 89
imp 7882 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 7880 10167
imp 10168 89
imp 10147 10169
imp 10170 89
imp 7434 1857
imp 6374 10172
imp 7410 10173
imp 10171 10174
all 10175
all 10176
all 10177
all 10178
= 7981 527
imp 10180 89
all 10181
imp 10182 89
imp 10183 1180
= 1523 1115
imp 10185 89
all 10186
imp 10187 89
= 1528 6340
imp 8029 1608
imp 10190 89
imp 10191 89
imp 10189 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10188 10206
imp 10207 89
imp 10184 10208
imp 10209 89
= 1467 924
imp 7511 1858
imp 10211 10212
imp 10210 10213
all 10214
all 10215
all 10216
all 10217
all 10218
spec 1867 534 2534
spec 10219 527 10220
spec 10179 127 10221
spec 10146 578 10222
spec 10138 17 10223
spec 10129 5 10224
spec 10120 8685 10225
mp 10111 10226 2534
= 10112 1
subst 9851 9502 9511 9637 9635
= 10112 1191
refl 10088
law 10231
subst 10230 578 3138 9690 10232
subst 10228 9645 9511 9660 10233
subst 10228 9511 9502 10229 10234
subst 10228 9502 534 2534 10235
mp 10089 10227 10236
mp 1015 10237 2534
mp 1050 10238 2534
mp 8716 10239 9822
refl 9828
law 10241
subst 10087 9828 17 10240 10242
* 844 1
+ 9845 10244
= 10245 9847
= 1 9838
= 9502 534
imp 6234 947
imp 6265 5945
imp 10250 89
imp 10251 89
imp 5562 10252
imp 10253 89
imp 10254 89
imp 6241 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 6239 10269
imp 10270 89
imp 10249 10271
imp 10272 89
= 4421 1371
imp 10274 89
all 10275
imp 10276 89
imp 10277 1180
= 4360 794
imp 10279 89
all 10280
imp 10281 89
= 8839 929
imp 8864 1605
imp 10284 89
imp 10285 89
imp 6374 10286
imp 10287 89
imp 10288 89
imp 10283 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10282 10303
imp 10304 89
imp 10278 10305
imp 10306 89
= 9504 705
* 8826 127
= 10309 112
imp 7750 10310
imp 8770 10311
imp 7398 10312
imp 10308 10313
imp 10307 10314
= 4480 1023
imp 10316 89
all 10317
imp 10318 89
imp 10319 3146
= 4421 987
imp 10321 89
all 10322
imp 10323 89
= 8966 924
imp 9026 7440
imp 10326 89
imp 10327 89
imp 7511 10328
imp 10329 89
imp 10330 89
imp 10325 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10324 10345
imp 10346 89
imp 10320 10347
imp 10348 89
+ 1371 534
= 10350 794
= 1271 127
imp 7224 10352
imp 5423 10353
imp 7591 10354
imp 10351 10355
imp 10349 10356
all 10357
= 7599 988
imp 10359 89
all 10360
imp 10361 89
imp 10362 7469
= 4480 937
imp 10364 89
all 10365
imp 10366 89
= 9101 1115
imp 9161 7541
imp 10369 89
imp 10370 89
imp 7646 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10367 10388
imp 10389 89
imp 10363 10390
imp 10391 89
+ 1023 705
= 10393 987
imp 9727 5256
imp 6107 10395
imp 1564 10396
imp 10394 10397
imp 10392 10398
all 10399
all 10400
= 7758 1219
imp 10402 89
all 10403
imp 10404 89
imp 10405 7604
= 7599 929
imp 10407 89
all 10408
imp 10409 89
= 9211 1122
imp 9271 7676
imp 10412 89
imp 10413 89
imp 7806 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10410 10431
imp 10432 89
imp 10406 10433
imp 10434 89
imp 1084 5941
imp 6265 10436
imp 5562 10437
imp 6241 10438
imp 10435 10439
all 10440
all 10441
all 10442
= 7870 1572
imp 10444 89
all 10445
imp 10446 89
imp 10447 1180
= 7758 924
imp 10449 89
all 10450
imp 10451 89
= 9321 5528
imp 7918 9384
imp 10454 89
imp 10455 89
imp 10453 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10452 10470
imp 10471 89
imp 10448 10472
imp 10473 89
imp 8864 1857
imp 6374 10475
imp 10283 10476
imp 10474 10477
all 10478
all 10479
all 10480
all 10481
spec 10219 844 10220
spec 10482 112 10483
spec 10443 379 10484
spec 10401 17 10485
spec 10358 1058 10486
spec 10315 1 10487
mp 10273 10488 2534
mp 10248 10489 2534
mp 1015 10490 2534
mp 8743 10491 9790
mp 7174 10492 2534
refl 9831
law 10494
subst 10247 9831 17 10493 10495
subst 10246 17 9831 10496 10078
subst 10086 17 9828 10243 10497
subst 9841 9844 8688 10083 10498
* 5 112
* 1 10500
* 112 379
* 5 10502
* 1 10503
* 112 1171
* 5 10505
* 1 10506
* 5 9890
* 1 10508
* 5 127
* 1 10510
* 5 2321
* 1 10512
* 127 1171
* 5 10514
* 1 10515
* 5 2473
* 1 10517
+ 10516 10518
+ 10513 10519
+ 10511 10520
+ 10509 10521
+ 10507 10522
+ 10504 10523
+ 10501 10524
= 1 9840
+ 10507 10509
+ 10504 10527
+ 10501 10528
+ 10521 10529
* 17 1171
* 5 10531
* 379 1164
* 17 10533
* 5 10534
* 17 2467
* 5 10536
+ 10535 10537
+ 10532 10538
+ 7295 10539
* 17 127
* 5 10541
* 17 2473
* 5 10543
* 127 1164
* 17 10545
* 5 10546
* 127 534
* 17 10548
* 5 10549
+ 10547 10550
+ 10544 10551
+ 10542 10552
+ 10540 10553
= 10554 1
+ 10509 10520
+ 10507 10556
+ 10504 10557
+ 10501 10558
+ 10511 10559
+ 10550 10539
+ 10547 10561
+ 10544 10562
+ 10542 10563
+ 7295 10564
= 10565 1
+ 10511 10558
+ 10501 10567
+ 7295 10563
+ 10542 10569
+ 10542 1
= 10570 10571
= 10569 1
+ 10511 10557
+ 10504 10574
+ 7295 10562
+ 10544 10576
+ 10544 1
= 10577 10578
= 10576 1
+ 10511 10556
+ 10507 10581
+ 7295 10561
+ 10547 10583
+ 10547 1
= 10584 10585
+ 10550 1
+ 7295 10587
+ 7295 1
+ 10550 10589
= 10588 10590
* 17 9890
+ 10592 8
+ 10592 1
+ 5 10594
= 10593 10595
all 10596
spec 34 10511 2534
spec 10597 10509 10598
spec 10591 10520 10599
refl 10582
law 10601
subst 10586 10581 10522 10600 10602
+ 7295 10585
+ 10547 10589
= 10604 10605
spec 10597 10507 10598
spec 10606 10556 10607
subst 10580 10582 10523 10603 10608
refl 10575
law 10610
subst 10579 10574 10523 10609 10611
+ 7295 10578
+ 10544 10589
= 10613 10614
spec 10597 10504 10598
spec 10615 10557 10616
subst 10573 10575 10524 10612 10617
refl 10568
law 10619
subst 10572 10567 10524 10618 10620
+ 7295 10571
+ 10542 10589
= 10622 10623
spec 10597 10501 10598
spec 10624 10558 10625
subst 10566 10568 10525 10621 10626
+ 10520 10529
+ 10511 10628
+ 10539 10553
+ 7295 10630
= 10631 10589
= 10630 1
+ 10509 10519
+ 10507 10634
+ 10504 10635
+ 10501 10636
+ 10513 10637
+ 10550 10538
+ 10547 10639
+ 10544 10640
+ 10542 10641
+ 10532 10642
= 10643 1
+ 10513 10636
+ 10501 10645
+ 10532 10641
+ 10542 10647
= 10648 10571
= 10647 1
+ 10513 10635
+ 10504 10651
+ 10532 10640
+ 10544 10653
= 10654 10578
= 10653 1
+ 10513 10634
+ 10507 10657
+ 10532 10639
+ 10547 10659
= 10660 10585
+ 10532 10587
+ 10532 1
+ 10550 10663
= 10662 10664
* 112 1164
* 17 10666
+ 10667 8
+ 10667 1
+ 5 10669
= 10668 10670
all 10671
spec 34 10513 2534
spec 10672 10509 10673
spec 10665 10519 10674
refl 10658
law 10676
subst 10661 10657 10556 10675 10677
+ 10532 10585
+ 10547 10663
= 10679 10680
spec 10672 10507 10673
spec 10681 10634 10682
subst 10656 10658 10557 10678 10683
refl 10652
law 10685
subst 10655 10651 10557 10684 10686
+ 10532 10578
+ 10544 10663
= 10688 10689
spec 10672 10504 10673
spec 10690 10635 10691
subst 10650 10652 10558 10687 10692
refl 10646
law 10694
subst 10649 10645 10558 10693 10695
+ 10532 10571
+ 10542 10663
= 10697 10698
spec 10672 10501 10673
spec 10699 10636 10700
subst 10644 10646 10559 10696 10701
+ 10519 10529
+ 10513 10703
+ 10538 10553
+ 10532 10705
= 10706 10663
= 10705 1
+ 10509 10518
+ 10507 10709
+ 10504 10710
+ 10501 10711
+ 10516 10712
+ 10550 10537
+ 10547 10714
+ 10544 10715
+ 10542 10716
+ 10535 10717
= 10718 1
+ 10516 10711
+ 10501 10720
+ 10535 10716
+ 10542 10722
= 10723 10571
= 10722 1
+ 10516 10710
+ 10504 10726
+ 10535 10715
+ 10544 10728
= 10729 10578
= 10728 1
+ 10516 10709
+ 10507 10732
+ 10535 10714
+ 10547 10734
= 10735 10585
+ 10535 10587
+ 10535 1
+ 10550 10738
= 10737 10739
* 527 4311
* 112 10741
* 17 10742
+ 10743 8
+ 10743 1
+ 5 10745
= 10744 10746
all 10747
spec 34 10516 2534
spec 10748 10509 10749
spec 10740 10518 10750
refl 10733
law 10752
subst 10736 10732 10634 10751 10753
+ 10535 10585
+ 10547 10738
= 10755 10756
spec 10748 10507 10749
spec 10757 10709 10758
subst 10731 10733 10635 10754 10759
refl 10727
law 10761
subst 10730 10726 10635 10760 10762
+ 10535 10578
+ 10544 10738
= 10764 10765
spec 10748 10504 10749
spec 10766 10710 10767
subst 10725 10727 10636 10763 10768
refl 10721
law 10770
subst 10724 10720 10636 10769 10771
+ 10535 10571
+ 10542 10738
= 10773 10774
spec 10748 10501 10749
spec 10775 10711 10776
subst 10719 10721 10637 10772 10777
+ 10518 10529
+ 10516 10779
+ 10537 10553
+ 10535 10781
= 10782 10738
= 10781 1
+ 10518 10528
+ 10501 10785
+ 10537 10552
+ 10542 10787
= 10788 10571
= 10787 1
+ 10518 10527
+ 10504 10791
+ 10537 10551
+ 10544 10793
= 10794 10578
= 10793 1
+ 10518 10509
+ 10507 10797
+ 10537 10550
+ 10547 10799
= 10800 10585
+ 10537 1
+ 1 10537
= 10802 10803
spec 15 10518 2534
spec 10804 10509 10805
refl 10798
law 10807
subst 10801 10797 10709 10806 10808
+ 10537 10585
+ 10547 10802
= 10810 10811
* 527 705
* 112 10813
* 17 10814
+ 10815 8
+ 10815 1
+ 5 10817
= 10816 10818
all 10819
spec 34 10518 2534
spec 10820 10507 10821
spec 10812 10509 10822
subst 10796 10798 10710 10809 10823
refl 10792
law 10825
subst 10795 10791 10710 10824 10826
+ 10537 10578
+ 10544 10802
= 10828 10829
spec 10820 10504 10821
spec 10830 10527 10831
subst 10790 10792 10711 10827 10832
refl 10786
law 10834
subst 10789 10785 10711 10833 10835
+ 10537 10571
+ 10542 10802
= 10837 10838
spec 10820 10501 10821
spec 10839 10528 10840
subst 10784 10786 10712 10836 10841
refl 10780
law 10843
subst 10783 10779 10712 10842 10844
+ 10538 1
+ 10535 10802
= 10846 10847
+ 10743 5
+ 10849 1
= 10850 10744
all 10851
spec 23 10516 2534
spec 10852 10518 10853
spec 10848 10529 10854
subst 10708 10780 10713 10845 10855
subst 10708 10713 10637 10778 10856
refl 10704
law 10858
subst 10707 10703 10637 10857 10859
+ 10539 1
+ 10532 10846
= 10861 10862
+ 10667 5
+ 10864 1
= 10865 10668
all 10866
spec 23 10513 2534
spec 10867 10519 10868
spec 10863 10529 10869
subst 10633 10704 10638 10860 10870
subst 10633 10638 10559 10702 10871
refl 10629
law 10873
subst 10632 10628 10559 10872 10874
+ 10540 1
+ 7295 10861
= 10876 10877
+ 10592 5
+ 10879 1
= 10880 10593
all 10881
spec 23 10511 2534
spec 10882 10520 10883
spec 10878 10529 10884
subst 10555 10629 10560 10875 10885
subst 10555 10560 10525 10627 10886
+ 10521 9832
+ 10540 9839
= 10889 10876
= 9839 1
+ 10501 10509
* 3138 10892
+ 10542 10550
* 9526 10894
= 10895 1
+ 10504 10507
+ 10892 10897
+ 10544 10547
+ 10894 10899
= 10900 1
+ 10509 10897
+ 10501 10902
+ 10550 10899
+ 10542 10904
= 10905 10571
= 10904 1
+ 10509 10507
+ 10504 10908
+ 10550 10547
+ 10544 10910
= 10911 10578
+ 1 10550
= 10587 10913
spec 15 10509 2534
spec 10914 10507 10915
refl 10909
law 10917
subst 10912 10908 10527 10916 10918
+ 10550 10578
+ 10544 10587
= 10920 10921
* 379 705
* 112 10923
* 17 10924
+ 10925 8
+ 10925 1
+ 5 10927
= 10926 10928
all 10929
spec 34 10509 2534
spec 10930 10504 10931
spec 10922 10507 10932
subst 10907 10909 10528 10919 10933
refl 10903
law 10935
subst 10906 10902 10528 10934 10936
+ 10894 1
+ 10542 10587
= 10938 10939
* 17 10502
+ 10941 5
+ 10942 1
+ 10941 8
= 10943 10944
all 10945
spec 23 10501 2534
spec 10946 10509 10947
spec 10940 10897 10948
subst 10901 10903 10529 10937 10949
* 51 10892
* 379 10892
+ 10951 10952
* 51 10894
* 527 10894
+ 10954 10955
= 10956 1
+ 10892 10952
+ 10894 10955
= 10959 10938
= 10955 1
* 379 10501
* 379 10509
+ 10962 10963
* 527 10542
* 527 10550
+ 10965 10966
= 10967 1
+ 10504 10963
+ 10544 10966
= 10970 10578
= 10966 1
* 379 10508
* 1 10973
* 527 10549
* 5 10975
= 10976 59
= 10975 1
* 379 9890
* 5 10979
* 527 10548
* 17 10981
= 10982 70
= 10981 1
* 10502 527
* 2473 1
* 127 7283
= 10986 10987
* 4340 1
* 379 59
= 10989 10990
all 10991
spec 86 112 2534
spec 10992 379 10993
spec 10988 527 10994
* 379 112
* 10996 527
* 527 127
* 10998 534
= 10999 8353
spec 7309 112 7310
refl 10997
law 11002
subst 11000 10996 10502 11001 11003
= 1 10999
* 10998 1
* 127 1
* 527 11007
= 11006 11008
spec 7345 112 7346
spec 11009 527 11010
subst 11005 10997 10979 11011 11003
subst 10984 10997 10985 11004 11012
subst 10984 10985 10505 10995 11013
refl 10980
law 11015
subst 10983 10979 10505 11014 11016
* 7315 9890
spec 7320 9890 7326
* 4340 9890
* 7329 10548
* 1 10548
= 11021 11022
refl 11020
law 11024
subst 11023 4340 7315 7333 11025
= 1 11021
spec 7340 9890 7347
subst 11027 11020 10973 11028 11025
subst 10978 11020 11018 11026 11029
subst 10978 11018 10980 11019 11030
subst 10978 10980 10506 11017 11031
refl 10974
law 11033
subst 10977 10973 10506 11032 11034
* 1 379
* 11036 10508
* 8373 1
* 5 7283
= 11038 11039
spec 86 1 2534
spec 85 379 11041
spec 11040 10508 11042
* 379 1
* 11044 10508
* 8381 10549
* 1 10549
= 11046 11047
spec 7309 1 7310
refl 11045
law 11050
subst 11048 11044 11036 11049 11051
= 1 11046
* 8381 1
* 527 59
= 11054 11055
spec 7345 1 7346
spec 11056 10508 11057
subst 11053 11045 10963 11058 11051
subst 10972 11045 11037 11052 11059
subst 10972 11037 10974 11043 11060
subst 10972 10974 10507 11035 11061
refl 10969
law 11063
subst 10971 10963 10507 11062 11064
+ 1 10966
= 10967 11066
= 10965 1
* 379 10500
* 1 11069
* 527 10541
* 5 11071
= 11072 59
= 11071 1
* 5 10996
* 17 10998
= 11076 70
refl 11075
law 11078
subst 11077 10996 10502 11001 11079
* 7315 112
spec 7320 112 7326
* 4340 112
* 7329 127
* 1 127
= 11084 11085
refl 11083
law 11087
subst 11086 4340 7315 7333 11088
= 1 11084
spec 7340 112 7347
subst 11090 11083 11069 11091 11088
subst 11074 11083 11081 11089 11092
subst 11074 11081 11075 11082 11093
subst 11074 11075 10503 11080 11094
refl 11070
law 11096
subst 11073 11069 10503 11095 11097
* 11036 10500
spec 11040 10500 11042
* 11044 10500
* 8381 10541
* 1 10541
= 11102 11103
refl 11101
law 11105
subst 11104 11044 11036 11049 11106
= 1 11102
spec 11056 10500 11057
subst 11108 11101 10962 11109 11106
subst 11068 11101 11099 11107 11110
subst 11068 11099 11070 11100 11111
subst 11068 11070 10504 11098 11112
refl 10964
law 11114
subst 11067 10962 10504 11113 11115
subst 10968 10969 10897 11065 11116
* 527 10571
+ 10965 7283
= 11118 11119
* 534 8
+ 7341 7282
= 11121 11122
all 11123
spec 74 379 2534
spec 11124 10501 11125
spec 11120 10509 11126
subst 10961 10964 10897 11117 11127
refl 10958
law 11129
subst 10960 10952 10897 11128 11130
+ 1 10955
= 10956 11132
= 10954 1
* 51 10501
* 51 10509
+ 11135 11136
* 51 10542
* 51 10550
+ 11138 11139
= 11140 1
+ 10501 11136
+ 10542 11139
= 11143 10571
spec 56 10509 2534
refl 11142
law 11146
subst 11144 11136 10509 11145 11147
+ 1 11139
= 11140 11149
spec 56 10501 2534
refl 11137
law 11152
subst 11150 11135 10501 11151 11153
subst 11141 11142 10892 11148 11154
* 51 10571
+ 11138 55
= 11156 11157
* 51 8
+ 734 55
= 11159 11160
all 11161
spec 74 51 2534
spec 11162 10501 11163
spec 11158 10509 11164
subst 11134 11137 10892 11155 11165
refl 10953
law 11167
subst 11133 10951 10892 11166 11168
subst 10957 10958 10898 11131 11169
spec 10034 10892 10035
subst 10896 10953 10898 11170 11171
subst 10896 10898 10529 10950 11172
* 3138 9831
* 9526 9838
= 11175 10032
= 9838 1
* 1 8373
+ 64 11178
* 11179 112
* 5 8375
+ 7299 11181
* 11182 127
= 11183 1
* 64 112
* 11178 112
+ 11185 11186
* 7299 127
* 11181 127
+ 11188 11189
= 11190 1
+ 10501 11186
+ 10542 11189
= 11193 10571
= 11189 1
* 8373 112
* 1 11196
* 8375 127
* 5 11198
= 11199 59
= 11198 1
* 5 7305
* 534 127
* 17 11203
= 11204 70
spec 8367 112 8368
refl 11202
law 11207
subst 11205 7305 9890 11206 11208
spec 8378 112 8379
subst 11201 11202 10508 11209 11210
refl 11197
law 11212
subst 11200 11196 10508 11211 11213
* 11181 1
* 5 8376
= 11215 11216
spec 85 8373 11041
spec 11217 112 11218
subst 11195 11197 10509 11214 11219
refl 11192
law 11221
subst 11194 11186 10509 11220 11222
+ 1 11189
= 11190 11224
* 7299 1
* 5 70
= 11226 11227
spec 85 5 11041
spec 11228 112 11229
refl 11187
law 11231
subst 11225 11185 10501 11230 11232
subst 11191 11192 10892 11223 11233
* 11182 1
+ 11226 11215
= 11235 11236
+ 3929 5
* 11238 1
+ 7363 59
= 11239 11240
all 11241
spec 80 64 2534
spec 11242 11178 11243
spec 11237 112 11244
subst 11184 11187 10892 11234 11245
= 9838 11085
= 9837 1
+ 5 8373
* 11249 1
+ 17 8375
* 11251 5
= 11252 1
+ 59 11038
* 8375 5
+ 69 11255
= 11256 1
+ 64 11038
+ 7299 11255
+ 7299 1
= 11259 11260
= 11255 1
* 5 7308
* 5 534
* 17 11264
= 11265 1
* 64 527
spec 11228 527 11229
* 69 534
= 11269 8353
* 1 17
= 70 11271
spec 66 5 2534
spec 11272 1 11273
refl 5255
law 11275
subst 11270 59 64 11274 11276
= 1 11269
spec 7324 1 7325
spec 84 527 11279
subst 11278 5255 11263 11280 11276
subst 11266 5255 11267 11277 11281
subst 11266 11267 11178 11268 11282
* 17 7341
= 11284 70
spec 8367 1 8368
refl 11039
law 11287
subst 11285 7283 7308 11286 11288
spec 8378 1 8379
subst 11262 11039 11263 11289 11290
subst 11262 11263 11178 11283 11291
refl 11258
law 11293
subst 11261 11038 11178 11292 11294
+ 1 11255
= 11256 11296
refl 11254
law 11298
subst 11297 59 64 11274 11299
subst 11257 11258 11179 11295 11300
* 11251 1
+ 70 8376
= 11302 11303
* 135 1
+ 253 59
= 11305 11306
all 11307
spec 80 5 2534
spec 11308 8373 11309
spec 11304 1 11310
subst 11253 11254 11179 11301 11311
= 9837 64
= 8688 1
* 9526 5
* 9596 17
= 11316 1
+ 734 8381
+ 890 8383
= 11319 1
+ 5 8381
+ 17 8383
= 11322 25
refl 11321
law 11324
subst 11323 8381 8373 8386 11325
+ 1 8383
= 11319 11327
spec 56 5 2534
refl 11318
law 11330
subst 11328 734 5 11329 11331
subst 11320 11321 11249 11326 11332
spec 10068 5 10069
subst 11317 11318 11249 11333 11334
= 8688 11271
refl 1058
law 11337
subst 11336 844 9526 9633 11338
subst 11314 11315 11249 11335 11339
refl 9830
law 11341
subst 11313 1058 11249 11340 11342
subst 11248 11250 11179 11312 11343
subst 11247 9830 11179 11344 10495
subst 11177 11180 10892 11246 11345
refl 11174
law 11347
subst 11176 9831 10892 11346 11348
* 1 9838
= 9839 11350
refl 9832
law 11352
subst 11351 578 3138 9690 11353
subst 10891 11174 10893 11349 11354
subst 10891 10893 10529 11173 11355
refl 10888
law 11357
subst 10890 9832 10529 11356 11358
+ 1 9839
= 9840 11360
= 9836 1
+ 10511 10513
* 9526 11363
+ 7295 10532
* 9596 11365
= 11366 1
+ 11363 10519
+ 11365 1
+ 7295 10663
= 11369 11370
spec 10882 10513 10883
spec 11371 10519 11372
* 51 11363
* 527 11363
+ 11374 11375
* 51 11365
* 534 11365
+ 11377 11378
= 11379 1
+ 11363 11375
+ 11365 11378
= 11382 11369
= 11378 1
+ 10518 10516
spec 10804 10516 10805
* 527 10511
* 527 10513
+ 11387 11388
* 534 7295
* 534 10532
+ 11390 11391
= 11392 1
+ 10518 11388
+ 10537 11391
= 11395 10802
= 11391 1
* 527 10512
* 1 11398
* 534 10531
* 5 11400
= 11401 59
= 11400 1
* 527 2321
* 5 11404
* 534 1171
* 17 11406
= 11407 70
= 11406 1
* 527 379
* 127 11410
* 534 527
* 379 11412
= 11413 11044
spec 8367 379 8368
refl 11411
law 11416
subst 11414 11410 1171 11415 11417
* 2473 379
* 2467 1
* 379 7282
= 11420 11421
all 11056
spec 86 127 2534
spec 11423 527 11424
spec 11422 379 11425
* 10998 379
* 534 379
* 11428 527
= 11429 7308
spec 8367 127 8368
refl 11427
law 11432
subst 11430 10998 2473 11431 11433
= 1 11429
* 11428 1
* 534 11044
= 11436 11437
spec 8398 127 8399
spec 11438 379 11439
subst 11435 11427 11404 11440 11433
subst 11409 11427 11419 11434 11441
subst 11409 11419 11411 11426 11442
subst 11409 11411 10514 11418 11443
refl 11405
law 11445
subst 11408 11404 10514 11444 11446
* 8373 2321
spec 8378 2321 8379
* 8381 2321
* 8383 1171
* 1 1171
= 11451 11452
refl 11450
law 11454
subst 11453 8381 8373 8386 11455
= 1 11451
spec 8393 2321 8400
subst 11457 11450 11398 11458 11455
subst 11403 11450 11448 11456 11459
subst 11403 11448 11405 11449 11460
subst 11403 11405 10515 11447 11461
refl 11399
law 11463
subst 11402 11398 10515 11462 11464
* 7308 10512
* 11264 1
* 5 7282
= 11467 11468
spec 85 527 11041
spec 11469 10512 11470
* 7283 10512
* 7341 10531
* 1 10531
= 11473 11474
refl 11472
law 11476
subst 11475 7283 7308 11286 11477
= 1 11473
spec 8398 1 8399
spec 7344 10512 11480
subst 11479 11472 11388 11481 11477
subst 11397 11472 11466 11478 11482
subst 11397 11466 11399 11471 11483
subst 11397 11399 10516 11465 11484
refl 11394
law 11486
subst 11396 11388 10516 11485 11487
+ 1 11391
= 11392 11489
= 11390 1
* 527 10510
* 1 11492
* 534 7294
* 5 11494
= 11495 59
= 11494 1
* 5 10998
* 17 11428
= 11499 70
refl 11498
law 11501
subst 11500 10998 2473 11431 11502
* 8373 127
spec 8378 127 8379
* 8381 127
* 8383 379
= 11507 11036
refl 11506
law 11509
subst 11508 8381 8373 8386 11510
= 1 11507
spec 8393 127 8400
subst 11512 11506 11492 11513 11510
subst 11497 11506 11504 11511 11514
subst 11497 11504 11498 11505 11515
subst 11497 11498 10517 11503 11516
refl 11493
law 11518
subst 11496 11492 10517 11517 11519
* 7308 10510
spec 11469 10510 11470
* 7283 10510
* 7341 7294
* 1 7294
= 11524 11525
refl 11523
law 11527
subst 11526 7283 7308 11286 11528
= 1 11524
spec 7344 10510 11480
subst 11530 11523 11387 11531 11528
subst 11491 11523 11521 11529 11532
subst 11491 11521 11493 11522 11533
subst 11491 11493 10518 11520 11534
refl 11389
law 11536
subst 11490 11387 10518 11535 11537
subst 11393 11394 11385 11488 11538
* 534 10589
+ 11390 7282
= 11540 11541
* 705 8
* 705 1
+ 8394 11544
= 11543 11545
all 11546
spec 74 527 2534
spec 11547 10511 11548
spec 11542 10513 11549
subst 11384 11389 11385 11539 11550
subst 11384 11385 10519 11386 11551
refl 11381
law 11553
subst 11383 11375 10519 11552 11554
+ 1 11378
= 11379 11556
= 11377 1
* 51 10511
* 51 10513
+ 11559 11560
* 51 7295
* 51 10532
+ 11562 11563
= 11564 1
+ 10511 11560
+ 7295 11563
= 11567 10589
spec 56 10513 2534
refl 11566
law 11570
subst 11568 11560 10513 11569 11571
+ 1 11563
= 11564 11573
spec 56 10511 2534
refl 11561
law 11576
subst 11574 11559 10511 11575 11577
subst 11565 11566 11363 11572 11578
* 51 10589
+ 11562 55
= 11580 11581
spec 11162 10511 11163
spec 11582 10513 11583
subst 11558 11561 11363 11579 11584
refl 11376
law 11586
subst 11557 11374 11363 11585 11587
subst 11380 11381 11368 11555 11588
spec 10068 11363 10069
subst 11367 11376 11368 11589 11590
subst 11367 11368 10521 11373 11591
* 9526 9828
* 9596 9835
= 11594 10066
= 9835 1
* 1 7315
+ 64 11597
* 11598 127
+ 7299 8349
* 11600 379
= 11601 1
* 64 127
* 11597 127
+ 11603 11604
* 8349 379
+ 7362 11606
= 11607 1
+ 10511 11604
+ 7295 11606
= 11610 10589
= 11606 1
* 7315 127
* 1 11613
* 7317 379
* 5 11615
= 11616 59
= 11615 1
* 379 127
* 5 11619
* 17 11410
= 11621 70
spec 7309 127 7310
refl 11620
law 11624
subst 11622 11619 2321 11623 11625
spec 7320 127 7326
subst 11618 11620 10512 11626 11627
refl 11614
law 11629
subst 11617 11613 10512 11628 11630
* 8349 1
* 5 7318
= 11632 11633
spec 85 7315 11041
spec 11634 127 11635
subst 11612 11614 10513 11631 11636
refl 11609
law 11638
subst 11611 11604 10513 11637 11639
+ 1 11606
= 11607 11641
spec 11228 127 11229
refl 11605
law 11644
subst 11642 11603 10511 11643 11645
subst 11608 11609 11363 11640 11646
* 11600 1
+ 11226 11632
= 11648 11649
spec 11242 11597 11243
spec 11650 127 11651
subst 11602 11605 11363 11647 11652
= 9835 11036
= 9834 1
+ 1 11036
* 5 11656
* 17 11249
= 11658 1
* 5 11036
+ 59 11660
* 17 8373
+ 69 11662
= 11663 1
+ 64 11660
+ 7299 11662
= 11666 11260
= 11662 1
* 64 379
spec 11228 379 11229
= 7287 7308
refl 1271
law 11672
subst 11671 59 64 11274 11673
= 1 7287
spec 84 379 11279
subst 11675 1271 11660 11676 11673
subst 11668 1271 11669 11674 11677
subst 11668 11669 11597 11670 11678
refl 11665
law 11680
subst 11667 11660 11597 11679 11681
+ 1 11662
= 11663 11683
refl 11661
law 11685
subst 11684 59 64 11274 11686
subst 11664 11665 11598 11682 11687
* 112 8
+ 148 253
= 11689 11690
all 11691
spec 74 5 2534
spec 11692 1 11693
spec 72 11036 11694
subst 11659 11661 11598 11688 11695
= 9834 70
= 1058 1
* 3138 1
= 11315 1
+ 55 11044
= 11318 1
+ 1 11044
= 11321 8
refl 11703
law 11705
subst 11704 11044 11036 11049 11706
+ 1 8381
= 11318 11708
spec 56 1 2534
refl 11701
law 11711
subst 11709 55 1 11710 11712
subst 11702 11703 11656 11707 11713
spec 10034 1 10035
subst 11700 11701 11656 11714 11715
= 1058 64
refl 8685
law 11718
subst 11717 578 3138 9690 11719
subst 11698 11699 11656 11716 11720
refl 9827
law 11722
subst 11697 8685 11656 11721 11723
subst 11655 11657 11598 11696 11724
subst 11654 9827 11598 11725 10242
subst 11596 11599 11363 11653 11726
refl 11593
law 11728
subst 11595 9828 11363 11727 11729
* 1 9835
= 9836 11731
refl 9829
law 11733
subst 11732 844 9526 9633 11734
subst 11362 11593 11364 11730 11735
subst 11362 11364 10521 11592 11736
refl 9833
law 11738
subst 11361 9829 10521 11737 11739
subst 9841 10888 10530 11359 11740
subst 9841 10530 10525 10887 11741
subst 10526 9833 10525 11742 11739
* 5 1171
* 1 11744
+ 11745 11178
+ 11597 11746
+ 64 11747
+ 112 127
* 11748 11749
* 17 1164
* 5 11751
+ 11752 11181
+ 8349 11753
+ 7299 11754
+ 127 379
* 11755 11756
= 11757 1
+ 10501 10511
+ 11759 10558
+ 10542 7295
+ 11761 10563
= 11762 1
+ 11761 1
= 11764 10623
spec 10946 10511 10947
spec 11765 10558 11766
subst 11763 10568 10525 10621 11767
* 64 11749
* 11747 11749
+ 11769 11770
* 7299 11756
* 11754 11756
+ 11772 11773
= 11774 1
+ 11759 11770
+ 11761 11773
= 11777 11764
= 11773 1
+ 10504 10513
+ 11780 10635
+ 10544 10532
+ 11782 10640
= 11783 1
+ 11782 1
= 11785 10689
* 112 2467
* 17 11787
+ 11788 5
+ 11789 1
+ 11788 8
= 11790 11791
all 11792
spec 23 10504 2534
spec 11793 10513 11794
spec 11786 10635 11795
subst 11784 10652 10558 10687 11796
* 11597 11749
* 11746 11749
+ 11798 11799
* 8349 11756
* 11753 11756
+ 11801 11802
= 11803 1
+ 11780 11799
+ 11782 11802
= 11806 11785
= 11802 1
+ 10507 10516
+ 11809 10709
+ 10547 10535
+ 11811 10714
= 11812 1
+ 11811 1
= 11814 10756
* 379 4311
* 112 11816
* 17 11817
+ 11818 5
+ 11819 1
+ 11818 8
= 11820 11821
all 11822
spec 23 10507 2534
spec 11823 10516 11824
spec 11815 10709 11825
subst 11813 10733 10635 10754 11826
* 11745 11749
* 11178 11749
+ 11828 11829
* 11752 11756
* 11181 11756
+ 11831 11832
= 11833 1
+ 11809 11829
+ 11811 11832
= 11836 11814
= 11832 1
* 11178 127
+ 11186 11839
* 11181 379
+ 11189 11841
= 11842 1
+ 10509 11839
+ 10550 11841
= 11845 10587
= 11841 1
* 1 11504
* 8375 379
* 5 11849
= 11850 59
= 11849 1
subst 11852 11498 10517 11503 11505
refl 11848
law 11854
subst 11851 11504 10517 11853 11855
spec 11217 127 11218
subst 11847 11848 10518 11856 11857
refl 11844
law 11859
subst 11846 11839 10518 11858 11860
+ 1 11841
= 11842 11862
refl 11840
law 11864
subst 11863 11186 10509 11220 11865
subst 11843 11844 10709 11861 11866
* 11181 128
+ 11189 11215
= 11868 11869
* 112 705
* 17 11871
* 11872 8
* 11872 5
* 11872 1
+ 11874 11875
= 11873 11876
all 11877
spec 74 11178 2534
spec 11878 112 11879
spec 11870 127 11880
subst 11838 11840 10709 11867 11881
refl 11835
law 11883
subst 11837 11829 10709 11882 11884
+ 1 11832
= 11833 11886
= 11831 1
* 11745 112
* 11745 127
+ 11889 11890
* 11752 127
* 11752 379
+ 11892 11893
= 11894 1
+ 10507 11890
+ 10547 11893
= 11897 10585
= 11893 1
* 11744 127
* 1 11900
* 11751 379
* 5 11902
= 11903 59
= 11902 1
* 1171 127
* 5 11906
* 1164 379
* 17 11908
= 11909 70
= 11908 1
* 379 2473
* 527 2467
= 11913 1
* 2321 527
* 1171 1
* 379 7283
= 11916 11917
spec 11423 379 11424
spec 11918 527 11919
* 11619 527
* 11410 534
= 11922 8353
refl 11921
law 11924
subst 11923 11619 2321 11623 11925
= 1 11922
* 11410 1
* 527 11044
= 11928 11929
spec 7345 127 7346
spec 11930 527 11931
subst 11927 11921 11912 11932 11925
subst 11914 11921 11915 11926 11933
subst 11914 11915 10514 11920 11934
* 379 10998
* 527 11428
= 11937 7283
refl 11936
law 11939
subst 11938 10998 2473 11431 11940
* 1164 1
* 527 7282
= 11942 11943
spec 7345 527 7346
spec 11944 127 11945
subst 11911 11936 11912 11941 11946
subst 11911 11912 10514 11935 11947
refl 11907
law 11949
subst 11910 11906 10514 11948 11950
* 11751 1
* 17 11942
= 11952 11953
spec 7324 1171 7325
spec 11954 127 11955
subst 11905 11907 10515 11951 11956
refl 11901
law 11958
subst 11904 11900 10515 11957 11959
* 11752 1
* 5 11952
= 11961 11962
spec 85 11744 11041
spec 11963 127 11964
subst 11899 11901 10516 11960 11965
refl 11896
law 11967
subst 11898 11890 10516 11966 11968
+ 1 11893
= 11894 11970
= 11892 1
* 11744 112
* 1 11973
* 11751 127
* 5 11975
= 11976 59
= 11975 1
* 1171 112
* 5 11979
* 1164 127
* 17 11981
= 11982 70
= 11981 1
* 379 7305
* 527 11203
= 11986 7283
refl 11985
law 11988
subst 11987 7305 9890 11206 11989
spec 11944 112 11945
subst 11984 11985 10979 11990 11991
subst 11984 10979 10505 11014 11992
refl 11980
law 11994
subst 11983 11979 10505 11993 11995
spec 11954 112 11955
subst 11978 11980 10506 11996 11997
refl 11974
law 11999
subst 11977 11973 10506 11998 12000
spec 11963 112 11964
subst 11972 11974 10507 12001 12002
refl 11891
law 12004
subst 11971 11889 10507 12003 12005
subst 11895 11896 11809 11969 12006
* 11752 128
+ 11892 11961
= 12008 12009
* 112 4311
* 17 12011
* 12012 8
* 12012 5
* 12012 1
+ 12014 12015
= 12013 12016
all 12017
spec 74 11745 2534
spec 12018 112 12019
spec 12010 127 12020
subst 11888 11891 11809 12007 12021
refl 11830
law 12023
subst 11887 11828 11809 12022 12024
subst 11834 11835 11810 11885 12025
* 11753 1
+ 11961 11215
= 12027 12028
+ 12012 5
* 12030 1
+ 12015 59
= 12031 12032
all 12033
spec 80 11745 2534
spec 12034 11178 12035
spec 12029 11749 12036
subst 11808 11830 11810 12026 12037
subst 11808 11810 10635 11827 12038
refl 11805
law 12040
subst 11807 11799 10635 12039 12041
+ 1 11802
= 11803 12043
= 11801 1
* 11597 112
+ 12046 11604
* 8349 127
+ 12048 11606
= 12049 1
+ 10504 11604
+ 10544 11606
= 12052 10578
refl 12051
law 12054
subst 12053 11604 10513 11637 12055
= 12049 11641
= 12048 1
* 1 11081
* 7317 127
* 5 12060
= 12061 59
= 12060 1
subst 12063 11075 10503 11080 11082
refl 12059
law 12065
subst 12062 11081 10503 12064 12066
spec 11634 112 11635
subst 12058 12059 10504 12067 12068
refl 12047
law 12070
subst 12057 12046 10504 12069 12071
subst 12050 12051 11780 12056 12072
* 8349 128
+ 12048 11632
= 12074 12075
* 17 9959
* 12077 8
* 12077 5
* 12077 1
+ 12079 12080
= 12078 12081
all 12082
spec 74 11597 2534
spec 12083 112 12084
spec 12076 127 12085
subst 12045 12047 11780 12073 12086
refl 11800
law 12088
subst 12044 11798 11780 12087 12089
subst 11804 11805 11781 12042 12090
* 11754 1
+ 11632 12027
= 12092 12093
+ 12077 5
* 12095 1
+ 12080 59
= 12096 12097
all 12098
spec 80 11597 2534
spec 12099 11746 12100
spec 12094 11749 12101
subst 11779 11800 11781 12091 12102
subst 11779 11781 10558 11797 12103
refl 11776
law 12105
subst 11778 11770 10558 12104 12106
+ 1 11773
= 11774 12108
= 11772 1
+ 11185 11603
+ 11188 7362
= 12112 1
+ 10501 11603
+ 10542 7362
= 12115 10571
refl 12114
law 12117
subst 12116 11603 10511 11643 12118
+ 1 7362
= 12112 12120
refl 12111
law 12122
subst 12121 11185 10501 11230 12123
subst 12113 12114 11759 12119 12124
* 7299 128
+ 11188 11226
= 12126 12127
* 3929 8
* 3929 5
+ 12130 7363
= 12129 12131
all 12132
spec 74 64 2534
spec 12133 112 12134
spec 12128 127 12135
subst 12110 12111 11759 12125 12136
refl 11771
law 12138
subst 12109 11769 11759 12137 12139
subst 11775 11776 11760 12107 12140
* 11755 1
+ 11226 12092
= 12142 12143
spec 11242 11747 11243
spec 12144 11749 12145
subst 11758 11771 11760 12141 12146
subst 11758 11760 10525 11768 12147
* 11748 1362
* 11755 1983
= 12150 12142
= 2613 2814
spec 15 127 2534
spec 12152 112 12153
refl 12149
law 12155
subst 12151 1362 11749 12154 12156
* 1 1983
= 9825 12158
= 9824 1
* 11249 11656
* 11251 11249
= 12162 1
+ 11598 11746
+ 11600 1
+ 8349 1
+ 7299 12166
= 12165 12167
+ 11238 1
+ 3929 8
= 12169 12170
all 12171
spec 23 64 2534
spec 12172 11597 12173
spec 12168 11746 12174
* 8373 11656
+ 11657 12176
* 8375 11249
+ 11658 12178
= 12179 1
+ 11598 12176
+ 11600 12178
= 12182 12165
= 12178 1
+ 11178 11745
+ 11181 1
+ 1 11181
= 12186 12187
spec 15 11178 2534
spec 12188 11745 12189
* 8373 11036
+ 11038 12191
* 8375 8373
+ 11255 12193
= 12194 1
+ 11178 12191
+ 11181 12193
= 12197 12186
= 12193 1
* 5 11452
* 5 1164
* 17 12201
= 12202 1
* 64 1171
spec 11228 1171 11229
* 59 1171
* 69 1164
* 1 1164
= 12207 12208
refl 12206
law 12210
subst 12209 59 64 11274 12211
= 1 12207
spec 84 1171 11279
subst 12213 12206 12200 12214 12211
subst 12203 12206 12204 12212 12215
subst 12203 12204 11745 12205 12216
* 527 11036
* 5 12218
* 534 8373
* 17 12220
= 12221 70
= 12220 1
* 1 11410
* 5 11412
= 12225 59
refl 12224
law 12227
subst 12226 11410 1171 11415 12228
* 7308 379
spec 11469 379 11470
* 7283 379
* 7341 527
= 12233 7308
refl 12232
law 12235
subst 12234 7283 7308 11286 12236
= 1 12233
spec 7344 379 11480
subst 12238 12232 12218 12239 12236
subst 12223 12232 12230 12237 12240
subst 12223 12230 12224 12231 12241
subst 12223 12224 11452 12229 12242
refl 12219
law 12244
subst 12222 12218 11452 12243 12245
spec 8378 11036 8379
subst 12199 12219 12200 12246 12247
subst 12199 12200 11745 12217 12248
refl 12196
law 12250
subst 12198 12191 11745 12249 12251
+ 1 12193
= 12194 12253
refl 12192
law 12255
subst 12254 11038 11178 11292 12256
subst 12195 12196 12185 12252 12257
* 8375 8
+ 11255 8376
= 12259 12260
* 11871 8
* 11871 5
* 11871 1
+ 12263 12264
= 12262 12265
all 12266
spec 74 8373 2534
spec 12267 1 12268
spec 12261 11036 12269
subst 12184 12192 12185 12258 12270
subst 12184 12185 11746 12190 12271
refl 12181
law 12273
subst 12183 12176 11746 12272 12274
+ 1 12178
= 12179 12276
refl 12177
law 12278
subst 12277 11657 11598 11696 12279
subst 12180 12181 12164 12275 12280
spec 11304 11656 11310
subst 12163 12177 12164 12281 12282
subst 12163 12164 11748 12175 12283
* 11249 8685
* 11251 1058
= 12286 11302
refl 12285
law 12288
subst 12287 8685 11656 11721 12289
* 1 1058
= 9824 12291
refl 8686
law 12293
subst 12292 1058 11249 11340 12294
subst 12160 12285 12161 12290 12295
subst 12160 12161 11748 12284 12296
refl 8687
law 12298
subst 12159 8686 11748 12297 12299
subst 9826 12149 11750 12157 12300
subst 9826 11750 10525 12148 12301
subst 9826 10525 9833 11743 12302
subst 9826 9833 8688 10499 12303
mp 8689 9823 12304
mp 8684 2534 12305
intro 12306
gen 12307
mp 7176 7177 12308
intro 12309
dne 12310
mp 8652 2534 12311
intro 12312
gen 12313
mp 7176 7177 12314
intro 12315
dne 12316
mp 8619 2534 12317
intro 12318
gen 12319
mp 7176 7177 12320
intro 12321
dne 12322
intro 12323
intro 12324
intro 12325
gen 12326
gen 12327
gen 12328
gen 12329
gen 12330
mp 2021 8594 12331
intro 12332
mp 1626 2534 2534
intro 12334
intro 12335
mp 1628 2534 12336
intro 12337
dne 12338
spec 1525 112 2534
mp 1468 12340 2534
intro 12341
mp 1527 12339 12342
= 7291 112
= 7292 127
* 127 112
* 12346 534
= 12347 379
* 11619 705
= 12349 527
* 11410 794
= 12351 1
= 1 534
= 4421 1539
imp 12354 89
all 12355
imp 12356 89
+ 1544 794
= 17 12358
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 12357 12363
imp 12364 89
imp 12365 89
imp 1536 12366
imp 12367 89
imp 12368 89
imp 748 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
= 4480 5537
imp 12378 89
all 12379
imp 12380 89
+ 5542 987
= 17 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12381 12387
imp 12388 89
imp 12389 89
imp 5535 12390
imp 12391 89
imp 12392 89
imp 748 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
= 680 5537
imp 12402 89
all 12403
imp 12404 89
+ 5542 112
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12405 12411
imp 12412 89
imp 12413 89
imp 5535 12414
imp 12415 89
imp 12416 89
imp 748 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
= 534 1
imp 12425 12426
imp 12401 12427
= 680 6349
imp 12429 89
all 12430
imp 12431 89
+ 6354 112
= 17 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 12432 12438
imp 12439 89
imp 12440 89
imp 6347 12441
imp 12442 89
imp 12443 89
imp 748 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 104
imp 7535 12453
all 12454
spec 1855 987 2534
spec 12455 527 12456
spec 12428 17 12457
mp 12377 12458 2534
mp 1564 12459 2534
refl 527
law 12461
subst 12353 527 17 12460 12462
* 11036 794
= 12464 112
= 1 527
= 4360 1574
imp 12467 89
all 12468
imp 12469 89
+ 1579 705
= 17 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 12470 12476
imp 12477 89
imp 12478 89
imp 1571 12479
imp 12480 89
imp 12481 89
imp 748 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
= 680 1539
imp 12491 89
all 12492
imp 12493 89
+ 1544 112
= 17 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12494 12500
imp 12501 89
imp 12502 89
imp 1536 12503
imp 12504 89
imp 12505 89
imp 748 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
= 527 1
imp 12514 12515
imp 12377 12516
imp 12425 104
imp 7434 12518
all 12519
spec 1855 794 2534
spec 12520 379 12521
spec 12517 5 12522
mp 12490 12523 2534
mp 1599 12524 2534
refl 379
law 12526
subst 12466 379 5 12525 12527
* 70 794
= 12529 112
= 1 379
= 1517 990
imp 12532 89
all 12533
imp 12534 89
+ 995 534
= 17 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12535 12541
imp 12542 89
imp 12543 89
imp 986 12544
imp 12545 89
imp 12546 89
imp 748 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
= 4360 1221
imp 12556 89
all 12557
imp 12558 89
+ 1226 705
= 17 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
imp 12567 89
imp 1218 12568
imp 12569 89
imp 12570 89
imp 748 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 9727 3954
imp 12579 12580
= 680 1574
imp 12582 89
all 12583
imp 12584 89
+ 1579 112
= 17 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
imp 12593 89
imp 1571 12594
imp 12595 89
imp 12596 89
imp 748 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 104
imp 1599 12606
all 12607
spec 1855 534 2534
spec 12608 127 12609
spec 12581 1 12610
mp 12555 12611 2534
imp 526 772
all 12613
all 12614
* 298 5
s 12616
= 577 12617
imp 12618 89
all 12619
imp 12620 89
* 1 12617
+ 12622 127
= 17 12623
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 12621 12628
imp 12629 89
imp 12630 89
imp 12615 12631
imp 12632 89
imp 12633 89
imp 748 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
+ 794 534
= 1528 12643
+ 1 127
+ 1 705
= 12645 12646
= 127 705
imp 12647 12648
= 2814 13
= 379 5
imp 12650 12651
all 12652
spec 46 112 2534
spec 12653 534 12654
spec 12649 794 12655
+ 987 127
= 12657 1
+ 987 705
= 1 12659
refl 12643
law 12661
subst 12660 12643 987 2534 12662
subst 12658 987 12643 12663 2534
mp 12644 12656 12664
subst 12642 112 534 12665 2534
mp 7224 12612 12666
refl 127
law 12668
subst 12531 127 1 12667 12669
subst 12530 1 127 12670 2534
subst 12465 5 379 12528 12671
subst 12352 17 527 12463 12672
intro 12673
mp 1601 2534 2534
intro 12675
intro 12676
mp 1603 2534 12677
intro 12678
dne 12679
mp 1601 12674 12680
intro 12681
mp 1084 2534 2534
intro 12683
intro 12684
mp 1603 2534 12685
intro 12686
dne 12687
mp 1084 12682 12688
intro 12689
mp 1604 2534 2534
intro 12691
intro 12692
mp 1606 2534 12693
intro 12694
dne 12695
mp 1604 12690 12696
intro 12697
mp 1599 2534 2534
intro 12699
intro 12700
mp 1606 2534 12701
intro 12702
dne 12703
mp 1599 12698 12704
intro 12705
mp 1607 2534 2534
intro 12707
intro 12708
mp 1609 2534 12709
intro 12710
dne 12711
mp 1607 12706 12712
intro 12713
mp 1564 2534 2534
intro 12715
intro 12716
mp 1609 2534 12717
intro 12718
dne 12719
mp 1564 12714 12720
intro 12721
mp 1610 2534 2534
intro 12723
intro 12724
mp 1612 2534 12725
intro 12726
dne 12727
mp 1610 12722 12728
intro 12729
mp 1529 2534 2534
intro 12731
intro 12732
mp 1612 2534 12733
intro 12734
dne 12735
mp 1529 12730 12736
intro 12737
mp 1613 12738 2534
mp 12350 2534 12739
intro 12740
gen 12741
mp 1615 2534 12742
intro 12743
dne 12744
mp 12348 2534 12745
intro 12746
gen 12747
mp 1618 2534 12748
intro 12749
dne 12750
mp 12345 2534 12751
intro 12752
gen 12753
mp 1621 2534 12754
intro 12755
dne 12756
mp 12344 2534 12757
intro 12758
gen 12759
mp 1624 12343 12760
intro 12761
dne 12762
intro 12763
intro 12764
intro 12765
intro 12766
intro 12767
gen 12768
gen 12769
gen 12770
gen 12771
gen 12772
gen 12773
gen 12774
mp 1868 12333 12775
intro 12776
= 577 8503
imp 12778 89
all 12779
imp 12780 89
+ 8508 127
= 17 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12781 12787
imp 12788 89
imp 12789 89
imp 8501 12790
imp 12791 89
imp 12792 89
imp 748 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 8528 104
imp 12801 12802
all 12803
all 12804
imp 1855 12805
all 12806
imp 1756 104
imp 1697 12808
all 12809
all 12810
ind 1855
spec 1757 5 2534
mp 1697 12813 2534
subst 3487 51 1 8489 12814
intro 12815
intro 12816
gen 12817
gen 12818
mp 12811 12812 12819
= 17 303
imp 12821 89
imp 1084 12822
imp 12823 89
imp 12824 89
all 12825
= 169 1371
imp 12827 89
all 12828
imp 12829 89
imp 12830 772
all 12831
all 12832
* 1316 5
s 12834
= 680 12835
imp 12836 89
all 12837
imp 12838 89
* 1 12835
+ 12840 112
= 17 12841
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 12839 12846
imp 12847 89
imp 12848 89
imp 12833 12849
imp 12850 89
imp 12851 89
imp 748 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
= 5 586
imp 12861 89
imp 7253 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12860 12867
spec 1826 17 2534
spec 12868 5 12869
mp 12801 12870 2534
= 17 586
imp 12872 89
imp 7253 12873
imp 12874 89
imp 12875 89
all 12876
= 577 12835
imp 12878 89
all 12879
imp 12880 89
+ 12840 127
= 17 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12881 12887
imp 12888 89
imp 12889 89
imp 12833 12890
imp 12891 89
imp 12892 89
imp 748 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
= 169 1023
imp 12902 89
all 12903
imp 12904 89
imp 12905 772
all 12906
all 12907
* 4184 5
s 12909
= 680 12910
imp 12911 89
all 12912
imp 12913 89
* 1 12910
+ 12915 112
= 17 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12914 12921
imp 12922 89
imp 12923 89
imp 12908 12924
imp 12925 89
imp 12926 89
imp 748 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
= 5 8685
imp 12936 89
imp 7174 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12935 12942
spec 1826 112 2534
spec 12943 5 12944
mp 12901 12945 2534
= 9843 1
mp 12872 2534 2534
intro 12948
intro 12949
mp 12874 2534 12950
intro 12951
dne 12952
subst 5849 17 586 12953 5851
= 9843 8685
imp 7174 3487
imp 1398 12956
imp 7750 104
imp 1050 12958
all 12959
spec 12960 5 2534
spec 12957 1 12961
= 112 583
imp 12963 89
imp 1433 12964
mp 1433 2534 2534
intro 12966
intro 12967
mp 12965 2534 12968
intro 12969
dne 12970
mp 1433 12962 12971
mp 7253 2534 2534
intro 12973
intro 12974
mp 12874 2534 12975
intro 12976
dne 12977
mp 7253 12972 12978
refl 583
law 12980
subst 12955 5 1 12979 12981
subst 12947 586 17 12954 12982
mp 12963 2534 2534
intro 12984
intro 12985
mp 12965 2534 12986
intro 12987
dne 12988
subst 2665 583 17 12983 12989
mp 5830 2534 12990
intro 12991
gen 12992
mp 12877 12946 12993
intro 12994
dne 12995
mp 37 2534 12996
intro 12997
gen 12998
mp 12826 12871 12999
intro 13000
dne 13001
intro 13002
intro 13003
gen 13004
gen 13005
intro 13006
gen 13007
mp 12807 12820 13008
mp 1856 12777 13009
intro 13010
imp 12826 89
= 112 586
imp 13013 89
imp 7253 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
s 9843
= 7 13020
imp 13021 89
all 13022
imp 13023 89
* 1 13020
+ 13025 5
= 112 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13024 13031
imp 13032 89
imp 13033 89
all 13034
= 379 333
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 322 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
all 13045
spec 350 5 2534
spec 13046 1 13047
spec 348 112 13048
= 127 8685
imp 13050 89
imp 7174 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
spec 13054 1 2534
= 127 741
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 739 13062
imp 13063 89
= 527 333
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 322 13069
imp 13070 89
= 527 764
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 762 13076
imp 13077 89
imp 13071 13078
imp 1054 13079
all 13080
all 13081
= 169 1059
imp 13083 89
all 13084
imp 13085 89
+ 1064 17
= 127 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13086 13092
imp 13093 89
imp 13094 89
imp 13082 13095
imp 13096 89
imp 13097 89
imp 13064 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
spec 7251 17 2534
* 756 127
s 13105
= 755 13106
imp 13107 89
all 13108
imp 13109 89
* 1 13106
+ 13111 753
= 379 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13110 13117
imp 13118 89
imp 818 13119
imp 1786 13120
all 13121
all 13122
imp 13123 13034
imp 13124 89
imp 13125 89
imp 904 13126
imp 13127 89
spec 13101 5 2534
mp 904 2534 2534
= 7 399
imp 13131 89
all 13132
imp 13133 89
* 1 399
+ 13135 5
= 527 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
+ 12617 1
* 4705 379
s 13145
= 13144 13146
imp 13147 89
all 13148
imp 13149 89
* 1 13146
+ 13151 12616
= 527 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
imp 13143 13159
imp 5624 13160
* 756 527
s 13162
= 755 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 753
= 534 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
imp 543 13176
imp 12905 13177
all 13178
spec 13179 5 2534
spec 13161 1 13180
= 680 5
imp 13182 89
all 13183
imp 13184 89
imp 4014 13185
imp 5592 13186
imp 108 4098
imp 2631 13188
all 13189
spec 125 6 2534
spec 13190 527 13191
spec 13187 844 13192
mp 1786 13193 2534
spec 102 527 2534
mp 3996 13194 13195
mp 8498 13181 13196
mp 818 13197 2534
intro 13198
intro 13199
gen 13200
gen 13201
mp 13123 2534 13202
mp 13033 13203 2534
intro 13204
mp 13125 13130 13205
intro 13206
mp 13128 13129 13207
intro 13208
mp 13103 13104 13209
intro 13210
mp 7253 2534 13211
+ 1791 1
* 1133 17
s 13214
= 13213 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 1790
= 112 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
= 577 13215
imp 13229 89
all 13230
imp 13231 89
+ 13220 127
= 112 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13232 13238
imp 13239 89
* 1316 112
s 13241
= 923 13242
imp 13243 89
all 13244
imp 13245 89
* 1 13242
+ 13247 379
= 127 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13246 13253
imp 13254 89
= 7 13242
imp 13256 89
all 13257
imp 13258 89
+ 13247 5
= 127 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
imp 13267 2665
imp 13255 13268
* 4184 127
s 13270
= 169 13271
imp 13272 89
all 13273
imp 13274 89
* 1 13271
+ 13276 17
= 379 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13275 13282
imp 13283 89
= 7 13271
imp 13285 89
all 13286
imp 13287 89
+ 13276 5
= 379 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13288 13294
imp 13295 89
imp 13296 104
imp 13284 13297
all 13298
= 169 399
imp 13300 89
all 13301
imp 13302 89
+ 13135 17
= 527 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13303 13309
imp 13310 89
imp 13143 104
imp 13311 13312
all 13313
all 13314
= 534 477
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 475 13320
imp 13321 89
= 534 632
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 631 13327
imp 13328 89
imp 13329 104
imp 13322 13330
all 13331
all 13332
all 13333
spec 645 17 2534
spec 13334 5 13335
spec 13315 576 13336
spec 13299 112 13337
spec 13269 586 13338
mp 13240 13339 2534
= 923 578
imp 13341 89
all 13342
imp 13343 89
= 1159 844
imp 13345 89
all 13346
imp 13347 89
s 9846
= 7 13349
imp 13350 89
all 13351
imp 13352 89
* 1 13349
+ 13354 5
= 127 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13353 13360
imp 13361 89
+ 1059 1
= 13363 13242
imp 13364 89
all 13365
imp 13366 89
+ 13247 1058
= 127 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 13362 13375
imp 13348 13376
imp 8498 13120
all 13378
spec 13379 127 2534
spec 13377 1 13380
spec 92 576 2534
mp 13344 13381 13382
mp 13033 13383 2534
mp 13228 13340 13384
mp 13013 13212 13385
intro 13386
mp 13016 13057 13387
intro 13388
mp 13056 2534 13389
intro 13390
gen 13391
mp 13035 13049 13392
intro 13393
dne 13394
intro 13395
mp 1770 2534 2534
intro 13397
intro 13398
mp 1772 2534 13399
intro 13400
dne 13401
mp 1770 13396 13402
intro 13403
mp 851 2534 2534
intro 13405
intro 13406
mp 1772 2534 13407
intro 13408
dne 13409
mp 851 13404 13410
intro 13411
mp 1773 2534 2534
intro 13413
intro 13414
mp 1775 2534 13415
intro 13416
dne 13417
mp 1773 13412 13418
intro 13419
mp 748 2534 2534
intro 13421
intro 13422
mp 1775 2534 13423
intro 13424
dne 13425
mp 748 13420 13426
intro 13427
mp 1776 13428 2534
mp 13019 2534 13429
intro 13430
gen 13431
mp 1778 2534 13432
intro 13433
dne 13434
mp 13012 2534 13435
intro 13436
gen 13437
mp 1781 2534 13438
intro 13439
dne 13440
intro 13441
gen 13442
gen 13443
mp 1827 13011 13444
intro 13445
= 577 891
imp 13447 89
all 13448
imp 13449 89
+ 896 127
= 112 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13450 13456
imp 13457 89
imp 916 2757
imp 13458 13459
= 169 2299
imp 13461 89
all 13462
imp 13463 89
+ 2304 17
= 127 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
= 7 2299
imp 13473 89
all 13474
imp 13475 89
+ 2304 5
= 127 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 13476 13482
imp 13483 89
imp 13484 104
imp 13472 13485
all 13486
= 527 477
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 475 13492
imp 13493 89
= 527 632
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 631 13499
imp 13500 89
imp 13501 104
imp 13494 13502
all 13503
all 13504
all 13505
spec 645 5 2534
spec 13506 1 13507
spec 643 0 13508
spec 13487 17 13509
spec 13460 51 13510
mp 1744 13511 2534
mp 748 13512 2534
intro 13513
mp 1744 2534 2534
intro 13515
intro 13516
mp 1746 2534 13517
intro 13518
dne 13519
mp 1744 13514 13520
intro 13521
mp 775 2534 2534
intro 13523
intro 13524
mp 1746 2534 13525
intro 13526
dne 13527
mp 775 13522 13528
intro 13529
mp 1747 2534 2534
intro 13531
intro 13532
mp 1749 2534 13533
intro 13534
dne 13535
mp 1747 13530 13536
intro 13537
mp 1749 2534 13423
intro 13539
dne 13540
mp 748 13538 13541
intro 13542
mp 1750 13543 2534
mp 2627 2534 13544
intro 13545
gen 13546
mp 1752 2534 13547
intro 13548
dne 13549
mp 2596 2534 13550
intro 13551
gen 13552
mp 1755 2534 13553
intro 13554
dne 13555
intro 13556
gen 13557
mp 1758 13446 13558
intro 13559
imp 204 89
spec 574 1 2534
spec 573 5 13562
mp 13561 13563 2534
mp 186 2534 13564
intro 13565
dne 13566
intro 13567
gen 13568
gen 13569
mp 1732 13560 13570
intro 13571
* 55 51
= 13573 1
+ 0 5
= 13575 5
+ 0 17
= 13577 17
= 13573 5
imp 4033 1646
imp 1492 1706
imp 13581 89
imp 13582 89
imp 4039 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 4038 13597
imp 13598 89
imp 13580 13599
imp 13600 89
imp 13579 13601
imp 1816 13602
imp 787 13603
imp 1851 13604
imp 13578 13605
= 1648 112
imp 4064 1646
imp 1015 1706
imp 13609 89
imp 13610 89
imp 4070 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 4069 13625
imp 13626 89
imp 13608 13627
imp 13628 89
imp 1699 13629
imp 1084 13630
imp 1697 13631
imp 6907 13632
imp 13607 13633
all 13634
= 2812 127
= 923 0
imp 13637 89
all 13638
imp 13639 89
imp 13640 1646
= 2 379
imp 13642 89
all 13643
imp 13644 89
= 1648 705
imp 1246 1706
imp 13647 89
imp 13648 89
imp 13646 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13645 13663
imp 13664 89
imp 13641 13665
imp 13666 89
imp 1699 13667
imp 7253 13668
imp 1697 13669
imp 1673 13670
imp 13636 13671
all 13672
all 13673
= 1159 0
imp 13675 89
all 13676
imp 13677 89
imp 13678 1646
= 2 527
imp 13680 89
all 13681
imp 13682 89
= 1648 794
imp 3198 1706
imp 13685 89
imp 13686 89
imp 13684 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13683 13701
imp 13702 89
imp 13679 13703
imp 13704 89
imp 1699 13705
imp 1084 13706
imp 1697 13707
imp 1398 13708
imp 2262 13709
all 13710
all 13711
all 13712
= 1517 0
imp 13714 89
all 13715
imp 13716 89
imp 13717 1180
= 2 534
imp 13719 89
all 13720
imp 13721 89
= 1648 987
imp 1697 1605
imp 13724 89
imp 13725 89
imp 1564 13726
imp 13727 89
imp 13728 89
imp 13723 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13722 13743
imp 13744 89
imp 13718 13745
imp 13746 89
imp 1086 13747
imp 1084 13748
imp 1697 13749
imp 1492 13750
imp 4039 13751
all 13752
all 13753
all 13754
all 13755
spec 7118 0 7119
spec 13756 51 13757
spec 13713 5 13758
spec 13674 1 13759
spec 13635 51 13760
spec 13606 1 13761
spec 3 5 2534
mp 13576 13762 13763
mp 843 13764 2534
mp 787 13765 2534
mp 843 13766 2534
* 734 51
= 13768 1
= 13768 52
refl 13573
law 13771
subst 13770 55 1 11710 13772
subst 13769 52 1 7135 13773
mp 13574 13767 13774
mp 4641 2534 13775
intro 13776
gen 13777
mp 887 6869 13778
intro 13779
dne 13780
gen 13781
mp 1728 13572 13782
intro 13783
spec 181 527 2534
= 4360 5
imp 13786 89
all 13787
imp 13788 89
imp 4004 13789
imp 6175 13790
= 4421 17
imp 13792 89
all 13793
imp 13794 89
= 4421 5
imp 13796 89
all 13797
imp 13798 89
imp 108 13799
imp 13795 13800
all 13801
spec 125 844 2534
spec 13802 379 13803
spec 13791 527 13804
mp 1521 13805 2534
mp 1527 13806 12342
mp 7042 13785 13807
intro 13808
dne 13809
intro 13810
mp 1522 2534 13811
+ 705 527
= 13813 794
imp 7750 5942
imp 13815 89
imp 13816 89
imp 5148 13817
imp 13818 89
imp 13819 89
imp 3198 13820
imp 13821 89
imp 13822 89
imp 13814 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
spec 1623 112 2534
+ 534 379
= 13836 705
= 1517 1221
imp 13838 89
all 13839
imp 13840 89
+ 1226 534
= 17 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13841 13847
imp 13848 89
imp 13849 89
imp 1218 13850
imp 13851 89
imp 13852 89
imp 748 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 10123 89
imp 7174 13862
imp 13863 89
imp 13864 89
imp 1270 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13870 89
imp 13837 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
spec 13832 17 2534
= 5326 534
= 1159 990
imp 13882 89
all 13883
imp 13884 89
+ 995 527
= 17 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 89
imp 986 13894
imp 13895 89
imp 13896 89
imp 748 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 10115 89
imp 7253 13906
imp 13907 89
imp 13908 89
imp 1492 13909
imp 13910 89
imp 13911 89
imp 13905 13912
imp 13913 89
imp 13914 89
imp 13881 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
spec 13877 5 2534
spec 13918 1 2534
mp 1468 2534 2534
mp 1492 2534 2534
mp 1516 2534 2534
mp 1086 12683 2534
intro 13926
mp 1089 13925 13927
intro 13928
mp 2031 13924 13929
intro 13930
mp 2034 13923 13931
intro 13932
mp 2037 13922 13933
intro 13934
mp 13920 13921 13935
intro 13936
mp 13879 13880 13937
intro 13938
mp 13834 13835 13939
intro 13940
intro 13941
mp 1626 13812 13942
intro 13943
intro 13944
intro 13945
intro 13946
intro 13947
intro 13948
gen 13949
gen 13950
gen 13951
gen 13952
gen 13953
gen 13954
gen 13955
mp 1641 13784 13956
intro 13957
intro 4863
mp 1361 2534 13959
spec 181 5 2534
imp 108 13185
imp 2028 13962
spec 13190 1 13191
spec 13963 5 13964
mp 186 13965 2534
mp 204 13966 2534
mp 2415 13961 13967
intro 13968
dne 13969
intro 13970
mp 1460 13960 13971
intro 13972
intro 13973
gen 13974
gen 13975
mp 1466 13958 13976
intro 13977
imp 287 279
spec 206 5 2534
spec 13979 1 13980
mp 200 13981 2534
imp 2456 89
all 13983
imp 13984 89
spec 13983 1 2534
intro 2534
mp 1350 2534 13987
mp 117 2534 2534
intro 13989
dne 13990
intro 13991
mp 1351 13988 13992
intro 13993
mp 1354 13986 13994
intro 13995
mp 13985 2534 13996
intro 13997
gen 13998
mp 203 13982 13999
intro 14000
dne 14001
mp 1357 2534 14002
intro 14003
+ 1 0
= 14005 5
imp 204 14006
imp 108 1360
imp 14008 89
imp 14007 14009
imp 14010 89
spec 1355 0 2534
= 6872 1
spec 214 1 2534
spec 213 5 14014
mp 204 14015 2534
mp 108 14016 2534
add0 1
law 14018
subst 14013 1 5 14017 14019
intro 14020
mp 14007 2534 14021
mp 14008 14022 13959
intro 14023
mp 14011 14012 14024
intro 14025
mp 1357 2534 14026
intro 14027
mp 200 14004 14028
intro 14029
dne 14030
gen 14031
gen 14032
mp 1359 13978 14033
intro 14034
s 363
+ 14036 1
= 14037 1318
imp 14038 89
all 14039
imp 14040 89
+ 1323 363
= 987 14042
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 14041 14047
imp 14048 89
= 169 4186
imp 14050 89
all 14051
imp 14052 89
+ 4191 17
= 937 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14053 14059
imp 14060 89
imp 4211 104
imp 14061 14062
spec 4244 1 4297
spec 14063 69 14064
mp 1331 14065 2534
= 3138 1165
imp 4316 14067
imp 4323 3146
imp 14069 89
imp 14068 14070
imp 14071 89
= 1170 534
imp 3154 14073
imp 3160 1180
imp 14075 89
imp 14074 14076
imp 14077 89
imp 5933 191
imp 3198 5151
imp 14080 89
imp 14081 89
imp 5939 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 5938 14096
imp 14097 89
imp 14079 14098
imp 14099 89
= 577 3970
imp 14101 89
all 14102
imp 14103 89
+ 3975 127
= 937 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14104 14110
imp 14111 89
= 4159 4186
imp 14113 89
all 14114
imp 14115 89
+ 4191 4157
= 937 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14112 14124
imp 14100 14125
imp 14078 14126
imp 14072 14127
imp 4310 14128
= 9526 4312
imp 4370 14130
imp 4377 7469
imp 14132 89
imp 14131 14133
imp 14134 89
= 3138 705
imp 3277 14136
imp 3284 3146
imp 14138 89
imp 14137 14139
imp 14140 89
imp 1521 191
imp 1599 1090
imp 14143 89
imp 14144 89
imp 1564 14145
imp 14146 89
imp 14147 89
imp 1529 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 1527 14162
imp 14163 89
imp 14142 14164
imp 14165 89
imp 14166 4415
imp 14141 14167
imp 14135 14168
imp 4364 14169
all 14170
= 9596 4366
imp 4431 14172
imp 4438 7604
imp 14174 89
imp 14173 14175
imp 14176 89
imp 5525 191
imp 5562 1093
imp 14179 89
imp 14180 89
imp 5527 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 2777 14195
imp 14196 89
imp 14178 14197
imp 14198 89
imp 14199 4473
imp 3360 14200
imp 14177 14201
imp 4425 14202
all 14203
all 14204
spec 4554 127 4555
spec 14205 112 14206
spec 14171 17 14207
spec 14129 5 14208
mp 1163 14209 2534
mp 1184 14210 2534
mp 1199 14211 2534
mp 1300 14212 2534
mp 1315 14213 2534
mp 14049 14066 14214
intro 14215
intro 14216
intro 14217
intro 14218
intro 14219
intro 14220
intro 14221
gen 14222
gen 14223
gen 14224
gen 14225
gen 14226
gen 14227
gen 14228
gen 14229
gen 14230
gen 14231
mp 1349 14035 14232
intro 14233
= 169 3712
imp 14235 89
all 14236
imp 14237 89
+ 3717 17
= 379 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 3725 104
imp 14246 14247
all 14248
spec 13315 0 13336
spec 14249 1 14250
spec 13486 51 14251
mp 916 14252 2534
mp 904 14253 2534
intro 14254
intro 14255
gen 14256
gen 14257
gen 14258
mp 922 14234 14259
intro 14260
imp 1782 89
all 14262
imp 14263 89
imp 888 14264
all 14265
imp 1756 89
all 14267
imp 14268 89
ind 888
spec 14267 51 2534
mp 787 14271 2534
intro 14272
mp 14269 14270 14273
imp 8528 89
all 14275
imp 14276 89
spec 14275 58 2534
* 578 112
s 14279
+ 14280 1
= 14281 8503
imp 14282 89
all 14283
imp 14284 89
+ 8508 14279
= 17 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14285 14291
imp 14292 89
imp 14293 89
imp 8501 14294
imp 14295 89
imp 14296 89
imp 748 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 1816 14305
spec 884 5 2534
spec 14306 1 14307
mp 843 14308 2534
mp 882 14278 14309
intro 14310
mp 14277 2534 14311
intro 14312
gen 14313
mp 887 2534 14314
intro 14315
dne 14316
intro 14317
gen 14318
mp 14266 14274 14319
mp 889 14261 14320
intro 14321
* 578 127
s 14323
+ 14324 1
= 14325 8503
imp 14326 89
all 14327
imp 14328 89
+ 8508 14323
= 17 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14329 14335
imp 14336 89
imp 14337 89
imp 8501 14338
imp 14339 89
imp 14340 89
imp 748 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
* 844 379
s 14350
+ 14351 1
= 14352 12835
imp 14353 89
all 14354
imp 14355 89
+ 12840 14350
= 17 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14356 14362
imp 14363 89
imp 14364 89
imp 12833 14365
imp 14366 89
imp 14367 89
imp 748 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 2400 340
imp 12830 14377
all 14378
all 14379
imp 14380 89
imp 14364 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 543 340
imp 12905 14389
all 14390
all 14391
imp 14392 89
imp 12923 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
* 298 17
= 794 707
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 704 14407
imp 14408 89
imp 14409 340
imp 698 14410
all 14411
all 14412
imp 14413 89
imp 694 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
all 14422
all 14423
spec 730 5 2534
spec 14424 1 14425
spec 728 298 14426
spec 14401 14402 14427
* 1406 527
s 14429
+ 14430 1
= 14431 12910
imp 14432 89
all 14433
imp 14434 89
+ 12915 14429
= 17 14436
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 14435 14441
imp 14442 89
imp 14443 89
imp 12908 14444
imp 14445 89
imp 14446 89
imp 748 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
* 1371 534
s 14456
+ 14457 1
= 14458 5735
imp 14459 89
all 14460
imp 14461 89
+ 5740 14456
= 17 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14462 14468
imp 14469 89
imp 14470 89
imp 5733 14471
imp 14472 89
imp 14473 89
imp 748 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
= 112 741
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 739 14487
imp 14488 89
= 379 764
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 762 14494
imp 14495 89
imp 13042 14496
imp 12905 14497
all 14498
all 14499
= 112 14436
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14435 14505
imp 14506 89
imp 14507 89
imp 14500 14508
imp 14509 89
imp 14510 89
imp 14489 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
spec 14480 5 2534
spec 14514 1 2534
= 231 844
imp 14519 89
all 14520
imp 14521 89
= 231 1406
imp 14523 89
all 14524
imp 14525 89
imp 3725 916
imp 14526 14527
spec 14379 0 2534
spec 14528 51 14529
spec 235 379 2534
mp 14522 14530 14531
mp 2312 14532 2534
mp 748 2534 14533
= 5 534
imp 14535 89
= 755 3692
imp 14537 89
all 14538
imp 14539 89
+ 3697 753
= 527 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
= 5716 1371
imp 14549 89
all 14550
imp 14551 89
= 4706 1023
imp 14553 89
all 14554
imp 14555 89
* 4705 527
s 14557
= 7 14558
imp 14559 89
all 14560
imp 14561 89
* 1 14558
+ 14563 5
= 534 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14562 14569
imp 14570 89
* 4705 127
s 14572
= 7 14573
imp 14574 89
all 14575
imp 14576 89
* 1 14573
+ 14578 5
= 379 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14577 14584
imp 14585 89
imp 14571 14586
imp 14556 14587
imp 714 2400
imp 5730 14589
all 14590
spec 14591 6 2534
spec 14588 58 14592
= 4706 6
imp 14594 89
all 14595
imp 14596 89
imp 13185 14597
spec 175 6 2534
spec 14598 534 14599
mp 1054 14600 2534
mp 14552 14593 14601
= 680 794
imp 14603 89
all 14604
imp 14605 89
= 13144 14558
imp 14607 89
all 14608
imp 14609 89
+ 14563 12616
= 534 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14610 14616
imp 14617 89
imp 3873 14618
imp 14606 14619
* 756 534
s 14621
= 755 14622
imp 14623 89
all 14624
imp 14625 89
* 1 14622
+ 14627 753
= 705 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14626 14633
imp 14634 89
imp 714 14635
imp 1367 14636
all 14637
spec 14638 5 2534
spec 14620 1 14639
mp 1054 14640 2534
all 14591
imp 2131 804
all 14643
all 14644
= 680 1023
imp 14646 89
all 14647
imp 14648 89
imp 639 3873
imp 14649 14650
imp 14645 14651
* 168 794
s 14653
= 7 14654
imp 14655 89
all 14656
imp 14657 89
* 1 14654
+ 14659 5
= 987 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14658 14665
imp 14666 89
imp 14667 714
imp 1885 14668
all 14669
all 14670
imp 2400 714
imp 5730 14672
imp 14671 14673
all 14674
* 168 987
s 14676
= 7 14677
imp 14678 89
all 14679
imp 14680 89
* 1 14677
+ 14682 5
= 937 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14681 14688
imp 14689 89
imp 14690 803
imp 526 14691
all 14692
all 14693
imp 543 803
imp 811 14695
imp 14694 14696
all 14697
all 14698
* 168 937
s 14700
= 7 14701
imp 14702 89
all 14703
imp 14704 89
* 1 14701
+ 14706 5
= 929 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14705 14712
imp 14713 89
= 987 536
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 533 14719
imp 14720 89
imp 14714 14721
imp 526 14722
all 14723
all 14724
= 705 658
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 656 14730
imp 14731 89
imp 14732 14667
imp 811 14733
imp 14725 14734
all 14735
all 14736
all 14737
* 168 929
s 14739
= 7 14740
imp 14741 89
all 14742
imp 14743 89
* 1 14740
+ 14745 5
= 924 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14744 14751
imp 14752 89
imp 14753 543
imp 526 14754
all 14755
all 14756
imp 818 14690
imp 811 14758
imp 14757 14759
all 14760
all 14761
all 14762
all 14763
= 1115 796
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 793 14769
imp 14770 89
imp 14771 543
imp 526 14772
all 14773
all 14774
= 929 536
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 533 14780
imp 14781 89
imp 818 14782
imp 811 14783
imp 14775 14784
all 14785
all 14786
all 14787
all 14788
all 14789
spec 827 379 2534
spec 14790 127 14791
spec 14764 112 14792
spec 14738 17 14793
spec 14699 1406 14794
spec 14675 5 14795
spec 14652 1 14796
mp 14642 14797 2534
mp 12830 14798 2534
mp 340 14799 2534
mp 2400 14641 14800
mp 14548 14602 14801
intro 14802
= 25 705
imp 14804 89
all 14805
imp 14806 89
imp 3487 89
imp 14808 13185
imp 121 14809
spec 210 5 2534
spec 14810 534 14811
= 680 6
imp 14813 89
all 14814
imp 14815 89
imp 14816 121
spec 267 5 2534
spec 14817 534 14818
mp 12830 14819 2534
mp 14807 14812 14820
mp 14536 14821 2534
mp 1054 14803 14822
mp 771 2534 14823
intro 14824
* 6 17
s 14826
+ 14827 1
s 6
* 14829 127
s 14830
= 14828 14831
imp 14832 89
all 14833
imp 14834 89
* 1 14831
+ 14836 14826
= 379 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14835 14842
imp 14843 89
subst 6541 5 534 2534 6709
+ 1025 1
* 2135 127
s 14847
= 14846 14848
imp 14849 89
all 14850
imp 14851 89
* 1 14848
+ 14853 1024
= 379 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14852 14859
imp 14860 89
= 7 8691
imp 14862 89
all 14863
imp 14864 89
* 1 8691
+ 14866 5
= 127 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14865 14872
imp 14873 89
= 1517 8691
imp 14875 89
all 14876
imp 14877 89
+ 14866 534
= 127 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
= 4360 8718
imp 14887 89
all 14888
imp 14889 89
* 1 8718
+ 14891 705
= 379 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
= 7 8718
imp 14900 89
all 14901
imp 14902 89
+ 14891 5
= 379 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
imp 14911 12426
imp 14899 14912
= 169 8745
imp 14914 89
all 14915
imp 14916 89
* 1 8745
+ 14918 17
= 527 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
= 7 8745
imp 14927 89
all 14928
imp 14929 89
+ 14918 5
= 527 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14930 14936
imp 14937 89
imp 14938 104
imp 14926 14939
all 14940
= 169 3860
imp 14942 89
all 14943
imp 14944 89
+ 3865 17
= 534 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
imp 3873 104
imp 14953 14954
all 14955
all 14956
= 705 477
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 475 14962
imp 14963 89
= 705 632
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 631 14969
imp 14970 89
imp 14971 104
imp 14964 14972
all 14973
all 14974
all 14975
spec 645 112 2534
spec 14976 17 14977
spec 14957 534 14978
spec 14941 527 14979
spec 14913 1 14980
* 1371 379
s 14982
= 1517 14983
imp 14984 89
all 14985
imp 14986 89
* 1 14983
+ 14988 534
= 527 14989
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 14987 14994
imp 14995 89
= 4360 1371
imp 14997 89
all 14998
imp 14999 89
= 4421 1023
imp 15001 89
all 15002
imp 15003 89
* 1023 527
s 15005
= 7 15006
imp 15007 89
all 15008
imp 15009 89
* 1 15006
+ 15011 5
= 534 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15010 15017
imp 15018 89
imp 15019 14911
imp 15004 15020
spec 14591 534 2534
spec 15021 527 15022
spec 92 1406 2534
mp 15000 15023 15024
mp 14996 15025 2534
mp 14886 14981 15026
= 169 440
imp 15028 89
all 15029
imp 15030 89
* 1 440
+ 15032 17
= 379 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
subst 15040 5 534 2534 2534
mp 14874 15027 15041
subst 14861 527 1 15042 2534
subst 14844 534 5 14845 15043
mp 771 2534 15044
intro 15045
mp 14536 14825 15046
intro 15047
dne 15048
intro 15049
intro 15050
gen 15051
gen 15052
mp 12833 2534 15053
mp 14364 15054 2534
intro 15055
mp 14367 14534 15056
intro 15057
mp 14370 14518 15058
intro 15059
mp 14516 14517 15060
intro 15061
intro 15062
mp 14380 2534 2534
intro 15064
intro 15065
mp 14382 2534 15066
intro 15067
dne 15068
mp 14380 15063 15069
intro 15070
mp 14364 2534 2534
intro 15072
intro 15073
mp 14382 2534 15074
intro 15075
dne 15076
mp 14364 15071 15077
intro 15078
mp 14383 15079 2534
mp 14482 2534 15080
intro 15081
gen 15082
mp 14385 2534 15083
intro 15084
dne 15085
mp 14455 2534 15086
intro 15087
gen 15088
mp 14388 14428 15089
intro 15090
dne 15091
intro 15092
mp 694 2534 2534
intro 15094
intro 15095
mp 833 2534 15096
intro 15097
dne 15098
mp 694 15093 15099
intro 15100
mp 831 2534 2534
intro 15102
intro 15103
mp 833 2534 15104
intro 15105
dne 15106
mp 831 15101 15107
intro 15108
mp 834 2534 2534
intro 15110
intro 15111
mp 836 2534 15112
intro 15113
dne 15114
mp 834 15109 15115
intro 15116
mp 836 2534 13423
intro 15118
dne 15119
mp 748 15117 15120
intro 15121
mp 837 15122 2534
mp 14376 2534 15123
intro 15124
gen 15125
mp 839 2534 15126
intro 15127
dne 15128
mp 14349 2534 15129
intro 15130
gen 15131
mp 842 2534 15132
intro 15133
dne 15134
intro 15135
gen 15136
gen 15137
mp 885 14322 15138
intro 15139
imp 3824 89
all 15141
imp 803 89
all 15143
imp 15144 89
= 987 333
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 322 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
all 15155
spec 350 527 2534
spec 15156 379 15157
spec 15145 5 15158
* 576 705
s 15160
= 7 15161
imp 15162 89
all 15163
imp 15164 89
* 1 15161
+ 15166 5
= 794 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15165 15172
imp 15173 89
* 576 527
s 15175
= 169 15176
imp 15177 89
all 15178
imp 15179 89
* 1 15176
+ 15181 17
= 534 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15180 15187
imp 15188 89
= 7 15176
imp 15190 89
all 15191
imp 15192 89
+ 15181 5
= 534 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 104
imp 15189 15202
* 578 534
s 15204
= 169 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 17
= 705 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
= 7 15205
imp 15219 89
all 15220
imp 15221 89
+ 15210 5
= 705 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 104
imp 15218 15231
all 15232
* 298 705
s 15234
= 169 15235
imp 15236 89
all 15237
imp 15238 89
* 1 15235
+ 15240 17
= 794 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 15239 15246
imp 15247 89
= 7 15235
imp 15249 89
all 15250
imp 15251 89
+ 15240 5
= 794 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 104
imp 15248 15261
all 15262
all 15263
= 987 477
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 475 15269
imp 15270 89
= 987 632
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 631 15276
imp 15277 89
imp 15278 104
imp 15271 15279
all 15280
all 15281
all 15282
spec 645 379 2534
spec 15283 127 15284
spec 15264 17 15285
spec 15233 1 15286
spec 15203 5 15287
imp 15174 15201
imp 1879 15289
imp 698 14668
all 15291
spec 15292 17 2534
spec 15290 1 15293
mp 2125 15294 2534
mp 3824 15295 2534
mp 13143 15288 15296
mp 13311 15297 2534
subst 15174 1 5 15298 2534
mp 3812 2534 15299
intro 15300
gen 15301
mp 15142 15159 15302
intro 15303
dne 15304
intro 15305
intro 15306
intro 15307
gen 15308
gen 15309
gen 15310
gen 15311
gen 15312
gen 15313
gen 15314
mp 828 15140 15315
intro 15316
= 51 741
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 739 15322
imp 15323 89
= 51 333
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 322 15329
imp 15330 89
= 51 764
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 762 15336
imp 15337 89
imp 15331 15338
imp 752 15339
all 15340
all 15341
imp 15324 89
imp 15342 15343
imp 15344 89
imp 15345 89
imp 15324 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
spec 785 51 2534
* 51 51
s 15353
= 733 15354
imp 15355 89
all 15356
imp 15357 89
* 1 15354
+ 15359 51
= 51 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15358 15365
imp 15366 89
* 168 51
s 15368
= 7 15369
imp 15370 89
all 15371
imp 15372 89
* 1 15369
+ 15374 5
= 51 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15373 15380
imp 15381 89
* 756 51
s 15383
= 755 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 753
= 51 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
imp 15382 15397
imp 752 15398
all 15399
all 15400
imp 15367 89
imp 15401 15402
imp 15403 89
imp 15404 89
imp 15367 15405
imp 15406 89
spec 15349 51 2534
+ 732 0
= 15409 15354
spec 15356 0 2534
= 15409 1
+ 51 51
= 1 15354
= 15354 1
= 1 15413
= 15413 1
+ 51 0
s 15418
= 15419 193
refl 15419
law 15421
subst 15420 15418 51 6730 15422
addS 51 0
law 15424
subst 15417 15419 732 15423 15425
refl 15413
law 15427
subst 15416 15413 732 15426 15428
= 15354 193
refl 15354
law 15431
subst 15430 15353 51 2829 15432
subst 15415 732 15413 15429 15433
subst 15414 15354 15413 15434 15432
+ 15413 0
add0 15413
law 15437
= 15409 14005
refl 15409
law 15440
subst 15439 732 15413 15429 15441
subst 15412 15436 15413 15438 15442
subst 15412 15413 15354 15435 15443
mp 15410 15411 15444
intro 15445
mp 15358 2534 15446
* 0 15354
+ 15448 51
= 51 15449
spec 15362 0 2534
= 1 15449
= 15449 1
+ 0 51
spec 3 51 2534
+ 1 51
= 15449 15456
= 15448 1
* 0 15413
spec 49 15413 2534
= 15448 48
refl 15448
law 15462
subst 15461 15354 15413 15434 15463
subst 15458 15459 0 15460 15464
refl 15449
law 15466
subst 15457 15448 0 15465 15467
subst 15453 15454 51 15455 15468
subst 15452 15449 51 15469 15467
mp 15450 15451 15470
intro 15471
mp 15364 15447 15472
intro 15473
mp 15367 2534 15474
imp 97 13185
imp 4033 15476
spec 13190 0 13191
spec 15477 5 15478
mp 752 15479 2534
spec 97 5 2534
mp 2261 15480 15481
mp 2415 13961 15482
intro 15483
dne 15484
intro 15485
intro 15486
gen 15487
gen 15488
mp 15401 2534 15489
mp 15367 15490 15474
intro 15491
mp 15404 15475 15492
intro 15493
mp 15407 15408 15494
intro 15495
mp 15351 15352 15496
intro 15497
mp 787 15317 15498
intro 15499
imp 378 283
imp 244 15501
all 15502
+ 379 17
+ 15504 1
= 15505 5
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 15503 15510
imp 15511 89
imp 15512 89
imp 244 15513
imp 15514 89
imp 15515 89
all 15516
+ 978 1
= 15518 5
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 286 15523
imp 15524 89
imp 15525 89
imp 244 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
spec 296 113 2534
spec 15531 5 15532
imp 803 340
imp 1786 15534
all 15535
all 15536
imp 15537 89
imp 1839 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 714 665
imp 698 15547
all 15548
all 15549
imp 15550 89
all 15551
imp 3467 283
imp 244 15553
all 15554
= 1523 5
imp 15556 89
all 15557
imp 15558 89
imp 803 665
imp 1786 15560
all 15561
all 15562
imp 15563 89
all 15564
imp 15565 89
imp 15559 15566
imp 15555 15567
imp 244 15568
imp 14667 665
imp 526 15570
all 15571
all 15572
imp 15573 89
all 15574
imp 15575 89
imp 4004 15576
imp 286 15577
imp 244 15578
all 15579
= 937 536
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 533 15585
imp 15586 89
imp 15587 665
imp 526 15588
all 15589
all 15590
imp 15591 89
all 15592
imp 15593 89
imp 4014 15594
imp 286 15595
imp 244 15596
all 15597
all 15598
spec 678 127 2534
spec 15599 112 15600
spec 15580 17 15601
spec 15569 1 15602
mp 244 15603 2534
mp 15503 15604 2534
= 2613 15504
imp 15606 89
all 15607
imp 15608 89
= 1523 978
imp 15610 89
all 15611
imp 15612 89
imp 15522 15559
imp 15613 15614
imp 108 4004
imp 3943 15616
all 15617
spec 125 127 2534
spec 15618 10001 15619
spec 15615 1 15620
= 10001 10001
spec 15607 5 2534
refl 10001
law 15624
mp 15622 15623 15625
intro 15626
mp 15609 15621 15627
mp 15509 15628 2534
mp 3462 15605 15629
imp 14667 340
imp 1054 15631
all 15632
all 15633
imp 15634 89
imp 6895 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
= 577 14280
imp 15644 89
all 15645
imp 15646 89
* 1 14280
+ 15648 127
= 5 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15647 15654
imp 15655 89
= 127 2393
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 2391 15661
imp 15662 89
= 112 2393
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 2391 15668
imp 15669 89
imp 15663 15670
imp 1786 15671
all 15672
all 15673
imp 15674 89
imp 15656 15675
imp 15676 89
imp 15677 89
all 15678
imp 3467 431
imp 244 15680
all 15681
imp 3938 89
all 15683
imp 15684 89
imp 15685 512
imp 244 15686
all 15687
* 844 127
s 15689
= 169 15690
imp 15691 89
all 15692
imp 15693 89
* 1 15690
+ 15695 17
= 5 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15694 15701
imp 15702 89
= 379 536
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
imp 533 15708
imp 15709 89
imp 15710 550
imp 1054 15711
all 15712
all 15713
imp 15714 89
imp 15703 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 279 15720
imp 15688 15721
imp 508 15722
imp 279 383
imp 244 15724
all 15725
= 5 13304
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 13303 15731
imp 15732 89
= 527 707
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 704 15738
imp 15739 89
= 112 707
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 704 15745
imp 15746 89
imp 15740 15747
imp 526 15748
all 15749
all 15750
imp 15751 89
imp 15733 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 378 15757
imp 15726 15758
imp 374 15759
all 15760
spec 566 1 2534
spec 565 5 15762
spec 15761 112 15763
spec 15723 17 15764
mp 240 15765 2534
mp 15682 15766 2534
= 15518 17
imp 15768 89
all 15769
imp 15770 89
= 113 978
imp 15772 89
all 15773
imp 15774 89
= 128 6012
imp 15776 89
all 15777
imp 15778 89
+ 6012 1
= 15780 5
imp 15781 89
all 15782
imp 15783 89
imp 15784 650
imp 15779 15785
imp 108 3462
imp 2617 15787
all 15788
spec 125 17 2534
spec 15789 15504 15790
spec 15786 5 15791
+ 17 379
= 15793 15504
spec 15773 379 2534
= 113 3442
spec 15 17 2534
spec 15796 379 15797
mp 15794 15795 15798
intro 15799
mp 15775 15792 15800
mp 15771 15801 2534
mp 117 15767 15802
= 1159 1408
imp 15804 89
all 15805
imp 15806 89
+ 1413 527
= 17 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15807 15813
imp 15814 89
imp 14690 340
imp 1402 15816
all 15817
all 15818
imp 15819 89
imp 15815 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
spec 15826 1 2534
imp 803 15670
imp 1786 15830
all 15831
all 15832
imp 15833 89
imp 15656 15834
imp 15835 89
spec 15638 17 2534
mp 15656 2534 2534
= 379 3866
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 3864 15843
imp 15844 89
= 127 3866
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 3864 15850
imp 15851 89
imp 15845 15852
imp 5592 15853
= 379 707
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 704 15859
imp 15860 89
imp 15740 15861
imp 1402 15862
all 15863
spec 15864 5 2534
spec 15854 1 15865
mp 1786 15866 2534
imp 2944 15845
imp 5592 15868
imp 14690 15740
imp 1402 15870
all 15871
spec 15872 5 2534
spec 15869 1 15873
mp 1786 15874 2534
mp 803 15875 2534
mp 15663 15867 15876
intro 15877
intro 15878
gen 15879
gen 15880
mp 15833 15838 15881
intro 15882
mp 15836 15837 15883
intro 15884
mp 15640 15829 15885
intro 15886
intro 15887
mp 15674 2534 2534
intro 15889
intro 15890
mp 15676 2534 15891
intro 15892
dne 15893
mp 15674 15888 15894
intro 15895
intro 15838
intro 15897
mp 15676 2534 15898
intro 15899
dne 15900
mp 15656 15896 15901
intro 15902
mp 15677 15903 2534
mp 15828 2534 15904
intro 15905
gen 15906
mp 15679 15803 15907
intro 15908
dne 15909
mp 15643 2534 15910
intro 15911
gen 15912
mp 15552 15630 15913
intro 15914
dne 15915
intro 15916
mp 15509 2534 2534
intro 15918
intro 15919
mp 15511 2534 15920
intro 15921
dne 15922
mp 15509 15917 15923
intro 15924
mp 15503 2534 2534
intro 15926
intro 15927
mp 15511 2534 15928
intro 15929
dne 15930
mp 15503 15925 15931
intro 15932
mp 15512 2534 2534
intro 15934
intro 15935
mp 15514 2534 15936
intro 15937
dne 15938
mp 15512 15933 15939
intro 15940
mp 244 2534 2534
intro 15942
intro 15943
mp 15514 2534 15944
intro 15945
dne 15946
mp 244 15941 15947
intro 15948
mp 15515 15949 2534
mp 15546 2534 15950
intro 15951
gen 15952
mp 15517 15533 15953
intro 15954
dne 15955
gen 15956
gen 15957
gen 15958
gen 15959
mp 731 15500 15960
intro 15961
= 169 127
imp 15963 89
all 15964
imp 15965 89
imp 714 15670
imp 15966 15967
all 15968
all 15969
imp 15970 89
all 15971
imp 15972 89
imp 279 15973
all 15974
spec 15974 5 2534
spec 92 5 2534
mp 2420 15976 15977
intro 15978
= 169 576
imp 15980 89
all 15981
imp 15982 89
imp 15983 15967
all 15984
all 15985
imp 15986 89
all 15987
imp 15988 89
imp 438 15989
imp 15974 15990
all 15991
imp 752 666
all 15993
all 15994
imp 15995 89
all 15996
imp 15997 89
imp 2261 15998
ind 15974
= 0 333
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 322 16005
imp 16006 89
imp 2400 16007
imp 752 16008
all 16009
all 16010
spec 15996 0 2534
mp 16011 16012 15489
intro 16013
intro 16014
mp 15999 16000 16015
mp 279 2534 2534
= 169 578
imp 16018 89
all 16019
imp 16020 89
imp 803 550
imp 16021 16022
all 16023
all 16024
imp 16025 89
all 16026
imp 16027 89
imp 14667 15747
imp 848 16029
all 16030
all 16031
imp 16032 89
all 16033
imp 16034 89
* 576 379
s 16036
= 169 16037
imp 16038 89
all 16039
imp 16040 89
* 1 16037
+ 16042 17
= 5 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16041 16048
imp 16049 89
imp 15861 15747
imp 698 16051
all 16052
all 16053
imp 16054 89
imp 16050 16055
imp 16056 89
imp 16057 89
all 16058
= 59 527
imp 16060 89
all 16061
imp 16062 89
imp 3467 16063
imp 244 16064
all 16065
* 578 527
s 16067
= 169 16068
imp 16069 89
all 16070
imp 16071 89
* 1 16068
+ 16073 17
= 5 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16072 16079
imp 16080 89
= 527 796
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 793 16086
imp 16087 89
= 112 796
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 793 16093
imp 16094 89
imp 16088 16095
imp 1786 16096
all 16097
all 16098
imp 16099 89
imp 16081 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 3467 16105
imp 16066 16106
imp 2728 16107
= 59 534
imp 16109 89
all 16110
imp 16111 89
imp 279 16112
imp 244 16113
all 16114
= 5 3805
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 3803 16120
imp 16121 89
= 534 14660
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 14658 16127
imp 16128 89
= 112 14660
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 14658 16134
imp 16135 89
imp 16129 16136
imp 526 16137
all 16138
all 16139
imp 16140 89
imp 16122 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 15685 16146
imp 16115 16147
imp 2337 16148
all 16149
= 705 536
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 533 16155
imp 16156 89
imp 16157 550
imp 526 16158
all 16159
all 16160
imp 16161 89
imp 522 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 279 16167
imp 515 16168
imp 508 16169
all 16170
all 16171
spec 566 5 2534
spec 16172 112 16173
spec 16150 17 16174
spec 16108 1 16175
mp 374 16176 2534
= 8 534
imp 16178 89
all 16179
imp 16180 89
imp 16181 16063
imp 244 16182
spec 16183 1 2534
mp 244 16184 2534
imp 3462 108
imp 2611 16186
spec 125 1 2534
spec 124 112 16188
spec 16187 379 16189
mp 378 16190 2534
mp 5253 16191 2534
mp 15685 16185 16192
intro 16193
intro 16194
gen 16195
mp 386 16177 16196
= 1191 127
imp 16198 89
all 16199
imp 16200 89
imp 4014 108
imp 14807 16202
spec 124 527 16188
spec 16203 112 16204
* 576 534
s 16206
= 7 16207
imp 16208 89
all 16209
imp 16210 89
* 1 16207
+ 16212 5
= 705 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
imp 16211 16218
imp 16219 89
imp 4135 89
all 16221
imp 16222 89
imp 16220 16223
= 8 794
imp 16225 89
all 16226
imp 16227 89
imp 803 16228
all 16229
= 8 987
imp 16231 89
all 16232
imp 16233 89
imp 15152 16234
all 16235
all 16236
spec 571 527 2534
spec 16237 379 16238
spec 16230 17 16239
spec 16224 1 16240
mp 3873 16241 2534
mp 16181 16205 16242
mp 16201 16243 2534
mp 378 16197 16244
imp 14690 16095
imp 8498 16246
all 16247
all 16248
imp 16249 89
all 16250
imp 16251 89
spec 16250 1 2534
= 5 379
imp 16254 89
= 680 534
imp 16256 89
all 16257
imp 16258 89
= 527 15253
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 15252 16264
imp 16265 89
= 127 15253
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 15252 16271
imp 16272 89
imp 16266 16273
imp 16259 16274
= 379 14660
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 14658 16280
imp 16281 89
imp 16129 16282
imp 1054 16283
all 16284
spec 16285 5 2534
spec 16275 1 16286
mp 698 16287 2534
* 298 987
s 16289
= 7 16290
imp 16291 89
all 16292
imp 16293 89
* 1 16290
+ 16295 5
= 937 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16294 16301
imp 16302 89
imp 16303 16266
imp 16259 16304
imp 14714 16129
imp 1054 16306
all 16307
spec 16308 5 2534
spec 16305 1 16309
mp 698 16310 2534
mp 14667 16311 2534
mp 15861 16288 16312
intro 16313
spec 14810 379 14811
spec 14817 379 14818
mp 848 16316 2534
mp 5050 16315 16317
mp 16255 16318 2534
mp 698 16314 16319
mp 15747 2534 16320
intro 16321
* 6 705
s 16323
= 169 16324
imp 16325 89
all 16326
imp 16327 89
* 1 16324
+ 16329 17
= 127 16330
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
imp 16328 16335
imp 16336 89
subst 6541 5 379 2534 6709
= 7 1302
imp 16339 89
all 16340
imp 16341 89
+ 1307 5
= 987 16343
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 16342 16348
imp 16349 89
* 1406 705
s 16351
= 7 16352
imp 16353 89
all 16354
imp 16355 89
* 1 16352
+ 16357 5
= 127 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 16356 16363
imp 16364 89
imp 3983 2665
imp 4339 16366
= 7 4389
imp 16368 89
all 16369
imp 16370 89
+ 4394 5
= 929 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16371 16377
imp 16378 89
imp 16379 104
imp 4402 16380
all 16381
spec 4275 379 4296
spec 16382 112 16383
spec 16367 1 16384
mp 3968 16385 2534
mp 16350 16386 2534
subst 16365 112 1 16387 2534
intro 16388
* 6 987
s 16390
= 169 16391
imp 16392 89
all 16393
imp 16394 89
* 1 16391
+ 16396 17
= 937 16397
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 16395 16402
imp 16403 89
subst 12466 379 5 16338 12527
subst 16404 5 379 16405 2534
mp 16350 16389 16406
subst 16337 379 5 16338 16407
mp 15747 2534 16408
intro 16409
mp 16255 16322 16410
intro 16411
dne 16412
intro 16413
intro 16414
gen 16415
gen 16416
mp 16032 16253 16417
intro 16418
intro 16419
mp 16054 2534 2534
intro 16421
intro 16422
mp 16056 2534 16423
intro 16424
dne 16425
mp 16054 16420 16426
intro 16427
mp 16050 2534 2534
intro 16429
intro 16430
mp 16056 2534 16431
intro 16432
dne 16433
mp 16050 16428 16434
intro 16435
mp 16057 16436 2534
mp 16252 2534 16437
intro 16438
gen 16439
mp 16059 16245 16440
intro 16441
dne 16442
mp 16035 2534 16443
intro 16444
gen 16445
mp 3875 3892 16446
intro 16447
dne 16448
mp 16028 2534 16449
intro 16450
gen 16451
mp 15972 16017 16452
intro 16453
dne 16454
intro 16455
= 25 168
imp 16457 89
all 16458
imp 16459 89
imp 186 108
imp 16460 16461
spec 124 193 16188
spec 16462 17 16463
spec 102 1 2534
mp 102 16464 16465
mp 438 16466 2534
mp 279 16456 16467
intro 16468
intro 16469
gen 16470
mp 15992 16016 16471
mp 15975 15979 16472
intro 16473
intro 16474
intro 16475
gen 16476
gen 16477
gen 16478
gen 16479
mp 679 15962 16480
intro 16481
+ 485 5
= 16483 379
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 631 16488
imp 16489 89
+ 485 17
= 16491 379
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 475 16496
imp 16497 89
= 680 16037
imp 16499 89
all 16500
imp 16501 89
* 16037 1
+ 16503 112
= 16504 527
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 16502 16509
imp 16510 89
= 7 16037
imp 16512 89
all 16513
imp 16514 89
+ 16503 5
= 16516 527
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16515 16521
imp 16522 89
imp 16523 3487
imp 16511 16524
* 16068 1
+ 16526 17
= 16527 534
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 16072 16532
imp 16533 89
= 7 16068
imp 16535 89
all 16536
imp 16537 89
+ 16526 5
= 16539 534
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16538 16544
imp 16545 89
imp 16546 104
imp 16534 16547
all 16548
= 602 705
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 601 16554
imp 16555 89
= 304 705
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 302 16561
imp 16562 89
imp 16563 104
imp 16556 16564
all 16565
all 16566
spec 621 127 2534
spec 16567 317 16568
spec 16549 5 16569
spec 16525 1 16570
+ 16042 5
= 527 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16515 16577
imp 16578 89
imp 16579 16523
* 529 1
+ 16581 5
= 16582 534
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 533 16587
imp 16588 89
imp 543 16589
all 16590
= 705 333
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 322 16596
imp 16597 89
= 324 705
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 322 16603
imp 16604 89
imp 16598 16605
all 16606
all 16607
spec 626 127 2534
spec 16608 112 16609
spec 16591 17 16610
spec 16580 5 16611
mp 484 16612 2534
mp 16498 16571 16613
spec 16580 1 16611
mp 639 16615 2534
mp 16490 16614 16616
intro 16617
intro 16618
gen 16619
gen 16620
gen 16621
gen 16622
gen 16623
mp 646 16482 16624
intro 16625
mp 322 2534 2534
intro 16627
intro 16628
mp 339 2534 16629
intro 16630
dne 16631
mp 322 2534 16632
mp 337 2534 2534
intro 16634
intro 16635
mp 339 2534 16636
intro 16637
dne 16638
spec 16493 1 2534
* 443 5
+ 16641 17
= 16642 1
subst 12531 127 333 2534 12669
= 16642 42
= 485 476
spec 66 318 2534
spec 16646 1 16647
refl 324
law 16649
subst 16645 323 332 16648 16650
subst 16643 333 127 16644 16651
mp 325 16640 16652
intro 16653
mp 16495 2534 16654
intro 16655
gen 16656
mp 336 16639 16657
intro 16658
dne 16659
mp 328 16633 16660
intro 16661
intro 16662
gen 16663
gen 16664
gen 16665
gen 16666
mp 627 16626 16667
intro 16668
imp 588 89
all 16670
+ 583 17
= 584 16672
= 12645 3442
imp 16674 7178
spec 12653 17 12654
spec 16675 583 16676
+ 9843 127
= 16678 1
+ 8685 112
+ 9843 112
= 16680 16681
imp 279 3487
imp 121 16683
spec 214 5 2534
spec 16684 1 16685
= 680 578
imp 16687 89
all 16688
imp 16689 89
+ 1790 112
= 16691 527
+ 8685 127
= 16693 527
imp 16694 204
imp 16692 16695
imp 5324 16696
+ 1058 127
= 16698 534
+ 10244 379
= 16700 534
imp 16701 204
imp 16699 16702
imp 5457 16703
all 16704
= 1159 1371
imp 16706 89
all 16707
imp 16708 89
+ 1407 379
= 16710 705
+ 10084 17
= 16712 705
imp 16713 204
imp 16711 16714
imp 16709 16715
all 16716
all 16717
+ 1372 112
= 16719 794
* 1371 1
+ 16721 17
= 16722 794
imp 16723 204
imp 16720 16724
imp 6436 16725
all 16726
all 16727
all 16728
= 584 987
= 587 987
imp 16731 204
imp 16730 16732
imp 582 16733
all 16734
all 16735
all 16736
all 16737
spec 596 379 2534
spec 16738 127 16739
spec 16729 17 16740
spec 16718 112 16741
spec 16705 1 16742
spec 16697 5 16743
mp 16690 16744 2534
mp 588 16745 2534
mp 585 16746 2534
mp 108 16686 16747
= 16678 527
= 16680 527
imp 16750 279
imp 16749 16751
imp 6010 16752
+ 1058 379
= 16754 534
+ 10244 127
= 16756 534
imp 16757 204
imp 16755 16758
imp 6140 16759
all 16760
+ 1407 527
= 16762 705
imp 16763 16714
imp 6298 16764
all 16765
all 16766
spec 16729 112 16740
spec 16767 17 16768
spec 16761 5 16769
spec 16753 1 16770
mp 582 16771 2534
mp 585 16772 2534
mp 588 16773 2534
mp 204 16748 16774
subst 6541 5 1 16775 6709
subst 2667 1 5 16776 2827
refl 16672
law 16778
subst 16682 5 1 16777 16779
= 1 16691
refl 587
law 16782
subst 16781 587 379 2534 16783
subst 12515 587 16672 16780 16784
subst 16679 379 16672 16785 2534
mp 16673 16677 16786
mp 5830 2534 16787
intro 16788
gen 16789
mp 16671 2534 16790
intro 16791
dne 16792
mp 37 2534 16793
intro 16794
gen 16795
mp 605 2534 16796
intro 16797
dne 16798
intro 16799
mp 613 2534 2534
intro 16801
intro 16802
mp 615 2534 16803
intro 16804
dne 16805
mp 613 16800 16806
intro 16807
mp 302 2534 2534
intro 16809
intro 16810
mp 615 2534 16811
intro 16812
dne 16813
mp 302 16808 16814
intro 16815
mp 616 16816 2534
intro 16817
mp 606 2534 2534
intro 16819
intro 16820
mp 608 2534 16821
intro 16822
dne 16823
mp 606 16818 16824
intro 16825
mp 601 2534 2534
intro 16827
intro 16828
mp 608 2534 16829
intro 16830
dne 16831
mp 601 16826 16832
intro 16833
mp 609 16834 2534
intro 16835
intro 16836
gen 16837
gen 16838
gen 16839
gen 16840
mp 622 16669 16841
intro 16842
s 16678
+ 16844 1
= 16845 16678
imp 16846 89
all 16847
imp 16848 89
spec 181 584 2534
+ 16691 1
= 16851 16678
imp 16852 89
all 16853
imp 16854 89
= 16845 16691
imp 16856 89
all 16857
imp 16858 89
+ 9846 379
s 16860
+ 16861 1
+ 9842 127
= 16862 16863
imp 16864 89
all 16865
imp 16866 89
+ 16863 1
= 16868 5
imp 16869 89
all 16870
imp 16871 89
= 16862 5
imp 16873 89
all 16874
imp 16875 89
imp 16872 16876
imp 16867 16877
* 1406 127
+ 16879 527
s 16880
+ 16881 1
= 16882 17
imp 16883 89
all 16884
imp 16885 89
= 16882 5
imp 16887 89
all 16888
imp 16889 89
imp 108 16890
imp 16886 16891
all 16892
s 584
spec 125 16894 2534
spec 16893 587 16895
spec 16878 584 16896
+ 9843 578
+ 16898 1
= 16899 16691
imp 16900 89
all 16901
imp 16902 89
= 16845 16898
imp 16904 89
all 16905
imp 16906 89
+ 9846 844
= 16862 16908
imp 16909 89
all 16910
imp 16911 89
+ 16908 1
= 16913 5
imp 16914 89
all 16915
imp 16916 89
imp 16917 16876
imp 16912 16918
+ 583 576
spec 16893 16920 16895
spec 16919 587 16921
+ 9843 576
+ 16923 1
= 16924 16898
imp 16925 89
all 16926
imp 16927 89
= 16845 16923
imp 16929 89
all 16930
imp 16931 89
+ 9846 578
= 16862 16933
imp 16934 89
all 16935
imp 16936 89
+ 16933 1
= 16938 5
imp 16939 89
all 16940
imp 16941 89
imp 16942 16876
imp 16937 16943
+ 583 298
spec 16893 16945 16895
spec 16944 16920 16946
= 16894 16945
= 16844 1
imp 16949 16876
spec 110 16894 2534
spec 16950 16945 16951
= 1 16923
addS 583 112
law 16954
refl 16945
law 16956
subst 16953 16945 16894 16955 16957
mp 16948 16952 16958
mp 16932 16947 16959
+ 9843 1
= 16961 9843
imp 16962 89
all 16963
imp 16964 89
+ 9846 1
= 16966 9846
imp 16967 89
all 16968
imp 16969 89
+ 9846 5
= 16938 16971
imp 16972 89
all 16973
imp 16974 89
imp 5842 16975
imp 16970 16976
+ 16879 1
= 16978 16879
imp 16979 89
all 16980
imp 16981 89
+ 16879 17
+ 16983 1
+ 16879 5
= 16984 16985
imp 16986 89
all 16987
imp 16988 89
imp 108 16989
imp 16982 16990
all 16991
+ 14982 1
= 16993 112
imp 16994 89
all 16995
imp 16996 89
+ 14982 17
+ 16998 1
= 16999 135
imp 17000 89
all 17001
imp 17002 89
imp 108 17003
imp 16997 17004
all 17005
all 17006
spec 144 583 2534
spec 17007 583 17008
spec 16992 298 17009
spec 16977 576 17010
spec 92 583 2534
mp 16965 17011 17012
mp 582 17013 2534
mp 16928 16960 17014
mp 16907 16922 17015
+ 1790 1
= 17017 16691
imp 17018 89
all 17019
imp 17020 89
= 16899 1790
imp 17022 89
all 17023
imp 17024 89
= 16913 9842
imp 17026 89
all 17027
imp 17028 89
+ 9842 1
= 17030 5
imp 17031 89
all 17032
imp 17033 89
imp 17034 16917
imp 17029 17035
+ 16879 1406
+ 17037 1
= 17038 17
imp 17039 89
all 17040
imp 17041 89
= 17038 5
imp 17043 89
all 17044
imp 17045 89
imp 108 17046
imp 17042 17047
all 17048
spec 125 16920 2534
spec 17049 586 17050
spec 17036 587 17051
* 578 168
+ 17053 1
= 17054 1790
imp 17055 89
all 17056
imp 17057 89
= 16899 17053
imp 17059 89
all 17060
imp 17061 89
* 844 298
= 16913 17063
imp 17064 89
all 17065
imp 17066 89
+ 17063 1
= 17068 5
imp 17069 89
all 17070
imp 17071 89
imp 17072 16917
imp 17067 17073
* 576 6
spec 17049 17075 17050
spec 17074 586 17076
= 16920 17075
= 16898 1
imp 17079 16917
spec 110 16920 2534
spec 17080 17075 17081
= 1 17053
mulS 576 5
law 17084
refl 17075
law 17086
subst 17083 17075 16920 17085 17087
mp 17078 17082 17088
mp 17062 17077 17089
= 17068 1058
imp 17091 89
all 17092
imp 17093 89
imp 13185 17094
imp 13348 17095
= 1517 1406
imp 17097 89
all 17098
imp 17099 89
+ 8688 1
= 17101 1407
imp 17102 89
all 17103
imp 17104 89
imp 108 17105
imp 17100 17106
all 17107
* 1371 17
+ 17109 1
= 17110 148
imp 17111 89
all 17112
imp 17113 89
imp 108 17114
imp 5525 17115
all 17116
all 17117
spec 157 576 2534
spec 17118 576 17119
spec 17108 6 17120
spec 17096 1 17121
mp 13344 17122 13382
mp 186 17123 2534
mp 17058 17090 17124
mp 17025 17052 17125
= 587 587
spec 17019 17 2534
mp 17127 17128 16783
intro 17129
mp 17021 17126 17130
mp 16903 17016 17131
mp 16859 16897 17132
= 587 584
= 16691 1
imp 17135 16872
spec 110 587 2534
spec 17136 584 17137
= 1 16678
refl 584
law 17140
subst 17139 584 379 2534 17141
subst 17135 379 584 17142 2534
mp 17134 17138 17143
mp 16855 17133 17144
mp 16849 16850 17145
intro 17146
mp 186 17147 13564
intro 17148
dne 17149
intro 17150
intro 17151
intro 17152
gen 17153
gen 17154
gen 17155
gen 17156
gen 17157
gen 17158
mp 597 16843 17159
intro 17160
imp 2667 89
spec 210 1 2534
spec 209 5 17163
mp 204 17164 13982
imp 3487 121
spec 110 5 2534
spec 17166 1 17167
subst 2667 1 5 2534 2827
mp 104 17168 17169
mp 108 2534 17170
intro 17171
mp 17162 17165 17172
intro 17173
gen 17174
gen 17175
mp 575 17161 17176
intro 17177
+ 5 332
= 17179 127
spec 2609 332 2534
* 5 443
+ 17 17182
= 17183 1
= 25 42
spec 15 5 2534
spec 17185 332 17186
subst 17184 333 127 16644 17187
mp 17180 17181 17188
intro 17189
mp 2611 2534 17190
intro 17191
gen 17192
mp 336 16639 17193
intro 17194
dne 17195
intro 17196
gen 17197
gen 17198
gen 17199
gen 17200
mp 572 17178 17201
intro 17202
* 6 379
s 17204
* 17205 1
* 16037 17
s 17207
= 17206 17208
imp 17209 89
all 17210
imp 17211 89
imp 6680 17212
all 17213
imp 17214 89
all 17215
imp 204 383
imp 244 17217
all 17218
* 6 527
s 17220
* 17221 1
* 3860 17
s 17223
= 17222 17224
imp 17225 89
all 17226
imp 17227 89
imp 438 17228
all 17229
imp 17230 89
all 17231
imp 17232 89
imp 17219 17233
imp 374 17234
spec 457 17 2534
spec 17235 5 17236
mp 508 17237 2534
mp 515 17238 2534
+ 16042 112
= 5 17240
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 16502 17245
imp 17246 89
imp 714 15747
imp 698 17248
all 17249
all 17250
imp 17251 89
imp 17247 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
s 16641
* 442 379
+ 17259 17
* 17258 17260
+ 379 17261
= 17262 477
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 475 17267
imp 17268 89
* 16068 112
s 17270
* 16067 534
+ 17272 127
* 17271 17273
+ 534 17274
= 17275 536
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 533 17280
imp 17281 89
imp 543 17282
imp 526 17283
all 17284
all 17285
imp 17286 89
imp 17269 17287
imp 17288 89
s 323
* 317 127
+ 17291 5
* 17290 17292
+ 127 17293
spec 17255 17294 2534
= 25 442
imp 17296 89
all 17297
imp 17298 89
imp 121 14816
spec 175 5 2534
spec 17300 317 17301
= 128 442
imp 17303 89
all 17304
imp 17305 89
imp 3462 121
imp 3630 17307
= 128 17
imp 17309 89
all 17310
imp 17311 89
imp 108 650
imp 17312 17313
all 17314
spec 125 5 2534
spec 17315 112 17316
spec 17308 317 17317
mp 2636 17318 2534
+ 3711 1
= 17320 442
imp 17321 89
all 17322
imp 17323 89
= 128 3711
imp 17325 89
all 17326
imp 17327 89
= 2613 3742
imp 17329 89
all 17330
imp 17331 89
+ 3742 1
= 17333 5
imp 17334 89
all 17335
imp 17336 89
imp 17337 3462
imp 17332 17338
= 1523 17
imp 17340 89
all 17341
imp 17342 89
imp 108 15559
imp 17343 17344
all 17345
spec 125 112 2534
spec 17346 2298 17347
spec 17339 317 17348
= 112 2298
imp 2665 3462
spec 110 112 2534
spec 17351 2298 17352
= 1 3711
spec 56 112 2534
refl 2298
law 17356
subst 17354 2298 112 17355 17357
mp 17350 17353 17358
mp 17328 17349 17359
= 17333 583
imp 17361 89
all 17362
imp 17363 89
imp 3462 17364
imp 8548 17365
= 231 578
imp 17367 89
all 17368
imp 17369 89
+ 890 1
= 17371 1790
imp 17372 89
all 17373
imp 17374 89
imp 108 17375
imp 17370 17376
all 17377
= 17371 148
imp 17379 89
all 17380
imp 17381 89
imp 108 17382
imp 508 17383
all 17384
all 17385
spec 157 51 2534
spec 17386 168 17387
spec 17378 112 17388
spec 17366 112 17389
mp 8544 17390 8557
spec 92 112 2534
mp 3574 17391 17392
mp 17324 17360 17393
mp 17306 17319 17394
mp 17299 17302 17395
mp 475 2534 17396
* 1 17292
+ 17398 127
* 17399 318
+ 17400 5
= 17294 17401
spec 17264 17399 2534
s 485
* 17404 17260
+ 379 17405
* 1 17260
+ 17407 379
* 17408 443
+ 17409 17
= 17406 17410
s 16503
* 16036 527
+ 17413 5
* 17412 17414
+ 527 17415
* 1 17414
+ 17417 527
* 17418 16037
+ 17419 5
= 17416 17420
all 17421
s 16526
* 16067 17
+ 17424 5
* 17423 17425
+ 17 17426
* 1 17425
+ 17428 17
* 17429 16068
+ 17430 5
= 17427 17431
all 17432
all 17433
spec 470 317 2534
spec 17434 127 17435
spec 17422 5 17436
spec 17411 1 17437
mp 17402 17403 17438
intro 17439
mp 17266 17397 17440
intro 17441
mp 17269 2534 17442
= 16581 17274
imp 17444 89
all 17445
imp 17446 89
* 3799 1
= 17448 5
imp 17449 89
all 17450
imp 17451 89
+ 705 5
= 17453 3805
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 3803 17458
imp 17459 89
imp 17452 17460
imp 3812 17461
+ 17413 112
* 17208 17463
= 169 15161
imp 17465 89
all 17466
imp 17467 89
+ 15166 17
= 794 17469
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
imp 17468 17474
imp 17475 89
* 15161 1
= 17477 5
imp 17478 89
all 17479
imp 17480 89
+ 794 5
= 17482 17469
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17468 17487
imp 17488 89
imp 17481 17489
imp 17476 17490
all 17491
* 2919 1
= 17493 5
imp 17494 89
all 17495
imp 17496 89
+ 987 5
= 17498 2925
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
imp 2923 17503
imp 17504 89
imp 17497 17505
imp 2932 17506
all 17507
all 17508
+ 937 5
= 17510 477
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 475 17515
imp 17516 89
imp 489 17517
imp 2955 17518
all 17519
all 17520
all 17521
spec 503 527 2534
spec 17522 379 17523
spec 17509 5 17524
spec 17492 1 17525
spec 17462 17464 17526
mp 543 17527 2534
= 16581 17271
imp 17529 89
all 17530
imp 17531 89
* 844 534
s 17533
* 17534 127
s 17535
= 17448 17536
imp 17537 89
all 17538
imp 17539 89
* 17536 5
= 17448 17541
imp 17542 89
all 17543
imp 17544 89
imp 17540 17545
= 17477 17
imp 17547 89
all 17548
imp 17549 89
= 17477 69
imp 17551 89
all 17552
imp 17553 89
imp 17550 17554
all 17555
spec 264 17205 2534
spec 17556 17208 17557
spec 17546 17463 17558
= 7 527
imp 17560 89
all 17561
imp 17562 89
* 6 534
s 17564
* 17565 1
= 17566 17536
imp 17567 89
all 17568
imp 17569 89
imp 17563 17570
spec 17571 5 2534
mp 526 17572 2534
mp 17532 17559 17573
mp 17447 17528 17574
intro 17575
intro 17576
gen 17577
gen 17578
mp 17286 17443 17579
intro 17580
mp 17289 17295 17581
intro 17582
mp 17257 2534 17583
intro 17584
gen 17585
mp 17216 17239 17586
intro 17587
dne 17588
intro 17589
intro 17590
intro 17591
gen 17592
gen 17593
gen 17594
gen 17595
mp 567 17203 17596
intro 17597
mp 475 2534 2534
intro 17599
intro 17600
mp 483 2534 17601
intro 17602
dne 17603
mp 475 2534 17604
mp 481 2534 2534
intro 17606
intro 17607
mp 483 2534 17608
intro 17609
dne 17610
+ 527 17
= 17612 17240
imp 17613 89
all 17614
imp 17615 89
= 16503 17
imp 17617 89
all 17618
+ 16073 127
= 1210 17620
imp 17621 89
all 17622
imp 17623 89
* 8 16037
+ 17625 112
= 17612 17626
spec 17622 8 2534
* 18 16068
+ 17629 127
= 3442 17630
* 5 16037
+ 17632 112
subst 12353 527 17633 2534 12462
* 17 16068
+ 17635 127
+ 17636 1
= 17637 17630
* 16068 5
= 1 17639
refl 16503
law 17641
subst 17640 16503 17 2534 17642
subst 5849 17 16503 17643 5851
+ 17636 17639
= 17645 1
* 1 2321
+ 7315 112
+ 10512 17648
+ 5 17649
+ 11036 17650
+ 17647 17651
+ 1 17652
= 1 17630
= 17630 1
+ 10512 7315
+ 5 17656
+ 11036 17657
+ 17647 17658
+ 1 17659
+ 17660 112
+ 10531 7317
+ 17 17662
+ 8373 17663
+ 11744 17664
+ 5 17665
+ 17666 127
= 17667 1
+ 17659 112
+ 1 17669
+ 17665 127
+ 5 17671
= 17672 8
= 17671 1
+ 17658 112
+ 17647 17675
+ 17664 127
+ 11744 17677
+ 11744 1
= 17678 17679
= 17677 1
+ 17657 112
+ 11036 17682
+ 17663 127
+ 8373 17684
+ 8373 1
= 17685 17686
= 17684 1
+ 17656 112
+ 5 17689
+ 17662 127
+ 17 17691
= 17692 25
+ 17662 1
+ 7317 1
+ 10531 17695
= 17694 17696
+ 10666 5
+ 17698 1
+ 10666 8
= 17699 17700
all 17701
spec 23 10512 2534
spec 17702 7315 17703
spec 17697 112 17704
refl 17690
law 17706
subst 17693 17689 17649 17705 17707
+ 17663 1
+ 17 17694
= 17709 17710
+ 112 8
= 159 17712
all 17713
spec 23 5 2534
spec 17714 17656 17715
spec 17711 112 17716
subst 17688 17690 17650 17708 17717
refl 17683
law 17719
subst 17687 17682 17650 17718 17720
+ 17664 1
+ 8373 17709
= 17722 17723
+ 8375 5
+ 17725 1
+ 8375 8
= 17726 17727
all 17728
spec 23 11036 2534
spec 17729 17657 17730
spec 17724 112 17731
subst 17681 17683 17651 17721 17732
refl 17676
law 17734
subst 17680 17675 17651 17733 17735
+ 17665 1
+ 11744 17722
= 17737 17738
+ 11751 5
+ 17740 1
+ 11751 8
= 17741 17742
all 17743
spec 23 17647 2534
spec 17744 17658 17745
spec 17739 112 17746
subst 17674 17676 17652 17736 17747
refl 17670
law 17749
subst 17673 17669 17652 17748 17750
+ 17666 1
+ 5 17737
= 17752 17753
spec 23 1 2534
spec 22 17659 17755
spec 17754 112 17756
subst 17668 17670 17653 17751 17757
= 17630 12645
= 17629 1
+ 51 2322
* 13 17761
+ 5 17
+ 51 1172
* 17763 17764
= 17765 1
+ 17647 11036
+ 1 17767
+ 17768 17657
+ 11744 8373
+ 5 17770
+ 17771 17663
= 17772 1
+ 17767 17657
+ 1 17774
+ 17770 17663
+ 5 17776
= 17777 8
+ 17770 1
+ 11744 17686
= 17779 17780
spec 17744 11036 17745
spec 17781 17657 17782
refl 17775
law 17784
subst 17778 17774 17659 17783 17785
+ 17771 1
+ 5 17779
= 17787 17788
spec 22 17767 17755
spec 17789 17657 17790
subst 17773 17775 17660 17786 17791
* 1 17761
* 5 17761
+ 17793 17794
* 5 17764
* 17 17764
+ 17796 17797
= 17798 1
+ 17768 17794
+ 17771 17797
= 17801 17787
= 17797 1
* 5 2322
+ 7132 17804
* 17 51
* 17 1172
+ 17806 17807
= 17808 1
+ 5 17804
+ 17 17807
= 17811 25
+ 1171 1
* 17 17813
+ 10531 70
= 17814 17815
spec 11692 2321 11693
spec 17816 379 17817
refl 17810
law 17819
subst 17812 17804 17656 17818 17820
+ 1 17807
= 17808 17822
spec 53 5 2534
refl 17805
law 17825
subst 17823 7132 5 17824 17826
subst 17809 17810 17657 17821 17827
* 17 231
+ 17806 70
= 17829 17830
spec 11692 51 11693
spec 17831 2322 17832
subst 17803 17805 17657 17828 17833
refl 17800
law 17835
subst 17802 17794 17657 17834 17836
+ 1 17797
= 17798 17838
= 17796 1
* 1 2322
+ 52 17841
* 5 1172
+ 7132 17843
= 17844 1
+ 1 17841
+ 5 17843
= 17847 8
* 5 17813
+ 11744 59
= 17849 17850
spec 74 1 2534
spec 73 2321 17852
spec 17851 379 17853
refl 17846
law 17855
subst 17848 17841 17767 17854 17856
+ 1 17843
= 17844 17858
refl 17842
law 17860
subst 17859 52 1 7135 17861
subst 17845 17846 17768 17857 17862
* 5 231
+ 7132 59
= 17864 17865
spec 73 51 17852
spec 17866 2322 17867
subst 17840 17842 17768 17863 17868
refl 17795
law 17870
subst 17839 17793 17768 17869 17871
subst 17799 17800 17769 17837 17872
* 17763 1
+ 59 70
= 17874 17875
spec 80 1 2534
spec 79 5 17877
spec 17876 17761 17878
subst 17766 17795 17769 17873 17879
subst 17766 17769 17660 17792 17880
* 13 16037
* 17763 16068
= 17883 17874
= 16068 1
+ 2322 51
+ 1172 51
= 17887 1
+ 2321 3138
+ 1171 231
+ 51 17813
= 17890 17891
+ 1164 8
+ 1164 1
+ 5 17894
= 17893 17895
all 17896
spec 34 2321 2534
spec 17897 51 17898
spec 17892 379 17899
+ 2321 9670
+ 1171 9538
= 17902 17813
refl 17901
law 17904
subst 17903 9670 3138 9673 17905
+ 1171 1523
= 2325 17907
+ 1164 5
+ 17909 1
= 17910 17893
all 17911
spec 23 2321 2534
spec 17912 379 17913
spec 17908 51 17914
subst 17888 17901 17889 17906 17915
subst 17888 17889 17761 17900 17916
s 2322
= 1 17887
+ 2322 0
s 17920
+ 1172 0
s 17922
= 17923 193
add0 2322
law 17925
refl 17921
law 17927
subst 17924 17920 2322 17926 17928
addS 2322 0
law 17930
subst 17888 17921 17918 17929 17931
refl 17886
law 17933
subst 17919 17886 17918 17932 17934
= 16068 193
= 16067 1
* 1170 379
* 3138 527
= 17939 1
+ 379 2321
spec 9671 2321 9672
+ 3742 2321
+ 2974 1171
+ 1 1171
= 17944 17945
spec 56 379 2534
refl 17943
law 17948
subst 17946 3742 379 17947 17949
= 11699 11701
spec 9930 127 9931
spec 17951 379 17952
subst 17940 17943 17941 17950 17953
subst 17940 17941 2322 17942 17954
= 16067 7308
= 578 1
+ 127 51
spec 12152 51 12153
= 1 9670
= 9670 1
s 6963
= 9677 193
add0 127
law 17964
refl 17962
law 17966
subst 17963 6963 127 17965 17967
addS 127 0
law 17969
subst 17961 17962 576 17968 17970
refl 17958
law 17972
subst 17960 17958 576 17971 17973
subst 17957 17958 1170 17959 17974
refl 16036
law 17976
subst 17956 576 1170 17975 17977
subst 17937 17938 2322 17955 17978
refl 16037
law 17980
subst 17936 16036 2322 17979 17981
subst 17885 17918 17886 17935 17982
subst 17885 17886 17761 17917 17983
refl 17882
law 17985
subst 17884 16037 17761 17984 17986
= 17629 16073
spec 17185 1 17186
refl 17625
law 17990
subst 17988 8 13 17989 17991
subst 17760 17882 17762 17987 17992
subst 17760 17762 17660 17881 17993
refl 17626
law 17995
subst 17759 17625 17660 17994 17996
subst 17655 17661 17653 17758 17997
subst 17654 17626 17653 17998 17996
+ 17650 17768
+ 7317 127
+ 10531 18001
+ 17 18002
+ 18003 17771
= 18004 1
+ 11036 17649
+ 17647 18006
+ 1 18007
+ 5 18008
+ 8373 18002
+ 11744 18010
+ 5 18011
+ 17 18012
= 18013 1
+ 5 18007
+ 1 18015
+ 17 18011
+ 5 18017
= 18018 8
= 18017 1
+ 5 18006
+ 17647 18021
+ 17 18010
+ 11744 18023
= 18024 17679
+ 17 17686
+ 8373 25
= 18026 18027
+ 5 113
= 17712 18029
all 18030
spec 34 5 2534
spec 18031 11036 18032
spec 18028 17649 18033
refl 18022
law 18035
subst 18025 18021 17651 18034 18036
+ 17 17679
+ 11744 25
= 18038 18039
spec 18031 17647 18032
spec 18040 18006 18041
subst 18020 18022 17652 18037 18042
refl 18016
law 18044
subst 18019 18015 17652 18043 18045
spec 18031 1 18032
spec 32 18007 18047
subst 18014 18016 17653 18046 18048
+ 17649 17768
+ 5 18050
+ 18002 17771
+ 17 18052
= 18053 25
= 18052 1
+ 11036 17648
+ 17647 18056
+ 1 18057
+ 10512 18058
+ 8373 18001
+ 11744 18060
+ 5 18061
+ 10531 18062
= 18063 1
+ 10512 18057
+ 1 18065
+ 10531 18061
+ 5 18067
= 18068 8
= 18067 1
+ 10512 18056
+ 17647 18071
+ 10531 18060
+ 11744 18073
= 18074 17679
+ 10531 17686
+ 10531 1
+ 8373 18077
= 18076 18078
+ 10666 1
+ 5 18080
= 17700 18081
all 18082
spec 34 10512 2534
spec 18083 11036 18084
spec 18079 17648 18085
refl 18072
law 18087
subst 18075 18071 18006 18086 18088
+ 10531 17679
+ 11744 18077
= 18090 18091
spec 18083 17647 18084
spec 18092 18056 18093
subst 18070 18072 18007 18089 18094
refl 18066
law 18096
subst 18069 18065 18007 18095 18097
+ 10531 8
+ 5 18077
= 18099 18100
spec 18083 1 18084
spec 18101 18057 18102
subst 18064 18066 18008 18098 18103
+ 17648 17768
+ 10512 18105
+ 18001 17771
+ 10531 18107
= 18108 18077
= 18107 1
+ 11036 112
+ 17647 18111
+ 1 18112
+ 7315 18113
+ 8373 127
+ 11744 18115
+ 5 18116
+ 7317 18117
= 18118 1
+ 7315 18112
+ 1 18120
+ 7317 18116
+ 5 18122
= 18123 8
= 18122 1
+ 7315 18111
+ 17647 18126
+ 7317 18115
+ 11744 18128
= 18129 17679
+ 7317 17686
+ 8373 17695
= 18131 18132
+ 9959 8
+ 5 9975
= 18134 18135
all 18136
spec 34 7315 2534
spec 18137 11036 18138
spec 18133 112 18139
refl 18127
law 18141
subst 18130 18126 18056 18140 18142
+ 7317 17679
+ 11744 17695
= 18144 18145
spec 18137 17647 18138
spec 18146 18111 18147
subst 18125 18127 18057 18143 18148
refl 18121
law 18150
subst 18124 18120 18057 18149 18151
+ 7317 8
+ 5 17695
= 18153 18154
spec 18137 1 18138
spec 18155 18112 18156
subst 18119 18121 18058 18152 18157
+ 112 17768
+ 7315 18159
+ 127 17771
+ 7317 18161
= 18162 17695
= 18161 1
+ 112 17767
+ 1 18165
+ 127 17770
+ 5 18167
= 18168 8
= 18167 1
+ 112 11036
+ 17647 18171
+ 127 8373
+ 11744 18173
= 18174 17679
= 128 12645
spec 15 112 2534
spec 18176 11036 18177
refl 18172
law 18179
subst 18175 18171 18111 18178 18180
+ 127 17679
+ 11744 128
= 18182 18183
+ 379 8
+ 5 2613
= 18185 18186
all 18187
spec 34 112 2534
spec 18188 17647 18189
spec 18184 11036 18190
subst 18170 18172 18112 18181 18191
refl 18166
law 18193
subst 18169 18165 18112 18192 18194
+ 5 128
= 10003 18196
spec 18188 1 18189
spec 18197 17767 18198
subst 18164 18166 18113 18195 18199
refl 18160
law 18201
subst 18163 18159 18113 18200 18202
+ 18001 1
+ 7317 128
= 18204 18205
+ 9959 5
+ 18207 1
= 18208 18134
all 18209
spec 23 7315 2534
spec 18210 112 18211
spec 18206 17768 18212
subst 18110 18160 18114 18203 18213
subst 18110 18114 18058 18158 18214
refl 18106
law 18216
subst 18109 18105 18058 18215 18217
+ 18002 1
+ 10531 18204
= 18219 18220
spec 17702 17648 17703
spec 18221 17768 18222
subst 18055 18106 18059 18218 18223
subst 18055 18059 18008 18104 18224
refl 18051
law 18226
subst 18054 18050 18008 18225 18227
+ 18003 1
+ 17 18219
= 18229 18230
spec 17714 17649 17715
spec 18231 17768 18232
subst 18005 18051 18009 18228 18233
subst 18005 18009 17653 18049 18234
+ 17650 16503
+ 18003 17639
= 18237 18229
= 17639 1
* 17761 1
* 17764 5
= 18241 1
* 2322 1
+ 55 18243
* 1172 5
+ 734 18245
= 18246 1
+ 1 18243
+ 5 18245
= 18249 8
= 18245 1
* 2321 1
+ 18252 11044
* 1171 5
+ 18254 8381
= 18255 1
+ 17647 11044
+ 11744 8381
= 18258 17679
refl 18257
law 18260
subst 18259 11044 11036 11049 18261
= 18255 11708
= 18254 1
* 127 11036
* 379 8373
= 18266 1
* 11085 379
* 7315 1
* 5 11044
= 18269 18270
spec 85 127 11041
spec 18271 379 18272
* 11007 379
* 4340 527
= 18275 7308
= 11044 11036
spec 66 127 2534
spec 18277 1 18278
refl 18274
law 18280
subst 18276 11007 11085 18279 18281
= 1 18275
spec 11423 1 11424
spec 10991 379 18284
subst 18283 18274 18265 18285 18281
subst 18267 18274 18268 18282 18286
subst 18267 18268 17647 18273 18287
* 127 11044
* 379 8381
= 18290 11044
refl 18289
law 18292
subst 18291 11044 11036 11049 18293
spec 11918 1 11919
subst 18264 18289 18265 18294 18295
subst 18264 18265 17647 18288 18296
refl 18253
law 18298
subst 18263 18252 17647 18297 18299
subst 18256 18257 17767 18262 18300
* 1172 1
+ 11916 7283
= 18302 18303
* 17909 1
+ 11942 59
= 18305 18306
all 18307
spec 80 2321 2534
spec 18308 379 18309
spec 18304 1 18310
subst 18251 18253 17767 18301 18311
refl 18248
law 18313
subst 18250 18243 17767 18312 18314
+ 1 18245
= 18246 18316
refl 18244
law 18318
subst 18317 55 1 11710 18319
subst 18247 18248 17768 18315 18320
* 17764 1
+ 55 18302
= 18322 18323
spec 9930 2322 9931
spec 18324 1 18325
subst 18242 18244 17768 18321 18326
= 17639 64
subst 18328 16037 17761 17984 17642
subst 18239 18240 17768 18327 18329
refl 18236
law 18331
subst 18238 16503 17768 18330 18332
+ 1 17639
= 17645 18334
= 17636 1
= 17636 12645
= 17635 1
= 17635 70
refl 17632
law 18340
subst 18339 16037 17761 17984 18341
subst 18338 17794 17657 17834 18342
refl 17633
law 18344
subst 18337 17632 17657 18343 18345
subst 18336 17682 17650 17718 18346
+ 17633 16503
refl 18348
law 18349
subst 18335 17633 17650 18347 18350
subst 17646 18236 18000 18333 18351
subst 17646 18000 17653 18235 18352
subst 17646 17653 17626 17999 18353
subst 17638 16503 17 17644 18354
subst 17631 17633 527 17634 18355
mp 17627 17628 18356
intro 18357
mp 17624 2534 18358
intro 18359
gen 18360
mp 17619 2534 18361
intro 18362
dne 18363
mp 17616 2534 18364
intro 18365
gen 18366
mp 480 17611 18367
intro 18368
dne 18369
mp 494 17605 18370
intro 18371
intro 18372
intro 18373
gen 18374
gen 18375
gen 18376
gen 18377
gen 18378
mp 504 17598 18379
intro 18380
+ 12346 17
* 681 18382
+ 112 18383
= 18384 1
* 1 3929
* 112 112
* 17 18387
* 1 18388
+ 17 3929
+ 5 18390
+ 18389 18391
+ 18386 18392
+ 10501 18393
+ 64 18394
* 5 18382
+ 18396 112
* 18397 576
+ 18398 17
= 1 18399
= 18399 1
+ 18389 18390
+ 18386 18402
+ 10501 18403
+ 64 18404
+ 18405 5
* 5 3897
* 127 127
* 112 18408
* 5 18409
+ 112 3897
+ 18410 18411
+ 18407 18412
+ 10542 18413
+ 7299 18414
+ 18415 17
= 18416 1
+ 18404 5
+ 64 18418
+ 18414 17
+ 7299 18420
= 18421 11260
= 18420 1
+ 18403 5
+ 10501 18424
+ 18413 17
+ 10542 18426
= 18427 10571
= 18426 1
+ 18402 5
+ 18386 18430
+ 18412 17
+ 18407 18432
+ 18407 1
= 18433 18434
= 18432 1
+ 18390 5
+ 18389 18437
+ 18411 17
+ 18410 18439
+ 18410 1
= 18440 18441
= 18439 1
+ 5 3929
+ 17 18444
+ 112 25
+ 17 113
= 18446 18447
all 18197
spec 34 17 2534
spec 18449 5 18450
spec 18448 3929 18451
+ 17 11238
+ 3897 17
+ 112 18454
= 18455 113
+ 3897 1
+ 1 3897
= 18457 18458
spec 15 3929 2534
spec 18459 5 18460
refl 18453
law 18462
subst 18456 11238 18444 18461 18463
+ 18411 1
+ 112 18457
= 18465 18466
spec 10005 3929 10006
spec 18467 5 18468
subst 18443 18453 18445 18464 18469
subst 18443 18445 18391 18452 18470
refl 18438
law 18472
subst 18442 18437 18391 18471 18473
+ 18412 1
+ 18410 18465
= 18475 18476
* 379 379
* 127 18478
* 17 18479
+ 18480 5
+ 18481 1
+ 18480 8
= 18482 18483
all 18484
spec 23 18389 2534
spec 18485 18390 18486
spec 18477 5 18487
subst 18436 18438 18392 18474 18488
refl 18431
law 18490
subst 18435 18430 18392 18489 18491
+ 18413 1
+ 18407 18475
= 18493 18494
* 17 2321
+ 18496 5
+ 18497 1
+ 18496 8
= 18498 18499
all 18500
spec 23 18386 2534
spec 18501 18402 18502
spec 18495 5 18503
subst 18429 18431 18393 18492 18504
refl 18425
law 18506
subst 18428 18424 18393 18505 18507
+ 18414 1
+ 10542 18493
= 18509 18510
spec 10946 18403 10947
spec 18511 5 18512
subst 18423 18425 18394 18508 18513
refl 18419
law 18515
subst 18422 18418 18394 18514 18516
+ 18415 1
+ 7299 18509
= 18518 18519
spec 12172 18404 12173
spec 18520 5 18521
subst 18417 18419 18395 18517 18522
= 18399 42
= 18398 1
+ 18386 17
+ 64 18526
* 18527 936
+ 18407 112
+ 7299 18529
* 18530 1170
= 18531 1
+ 64 10501
+ 18533 18403
+ 7299 10542
+ 18535 1
+ 7299 10571
= 18536 18537
spec 12172 10501 12173
spec 18538 18403 18539
* 64 936
* 18526 936
+ 18541 18542
* 7299 1170
* 18529 1170
+ 18544 18545
= 18546 1
+ 18533 18542
+ 18535 18545
= 18549 18536
= 18545 1
+ 18386 18389
+ 18552 18390
+ 18407 18410
+ 18554 1
+ 18407 18441
= 18555 18556
spec 18501 18389 18502
spec 18557 18390 18558
* 18386 936
* 17 936
+ 18560 18561
* 18407 1170
* 112 1170
+ 18563 18564
= 18565 1
+ 18552 18561
+ 18554 18564
= 18568 18555
= 18564 1
+ 17806 3929
* 112 51
+ 18572 3897
= 18573 18458
spec 53 17 2534
refl 18571
law 18576
subst 18574 17806 17 18575 18577
* 112 231
+ 18572 253
= 18579 18580
* 127 8
+ 4157 11007
= 18582 18583
all 18584
spec 74 17 2534
spec 18585 51 18586
spec 18581 112 18587
subst 18570 18571 18390 18578 18588
refl 18567
law 18590
subst 18569 18561 18390 18589 18591
+ 1 18564
= 18565 18593
= 18563 1
* 18386 51
* 18386 112
+ 18596 18597
* 18407 51
* 18407 127
+ 18599 18600
= 18601 1
+ 18386 18597
+ 18407 18600
= 18604 18434
= 18600 1
* 3929 112
* 1 18607
* 3897 127
* 5 18609
= 18610 59
* 3897 1
* 112 11007
= 18612 18613
* 4157 1
* 127 59
= 18615 18616
all 18617
spec 86 17 2534
spec 18618 112 18619
spec 18614 112 18620
refl 18608
law 18622
subst 18611 18607 18388 18621 18623
* 18407 1
* 5 18612
= 18625 18626
spec 85 3929 11041
spec 18627 112 18628
subst 18606 18608 18389 18624 18629
refl 18603
law 18631
subst 18605 18597 18389 18630 18632
+ 1 18600
= 18601 18634
spec 53 18386 2534
refl 18598
law 18637
subst 18635 18596 18386 18636 18638
subst 18602 18603 18552 18633 18639
* 18407 231
+ 18599 18625
= 18641 18642
* 18496 8
* 18496 5
* 18496 1
+ 18645 18646
= 18644 18647
all 18648
spec 74 18386 2534
spec 18649 51 18650
spec 18643 112 18651
subst 18595 18598 18552 18640 18652
refl 18562
law 18654
subst 18594 18560 18552 18653 18655
subst 18566 18567 18553 18592 18656
* 18529 1
+ 18625 253
= 18658 18659
* 18497 1
+ 18646 59
= 18661 18662
all 18663
spec 80 18386 2534
spec 18664 17 18665
spec 18660 936 18666
subst 18551 18562 18553 18657 18667
subst 18551 18553 18403 18559 18668
refl 18548
law 18670
subst 18550 18542 18403 18669 18671
+ 1 18545
= 18546 18673
= 18544 1
* 64 51
+ 18676 11185
* 7299 51
+ 18678 11188
= 18679 1
+ 64 11185
+ 7299 11188
= 18682 11260
refl 18681
law 18684
subst 18683 11185 10501 11230 18685
+ 1 11188
= 18679 18687
spec 53 64 2534
refl 18677
law 18690
subst 18688 18676 64 18689 18691
subst 18680 18681 18533 18686 18692
* 7299 231
+ 18678 11226
= 18694 18695
spec 12133 51 12134
spec 18696 112 18697
subst 18675 18677 18533 18693 18698
refl 18543
law 18700
subst 18674 18541 18533 18699 18701
subst 18547 18548 18534 18672 18702
* 18530 1
+ 11226 18658
= 18704 18705
spec 11242 18526 11243
spec 18706 936 18707
subst 18532 18543 18534 18703 18708
subst 18532 18534 18405 18540 18709
* 18527 298
* 18530 576
= 18712 18704
= 576 1
+ 112 51
spec 18176 51 18177
= 1 17958
= 17958 1
s 6882
= 17962 193
add0 112
law 18721
refl 18719
law 18723
subst 18720 6882 112 18722 18724
addS 112 0
law 18726
subst 18718 18719 298 18725 18727
refl 18715
law 18729
subst 18717 18715 298 18728 18730
subst 18714 18715 936 18716 18731
refl 18711
law 18733
subst 18713 298 936 18732 18734
* 1 576
= 18398 18736
= 18397 1
+ 64 18386
+ 18739 17
+ 7299 18407
+ 18741 1
+ 7299 18434
= 18742 18743
spec 12172 18386 12173
spec 18744 17 18745
= 18397 3442
= 18396 1
* 1 18444
* 5 25
+ 7299 59
= 18750 18751
spec 73 5 17852
spec 18752 3929 18753
= 18396 59
= 18382 1
= 18382 42
= 11007 11085
spec 66 112 2534
spec 18758 17 18759
refl 460
law 18761
subst 18757 363 3929 18760 18762
subst 18756 11238 18444 18461 18763
refl 463
law 18765
subst 18755 460 18444 18764 18766
subst 18748 18749 18739 18754 18767
refl 464
law 18769
subst 18747 463 18739 18768 18770
subst 18738 18740 18527 18746 18771
refl 465
law 18773
subst 18737 464 18527 18772 18774
subst 18525 18711 18528 18735 18775
subst 18525 18528 18405 18710 18776
refl 466
law 18778
subst 18524 465 18405 18777 18779
subst 18401 18406 18395 18523 18780
subst 18400 466 18395 18781 18779
+ 18389 18444
+ 18386 18783
+ 10501 18784
+ 64 18785
+ 17 18786
+ 17 3897
+ 18410 18788
+ 18407 18789
+ 10542 18790
+ 7299 18791
+ 112 18792
= 18793 1
+ 17 18785
+ 64 18795
+ 112 18791
+ 7299 18797
= 18798 11260
= 18797 1
+ 17 18784
+ 10501 18801
+ 112 18790
+ 10542 18803
= 18804 10571
= 18803 1
+ 17 18783
+ 18386 18807
+ 112 18789
+ 18407 18809
= 18810 18434
= 18809 1
+ 18389 18445
+ 112 18788
+ 18410 18814
= 18815 18441
refl 18813
law 18817
subst 18816 18445 18391 18452 18818
+ 112 18441
+ 18410 113
= 18820 18821
spec 18449 18389 18450
spec 18822 18444 18823
subst 18812 18813 18392 18819 18824
refl 18808
law 18826
subst 18811 18807 18392 18825 18827
+ 112 18434
+ 18407 113
= 18829 18830
spec 18449 18386 18450
spec 18831 18783 18832
subst 18806 18808 18393 18828 18833
refl 18802
law 18835
subst 18805 18801 18393 18834 18836
+ 112 10571
+ 10542 113
= 18838 18839
spec 18449 10501 18450
spec 18840 18784 18841
subst 18800 18802 18394 18837 18842
refl 18796
law 18844
subst 18799 18795 18394 18843 18845
+ 112 11260
+ 7299 113
= 18847 18848
spec 18449 64 18450
spec 18849 18785 18850
subst 18794 18796 18395 18846 18851
= 18384 113
= 18383 1
+ 1 7331
+ 51 18855
* 18856 18444
+ 5 10510
+ 51 18858
* 18859 18788
= 18860 1
+ 10501 18552
+ 64 18862
+ 18444 18863
+ 10542 18554
+ 7299 18865
+ 18788 18866
= 18867 1
+ 18389 3929
+ 18386 18869
+ 10501 18870
+ 64 18871
+ 5 18872
+ 18410 3897
+ 18407 18874
+ 10542 18875
+ 7299 18876
+ 17 18877
= 18878 1
+ 5 18871
+ 64 18880
+ 17 18876
+ 7299 18882
= 18883 11260
= 18882 1
+ 5 18870
+ 10501 18886
+ 17 18875
+ 10542 18888
= 18889 10571
= 18888 1
+ 5 18869
+ 18386 18892
+ 17 18874
+ 18407 18894
= 18895 18434
+ 17 18441
+ 18410 25
= 18897 18898
spec 18031 18389 18032
spec 18899 3929 18900
refl 18893
law 18902
subst 18896 18892 18783 18901 18903
+ 17 18434
+ 18407 25
= 18905 18906
spec 18031 18386 18032
spec 18907 18869 18908
subst 18891 18893 18784 18904 18909
refl 18887
law 18911
subst 18890 18886 18784 18910 18912
+ 17 10571
+ 10542 25
= 18914 18915
spec 18031 10501 18032
spec 18916 18870 18917
subst 18885 18887 18785 18913 18918
refl 18881
law 18920
subst 18884 18880 18785 18919 18921
+ 17 11260
+ 7299 25
= 18923 18924
spec 18031 64 18032
spec 18925 18871 18926
subst 18879 18881 18786 18922 18927
+ 3929 18863
+ 5 18929
+ 3897 18866
+ 17 18931
= 18932 25
= 18931 1
+ 3929 18862
+ 64 18935
+ 3897 18865
+ 7299 18937
= 18938 11260
= 18937 1
+ 3929 18552
+ 10501 18941
+ 3897 18554
+ 10542 18943
= 18944 10571
= 18943 1
+ 3929 18389
+ 18386 18947
+ 3897 18410
+ 18407 18949
= 18950 18434
spec 18459 18389 18460
refl 18948
law 18953
subst 18951 18947 18869 18952 18954
+ 3897 18434
+ 18407 18457
= 18956 18957
+ 2321 8
+ 2321 1
+ 5 18960
= 18959 18961
all 18962
spec 34 3929 2534
spec 18963 18386 18964
spec 18958 18389 18965
subst 18946 18948 18870 18955 18966
refl 18942
law 18968
subst 18945 18941 18870 18967 18969
+ 3897 10571
+ 10542 18457
= 18971 18972
spec 18963 10501 18964
spec 18973 18552 18974
subst 18940 18942 18871 18970 18975
refl 18936
law 18977
subst 18939 18935 18871 18976 18978
+ 3897 11260
+ 7299 18457
= 18980 18981
spec 18963 64 18964
spec 18982 18862 18983
subst 18934 18936 18872 18979 18984
refl 18930
law 18986
subst 18933 18929 18872 18985 18987
+ 18788 1
+ 17 18457
= 18989 18990
spec 17714 3929 17715
spec 18991 18863 18992
subst 18868 18930 18873 18988 18993
subst 18868 18873 18786 18928 18994
* 51 18444
* 18855 18444
+ 18996 18997
* 51 18788
* 18858 18788
+ 18999 19000
= 19001 1
+ 18444 18997
+ 18788 19000
= 19004 18989
= 19000 1
+ 10501 18389
+ 18739 19007
+ 10542 18410
+ 18741 19009
= 19010 1
+ 18386 19007
+ 64 19012
+ 18407 19009
+ 7299 19014
= 19015 11260
+ 18407 10571
+ 10542 18434
= 19017 19018
+ 18496 1
+ 5 19020
= 18499 19021
all 19022
spec 34 18386 2534
spec 19023 10501 19024
spec 19019 18389 19025
refl 19013
law 19027
subst 19016 19012 18862 19026 19028
spec 18744 19007 18745
subst 19011 19013 18863 19029 19030
* 7331 18444
+ 18749 19032
* 5 18788
* 10510 18788
+ 19034 19035
= 19036 1
+ 18739 19032
+ 18741 19035
= 19039 18742
= 19035 1
* 7331 5
* 7331 3929
+ 19042 19043
* 10510 17
* 10510 3897
+ 19045 19046
= 19047 1
+ 10501 19043
+ 10542 19046
= 19050 10571
= 19046 1
* 112 3929
* 1 19053
* 127 3897
* 5 19055
= 19056 59
= 19055 1
* 363 112
* 12346 127
= 19060 11085
refl 19059
law 19062
subst 19061 363 3929 18760 19063
= 1 19060
* 12346 1
* 127 253
= 19066 19067
spec 10992 17 10993
spec 19068 112 19069
subst 19065 19059 19053 19070 19063
subst 19058 19059 18607 19064 19071
subst 19058 18607 18388 18621 19072
refl 19054
law 19074
subst 19057 19053 18388 19073 19075
* 10510 1
* 5 11007
= 19077 19078
spec 85 112 11041
spec 19079 3929 19080
subst 19052 19054 18389 19076 19081
refl 19049
law 19083
subst 19051 19043 18389 19082 19084
+ 1 19046
= 19047 19086
= 19045 1
* 1 148
* 5 146
= 19090 59
spec 18758 5 18759
refl 19089
law 19093
subst 19091 148 10500 19092 19094
spec 19079 5 19080
subst 19088 19089 10501 19095 19096
refl 19044
law 19098
subst 19087 19042 10501 19097 19099
subst 19048 19049 19007 19085 19100
* 10510 25
+ 19045 19077
= 19102 19103
* 7294 8
* 7294 5
* 7294 1
+ 19106 19107
= 19105 19108
all 19109
spec 74 7331 2534
spec 19110 5 19111
spec 19104 3929 19112
subst 19041 19044 19007 19101 19113
refl 19038
law 19115
subst 19040 19032 19007 19114 19116
+ 1 19035
= 19036 19118
refl 19033
law 19120
subst 19119 18749 18739 18754 19121
subst 19037 19038 19008 19117 19122
* 18858 1
+ 59 19077
= 19124 19125
spec 79 7331 17877
spec 19126 18444 19127
subst 19006 19033 19008 19123 19128
subst 19006 19008 18863 19031 19129
refl 19003
law 19131
subst 19005 18997 18863 19130 19132
+ 1 19000
= 19001 19134
= 18999 1
* 51 3929
+ 734 19137
* 51 3897
+ 890 19139
= 19140 1
+ 5 19137
+ 17 19139
= 19143 25
spec 56 3929 2534
refl 19142
law 19146
subst 19144 19137 3929 19145 19147
+ 1 19139
= 19140 19149
refl 19138
law 19151
subst 19150 734 5 11329 19152
subst 19141 19142 18444 19148 19153
* 51 25
+ 890 55
= 19155 19156
spec 11162 5 11163
spec 19157 3929 19158
subst 19136 19138 18444 19154 19159
refl 18998
law 19161
subst 19135 18996 18444 19160 19162
subst 19002 19003 18864 19133 19163
* 18859 1
+ 55 19124
= 19165 19166
spec 9930 18855 9931
spec 19167 18444 19168
subst 18861 18998 18864 19164 19169
subst 18861 18864 18786 18995 19170
* 18856 460
* 18859 18382
= 19173 19165
refl 19172
law 19175
subst 19174 460 18444 18764 19176
* 1 18382
= 18383 19178
= 681 1
+ 18855 51
+ 18858 51
= 19182 1
+ 51 7331
+ 1 19184
+ 5 231
= 19186 9569
spec 34 1 2534
spec 33 51 19188
spec 19187 7331 19189
+ 7331 51
+ 1 19191
+ 10510 51
+ 5 19193
= 19194 8
+ 10510 1
+ 1 10510
= 19196 19197
spec 15 7331 2534
spec 19198 51 19199
refl 19192
law 19201
subst 19195 19191 19184 19200 19202
+ 18858 1
+ 5 19196
= 19204 19205
spec 22 7331 17755
spec 19206 51 19207
subst 19183 19192 19185 19203 19208
subst 19183 19185 18856 19190 19209
s 18855
= 1 19182
+ 18855 0
s 19213
+ 18858 0
s 19215
= 19216 193
add0 18855
law 19218
refl 19214
law 19220
subst 19217 19213 18855 19219 19221
addS 18855 0
law 19223
subst 19183 19214 19211 19222 19224
refl 19181
law 19226
subst 19212 19181 19211 19225 19227
= 681 193
= 583 1
* 936 1
* 1170 5
= 19232 1
+ 55 253
+ 734 4157
= 19235 1
+ 1 253
+ 5 4157
= 19238 8
spec 18758 1 18759
refl 19237
law 19241
subst 19239 253 7331 19240 19242
+ 1 4157
= 19235 19244
refl 19234
law 19246
subst 19245 55 1 11710 19247
subst 19236 19237 18855 19243 19248
* 1170 1
+ 55 11007
= 19250 19251
spec 9930 112 9931
spec 19252 1 19253
subst 19233 19234 18855 19249 19254
= 583 64
refl 303
law 19257
subst 19256 298 936 18732 19258
subst 19230 19231 18855 19255 19259
refl 459
law 19261
subst 19229 303 18855 19260 19262
subst 19180 19211 19181 19228 19263
subst 19180 19181 18856 19210 19264
refl 461
law 19266
subst 19179 459 18856 19265 19267
subst 18854 19172 18857 19177 19268
subst 18854 18857 18786 19171 19269
refl 462
law 19271
subst 18853 461 18786 19270 19272
subst 18385 18787 18395 18852 19273
subst 18385 18395 466 18782 19274
gen 19275
gen 19276
gen 19277
gen 19278
mp 471 18381 19279
intro 19280
imp 438 17212
all 19282
imp 19283 89
all 19284
imp 19285 89
imp 204 19286
all 19287
spec 19287 1 2534
spec 92 1 2534
mp 92 19289 19290
intro 19291
imp 302 17212
all 19293
imp 19294 89
all 19295
imp 19296 89
imp 394 19297
imp 19287 19298
all 19299
imp 1645 449
all 19301
imp 19302 89
all 19303
imp 19304 89
imp 97 19305
ind 19287
* 6 112
s 19308
* 19309 1
* 318 0
s 19311
= 19310 19312
imp 19313 89
all 19314
imp 19315 89
imp 1645 19316
all 19317
spec 19303 0 2534
spec 181 1 2534
imp 97 186
imp 752 19321
all 13963
spec 125 193 2534
spec 19323 0 19324
spec 19322 1 19325
mp 1645 19326 2534
mp 97 19327 4860
mp 180 19320 19328
intro 19329
dne 19330
intro 19331
gen 19332
mp 19318 19319 19333
intro 19334
intro 19335
mp 19306 19307 19336
spec 16462 5 16463
mp 102 19338 16465
mp 394 19339 2534
mp 204 2534 19340
* 16068 17
s 19342
= 17222 19343
imp 19344 89
all 19345
imp 19346 89
imp 6722 19347
all 19348
imp 19349 89
all 19350
imp 19351 89
* 399 5
= 19353 17412
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
* 529 5
= 19360 17423
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
imp 6680 19367
imp 3574 19368
imp 16066 19369
imp 2728 19370
imp 15685 16112
imp 244 19372
all 19373
* 700 5
s 17448
= 19375 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 394 19383
imp 2611 19384
imp 19374 19385
imp 2337 19386
all 19387
= 59 705
imp 19389 89
all 19390
imp 19391 89
imp 378 19392
imp 244 19393
all 19394
* 789 5
* 15235 1
s 19397
= 19396 19398
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 394 19405
imp 390 19406
imp 19395 19407
imp 1188 19408
all 19409
all 19410
spec 415 112 2534
spec 19411 17 19412
spec 19388 17 19413
spec 19371 5 19414
mp 374 19415 2534
mp 386 19416 2534
spec 92 17 2534
mp 2676 19417 19418
mp 811 19419 2534
= 7 578
imp 19421 89
all 19422
imp 19423 89
* 17534 17
s 19425
= 17566 19426
imp 19427 89
all 19428
imp 19429 89
imp 19424 19430
all 19431
imp 19432 89
all 19433
imp 19434 89
= 7 844
imp 19436 89
all 19437
imp 19438 89
* 16324 1
* 16352 17
s 19441
= 19440 19442
imp 19443 89
all 19444
imp 19445 89
imp 19439 19446
all 19447
imp 19448 89
all 19449
imp 19450 89
* 127 19426
+ 19452 17
* 17534 19453
s 19454
= 17566 19455
imp 19456 89
all 19457
imp 19458 89
imp 19424 19459
all 19460
* 17 17412
+ 19462 1
spec 19449 19463 2534
* 789 1
= 19465 5
imp 19466 89
all 19467
imp 19468 89
s 17639
* 17271 19470
* 112 19470
+ 19472 5
* 16068 19473
s 19474
= 1 19455
* 17534 1
s 19477
* 127 19478
+ 19479 1
* 17534 19480
s 19481
* 17536 19478
= 19482 19483
* 16352 1
s 19485
* 5 19486
+ 19487 1
* 16352 19488
s 19489
* 16352 5
s 19491
* 19492 19486
= 19490 19493
all 19494
spec 426 16068 2534
spec 19495 112 19496
spec 19484 5 19497
refl 19475
law 19499
subst 19476 19475 19471 19498 19500
imp 3956 89
* 17536 19426
= 17566 19503
imp 19504 89
all 19505
imp 19506 89
* 16352 379
s 19508
= 19465 19509
imp 19510 89
all 19511
imp 19512 89
* 19509 5
= 19465 19514
imp 19515 89
all 19516
imp 19517 89
imp 19513 19518
= 17493 17
imp 19520 89
all 19521
imp 19522 89
= 17493 69
imp 19524 89
all 19525
imp 19526 89
imp 19523 19527
all 19528
* 193 527
s 19530
spec 264 19531 2534
spec 19529 17271 19532
spec 19519 19470 19533
= 7 379
imp 19535 89
all 19536
imp 19537 89
= 19440 19509
imp 19539 89
all 19540
imp 19541 89
imp 17563 19542
spec 19543 1 2534
spec 209 127 17163
spec 267 1 2534
spec 266 127 19546
mp 19424 19547 2534
mp 3467 19545 19548
mp 19502 19549 2534
mp 19538 19544 19550
mp 17570 19534 19551
mp 19507 2534 19552
intro 19553
* 16352 112
s 19555
* 19509 19556
= 19440 19557
imp 19558 89
all 19559
imp 19560 89
subst 2667 1 127 2534 2827
* 844 705
s 19563
* 19564 1
= 19565 5
imp 19566 89
all 19567
imp 19568 89
* 19470 17271
= 1 19503
* 17536 1
* 1 17536
= 19572 19573
spec 66 17271 2534
spec 19574 19470 19575
refl 19471
law 19577
subst 19571 19471 19570 19576 19578
* 15205 1
= 19580 19426
imp 19581 89
all 19582
imp 19583 89
= 19565 19556
imp 19585 89
all 19586
imp 19587 89
* 19556 5
= 19565 19589
imp 19590 89
all 19591
imp 19592 89
imp 19588 19593
* 1406 794
s 19595
* 19596 1
= 19597 17
imp 19598 89
all 19599
imp 19600 89
= 19597 69
imp 19602 89
all 19603
imp 19604 89
imp 19601 19605
all 19606
spec 264 15176 2534
spec 19607 19470 19608
spec 19594 17271 19609
* 15176 17
= 19611 19470
spec 19582 17 2534
mp 19612 19613 2534
intro 19614
mp 19584 19610 19615
subst 19569 19570 19471 19579 19616
subst 19561 127 1 19562 19617
mp 19507 2534 19618
intro 19619
mp 19502 19554 19620
intro 19621
dne 19622
subst 19469 19471 19475 19501 19623
intro 19624
gen 19625
mp 19461 19464 19626
intro 19627
mp 19451 2534 19628
intro 19629
gen 19630
mp 19356 2534 19631
intro 19632
dne 19633
mp 19435 2534 19634
intro 19635
gen 19636
mp 19359 19420 19637
intro 19638
dne 19639
mp 19352 2534 19640
intro 19641
gen 19642
mp 19285 19341 19643
intro 19644
dne 19645
intro 19646
intro 19647
gen 19648
mp 19300 19337 19649
mp 19288 19292 19650
intro 19651
intro 19652
gen 19653
gen 19654
mp 458 19281 19655
intro 19656
s 148
* 17 19658
+ 19659 5
* 112 19660
s 19661
= 19662 1
* 17 17
* 5 19664
* 1 19665
+ 11271 7299
+ 19666 19667
+ 51 19668
* 14036 19658
= 1 19670
= 19670 1
+ 51 7299
+ 51 11271
* 19673 19674
+ 51 3929
+ 51 10500
* 19676 19677
= 19678 1
+ 19666 7299
+ 19674 19680
* 5 18388
+ 19682 3929
+ 19677 19683
= 19684 1
+ 11271 19680
+ 51 19686
+ 10500 19683
+ 51 19688
= 19689 231
+ 19682 1
+ 10500 19691
+ 10500 1
+ 19682 19693
= 19692 19694
+ 10541 8
+ 10541 1
+ 5 19697
= 19696 19698
all 19699
spec 34 11271 2534
spec 19700 19666 19701
spec 19695 7299 19702
refl 19687
law 19704
subst 19690 19686 19668 19703 19705
+ 19677 1
+ 51 19693
= 19707 19708
spec 9571 11271 9572
spec 19709 19680 19710
subst 19685 19687 19669 19706 19711
* 51 19674
* 7299 19674
+ 19713 19714
* 51 19677
* 3929 19677
+ 19716 19717
= 19718 1
+ 19674 19714
+ 19677 19717
= 19721 19707
= 19717 1
+ 7299 19666
+ 3929 1
+ 1 3929
= 19725 19726
spec 15 7299 2534
spec 19727 19666 19728
* 7299 11271
+ 18678 19730
* 3929 51
* 3929 10500
+ 19732 19733
= 19734 1
+ 7299 19730
+ 3929 19733
= 19737 19725
= 19733 1
* 1 19664
* 5 19740
* 5 18387
* 17 19742
= 19743 1
* 64 19664
spec 11228 19664 11229
* 59 19664
* 69 18387
* 1 18387
= 19748 19749
refl 19747
law 19751
subst 19750 59 64 11274 19752
= 1 19748
spec 84 19664 11279
subst 19754 19747 19741 19755 19752
subst 19744 19747 19745 19753 19756
subst 19744 19745 19666 19746 19757
* 17 11271
* 5 19759
* 112 10500
* 17 19761
= 19762 70
= 19761 1
* 11271 17
* 10500 1
* 5 253
= 19766 19767
spec 85 17 11041
spec 19768 17 19769
* 70 17
* 148 112
= 19772 7331
spec 7354 1 7355
refl 19771
law 19775
subst 19773 70 11271 19774 19776
= 1 19772
spec 18618 1 18619
spec 7323 17 19779
subst 19778 19771 19759 19780 19776
subst 19764 19771 19765 19777 19781
subst 19764 19765 19740 19770 19782
refl 19760
law 19784
subst 19763 19759 19740 19783 19785
spec 7365 11271 7366
subst 19739 19760 19741 19786 19787
subst 19739 19741 19666 19758 19788
refl 19736
law 19790
subst 19738 19730 19666 19789 19791
+ 1 19733
= 19734 19793
spec 53 7299 2534
refl 19731
law 19796
subst 19794 18678 7299 19795 19797
subst 19735 19736 19724 19792 19798
* 3929 231
+ 19732 7363
= 19800 19801
* 3897 8
* 3897 5
+ 19804 18612
= 19803 19805
all 19806
spec 74 7299 2534
spec 19807 51 19808
spec 19802 11271 19809
subst 19723 19731 19724 19799 19810
subst 19723 19724 19680 19729 19811
refl 19720
law 19813
subst 19722 19714 19680 19812 19814
+ 1 19717
= 19718 19816
= 19716 1
* 51 11271
+ 15353 19819
* 51 10500
+ 15353 19821
= 19822 1
+ 51 19819
+ 51 19821
= 19825 231
spec 56 11271 2534
refl 19824
law 19828
subst 19826 19819 11271 19827 19829
+ 1 19821
= 19822 19831
refl 19820
law 19833
subst 19832 15353 51 2829 19834
subst 19823 19824 19674 19830 19835
* 51 231
+ 15353 55
= 19837 19838
spec 11162 51 11163
spec 19839 11271 19840
subst 19818 19820 19674 19836 19841
refl 19715
law 19843
subst 19817 19713 19674 19842 19844
subst 19719 19720 19681 19815 19845
* 19676 1
+ 55 7363
= 19847 19848
spec 9930 7299 9931
spec 19849 19674 19850
subst 19679 19715 19681 19846 19851
subst 19679 19681 19669 19712 19852
* 19673 417
* 19676 19658
= 19855 19847
= 19658 1
+ 11271 51
+ 1 10500
= 19693 19859
spec 15 11271 2534
spec 19860 51 19861
s 11271
+ 10500 51
= 1 19864
= 19864 1
+ 11271 0
s 19867
+ 10500 0
s 19869
= 19870 193
add0 11271
law 19872
refl 19868
law 19874
subst 19871 19867 11271 19873 19875
addS 11271 0
law 19877
subst 19866 19868 19863 19876 19878
refl 19858
law 19880
subst 19865 19858 19863 19879 19881
= 19658 193
refl 417
law 19884
subst 19883 70 11271 19774 19885
subst 19857 19863 19858 19882 19886
subst 19857 19858 19674 19862 19887
refl 19854
law 19889
subst 19856 417 19674 19888 19890
* 1 19658
= 19670 19892
= 14036 1
+ 7299 51
spec 19727 51 19728
s 7299
+ 3929 51
= 1 19898
= 19898 1
+ 7299 0
s 19901
+ 3929 0
s 19903
= 19904 193
add0 7299
law 19906
refl 19902
law 19908
subst 19905 19901 7299 19907 19909
addS 7299 0
law 19911
subst 19900 19902 19897 19910 19912
refl 19895
law 19914
subst 19899 19895 19897 19913 19915
= 14036 193
refl 422
law 19918
subst 19917 69 7299 7356 19919
subst 19894 19897 19895 19916 19920
subst 19894 19895 19673 19896 19921
refl 423
law 19923
subst 19893 422 19673 19922 19924
subst 19672 19854 19675 19891 19925
subst 19672 19675 19669 19853 19926
subst 19671 423 19669 19927 19924
+ 19668 51
+ 10500 3929
+ 19682 19930
+ 19931 51
= 19932 1
+ 51 19667
+ 19666 19934
+ 19682 231
+ 51 19691
= 19936 19937
* 17 18409
+ 19939 8
+ 19939 1
+ 5 19941
= 19940 19942
all 19943
spec 34 19666 2534
spec 19944 51 19945
spec 19938 19667 19946
+ 19667 51
+ 19666 19948
+ 19930 51
+ 19682 19950
= 19951 19691
= 19950 1
+ 11271 19673
+ 10500 231
= 19955 19708
spec 19700 51 19701
spec 19956 7299 19957
+ 11271 19895
+ 10500 19898
= 19960 19693
refl 19959
law 19962
subst 19961 19895 19673 19896 19963
+ 19930 1
+ 10500 19725
= 19965 19966
+ 10541 5
+ 19968 1
= 19969 19696
all 19970
spec 23 11271 2534
spec 19971 7299 19972
spec 19967 51 19973
subst 19953 19959 19954 19964 19974
subst 19953 19954 19934 19958 19975
refl 19949
law 19977
subst 19952 19948 19934 19976 19978
+ 19931 1
+ 19682 19965
= 19980 19981
+ 19939 5
+ 19983 1
= 19984 19940
all 19985
spec 23 19666 2534
spec 19986 19667 19987
spec 19982 51 19988
subst 19933 19949 19935 19979 19989
subst 19933 19935 19669 19947 19990
s 19668
= 1 19932
+ 19668 0
s 19994
+ 19931 0
s 19996
= 19997 193
add0 19668
law 19999
refl 19995
law 20001
subst 19998 19994 19668 20000 20002
addS 19668 0
law 20004
subst 19933 19995 19992 20003 20005
refl 19929
law 20007
subst 19993 19929 19992 20006 20008
= 19662 193
= 19661 1
* 1 7299
+ 20012 5
+ 1 20013
* 17 20014
* 5 3929
+ 20016 17
+ 5 20017
* 112 20018
= 20019 1
* 17 20013
+ 70 20021
* 112 20017
+ 148 20023
= 20024 1
+ 11271 20021
+ 10500 20023
= 20027 19693
= 20023 1
* 17 20012
+ 20030 69
* 112 20016
+ 20032 363
= 20033 1
+ 19666 69
+ 19682 363
= 20036 19691
refl 20035
law 20038
subst 20037 69 7299 7356 20039
+ 1 363
= 20033 20041
= 20032 1
* 17 7299
* 1 20044
* 5 19053
= 20046 59
= 19053 1
* 7299 17
spec 7365 17 7366
* 69 17
= 19059 7331
refl 20051
law 20053
subst 20052 69 7299 7356 20054
= 1 19059
* 363 1
* 112 70
= 20057 20058
spec 18618 5 18619
spec 20059 17 20060
subst 20056 20051 20044 20061 20054
subst 20048 20051 20049 20055 20062
subst 20048 20049 19665 20050 20063
refl 20045
law 20065
subst 20047 20044 19665 20064 20066
* 11271 7299
spec 19768 7299 19769
* 70 7299
* 148 3929
= 20071 18386
refl 20070
law 20073
subst 20072 70 11271 19774 20074
= 1 20071
spec 7323 7299 19779
subst 20076 20070 20030 20077 20074
subst 20043 20070 20068 20075 20078
subst 20043 20068 20045 20069 20079
subst 20043 20045 19666 20067 20080
refl 20031
law 20082
subst 20042 20030 19666 20081 20083
subst 20034 20035 19680 20040 20084
+ 20016 1
* 112 20086
+ 20032 253
= 20087 20088
spec 18585 20012 18586
spec 20089 5 20090
subst 20029 20031 19680 20085 20091
refl 20026
law 20093
subst 20028 20021 19680 20092 20094
+ 1 20023
= 20024 20096
refl 20022
law 20098
subst 20097 70 11271 19774 20099
subst 20025 20026 19686 20095 20100
spec 18585 1 18586
spec 11691 20013 20102
subst 20020 20022 19686 20101 20103
subst 20020 19686 19668 19703 20104
= 19661 253
= 19660 1
+ 20013 1
+ 20017 5
= 20109 1
+ 20012 13
+ 20016 8
+ 5 20086
= 20112 20113
* 17 3897
+ 20115 8
+ 20115 1
+ 5 20117
= 20116 20118
all 20119
spec 34 20012 2534
spec 20120 1 20121
spec 20114 5 20122
+ 20012 8
+ 20016 18
= 20125 20086
refl 20124
law 20127
subst 20126 8 13 17989 20128
+ 20017 1
+ 20016 25
= 20130 20131
+ 20115 5
+ 20133 1
= 20134 20116
all 20135
spec 23 20012 2534
spec 20136 5 20137
spec 20132 1 20138
subst 20110 20124 20111 20129 20139
subst 20110 20111 20014 20123 20140
= 19660 13
= 19659 1
* 5 19674
* 17 19677
= 20145 1
+ 5 20012
spec 17185 20012 17186
* 5 11271
+ 7132 20149
* 17 10500
+ 17806 20151
= 20152 1
+ 5 20149
+ 17 20151
= 20155 25
= 20151 1
* 64 17
spec 11228 17 11229
* 59 17
* 69 112
= 20161 7331
refl 20160
law 20163
subst 20162 59 64 11274 20164
= 1 20161
spec 84 17 11279
subst 20166 20160 20149 20167 20164
subst 20157 20160 20158 20165 20168
subst 20157 20158 20012 20159 20169
refl 20154
law 20171
subst 20156 20149 20012 20170 20172
+ 1 20151
= 20152 20174
refl 20150
law 20176
subst 20175 7132 5 17824 20177
subst 20153 20154 20147 20173 20178
spec 17831 11271 17832
subst 20146 20150 20147 20179 20180
subst 20146 20147 20013 20148 20181
= 19659 70
refl 418
law 20184
subst 20183 417 19674 19888 20185
subst 20143 20144 20013 20182 20186
refl 419
law 20188
subst 20142 418 20013 20187 20189
subst 20107 20108 20014 20141 20190
refl 420
law 20192
subst 20106 419 20014 20191 20193
subst 20011 20015 19668 20105 20194
refl 421
law 20196
subst 20010 420 19668 20195 20197
subst 19663 19992 19929 20009 20198
subst 19663 19929 19669 19991 20199
subst 19663 19669 423 19928 20200
gen 20201
gen 20202
gen 20203
mp 427 19657 20204
intro 20205
* 3860 5
* 15176 1
s 20208
= 20207 20209
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
= 58 379
imp 20217 89
all 20218
spec 16065 193 2534
spec 235 1 2534
mp 235 20220 20221
imp 650 186
imp 15966 20223
spec 19323 17 19324
spec 20224 112 20225
+ 193 5
= 20227 17
spec 436 5 2534
+ 6 17
= 20230 1
+ 51 13
+ 168 5
= 1 20233
= 20233 1
+ 956 5
= 20236 1
+ 51 18
= 20238 231
refl 9569
law 20240
subst 20239 8 13 17989 20241
+ 956 1
+ 51 25
= 20243 20244
spec 9571 5 9572
spec 20245 1 20246
subst 20237 9569 20232 20242 20247
= 20233 13
= 168 1
+ 5 51
spec 17185 51 17186
+ 17 51
= 1 20253
= 20253 1
s 6872
s 6874
= 20257 193
refl 20256
law 20259
subst 20258 6872 5 7127 20260
addS 5 0
law 20262
subst 20255 20256 6 20261 20263
refl 20251
law 20265
subst 20254 20251 6 20264 20266
subst 20250 20251 2729 20252 20267
refl 7
law 20269
subst 20249 6 2729 20268 20270
subst 20235 9568 20232 20248 20271
subst 20234 7 20232 20272 20270
+ 231 5
spec 9571 1 9572
spec 9570 5 20275
= 20230 42
= 6 1
spec 15 1 2534
spec 14 51 20279
= 1 20251
= 20251 1
s 14005
= 20256 193
refl 20283
law 20285
subst 20284 14005 1 14019 20286
addS 1 0
law 20288
subst 20282 20283 193 20287 20289
refl 15456
law 20291
subst 20281 15456 193 20290 20292
subst 20278 15456 231 20280 20293
refl 20227
law 20295
subst 20277 193 231 20294 20296
subst 20231 20274 20232 20276 20297
subst 20231 20232 7 20273 20298
subst 20231 7 17 2534 20299
mp 20228 20229 20300
intro 20301
mp 438 20226 20302
mp 977 20303 2534
mp 6680 20222 20304
* 16207 5
s 19580
= 20306 20307
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
* 3860 1
* 3859 3859
* 3859 20316
s 20317
= 20315 20318
imp 20319 89
all 20320
= 231 3859
imp 20322 89
all 20323
imp 20324 89
spec 361 395 2534
spec 8554 379 8555
mp 8544 20327 8557
mp 2337 20328 2534
mp 20325 20326 20329
* 2349 5
s 19565
= 20331 20332
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
* 576 17
* 576 16206
* 20340 20341
+ 20342 5
* 16207 20343
= 20344 20307
imp 20345 89
all 20346
imp 20347 89
* 298 3859
* 12616 20349
+ 20350 1
spec 20337 20351 2534
* 3860 20351
* 15176 20350
s 20354
= 20353 20355
spec 20346 20350 2534
= 20344 1
* 3860 20350
+ 20359 20315
* 16207 20342
+ 20361 20306
= 20362 1
+ 20359 20318
* 16206 16206
* 16206 20365
s 20366
+ 20361 20367
= 20368 1
* 528 20350
s 20370
+ 20359 20371
* 3798 20342
s 20373
+ 20361 20374
= 20375 1
+ 3860 528
* 20377 20350
s 20378
+ 16207 3798
* 20380 20342
s 20381
* 1 20342
s 20383
= 20382 20384
= 1 15205
= 15205 1
+ 298 168
* 20388 527
s 20389
+ 576 298
* 20391 534
s 20392
= 20393 1
+ 3859 528
s 20395
= 1 20380
+ 16207 1
+ 16206 1
s 20399
= 20398 20400
spec 11 3859 2534
spec 20401 528 20402
refl 20377
law 20404
subst 20397 20377 20396 20403 20405
= 20393 193
* 20391 1
+ 586 303
= 20408 20409
+ 578 5
* 20411 1
+ 8685 59
= 20412 20413
all 20414
spec 80 298 2534
spec 20415 168 20416
spec 20410 527 20417
refl 20390
law 20419
subst 20407 20389 20395 20418 20420
subst 20394 20396 20377 20406 20421
s 8353
= 15205 20423
s 1869
= 1 20391
addS 298 17
law 20427
refl 20388
law 20429
subst 20426 20388 20425 20428 20430
= 578 193
+ 576 112
= 1 20433
refl 1869
law 20435
subst 20434 1869 127 2534 20436
refl 576
law 20438
subst 20432 127 1869 20437 20439
subst 17957 20425 20388 20431 20440
refl 15176
law 20442
subst 20424 576 20388 20441 20443
subst 20387 20390 20377 20422 20444
subst 20386 15176 20377 20445 20443
refl 20379
law 20447
subst 20385 20377 15176 20446 20448
+ 20359 20370
s 20450
+ 20361 20373
s 20452
= 20453 193
= 1 20381
* 20380 1
* 16207 1
* 3798 1
+ 20457 20458
= 20456 20459
+ 2349 5
* 20461 1
* 2349 1
+ 20463 59
= 20462 20464
all 20465
spec 80 3860 2534
spec 20466 528 20467
spec 20460 20350 20468
refl 20378
law 20470
subst 20455 20378 20450 20469 20471
refl 20451
law 20473
subst 20454 20450 20378 20472 20474
addS 20359 20370
law 20476
subst 20376 20451 20379 20475 20477
subst 20376 20379 20355 20449 20478
+ 20361 193
= 20368 20480
= 1 20373
= 20373 1
* 168 12616
* 527 20349
* 20484 20485
* 534 20341
* 1 20487
= 20488 20366
* 298 20340
= 1 20490
= 20490 1
* 298 753
* 576 14402
= 20494 586
refl 20493
law 20496
subst 20495 753 527 2534 20497
+ 20016 10500
+ 7299 20499
+ 5 20500
= 1 20494
= 20494 1
+ 5 7299
* 936 20504
* 1170 18390
= 20506 1
+ 20504 20499
+ 18390 1
+ 17 19725
= 20509 20510
spec 17714 7299 17715
spec 20511 20499 20512
* 51 20504
* 112 20504
+ 20514 20515
* 51 18390
* 127 18390
+ 20517 20518
= 20519 1
+ 20504 20515
+ 18390 20518
= 20522 20509
= 20518 1
+ 10500 20016
+ 1 10541
= 19697 20526
spec 15 10500 2534
spec 20527 20016 20528
* 112 7299
+ 148 20530
* 127 3929
+ 146 20532
= 20533 1
+ 10500 20530
+ 10541 20532
= 20536 19697
= 20532 1
* 5 363
* 17 12346
= 20540 70
refl 20539
law 20542
subst 20541 363 3929 18760 20543
* 10500 17
* 10541 1
* 17 11007
= 20546 20547
spec 7324 112 7325
spec 20548 17 20549
* 148 17
* 146 112
= 20552 7331
refl 20551
law 20554
subst 20553 148 10500 19092 20555
= 1 20552
* 146 1
* 127 70
= 20558 20559
spec 10992 5 10993
spec 20560 17 20561
subst 20557 20551 20530 20562 20555
subst 20538 20551 20545 20556 20563
subst 20538 20545 20539 20550 20564
subst 20538 20539 20016 20544 20565
refl 20535
law 20567
subst 20537 20530 20016 20566 20568
+ 1 20532
= 20533 20570
refl 20531
law 20572
subst 20571 148 10500 19092 20573
subst 20534 20535 20525 20569 20574
* 127 25
+ 146 11007
= 20576 20577
* 379 8
+ 4340 11044
= 20579 20580
all 20581
spec 74 112 2534
spec 20582 5 20583
spec 20578 7299 20584
subst 20524 20531 20525 20575 20585
subst 20524 20525 20499 20529 20586
refl 20521
law 20588
subst 20523 20515 20499 20587 20589
+ 1 20518
= 20519 20591
= 20517 1
* 51 7299
+ 734 20594
+ 890 19137
= 20596 1
+ 5 20594
+ 17 19137
= 20599 25
spec 56 7299 2534
refl 20598
law 20602
subst 20600 20594 7299 20601 20603
+ 1 19137
= 20596 20605
refl 20595
law 20607
subst 20606 734 5 11329 20608
subst 20597 20598 20504 20604 20609
spec 19157 7299 19158
subst 20593 20595 20504 20610 20611
refl 20516
law 20613
subst 20592 20514 20504 20612 20614
subst 20520 20521 20508 20590 20615
spec 19252 20504 19253
subst 20507 20516 20508 20616 20617
subst 20507 20508 20501 20513 20618
* 936 753
* 1170 14402
= 20621 19250
= 14402 1
* 956 5
* 936 17
= 20625 1
+ 734 69
+ 890 363
= 20628 1
+ 5 69
+ 17 363
= 20631 25
refl 20630
law 20633
subst 20632 69 7299 7356 20634
= 20628 20041
refl 20627
law 20637
subst 20636 734 5 11329 20638
subst 20629 20630 20504 20635 20639
= 19231 19234
spec 9930 17 9931
spec 20641 5 20642
subst 20626 20627 20504 20640 20643
= 14402 11271
= 298 1
spec 15796 51 15797
= 1 18715
= 18715 1
= 18719 193
add0 17
law 20651
refl 20257
law 20653
subst 20650 6874 17 20652 20654
addS 17 0
law 20656
subst 20649 20257 168 20655 20657
refl 20253
law 20659
subst 20648 20253 168 20658 20660
subst 20646 20253 956 20647 20661
refl 753
law 20663
subst 20645 168 956 20662 20664
subst 20623 20624 20504 20644 20665
refl 20620
law 20667
subst 20622 753 20504 20666 20668
* 1 14402
= 20494 20670
subst 20671 298 936 18732 20497
subst 20503 20620 20505 20669 20672
subst 20503 20505 20501 20619 20673
subst 20502 20493 20501 20674 20497
+ 5 10500
* 956 20676
+ 17 10541
* 936 20678
= 20679 1
+ 7299 20016
+ 20676 20681
+ 3929 20115
+ 20678 20683
= 20684 1
+ 10500 20681
+ 5 20686
+ 10541 20683
+ 17 20688
= 20689 25
= 20688 1
+ 7299 20525
+ 10541 20115
+ 3929 20693
= 20694 19725
refl 20692
law 20696
subst 20695 20525 20499 20529 20697
+ 10541 19725
+ 3929 19697
= 20699 20700
+ 10502 8
+ 10502 1
+ 5 20703
= 20702 20704
all 20705
spec 34 10500 2534
spec 20706 7299 20707
spec 20701 20016 20708
subst 20691 20692 20500 20698 20709
refl 20687
law 20711
subst 20690 20686 20500 20710 20712
+ 20678 1
+ 17 19697
= 20714 20715
spec 17714 10500 17715
spec 20716 20681 20717
subst 20685 20687 20501 20713 20718
* 51 20676
* 17 20676
+ 20720 20721
* 51 20678
* 112 20678
+ 20723 20724
= 20725 1
+ 20676 20721
+ 20678 20724
= 20728 20714
= 20724 1
+ 69 20151
* 112 10541
+ 363 20732
= 20733 1
+ 7299 20151
+ 3929 20732
= 20736 19725
= 20732 1
* 7299 112
spec 7365 112 7366
* 363 127
= 20741 11085
refl 20161
law 20743
subst 20742 69 7299 7356 20744
= 1 20741
spec 20059 112 20060
subst 20746 20161 20151 20747 20744
subst 20738 20161 20739 20745 20748
subst 20738 20739 20016 20740 20749
refl 20735
law 20751
subst 20737 20151 20016 20750 20752
+ 1 20732
= 20733 20754
refl 20731
law 20756
subst 20755 69 7299 7356 20757
subst 20734 20735 20681 20753 20758
* 112 25
+ 363 253
= 20760 20761
spec 18585 5 18586
spec 20762 10500 20763
subst 20730 20731 20681 20759 20764
refl 20727
law 20766
subst 20729 20721 20681 20765 20767
+ 1 20724
= 20725 20769
= 20723 1
+ 734 19821
* 51 10541
+ 890 20773
= 20774 1
+ 5 19821
+ 17 20773
= 20777 25
spec 56 10500 2534
refl 20776
law 20780
subst 20778 19821 10500 20779 20781
+ 1 20773
= 20774 20783
refl 20772
law 20785
subst 20784 734 5 11329 20786
subst 20775 20776 20676 20782 20787
spec 19157 10500 19158
subst 20771 20772 20676 20788 20789
refl 20722
law 20791
subst 20770 20720 20676 20790 20792
subst 20726 20727 20682 20768 20793
spec 20641 20676 20642
subst 20680 20722 20682 20794 20795
subst 20680 20682 20501 20719 20796
* 956 12616
* 936 20340
= 20799 19231
= 20340 1
* 936 5
* 1170 17
= 20803 1
+ 734 148
+ 890 146
= 20806 1
+ 5 148
+ 17 146
= 20809 25
refl 20808
law 20811
subst 20810 148 10500 19092 20812
+ 1 146
= 20806 20814
refl 20805
law 20816
subst 20815 734 5 11329 20817
subst 20807 20808 20676 20813 20818
spec 19252 5 19253
subst 20804 20805 20676 20819 20820
= 20340 11271
refl 12616
law 20823
subst 20822 298 936 18732 20824
subst 20801 20802 20676 20821 20825
refl 20798
law 20827
subst 20800 12616 20676 20826 20828
* 1 20340
= 20490 20830
refl 20484
law 20832
subst 20831 168 956 20662 20833
subst 20492 20798 20677 20829 20834
subst 20492 20677 20501 20797 20835
subst 20492 20501 20493 20675 20836
subst 20492 20493 3859 20498 20837
subst 20491 20484 3859 20838 20833
* 16206 1
= 20840 20366
= 1 20487
= 20487 1
* 527 298
* 20844 3859
* 534 576
* 20846 16206
* 1 16206
= 20847 20848
spec 8367 298 8368
refl 20845
law 20851
subst 20849 20844 3859 20850 20852
= 1 20847
* 20846 1
* 534 586
= 20855 20856
spec 8398 298 8399
spec 20857 3859 20858
subst 20854 20845 20485 20859 20852
subst 20843 20845 20316 20853 20860
refl 20485
law 20862
subst 20842 20485 20316 20861 20863
refl 20317
law 20865
subst 20841 20316 20485 20864 20866
subst 20489 3859 20484 20839 20867
* 20340 1
* 3798 20869
* 20490 7282
= 20870 20871
* 15160 59
* 583 11544
= 20873 20874
all 20875
* 9843 59
* 1790 70
= 20877 20878
all 20879
all 20880
spec 369 168 2534
spec 20881 527 20882
spec 20876 12616 20883
spec 20872 20349 20884
subst 20483 20486 20317 20868 20885
refl 20370
law 20887
subst 20482 20370 20317 20886 20888
refl 20364
law 20890
subst 20481 20317 20370 20889 20891
subst 20369 20372 20355 20479 20892
+ 20361 1
= 20362 20894
refl 20360
law 20896
subst 20895 20315 20318 2534 20897
subst 20363 20364 20355 20893 20898
+ 20342 1
* 16207 20900
+ 20361 20457
= 20901 20902
* 2349 8
+ 20331 20463
= 20904 20905
all 20906
spec 74 3860 2534
spec 20907 20350 20908
spec 20903 1 20909
subst 20358 20360 20355 20899 20910
mp 20356 20357 20911
intro 20912
mp 20348 20352 20913
intro 20914
mp 20339 2534 20915
intro 20916
gen 20917
mp 20321 20330 20918
intro 20919
dne 20920
mp 20314 2534 20921
intro 20922
gen 20923
mp 20219 20305 20924
intro 20925
dne 20926
mp 20216 2534 20927
intro 20928
gen 20929
mp 393 2534 20930
intro 20931
dne 20932
intro 20933
intro 20934
intro 20935
intro 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 416 20206 20941
intro 20942
* 12346 69
= 20944 1
* 112 83
* 112 69
* 127 20947
= 20948 1
* 112 11227
* 146 148
= 1 20951
spec 20560 70 20561
refl 365
law 20954
subst 20952 365 20950 20953 20955
= 20948 11007
= 20947 1
* 17 148
= 1 20959
= 20959 1
= 20959 70
refl 11227
law 20963
subst 20962 70 11271 19774 20964
subst 20961 20149 20012 20170 20965
subst 20960 11227 20012 20966 20964
* 17 64
= 20530 1
* 1 69
= 20539 59
refl 20970
law 20972
subst 20971 69 7299 7356 20973
* 11271 5
spec 19768 5 19769
* 70 5
= 20551 11271
refl 20977
law 20979
subst 20978 70 11271 19774 20980
= 1 20551
spec 7323 5 19779
subst 20982 20977 20968 20983 20980
subst 20969 20977 20975 20981 20984
subst 20969 20975 20970 20976 20985
subst 20969 20970 20012 20974 20986
= 20947 253
refl 83
law 20989
subst 20988 59 64 11274 20990
subst 20958 20968 20012 20987 20991
subst 20958 20012 11227 20967 20992
refl 20946
law 20994
subst 20957 83 11227 20993 20995
subst 20949 20950 365 20956 20996
spec 19068 59 19069
subst 20945 20946 365 20997 20998
gen 20999
gen 21000
gen 21001
gen 21002
mp 370 20943 21003
intro 21004
spec 352 1 2534
mp 244 21006 2534
* 17 19664
s 21008
= 1817 21009
imp 21010 89
all 21011
imp 21012 89
s 59
* 6 21014
= 21015 356
spec 21011 21014 2534
s 64
* 193 21018
* 1 1
* 1 21020
s 21021
= 21019 21022
subst 6541 5 193 2534 6709
* 6 5
s 21025
* 14829 21026
= 21027 1
+ 21020 21021
+ 21020 21029
+ 21020 21030
+ 1 21031
+ 1 21032
+ 1 21033
+ 51 21034
+ 51 21035
* 193 193
* 193 21037
s 21038
* 6 6
* 6 21040
s 21041
= 1 21042
= 21042 1
+ 21035 51
+ 354 355
+ 354 21046
+ 354 21047
+ 5 21048
+ 5 21049
+ 5 21050
+ 51 21051
+ 21052 51
= 21053 1
+ 21034 51
+ 51 21055
+ 21051 51
+ 51 21057
= 21058 231
= 21057 1
+ 51 21033
+ 1 21061
spec 19187 21033 19189
+ 21033 51
+ 1 21064
+ 21050 51
+ 5 21066
= 21067 8
= 21066 1
+ 51 21032
+ 1 21070
spec 19187 21032 19189
+ 21032 51
+ 1 21073
+ 21049 51
+ 5 21075
= 21076 8
= 21075 1
+ 51 21031
+ 1 21079
spec 19187 21031 19189
+ 21031 51
+ 1 21082
+ 21048 51
+ 5 21084
= 21085 8
= 21084 1
+ 51 21030
+ 21020 21088
+ 354 231
+ 354 1
+ 51 21091
= 21090 21092
+ 19664 8
+ 19664 1
+ 5 21095
= 21094 21096
all 21097
spec 34 21020 2534
spec 21098 51 21099
spec 21093 21030 21100
+ 21030 51
+ 21020 21102
+ 21047 51
+ 354 21104
= 21105 21091
= 21104 1
+ 51 21029
+ 21020 21108
spec 21093 21029 21100
+ 21029 51
+ 21020 21111
+ 21046 51
+ 354 21113
= 21114 21091
= 21113 1
+ 51 21021
+ 21020 21117
spec 21093 21021 21100
+ 21021 51
+ 21020 21120
+ 355 51
+ 354 21122
= 21123 21091
+ 355 1
+ 1 355
= 21125 21126
spec 15 21021 2534
spec 21127 51 21128
refl 21121
law 21130
subst 21124 21120 21117 21129 21131
+ 21046 1
+ 354 21125
= 21133 21134
+ 19664 5
+ 21136 1
= 21137 21094
all 21138
spec 23 21020 2534
spec 21139 21021 21140
spec 21135 51 21141
subst 21116 21121 21118 21132 21142
subst 21116 21118 21108 21119 21143
refl 21112
law 21145
subst 21115 21111 21108 21144 21146
+ 21047 1
+ 354 21133
= 21148 21149
spec 21139 21029 21140
spec 21150 51 21151
subst 21107 21112 21109 21147 21152
subst 21107 21109 21088 21110 21153
refl 21103
law 21155
subst 21106 21102 21088 21154 21156
+ 21048 1
+ 354 21148
= 21158 21159
spec 21139 21030 21140
spec 21160 51 21161
subst 21087 21103 21089 21157 21162
subst 21087 21089 21079 21101 21163
refl 21083
law 21165
subst 21086 21082 21079 21164 21166
+ 21049 1
+ 5 21158
= 21168 21169
spec 22 21031 17755
spec 21170 51 21171
subst 21078 21083 21080 21167 21172
subst 21078 21080 21070 21081 21173
refl 21074
law 21175
subst 21077 21073 21070 21174 21176
+ 21050 1
+ 5 21168
= 21178 21179
spec 22 21032 17755
spec 21180 51 21181
subst 21069 21074 21071 21177 21182
subst 21069 21071 21061 21072 21183
refl 21065
law 21185
subst 21068 21064 21061 21184 21186
+ 21051 1
+ 5 21178
= 21188 21189
spec 22 21033 17755
spec 21190 51 21191
subst 21060 21065 21062 21187 21192
subst 21060 21062 21035 21063 21193
refl 21056
law 21195
subst 21059 21055 21035 21194 21196
+ 21052 1
+ 51 21188
= 21198 21199
spec 9571 21034 9572
spec 21200 51 21201
subst 21054 21056 21036 21197 21202
s 21035
= 1 21053
+ 21035 0
s 21206
+ 21052 0
s 21208
= 21209 193
add0 21035
law 21211
refl 21207
law 21213
subst 21210 21206 21035 21212 21214
addS 21035 0
law 21216
subst 21054 21207 21204 21215 21217
refl 21045
law 21219
subst 21205 21045 21204 21218 21220
= 21042 193
= 21041 1
+ 1 21020
+ 1 21224
+ 51 21225
* 231 21226
+ 5 354
+ 5 21228
+ 51 21229
* 2729 21230
= 21231 1
+ 1 21030
+ 21226 21233
+ 5 21047
+ 21230 21235
= 21236 1
+ 21225 21233
+ 51 21238
+ 21229 21235
+ 51 21240
= 21241 231
= 21240 1
+ 21224 21233
+ 1 21244
+ 21228 21235
+ 5 21246
= 21247 8
= 21246 1
+ 21020 21233
+ 1 21250
+ 354 21235
+ 5 21252
= 21253 8
+ 354 8
+ 5 21091
= 21255 21256
spec 21098 1 21099
spec 21257 21030 21258
refl 21251
law 21260
subst 21254 21250 21032 21259 21261
+ 21228 1
= 21263 21256
spec 22 21020 17755
spec 21264 21233 21265
subst 21249 21251 21033 21262 21266
refl 21245
law 21268
subst 21248 21244 21033 21267 21269
+ 21229 1
+ 5 21263
= 21271 21272
spec 22 21224 17755
spec 21273 21233 21274
subst 21243 21245 21034 21270 21275
refl 21239
law 21277
subst 21242 21238 21034 21276 21278
+ 21230 1
+ 51 21271
= 21280 21281
spec 9571 21225 9572
spec 21282 21233 21283
subst 21237 21239 21035 21279 21284
* 51 21226
* 1 21226
+ 21286 21287
* 51 21230
* 5 21230
+ 21289 21290
= 21291 1
+ 21226 21287
+ 21230 21290
= 21294 21280
= 21290 1
* 1 21225
+ 52 21297
* 5 21229
+ 7132 21299
= 21300 1
+ 1 21297
+ 5 21299
= 21303 8
= 21299 1
* 1 21224
+ 21020 21306
* 5 21228
+ 354 21308
= 21309 21091
* 5 8
+ 354 59
= 21311 21312
spec 73 1 17852
spec 21313 21020 21314
refl 21307
law 21316
subst 21310 21306 21029 21315 21317
spec 21313 21224 21314
subst 21305 21307 21030 21318 21319
refl 21302
law 21321
subst 21304 21297 21030 21320 21322
+ 1 21299
= 21300 21324
refl 21298
law 21326
subst 21325 52 1 7135 21327
subst 21301 21302 21233 21323 21328
spec 17866 21225 17867
subst 21296 21298 21233 21329 21330
refl 21293
law 21332
subst 21295 21287 21233 21331 21333
+ 1 21290
= 21291 21335
= 21289 1
* 51 21225
+ 15353 21338
* 51 21229
+ 15353 21340
= 21341 1
+ 51 21338
+ 51 21340
= 21344 231
= 21340 1
* 51 21224
+ 55 21347
* 51 21228
+ 734 21349
= 21350 1
+ 1 21347
+ 5 21349
= 21353 8
= 21349 1
* 51 21020
+ 55 21356
* 51 354
+ 734 21358
= 21359 1
+ 1 21356
+ 5 21358
= 21362 8
spec 56 21020 2534
refl 21361
law 21365
subst 21363 21356 21020 21364 21366
+ 1 21358
= 21359 21368
refl 21357
law 21370
subst 21369 55 1 11710 21371
subst 21360 21361 21224 21367 21372
spec 11162 1 11163
spec 11161 21020 21374
subst 21355 21357 21224 21373 21375
refl 21352
law 21377
subst 21354 21347 21224 21376 21378
+ 1 21349
= 21350 21380
refl 21348
law 21382
subst 21381 55 1 11710 21383
subst 21351 21352 21225 21379 21384
spec 11161 21224 21374
subst 21346 21348 21225 21385 21386
refl 21343
law 21388
subst 21345 21338 21225 21387 21389
+ 1 21340
= 21341 21391
refl 21339
law 21393
subst 21392 15353 51 2829 21394
subst 21342 21343 21226 21390 21395
spec 19839 21225 19840
subst 21337 21339 21226 21396 21397
refl 21288
law 21399
subst 21336 21286 21226 21398 21400
subst 21292 21293 21234 21334 21401
spec 9930 1 9931
spec 9929 21226 21403
subst 21232 21288 21234 21402 21404
subst 21232 21234 21035 21285 21405
* 231 21037
* 2729 21040
= 21408 9927
= 21040 1
* 231 231
* 2729 2729
= 21412 1
+ 231 21224
spec 9570 21224 20275
* 1 231
+ 19837 21416
* 51 2729
* 5 2729
+ 21418 21419
= 21420 1
+ 231 21416
+ 2729 21419
= 21423 9568
= 21419 1
+ 52 21020
+ 7132 354
+ 1 354
= 21427 21428
refl 21426
law 21430
subst 21429 52 1 7135 21431
spec 17866 1 17867
subst 21425 21426 21224 21432 21433
refl 21422
law 21435
subst 21424 21416 21224 21434 21436
+ 1 21419
= 21420 21438
= 21418 1
+ 15353 734
= 21441 1
+ 51 55
+ 51 734
= 21444 231
refl 21443
law 21446
subst 21445 55 1 11710 21447
+ 1 734
= 21441 21449
refl 19838
law 21451
subst 21450 15353 51 2829 21452
subst 21442 21443 231 21448 21453
spec 19839 1 19840
subst 21440 19838 231 21454 21455
refl 21417
law 21457
subst 21439 19837 231 21456 21458
subst 21421 21422 21414 21437 21459
spec 9929 231 21403
subst 21413 21417 21414 21460 21461
subst 21413 21414 21226 21415 21462
* 231 193
* 2729 6
= 21465 9927
refl 21464
law 21467
subst 21466 193 231 20294 21468
* 1 6
= 21040 21470
refl 21037
law 21472
subst 21471 193 231 20294 21473
subst 21410 21464 21411 21469 21474
subst 21410 21411 21226 21463 21475
refl 21407
law 21477
subst 21409 21037 21226 21476 21478
* 1 21040
= 21041 21480
refl 21038
law 21482
subst 21481 193 231 20294 21483
subst 21223 21407 21227 21479 21484
subst 21223 21227 21035 21406 21485
refl 21039
law 21487
subst 21222 21038 21035 21486 21488
subst 21044 21204 21045 21221 21489
subst 21044 21045 21036 21203 21490
subst 21043 21039 21036 21491 21488
+ 51 231
+ 51 21224
* 21493 21494
+ 51 2729
+ 51 21228
* 21496 21497
= 21498 1
+ 1 21233
+ 51 21500
+ 21494 21501
+ 5 21235
+ 51 21503
+ 21497 21504
= 21505 1
+ 21224 21501
+ 51 21507
+ 21228 21504
+ 51 21509
= 21510 231
= 21509 1
+ 21020 21501
+ 1 21513
+ 354 21504
+ 5 21515
= 21516 8
= 21515 1
+ 21020 21500
+ 51 21519
+ 354 21503
+ 51 21521
= 21522 231
= 21521 1
spec 21257 21233 21258
subst 21524 21251 21033 21262 21525
refl 21520
law 21527
subst 21523 21519 21033 21526 21528
spec 21093 21500 21100
subst 21518 21520 21061 21529 21530
refl 21514
law 21532
subst 21517 21513 21061 21531 21533
spec 21264 21501 21265
subst 21512 21514 21062 21534 21535
subst 21512 21062 21035 21063 21536
refl 21508
law 21538
subst 21511 21507 21035 21537 21539
+ 21497 1
+ 51 21263
= 21541 21542
spec 9571 21224 9572
spec 21543 21501 21544
subst 21506 21508 21036 21540 21545
* 51 21494
* 231 21494
+ 21547 21548
* 51 21497
* 2729 21497
+ 21550 21551
= 21552 1
+ 21494 21548
+ 21497 21551
= 21555 21541
= 21551 1
+ 1 21029
+ 21494 21558
+ 5 21046
+ 21497 21560
= 21561 1
+ 21224 21558
+ 51 21563
+ 21228 21560
+ 51 21565
= 21566 231
= 21565 1
+ 21020 21558
+ 1 21569
+ 354 21560
+ 5 21571
= 21572 8
spec 21257 21029 21258
refl 21570
law 21575
subst 21573 21569 21233 21574 21576
spec 21264 21558 21265
subst 21568 21570 21500 21577 21578
refl 21564
law 21580
subst 21567 21563 21500 21579 21581
spec 21543 21558 21544
subst 21562 21564 21501 21582 21583
* 1 21494
+ 21547 21585
* 5 21497
+ 21550 21587
= 21588 1
+ 21494 21585
+ 21497 21587
= 21591 21541
= 21587 1
+ 52 21306
+ 7132 21308
= 21595 1
+ 1 21306
+ 5 21308
= 21598 8
refl 21597
law 21600
subst 21599 21306 21029 21315 21601
+ 1 21308
= 21595 21603
refl 21594
law 21605
subst 21604 52 1 7135 21606
subst 21596 21597 21558 21602 21607
spec 17866 21224 17867
subst 21593 21594 21558 21608 21609
refl 21590
law 21611
subst 21592 21585 21558 21610 21612
+ 1 21587
= 21588 21614
= 21550 1
+ 15353 21347
+ 15353 21349
= 21618 1
+ 51 21347
+ 51 21349
= 21621 231
refl 21620
law 21623
subst 21622 21347 21224 21376 21624
= 21618 21380
refl 21617
law 21627
subst 21626 15353 51 2829 21628
subst 21619 21620 21494 21625 21629
spec 19839 21224 19840
subst 21616 21617 21494 21630 21631
refl 21586
law 21633
subst 21615 21547 21494 21632 21634
subst 21589 21590 21559 21613 21635
spec 9929 21494 21403
subst 21557 21586 21559 21636 21637
subst 21557 21559 21501 21584 21638
refl 21554
law 21640
subst 21556 21548 21501 21639 21641
+ 1 21551
= 21552 21643
refl 21549
law 21645
subst 21644 21547 21494 21632 21646
subst 21553 21554 21502 21642 21647
* 21496 1
+ 55 9927
= 21649 21650
spec 9930 231 9931
spec 21651 21494 21652
subst 21499 21549 21502 21648 21653
subst 21499 21502 21036 21546 21654
* 193 1
s 21656
* 21493 21657
* 21496 21026
= 21659 21649
= 21026 1
+ 21224 51
+ 21228 51
= 21663 1
+ 51 21020
+ 1 21665
spec 19187 21020 19189
+ 21020 51
+ 1 21668
+ 354 51
+ 5 21670
= 21671 8
= 21091 21428
spec 15 21020 2534
spec 21673 51 21674
refl 21669
law 21676
subst 21672 21668 21665 21675 21677
spec 21264 51 21265
subst 21664 21669 21666 21678 21679
subst 21664 21666 21494 21667 21680
s 21224
= 1 21663
+ 21224 0
s 21684
+ 21228 0
s 21686
= 21687 193
add0 21224
law 21689
refl 21685
law 21691
subst 21688 21684 21224 21690 21692
addS 21224 0
law 21694
subst 21664 21685 21682 21693 21695
refl 21662
law 21697
subst 21683 21662 21682 21696 21698
= 21026 193
= 21025 1
* 231 1
* 2729 5
= 21703 1
+ 55 21020
+ 734 354
= 21706 21428
refl 21705
law 21708
subst 21707 55 1 11710 21709
spec 9929 1 21403
subst 21704 21705 21224 21710 21711
= 21025 64
refl 21656
law 21714
subst 21713 193 231 20294 21715
subst 21701 21702 21224 21712 21716
refl 21657
law 21718
subst 21700 21656 21224 21717 21719
subst 21661 21682 21662 21699 21720
subst 21661 21662 21494 21681 21721
refl 21658
law 21723
subst 21660 21657 21494 21722 21724
* 1 21026
= 21027 21726
s 193
= 14829 1
+ 231 51
+ 2729 51
= 21731 1
+ 51 15456
+ 51 20251
= 21734 231
refl 21733
law 21736
subst 21735 15456 231 20280 21737
spec 9570 51 20275
subst 21732 21733 21493 21738 21739
s 231
= 1 21731
+ 231 0
s 21743
+ 2729 0
s 21745
= 21746 193
add0 231
law 21748
refl 21744
law 21750
subst 21747 21743 231 21749 21751
addS 231 0
law 21753
subst 21732 21744 21741 21752 21754
refl 21730
law 21756
subst 21742 21730 21741 21755 21757
= 14829 193
refl 21728
law 21760
subst 21759 193 231 20294 21761
subst 21729 21741 21730 21758 21762
subst 21729 21730 21493 21740 21763
* 21728 21657
refl 21765
law 21766
subst 21727 21728 21493 21764 21767
subst 21028 21658 21495 21725 21768
subst 21028 21495 21036 21655 21769
subst 21028 21036 21039 21492 21770
subst 21023 193 5 21024 21771
mp 21016 21017 21772
intro 21773
mp 21013 2534 21774
intro 21775
gen 21776
mp 196 21007 21777
intro 21778
dne 21779
intro 21780
gen 21781
mp 362 21005 21782
intro 21783
spec 7190 1 7191
mp 244 21785 2534
mp 4854 21786 4896
intro 21787
mp 192 4908 21788
intro 21789
gen 21790
mp 353 21784 21791
intro 21792
imp 331 89
all 21794
= 16483 17
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 631 21800
imp 21801 89
imp 21802 89
all 21803
imp 21804 89
* 193 5
spec 315 21806 2534
spec 21805 17 21807
imp 639 89
all 21809
imp 21810 89
spec 21809 1 2534
imp 16490 639
* 396 1
+ 21814 5
= 21815 527
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
imp 2391 21820
imp 21821 89
imp 21822 2400
all 21823
= 324 534
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
imp 322 21829
imp 21830 89
= 534 333
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 322 21836
imp 21837 89
imp 21831 21838
all 21839
all 21840
spec 344 112 2534
spec 21841 17 21842
spec 21824 5 21843
spec 21813 1 21844
mp 331 21845 2534
mp 340 21812 21846
intro 21847
mp 21811 2534 21848
intro 21849
gen 21850
mp 21795 21808 21851
intro 21852
dne 21853
gen 21854
gen 21855
gen 21856
mp 351 21793 21857
intro 21858
mp 330 2534 16629
intro 21860
dne 21861
mp 322 2534 21862
mp 328 2534 2534
intro 21864
intro 21865
mp 330 2534 21866
intro 21867
dne 21868
spec 479 1 2534
= 1 16642
subst 21871 324 127 2534 16650
subst 3954 324 333 16651 21872
mp 334 21870 21873
intro 21874
mp 481 2534 21875
intro 21876
gen 21877
mp 327 21869 21878
intro 21879
dne 21880
mp 337 21863 21881
intro 21882
intro 21883
gen 21884
gen 21885
gen 21886
gen 21887
mp 345 21859 21888
intro 21889
= 304 168
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 302 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 314 21900
all 21901
= 7 168
imp 21903 89
all 21904
imp 21905 89
+ 1817 5
= 21907 0
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
imp 21906 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
ind 314
+ 58 0
= 21919 0
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 235 21924
imp 21925 89
spec 21915 0 2534
mp 235 2534 20221
* 193 0
+ 21929 0
= 21930 0
spec 21921 0 2534
* 6 0
+ 21933 0
= 21934 1
mul0 193
law 21936
add0 21929
law 21938
subst 21935 21929 0 21937 21939
mp 21931 21932 21940
intro 21941
mp 21923 21928 21942
intro 21943
mp 21926 21927 21944
intro 21945
mp 21917 21918 21946
+ 586 5
= 21948 298
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 6722 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
mp 308 2534 2534
intro 21959
intro 21960
mp 310 2534 21961
intro 21962
dne 21963
+ 8685 5
= 21965 576
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
imp 19424 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
= 6 298
imp 21976 89
= 5716 576
imp 21978 89
all 21979
imp 21980 89
+ 586 168
= 21982 298
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21981 21987
imp 21988 89
spec 21973 6 2534
imp 20250 89
imp 21991 5786
imp 13185 21992
spec 210 6 2534
spec 21993 298 21994
mp 15983 21995 2534
mp 21977 21996 2534
mp 21981 2534 21997
+ 303 6
= 21999 168
spec 21984 1 2534
+ 583 168
= 22002 1
s 304
s 16672
= 22005 193
refl 22004
law 22007
subst 22006 304 17 2534 22008
addS 303 5
law 22010
subst 22003 22004 168 22009 22011
mp 22000 22001 22012
intro 22013
mp 21986 21998 22014
intro 22015
mp 21989 21990 22016
intro 22017
mp 21975 2534 22018
intro 22019
+ 586 0
= 22021 298
imp 22022 89
all 22023
imp 22024 89
imp 22025 89
imp 8548 22026
imp 22027 89
spec 21973 0 2534
spec 235 112 2534
mp 8548 2534 22030
* 298 193
+ 22032 0
= 22033 168
spec 22023 193 2534
+ 17075 0
= 22036 1
+ 303 298
= 16920 1
+ 64 1
+ 64 168
= 22040 22041
= 1 576
= 1 168
refl 6
law 22045
subst 22044 6 298 2534 22046
refl 298
law 22048
subst 22043 298 6 22047 22049
+ 58 6
refl 22051
law 22052
subst 22042 6 298 22050 22053
subst 22039 21999 168 22012 22054
mulS 298 1
law 22056
add0 22032
law 22058
subst 22037 22032 22038 22057 22059
subst 22037 22038 168 22055 22060
mp 22034 22035 22061
intro 22062
mp 22025 22031 22063
intro 22064
mp 22028 22029 22065
intro 22066
mp 21975 2534 22067
intro 22068
mp 21977 22020 22069
intro 22070
dne 22071
mp 21975 2534 22072
intro 22073
gen 22074
mp 307 21964 22075
intro 22076
dne 22077
intro 22078
mp 310 2534 16811
intro 22080
dne 22081
mp 302 22079 22082
mp 21958 2534 22083
intro 22084
gen 22085
mp 313 2534 22086
intro 22087
dne 22088
intro 22089
gen 22090
mp 21902 21947 22091
gen 22092
mp 316 21890 22093
intro 22094
imp 5791 283
imp 244 22096
all 22097
imp 22098 287
imp 22099 89
imp 22100 89
imp 244 22101
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 295 22106
all 22107
imp 4827 283
imp 244 22109
all 22110
imp 22111 200
imp 22112 89
imp 22113 89
imp 244 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
ind 295
= 59 168
imp 22121 89
all 22122
imp 22123 89
imp 4827 22124
imp 244 22125
all 22126
imp 102 89
imp 22127 22128
imp 22129 89
imp 22130 89
imp 235 22131
imp 22132 89
spec 22117 193 2534
= 231 0
imp 22135 89
all 22136
imp 22137 89
spec 181 0 2534
imp 108 244
imp 240 22140
all 22141
spec 125 51 2534
spec 22142 1 22143
spec 22141 0 22144
mp 244 22145 2534
mp 4827 22146 2534
mp 22138 22139 22147
intro 22148
dne 22149
intro 22150
intro 22151
gen 22152
mp 22127 2534 22153
mp 102 22154 16465
intro 22155
mp 22130 21928 22156
intro 22157
mp 22133 22134 22158
intro 22159
mp 22119 22120 22160
= 8 576
imp 22162 89
all 22163
imp 22164 89
imp 22165 283
imp 244 22166
all 22167
imp 650 89
imp 22168 22169
imp 22170 89
imp 22171 89
imp 244 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
* 5 168
= 231 22178
imp 22179 89
all 22180
imp 22181 89
* 17 298
= 59 22183
imp 22184 89
all 22185
imp 22186 89
imp 5791 22187
imp 244 22188
all 22189
= 113 22178
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 22190 22195
imp 22196 89
imp 22197 89
imp 22182 22198
imp 22199 89
spec 22175 21470 2534
= 231 168
imp 22202 89
all 22203
imp 22204 89
spec 251 1 2534
spec 250 6 22206
mp 244 22207 2534
spec 235 5 2534
mp 22205 22208 22209
mp 22182 2534 22210
imp 22044 89
= 70 112
imp 22213 89
all 22214
imp 22215 89
= 70 148
imp 22217 89
all 22218
imp 22219 89
imp 22216 22220
spec 264 1 2534
spec 263 5 22222
spec 22221 168 22223
imp 378 431
imp 244 22225
spec 22226 1 2534
mp 244 22227 2534
spec 266 17 19546
spec 209 168 17163
mp 5791 22230 2534
mp 22212 22231 2534
mp 302 22229 22232
mp 279 22228 22233
mp 283 22224 22234
mp 22187 2534 22235
intro 22236
= 64 22178
spec 22185 5 2534
= 11271 22183
subst 2667 1 168 2534 2827
* 1 298
= 303 22242
spec 66 168 2534
spec 22243 5 22244
subst 22240 168 1 22241 22245
mp 22238 22239 22246
intro 22247
mp 22187 2534 22248
intro 22249
mp 22212 22237 22250
intro 22251
dne 22252
intro 22253
intro 22254
gen 22255
mp 22190 2534 22256
= 8 22178
imp 22258 89
all 22259
imp 22260 89
spec 15789 1 15790
spec 17314 21470 22262
mp 121 22263 2534
spec 274 1 2534
spec 273 6 22265
mp 22205 22266 22209
mp 22261 22264 22267
mp 22194 22257 22268
intro 22269
mp 22197 22211 22270
intro 22271
mp 22200 22201 22272
intro 22273
intro 22274
mp 121 2534 2534
intro 22276
intro 22277
mp 288 2534 22278
intro 22279
dne 22280
mp 121 22275 22281
intro 22282
mp 286 2534 2534
intro 22284
intro 22285
mp 288 2534 22286
intro 22287
dne 22288
mp 286 22283 22289
intro 22290
mp 289 2534 2534
intro 22292
intro 22293
mp 291 2534 22294
intro 22295
dne 22296
mp 289 22291 22297
intro 22298
mp 291 2534 15944
intro 22300
dne 22301
mp 244 22299 22302
intro 22303
mp 292 22304 2534
mp 22177 2534 22305
intro 22306
gen 22307
mp 294 2534 22308
intro 22309
dne 22310
intro 22311
gen 22312
mp 22108 22161 22313
gen 22314
mp 297 22095 22315
intro 22316
+ 17806 1
= 22318 69
imp 22319 89
all 22320
imp 22321 89
= 25 17806
imp 22323 89
all 22324
imp 22325 89
= 113 18572
imp 22327 89
all 22328
imp 22329 89
+ 18572 1
= 22331 5
imp 22332 89
all 22333
imp 22334 89
imp 22335 121
imp 22330 22336
spec 17315 7132 17316
spec 22337 59 22338
= 5 7132
spec 17166 7132 17167
= 1 17806
refl 7132
law 22343
subst 22342 7132 5 17824 22344
mp 22340 22341 22345
mp 22326 22339 22346
= 22331 148
imp 22348 89
all 22349
imp 22350 89
imp 244 22351
imp 2676 22352
= 147 4157
imp 22354 89
all 22355
imp 22356 89
imp 108 22357
imp 3574 22358
all 22359
= 2613 112
imp 22361 89
all 22362
imp 22363 89
+ 7303 1
= 22365 148
imp 22366 89
all 22367
imp 22368 89
imp 108 22369
imp 22364 22370
all 22371
all 22372
spec 157 5 2534
spec 22373 5 22374
spec 22360 51 22375
spec 22353 1 22376
mp 2420 22377 15977
mp 244 22378 2534
mp 22322 22347 22379
intro 22380
gen 22381
gen 22382
mp 275 22317 22383
intro 22384
+ 20253 1
= 22386 20251
imp 22387 89
all 22388
imp 22389 89
= 10002 18
imp 22391 89
all 22392
imp 22393 89
imp 22394 17312
all 22395
spec 166 5 2534
spec 22396 1 22397
spec 164 51 22398
= 169 20251
imp 22400 89
all 22401
imp 22402 89
= 22386 168
imp 22404 89
all 22405
imp 22406 89
+ 18715 1
= 22408 298
imp 22409 89
all 22410
imp 22411 89
= 22408 5
imp 22413 89
all 22414
imp 22415 89
imp 13185 22416
imp 22412 22417
+ 17958 1
= 22419 17
imp 22420 89
all 22421
imp 22422 89
= 22419 5
imp 22424 89
all 22425
imp 22426 89
imp 108 22427
imp 22423 22428
all 22429
spec 125 20251 2534
spec 22430 6 22431
spec 22418 15456 22432
= 20251 6
imp 20255 22416
spec 110 20251 2534
spec 22435 6 22436
subst 22044 6 2729 20268 22046
subst 20255 2729 6 22438 20252
mp 22434 22437 22439
mp 22407 22433 22440
= 7 20251
imp 22442 89
all 22443
imp 22444 89
= 680 168
imp 22446 89
all 22447
imp 22448 89
imp 186 13185
imp 22449 22450
spec 13190 193 13191
spec 22451 15456 22452
mp 173 22453 2534
= 193 15456
imp 20278 186
spec 110 193 2534
spec 22456 15456 22457
subst 20281 15456 231 20280 20292
subst 20278 231 15456 22459 20294
mp 22455 22458 22460
mp 22445 22454 22461
mp 22403 22441 22462
mp 22390 22399 22463
intro 22464
gen 22465
gen 22466
mp 268 22385 22467
intro 22468
= 11007 363
imp 22470 89
all 22471
imp 22472 89
* 112 64
= 22474 69
spec 22471 64 2534
* 127 7299
= 22477 1
* 253 5
* 4157 17
= 22480 11271
refl 22479
law 22482
subst 22481 253 17 2534 22483
= 1 22480
spec 10992 1 10993
spec 18617 5 22486
subst 22485 22479 22474 22487 22483
subst 22478 22479 69 22484 22488
mp 22475 22476 22489
intro 22490
mp 22473 2534 22491
intro 22492
gen 22493
mp 256 2534 22494
intro 22495
dne 22496
intro 22497
gen 22498
gen 22499
gen 22500
mp 265 22469 22501
intro 22502
+ 15353 1
= 22504 69
imp 22505 89
all 22506
imp 22507 89
= 231 15353
imp 22509 89
all 22510
imp 22511 89
= 22504 5
imp 22513 89
all 22514
imp 22515 89
imp 22516 244
imp 22512 22517
spec 22142 15353 22143
spec 22518 59 22519
= 51 15353
= 51 1
imp 22522 244
spec 110 51 2534
spec 22523 15353 22524
= 1 15353
refl 15353
law 22527
subst 22526 15353 51 2829 22528
mp 22521 22525 22529
mp 22512 22520 22530
= 22504 148
imp 22532 89
all 22533
imp 22534 89
imp 244 22535
imp 508 22536
= 17371 4157
imp 22538 89
all 22539
imp 22540 89
imp 108 22541
imp 374 22542
all 22543
spec 17386 5 17387
spec 22544 51 22545
spec 22537 1 22546
mp 240 22547 2534
mp 244 22548 2534
mp 22508 22531 22549
intro 22550
intro 22551
gen 22552
gen 22553
mp 252 22503 22554
intro 22555
imp 97 235
spec 175 0 2534
spec 22557 1 22558
mp 97 22559 4860
gen 22560
mp 236 22556 22561
intro 22562
imp 117 89
= 221 220
* 112 193
= 220 22566
imp 22567 5832
imp 977 22568
= 22566 221
imp 22570 3444
imp 17312 22571
all 22572
spec 226 5 2534
spec 22573 17 22574
spec 22569 1 22575
imp 22169 378
spec 206 17 2534
spec 22577 5 22578
mp 22564 22579 2534
mp 390 22576 22580
* 112 6
= 1 22582
refl 220
law 22584
subst 22583 220 221 2534 22585
mp 22565 22581 22586
subst 6541 5 17 22587 6709
mp 37 2534 22588
intro 22589
= 22566 220
imp 22591 5830
imp 132 22592
* 127 193
= 22594 221
= 127 5
imp 22595 22596
imp 2617 22597
all 22598
spec 226 17 2534
spec 22599 5 22600
spec 22593 1 22601
mp 117 22602 2534
mp 222 22603 2534
mp 37 2534 22604
intro 22605
mp 22564 22590 22606
intro 22607
dne 22608
intro 22609
gen 22610
gen 22611
gen 22612
mp 230 22563 22613
intro 22614
= 21470 0
= 127 128
= 1 6963
refl 6882
law 22619
subst 22618 6882 112 18722 22620
subst 22617 0 1 4896 22621
subst 2665 113 17 2534 22622
intro 22623
= 22040 0
= 11260 0
imp 22626 191
spec 218 64 2534
spec 22627 1 22628
+ 7299 5
= 22630 1
= 1 22178
mulS 1 5
law 22633
refl 21470
law 22635
subst 22632 21470 22040 22634 22636
subst 22631 21470 0 2534 22637
mp 22625 22629 22638
mp 191 22624 22639
intro 22640
+ 22582 21470
+ 22582 0
= 22642 22643
+ 1 22178
= 22645 14005
= 22178 0
imp 22646 22647
+ 1 22183
= 22649 13
= 22183 5
imp 22650 22651
all 22652
spec 46 21470 2534
spec 22653 0 22654
spec 22648 22582 22655
* 127 168
+ 22657 22178
= 22658 1
* 113 6
* 10001 168
= 22661 1
* 17 6
* 112 168
= 22664 1
+ 22657 0
= 1 22666
add0 22582
law 22668
refl 22643
law 22670
subst 22667 22643 22582 22669 22671
= 1 22657
refl 22582
law 22674
subst 22673 22582 22663 2534 22675
subst 22665 22582 22643 22672 22676
* 1 168
= 22661 22678
refl 22660
law 22680
subst 22679 113 17 2534 22681
subst 22662 22663 22643 22677 22682
+ 10500 112
+ 64 22684
+ 1 22685
= 1 22661
* 3442 2729
+ 5 127
* 22689 956
= 22690 1
+ 1 64
+ 22692 22684
+ 20504 1
+ 5 11260
= 22694 22695
spec 22 64 17755
spec 22696 22684 22697
* 1 2729
* 112 2729
+ 22699 22700
* 5 956
* 127 956
+ 22702 22703
= 22704 1
+ 22692 22700
+ 20504 22703
= 22707 22694
= 22703 1
+ 112 10500
spec 18176 10500 18177
+ 18572 148
* 127 51
+ 22713 146
= 22714 1
+ 112 148
+ 127 146
= 22717 128
refl 22716
law 22719
subst 22718 148 10500 19092 22720
= 22714 20814
spec 53 112 2534
refl 22712
law 22724
subst 22722 18572 112 22723 22725
subst 22715 22716 22710 22721 22726
* 127 231
+ 22713 11007
= 22728 22729
spec 20582 51 20583
spec 22730 5 22731
subst 22709 22712 22710 22727 22732
subst 22709 22710 22684 22711 22733
refl 22706
law 22735
subst 22708 22700 22684 22734 22736
+ 1 22703
= 22704 22738
= 22702 1
+ 52 64
+ 7132 7299
+ 1 7299
= 22742 22743
refl 22741
law 22745
subst 22744 52 1 7135 22746
spec 17866 5 17867
subst 22740 22741 22692 22747 22748
refl 22701
law 22750
subst 22739 22699 22692 22749 22751
subst 22705 22706 22693 22737 22752
* 22689 1
+ 59 11007
= 22754 22755
spec 79 112 17877
spec 22756 2729 22757
subst 22691 22701 22693 22753 22758
subst 22691 22693 22686 22698 22759
* 3442 6
* 22689 168
= 22762 22754
refl 22761
law 22764
subst 22763 6 2729 20268 22765
spec 18176 1 18177
subst 22679 113 3442 22767 22681
subst 22662 22761 22688 22766 22768
subst 22662 22688 22686 22760 22769
subst 22687 22660 22686 22770 22681
+ 22684 22692
+ 10541 127
+ 22773 20504
= 22774 1
+ 64 112
+ 1 22776
+ 10500 22777
+ 7299 127
+ 5 22779
+ 10541 22780
= 22781 1
+ 10500 22776
+ 1 22783
+ 10541 22779
+ 5 22785
= 22786 8
+ 10541 11260
+ 7299 19697
= 22788 22789
spec 20706 64 20707
spec 22790 112 22791
refl 22784
law 22793
subst 22787 22783 22685 22792 22794
spec 20706 1 20707
spec 19699 22776 22796
subst 22782 22784 22686 22795 22797
+ 112 22692
+ 10500 22799
+ 127 20504
+ 10541 22801
= 22802 19697
= 22801 1
+ 112 64
+ 1 22805
+ 127 7299
+ 5 22807
= 22808 8
spec 18176 64 18177
refl 22806
law 22811
subst 22809 22805 22776 22810 22812
spec 18197 64 18198
subst 22804 22806 22777 22813 22814
refl 22800
law 22816
subst 22803 22799 22777 22815 22817
+ 22773 1
+ 10541 128
= 22819 22820
+ 10502 5
+ 22822 1
= 22823 20702
all 22824
spec 23 10500 2534
spec 22825 112 22826
spec 22821 22692 22827
subst 22775 22800 22778 22818 22828
subst 22775 22778 22686 22798 22829
+ 22684 21470
+ 22773 22178
= 22832 22819
= 22178 1
= 22178 59
subst 22835 6 2729 20268 22636
subst 22834 22699 22692 22749 22836
refl 22831
law 22838
subst 22833 21470 22692 22837 22839
= 22658 22645
= 22657 1
= 22657 11007
subst 22843 6 2729 20268 22675
subst 22842 22700 22684 22734 22844
refl 22642
law 22846
subst 22841 22582 22684 22845 22847
subst 22659 22831 22772 22840 22848
subst 22659 22772 22686 22830 22849
subst 22659 22686 22660 22771 22850
subst 22659 22660 22643 22683 22851
mp 22644 22656 22852
mp 22616 22641 22853
mp 5830 2534 22854
intro 22855
gen 22856
mp 116 2534 22857
intro 22858
dne 22859
intro 22860
intro 22861
gen 22862
gen 22863
gen 22864
mp 227 22615 22865
intro 22866
+ 5 193
= 22868 0
= 193 0
imp 22869 22870
imp 217 22871
all 22872
= 14005 0
imp 22874 1360
ind 217
mp 22875 22876 13959
= 9 0
nz 8
law 22879
s 18
= 22881 1
+ 17 6
= 1 22883
addS 5 1
law 22885
refl 22868
law 22887
subst 22884 22868 9 22886 22888
subst 22882 22868 0 2534 22889
mp 22878 22880 22890
intro 22891
dne 22892
intro 22893
intro 22894
gen 22895
mp 22873 22877 22896
gen 22897
mp 219 22867 22898
intro 22899
spec 14810 1 14811
mp 108 22901 2534
mp 187 22902 2534
mp 186 13965 22903
mp 204 22904 2534
mp 2415 13961 22905
intro 22906
dne 22907
intro 22908
intro 22909
gen 22910
gen 22911
mp 215 22900 22912
intro 22913
spec 970 1 2534
= 5928 1
= 1 133
refl 135
law 22918
subst 22917 135 17 2534 22919
subst 5849 17 135 22920 5851
= 5928 128
+ 51 3442
+ 112 193
+ 127 6
= 1 22925
= 22925 1
+ 112 231
+ 127 2729
= 22929 1
+ 51 113
+ 51 10001
= 22932 231
refl 22931
law 22934
subst 22933 113 3442 22767 22935
+ 127 231
+ 51 128
= 22937 22938
spec 18188 51 18189
spec 22939 1 22940
subst 22930 22931 22923 22936 22941
= 22925 128
refl 22924
law 22944
subst 22943 193 231 20294 22945
subst 22927 22928 22923 22942 22946
subst 22926 22924 22923 22947 22945
+ 936 1
+ 1170 5
= 22950 1
+ 1170 1
= 22952 22938
spec 9571 112 9572
spec 22953 1 22954
subst 22951 22931 22923 22936 22955
= 5928 13
refl 680
law 22958
subst 22957 298 936 18732 22959
subst 22916 22949 22923 22956 22960
subst 22916 22923 22924 22948 22961
subst 22922 193 5 21024 22962
subst 22916 135 17 22921 22963
mp 2025 22915 22964
intro 22965
mp 972 2534 22966
intro 22967
gen 22968
mp 196 4909 22969
intro 22970
dne 22971
mp 2028 2534 22972
intro 22973
= 112 113
= 1 6882
refl 6874
law 22977
subst 22976 6874 17 20652 22978
subst 22975 0 1 4896 22979
subst 2757 25 5 2534 22980
mp 37 2534 22981
intro 22982
dne 22983
mp 2028 2534 22984
intro 22985
mp 192 22974 22986
intro 22987
dne 22988
mp 2028 2534 22989
intro 22990
gen 22991
mp 107 2534 22992
intro 22993
dne 22994
intro 22995
intro 22996
gen 22997
gen 22998
mp 211 22914 22999
intro 23000
imp 1729 5725
all 23002
imp 206 23003
all 23004
imp 97 89
imp 23006 4827
all 23007
ind 206
mp 97 2534 4860
intro 23010
dne 23011
intro 23012
gen 23013
mp 23008 23009 23014
spec 175 1 2534
spec 174 17 23016
spec 22577 1 2534
= 577 6
imp 23019 89
all 23020
imp 23021 89
imp 650 23022
spec 175 17 2534
spec 23023 1 23024
mp 121 23025 2534
subst 4098 193 5 21024 23026
mp 2028 2534 23027
intro 23028
mp 287 23018 23029
mp 279 23017 23030
subst 22165 193 5 21024 23031
mp 4715 2534 23032
intro 23033
gen 23034
mp 196 4909 23035
intro 23036
dne 23037
mp 5725 2534 23038
intro 23039
spec 97 6 2534
subst 5791 0 1 4896 23041
mp 5725 2534 23042
intro 23043
mp 192 23040 23044
intro 23045
dne 23046
intro 23047
gen 23048
intro 23049
gen 23050
mp 23005 23015 23051
mp 207 23001 23052
intro 23053
imp 22870 89
= 6 193
imp 23056 89
all 23057
imp 23058 89
imp 23055 23059
imp 198 23060
all 23061
imp 1360 89
= 0 193
imp 23064 89
all 23065
imp 23066 89
imp 23063 23067
ind 198
mp 1360 2534 4863
intro 23070
dne 23071
intro 23072
mp 23068 23069 23073
= 193 193
spec 23057 1 2534
refl 193
law 23077
mp 23075 23076 23078
intro 23079
intro 23080
intro 23081
gen 23082
mp 23062 23074 23083
mp 199 23054 23084
intro 23085
spec 110 1 2534
spec 109 5 23087
subst 6541 5 1 2534 6709
mp 2667 23088 23089
mp 204 13966 23090
mp 2415 13961 23091
intro 23092
intro 23093
gen 23094
gen 23095
mp 190 23086 23096
intro 23097
nz 1
law 23099
= 22868 6872
+ 1 6
= 23102 14005
= 6 0
imp 23103 23104
+ 1 168
= 23106 13
= 168 5
imp 23107 23108
all 23109
spec 46 193 2534
spec 23110 0 23111
spec 23105 5 23112
= 22883 1
= 1 6874
refl 6872
law 23116
subst 23115 6872 5 7127 23117
subst 20235 5 6872 23118 2534
+ 17 2729
= 23120 1
+ 17 231
= 23122 20244
spec 18031 51 18032
spec 23123 1 23124
subst 23121 9569 20232 20242 23125
= 22883 25
subst 23127 193 231 20294 22888
subst 23114 19186 20232 23126 23128
subst 23114 20232 7 20273 23129
subst 23114 7 6872 23119 23130
mp 23101 23113 23131
mp 22870 23100 23132
mp 89 2534 23133
intro 23134
gen 23135
mp 179 2534 23136
intro 23137
dne 23138
intro 23139
gen 23140
mp 182 23098 23141
intro 23142
spec 22447 1 2534
+ 298 5
= 23145 193
subst 3452 25 5 2534 3474
subst 6541 5 25 23147 6709
= 23145 1
+ 51 42
s 25
s 135
= 1 23152
= 23152 1
+ 42 51
+ 5 112
+ 23156 51
= 23157 1
+ 1 956
spec 19187 17 19189
+ 1 20253
+ 5 18715
= 23162 8
refl 23161
law 23164
subst 23163 20253 956 20647 23165
+ 23156 1
= 23167 18029
spec 22 17 17755
spec 23168 51 23169
subst 23158 23161 23159 23166 23170
subst 23158 23159 23150 23160 23171
s 42
= 1 23157
+ 42 0
s 23175
+ 23156 0
s 23177
= 23178 193
add0 42
law 23180
refl 23176
law 23182
subst 23179 23175 42 23181 23183
addS 42 0
law 23185
subst 23158 23176 23173 23184 23186
refl 23155
law 23188
subst 23174 23155 23173 23187 23189
= 23152 193
spec 15796 1 15797
refl 23151
law 23193
subst 23191 25 42 23192 23194
subst 23154 23173 23155 23190 23195
subst 23154 23155 23150 23172 23196
subst 23153 23151 23150 23197 23194
+ 936 5
= 23199 1
+ 51 135
= 23201 231
refl 20244
law 23203
subst 23202 25 42 23192 23204
= 22949 22931
spec 9571 17 9572
spec 23206 1 23207
subst 23200 20244 23150 23205 23208
= 23145 13
refl 169
law 23211
subst 23210 168 956 20662 23212
subst 23149 20243 23150 23209 23213
subst 23149 23150 23151 23198 23214
subst 23146 25 5 23148 23215
mp 170 23144 23216
intro 23217
mp 22449 2534 23218
intro 23219
gen 23220
mp 107 2534 23221
intro 23222
dne 23223
intro 23224
gen 23225
gen 23226
mp 176 23143 23227
intro 23228
spec 130 1 2534
+ 113 5
= 23231 18
= 10002 113
= 10001 112
imp 23233 23234
= 15505 8
= 15504 5
imp 23236 23237
all 23238
spec 40 113 2534
spec 23239 17 23240
spec 23235 5 23241
+ 10001 17
= 23243 1
+ 1 23156
+ 133 5
= 1 23246
= 23246 1
+ 17 127
+ 23249 5
= 23250 1
+ 5 3442
spec 32 112 18047
+ 17 10001
= 23254 25
refl 18029
law 23256
subst 23255 113 3442 22767 23257
+ 23249 1
+ 17 128
= 23259 23260
spec 17714 112 17715
spec 23261 1 23262
subst 23251 18029 23252 23258 23263
subst 23251 23252 23245 23253 23264
= 23246 13
spec 18176 5 18177
refl 159
law 23268
subst 23266 135 23156 23267 23269
subst 23248 23167 23245 23265 23270
subst 23247 159 23245 23271 23269
+ 3442 5
+ 22689 17
= 23274 1
+ 1 135
+ 5 133
= 23277 8
refl 23276
law 23279
subst 23278 135 23156 23267 23280
+ 22689 1
= 23282 18196
spec 22 112 17755
spec 23283 5 23284
subst 23275 23276 23245 23281 23285
= 23243 42
refl 23231
law 23288
subst 23287 113 3442 22767 23289
subst 23244 23273 23245 23286 23290
subst 23244 23245 159 23272 23291
subst 23244 159 18 2534 23292
mp 23232 23242 23293
mp 114 23230 23294
intro 23295
mp 132 2534 23296
intro 23297
gen 23298
mp 162 2534 23299
intro 23300
dne 23301
intro 23302
gen 23303
gen 23304
gen 23305
mp 167 23229 23306
intro 23307
+ 10996 1
= 23309 146
imp 23310 89
all 23311
imp 23312 89
+ 10998 1
= 23314 10996
imp 23315 89
all 23316
imp 23317 89
+ 10500 11007
+ 10996 23319
= 23320 146
spec 23316 23319 2534
+ 10541 64
+ 10998 23323
= 23324 7331
= 1 17612
refl 490
law 23327
subst 23326 490 127 2534 23328
subst 12531 127 490 23329 12669
* 17612 5
+ 10541 23331
+ 10998 23332
* 17612 1
= 23333 23334
= 1 10001
refl 113
law 23337
subst 23336 113 17 2534 23338
subst 5849 17 113 23339 5851
= 23333 1
+ 10500 10502
+ 11036 23342
+ 64 23343
* 490 113
* 17612 10001
= 1 23346
= 23346 1
+ 5 379
* 23349 3442
+ 17 527
* 23351 22689
= 23352 1
+ 64 10500
+ 11036 10502
+ 23354 23355
+ 7299 10541
+ 8373 2473
+ 23357 23358
= 23359 1
+ 10500 23355
+ 64 23361
+ 10541 23358
+ 7299 23363
= 23364 11260
+ 10541 17686
+ 8373 19697
= 23366 23367
spec 20706 11036 20707
spec 23368 10502 23369
refl 23362
law 23371
subst 23365 23361 23343 23370 23372
+ 23357 1
= 23374 22789
spec 12172 10500 12173
spec 23375 23355 23376
subst 23360 23362 23344 23373 23377
* 5 3442
* 379 3442
+ 23379 23380
* 17 22689
* 527 22689
+ 23382 23383
= 23384 1
+ 23354 23380
+ 23357 23383
= 23387 23374
= 23383 1
+ 11044 10996
+ 8381 10998
= 23391 1
+ 11036 10996
+ 8373 10998
= 23394 17686
refl 23393
law 23396
subst 23395 10996 10502 11001 23397
+ 1 10998
= 23391 23399
refl 23390
law 23401
subst 23400 11044 11036 11049 23402
subst 23392 23393 23355 23398 23403
* 527 8
+ 8381 7283
= 23405 23406
spec 11124 1 11125
spec 23407 112 23408
subst 23389 23390 23355 23404 23409
refl 23386
law 23411
subst 23388 23380 23355 23410 23412
+ 1 23383
= 23384 23414
= 23382 1
+ 59 10500
+ 69 10541
= 23418 20526
refl 23417
law 23420
subst 23419 59 64 11274 23421
spec 72 112 11694
subst 23416 23417 23354 23422 23423
refl 23381
law 23425
subst 23415 23379 23354 23424 23426
subst 23385 23386 23356 23413 23427
* 23351 1
+ 70 7283
= 23429 23430
spec 11308 379 11309
spec 23431 3442 23432
subst 23353 23381 23356 23428 23433
subst 23353 23356 23344 23378 23434
* 23349 113
* 23351 10001
= 23437 23429
refl 23436
law 23439
subst 23438 113 3442 22767 23440
* 1 10001
= 23346 23442
spec 9671 5 9672
refl 23345
law 23445
subst 23443 490 23349 23444 23446
subst 23348 23436 23350 23441 23447
subst 23348 23350 23344 23435 23448
subst 23347 23345 23344 23449 23446
+ 11036 10500
+ 64 23451
+ 10502 23452
+ 8373 10541
+ 7299 23454
+ 2473 23455
= 23456 1
+ 10502 23451
+ 64 23458
+ 2473 23454
+ 7299 23460
= 23461 11260
= 23460 1
+ 10502 10500
+ 11036 23464
+ 2473 10541
+ 8373 23466
= 23467 17686
+ 2473 1
+ 1 2473
= 23469 23470
spec 15 10502 2534
spec 23471 10500 23472
refl 23465
law 23474
subst 23468 23464 23342 23473 23475
+ 2473 17686
+ 8373 23469
= 23477 23478
+ 2467 8
+ 2467 1
+ 5 23481
= 23480 23482
all 23483
spec 34 10502 2534
spec 23484 11036 23485
spec 23479 10500 23486
subst 23463 23465 23343 23476 23487
refl 23459
law 23489
subst 23462 23458 23343 23488 23490
+ 2473 11260
+ 7299 23469
= 23492 23493
spec 23484 64 23485
spec 23494 23451 23495
subst 23457 23459 23344 23491 23496
* 490 1
+ 10500 23498
+ 10502 23499
+ 2473 23332
= 23501 23469
= 23332 1
+ 64 11036
+ 10500 23504
+ 7299 8373
+ 10541 23506
= 23507 1
+ 10500 11036
+ 64 23509
+ 10541 8373
+ 7299 23511
= 23512 11260
spec 20527 11036 20528
refl 23510
law 23515
subst 23513 23509 23451 23514 23516
spec 22790 11036 22791
subst 23508 23510 23452 23517 23518
= 23332 19697
= 23331 1
* 23349 1
* 23351 5
= 23523 1
+ 59 11044
+ 69 8381
= 23526 1
+ 64 11044
+ 7299 8381
= 23529 11260
refl 23528
law 23531
subst 23530 11044 11036 11049 23532
= 23526 11708
refl 23525
law 23535
subst 23534 59 64 11274 23536
subst 23527 23528 23504 23533 23537
spec 23431 1 23432
subst 23524 23525 23504 23538 23539
= 23331 64
refl 23498
law 23542
subst 23541 490 23349 23444 23543
subst 23521 23522 23504 23540 23544
refl 23499
law 23546
subst 23520 23498 23504 23545 23547
subst 23503 23505 23452 23519 23548
refl 23500
law 23550
subst 23502 23499 23452 23549 23551
+ 1 23332
= 23333 23553
+ 10996 23499
refl 23555
law 23556
subst 23554 10996 10502 11001 23557
subst 23341 23500 23453 23552 23558
subst 23341 23453 23344 23497 23559
subst 23341 23344 23345 23450 23560
subst 23335 113 17 23340 23561
subst 23325 490 127 23330 23562
mp 23321 23322 23563
intro 23564
mp 23318 2534 23565
intro 23566
gen 23567
mp 116 2534 23568
intro 23569
dne 23570
mp 23313 2534 23571
intro 23572
gen 23573
mp 131 2534 23574
intro 23575
dne 23576
intro 23577
intro 23578
gen 23579
gen 23580
gen 23581
gen 23582
mp 158 23308 23583
intro 23584
+ 1467 1
= 23586 133
imp 23587 89
all 23588
imp 23589 89
+ 5326 1
= 23591 1467
imp 23592 89
all 23593
imp 23594 89
+ 1467 8
= 23596 133
spec 23593 8 2534
+ 5326 18
= 23599 3442
+ 17612 1
= 23599 23601
= 23599 1
+ 112 379
+ 5 23604
+ 1 23605
+ 490 113
+ 17612 10001
= 1 23608
= 23608 1
+ 23349 3442
+ 23351 22689
= 23612 1
+ 1 23604
+ 5 23614
spec 32 23604 18047
+ 379 3442
+ 5 23617
+ 527 22689
+ 17 23619
= 23620 25
= 23619 1
+ 1 1467
+ 5 5326
= 23624 8
spec 9671 112 9672
refl 23623
law 23627
subst 23625 1467 23604 23626 23628
+ 527 8
+ 5 1523
= 23630 23631
spec 9534 1 9535
spec 23632 112 23633
subst 23622 23623 23614 23629 23634
refl 23618
law 23636
subst 23621 23617 23614 23635 23637
+ 23351 1
+ 17 1523
= 23639 23640
spec 17714 379 17715
spec 23641 3442 23642
subst 23613 23618 23615 23638 23643
subst 23613 23615 23606 23616 23644
+ 23349 113
+ 23351 10001
= 23647 23639
refl 23646
law 23649
subst 23648 113 3442 22767 23650
+ 1 10001
= 23608 23652
refl 23607
law 23654
subst 23653 490 23349 23444 23655
subst 23610 23646 23611 23651 23656
subst 23610 23611 23606 23645 23657
subst 23609 23607 23606 23658 23655
+ 23604 13
+ 127 527
+ 23661 17763
= 23662 1
+ 1 23349
+ 112 23664
+ 5 23351
+ 127 23666
= 23667 1
+ 112 23349
+ 1 23669
+ 127 23351
+ 5 23671
= 23672 8
+ 127 25
= 23674 23260
spec 18188 5 18189
spec 23675 379 23676
refl 23670
law 23678
subst 23673 23669 23605 23677 23679
spec 18197 23349 18198
subst 23668 23670 23606 23680 23681
+ 379 13
+ 112 23683
+ 527 17763
+ 127 23685
= 23686 128
= 23685 1
+ 1 490
+ 5 17612
= 23690 8
refl 23689
law 23692
subst 23691 490 23349 23444 23693
spec 23632 5 23633
subst 23688 23689 23664 23694 23695
refl 23684
law 23697
subst 23687 23683 23664 23696 23698
+ 23661 1
+ 127 1523
= 23700 23701
+ 490 1
= 23703 18185
all 23704
spec 23 112 2534
spec 23705 379 23706
spec 23702 13 23707
subst 23663 23684 23665 23699 23708
subst 23663 23665 23606 23682 23709
+ 23604 8
+ 23661 18
= 23712 23700
refl 23711
law 23714
subst 23713 8 13 17989 23715
+ 1 18
= 23599 23717
refl 23596
law 23719
subst 23718 1467 23604 23626 23720
subst 23603 23711 23660 23716 23721
subst 23603 23660 23606 23710 23722
subst 23603 23606 23607 23659 23723
subst 23602 113 17 23340 23724
subst 23600 490 127 23330 23725
mp 23597 23598 23726
intro 23727
mp 23595 2534 23728
intro 23729
gen 23730
mp 116 2534 23731
intro 23732
dne 23733
mp 23590 2534 23734
intro 23735
gen 23736
mp 131 2534 23737
intro 23738
dne 23739
intro 23740
intro 23741
gen 23742
gen 23743
gen 23744
gen 23745
mp 145 23585 23746
intro 23747
= 10003 17
spec 22362 8 2534
+ 379 18
= 23751 1
= 23751 13
= 1 15504
subst 23754 10001 112 2534 15625
subst 3956 112 10001 23755 4028
+ 1 22689
+ 15504 5
= 1 23758
= 23758 1
+ 15793 5
= 23761 1
+ 5 12645
spec 32 127 18047
+ 17 490
= 23765 25
spec 12152 1 12153
refl 18196
law 23768
subst 23766 128 12645 23767 23769
+ 15793 1
+ 17 2613
= 23771 23772
spec 17714 127 17715
spec 23773 1 23774
subst 23762 18196 23763 23770 23775
subst 23762 23763 23757 23764 23776
= 23758 13
spec 12152 5 12153
refl 10002
law 23780
subst 23778 10001 22689 23779 23781
subst 23760 23282 23757 23777 23782
subst 23759 10002 23757 23783 23781
+ 127 13
+ 379 17763
= 23786 1
+ 5 15504
= 23788 8
refl 23652
law 23790
subst 23789 10001 22689 23779 23791
all 23632
spec 34 127 2534
spec 23793 1 23794
spec 18187 5 23795
subst 23787 23652 23757 23792 23796
= 23751 2613
refl 10003
law 23799
subst 23798 8 13 17989 23800
subst 23752 23785 23757 23797 23801
subst 23752 23757 10002 23784 23802
subst 23753 10001 112 23756 23803
subst 23752 113 17 23340 23804
mp 23749 23750 23805
intro 23806
mp 22364 2534 23807
intro 23808
gen 23809
mp 116 2534 23810
intro 23811
dne 23812
mp 17312 2534 23813
intro 23814
gen 23815
mp 116 2534 23816
intro 23817
dne 23818
intro 23819
intro 23820
gen 23821
gen 23822
gen 23823
mp 126 23748 23824
intro 23825
spec 106 0 2534
= 6874 1
subst 23828 5 1 2534 7127
mp 14013 23827 23829
intro 23830
intro 23831
gen 23832
gen 23833
mp 111 23826 23834
intro 23835
= 15456 193
spec 100 51 2534
= 1 6
subst 23839 193 231 20294 23078
subst 20282 231 193 23840 20280
mp 23837 23838 23841
intro 23842
gen 23843
mp 103 23836 23844
intro 23845
spec 95 1 2534
spec 3 1 2534
mp 3 23847 23848
intro 23849
gen 23850
mp 98 23846 23851
intro 23852
= 14005 1
spec 90 0 2534
mp 23854 23855 14019
intro 23856
gen 23857
mp 93 23853 23858
intro 23859
* 69 193
* 17 221
= 23861 23862
imp 84 23863
all 23864
* 1 0
* 5 23866
= 1434 23867
ind 84
* 69 0
= 23870 1
* 5 0
* 17 0
= 23873 70
= 1 23872
mul0 1
law 23876
refl 23866
law 23878
subst 23875 23866 0 23877 23879
refl 23872
law 23881
subst 23874 0 23866 23880 23882
= 1 23873
mul0 5
law 23885
subst 23884 23872 0 23886 23882
subst 4854 23872 23867 23883 23887
mul0 59
law 23889
subst 23871 0 23867 23888 23890
mp 23868 23869 23891
* 363 6
= 23893 1
+ 82 69
* 363 5
+ 23896 363
= 23897 1
+ 83 69
+ 20947 363
= 23900 1
+ 59 5
* 17 23902
+ 69 17
* 112 23904
= 23905 253
= 1 22663
mulS 5 1
law 23908
refl 221
law 23910
subst 23907 221 23902 23909 23911
refl 23903
law 23913
subst 23906 23902 221 23912 23914
= 1 23905
+ 69 1
* 112 23917
+ 20947 253
= 23918 23919
spec 18585 59 18586
spec 23920 5 23921
subst 23916 23903 23899 23922 23914
subst 23901 23903 23862 23915 23923
= 23897 20041
refl 23895
law 23926
subst 23925 82 83 2534 23927
subst 23898 23899 23862 23924 23928
mulS 69 1
law 23930
subst 23894 23895 23862 23929 23931
intro 23932
gen 23933
mp 23865 23892 23934
gen 23935
gen 23936
mp 87 23860 23937
intro 23938
* 3450 5
= 23940 1
* 1 18
* 5 3450
= 23943 1
+ 11271 64
+ 10500 7299
= 23946 1
+ 70 64
+ 148 7299
+ 148 1
= 23949 23950
spec 66 1 2534
spec 65 5 23952
refl 23948
law 23954
subst 23951 64 59 23953 23955
= 23946 22743
spec 65 17 23952
refl 23945
law 23959
subst 23957 11271 70 23958 23960
subst 23947 23948 77 23956 23961
* 5 113
+ 10500 59
= 23963 23964
spec 73 17 17852
spec 23965 5 23966
subst 23944 23945 77 23962 23967
* 3450 1
* 1 3450
= 23969 23970
spec 66 18 2534
spec 23971 1 23972
subst 23941 23942 77 23968 23973
gen 23974
gen 23975
gen 23976
mp 81 23939 23977
intro 23978
* 17 22868
+ 69 220
= 23980 23981
imp 72 23982
all 23983
* 5 14005
+ 59 23872
= 23985 23986
ind 72
* 17 6872
= 23989 1
= 69 1
+ 59 0
+ 69 0
= 23993 23917
refl 23992
law 23995
subst 23994 0 23872 23887 23996
= 1 23993
add0 59
law 23999
subst 23998 23992 59 24000 23996
subst 23991 23992 23986 23997 24001
= 23989 70
refl 23985
law 24004
subst 24003 14005 1 14019 24005
subst 23990 59 23986 24002 24006
mp 23987 23988 24007
* 112 22883
= 24009 1
* 17 9
* 112 22881
= 24012 1
+ 68 17
* 112 18
+ 24015 112
= 24016 1
+ 71 17
+ 363 148
+ 24019 112
= 24020 1
+ 70 17
+ 69 24022
+ 148 112
+ 363 24024
+ 363 1
= 24025 24026
mulS 17 1
law 24028
subst 22583 220 24022 24029 22585
refl 24023
law 24031
subst 24027 24022 220 24030 24032
+ 24019 1
+ 363 23950
= 24034 24035
+ 12346 5
+ 24037 1
+ 12346 8
= 24038 24039
all 24040
spec 23 69 2534
spec 24041 70 24042
spec 24036 17 24043
subst 24021 24023 23981 24033 24044
= 24016 3442
refl 24014
law 24047
subst 24046 68 71 2534 24048
subst 24017 24018 23981 24045 24049
mulS 17 8
law 24051
subst 24013 24014 23981 24050 24052
= 24009 253
refl 23980
law 24055
subst 24054 22868 9 22886 24056
subst 24010 24011 23981 24053 24057
intro 24058
gen 24059
mp 23984 24008 24060
gen 24061
gen 24062
mp 75 23979 24063
intro 24064
= 221 21806
imp 65 24066
all 24067
= 23866 48
ind 65
= 23872 1
= 1 2592
spec 49 1 2534
refl 48
law 24074
subst 24072 48 0 24073 24075
subst 24071 0 48 24076 23877
mp 24069 24070 24077
= 22663 1
= 23904 1
+ 64 5
= 1 14826
spec 62 1 2534
spec 61 5 24083
refl 21806
law 24085
subst 24082 21806 24081 24084 24086
= 23904 42
refl 23902
law 24089
subst 24088 59 64 2534 24090
subst 24080 24081 21806 24087 24091
subst 24079 23902 21806 24092 23909
intro 24093
gen 24094
mp 24068 24078 24095
gen 24096
mp 67 24065 24097
intro 24098
* 6 193
+ 221 193
= 24100 24101
imp 61 24102
all 24103
+ 23866 0
= 21929 24105
ind 61
= 21933 1
+ 23872 0
= 1 24109
add0 23866
law 24111
refl 24105
law 24113
subst 24110 24105 23866 24112 24114
subst 4854 23866 24105 24115 23880
subst 24108 0 24105 24116 21937
mp 24106 24107 24117
* 168 6
= 24119 1
+ 753 168
= 24121 1
+ 60 6
+ 69 5
+ 24124 168
= 24125 1
+ 60 5
s 24127
+ 24124 17
s 24129
= 24130 1
+ 23902 1
s 24132
+ 23904 5
s 24134
= 24135 1
+ 23902 193
+ 23904 6
= 24138 23102
refl 24137
law 24140
subst 24139 23902 221 23912 24141
= 1 24138
addS 23902 1
law 24144
subst 24143 24137 24133 24145 24141
subst 24136 24137 24101 24142 24146
= 24130 193
+ 24124 1
+ 23917 5
= 24149 24150
+ 460 1
+ 24026 5
= 24152 24153
all 24154
spec 29 59 2534
spec 24155 1 24156
spec 24151 5 24157
refl 24128
law 24159
subst 24148 24127 24132 24158 24160
subst 24131 24133 24101 24147 24161
addS 60 5
law 24163
subst 24126 24128 24101 24162 24164
= 24121 23106
subst 24166 58 60 2534 22053
subst 24122 24123 24101 24165 24167
mulS 6 1
law 24169
subst 24120 22051 24101 24168 24170
intro 24171
gen 24172
mp 24104 24118 24173
gen 24174
mp 63 24099 24175
intro 24176
* 51 193
= 24178 193
imp 56 24179
all 24180
* 51 0
= 24182 0
ind 56
mul0 51
law 24185
mp 24183 24184 24186
* 51 6
= 24188 1
+ 55 51
+ 734 51
= 24191 1
+ 55 0
s 24193
+ 734 0
s 24195
= 24196 1
s 55
= 735 193
refl 24198
law 24200
subst 24199 55 1 2534 24201
= 24196 193
add0 55
law 24204
refl 24194
law 24206
subst 24203 24193 55 24205 24207
subst 24197 24198 193 24202 24208
addS 55 0
law 24210
subst 24192 24194 193 24209 24211
mulS 51 1
law 24213
subst 24189 24190 193 24212 24214
intro 24215
gen 24216
mp 24181 24187 24217
mp 57 24177 24218
intro 24219
= 7132 1
+ 23866 1
+ 23872 5
= 24223 1
= 24223 13
refl 24222
law 24226
subst 24225 23866 0 23877 24227
subst 24224 2 1 23848 24228
mulS 1 0
law 24230
subst 24221 24222 1 24229 24231
gen 24232
mp 54 24220 24233
intro 24234
* 0 193
= 24236 0
imp 49 24237
all 24238
* 0 0
= 24240 0
ind 49
mul0 0
law 24243
mp 24241 24242 24244
* 0 6
= 24246 1
+ 48 0
+ 2592 0
= 24249 1
add0 48
law 24251
subst 24250 48 0 2534 24252
mulS 0 1
law 24254
subst 24247 24248 0 24253 24255
intro 24256
gen 24257
mp 24239 24245 24258
mp 50 24235 24259
intro 24260
= 113 25
imp 24262 5830
= 128 8
imp 24264 22596
all 24265
spec 40 17 2534
spec 24266 5 24267
spec 24263 1 24268
= 135 1
= 23156 1
spec 14 5 20279
subst 24271 13 8 24272 2534
subst 24270 42 8 24273 23192
mp 36 24269 24274
intro 24275
gen 24276
gen 24277
gen 24278
mp 47 24261 24279
intro 24280
+ 17 193
= 24282 22868
imp 24283 37
imp 38 24284
all 24285
= 6872 14005
imp 24287 104
ind 38
subst 23828 14005 1 14019 2534
subst 3487 6872 1 24290 23118
intro 24291
mp 24288 24289 24292
= 23151 9
inj 25 8
law 24295
+ 112 6
= 24297 1
subst 24298 22868 9 22886 2534
= 1 24297
addS 17 1
law 24301
refl 24282
law 24303
subst 24300 24282 23151 24302 24304
subst 23154 24282 9 24299 24305
mp 24294 24296 24306
mp 36 2534 24307
intro 24308
intro 24309
gen 24310
mp 24286 24293 24311
gen 24312
gen 24313
mp 41 24281 24314
intro 24315
+ 112 18
= 24317 1
+ 3450 5
= 24319 1
+ 17763 1
+ 17 112
+ 24322 1
= 24323 18447
spec 17714 17 17715
spec 24324 1 24325
= 24319 13
spec 15796 5 15797
refl 19
law 24329
subst 24327 18 17763 24328 24330
subst 24320 24321 31 24326 24331
= 1 24319
+ 3450 1
= 24334 18446
spec 10005 5 10006
spec 24335 1 24336
subst 24333 19 20 24337 24330
subst 24318 19 31 24332 24338
gen 24339
gen 24340
gen 24341
mp 35 24316 24342
intro 24343
+ 17 13
+ 135 17
= 1 24346
spec 10005 1 10006
spec 17713 5 24348
refl 26
law 24350
subst 24347 26 24345 24349 24351
= 24317 113
refl 20
law 24354
subst 24353 8 13 17989 24355
subst 24318 24345 26 24352 24356
subst 24320 20 26 24357 24337
gen 24358
gen 24359
gen 24360
mp 30 24344 24361
intro 24362
+ 18 193
+ 17 22868
= 24364 24365
imp 21 24366
all 24367
+ 8 0
+ 5 14005
= 24369 24370
ind 21
+ 18 0
= 24373 1
= 1 6872
refl 14005
law 24376
subst 24375 14005 1 14019 24377
subst 3441 1 14005 24378 6734
add0 8
law 24380
subst 24374 8 24370 24379 24381
mp 24371 24372 24382
+ 3450 6
= 24384 1
s 19
s 24319
= 24387 1
s 20
s 24317
= 24390 1
+ 17 9
+ 112 22881
= 24393 113
refl 24392
law 24395
subst 24394 9 22868 22889 24396
= 1 24393
addS 17 8
law 24399
subst 24398 24392 24389 24400 24396
subst 24391 24392 24365 24397 24401
= 24387 193
refl 24386
law 24404
subst 24403 19 20 2534 24405
subst 24388 24389 24365 24402 24406
addS 18 1
law 24408
subst 24385 24386 24365 24407 24409
intro 24410
gen 24411
mp 24368 24383 24412
gen 24413
gen 24414
mp 24 24363 24415
intro 24416
= 22868 20227
imp 14 24418
all 24419
= 14005 2
ind 14
= 1 13575
refl 2
law 24424
subst 24423 2 1 23848 24425
subst 14013 1 2 24426 14019
mp 24421 24422 24427
s 13
= 1 20230
spec 11 1 2534
spec 10 5 24431
subst 24430 20227 24429 24432 20296
= 22881 193
refl 9
law 24435
subst 24434 8 13 2534 24436
subst 22882 24429 20227 24433 24437
subst 23114 9 20227 24438 22886
intro 24439
gen 24440
mp 24420 24428 24441
gen 24442
mp 16 24417 24443
intro 24444
+ 6 193
s 22868
= 24446 24447
imp 10 24448
all 24449
+ 193 0
= 24451 20283
ind 10
+ 6 0
= 24454 1
subst 23056 1 14005 24378 23078
add0 193
law 24457
subst 24455 193 20283 24456 24458
mp 24452 24453 24459
+ 168 6
= 24461 1
s 7
s 20233
= 24464 1
s 9
s 22881
= 24467 193
refl 24466
law 24469
subst 24468 9 22868 22889 24470
= 24464 193
refl 24463
law 24473
subst 24472 7 9 2534 24474
subst 24465 24466 24447 24471 24475
addS 6 1
law 24477
subst 24462 24463 24447 24476 24478
intro 24479
gen 24480
mp 24450 24460 24481
gen 24482
mp 12 24445 24483
intro 24484
+ 0 193
= 24486 193
imp 3 24487
all 24488
+ 0 0
= 24490 0
ind 3
mp 24491 24492 6808
+ 0 6
= 24494 1
s 2
s 13575
= 24497 193
refl 24496
law 24499
subst 24498 2 1 2534 24500
addS 0 1
law 24502
subst 24495 24496 193 24501 24503
intro 24504
gen 24505
mp 24489 24493 24506
mp 4 24485 24507"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n2) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = ((n10 * n3) + n3)) → False)) → False) → (((Nat.succ 0) + n11) = ((n10 * n3) + n3))) → ((((∀ n15 : Nat, (((((n10 * n3) + n3) + n15) = (Nat.succ 0)) → False)) → False) → (n11 = 0)) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n3) → False)) → False) → (((Nat.succ 0) + n12) = n3)) → ((((∀ n15 : Nat, (((n3 + n15) = (Nat.succ 0)) → False)) → False) → (n12 = 0)) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n12) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n12 + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n12 + n15) = n11) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n12) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n12) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n12) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n13 * n14))) → False)) → False) → False)) → False))))))))))) → (((∀ n10 : Nat, ((((Nat.succ n4) + n10) = n2) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = ((n4 * n3) + n3)) → False)) → False) → (((Nat.succ 0) + n5) = ((n4 * n3) + n3))) → ((((∀ n10 : Nat, (((((n4 * n3) + n3) + n10) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → (((Nat.succ 0) + n6) = n3)) → ((((∀ n10 : Nat, (((n3 + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n6) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n6 + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n6 + n10) = n5) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n9)) → False)) → False) → False)) → False) → (n9 = (n7 * n8))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n2) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n4 * n3) + n3)) → False)) → False) → (((Nat.succ 0) + n5) = ((n4 * n3) + n3))) → ((((∀ n9 : Nat, (((((n4 * n3) + n3) + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → (((Nat.succ 0) + n6) = n3)) → ((((∀ n9 : Nat, (((n3 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n6) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n6 + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n6 + n9) = n5) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n6) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n7 * n8))) → False)) → False) → False)) → False))))))))))) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n4 * n2) + n2)) → False)) → False) → (((Nat.succ 0) + n5) = ((n4 * n2) + n2))) → ((((∀ n9 : Nat, (((((n4 * n2) + n2) + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n2) → False)) → False) → (((Nat.succ 0) + n6) = n2)) → ((((∀ n9 : Nat, (((n2 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n6) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n6 + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n6 + n9) = n5) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n6) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n7 * n8))) → False)) → False) → False)) → False))))))))))) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n2)) → ((((∃ n15 : Nat, (((Nat.succ 0) + n15) = ((n10 * n3) + n3))) → (((Nat.succ 0) + n11) = ((n10 * n3) + n3))) ∧ ((∃ n15 : Nat, ((((n10 * n3) + n3) + n15) = (Nat.succ 0))) → (n11 = 0))) → ((((∃ n15 : Nat, (((Nat.succ 0) + n15) = n3)) → (((Nat.succ 0) + n12) = n3)) ∧ ((∃ n15 : Nat, ((n3 + n15) = (Nat.succ 0))) → (n12 = 0))) → ((((∃ n15 : Nat, (((Nat.succ n11) + n15) = n12)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n12 + n15) = n11)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n12 + n15) = n11) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n12)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n12) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n12) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) → ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ n4) + n10) = n2)) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = ((n4 * n3) + n3))) → (((Nat.succ 0) + n5) = ((n4 * n3) + n3))) ∧ ((∃ n10 : Nat, ((((n4 * n3) + n3) + n10) = (Nat.succ 0))) → (n5 = 0))) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n10 : Nat, ((n3 + n10) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n10 : Nat, (((Nat.succ n5) + n10) = n6)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n6 + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n6 + n10) = n5) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n9)))) → (n9 = (n7 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ 0))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n4) + n9) = n2)) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n4 * n3) + n3))) → (((Nat.succ 0) + n5) = ((n4 * n3) + n3))) ∧ ((∃ n9 : Nat, ((((n4 * n3) + n3) + n9) = (Nat.succ 0))) → (n5 = 0))) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n9 : Nat, ((n3 + n9) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n9 : Nat, (((Nat.succ n5) + n9) = n6)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n6 + n9) = n5)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n6 + n9) = n5) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n6) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n7 * n8))))))))))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n5 = (Nat.succ 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ 0))) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n4 * n2) + n2))) → (((Nat.succ 0) + n5) = ((n4 * n2) + n2))) ∧ ((∃ n9 : Nat, ((((n4 * n2) + n2) + n9) = (Nat.succ 0))) → (n5 = 0))) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = n2)) → (((Nat.succ 0) + n6) = n2)) ∧ ((∃ n9 : Nat, ((n2 + n9) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n9 : Nat, (((Nat.succ n5) + n9) = n6)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n6 + n9) = n5)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n6 + n9) = n5) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n6) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + (n7 * n8))))))))))))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n3 = (Nat.succ 0)))))))))))))) :=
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
