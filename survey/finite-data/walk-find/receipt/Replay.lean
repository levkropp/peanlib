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
  peanis_table% "v n1
v n0
+ 0 1
+ 1 0
= 2 3
all 4
all 5
s 1
+ 0 7
s 2
= 8 9
all 10
all 11
* 0 7
* 0 1
+ 14 0
= 13 15
all 16
all 17
* 1 0
= 14 19
all 20
all 21
v n2
+ 23 0
+ 24 1
+ 23 2
= 25 26
all 27
all 28
all 29
z
+ 1 31
= 32 1
all 33
* 1 31
= 35 31
all 36
bot
imp 37 38
imp 34 39
imp 40 38
imp 41 38
imp 30 42
imp 43 38
imp 44 38
imp 22 45
imp 46 38
imp 47 38
imp 18 48
imp 49 38
imp 50 38
imp 12 51
imp 52 38
imp 53 38
imp 6 54
imp 55 38
+ 23 1
v n3
= 57 58
imp 59 38
all 60
imp 61 38
= 2 23
imp 62 63
+ 58 1
= 65 23
imp 66 38
all 67
imp 68 38
= 1 31
imp 69 70
imp 71 38
imp 64 72
imp 73 38
imp 74 64
all 75
all 76
all 77
imp 74 71
all 79
all 80
all 81
imp 82 38
imp 78 83
imp 84 38
imp 85 38
imp 56 86
imp 87 38
= 1 23
imp 69 89
= 1 0
imp 62 91
imp 92 38
imp 90 93
imp 94 38
imp 95 90
all 96
all 97
all 98
imp 95 92
all 100
all 101
all 102
imp 103 38
imp 99 104
imp 105 38
imp 106 38
imp 88 107
imp 108 38
= 57 0
imp 110 38
all 111
imp 112 38
imp 63 38
all 114
imp 115 38
= 0 1
imp 116 117
imp 113 118
all 119
all 120
s 0
+ 122 1
= 123 23
imp 124 38
all 125
imp 126 38
imp 127 38
imp 128 113
all 129
all 130
s 122
+ 132 1
s 23
= 133 134
imp 135 38
all 136
imp 137 38
imp 127 138
all 139
all 140
imp 138 127
all 142
all 143
s 31
+ 145 1
= 146 122
imp 147 38
all 148
imp 149 38
all 150
+ 134 1
= 152 122
imp 153 38
all 154
imp 155 38
imp 113 156
all 157
all 158
imp 156 113
all 160
all 161
imp 117 38
= 152 0
imp 164 38
all 165
imp 166 38
imp 163 167
imp 113 168
all 169
all 170
s 58
+ 172 1
= 173 23
imp 174 38
all 175
imp 176 38
= 173 0
imp 178 38
all 179
imp 180 38
imp 167 181
imp 177 182
all 183
all 184
all 185
= 9 23
= 123 58
imp 188 38
all 189
imp 190 38
imp 187 191
all 192
all 193
all 194
+ 58 0
s 196
v n4
= 197 198
s 57
= 200 198
s 198
+ 202 1
= 203 58
imp 204 38
all 205
imp 206 38
imp 207 127
imp 201 208
imp 199 209
all 210
all 211
all 212
all 213
all 214
imp 215 38
imp 195 216
imp 217 38
imp 218 38
imp 186 219
imp 220 38
imp 221 38
imp 171 222
imp 223 38
imp 224 38
imp 162 225
imp 226 38
imp 227 38
imp 159 228
imp 229 38
imp 230 38
imp 151 231
imp 232 38
imp 233 38
imp 144 234
imp 235 38
imp 236 38
imp 141 237
imp 238 38
imp 239 38
imp 131 240
imp 241 38
imp 242 38
imp 121 243
imp 244 38
imp 245 38
imp 109 246
imp 247 38"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
= 8 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 2 5
imp 79 74
all 80
imp 81 74
all 82
= 8 6
imp 84 74
all 85
imp 86 74
all 87
= 5 1
= 25 5
imp 90 74
all 91
imp 92 74
imp 89 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 74
all 100
imp 101 74
= 98 5
imp 103 74
all 104
imp 105 74
imp 93 106
imp 102 107
all 108
all 109
all 110
v n4
+ 112 1
= 113 97
imp 114 74
all 115
imp 116 74
+ 112 17
+ 118 1
+ 97 5
= 119 120
imp 121 74
all 122
imp 123 74
imp 93 124
imp 117 125
all 126
all 127
all 128
all 129
+ 120 1
= 131 18
imp 132 74
all 133
imp 134 74
imp 135 102
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 74
all 143
imp 144 74
imp 93 145
all 146
all 147
= 7 5
imp 149 74
all 150
imp 151 74
imp 152 74
all 153
= 1 0
imp 155 74
s 1
= 5 157
imp 158 74
all 159
imp 160 74
imp 156 161
all 162
imp 93 74
= 8 17
imp 165 74
all 166
imp 167 74
imp 164 168
all 169
all 170
imp 89 74
= 141 5
imp 173 74
all 174
imp 175 74
imp 172 176
imp 93 177
all 178
all 179
imp 168 89
imp 93 181
all 182
all 183
= 7 17
imp 185 74
all 186
imp 187 74
imp 164 188
all 189
all 190
imp 176 74
imp 192 168
all 193
all 194
imp 145 93
all 196
all 197
imp 188 74
imp 199 93
all 200
all 201
s 6
+ 203 1
= 204 140
imp 205 74
all 206
imp 207 74
imp 188 208
all 209
all 210
imp 208 188
all 212
all 213
+ 51 1
= 215 6
imp 216 74
all 217
imp 218 74
all 219
s 97
+ 221 1
= 222 17
imp 223 74
all 224
imp 225 74
= 222 5
imp 227 74
all 228
imp 229 74
imp 176 230
imp 226 231
all 232
all 233
all 234
= 9 17
= 7 97
imp 237 74
all 238
imp 239 74
imp 236 240
all 241
all 242
all 243
s 120
= 245 112
s 25
= 247 112
s 112
+ 249 1
= 250 97
imp 251 74
all 252
imp 253 74
imp 254 188
imp 248 255
imp 246 256
all 257
all 258
all 259
all 260
all 261
imp 262 74
imp 244 263
imp 264 74
imp 265 74
imp 235 266
imp 267 74
imp 268 74
imp 180 269
imp 270 74
imp 271 74
imp 198 272
imp 273 74
imp 274 74
imp 148 275
imp 276 74
imp 277 74
imp 220 278
imp 279 74
imp 280 74
imp 214 281
imp 282 74
imp 283 74
imp 211 284
imp 285 74
imp 286 74
imp 202 287
imp 288 74
imp 289 74
imp 184 290
imp 291 74
+ 5 157
= 293 9
all 294
all 295
* 5 157
+ 56 5
= 297 298
all 299
all 300
+ 1 0
= 302 1
all 303
* 1 0
= 305 0
all 306
imp 307 74
imp 304 308
imp 309 74
imp 310 74
imp 24 311
imp 312 74
imp 313 74
imp 64 314
imp 315 74
imp 316 74
imp 301 317
imp 318 74
imp 319 74
imp 296 320
imp 321 74
imp 322 74
imp 16 323
imp 324 74
= 25 97
imp 326 74
all 327
imp 328 74
imp 329 165
imp 102 155
imp 331 74
imp 330 332
imp 333 74
imp 334 330
all 335
all 336
all 337
imp 334 331
all 339
all 340
all 341
imp 342 74
imp 338 343
imp 344 74
imp 345 74
imp 325 346
imp 347 74
= 1 17
imp 102 349
= 1 5
imp 329 351
imp 352 74
imp 350 353
imp 354 74
imp 355 350
all 356
all 357
all 358
imp 355 352
all 360
all 361
all 362
imp 363 74
imp 359 364
imp 365 74
imp 366 74
imp 348 367
imp 368 74
hyp
= 25 42
spec 15 5 370
spec 371 1 372
gen 373
gen 374
mp 16 370 375
+ 17 6
= 377 1
+ 51 13
s 18
= 1 380
= 380 1
+ 13 51
+ 5 17
+ 384 51
= 385 1
+ 51 5
+ 1 387
+ 5 215
+ 51 8
= 389 390
spec 34 1 370
spec 33 51 392
spec 391 5 393
+ 5 51
+ 1 395
+ 17 51
+ 5 397
= 398 8
spec 371 51 372
refl 396
law 401
subst 399 395 387 400 402
+ 384 1
= 404 31
spec 23 1 370
spec 22 5 406
spec 405 51 407
subst 386 396 388 403 408
subst 386 388 379 394 409
s 13
= 1 385
+ 13 0
s 413
+ 384 0
s 415
= 416 157
add0 13
law 418
refl 414
law 420
subst 417 413 13 419 421
addS 13 0
law 423
subst 386 414 411 422 424
refl 383
law 426
subst 412 383 411 425 427
= 380 157
refl 9
law 430
subst 429 8 13 373 431
subst 382 411 383 428 432
subst 382 383 379 410 433
subst 381 9 379 434 431
+ 17 387
= 436 1
+ 51 18
= 438 215
refl 390
law 440
subst 439 8 13 373 441
+ 17 215
+ 51 25
= 443 444
+ 97 8
+ 5 98
= 446 447
all 448
spec 34 5 370
spec 449 51 450
spec 445 1 451
subst 437 390 379 442 452
= 377 25
= 6 1
+ 1 51
spec 15 1 370
spec 14 51 457
= 1 395
= 395 1
s 302
+ 5 0
s 462
= 463 157
add0 1
law 465
refl 461
law 467
subst 464 302 1 466 468
addS 1 0
law 470
subst 460 461 157 469 471
refl 456
law 473
subst 459 456 157 472 474
subst 455 456 215 458 475
refl 293
law 477
subst 454 157 215 476 478
subst 378 389 379 453 479
subst 378 379 9 435 480
gen 481
gen 482
mp 296 370 483
* 17 6
= 485 1
+ 61 5
+ 66 17
= 1 488
= 488 42
* 1 17
= 67 491
spec 63 5 370
spec 492 1 493
refl 298
law 495
subst 490 56 61 494 496
subst 489 298 487 497 496
* 5 215
* 17 387
= 500 1
+ 5 61
spec 371 61 372
* 5 51
+ 504 56
* 17 51
+ 506 66
= 507 1
+ 5 56
+ 17 66
= 510 25
refl 509
law 512
subst 511 56 61 494 513
+ 1 66
= 507 515
spec 53 5 370
refl 505
law 518
subst 516 504 5 517 519
subst 508 509 502 514 520
* 17 215
+ 506 67
= 522 523
* 97 8
* 97 5
* 97 1
+ 526 527
= 525 528
all 529
spec 71 5 370
spec 530 51 531
spec 524 1 532
subst 501 505 502 521 533
subst 501 502 487 503 534
= 485 67
refl 297
law 537
subst 536 157 215 476 538
subst 486 499 487 535 539
subst 486 487 298 498 540
gen 541
gen 542
mp 301 370 543
gen 494
gen 545
mp 64 370 546
+ 97 17
+ 548 5
= 549 1
+ 1 384
+ 97 18
= 1 552
= 552 1
+ 17 13
+ 97 384
= 556 1
+ 1 18
+ 5 548
= 559 8
+ 1 97
= 98 561
spec 15 17 370
spec 562 5 563
refl 558
law 565
subst 560 18 384 564 566
+ 112 8
+ 5 113
= 568 569
all 570
spec 34 17 370
spec 571 1 572
spec 448 5 573
subst 557 558 551 567 574
= 552 98
refl 20
law 577
subst 576 8 13 373 578
subst 554 555 551 575 579
subst 553 20 551 580 578
+ 17 97
+ 582 5
= 583 1
+ 5 42
spec 449 1 450
spec 32 17 586
+ 17 120
= 588 25
spec 562 1 563
refl 31
law 591
subst 589 25 42 590 592
+ 582 1
+ 17 98
= 594 595
= 131 446
all 597
spec 23 5 370
spec 598 17 599
spec 596 1 600
subst 584 31 585 593 601
subst 584 585 551 587 602
= 549 13
refl 19
law 605
subst 604 18 384 564 606
subst 550 404 551 603 607
subst 550 551 20 581 608
gen 609
gen 610
gen 611
mp 24 370 612
gen 466
mp 304 370 614
mul0 1
law 616
gen 617
mp 307 615 618
intro 619
mp 310 613 620
intro 621
mp 313 547 622
intro 623
mp 316 544 624
intro 625
mp 319 484 626
intro 627
mp 322 376 628
intro 629
mp 325 370 630
mp 330 370 370
intro 632
intro 633
mp 333 370 634
intro 635
dne 636
mp 329 637 370
intro 638
intro 639
gen 640
gen 641
gen 642
mp 338 370 643
mp 331 370 370
intro 645
intro 646
mp 333 370 647
intro 648
dne 649
mp 102 650 370
intro 651
intro 652
gen 653
gen 654
gen 655
mp 342 644 656
intro 657
mp 345 631 658
intro 659
mp 348 370 660
mp 350 370 370
intro 662
intro 663
mp 354 370 664
intro 665
dne 666
mp 102 667 370
intro 668
intro 669
gen 670
gen 671
gen 672
mp 359 370 673
mp 352 370 370
intro 675
intro 676
mp 354 370 677
intro 678
dne 679
mp 329 680 370
intro 681
intro 682
gen 683
gen 684
gen 685
mp 363 674 686
intro 687
mp 366 661 688
intro 689
mp 369 370 690
mp 184 370 370
mp 202 370 370
mp 211 370 370
mp 214 370 370
mp 220 370 370
mp 148 370 370
mp 198 370 370
mp 180 370 370
mp 235 370 370
mp 244 370 370
mp 262 701 370
intro 702
mp 265 700 703
intro 704
mp 268 699 705
intro 706
mp 271 698 707
intro 708
mp 274 697 709
intro 710
mp 277 696 711
intro 712
mp 280 695 713
intro 714
mp 283 694 715
intro 716
mp 286 693 717
intro 718
mp 289 692 719
intro 720
mp 292 691 721
intro 722
intro 723
+ 6 112
+ 725 1
+ 17 112
= 726 727
imp 728 74
all 729
imp 730 74
+ 140 5
+ 732 1
= 733 120
imp 734 74
all 735
imp 736 74
= 141 97
imp 738 74
all 739
imp 740 74
imp 737 741
+ 221 5
+ 743 1
= 744 18
imp 745 74
all 746
imp 747 74
imp 748 226
all 749
spec 138 157 370
spec 750 5 751
spec 742 97 752
+ 249 5
+ 754 1
= 755 727
imp 756 74
all 757
imp 758 74
= 726 754
imp 760 74
all 761
imp 762 74
v n5
+ 140 764
+ 765 1
s 764
+ 767 17
= 766 768
imp 769 74
all 770
imp 771 74
+ 768 1
= 773 5
imp 774 74
all 775
imp 776 74
= 766 5
imp 778 74
all 779
imp 780 74
imp 777 781
imp 772 782
+ 5 97
v n6
+ 221 785
+ 786 1
= 787 17
imp 788 74
all 789
imp 790 74
= 787 5
imp 792 74
all 793
imp 794 74
imp 93 795
imp 791 796
all 797
+ 157 97
spec 110 799 370
spec 798 222 800
spec 783 784 801
= 799 222
= 725 1
imp 804 781
spec 95 799 370
spec 805 222 806
+ 51 561
= 1 754
= 754 1
+ 51 97
+ 811 1
+ 51 112
+ 813 5
= 814 1
+ 51 98
+ 112 5
+ 51 817
= 818 215
+ 1 112
= 113 820
spec 15 97 370
spec 821 1 822
refl 816
law 824
subst 819 98 561 823 825
+ 813 1
+ 51 113
= 827 828
+ 387 1
= 830 390
all 831
spec 23 51 370
spec 832 97 833
spec 829 1 834
subst 815 816 808 826 835
= 754 13
= 249 1
+ 97 51
spec 821 51 822
+ 112 51
= 1 841
= 841 1
+ 97 0
s 844
+ 112 0
s 846
= 847 157
add0 97
law 849
refl 845
law 851
subst 848 844 97 850 852
addS 97 0
law 854
subst 843 845 221 853 855
refl 839
law 857
subst 842 839 221 856 858
subst 838 839 811 840 859
refl 222
law 861
subst 837 221 811 860 862
subst 810 812 808 836 863
subst 809 222 808 864 862
+ 215 97
spec 832 1 833
spec 831 97 867
= 725 820
refl 799
law 870
subst 869 157 215 476 871
subst 804 866 808 868 872
subst 804 808 222 865 873
mp 803 807 874
mp 763 802 875
= 119 727
imp 877 74
all 878
imp 879 74
= 755 118
imp 881 74
all 882
imp 883 74
+ 764 97
= 773 885
imp 886 74
all 887
imp 888 74
+ 885 1
= 890 5
imp 891 74
all 892
imp 893 74
imp 894 777
imp 889 895
s 785
+ 897 97
+ 898 1
= 899 17
imp 900 74
all 901
imp 902 74
= 899 5
imp 904 74
all 905
imp 906 74
imp 93 907
imp 903 908
all 909
spec 110 222 370
spec 910 120 911
spec 896 784 912
= 131 118
imp 914 74
all 915
imp 916 74
= 755 120
imp 918 74
all 919
imp 920 74
= 773 118
imp 922 74
all 923
imp 924 74
= 119 5
imp 926 74
all 927
imp 928 74
imp 929 777
imp 925 930
spec 910 25 911
spec 931 120 932
+ 767 1
= 934 112
imp 935 74
all 936
imp 937 74
= 773 817
imp 939 74
all 940
imp 941 74
imp 93 942
imp 938 943
+ 897 1
= 945 764
imp 946 74
all 947
imp 948 74
+ 897 17
+ 950 1
+ 764 5
= 951 952
imp 953 74
all 954
imp 955 74
imp 93 956
imp 949 957
all 958
v n7
s 960
+ 961 1
= 962 97
imp 963 74
all 964
imp 965 74
+ 961 17
+ 967 1
= 968 120
imp 969 74
all 970
imp 971 74
imp 93 972
imp 966 973
all 974
all 975
spec 129 221 370
spec 976 17 977
spec 959 1 978
spec 944 1 979
mp 254 980 370
spec 77 1 370
mp 77 981 982
mp 921 933 983
+ 245 1
s 118
= 985 986
imp 987 74
all 988
imp 989 74
+ 986 1
= 991 6
imp 992 74
all 993
imp 994 74
imp 995 929
spec 197 25 370
spec 996 120 997
+ 764 1
= 999 986
imp 1000 74
all 1001
imp 1002 74
= 985 764
imp 1004 74
all 1005
imp 1006 74
= 991 785
imp 1008 74
all 1009
imp 1010 74
+ 785 1
= 1012 5
imp 1013 74
all 1014
imp 1015 74
= 991 5
imp 1017 74
all 1018
imp 1019 74
imp 1016 1020
imp 1011 1021
s 885
+ 1023 1
= 1024 17
imp 1025 74
all 1026
imp 1027 74
= 1024 5
imp 1029 74
all 1030
imp 1031 74
imp 93 1032
imp 1028 1033
all 1034
spec 110 247 370
spec 1035 112 1036
spec 1022 245 1037
= 245 1
imp 1039 1020
spec 95 247 370
spec 1040 112 1041
mp 248 1042 370
mp 1007 1038 1043
= 112 245
= 764 1
imp 1046 1016
spec 95 112 370
spec 1047 245 1048
= 1 986
refl 245
law 1051
subst 1050 245 112 370 1052
mp 1045 1049 1053
mp 1003 1044 1054
mp 990 998 1055
mp 917 984 1056
mp 884 913 1057
= 120 784
= 118 1
imp 1060 894
spec 95 120 370
spec 1061 784 1062
spec 821 5 822
mp 1059 1063 1064
mp 880 1058 1065
mp 759 876 1066
mp 731 753 1067
intro 1068
intro 1069
intro 1070
gen 1071
gen 1072
gen 1073
gen 1074
gen 1075
mp 262 724 1076
intro 1077
+ 157 5
= 1079 17
spec 238 5 370
+ 6 17
= 1082 1
+ 215 5
spec 831 5 867
= 1082 42
refl 1079
law 1087
subst 1086 157 215 476 1088
subst 1083 1084 379 1085 1089
subst 1083 379 9 435 1090
subst 1083 9 17 370 1091
mp 1080 1081 1092
intro 1093
intro 1094
gen 1095
gen 1096
gen 1097
mp 244 1078 1098
intro 1099
= 250 5
imp 1101 74
all 1102
imp 1103 74
imp 106 1104
imp 254 1105
= 934 17
imp 1107 74
all 1108
imp 1109 74
= 934 5
imp 1111 74
all 1112
imp 1113 74
imp 93 1114
imp 1110 1115
all 1116
spec 110 140 370
spec 1117 5 1118
spec 1106 1 1119
mp 226 1120 370
= 25 140
imp 1122 74
all 1123
imp 1124 74
= 98 221
imp 1126 74
all 1127
imp 1128 74
imp 230 106
imp 1129 1130
= 113 17
imp 1132 74
all 1133
imp 1134 74
= 113 5
imp 1136 74
all 1137
imp 1138 74
imp 93 1139
imp 1135 1140
all 1141
spec 110 5 370
spec 1142 6 1143
spec 1131 1 1144
spec 87 5 370
mp 1125 1145 1146
mp 176 1147 370
mp 93 1121 1148
intro 1149
intro 1150
gen 1151
gen 1152
gen 1153
mp 235 1100 1154
intro 1155
= 17 1
imp 1157 74
imp 1158 230
imp 106 1159
spec 179 5 370
spec 1160 1 1161
mp 93 1162 370
mp 172 1163 370
intro 1164
intro 1165
gen 1166
gen 1167
mp 180 1156 1168
intro 1169
= 222 6
imp 1171 74
all 1172
imp 1173 74
imp 1174 106
spec 197 5 370
spec 1175 1 1176
mp 145 1177 370
intro 1178
gen 1179
gen 1180
mp 198 1170 1181
intro 1182
imp 106 1174
spec 147 5 370
spec 1184 1 1185
mp 93 1186 370
intro 1187
gen 1188
gen 1189
mp 148 1183 1190
intro 1191
imp 82 219
spec 147 0 370
spec 1193 1 1194
spec 82 1 370
mp 82 1195 1196
gen 1197
mp 220 1192 1198
intro 1199
s 140
+ 1201 1
= 1202 6
imp 1203 74
all 1204
imp 1205 74
imp 1206 176
spec 197 157 370
spec 1207 5 1208
mp 208 1209 370
intro 1210
gen 1211
gen 1212
mp 214 1200 1213
intro 1214
imp 176 1206
spec 147 157 370
spec 1216 5 1217
mp 188 1218 370
intro 1219
gen 1220
gen 1221
mp 211 1215 1222
intro 1223
spec 194 1 370
spec 193 5 1225
mp 199 1226 370
intro 1227
gen 1228
gen 1229
mp 202 1224 1230
intro 1231
= 8 97
imp 1233 74
all 1234
imp 1235 74
imp 1236 1157
imp 106 1237
spec 183 5 370
spec 1238 1 1239
mp 93 1240 370
mp 168 1241 370
intro 1242
intro 1243
gen 1244
gen 1245
mp 184 1232 1246
intro 1247
+ 397 1
= 1249 395
imp 1250 74
all 1251
imp 1252 74
+ 817 1
= 1254 18
imp 1255 74
all 1256
imp 1257 74
imp 1258 1135
all 1259
spec 138 5 370
spec 1260 1 1261
spec 136 51 1262
= 141 395
imp 1264 74
all 1265
imp 1266 74
= 1249 140
imp 1268 74
all 1269
imp 1270 74
+ 839 1
= 1272 221
imp 1273 74
all 1274
imp 1275 74
= 1272 5
imp 1277 74
all 1278
imp 1279 74
imp 230 1280
imp 1276 1281
+ 841 1
= 1283 17
imp 1284 74
all 1285
imp 1286 74
= 1283 5
imp 1288 74
all 1289
imp 1290 74
imp 93 1291
imp 1287 1292
all 1293
spec 110 395 370
spec 1294 6 1295
spec 1282 456 1296
= 395 6
= 397 1
imp 1299 1280
spec 95 395 370
spec 1300 6 1301
= 1 140
= 140 1
= 1 397
+ 17 0
s 1306
= 1307 157
add0 5
law 1309
refl 463
law 1311
subst 1308 462 5 1310 1312
addS 5 0
law 1314
subst 1299 463 6 1313 1315
refl 395
law 1317
subst 1305 395 6 1316 1318
subst 1304 395 387 400 1319
refl 6
law 1321
subst 1303 6 387 1320 1322
subst 1299 387 6 1323 400
mp 1298 1302 1324
mp 1271 1297 1325
= 7 395
imp 1327 74
all 1328
imp 1329 74
= 222 140
imp 1331 74
all 1332
imp 1333 74
imp 1334 231
= 250 17
imp 1336 74
all 1337
imp 1338 74
imp 93 1104
imp 1339 1340
all 1341
spec 110 6 370
spec 1342 157 1343
spec 1335 456 1344
mp 145 1345 370
= 157 456
imp 455 176
spec 95 157 370
spec 1348 456 1349
subst 459 456 215 458 474
subst 455 215 456 1351 476
mp 1347 1350 1352
mp 1330 1346 1353
mp 1267 1326 1354
mp 1253 1263 1355
intro 1356
gen 1357
gen 1358
mp 198 1248 1359
intro 1360
imp 168 74
spec 190 1 370
spec 189 5 1363
mp 1362 1364 370
mp 176 370 1365
intro 1366
dne 1367
intro 1368
gen 1369
gen 1370
mp 195 1361 1371
intro 1372
imp 351 74
spec 179 1 370
spec 178 5 1375
imp 106 74
imp 1377 1236
spec 170 5 370
spec 1378 1 1379
mp 164 1380 370
mp 168 1376 1381
imp 1157 106
spec 95 5 370
spec 1383 1 1384
refl 1
law 1386
subst 351 1 5 370 1387
mp 89 1385 1388
mp 93 370 1389
intro 1390
mp 1374 1382 1391
intro 1392
gen 1393
gen 1394
mp 191 1373 1395
intro 1396
= 141 17
imp 1398 74
all 1399
imp 1400 74
spec 153 5 370
imp 93 230
imp 226 1403
spec 1342 1 1343
spec 1404 5 1405
mp 176 1406 1164
mp 168 1407 370
mp 1401 1402 1408
intro 1409
dne 1410
intro 1411
intro 1412
gen 1413
gen 1414
mp 184 1397 1415
intro 1416
spec 162 1 370
mp 156 1418 370
spec 252 1 370
= 1 97
= 1 118
refl 120
law 1423
subst 1422 120 17 370 1424
refl 17
law 1426
subst 1421 17 120 1425 1427
= 754 113
refl 5
law 1430
subst 349 5 157 370 1431
+ 97 157
+ 112 6
= 1 1434
= 1434 1
+ 97 215
+ 112 387
= 1438 1
+ 112 215
= 1440 828
+ 764 8
+ 5 999
= 1442 1443
all 1444
spec 34 97 370
spec 1445 51 1446
spec 1441 1 1447
subst 1439 816 808 826 1448
= 1434 113
refl 1433
law 1451
subst 1450 157 215 476 1452
subst 1436 1437 808 1449 1453
subst 1435 1433 808 1454 1452
subst 810 808 1433 1455 864
subst 1429 157 5 1432 1456
subst 810 120 17 1428 1457
mp 223 1420 1458
intro 1459
mp 254 370 1460
intro 1461
gen 1462
mp 160 1419 1463
intro 1464
dne 1465
mp 226 370 1466
intro 1467
= 97 1
= 97 98
subst 351 1 0 370 1387
= 1 844
add0 17
law 1473
refl 1306
law 1475
subst 1472 1306 17 1474 1476
subst 1470 0 1 1471 1477
subst 1469 25 5 370 1478
mp 37 370 1479
intro 1480
dne 1481
mp 226 370 1482
intro 1483
mp 156 1468 1484
intro 1485
dne 1486
mp 226 370 1487
intro 1488
gen 1489
mp 92 370 1490
intro 1491
dne 1492
intro 1493
intro 1494
gen 1495
gen 1496
mp 180 1417 1497
intro 1498
= 8 140
imp 1500 74
all 1501
imp 1502 74
imp 192 1503
all 1504
imp 170 1505
all 1506
imp 82 74
= 8 0
imp 1509 74
all 1510
imp 1511 74
imp 1508 1512
all 1513
ind 170
mp 82 370 1196
intro 1516
dne 1517
intro 1518
gen 1519
mp 1514 1515 1520
= 25 221
imp 1522 74
all 1523
imp 1524 74
= 8 249
imp 1526 74
all 1527
imp 1528 74
spec 147 1 370
spec 146 17 1530
imp 1139 74
= 8 112
imp 1533 74
all 1534
imp 1535 74
imp 1532 1536
spec 1537 1 370
= 250 6
imp 1539 74
all 1540
imp 1541 74
imp 1139 1542
spec 147 17 370
spec 1543 1 1544
mp 106 1545 370
subst 1104 157 5 1432 1546
mp 226 370 1547
intro 1548
mp 1377 1538 1549
mp 1236 1531 1550
subst 1529 157 5 1432 1551
mp 1525 370 1552
intro 1553
gen 1554
mp 160 1419 1555
intro 1556
dne 1557
mp 1503 370 1558
intro 1559
= 8 221
imp 1561 74
all 1562
imp 1563 74
spec 82 6 370
subst 1564 0 1 1471 1565
mp 1503 370 1566
intro 1567
mp 156 1560 1568
intro 1569
dne 1570
intro 1571
gen 1572
intro 1573
gen 1574
mp 1507 1521 1575
mp 171 1499 1576
intro 1577
= 157 0
imp 1579 74
= 6 157
imp 1581 74
all 1582
imp 1583 74
imp 1580 1584
imp 162 1585
all 1586
= 0 0
imp 1588 74
= 0 157
imp 1590 74
all 1591
imp 1592 74
imp 1589 1593
ind 162
refl 0
law 1596
mp 1588 370 1597
intro 1598
dne 1599
intro 1600
mp 1594 1595 1601
= 157 157
spec 1582 1 370
refl 157
law 1605
mp 1603 1604 1606
intro 1607
intro 1608
intro 1609
gen 1610
mp 1587 1602 1611
mp 163 1578 1612
intro 1613
nz 1
law 1615
= 293 462
+ 1 6
= 1618 302
= 6 0
imp 1619 1620
+ 1 140
= 1622 13
= 140 5
imp 1623 1624
all 1625
spec 46 157 370
spec 1626 0 1627
spec 1621 5 1628
= 732 1
= 1 1306
refl 462
law 1632
subst 1631 462 5 1310 1633
subst 1630 5 462 1634 370
= 1 732
+ 51 17
+ 1637 5
= 1638 1
+ 1637 1
= 1640 444
spec 832 5 833
spec 1641 1 1642
subst 1639 390 379 442 1643
= 732 13
refl 7
law 1646
subst 1645 6 387 1320 1647
subst 1630 830 379 1644 1648
subst 1636 7 379 1649 1647
subst 378 379 7 1650 480
subst 378 7 462 1635 1651
mp 1617 1629 1652
mp 1579 1616 1653
mp 74 370 1654
intro 1655
gen 1656
mp 151 370 1657
intro 1658
dne 1659
intro 1660
gen 1661
mp 154 1614 1662
intro 1663
spec 1332 1 370
= 743 157
= 1 120
refl 25
law 1668
subst 1667 25 5 370 1669
subst 349 5 25 1670 1431
= 743 1
+ 51 42
= 1 245
+ 42 51
+ 784 51
= 1676 1
+ 1 1637
spec 391 17 393
+ 1 397
+ 5 839
= 1681 8
spec 562 51 563
refl 1680
law 1684
subst 1682 397 1637 1683 1685
+ 784 1
= 1687 447
spec 22 17 406
spec 1688 51 1689
subst 1677 1680 1678 1686 1690
subst 1677 1678 1673 1679 1691
s 42
= 1 1676
+ 42 0
s 1695
+ 784 0
s 1697
= 1698 157
add0 42
law 1700
refl 1696
law 1702
subst 1699 1695 42 1701 1703
addS 42 0
law 1705
subst 1677 1696 1693 1704 1706
refl 1675
law 1708
subst 1694 1675 1693 1707 1709
= 245 157
refl 247
law 1712
subst 1711 25 42 590 1713
subst 1039 1693 1675 1710 1714
subst 1039 1675 1673 1692 1715
subst 1674 247 1673 1716 1713
+ 811 5
= 1718 1
+ 51 120
= 1720 215
refl 444
law 1722
subst 1721 25 42 590 1723
= 812 816
spec 832 17 833
spec 1725 1 1726
subst 1719 444 1673 1724 1727
= 743 13
= 221 1
= 1 839
= 839 1
= 845 157
refl 1307
law 1734
subst 1733 1306 17 1474 1735
addS 17 0
law 1737
subst 1732 1307 140 1736 1738
refl 397
law 1740
subst 1731 397 140 1739 1741
subst 1730 397 1637 1683 1742
refl 141
law 1744
subst 1729 140 1637 1743 1745
subst 1672 1640 1673 1728 1746
subst 1672 1673 247 1717 1747
subst 1666 25 5 1671 1748
mp 142 1665 1749
intro 1750
mp 1334 370 1751
intro 1752
gen 1753
mp 92 370 1754
intro 1755
dne 1756
intro 1757
gen 1758
gen 1759
mp 148 1664 1760
intro 1761
spec 115 1 370
+ 98 5
= 1764 18
= 1254 98
= 817 97
imp 1766 1767
+ 764 17
+ 1769 1
= 1770 8
= 1769 5
imp 1771 1772
all 1773
spec 40 98 370
spec 1774 17 1775
spec 1768 5 1776
+ 817 17
= 1778 1
+ 1 784
+ 118 5
= 1 1781
= 1781 1
+ 727 5
= 1784 1
+ 5 561
spec 32 97 586
+ 17 817
= 1788 25
refl 447
law 1790
subst 1789 98 561 823 1791
+ 727 1
+ 17 113
= 1793 1794
spec 598 97 599
spec 1795 1 1796
subst 1785 447 1786 1792 1797
subst 1785 1786 1780 1787 1798
= 1781 13
refl 131
law 1801
subst 1800 120 784 1064 1802
subst 1783 1687 1780 1799 1803
subst 1782 131 1780 1804 1802
+ 561 5
+ 5 112
+ 1807 17
= 1808 1
+ 1 120
+ 5 118
= 1811 8
refl 1810
law 1813
subst 1812 120 784 1064 1814
+ 1807 1
= 1816 569
spec 22 97 406
spec 1817 5 1818
subst 1809 1810 1780 1815 1819
= 1778 42
refl 1764
law 1822
subst 1821 98 561 823 1823
subst 1779 1806 1780 1820 1824
subst 1779 1780 131 1805 1825
subst 1779 131 18 370 1826
mp 1765 1777 1827
mp 99 1763 1828
intro 1829
mp 117 370 1830
intro 1831
gen 1832
mp 134 370 1833
intro 1834
dne 1835
intro 1836
gen 1837
gen 1838
gen 1839
mp 139 1762 1840
intro 1841
= 890 118
imp 1843 74
all 1844
imp 1845 74
+ 785 112
+ 1847 1
= 1848 885
imp 1849 74
all 1850
imp 1851 74
+ 885 8
= 1853 118
spec 1850 8 370
+ 1847 18
= 1856 561
= 1 764
+ 785 17
= 1 1859
refl 952
law 1861
subst 1860 952 112 370 1862
refl 112
law 1864
subst 1858 112 952 1863 1865
+ 1859 1
= 1856 1867
= 1 817
refl 98
law 1870
subst 1869 98 17 370 1871
subst 1421 17 98 1872 1427
= 1856 1
+ 97 764
+ 5 1875
+ 1 1876
+ 952 98
+ 1859 817
= 1 1879
= 1879 1
+ 5 764
+ 1882 561
+ 17 785
+ 1884 1807
= 1885 1
+ 1 1875
+ 5 1887
spec 32 1875 586
+ 764 561
+ 5 1890
+ 785 1807
+ 17 1892
= 1893 25
= 1892 1
+ 1 885
+ 5 1847
= 1897 8
+ 1 785
= 1012 1899
spec 15 764 370
spec 1900 97 1901
refl 1896
law 1903
subst 1898 885 1875 1902 1904
+ 785 8
+ 5 1012
= 1906 1907
+ 960 8
+ 960 1
+ 5 1910
= 1909 1911
all 1912
spec 34 764 370
spec 1913 1 1914
spec 1908 97 1915
subst 1895 1896 1887 1905 1916
refl 1891
law 1918
subst 1894 1890 1887 1917 1919
+ 1884 1
+ 17 1012
= 1921 1922
spec 598 764 599
spec 1923 561 1924
subst 1886 1891 1888 1920 1925
subst 1886 1888 1877 1889 1926
+ 1882 98
+ 1884 817
= 1929 1921
refl 1928
law 1931
subst 1930 98 561 823 1932
+ 1 817
= 1879 1934
spec 1900 5 1901
refl 1878
law 1937
subst 1935 952 1882 1936 1938
subst 1881 1928 1883 1933 1939
subst 1881 1883 1877 1927 1940
subst 1880 1878 1877 1941 1938
+ 1875 13
+ 112 785
+ 1944 384
= 1945 1
+ 1 1882
+ 97 1947
+ 5 1884
+ 112 1949
= 1950 1
+ 97 1882
+ 1 1952
+ 112 1884
+ 5 1954
= 1955 8
+ 112 25
= 1957 1794
spec 1445 5 1446
spec 1958 764 1959
refl 1953
law 1961
subst 1956 1952 1876 1960 1962
spec 1445 1 1446
spec 570 1882 1964
subst 1951 1953 1877 1963 1965
+ 764 13
+ 97 1967
+ 785 384
+ 112 1969
= 1970 113
= 1969 1
+ 1 952
+ 5 1859
= 1974 8
refl 1973
law 1976
subst 1975 952 1882 1936 1977
spec 1908 5 1915
subst 1972 1973 1947 1978 1979
refl 1968
law 1981
subst 1971 1967 1947 1980 1982
+ 1944 1
+ 112 1012
= 1984 1985
+ 952 1
= 1987 1442
all 1988
spec 23 97 370
spec 1989 764 1990
spec 1986 13 1991
subst 1946 1968 1948 1983 1992
subst 1946 1948 1877 1966 1993
+ 1875 8
+ 1944 18
= 1996 1984
refl 1995
law 1998
subst 1997 8 13 373 1999
= 1856 558
refl 1853
law 2002
subst 2001 885 1875 1902 2003
subst 1874 1995 1943 2000 2004
subst 1874 1943 1877 1994 2005
subst 1874 1877 1878 1942 2006
subst 1868 98 17 1873 2007
subst 1857 952 112 1866 2008
mp 1854 1855 2009
intro 2010
mp 1852 370 2011
intro 2012
gen 2013
mp 101 370 2014
intro 2015
dne 2016
mp 1846 370 2017
intro 2018
gen 2019
mp 116 370 2020
intro 2021
dne 2022
intro 2023
intro 2024
gen 2025
gen 2026
gen 2027
gen 2028
mp 130 1842 2029
intro 2030
= 999 97
imp 2032 74
all 2033
imp 2034 74
= 568 17
spec 2033 8 370
+ 764 18
= 2038 1
= 2038 13
= 1 112
= 1 1769
refl 817
law 2043
subst 2042 817 97 370 2044
refl 97
law 2046
subst 2041 97 817 2045 2047
+ 1 1807
+ 1769 5
= 1 2050
= 2050 1
+ 17 764
+ 2053 5
= 2054 1
+ 5 820
spec 32 112 586
+ 17 952
= 2058 25
+ 1 764
= 999 2060
spec 15 112 370
spec 2061 1 2062
refl 569
law 2064
subst 2059 113 820 2063 2065
+ 2053 1
+ 17 999
= 2067 2068
spec 598 112 599
spec 2069 1 2070
subst 2055 569 2056 2066 2071
subst 2055 2056 2049 2057 2072
= 2050 13
spec 2061 5 2062
refl 1254
law 2076
subst 2074 817 1807 2075 2077
subst 2052 1816 2049 2073 2078
subst 2051 1254 2049 2079 2077
+ 112 13
+ 764 384
= 2082 1
+ 5 1769
= 2084 8
refl 1934
law 2086
subst 2085 817 1807 2075 2087
all 1908
spec 34 112 370
spec 2089 1 2090
spec 1444 5 2091
subst 2083 1934 2049 2088 2092
= 2038 999
refl 568
law 2095
subst 2094 8 13 373 2096
subst 2039 2081 2049 2093 2097
subst 2039 2049 1254 2080 2098
subst 2040 817 97 2048 2099
subst 2039 98 17 1873 2100
mp 2036 2037 2101
intro 2102
mp 2035 370 2103
intro 2104
gen 2105
mp 101 370 2106
intro 2107
dne 2108
mp 1135 370 2109
intro 2110
gen 2111
mp 101 370 2112
intro 2113
dne 2114
intro 2115
intro 2116
gen 2117
gen 2118
gen 2119
mp 111 2031 2120
intro 2121
= 462 1
spec 91 0 370
= 1306 1
subst 2125 5 1 370 1310
mp 2123 2124 2126
intro 2127
intro 2128
gen 2129
gen 2130
mp 96 2122 2131
intro 2132
= 456 157
spec 85 51 370
= 1 6
subst 2136 157 215 476 1606
subst 460 215 157 2137 458
mp 2134 2135 2138
intro 2139
gen 2140
mp 88 2133 2141
intro 2142
spec 80 1 370
spec 3 1 370
mp 3 2144 2145
intro 2146
gen 2147
mp 83 2143 2148
intro 2149
spec 75 0 370
mp 303 2151 466
intro 2152
gen 2153
mp 78 2150 2154
intro 2155
* 17 293
* 17 157
+ 66 2158
= 2157 2159
imp 69 2160
all 2161
* 5 302
* 5 0
+ 56 2164
= 2163 2165
ind 69
* 17 462
= 2168 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2172 2173
* 17 0
= 1 2175
mul0 5
law 2177
refl 2164
law 2179
subst 2176 2164 0 2178 2180
refl 2171
law 2182
subst 2174 0 2164 2181 2183
= 1 2172
add0 56
law 2186
subst 2185 2171 56 2187 2183
subst 2170 2171 2165 2184 2188
= 2168 67
refl 2163
law 2191
subst 2190 302 1 466 2192
subst 2169 56 2165 2189 2193
mp 2166 2167 2194
* 97 377
= 2196 1
* 17 9
* 97 380
= 2199 1
+ 65 17
* 97 18
+ 2202 97
= 2203 1
+ 68 17
* 97 17
+ 2206 526
+ 2207 97
= 2208 1
+ 67 17
+ 66 2210
+ 526 97
+ 2206 2212
+ 2206 1
= 2213 2214
* 97 6
= 1 2216
mulS 17 1
law 2218
refl 2158
law 2220
subst 2217 2158 2210 2219 2221
refl 2211
law 2223
subst 2215 2210 2158 2222 2224
+ 2207 1
+ 526 1
+ 2206 2227
= 2226 2228
* 112 97
+ 2230 5
+ 2231 1
+ 2230 8
= 2232 2233
all 2234
spec 23 66 370
spec 2235 67 2236
spec 2229 17 2237
subst 2209 2211 2159 2225 2238
= 2203 561
refl 2201
law 2241
subst 2240 65 68 370 2242
subst 2204 2205 2159 2239 2243
mulS 17 8
law 2245
subst 2200 2201 2159 2244 2246
= 2196 527
addS 5 1
law 2249
refl 2157
law 2251
subst 2248 293 9 2250 2252
subst 2197 2198 2159 2247 2253
intro 2254
gen 2255
mp 2162 2195 2256
gen 2257
gen 2258
mp 72 2156 2259
intro 2260
* 157 5
= 297 2262
imp 62 2263
all 2264
= 305 48
ind 62
= 2164 1
* 0 5
= 1 2269
spec 49 1 370
refl 48
law 2272
subst 2270 48 0 2271 2273
subst 2268 0 48 2274 617
mp 2266 2267 2275
= 488 1
* 6 17
= 1 2278
spec 59 1 370
spec 58 5 2280
refl 2262
law 2282
subst 2279 2262 487 2281 2283
subst 490 56 61 370 496
subst 2277 487 2262 2284 2285
mulS 5 1
law 2287
subst 486 298 2262 2286 2288
intro 2289
gen 2290
mp 2265 2276 2291
gen 2292
mp 64 2261 2293
intro 2294
* 6 157
+ 297 157
= 2296 2297
imp 58 2298
all 2299
* 157 0
+ 305 0
= 2301 2302
ind 58
* 6 0
= 2305 1
= 0 1
+ 2164 0
= 1 2308
add0 305
law 2310
refl 2302
law 2312
subst 2309 2302 305 2311 2313
= 1 2164
refl 305
law 2316
subst 2315 305 0 617 2317
subst 2307 305 2302 2314 2318
mul0 157
law 2320
subst 2306 0 2302 2319 2321
mp 2303 2304 2322
* 140 6
= 2324 1
+ 55 6
* 140 5
+ 2327 140
= 2328 1
+ 57 6
+ 66 5
+ 2331 140
= 2332 1
+ 57 5
s 2334
+ 2331 17
s 2336
= 2337 1
+ 298 1
s 2339
+ 488 5
s 2341
= 2342 1
+ 298 157
+ 488 6
= 2345 1618
= 1 485
subst 2347 297 298 2288 538
refl 2344
law 2349
subst 2346 298 297 2348 2350
= 1 2345
addS 298 1
law 2353
subst 2352 2344 2340 2354 2350
subst 2343 2344 2297 2351 2355
= 2337 157
+ 2331 1
+ 2173 5
= 2358 2359
+ 2206 5
+ 2361 1
+ 2214 5
= 2362 2363
all 2364
spec 29 56 370
spec 2365 1 2366
spec 2360 5 2367
refl 2335
law 2369
subst 2357 2334 2339 2368 2370
subst 2338 2340 2297 2356 2371
addS 57 5
law 2373
subst 2333 2335 2297 2372 2374
= 2328 1622
refl 2326
law 2377
subst 2376 55 57 370 2378
subst 2329 2330 2297 2375 2379
mulS 6 1
law 2381
subst 2325 2326 2297 2380 2382
intro 2383
gen 2384
mp 2300 2323 2385
gen 2386
mp 60 2295 2387
intro 2388
= 504 1
+ 305 1
+ 2164 5
= 2392 1
= 2392 13
refl 2391
law 2395
subst 2394 305 0 617 2396
subst 2393 2 1 2145 2397
mulS 1 0
law 2399
subst 2390 2391 1 2398 2400
gen 2401
mp 54 2389 2402
intro 2403
* 0 157
= 2405 0
imp 49 2406
all 2407
* 0 0
= 2409 0
ind 49
mul0 0
law 2412
mp 2410 2411 2413
* 0 6
= 2415 1
+ 48 0
+ 2269 0
= 2418 1
add0 48
law 2420
subst 2419 48 0 370 2421
mulS 0 1
law 2423
subst 2416 2417 0 2422 2424
intro 2425
gen 2426
mp 2408 2414 2427
mp 50 2404 2428
intro 2429
= 98 25
= 97 17
imp 2431 2432
= 113 8
= 112 5
imp 2434 2435
all 2436
spec 40 17 370
spec 2437 5 2438
spec 2433 1 2439
= 120 1
= 784 1
spec 14 5 457
subst 2442 13 8 2443 370
subst 2441 42 8 2444 590
mp 36 2440 2445
intro 2446
gen 2447
gen 2448
gen 2449
mp 47 2430 2450
intro 2451
+ 17 157
= 2453 293
imp 2454 37
imp 38 2455
all 2456
= 462 302
imp 2458 89
ind 38
subst 2125 302 1 466 370
subst 1157 462 1 2461 1634
intro 2462
mp 2459 2460 2463
= 247 9
inj 25 8
law 2466
+ 97 6
= 2468 1
subst 2469 293 9 2250 370
= 1 2468
addS 17 1
law 2472
refl 2453
law 2474
subst 2471 2453 247 2473 2475
subst 1039 2453 9 2470 2476
mp 2465 2467 2477
mp 36 370 2478
intro 2479
intro 2480
gen 2481
mp 2457 2464 2482
gen 2483
gen 2484
mp 41 2452 2485
intro 2486
subst 550 404 31 601 607
= 1 549
+ 548 1
+ 97 25
= 2490 2491
= 1254 568
all 2493
spec 23 17 370
spec 2494 5 2495
spec 2492 1 2496
subst 2489 19 20 2497 606
subst 554 19 31 2488 2498
gen 2499
gen 2500
gen 2501
mp 35 2487 2502
intro 2503
+ 120 17
= 1 2505
spec 2494 1 2495
spec 597 5 2507
refl 26
law 2509
subst 2506 26 555 2508 2510
subst 554 555 26 2511 579
subst 550 20 26 2512 2497
gen 2513
gen 2514
gen 2515
mp 30 2504 2516
intro 2517
+ 18 157
+ 17 293
= 2519 2520
imp 21 2521
all 2522
+ 8 0
+ 5 302
= 2524 2525
ind 21
+ 18 0
= 2528 1
= 18 25
= 1 462
refl 302
law 2532
subst 2531 302 1 466 2533
refl 8
law 2535
subst 2530 1 302 2534 2536
add0 8
law 2538
subst 2529 8 2525 2537 2539
mp 2526 2527 2540
+ 548 6
= 2542 1
s 19
s 549
= 2545 1
s 20
s 552
= 2548 1
+ 17 9
+ 97 380
= 2551 98
= 1 377
subst 2553 293 9 2250 478
refl 2550
law 2555
subst 2552 9 293 2554 2556
= 1 2551
addS 17 8
law 2559
subst 2558 2550 2547 2560 2556
subst 2549 2550 2520 2557 2561
= 2545 157
refl 2544
law 2564
subst 2563 19 20 370 2565
subst 2546 2547 2520 2562 2566
addS 18 1
law 2568
subst 2543 2544 2520 2567 2569
intro 2570
gen 2571
mp 2523 2541 2572
gen 2573
gen 2574
mp 24 2518 2575
intro 2576
= 293 1079
imp 14 2578
all 2579
= 302 2
ind 14
+ 0 5
= 1 2583
refl 2
law 2585
subst 2584 2 1 2145 2586
subst 2123 1 2 2587 466
mp 2581 2582 2588
= 1 1082
spec 11 1 370
spec 10 5 2591
subst 2590 1079 411 2592 1088
subst 429 8 13 370 431
subst 382 411 1079 2593 2594
subst 378 9 1079 2595 2250
intro 2596
gen 2597
mp 2580 2589 2598
gen 2599
mp 16 2577 2600
intro 2601
+ 6 157
s 293
= 2603 2604
imp 10 2605
all 2606
+ 157 0
= 2608 461
ind 10
+ 6 0
= 2611 1
subst 1581 1 302 2534 1606
add0 157
law 2614
subst 2612 157 461 2613 2615
mp 2609 2610 2616
+ 140 6
= 2618 1
s 7
s 732
= 2621 1
s 9
s 380
= 2624 157
refl 2623
law 2626
subst 2625 9 293 2554 2627
= 2621 157
refl 2620
law 2630
subst 2629 7 9 370 2631
subst 2622 2623 2604 2628 2632
addS 6 1
law 2634
subst 2619 2620 2604 2633 2635
intro 2636
gen 2637
mp 2607 2617 2638
gen 2639
mp 12 2602 2640
intro 2641
+ 0 157
= 2643 157
imp 3 2644
all 2645
+ 0 0
= 2647 0
ind 3
add0 0
law 2650
mp 2648 2649 2651
+ 0 6
= 2653 1
s 2
s 2583
= 2656 157
refl 2655
law 2658
subst 2657 2 1 370 2659
addS 0 1
law 2661
subst 2654 2655 157 2660 2662
intro 2663
gen 2664
mp 2646 2652 2665
mp 4 2642 2666"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1 bodyOk))
theorem exportedNegative :
    (((((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3))))))))))))))))))))) :=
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
