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
imp 247 38
= 0 31
imp 249 89
= 146 23
imp 251 38
all 252
imp 253 38
* 23 1
+ 255 0
= 256 58
imp 257 38
all 258
imp 259 38
imp 260 38
imp 127 261
imp 262 38
imp 254 263
imp 264 38
imp 250 265
imp 266 38
imp 177 89
imp 267 268
all 269
all 270
all 271
= 58 31
= 23 198
imp 273 274
= 146 198
imp 276 38
all 277
imp 278 38
= 173 198
imp 280 38
all 281
imp 282 38
* 198 1
+ 284 58
v n5
= 285 286
imp 287 38
all 288
imp 289 38
imp 290 38
imp 283 291
imp 292 38
imp 279 293
imp 294 38
imp 275 295
imp 296 38
+ 286 198
= 0 298
imp 273 299
= 152 198
imp 301 38
all 302
imp 303 38
+ 284 23
v n6
+ 306 286
= 305 307
imp 308 38
all 309
imp 310 38
imp 311 38
imp 304 312
imp 313 38
imp 279 314
imp 315 38
imp 300 316
imp 317 38
+ 286 23
= 1 319
imp 273 320
= 123 198
imp 322 38
all 323
imp 324 38
+ 284 0
+ 306 58
= 326 327
imp 328 38
all 329
imp 330 38
imp 331 38
imp 325 332
imp 333 38
imp 279 334
imp 335 38
imp 321 336
imp 337 38
imp 338 117
imp 318 339
imp 297 340
all 341
all 342
all 343
all 344
all 345
all 346
= 23 31
= 0 58
imp 348 349
= 146 58
imp 351 38
all 352
imp 353 38
= 152 58
imp 355 38
all 356
imp 357 38
* 58 1
+ 359 23
= 360 198
imp 361 38
all 362
imp 363 38
imp 364 38
imp 358 365
imp 366 38
imp 354 367
imp 368 38
imp 350 369
imp 370 38
imp 348 91
+ 359 0
= 373 23
imp 374 38
all 375
imp 376 38
imp 377 38
imp 191 378
imp 379 38
imp 354 380
imp 381 38
imp 372 382
imp 383 38
imp 384 91
imp 371 385
all 386
all 387
all 388
all 389
= 173 306
imp 391 38
all 392
imp 393 38
s 286
+ 395 1
= 396 306
imp 397 38
all 398
imp 399 38
+ 198 58
= 401 286
= 196 23
= 286 31
+ 23 198
= 1 405
imp 404 406
= 146 306
imp 408 38
all 409
imp 410 38
= 123 306
imp 412 38
all 413
imp 414 38
* 306 1
+ 416 0
+ 58 286
= 417 418
imp 419 38
all 420
imp 421 38
imp 422 38
imp 415 423
imp 424 38
imp 411 425
imp 426 38
imp 407 427
imp 428 38
imp 429 91
imp 403 430
imp 402 431
imp 400 432
imp 394 433
all 434
all 435
all 436
all 437
all 438
all 439
= 306 31
+ 286 58
= 23 442
imp 441 443
v n7
= 146 445
imp 446 38
all 447
imp 448 38
= 173 445
imp 450 38
all 451
imp 452 38
* 445 1
+ 454 58
+ 306 198
= 455 456
imp 457 38
all 458
imp 459 38
imp 460 38
imp 453 461
imp 462 38
imp 449 463
imp 464 38
imp 444 465
imp 466 38
= 0 405
imp 441 468
= 152 445
imp 470 38
all 471
imp 472 38
+ 454 23
= 474 418
imp 475 38
all 476
imp 477 38
imp 478 38
imp 473 479
imp 480 38
imp 449 481
imp 482 38
imp 469 483
imp 484 38
+ 286 401
= 1 486
imp 441 487
= 123 445
imp 489 38
all 490
imp 491 38
+ 454 0
+ 306 298
= 493 494
imp 495 38
all 496
imp 497 38
imp 498 38
imp 492 499
imp 500 38
imp 449 501
imp 502 38
imp 488 503
imp 504 38
imp 505 117
imp 485 506
imp 467 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
= 3 23
imp 63 516
all 517
all 518
all 519
* 23 0
= 1 521
imp 348 522
* 58 23
= 373 524
imp 525 38
all 526
imp 527 38
imp 528 38
imp 191 529
imp 530 38
imp 354 531
imp 532 38
imp 523 533
imp 534 38
imp 535 70
all 536
all 537
all 538
= 198 31
= 23 58
imp 540 541
= 146 286
imp 543 38
all 544
imp 545 38
= 173 286
imp 547 38
all 548
imp 549 38
* 286 1
+ 551 58
= 552 198
imp 553 38
all 554
imp 555 38
imp 556 38
imp 550 557
imp 558 38
imp 546 559
imp 560 38
imp 542 561
imp 562 38
= 24 198
= 1 196
imp 540 565
= 123 286
imp 567 38
all 568
imp 569 38
+ 551 0
+ 198 23
= 571 572
imp 573 38
all 574
imp 575 38
imp 576 38
imp 570 577
imp 578 38
imp 546 579
imp 580 38
imp 566 581
imp 582 38
imp 583 70
imp 564 584
imp 563 585
all 586
all 587
all 588
all 589
all 590
imp 591 38
imp 539 592
imp 593 38
imp 594 38
imp 520 595
imp 596 38
imp 597 38
imp 515 598
imp 599 38
imp 600 38
imp 440 601
imp 602 38
imp 603 38
imp 390 604
imp 605 38
imp 606 38
imp 347 607
imp 608 38
imp 609 38
imp 272 610
imp 611 38
imp 612 38
imp 248 613
imp 614 38"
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
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
= 7 17
imp 212 80
all 213
imp 214 80
imp 196 215
all 216
all 217
imp 182 80
imp 219 200
all 220
all 221
imp 169 104
all 223
all 224
+ 51 1
= 226 5
imp 227 80
all 228
imp 229 80
imp 230 193
all 231
s 123
+ 233 1
v n5
s 235
= 234 236
imp 237 80
all 238
imp 239 80
* 233 5
+ 241 108
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 200
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 108
+ 256 1
= 257 235
imp 258 80
all 259
imp 260 80
* 123 108
+ 262 17
= 263 235
imp 264 80
imp 261 265
imp 266 80
= 7 235
imp 268 80
all 269
imp 270 80
* 123 5
+ 272 1
= 273 235
imp 274 80
imp 271 275
imp 276 80
= 108 5
= 17 1
imp 279 80
imp 278 280
imp 281 80
imp 277 282
imp 267 283
all 284
all 285
all 286
all 287
all 288
all 289
= 17 0
= 5 108
imp 291 292
= 226 108
imp 294 80
all 295
imp 296 80
= 165 108
imp 298 80
all 299
imp 300 80
* 108 1
+ 302 17
= 303 123
imp 304 80
all 305
imp 306 80
imp 307 80
imp 301 308
imp 309 80
imp 297 310
imp 311 80
imp 293 312
imp 313 80
= 1 108
imp 291 315
= 7 108
imp 317 80
all 318
imp 319 80
+ 302 5
= 321 123
imp 322 80
all 323
imp 324 80
imp 325 80
imp 320 326
imp 327 80
imp 297 328
imp 329 80
imp 316 330
imp 331 80
imp 332 100
imp 314 333
all 334
all 335
all 336
all 337
+ 66 1
= 339 108
imp 340 80
imp 320 341
imp 342 80
imp 343 332
all 344
all 345
all 346
all 347
= 25 66
imp 349 80
all 350
imp 351 80
imp 230 352
all 353
all 354
= 67 5
imp 356 80
all 357
imp 358 80
imp 188 104
imp 359 360
all 361
all 362
= 8 0
imp 364 80
all 365
imp 366 80
imp 367 187
all 368
= 302 17
imp 370 80
all 371
imp 372 80
= 302 18
imp 374 80
all 375
imp 376 80
= 302 5
imp 378 80
all 379
imp 380 80
imp 377 381
imp 373 382
all 383
all 384
all 385
imp 377 373
imp 381 387
all 388
all 389
all 390
+ 17 144
+ 0 302
= 392 393
imp 394 80
all 395
imp 396 80
imp 397 80
all 398
imp 399 80
imp 400 359
all 401
all 402
+ 17 123
* 235 5
+ 404 405
+ 17 108
* 235 1
+ 407 408
= 406 409
imp 410 80
all 411
imp 412 80
imp 413 80
all 414
imp 415 80
+ 123 405
+ 108 408
= 417 418
imp 419 80
all 420
imp 421 80
imp 422 80
all 423
imp 424 80
imp 416 425
all 426
all 427
all 428
all 429
+ 108 272
* 123 1
+ 17 432
= 431 433
imp 434 80
all 435
imp 436 80
imp 437 80
all 438
imp 439 80
+ 17 272
+ 108 432
= 441 442
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 440 449
all 450
all 451
all 452
imp 425 416
all 454
all 455
all 456
all 457
imp 359 400
all 459
all 460
+ 108 17
+ 462 432
= 431 463
imp 464 80
all 465
imp 466 80
imp 467 80
all 468
imp 469 80
imp 470 381
imp 381 470
imp 472 80
imp 471 473
imp 474 80
all 475
all 476
all 477
+ 407 1
= 479 5
imp 480 80
all 481
imp 482 80
imp 182 483
imp 440 484
all 485
all 486
all 487
+ 5 108
= 165 489
imp 490 80
all 491
imp 492 80
imp 493 104
imp 440 494
all 495
all 496
all 497
imp 320 100
imp 301 499
imp 440 500
all 501
all 502
all 503
+ 108 405
+ 17 408
= 505 506
imp 507 80
all 508
imp 509 80
imp 510 80
all 511
imp 512 80
= 417 506
imp 514 80
all 515
imp 516 80
imp 517 80
all 518
imp 519 80
imp 513 520
imp 425 521
all 522
all 523
all 524
all 525
= 226 6
imp 527 80
all 528
imp 529 80
all 530
= 7 256
imp 532 80
all 533
imp 534 80
* 256 1
+ 536 5
= 537 17
imp 538 80
all 539
imp 540 80
imp 541 80
imp 535 542
imp 543 80
imp 544 80
all 545
imp 546 80
all 547
all 548
imp 343 80
all 550
imp 551 80
imp 552 80
all 553
imp 554 80
imp 230 555
all 556
all 557
= 5 0
imp 291 559
= 7 123
imp 561 80
all 562
imp 563 80
* 108 17
+ 565 1
= 566 123
imp 567 80
imp 564 568
imp 569 80
imp 570 80
all 571
imp 572 80
imp 297 573
imp 574 80
imp 560 575
imp 576 80
imp 343 577
all 578
all 579
all 580
all 581
imp 559 187
= 226 17
imp 584 80
all 585
imp 586 80
imp 587 552
imp 588 80
imp 583 589
imp 590 80
imp 591 80
all 592
imp 593 80
all 594
all 595
imp 332 343
imp 577 597
imp 297 598
all 599
all 600
all 601
all 602
imp 332 340
imp 577 604
all 605
all 606
all 607
all 608
= 1 17
imp 559 610
+ 67 5
= 612 108
imp 613 80
all 614
imp 615 80
imp 616 80
imp 215 617
imp 618 80
imp 587 619
imp 620 80
imp 611 621
imp 622 80
+ 123 302
= 392 624
imp 625 80
all 626
imp 627 80
imp 628 80
all 629
imp 630 80
imp 623 631
all 632
all 633
all 634
+ 17 302
= 392 636
imp 637 80
all 638
imp 639 80
imp 640 80
all 641
imp 642 80
all 643
all 644
* 0 5
+ 108 646
+ 17 48
= 647 648
imp 649 80
all 650
imp 651 80
imp 652 80
all 653
imp 654 80
imp 655 100
imp 100 655
imp 657 80
imp 656 658
imp 659 80
all 660
all 661
= 123 0
imp 663 292
= 226 235
imp 665 80
all 666
imp 667 80
= 165 235
imp 669 80
all 670
imp 671 80
+ 408 17
= 673 123
imp 674 80
all 675
imp 676 80
imp 677 80
imp 672 678
imp 679 80
imp 668 680
imp 681 80
imp 664 682
imp 683 80
imp 663 610
+ 408 5
= 686 108
imp 687 80
all 688
imp 689 80
imp 690 80
imp 271 691
imp 692 80
imp 668 693
imp 694 80
imp 685 695
imp 696 80
v n6
* 698 5
+ 235 699
* 698 1
+ 123 701
= 700 702
imp 703 80
all 704
imp 705 80
imp 706 80
all 707
imp 708 80
imp 709 100
imp 100 709
imp 711 80
imp 710 712
imp 713 80
imp 697 714
imp 684 715
all 716
all 717
all 718
all 719
all 720
s 131
+ 722 1
= 723 18
imp 724 80
all 725
imp 726 80
= 257 17
imp 728 80
all 729
imp 730 80
imp 727 731
all 732
all 733
all 734
+ 129 405
+ 462 408
= 736 737
imp 738 80
all 739
imp 740 80
imp 741 80
all 742
imp 743 80
imp 425 744
all 745
all 746
all 747
all 748
imp 623 80
all 750
imp 751 80
all 752
all 753
= 612 0
imp 755 80
all 756
imp 757 80
imp 758 80
imp 215 759
imp 760 80
imp 587 761
imp 762 80
imp 583 763
imp 764 80
imp 765 187
all 766
all 767
= 67 108
imp 769 80
all 770
imp 771 80
imp 187 772
imp 772 187
imp 774 80
imp 773 775
imp 776 80
imp 623 777
all 778
all 779
all 780
imp 215 80
imp 782 104
all 783
all 784
s 6
+ 786 1
= 787 164
imp 788 80
all 789
imp 790 80
imp 215 791
all 792
all 793
imp 791 215
all 795
all 796
= 257 5
imp 798 80
all 799
imp 800 80
imp 182 801
imp 731 802
all 803
all 804
all 805
= 9 17
imp 807 320
all 808
all 809
all 810
= 722 123
s 25
= 813 123
= 234 108
imp 815 80
all 816
imp 817 80
imp 818 215
imp 814 819
imp 812 820
all 821
all 822
all 823
all 824
all 825
imp 731 610
imp 623 827
all 828
all 829
all 830
= 108 0
= 17 123
imp 832 833
= 226 123
imp 835 80
all 836
imp 837 80
= 257 123
imp 839 80
all 840
imp 841 80
+ 432 108
= 843 235
imp 844 80
all 845
imp 846 80
imp 847 80
imp 842 848
imp 849 80
imp 838 850
imp 851 80
imp 834 852
imp 853 80
+ 235 123
= 5 855
imp 832 856
= 165 123
imp 858 80
all 859
imp 860 80
+ 432 17
+ 698 235
= 862 863
imp 864 80
all 865
imp 866 80
imp 867 80
imp 861 868
imp 869 80
imp 838 870
imp 871 80
imp 857 872
imp 873 80
+ 235 17
= 1 875
imp 832 876
+ 432 5
+ 698 108
= 878 879
imp 880 80
all 881
imp 882 80
imp 883 80
imp 564 884
imp 885 80
imp 838 886
imp 887 80
imp 877 888
imp 889 80
imp 890 100
imp 874 891
imp 854 892
all 893
all 894
all 895
all 896
all 897
all 898
= 1 5
imp 291 900
= 321 17
imp 902 80
all 903
imp 904 80
imp 905 80
imp 320 906
imp 907 80
imp 297 908
imp 909 80
imp 901 910
imp 911 80
imp 912 900
imp 314 913
all 914
all 915
all 916
all 917
= 257 698
imp 919 80
all 920
imp 921 80
+ 236 1
= 923 698
imp 924 80
all 925
imp 926 80
+ 123 108
= 928 235
= 131 17
= 235 0
= 1 404
imp 931 932
= 226 698
imp 934 80
all 935
imp 936 80
= 7 698
imp 938 80
all 939
imp 940 80
+ 701 5
+ 108 235
= 942 943
imp 944 80
all 945
imp 946 80
imp 947 80
imp 941 948
imp 949 80
imp 937 950
imp 951 80
imp 933 952
imp 953 80
imp 954 900
imp 930 955
imp 929 956
imp 927 957
imp 922 958
all 959
all 960
all 961
all 962
all 963
all 964
= 698 0
+ 235 108
= 17 967
imp 966 968
v n7
= 226 970
imp 971 80
all 972
imp 973 80
= 257 970
imp 975 80
all 976
imp 977 80
* 970 1
+ 979 108
+ 698 123
= 980 981
imp 982 80
all 983
imp 984 80
imp 985 80
imp 978 986
imp 987 80
imp 974 988
imp 989 80
imp 969 990
imp 991 80
= 5 404
imp 966 993
= 165 970
imp 995 80
all 996
imp 997 80
+ 979 17
= 999 943
imp 1000 80
all 1001
imp 1002 80
imp 1003 80
imp 998 1004
imp 1005 80
imp 974 1006
imp 1007 80
imp 994 1008
imp 1009 80
+ 235 928
= 1 1011
imp 966 1012
= 7 970
imp 1014 80
all 1015
imp 1016 80
+ 979 5
+ 698 855
= 1018 1019
imp 1020 80
all 1021
imp 1022 80
imp 1023 80
imp 1017 1024
imp 1025 80
imp 974 1026
imp 1027 80
imp 1013 1028
imp 1029 80
imp 1030 100
imp 1010 1031
imp 992 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
= 13 17
imp 197 1041
all 1042
all 1043
all 1044
= 1 66
imp 291 1046
= 321 565
imp 1048 80
all 1049
imp 1050 80
imp 1051 80
imp 320 1052
imp 1053 80
imp 297 1054
imp 1055 80
imp 1047 1056
imp 1057 80
imp 1058 187
all 1059
all 1060
all 1061
= 17 108
imp 663 1063
+ 408 108
= 1065 123
imp 1066 80
all 1067
imp 1068 80
imp 1069 80
imp 261 1070
imp 1071 80
imp 668 1072
imp 1073 80
imp 1064 1074
imp 1075 80
= 18 123
= 1 131
imp 663 1078
= 686 129
imp 1080 80
all 1081
imp 1082 80
imp 1083 80
imp 271 1084
imp 1085 80
imp 668 1086
imp 1087 80
imp 1079 1088
imp 1089 80
imp 1090 187
imp 1077 1091
imp 1076 1092
all 1093
all 1094
all 1095
all 1096
all 1097
imp 1098 80
imp 1062 1099
imp 1100 80
imp 1101 80
imp 1045 1102
imp 1103 80
imp 1104 80
imp 1040 1105
imp 1106 80
imp 1107 80
imp 965 1108
imp 1109 80
imp 1110 80
imp 918 1111
imp 1112 80
imp 1113 80
imp 899 1114
imp 1115 80
imp 1116 80
imp 831 1117
imp 1118 80
+ 5 189
= 1120 9
all 1121
all 1122
* 5 189
+ 56 5
= 1124 1125
all 1126
all 1127
+ 1 0
= 1129 1
all 1130
* 1 0
= 1132 0
all 1133
imp 1134 80
imp 1131 1135
imp 1136 80
imp 1137 80
imp 24 1138
imp 1139 80
imp 1140 80
imp 64 1141
imp 1142 80
imp 1143 80
imp 1128 1144
imp 1145 80
imp 1146 80
imp 1123 1147
imp 1148 80
imp 1149 80
imp 16 1150
imp 1151 80
= 25 108
imp 1153 80
all 1154
imp 1155 80
imp 1156 197
imp 113 187
imp 1158 80
imp 1157 1159
imp 1160 80
imp 1161 1157
all 1162
all 1163
all 1164
imp 1161 1158
all 1166
all 1167
all 1168
imp 1169 80
imp 1165 1170
imp 1171 80
imp 1172 80
imp 1152 1173
imp 1174 80
imp 113 610
imp 1156 900
imp 1177 80
imp 1176 1178
imp 1179 80
imp 1180 1176
all 1181
all 1182
all 1183
imp 1180 1177
all 1185
all 1186
all 1187
imp 1188 80
imp 1184 1189
imp 1190 80
imp 1191 80
imp 1175 1192
imp 1193 80
imp 826 80
imp 811 1195
imp 1196 80
imp 1197 80
imp 806 1198
imp 1199 80
imp 1200 80
imp 207 1201
imp 1202 80
imp 1203 80
imp 225 1204
imp 1205 80
imp 1206 80
imp 172 1207
imp 1208 80
imp 1209 80
imp 531 1210
imp 1211 80
imp 1212 80
imp 797 1213
imp 1214 80
imp 1215 80
imp 794 1216
imp 1217 80
imp 1218 80
imp 785 1219
imp 1220 80
imp 1221 80
imp 211 1222
imp 1223 80
imp 1224 80
imp 1194 1225
imp 1226 80
hyp
= 25 42
spec 15 5 1228
spec 1229 1 1230
gen 1231
gen 1232
mp 16 1228 1233
+ 17 6
= 1235 1
+ 51 13
s 18
= 1 1238
= 1238 1
+ 13 51
+ 5 17
+ 1242 51
= 1243 1
+ 51 5
+ 1 1245
+ 5 226
+ 51 8
= 1247 1248
spec 34 1 1228
spec 33 51 1250
spec 1249 5 1251
+ 5 51
+ 1 1253
+ 17 51
+ 5 1255
= 1256 8
spec 1229 51 1230
refl 1254
law 1259
subst 1257 1253 1245 1258 1260
+ 1242 1
= 1262 31
spec 23 1 1228
spec 22 5 1264
spec 1263 51 1265
subst 1244 1254 1246 1261 1266
subst 1244 1246 1237 1252 1267
s 13
= 1 1243
+ 13 0
s 1271
+ 1242 0
s 1273
= 1274 189
add0 13
law 1276
refl 1272
law 1278
subst 1275 1271 13 1277 1279
addS 13 0
law 1281
subst 1244 1272 1269 1280 1282
refl 1241
law 1284
subst 1270 1241 1269 1283 1285
= 1238 189
refl 9
law 1288
subst 1287 8 13 1231 1289
subst 1240 1269 1241 1286 1290
subst 1240 1241 1237 1268 1291
subst 1239 9 1237 1292 1289
+ 17 1245
= 1294 1
+ 51 18
= 1296 226
refl 1248
law 1298
subst 1297 8 13 1231 1299
+ 17 226
+ 51 25
= 1301 1302
+ 108 8
+ 5 109
= 1304 1305
all 1306
spec 34 5 1228
spec 1307 51 1308
spec 1303 1 1309
subst 1295 1248 1237 1300 1310
= 1235 25
= 6 1
+ 1 51
spec 15 1 1228
spec 14 51 1315
= 1 1253
= 1253 1
s 1129
+ 5 0
s 1320
= 1321 189
add0 1
law 1323
refl 1319
law 1325
subst 1322 1129 1 1324 1326
addS 1 0
law 1328
subst 1318 1319 189 1327 1329
refl 1314
law 1331
subst 1317 1314 189 1330 1332
subst 1313 1314 226 1316 1333
refl 1120
law 1335
subst 1312 189 226 1334 1336
subst 1236 1247 1237 1311 1337
subst 1236 1237 9 1293 1338
gen 1339
gen 1340
mp 1123 1228 1341
* 17 6
= 1343 1
+ 61 5
+ 66 17
= 1 1346
= 1346 42
* 1 17
= 67 1349
spec 63 5 1228
spec 1350 1 1351
refl 1125
law 1353
subst 1348 56 61 1352 1354
subst 1347 1125 1345 1355 1354
* 5 226
* 17 1245
= 1358 1
+ 5 61
spec 1229 61 1230
* 5 51
+ 1362 56
* 17 51
+ 1364 66
= 1365 1
+ 5 56
+ 17 66
= 1368 25
refl 1367
law 1370
subst 1369 56 61 1352 1371
+ 1 66
= 1365 1373
spec 53 5 1228
refl 1363
law 1376
subst 1374 1362 5 1375 1377
subst 1366 1367 1360 1372 1378
* 17 226
+ 1364 67
= 1380 1381
* 108 8
+ 144 302
= 1383 1384
all 1385
spec 71 5 1228
spec 1386 51 1387
spec 1382 1 1388
subst 1359 1363 1360 1379 1389
subst 1359 1360 1345 1361 1390
= 1343 67
refl 1124
law 1393
subst 1392 189 226 1334 1394
subst 1344 1357 1345 1391 1395
subst 1344 1345 1125 1356 1396
gen 1397
gen 1398
mp 1128 1228 1399
gen 1352
gen 1401
mp 64 1228 1402
+ 462 5
= 1404 1
+ 1 1242
+ 108 18
= 1 1407
= 1407 1
+ 17 13
+ 108 1242
= 1411 1
+ 1 18
+ 5 462
= 1414 8
+ 1 108
= 109 1416
spec 15 17 1228
spec 1417 5 1418
refl 1413
law 1420
subst 1415 18 1242 1419 1421
+ 123 8
+ 5 124
= 1423 1424
all 1425
spec 34 17 1228
spec 1426 1 1427
spec 1306 5 1428
subst 1412 1413 1406 1422 1429
= 1407 109
refl 20
law 1432
subst 1431 8 13 1231 1433
subst 1409 1410 1406 1430 1434
subst 1408 20 1406 1435 1433
+ 407 5
= 1437 1
+ 5 42
spec 1307 1 1308
spec 32 17 1440
+ 17 131
= 1442 25
spec 1417 1 1418
refl 31
law 1445
subst 1443 25 42 1444 1446
+ 17 109
= 479 1448
= 155 1304
all 1450
spec 23 5 1228
spec 1451 17 1452
spec 1449 1 1453
subst 1438 31 1439 1447 1454
subst 1438 1439 1406 1441 1455
= 1404 13
refl 19
law 1458
subst 1457 18 1242 1419 1459
subst 1405 1262 1406 1456 1460
subst 1405 1406 20 1436 1461
gen 1462
gen 1463
gen 1464
mp 24 1228 1465
gen 1324
mp 1131 1228 1467
mul0 1
law 1469
gen 1470
mp 1134 1468 1471
intro 1472
mp 1137 1466 1473
intro 1474
mp 1140 1403 1475
intro 1476
mp 1143 1400 1477
intro 1478
mp 1146 1342 1479
intro 1480
mp 1149 1234 1481
intro 1482
mp 1152 1228 1483
mp 1157 1228 1228
intro 1485
intro 1486
mp 1160 1228 1487
intro 1488
dne 1489
mp 1156 1490 1228
intro 1491
intro 1492
gen 1493
gen 1494
gen 1495
mp 1165 1228 1496
mp 1158 1228 1228
intro 1498
intro 1499
mp 1160 1228 1500
intro 1501
dne 1502
mp 113 1503 1228
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
mp 1169 1497 1509
intro 1510
mp 1172 1484 1511
intro 1512
mp 1175 1228 1513
mp 1176 1228 1228
intro 1515
intro 1516
mp 1179 1228 1517
intro 1518
dne 1519
mp 113 1520 1228
intro 1521
intro 1522
gen 1523
gen 1524
gen 1525
mp 1184 1228 1526
mp 1177 1228 1228
intro 1528
intro 1529
mp 1179 1228 1530
intro 1531
dne 1532
mp 1156 1533 1228
intro 1534
intro 1535
gen 1536
gen 1537
gen 1538
mp 1188 1527 1539
intro 1540
mp 1191 1514 1541
intro 1542
mp 1194 1228 1543
mp 211 1228 1228
mp 785 1228 1228
mp 794 1228 1228
mp 797 1228 1228
mp 531 1228 1228
mp 172 1228 1228
mp 225 1228 1228
mp 207 1228 1228
mp 806 1228 1228
mp 811 1228 1228
mp 826 1554 1228
intro 1555
mp 1197 1553 1556
intro 1557
mp 1200 1552 1558
intro 1559
mp 1203 1551 1560
intro 1561
mp 1206 1550 1562
intro 1563
mp 1209 1549 1564
intro 1565
mp 1212 1548 1566
intro 1567
mp 1215 1547 1568
intro 1569
mp 1218 1546 1570
intro 1571
mp 1221 1545 1572
intro 1573
mp 1224 1544 1574
intro 1575
mp 1227 1228 1576
mp 831 1228 1228
mp 899 1228 1228
mp 918 1228 1228
mp 965 1228 1228
mp 1040 1228 1228
mp 1045 1228 1228
mp 1062 1228 1228
mp 1098 1584 1228
intro 1585
mp 1101 1583 1586
intro 1587
mp 1104 1582 1588
intro 1589
mp 1107 1581 1590
intro 1591
mp 1110 1580 1592
intro 1593
mp 1113 1579 1594
intro 1595
mp 1116 1578 1596
intro 1597
mp 1119 1577 1598
intro 1599
intro 1600
= 408 235
imp 1602 80
all 1603
imp 1604 80
= 1 235
imp 931 1606
= 942 698
imp 1608 80
all 1609
imp 1610 80
imp 1611 80
imp 941 1612
imp 1613 80
imp 937 1614
imp 1615 80
imp 1607 1616
imp 1617 80
imp 1618 80
all 1619
= 1 698
imp 559 1621
= 612 970
imp 1623 80
all 1624
imp 1625 80
imp 1626 80
imp 215 1627
imp 1628 80
imp 587 1629
imp 1630 80
imp 1622 1631
imp 1632 80
imp 1633 80
all 1634
imp 1635 80
spec 753 123 1228
spec 1636 123 1637
* 970 5
+ 981 1639
+ 970 979
= 1640 1641
imp 1642 80
all 1643
imp 1644 80
imp 1645 80
all 1646
imp 1647 80
imp 1648 100
imp 100 1648
imp 1650 80
imp 1649 1651
= 5 129
imp 931 1653
= 165 698
imp 1655 80
all 1656
imp 1657 80
+ 701 17
= 1659 967
imp 1660 80
all 1661
imp 1662 80
imp 1663 80
imp 1658 1664
imp 1665 80
imp 937 1666
imp 1667 80
imp 1654 1668
imp 1669 80
imp 966 1621
= 1018 970
imp 1672 80
all 1673
imp 1674 80
imp 1675 80
imp 1017 1676
imp 1677 80
imp 974 1678
imp 1679 80
imp 1671 1680
imp 1681 80
+ 970 235
v n8
* 1684 5
+ 1683 1685
* 1684 1
+ 1684 1687
= 1686 1688
imp 1689 80
all 1690
imp 1691 80
imp 1692 80
all 1693
imp 1694 80
imp 1695 279
imp 279 1695
imp 1697 80
imp 1696 1698
imp 1699 80
imp 1682 1700
imp 992 1701
= 970 0
= 5 981
imp 1703 1704
= 226 1684
imp 1706 80
all 1707
imp 1708 80
= 165 1684
imp 1710 80
all 1711
imp 1712 80
+ 1687 17
= 1714 1683
imp 1715 80
all 1716
imp 1717 80
imp 1718 80
imp 1713 1719
imp 1720 80
imp 1709 1721
imp 1722 80
imp 1705 1723
imp 1724 80
= 1 970
imp 1703 1726
= 7 1684
imp 1728 80
all 1729
imp 1730 80
+ 1687 5
= 1732 1684
imp 1733 80
all 1734
imp 1735 80
imp 1736 80
imp 1731 1737
imp 1738 80
imp 1709 1739
imp 1740 80
imp 1727 1741
imp 1742 80
+ 1684 698
v n9
* 1745 5
+ 1744 1746
* 1745 1
+ 1745 1748
= 1747 1749
imp 1750 80
all 1751
imp 1752 80
imp 1753 80
all 1754
imp 1755 80
imp 1756 100
imp 100 1756
imp 1758 80
imp 1757 1759
imp 1760 80
imp 1743 1761
imp 1725 1762
all 1763
= 1684 0
= 5 1683
imp 1765 1766
= 226 1745
imp 1768 80
all 1769
imp 1770 80
= 165 1745
imp 1772 80
all 1773
imp 1774 80
+ 1748 17
= 1776 1744
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
imp 1775 1781
imp 1782 80
imp 1771 1783
imp 1784 80
imp 1767 1785
imp 1786 80
imp 1765 610
= 7 1745
imp 1789 80
all 1790
imp 1791 80
+ 1748 5
= 1793 108
imp 1794 80
all 1795
imp 1796 80
imp 1797 80
imp 1792 1798
imp 1799 80
imp 1771 1800
imp 1801 80
imp 1788 1802
imp 1803 80
+ 1745 970
v n10
* 1806 5
+ 1805 1807
* 1806 1
+ 123 1809
= 1808 1810
imp 1811 80
all 1812
imp 1813 80
imp 1814 80
all 1815
imp 1816 80
imp 1817 100
imp 100 1817
imp 1819 80
imp 1818 1820
imp 1821 80
imp 1804 1822
imp 1787 1823
all 1824
all 1825
= 1745 0
imp 1827 292
= 226 1806
imp 1829 80
all 1830
imp 1831 80
= 165 1806
imp 1833 80
all 1834
imp 1835 80
+ 1809 17
= 1837 123
imp 1838 80
all 1839
imp 1840 80
imp 1841 80
imp 1836 1842
imp 1843 80
imp 1832 1844
imp 1845 80
imp 1828 1846
imp 1847 80
imp 1827 610
= 7 1806
imp 1850 80
all 1851
imp 1852 80
+ 1809 5
= 1854 108
imp 1855 80
all 1856
imp 1857 80
imp 1858 80
imp 1853 1859
imp 1860 80
imp 1832 1861
imp 1862 80
imp 1849 1863
imp 1864 80
v n11
* 1866 5
+ 235 1867
* 1866 1
+ 123 1869
= 1868 1870
imp 1871 80
all 1872
imp 1873 80
imp 1874 80
all 1875
imp 1876 80
imp 1877 100
imp 100 1877
imp 1879 80
imp 1878 1880
imp 1881 80
imp 1865 1882
imp 1848 1883
all 1884
all 1885
all 1886
spec 720 235 1228
spec 1887 129 1888
spec 1826 235 1889
spec 1764 5 1890
spec 1702 1 1891
mp 1670 1892 1228
mp 1618 1893 1228
mp 1649 1228 1228
intro 1895
intro 1896
mp 1652 1894 1897
intro 1898
dne 1899
+ 17 1687
= 1686 1901
imp 1902 80
all 1903
imp 1904 80
imp 1905 80
all 1906
imp 1907 80
+ 17 1685
+ 863 1687
= 1909 1910
imp 1911 80
all 1912
imp 1913 80
imp 1914 80
all 1915
imp 1916 80
refl 129
law 1918
+ 698 1639
+ 235 979
= 1920 1921
imp 1922 80
all 1923
imp 1924 80
imp 1925 80
all 1926
imp 1927 80
+ 970 1685
+ 698 1687
= 1929 1930
imp 1931 80
all 1932
imp 1933 80
imp 1934 80
all 1935
imp 1936 80
+ 970 17
+ 1938 1685
+ 698 17
+ 1940 1687
= 1939 1941
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
all 1946
imp 1947 80
imp 1937 1948
+ 1684 1746
+ 108 1748
= 1950 1951
imp 1952 80
all 1953
imp 1954 80
imp 1955 80
all 1956
imp 1957 80
+ 1684 17
+ 1959 1746
+ 462 1748
= 1960 1961
imp 1962 80
all 1963
imp 1964 80
imp 1965 80
all 1966
imp 1967 80
imp 1958 1968
all 1969
+ 123 1807
+ 108 1809
= 1971 1972
imp 1973 80
all 1974
imp 1975 80
imp 1976 80
all 1977
imp 1978 80
+ 129 1807
+ 462 1809
= 1980 1981
imp 1982 80
all 1983
imp 1984 80
imp 1985 80
all 1986
imp 1987 80
imp 1979 1988
all 1989
all 1990
spec 748 235 1228
spec 1991 123 1992
spec 1970 108 1993
spec 1949 17 1994
+ 235 1639
+ 698 979
= 1996 1997
imp 1998 80
all 1999
imp 2000 80
imp 2001 80
all 2002
imp 2003 80
+ 698 1685
= 2005 1901
imp 2006 80
all 2007
imp 2008 80
imp 2009 80
all 2010
imp 2011 80
= 1909 1930
imp 2013 80
all 2014
imp 2015 80
imp 2016 80
all 2017
imp 2018 80
imp 2012 2019
+ 108 1746
+ 17 1748
= 2021 2022
imp 2023 80
all 2024
imp 2025 80
imp 2026 80
all 2027
imp 2028 80
+ 17 1746
= 2030 1951
imp 2031 80
all 2032
imp 2033 80
imp 2034 80
all 2035
imp 2036 80
imp 2029 2037
all 2038
spec 452 235 1228
spec 2039 108 2040
spec 2020 123 2041
= 108 123
imp 931 2043
= 234 698
imp 2045 80
all 2046
imp 2047 80
+ 701 123
= 2049 235
imp 2050 80
all 2051
imp 2052 80
imp 2053 80
imp 2048 2054
imp 2055 80
imp 937 2056
imp 2057 80
imp 2044 2058
imp 2059 80
imp 966 1606
= 1018 698
imp 2062 80
all 2063
imp 2064 80
imp 2065 80
imp 1017 2066
imp 2067 80
imp 974 2068
imp 2069 80
imp 2061 2070
imp 2071 80
+ 970 1687
= 1909 2073
imp 2074 80
all 2075
imp 2076 80
imp 2077 80
all 2078
imp 2079 80
imp 2072 2080
+ 1684 302
= 392 2082
imp 2083 80
all 2084
imp 2085 80
imp 2086 80
all 2087
imp 2088 80
imp 1633 2089
all 2090
spec 634 123 1228
spec 2091 235 2092
spec 2081 108 2093
mp 2060 2094 1228
mp 2004 2042 2095
mp 1928 1995 2096
subst 1917 129 129 1919 2097
subst 1908 462 235 1228 2098
mp 1648 1900 2099
subst 279 1 0 1228 2100
intro 2101
= 701 698
imp 2103 80
all 2104
imp 2105 80
imp 187 2106
imp 2106 187
imp 2108 80
imp 2107 2109
= 979 970
imp 2111 80
all 2112
imp 2113 80
imp 187 2114
imp 2114 187
imp 2116 80
imp 2115 2117
imp 2118 80
imp 1682 2119
imp 559 1726
= 612 1684
imp 2122 80
all 2123
imp 2124 80
imp 2125 80
imp 215 2126
imp 2127 80
imp 587 2128
imp 2129 80
imp 2121 2130
imp 2131 80
= 67 1684
imp 2133 80
all 2134
imp 2135 80
imp 187 2136
imp 2136 187
imp 2138 80
imp 2137 2139
imp 2140 80
imp 2132 2141
all 2142
spec 780 235 1228
spec 2143 235 2144
spec 2120 1 2145
mp 1618 2146 1228
mp 2108 1228 1228
intro 2148
intro 2149
mp 2110 2147 2150
intro 2151
dne 2152
mp 2106 2153 1228
mp 187 2102 2154
mp 559 1228 2155
intro 2156
gen 2157
mp 1620 1638 2158
intro 2159
dne 2160
intro 2161
* 123 51
= 2163 123
spec 1603 51 1228
spec 53 123 1228
mp 2164 2165 2166
intro 2167
mp 1605 2162 2168
intro 2169
intro 2170
intro 2171
gen 2172
gen 2173
gen 2174
gen 2175
gen 2176
mp 1098 1601 2177
intro 2178
= 302 565
imp 2180 80
all 2181
imp 2182 80
imp 187 2183
imp 2183 187
imp 2185 80
imp 2184 2186
= 1 565
imp 832 2188
= 878 262
imp 2190 80
all 2191
imp 2192 80
imp 2193 80
imp 564 2194
imp 2195 80
imp 838 2196
imp 2197 80
imp 2189 2198
imp 2199 80
= 432 262
imp 2201 80
all 2202
imp 2203 80
imp 187 2204
imp 2204 187
imp 2206 80
imp 2205 2207
imp 2208 80
imp 2200 2209
= 1 262
imp 559 2211
* 235 123
= 612 2213
imp 2214 80
all 2215
imp 2216 80
imp 2217 80
imp 215 2218
imp 2219 80
imp 587 2220
imp 2221 80
imp 2212 2222
imp 2223 80
= 67 2213
imp 2225 80
all 2226
imp 2227 80
imp 187 2228
imp 2228 187
imp 2230 80
imp 2229 2231
imp 2232 80
imp 2224 2233
all 2234
spec 780 66 1228
spec 2235 17 2236
spec 2210 1 2237
mp 1058 2238 1228
mp 2185 1228 1228
intro 2240
intro 2241
mp 2187 2239 2242
intro 2243
dne 2244
= 66 66
spec 2181 5 1228
refl 66
law 2248
mp 2246 2247 2249
intro 2250
mp 2183 2245 2251
intro 2252
gen 2253
gen 2254
gen 2255
mp 1062 2179 2256
intro 2257
= 1242 1
= 1 18
refl 8
law 2261
subst 2260 8 13 1231 2262
subst 2259 8 17 1228 2263
intro 2264
gen 2265
gen 2266
gen 2267
mp 1045 2258 2268
intro 2269
+ 123 698
+ 2271 1685
+ 970 863
+ 2273 1687
= 2272 2274
imp 2275 80
all 2276
imp 2277 80
imp 2278 80
all 2279
imp 2280 80
imp 2281 100
imp 100 2281
imp 2283 80
imp 2282 2284
= 17 943
imp 1703 2286
= 257 1684
imp 2288 80
all 2289
imp 2290 80
+ 1687 108
= 2292 2271
imp 2293 80
all 2294
imp 2295 80
imp 2296 80
imp 2291 2297
imp 2298 80
imp 1709 2299
imp 2300 80
imp 2287 2301
imp 2302 80
= 1 1019
imp 1703 2304
= 1732 2273
imp 2306 80
all 2307
imp 2308 80
imp 2309 80
imp 1731 2310
imp 2311 80
imp 1709 2312
imp 2313 80
imp 2305 2314
imp 2315 80
+ 235 970
+ 2317 1746
+ 970 698
+ 1684 2319
+ 2320 1748
= 2318 2321
imp 2322 80
all 2323
imp 2324 80
imp 2325 80
all 2326
imp 2327 80
imp 2328 279
imp 279 2328
imp 2330 80
imp 2329 2331
imp 2332 80
imp 2316 2333
imp 2303 2334
= 5 2271
imp 1765 2336
= 1776 2317
imp 2338 80
all 2339
imp 2340 80
imp 2341 80
imp 1775 2342
imp 2343 80
imp 1771 2344
imp 2345 80
imp 2337 2346
imp 2347 80
= 1 2273
imp 1765 2349
= 1793 2320
imp 2351 80
all 2352
imp 2353 80
imp 2354 80
imp 1792 2355
imp 2356 80
imp 1771 2357
imp 2358 80
imp 2350 2359
imp 2360 80
+ 698 1684
+ 2362 1807
+ 1684 970
+ 1745 2364
+ 2365 1809
= 2363 2366
imp 2367 80
all 2368
imp 2369 80
imp 2370 80
all 2371
imp 2372 80
imp 2373 100
imp 100 2373
imp 2375 80
imp 2374 2376
imp 2377 80
imp 2361 2378
imp 2348 2379
all 2380
= 5 2317
imp 1827 2382
= 1837 2362
imp 2384 80
all 2385
imp 2386 80
imp 2387 80
imp 1836 2388
imp 2389 80
imp 1832 2390
imp 2391 80
imp 2383 2392
imp 2393 80
+ 970 1745
+ 2395 1867
= 2396 1870
imp 2397 80
all 2398
imp 2399 80
imp 2400 80
all 2401
imp 2402 80
imp 2403 100
imp 100 2403
imp 2405 80
imp 2404 2406
imp 2407 80
imp 1865 2408
imp 2394 2409
all 2410
all 2411
= 1806 0
imp 2413 292
= 226 1866
imp 2415 80
all 2416
imp 2417 80
= 165 1866
imp 2419 80
all 2420
imp 2421 80
+ 1869 17
= 2423 123
imp 2424 80
all 2425
imp 2426 80
imp 2427 80
imp 2422 2428
imp 2429 80
imp 2418 2430
imp 2431 80
imp 2414 2432
imp 2433 80
imp 2413 610
= 7 1866
imp 2436 80
all 2437
imp 2438 80
+ 1869 5
= 2440 108
imp 2441 80
all 2442
imp 2443 80
imp 2444 80
imp 2439 2445
imp 2446 80
imp 2418 2447
imp 2448 80
imp 2435 2449
imp 2450 80
v n12
* 2452 5
+ 235 2453
* 2452 1
+ 123 2455
= 2454 2456
imp 2457 80
all 2458
imp 2459 80
imp 2460 80
all 2461
imp 2462 80
imp 2463 100
imp 100 2463
imp 2465 80
imp 2464 2466
imp 2467 80
imp 2451 2468
imp 2434 2469
all 2470
all 2471
all 2472
spec 720 698 1228
spec 2473 404 2474
spec 2412 1011 2475
spec 2381 5 2476
spec 2335 1 2477
mp 1010 2478 1228
mp 1030 2479 1228
mp 2282 1228 1228
intro 2481
intro 2482
mp 2285 2480 2483
intro 2484
dne 2485
= 2318 2022
imp 2487 80
all 2488
imp 2489 80
imp 2490 80
all 2491
imp 2492 80
+ 967 123
+ 981 235
= 2495 1
+ 123 235
+ 108 2497
= 1019 1
+ 108 123
+ 235 2500
+ 698 2497
= 2502 1
+ 108 855
+ 123 863
= 2505 124
+ 698 1
+ 1 698
= 2507 2508
spec 15 235 1228
spec 2509 123 2510
refl 2504
law 2512
subst 2506 855 2497 2511 2513
+ 698 124
+ 123 2507
= 2515 2516
+ 970 8
+ 970 1
+ 5 2519
= 2518 2520
all 2521
spec 34 235 1228
spec 2522 108 2523
spec 2517 123 2524
subst 2503 2504 2498 2514 2525
= 1019 2507
+ 235 1
+ 1 235
= 2528 2529
spec 15 123 1228
spec 2530 108 2531
refl 1011
law 2533
subst 2527 928 2500 2532 2534
subst 2499 2501 2498 2526 2535
subst 2304 1011 2498 2536 2534
+ 943 123
+ 2271 235
= 2539 1
+ 2271 1
= 2541 2516
+ 235 5
+ 2543 1
+ 235 8
= 2544 2545
all 2546
spec 23 108 1228
spec 2547 235 2548
spec 2542 123 2549
subst 2540 2504 2498 2514 2550
= 2495 2529
spec 2509 108 2510
refl 2494
law 2554
subst 2552 967 943 2553 2555
subst 2496 2538 2498 2551 2556
subst 2496 2498 1011 2537 2557
+ 1744 970
+ 2559 1748
= 2030 2560
imp 2561 80
all 2562
imp 2563 80
imp 2564 80
all 2565
imp 2566 80
refl 404
law 2568
+ 123 1685
+ 1683 1687
= 2570 2571
imp 2572 80
all 2573
imp 2574 80
imp 2575 80
all 2576
imp 2577 80
+ 235 1746
+ 1744 1748
= 2579 2580
imp 2581 80
all 2582
imp 2583 80
imp 2584 80
all 2585
imp 2586 80
+ 875 1746
+ 1744 17
+ 2589 1748
= 2588 2590
imp 2591 80
all 2592
imp 2593 80
imp 2594 80
all 2595
imp 2596 80
imp 2587 2597
+ 698 1807
= 2599 1972
imp 2600 80
all 2601
imp 2602 80
imp 2603 80
all 2604
imp 2605 80
+ 1940 1807
= 2607 1981
imp 2608 80
all 2609
imp 2610 80
imp 2611 80
all 2612
imp 2613 80
imp 2606 2614
all 2615
+ 123 1867
+ 108 1869
= 2617 2618
imp 2619 80
all 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
+ 129 1867
+ 462 1869
= 2626 2627
imp 2628 80
all 2629
imp 2630 80
imp 2631 80
all 2632
imp 2633 80
imp 2625 2634
all 2635
all 2636
spec 748 698 1228
spec 2637 17 2638
spec 2616 967 2639
spec 2598 123 2640
= 1 981
imp 1703 2642
= 1732 1683
imp 2644 80
all 2645
imp 2646 80
imp 2647 80
imp 1731 2648
imp 2649 80
imp 1709 2650
imp 2651 80
imp 2643 2652
imp 2653 80
= 2030 2580
imp 2655 80
all 2656
imp 2657 80
imp 2658 80
all 2659
imp 2660 80
imp 2654 2661
= 1 1683
imp 559 2663
= 612 1744
imp 2665 80
all 2666
imp 2667 80
imp 2668 80
imp 215 2669
imp 2670 80
imp 587 2671
imp 2672 80
imp 2664 2673
imp 2674 80
+ 1805 302
= 392 2676
imp 2677 80
all 2678
imp 2679 80
imp 2680 80
all 2681
imp 2682 80
imp 2675 2683
all 2684
spec 634 967 1228
spec 2685 698 2686
spec 2662 17 2687
mp 992 2688 1228
mp 2578 2641 2689
subst 2567 404 404 2569 2690
subst 2493 2494 1011 2558 2691
mp 2281 2486 2692
intro 2693
intro 2694
intro 2695
gen 2696
gen 2697
gen 2698
gen 2699
gen 2700
gen 2701
gen 2702
mp 1040 2270 2703
intro 2704
imp 931 993
= 1659 943
imp 2707 80
all 2708
imp 2709 80
imp 2710 80
imp 1658 2711
imp 2712 80
imp 937 2713
imp 2714 80
imp 2706 2715
imp 2716 80
= 5 943
imp 966 2718
= 999 2271
imp 2720 80
all 2721
imp 2722 80
imp 2723 80
imp 998 2724
imp 2725 80
imp 974 2726
imp 2727 80
imp 2719 2728
imp 2729 80
= 1 943
imp 966 2731
= 1018 2271
imp 2733 80
all 2734
imp 2735 80
imp 2736 80
imp 1017 2737
imp 2738 80
imp 974 2739
imp 2740 80
imp 2732 2741
imp 2742 80
imp 2743 100
imp 2730 2744
imp 1703 2336
= 1714 2317
imp 2747 80
all 2748
imp 2749 80
imp 2750 80
imp 1713 2751
imp 2752 80
imp 1709 2753
imp 2754 80
imp 2746 2755
imp 2756 80
= 1 2271
imp 1703 2758
= 1732 2317
imp 2760 80
all 2761
imp 2762 80
imp 2763 80
imp 1731 2764
imp 2765 80
imp 1709 2766
imp 2767 80
imp 2759 2768
imp 2769 80
imp 2770 100
imp 2757 2771
all 2772
imp 291 2382
= 303 2362
imp 2775 80
all 2776
imp 2777 80
imp 2778 80
imp 301 2779
imp 2780 80
imp 297 2781
imp 2782 80
imp 2774 2783
imp 2784 80
= 1 2317
imp 291 2786
= 321 2362
imp 2788 80
all 2789
imp 2790 80
imp 2791 80
imp 320 2792
imp 2793 80
imp 297 2794
imp 2795 80
imp 2787 2796
imp 2797 80
imp 2798 100
imp 2785 2799
all 2800
all 2801
spec 337 404 1228
spec 2802 235 2803
spec 2773 1 2804
spec 2745 5 2805
mp 954 2806 1228
* 235 51
+ 2808 5
= 2809 404
imp 2810 80
imp 1658 2811
imp 2812 80
* 698 51
+ 2814 1
= 2815 943
imp 2816 80
imp 1017 2817
imp 2818 80
imp 2819 2743
+ 1639 1
= 2821 2271
imp 2822 80
imp 1731 2823
imp 2824 80
imp 2825 2770
all 2826
= 339 2317
imp 2828 80
imp 320 2829
imp 2830 80
imp 2831 2798
all 2832
all 2833
spec 347 404 1228
spec 2834 235 2835
spec 2827 51 2836
spec 2820 5 2837
= 2528 698
imp 2839 80
all 2840
imp 2841 80
= 2507 5
imp 2843 80
all 2844
imp 2845 80
imp 2846 801
imp 922 2847
= 234 17
imp 2849 80
all 2850
imp 2851 80
= 234 5
imp 2853 80
all 2854
imp 2855 80
imp 104 2856
imp 2852 2857
all 2858
spec 121 6 1228
spec 2859 123 2860
spec 2848 235 2861
s 404
+ 2863 1
= 2864 855
imp 2865 80
all 2866
imp 2867 80
+ 698 5
= 723 2869
imp 2870 80
all 2871
imp 2872 80
imp 2873 922
+ 123 5
s 2875
+ 2876 1
= 2877 18
imp 2878 80
all 2879
imp 2880 80
imp 2881 2852
all 2882
spec 734 5 1228
spec 2883 123 2884
spec 2874 108 2885
s 943
+ 2887 1
= 2888 5
imp 2889 80
all 2890
imp 2891 80
= 1 855
refl 928
law 2894
subst 2893 928 235 1228 2895
= 108 1
+ 1 123
= 124 2898
spec 15 108 1228
spec 2899 5 2900
= 1 129
refl 131
law 2903
subst 2902 131 17 1228 2904
subst 2897 131 489 2901 2905
subst 1017 17 489 2906 1228
subst 2892 235 928 2896 2907
mp 2868 2886 2908
mp 672 2862 2909
= 2528 236
imp 2911 80
all 2912
imp 2913 80
s 698
= 2507 2915
imp 2916 80
all 2917
imp 2918 80
+ 2915 1
= 2920 5
imp 2921 80
all 2922
imp 2923 80
imp 2924 2846
imp 2919 2925
= 2519 17
imp 2927 80
all 2928
imp 2929 80
= 2519 5
imp 2931 80
all 2932
imp 2933 80
imp 104 2934
imp 2930 2935
all 2936
spec 121 123 1228
spec 2937 233 2938
spec 2926 235 2939
spec 98 123 1228
mp 2914 2940 2941
mp 927 2942 1228
mp 2842 2910 2943
mp 1658 1228 2944
+ 2814 17
= 2946 1
= 1940 1
+ 928 5
+ 855 17
= 2950 1
+ 5 928
+ 17 855
= 2953 1
+ 131 123
+ 129 235
= 2956 2529
refl 2955
law 2958
subst 2957 131 17 1228 2959
+ 5 2500
= 1 2956
= 2956 1
+ 489 123
+ 404 1
+ 17 124
= 2965 2966
spec 1451 108 1452
spec 2967 123 2968
subst 2957 131 489 2901 2959
subst 2963 2964 2961 2969 2970
subst 2962 2955 2961 2971 2959
= 2953 25
refl 2952
law 2974
subst 2973 928 2500 2532 2975
subst 2954 2961 2955 2972 2976
subst 2954 2955 404 2960 2977
= 1 2953
subst 2979 2952 2961 2976 2975
+ 2500 5
+ 2497 17
= 2982 1
+ 5 123
+ 108 2984
+ 123 25
= 2986 2966
+ 5 2528
= 2545 2988
all 2989
spec 34 108 1228
spec 2990 5 2991
spec 2987 123 2992
+ 108 2875
+ 123 875
= 2995 124
spec 2530 5 2531
refl 2994
law 2998
subst 2996 2875 2984 2997 2999
+ 2497 1
+ 123 2528
= 3001 3002
spec 2547 123 2548
spec 3003 5 3004
subst 2983 2994 2985 3000 3005
subst 2983 2985 2961 2993 3006
= 2950 42
refl 2949
law 3009
subst 3008 928 2500 2532 3010
subst 2951 2981 2961 3007 3011
subst 2951 2961 2952 2980 3012
subst 2951 2952 404 2978 3013
= 1940 42
refl 2543
law 3016
subst 3015 235 928 2896 3017
subst 2948 2949 404 3014 3018
+ 5 235
= 1 1940
spec 2509 5 2510
subst 3021 2543 3020 3022 3017
= 2946 42
spec 53 235 1228
refl 2809
law 3026
subst 3024 2808 235 3025 3027
subst 2947 2543 3020 3022 3028
subst 2947 3020 2543 3023 3029
subst 2947 2543 404 3019 3030
mp 2810 2945 3031
intro 3032
mp 2813 2838 3033
mp 2717 2807 3034
intro 3035
intro 3036
intro 3037
intro 3038
intro 3039
gen 3040
gen 3041
gen 3042
gen 3043
gen 3044
gen 3045
mp 965 2705 3046
intro 3047
+ 235 432
= 431 3049
imp 3050 80
all 3051
imp 3052 80
imp 3053 80
all 3054
imp 3055 80
imp 3056 900
imp 900 3056
imp 3058 80
imp 3057 3059
= 5 17
imp 832 3061
= 862 108
imp 3063 80
all 3064
imp 3065 80
imp 3066 80
imp 861 3067
imp 3068 80
imp 838 3069
imp 3070 80
imp 3062 3071
imp 3072 80
= 1 123
imp 832 3074
= 878 235
imp 3076 80
all 3077
imp 3078 80
imp 3079 80
imp 564 3080
imp 3081 80
imp 838 3082
imp 3083 80
imp 3075 3084
imp 3085 80
+ 698 408
= 417 3087
imp 3088 80
all 3089
imp 3090 80
imp 3091 80
all 3092
imp 3093 80
imp 3094 100
imp 100 3094
imp 3096 80
imp 3095 3097
imp 3098 80
imp 3086 3099
imp 3073 3100
imp 663 1606
= 686 698
imp 3103 80
all 3104
imp 3105 80
imp 3106 80
imp 271 3107
imp 3108 80
imp 668 3109
imp 3110 80
imp 3102 3111
imp 3112 80
+ 970 701
= 700 3114
imp 3115 80
all 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
imp 3121 100
imp 100 3121
imp 3123 80
imp 3122 3124
imp 3125 80
imp 3113 3126
imp 684 3127
all 3128
= 5 123
imp 931 3130
= 1659 235
imp 3132 80
all 3133
imp 3134 80
imp 3135 80
imp 1658 3136
imp 3137 80
imp 937 3138
imp 3139 80
imp 3131 3140
imp 3141 80
imp 931 610
= 942 108
imp 3144 80
all 3145
imp 3146 80
imp 3147 80
imp 941 3148
imp 3149 80
imp 937 3150
imp 3151 80
imp 3143 3152
imp 3153 80
+ 123 979
= 1920 3155
imp 3156 80
all 3157
imp 3158 80
imp 3159 80
all 3160
imp 3161 80
imp 3162 100
imp 100 3162
imp 3164 80
imp 3163 3165
imp 3166 80
imp 3154 3167
imp 3142 3168
all 3169
all 3170
imp 966 292
= 999 123
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
imp 998 3177
imp 3178 80
imp 974 3179
imp 3180 80
imp 3172 3181
imp 3182 80
imp 966 610
= 1018 108
imp 3185 80
all 3186
imp 3187 80
imp 3188 80
imp 1017 3189
imp 3190 80
imp 974 3191
imp 3192 80
imp 3184 3193
imp 3194 80
+ 235 1685
+ 123 1687
= 3196 3197
imp 3198 80
all 3199
imp 3200 80
imp 3201 80
all 3202
imp 3203 80
imp 3204 100
imp 100 3204
imp 3206 80
imp 3205 3207
imp 3208 80
imp 3195 3209
imp 3183 3210
all 3211
all 3212
all 3213
spec 720 17 1228
spec 3214 5 3215
spec 3171 108 3216
spec 3129 1 3217
spec 3101 5 3218
mp 912 3219 1228
mp 314 3220 1228
mp 3057 1228 1228
intro 3222
intro 3223
mp 3060 3221 3224
intro 3225
dne 3226
+ 17 405
= 3228 3087
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
all 3233
imp 3234 80
imp 3086 3235
imp 559 1606
= 612 698
imp 3238 80
all 3239
imp 3240 80
imp 3241 80
imp 215 3242
imp 3243 80
imp 587 3244
imp 3245 80
imp 3237 3246
imp 3247 80
+ 970 302
= 392 3249
imp 3250 80
all 3251
imp 3252 80
imp 3253 80
all 3254
imp 3255 80
imp 3248 3256
all 3257
spec 634 108 1228
spec 3258 17 3259
spec 3236 5 3260
mp 314 3261 1228
mp 3056 3227 3262
intro 3263
intro 3264
gen 3265
gen 3266
gen 3267
gen 3268
mp 918 3048 3269
intro 3270
+ 970 123
+ 3272 405
+ 2319 408
= 3273 3274
imp 3275 80
all 3276
imp 3277 80
imp 3278 80
all 3279
imp 3280 80
imp 3281 900
imp 900 3281
imp 3283 80
imp 3282 3284
= 5 879
imp 663 3286
= 673 3272
imp 3288 80
all 3289
imp 3290 80
imp 3291 80
imp 672 3292
imp 3293 80
imp 668 3294
imp 3295 80
imp 3287 3296
imp 3297 80
= 1 863
imp 663 3299
= 686 2319
imp 3301 80
all 3302
imp 3303 80
imp 3304 80
imp 271 3305
imp 3306 80
imp 668 3307
imp 3308 80
imp 3300 3309
imp 3310 80
+ 1684 235
+ 3312 699
+ 2364 701
= 3313 3314
imp 3315 80
all 3316
imp 3317 80
imp 3318 80
all 3319
imp 3320 80
imp 3321 100
imp 100 3321
imp 3323 80
imp 3322 3324
imp 3325 80
imp 3311 3326
imp 3298 3327
= 5 3272
imp 931 3329
= 1659 3312
imp 3331 80
all 3332
imp 3333 80
imp 3334 80
imp 1658 3335
imp 3336 80
imp 937 3337
imp 3338 80
imp 3330 3339
imp 3340 80
= 1 2319
imp 931 3342
= 942 2364
imp 3344 80
all 3345
imp 3346 80
imp 3347 80
imp 941 3348
imp 3349 80
imp 937 3350
imp 3351 80
imp 3343 3352
imp 3353 80
+ 1745 698
+ 3355 1639
+ 1745 1684
+ 3357 979
= 3356 3358
imp 3359 80
all 3360
imp 3361 80
imp 3362 80
all 3363
imp 3364 80
imp 3365 100
imp 100 3365
imp 3367 80
imp 3366 3368
imp 3369 80
imp 3354 3370
imp 3341 3371
all 3372
= 5 3312
imp 966 3374
= 999 3355
imp 3376 80
all 3377
imp 3378 80
imp 3379 80
imp 998 3380
imp 3381 80
imp 974 3382
imp 3383 80
imp 3375 3384
imp 3385 80
+ 1806 970
+ 3387 1685
= 3388 3197
imp 3389 80
all 3390
imp 3391 80
imp 3392 80
all 3393
imp 3394 80
imp 3395 100
imp 100 3395
imp 3397 80
imp 3396 3398
imp 3399 80
imp 3195 3400
imp 3386 3401
all 3402
all 3403
imp 1703 292
= 1714 123
imp 3406 80
all 3407
imp 3408 80
imp 3409 80
imp 1713 3410
imp 3411 80
imp 1709 3412
imp 3413 80
imp 3405 3414
imp 3415 80
imp 1703 610
= 1732 108
imp 3418 80
all 3419
imp 3420 80
imp 3421 80
imp 1731 3422
imp 3423 80
imp 1709 3424
imp 3425 80
imp 3417 3426
imp 3427 80
+ 123 1748
= 2579 3429
imp 3430 80
all 3431
imp 3432 80
imp 3433 80
all 3434
imp 3435 80
imp 3436 100
imp 100 3436
imp 3438 80
imp 3437 3439
imp 3440 80
imp 3428 3441
imp 3416 3442
all 3443
all 3444
all 3445
spec 720 108 1228
spec 3446 875 3447
spec 3404 855 3448
spec 3373 1 3449
spec 3328 5 3450
mp 890 3451 1228
mp 874 3452 1228
mp 3282 1228 1228
intro 3454
intro 3455
mp 3285 3453 3456
intro 3457
dne 3458
+ 17 235
+ 3460 699
+ 17 970
+ 3462 701
= 3461 3463
imp 3464 80
all 3465
imp 3466 80
imp 3467 80
all 3468
imp 3469 80
imp 3121 3470
+ 108 979
= 1920 3472
imp 3473 80
all 3474
imp 3475 80
imp 3476 80
all 3477
imp 3478 80
+ 17 698
+ 3480 1639
+ 407 979
= 3481 3482
imp 3483 80
all 3484
imp 3485 80
imp 3486 80
all 3487
imp 3488 80
imp 3479 3489
all 3490
+ 108 1687
= 2570 3492
imp 3493 80
all 3494
imp 3495 80
imp 3496 80
all 3497
imp 3498 80
+ 404 1685
+ 407 1687
= 3500 3501
imp 3502 80
all 3503
imp 3504 80
imp 3505 80
all 3506
imp 3507 80
imp 3499 3508
all 3509
all 3510
spec 457 108 1228
spec 3511 17 3512
spec 3491 123 3513
spec 3471 235 3514
+ 17 699
= 3516 3114
imp 3517 80
all 3518
imp 3519 80
imp 3520 80
all 3521
imp 3522 80
imp 3113 3523
spec 2091 108 2092
spec 3524 17 3525
mp 854 3526 1228
mp 3094 3515 3527
mp 3281 3459 3528
refl 1
law 3530
subst 900 1 5 3529 3531
intro 3532
intro 3533
intro 3534
gen 3535
gen 3536
gen 3537
gen 3538
gen 3539
gen 3540
mp 899 3271 3541
intro 3542
= 17 17
imp 559 3544
+ 67 108
= 3546 108
imp 3547 80
all 3548
imp 3549 80
imp 3550 80
imp 731 3551
imp 3552 80
imp 587 3553
imp 3554 80
imp 3545 3555
imp 3556 80
imp 832 3130
= 862 235
imp 3559 80
all 3560
imp 3561 80
imp 3562 80
imp 861 3563
imp 3564 80
imp 838 3565
imp 3566 80
imp 3558 3567
imp 3568 80
imp 3086 100
imp 3569 3570
all 3571
= 5 235
imp 291 3573
= 303 698
imp 3575 80
all 3576
imp 3577 80
imp 3578 80
imp 301 3579
imp 3580 80
imp 297 3581
imp 3582 80
imp 3574 3583
imp 3584 80
imp 291 1606
= 321 698
imp 3587 80
all 3588
imp 3589 80
imp 3590 80
imp 320 3591
imp 3592 80
imp 297 3593
imp 3594 80
imp 3586 3595
imp 3596 80
imp 3597 100
imp 3585 3598
all 3599
all 3600
spec 337 17 1228
spec 3601 5 3602
spec 3572 1 3603
spec 334 17 3604
mp 623 3605 1228
* 5 0
+ 3607 17
= 3608 17
imp 3609 80
imp 731 3610
imp 3611 80
* 17 0
+ 3613 1
= 3614 108
imp 3615 80
imp 320 3616
imp 3617 80
imp 3618 332
+ 144 1
= 3620 123
imp 3621 80
imp 564 3622
imp 3623 80
imp 3624 3086
all 3625
= 339 235
imp 3627 80
imp 320 3628
imp 3629 80
imp 3630 3597
all 3631
all 3632
spec 347 17 1228
spec 3633 5 3634
spec 3626 0 3635
spec 3619 17 3636
mp 731 1228 1228
+ 3613 108
= 3639 1
+ 0 17
spec 3 17 1228
= 3639 1416
mul0 5
law 3644
refl 3608
law 3646
subst 3643 3607 0 3645 3647
subst 3640 3641 17 3642 3648
mp 3609 3638 3649
intro 3650
mp 3612 3637 3651
mp 3557 3606 3652
intro 3653
intro 3654
gen 3655
gen 3656
gen 3657
mp 831 3543 3658
intro 3659
+ 6 123
+ 3661 1
= 3662 404
imp 3663 80
all 3664
imp 3665 80
+ 164 5
+ 3667 1
= 3668 131
imp 3669 80
all 3670
imp 3671 80
imp 3672 301
+ 256 5
+ 3674 1
= 3675 18
imp 3676 80
all 3677
imp 3678 80
imp 3679 731
all 3680
spec 162 189 1228
spec 3681 5 3682
spec 3673 108 3683
+ 233 5
+ 3685 1
= 3686 404
imp 3687 80
all 3688
imp 3689 80
= 3662 3685
imp 3691 80
all 3692
imp 3693 80
+ 164 235
+ 3695 1
+ 236 17
= 3696 3697
imp 3698 80
all 3699
imp 3700 80
+ 3697 1
= 3702 5
imp 3703 80
all 3704
imp 3705 80
= 3696 5
imp 3707 80
all 3708
imp 3709 80
imp 3706 3710
imp 3701 3711
+ 256 698
+ 3713 1
= 3714 17
imp 3715 80
all 3716
imp 3717 80
= 3714 5
imp 3719 80
all 3720
imp 3721 80
imp 104 3722
imp 3718 3723
all 3724
+ 189 108
spec 121 3726 1228
spec 3725 257 3727
spec 3712 489 3728
= 3726 257
= 3661 1
imp 3731 3710
spec 106 3726 1228
spec 3732 257 3733
+ 51 1416
= 1 3685
= 3685 1
+ 51 108
+ 3738 1
+ 51 123
+ 3740 5
= 3741 1
+ 51 109
+ 51 2875
= 3744 226
spec 2899 1 2900
refl 3743
law 3747
subst 3745 109 1416 3746 3748
+ 3740 1
+ 51 124
= 3750 3751
+ 1245 1
= 3753 1248
all 3754
spec 23 51 1228
spec 3755 108 3756
spec 3752 1 3757
subst 3742 3743 3735 3749 3758
= 3685 13
= 233 1
+ 108 51
spec 2899 51 2900
+ 123 51
= 1 3764
= 3764 1
+ 108 0
s 3767
+ 123 0
s 3769
= 3770 189
add0 108
law 3772
refl 3768
law 3774
subst 3771 3767 108 3773 3775
addS 108 0
law 3777
subst 3766 3768 256 3776 3778
refl 3762
law 3780
subst 3765 3762 256 3779 3781
subst 3761 3762 3738 3763 3782
refl 257
law 3784
subst 3760 256 3738 3783 3785
subst 3737 3739 3735 3759 3786
subst 3736 257 3735 3787 3785
+ 226 108
spec 3755 1 3756
spec 3754 108 3790
= 3661 2898
refl 3726
law 3793
subst 3792 189 226 1334 3794
subst 3731 3789 3735 3791 3795
subst 3731 3735 257 3788 3796
mp 3730 3734 3797
mp 3694 3729 3798
= 130 404
imp 3800 80
all 3801
imp 3802 80
= 3686 129
imp 3804 80
all 3805
imp 3806 80
= 3702 967
imp 3808 80
all 3809
imp 3810 80
+ 967 1
= 3812 5
imp 3813 80
all 3814
imp 3815 80
imp 3816 3706
imp 3811 3817
+ 2915 108
+ 3819 1
= 3820 17
imp 3821 80
all 3822
imp 3823 80
= 3820 5
imp 3825 80
all 3826
imp 3827 80
imp 104 3828
imp 3824 3829
all 3830
spec 121 257 1228
spec 3831 131 3832
spec 3818 489 3833
= 155 129
imp 3835 80
all 3836
imp 3837 80
= 3686 131
imp 3839 80
all 3840
imp 3841 80
= 3702 129
imp 3843 80
all 3844
imp 3845 80
= 130 5
imp 3847 80
all 3848
imp 3849 80
imp 3850 3706
imp 3846 3851
spec 3831 25 3832
spec 3852 131 3853
= 923 123
imp 3855 80
all 3856
imp 3857 80
= 3702 2875
imp 3859 80
all 3860
imp 3861 80
imp 104 3862
imp 3858 3863
= 2920 235
imp 3865 80
all 3866
imp 3867 80
+ 2915 17
+ 3869 1
= 3870 2543
imp 3871 80
all 3872
imp 3873 80
imp 104 3874
imp 3868 3875
all 3876
s 970
+ 3878 1
= 3879 108
imp 3880 80
all 3881
imp 3882 80
+ 3878 17
+ 3884 1
= 3885 131
imp 3886 80
all 3887
imp 3888 80
imp 104 3889
imp 3883 3890
all 3891
all 3892
spec 140 256 1228
spec 3893 17 3894
spec 3877 1 3895
spec 3864 1 3896
mp 818 3897 1228
spec 88 1 1228
mp 88 3898 3899
mp 3842 3854 3900
s 129
= 723 3902
imp 3903 80
all 3904
imp 3905 80
+ 3902 1
= 3907 6
imp 3908 80
all 3909
imp 3910 80
imp 3911 3850
spec 224 25 1228
spec 3912 131 3913
= 2528 3902
imp 3915 80
all 3916
imp 3917 80
= 723 235
imp 3919 80
all 3920
imp 3921 80
= 3907 698
imp 3923 80
all 3924
imp 3925 80
= 3907 5
imp 3927 80
all 3928
imp 3929 80
imp 2846 3930
imp 3926 3931
s 967
+ 3933 1
= 3934 17
imp 3935 80
all 3936
imp 3937 80
= 3934 5
imp 3939 80
all 3940
imp 3941 80
imp 104 3942
imp 3938 3943
all 3944
spec 121 813 1228
spec 3945 123 3946
spec 3932 722 3947
= 722 1
imp 3949 3930
spec 106 813 1228
spec 3950 123 3951
mp 814 3952 1228
mp 3922 3948 3953
= 123 722
= 235 1
imp 3956 2846
spec 106 123 1228
spec 3957 722 3958
= 1 3902
refl 722
law 3961
subst 3960 722 123 1228 3962
mp 3955 3959 3963
mp 3918 3954 3964
mp 3906 3914 3965
mp 3838 3901 3966
mp 3807 3834 3967
= 131 489
= 129 1
imp 3970 3816
spec 106 131 1228
spec 3971 489 3972
mp 3969 3973 2901
mp 3803 3968 3974
mp 3690 3799 3975
mp 3666 3684 3976
intro 3977
intro 3978
intro 3979
gen 3980
gen 3981
gen 3982
gen 3983
gen 3984
mp 826 3660 3985
intro 3986
+ 189 5
= 3988 17
spec 318 5 1228
+ 6 17
= 3991 1
+ 226 5
spec 3754 5 3790
= 3991 42
refl 3988
law 3996
subst 3995 189 226 1334 3997
subst 3992 3993 1237 3994 3998
subst 3992 1237 9 1293 3999
subst 3992 9 17 1228 4000
mp 3989 3990 4001
intro 4002
intro 4003
gen 4004
gen 4005
gen 4006
mp 811 3987 4007
intro 4008
imp 117 2856
imp 818 4010
= 923 17
imp 4012 80
all 4013
imp 4014 80
= 923 5
imp 4016 80
all 4017
imp 4018 80
imp 104 4019
imp 4015 4020
all 4021
spec 121 164 1228
spec 4022 5 4023
spec 4011 1 4024
mp 731 4025 1228
= 25 164
imp 4027 80
all 4028
imp 4029 80
= 109 256
imp 4031 80
all 4032
imp 4033 80
imp 801 117
imp 4034 4035
= 124 17
imp 4037 80
all 4038
imp 4039 80
= 124 5
imp 4041 80
all 4042
imp 4043 80
imp 104 4044
imp 4040 4045
all 4046
spec 121 5 1228
spec 4047 6 4048
spec 4036 1 4049
spec 98 5 1228
mp 4030 4050 4051
mp 182 4052 1228
mp 104 4026 4053
intro 4054
intro 4055
gen 4056
gen 4057
gen 4058
mp 806 4009 4059
intro 4060
imp 280 801
imp 117 4062
spec 206 5 1228
spec 4063 1 4064
mp 104 4065 1228
mp 183 4066 1228
intro 4067
intro 4068
gen 4069
gen 4070
mp 207 4061 4071
intro 4072
= 257 6
imp 4074 80
all 4075
imp 4076 80
imp 4077 117
spec 224 5 1228
spec 4078 1 4079
mp 169 4080 1228
intro 4081
gen 4082
gen 4083
mp 225 4073 4084
intro 4085
imp 117 4077
spec 171 5 1228
spec 4087 1 4088
mp 104 4089 1228
intro 4090
gen 4091
gen 4092
mp 172 4086 4093
intro 4094
imp 93 530
spec 171 0 1228
spec 4096 1 4097
spec 93 1 1228
mp 93 4098 4099
gen 4100
mp 531 4095 4101
intro 4102
s 164
+ 4104 1
= 4105 6
imp 4106 80
all 4107
imp 4108 80
imp 4109 182
spec 224 189 1228
spec 4110 5 4111
mp 791 4112 1228
intro 4113
gen 4114
gen 4115
mp 797 4103 4116
intro 4117
imp 182 4109
spec 171 189 1228
spec 4119 5 4120
mp 215 4121 1228
intro 4122
gen 4123
gen 4124
mp 794 4118 4125
intro 4126
spec 221 1 1228
spec 220 5 4128
mp 782 4129 1228
intro 4130
gen 4131
gen 4132
mp 785 4127 4133
intro 4134
= 8 108
imp 4136 80
all 4137
imp 4138 80
imp 4139 279
imp 117 4140
spec 210 5 1228
spec 4141 1 4142
mp 104 4143 1228
mp 200 4144 1228
intro 4145
intro 4146
gen 4147
gen 4148
mp 211 4135 4149
intro 4150
+ 123 144
= 4152 393
imp 4153 80
all 4154
imp 4155 80
imp 4156 80
all 4157
imp 4158 80
+ 0 432
= 441 4160
imp 4161 80
all 4162
imp 4163 80
imp 4164 80
all 4165
imp 4166 80
imp 4167 381
spec 402 5 1228
spec 4168 17 4169
+ 235 272
= 4171 433
imp 4172 80
all 4173
imp 4174 80
imp 4175 80
all 4176
imp 4177 80
= 3228 418
imp 4179 80
all 4180
imp 4181 80
imp 4182 80
all 4183
imp 4184 80
imp 513 4185
all 4186
spec 452 5 1228
spec 4187 1 4188
spec 450 17 4189
= 441 3049
imp 4191 80
all 4192
imp 4193 80
imp 4194 80
all 4195
imp 4196 80
imp 332 4197
imp 559 3074
= 612 235
imp 4200 80
all 4201
imp 4202 80
imp 4203 80
imp 215 4204
imp 4205 80
imp 587 4206
imp 4207 80
imp 4199 4208
imp 4209 80
+ 698 302
= 392 4211
imp 4212 80
all 4213
imp 4214 80
imp 4215 80
all 4216
imp 4217 80
imp 4210 4218
all 4219
spec 634 17 1228
spec 4220 5 4221
spec 4198 1 4222
mp 623 4223 1228
mp 631 4190 4224
subst 4178 1 0 1228 4225
mp 4159 4170 4226
intro 4227
mp 773 1228 4228
imp 291 187
= 321 0
imp 4231 80
all 4232
imp 4233 80
imp 4234 80
imp 320 4235
imp 4236 80
imp 297 4237
imp 4238 80
imp 4230 4239
imp 4240 80
imp 4241 80
all 4242
imp 765 80
all 4244
imp 4245 80
spec 753 0 1228
spec 4246 5 4247
imp 832 187
= 878 0
imp 4250 80
all 4251
imp 4252 80
imp 4253 80
imp 564 4254
imp 4255 80
imp 838 4256
imp 4257 80
imp 4249 4258
imp 4259 80
imp 4260 187
spec 767 17 1228
spec 4261 1 4262
mp 4241 4263 1228
= 4171 4160
imp 4265 80
all 4266
imp 4267 80
imp 4268 80
all 4269
imp 4270 80
imp 4271 100
imp 100 4271
imp 4273 80
imp 4272 4274
+ 698 405
+ 0 408
= 4276 4277
imp 4278 80
all 4279
imp 4280 80
imp 4281 80
all 4282
imp 4283 80
imp 4284 279
imp 279 4284
imp 4286 80
imp 4285 4287
imp 4288 80
imp 4260 4289
imp 854 4290
imp 663 3573
= 673 698
imp 4293 80
all 4294
imp 4295 80
imp 4296 80
imp 672 4297
imp 4298 80
imp 668 4299
imp 4300 80
imp 4292 4301
imp 4302 80
imp 663 187
= 686 0
imp 4305 80
all 4306
imp 4307 80
imp 4308 80
imp 271 4309
imp 4310 80
imp 668 4311
imp 4312 80
imp 4304 4313
imp 4314 80
+ 970 699
+ 0 701
= 4316 4317
imp 4318 80
all 4319
imp 4320 80
imp 4321 80
all 4322
imp 4323 80
imp 4324 100
imp 100 4324
imp 4326 80
imp 4325 4327
imp 4328 80
imp 4315 4329
imp 4303 4330
all 4331
= 5 698
imp 931 4333
= 1659 970
imp 4335 80
all 4336
imp 4337 80
imp 4338 80
imp 1658 4339
imp 4340 80
imp 937 4341
imp 4342 80
imp 4334 4343
imp 4344 80
+ 1684 1639
= 4346 3155
imp 4347 80
all 4348
imp 4349 80
imp 4350 80
all 4351
imp 4352 80
imp 4353 100
imp 100 4353
imp 4355 80
imp 4354 4356
imp 4357 80
imp 3154 4358
imp 4345 4359
all 4360
all 4361
spec 3214 108 3215
spec 4362 0 4363
spec 4332 5 4364
spec 4291 1 4365
mp 314 4366 1228
mp 4241 4367 1228
mp 4272 1228 1228
intro 4369
intro 4370
mp 4275 4368 4371
intro 4372
dne 4373
= 302 123
imp 4375 80
all 4376
imp 4377 80
= 432 5
imp 4379 80
all 4380
imp 4381 80
= 3228 4277
imp 4383 80
all 4384
imp 4385 80
imp 4386 80
all 4387
imp 4388 80
imp 4382 4389
spec 460 17 1228
spec 4390 108 4391
mp 4378 4392 1228
mp 4271 4374 4393
subst 279 1 0 4264 4394
mp 559 1228 4395
intro 4396
gen 4397
mp 4243 4248 4398
intro 4399
dne 4400
intro 4401
mp 774 4229 4402
intro 4403
intro 4404
gen 4405
gen 4406
gen 4407
mp 781 4151 4408
intro 4409
= 0 0
imp 559 4411
+ 67 0
= 4413 0
imp 4414 80
all 4415
imp 4416 80
imp 4417 80
imp 587 4418
imp 4419 80
imp 587 4420
imp 4421 80
imp 4412 4422
imp 4423 80
= 303 0
imp 4425 80
all 4426
imp 4427 80
imp 4428 80
imp 301 4429
imp 4430 80
imp 297 4431
imp 4432 80
imp 560 4433
imp 4434 80
imp 4241 100
imp 4435 4436
imp 832 559
= 862 0
imp 4439 80
all 4440
imp 4441 80
imp 4442 80
imp 861 4443
imp 4444 80
imp 838 4445
imp 4446 80
imp 4438 4447
imp 4448 80
imp 4260 100
imp 4449 4450
all 4451
all 4437
all 4453
spec 337 0 1228
spec 4454 5 4455
spec 4452 1 4456
spec 4437 0 4457
mp 765 4458 1228
refl 0
law 4460
intro 4461
mp 4412 1228 4462
mp 587 1228 1228
+ 3607 0
= 4465 0
spec 4415 0 1228
+ 3613 0
= 4468 1
+ 0 0
add0 0
law 4471
= 4468 1129
refl 4465
law 4474
subst 4473 3607 0 3645 4475
subst 4469 4470 0 4472 4476
mp 4466 4467 4477
intro 4478
mp 4417 4464 4479
intro 4480
intro 4481
mp 4421 4463 4482
intro 4483
mp 4424 4459 4484
intro 4485
gen 4486
gen 4487
mp 768 4410 4488
intro 4489
= 339 123
imp 4491 80
imp 320 4492
imp 4493 80
imp 4494 80
all 4495
imp 4496 80
imp 4497 80
all 4498
imp 4499 80
imp 230 4500
spec 557 5 1228
spec 4501 1 4502
= 0 1
imp 4504 80
imp 4505 230
imp 93 4506
spec 206 0 1228
spec 4507 1 4508
mp 93 4509 4099
subst 187 0 1 1228 4461
mp 187 1228 4511
intro 4512
mp 4505 4510 4513
mp 230 4503 4514
imp 332 80
all 4516
imp 4517 80
imp 3086 80
all 4519
imp 4520 80
spec 4519 1 1228
imp 570 3086
imp 277 3113
all 4524
= 339 698
imp 4526 80
imp 320 4527
imp 4528 80
imp 291 1621
= 321 970
imp 4531 80
all 4532
imp 4533 80
imp 4534 80
imp 320 4535
imp 4536 80
imp 297 4537
imp 4538 80
imp 4530 4539
imp 4540 80
imp 4529 4541
all 4542
all 4543
spec 347 108 1228
spec 4544 17 4545
spec 4525 5 4546
spec 4523 1 4547
mp 343 4548 1228
mp 332 4522 4549
intro 4550
mp 4521 1228 4551
intro 4552
gen 4553
mp 551 1228 4554
intro 4555
dne 4556
mp 4518 1228 4557
intro 4558
gen 4559
mp 554 4515 4560
intro 4561
dne 4562
mp 752 1228 4563
intro 4564
= 5 5
imp 187 4566
+ 56 17
= 4568 17
imp 4569 80
all 4570
imp 4571 80
imp 4572 80
imp 182 4573
imp 4574 80
imp 230 4575
imp 4576 80
imp 4567 4577
imp 4578 80
spec 750 5 1228
refl 5
law 4581
intro 4582
mp 4567 1228 4583
imp 230 4505
spec 185 0 1228
spec 4585 1 4586
mp 230 4587 1228
subst 900 1 0 1228 3531
mp 4504 4588 4589
intro 4590
dne 4591
intro 4592
mp 4576 4584 4593
intro 4594
mp 4579 4580 4595
intro 4596
mp 752 1228 4597
intro 4598
mp 188 4565 4599
intro 4600
dne 4601
gen 4602
gen 4603
mp 754 4490 4604
intro 4605
+ 967 699
+ 928 701
= 4607 4608
imp 4609 80
all 4610
imp 4611 80
imp 4612 80
all 4613
imp 4614 80
+ 855 979
= 1640 4616
imp 4617 80
all 4618
imp 4619 80
imp 4620 80
all 4621
imp 4622 80
* 698 17
+ 967 4624
= 4625 4608
imp 4626 80
all 4627
imp 4628 80
spec 4621 5 1228
spec 4627 1 1228
= 4625 1
+ 417 17
+ 235 4624
+ 4634 108
= 4635 1
+ 418 17
+ 123 699
+ 4638 108
= 4639 1
* 1 235
+ 4641 407
+ 928 699
= 1 4643
= 4643 1
+ 407 4641
* 5 698
+ 2500 4647
= 4648 1
+ 4641 108
+ 17 4650
+ 4647 1
+ 108 4652
+ 4647 109
= 4653 4654
spec 1426 4641 1427
spec 4655 108 4656
+ 108 4641
+ 17 4658
+ 123 4647
+ 108 4660
= 4661 109
spec 2899 4641 2900
refl 4659
law 4664
subst 4662 4658 4650 4663 4665
+ 2500 1
+ 108 124
= 4667 4668
+ 2875 1
= 4670 1423
all 4671
spec 23 17 1228
spec 4672 108 4673
spec 4669 4641 4674
subst 4649 4659 4651 4666 4675
subst 4649 4651 4642 4657 4676
+ 2500 699
= 4678 4667
* 1 698
= 701 4680
spec 63 235 1228
spec 4681 1 4682
refl 409
law 4684
subst 4679 408 4641 4683 4685
+ 1 699
= 4643 4687
spec 2899 17 2900
refl 737
law 4690
subst 4688 462 407 4689 4691
subst 4645 409 4646 4686 4692
subst 4645 4646 4642 4677 4693
subst 4644 737 4642 4694 4691
+ 4650 17
+ 4647 123
+ 4697 108
= 4698 1
+ 4641 462
+ 4647 928
= 4701 4652
refl 4700
law 4703
subst 4702 462 407 4689 4704
+ 4697 1
+ 4647 124
= 4706 4707
* 17 970
+ 4709 5
+ 4710 1
+ 4709 8
= 4711 4712
all 4713
spec 23 4641 1228
spec 4714 108 4715
spec 4708 17 4716
subst 4699 4700 4642 4705 4717
= 4639 1416
= 4638 1
= 4638 124
refl 418
law 4722
subst 4721 408 4641 4683 4723
subst 4720 4658 4650 4663 4724
refl 4637
law 4726
subst 4719 418 4650 4725 4727
subst 4640 4696 4642 4718 4728
subst 4640 4642 737 4695 4729
= 4635 1416
refl 4633
law 4732
subst 4731 417 418 1228 4733
subst 4636 4637 737 4730 4734
* 5 235
+ 4736 404
= 1 4635
+ 4736 123
+ 4739 17
* 17 698
+ 4741 235
+ 4742 108
= 4743 1
+ 4736 129
+ 4741 967
+ 4741 1
= 4746 4747
spec 2530 17 2531
refl 4745
law 4750
subst 4748 129 404 4749 4751
+ 4742 1
+ 4741 2528
= 4753 4754
* 108 970
+ 4756 5
+ 4757 1
+ 4756 8
= 4758 4759
all 4760
spec 23 4736 1228
spec 4761 123 4762
spec 4755 17 4763
subst 4744 4745 4737 4752 4764
= 4634 1
+ 123 4736
spec 2530 4736 2531
= 4634 2528
spec 4681 5 4682
refl 417
law 4771
subst 4769 405 4736 4770 4772
subst 4766 4767 4739 4768 4773
subst 4731 417 4739 4774 4733
subst 4636 4740 4737 4765 4775
subst 4738 4633 4737 4776 4733
+ 404 4736
+ 943 4741
= 4779 1
+ 17 4739
+ 108 4747
+ 4741 109
= 4782 4783
spec 1426 4736 1427
spec 4784 123 4785
+ 17 4767
+ 235 4741
+ 108 4788
= 4789 109
refl 4787
law 4791
subst 4790 4767 4739 4768 4792
+ 943 1
+ 108 2528
= 4794 4795
spec 4672 123 4673
spec 4796 4736 4797
subst 4780 4787 4781 4793 4798
subst 4780 4781 4737 4786 4799
+ 943 4624
= 4801 4794
refl 406
law 4803
subst 4802 405 4736 4770 4804
+ 1 4624
= 4625 4806
refl 736
law 4808
subst 4807 129 404 4749 4809
subst 4632 406 4778 4805 4810
subst 4632 4778 4737 4800 4811
subst 4632 4737 4633 4777 4812
subst 4632 4633 737 4735 4813
mp 738 4631 4814
intro 4815
mp 4629 4630 4816
intro 4817
mp 4623 1228 4818
intro 4819
gen 4820
mp 421 1228 4821
intro 4822
dne 4823
mp 4615 1228 4824
intro 4825
gen 4826
mp 424 1228 4827
intro 4828
dne 4829
intro 4830
gen 4831
gen 4832
gen 4833
gen 4834
mp 749 4606 4835
intro 4836
imp 3842 818
+ 236 5
+ 4839 1
= 4840 18
imp 4841 80
all 4842
imp 4843 80
imp 4844 4015
all 4845
spec 162 164 1228
spec 4846 5 4847
spec 4838 1 4848
= 3675 722
imp 4850 80
all 4851
imp 4852 80
+ 233 17
+ 4854 1
= 4855 3902
imp 4856 80
all 4857
imp 4858 80
= 4855 5
imp 4860 80
all 4861
imp 4862 80
imp 3930 4863
imp 4859 4864
+ 236 108
+ 4866 1
= 4867 17
imp 4868 80
all 4869
imp 4870 80
= 4867 5
imp 4872 80
all 4873
imp 4874 80
imp 104 4875
imp 4871 4876
all 4877
spec 121 165 1228
spec 4878 813 4879
spec 4865 8 4880
= 165 813
= 3674 1
imp 4883 4863
spec 106 165 1228
spec 4884 813 4885
s 109
= 257 4887
spec 11 17 1228
spec 4888 1 4889
mp 4882 4886 4890
mp 4853 4881 4891
mp 727 4892 1228
mp 3679 4849 4893
intro 4894
gen 4895
gen 4896
gen 4897
mp 735 4837 4898
intro 4899
imp 663 80
+ 108 699
+ 17 701
= 4902 4903
imp 4904 80
all 4905
imp 4906 80
imp 4907 80
all 4908
imp 4909 80
+ 123 1639
+ 17 979
= 4911 4912
imp 4913 80
all 4914
imp 4915 80
imp 4916 80
all 4917
imp 4918 80
imp 941 279
imp 922 4920
imp 4919 4921
+ 108 1685
= 4923 1901
imp 4924 80
all 4925
imp 4926 80
imp 4927 80
all 4928
imp 4929 80
imp 1017 100
imp 998 4931
imp 4930 4932
all 4933
spec 503 123 1228
spec 4934 5 4935
spec 4922 1 4936
= 700 4903
imp 4938 80
all 4939
imp 4940 80
imp 4941 80
all 4942
imp 4943 80
+ 235 701
= 4902 4945
imp 4946 80
all 4947
imp 4948 80
imp 4949 80
all 4950
imp 4951 80
= 4911 1997
imp 4953 80
all 4954
imp 4955 80
imp 4956 80
all 4957
imp 4958 80
= 1920 4912
imp 4960 80
all 4961
imp 4962 80
imp 4963 80
all 4964
imp 4965 80
imp 4966 4919
imp 4959 4967
= 3196 3492
imp 4969 80
all 4970
imp 4971 80
imp 4972 80
all 4973
imp 4974 80
= 3196 1901
imp 4976 80
all 4977
imp 4978 80
imp 4979 80
all 4980
imp 4981 80
imp 4930 4982
imp 4975 4983
all 4984
+ 123 1746
= 4986 1951
imp 4987 80
all 4988
imp 4989 80
imp 4990 80
all 4991
imp 4992 80
= 4986 2022
imp 4994 80
all 4995
imp 4996 80
imp 4997 80
all 4998
imp 4999 80
imp 2029 5000
imp 4993 5001
all 5002
all 5003
spec 525 123 1228
spec 5004 5 5005
spec 4985 108 5006
spec 4968 1 5007
imp 931 3074
= 942 235
imp 5010 80
all 5011
imp 5012 80
imp 5013 80
imp 941 5014
imp 5015 80
imp 937 5016
imp 5017 80
imp 5009 5018
imp 5019 80
+ 17 1639
= 5021 1997
imp 5022 80
all 5023
imp 5024 80
imp 5025 80
all 5026
imp 5027 80
imp 5020 5028
spec 3258 123 3259
spec 5029 5 5030
mp 684 5031 1228
mp 4952 5008 5032
= 4638 4903
imp 5034 80
all 5035
imp 5036 80
imp 5037 80
all 5038
imp 5039 80
= 1996 4912
imp 5041 80
all 5042
imp 5043 80
imp 5044 80
all 5045
imp 5046 80
imp 5047 4966
imp 1928 5048
= 1929 3492
imp 5050 80
all 5051
imp 5052 80
imp 5053 80
all 5054
imp 5055 80
= 1929 1901
imp 5057 80
all 5058
imp 5059 80
imp 5060 80
all 5061
imp 5062 80
imp 4930 5063
imp 5056 5064
all 5065
spec 5004 108 5005
spec 5066 17 5067
spec 5049 1 5068
mp 709 5069 1228
= 3516 702
imp 5071 80
all 5072
imp 5073 80
imp 5074 80
all 5075
imp 5076 80
+ 108 1639
= 5078 4912
imp 5079 80
all 5080
imp 5081 80
imp 5082 80
all 5083
imp 5084 80
= 5021 3472
imp 5086 80
all 5087
imp 5088 80
imp 5089 80
all 5090
imp 5091 80
imp 5085 5092
= 1909 3492
imp 5094 80
all 5095
imp 5096 80
imp 5097 80
all 5098
imp 5099 80
imp 4930 5100
all 5101
spec 452 123 1228
spec 5102 1 5103
spec 5093 17 5104
imp 931 315
= 942 123
imp 5107 80
all 5108
imp 5109 80
imp 5110 80
imp 941 5111
imp 5112 80
imp 937 5113
imp 5114 80
imp 5106 5115
imp 5116 80
= 5021 1921
imp 5118 80
all 5119
imp 5120 80
imp 5121 80
all 5122
imp 5123 80
imp 5117 5124
spec 4220 123 4221
spec 5125 1 5126
mp 697 5127 1228
mp 5077 5105 5128
mp 5040 5070 5129
mp 4944 5033 5130
mp 4910 4937 5131
mp 681 1228 1228
intro 5133
intro 5134
mp 683 1228 5135
intro 5136
dne 5137
= 0 123
imp 5139 80
= 2 235
imp 5141 80
all 5142
imp 5143 80
spec 4507 123 4508
spec 93 123 1228
mp 5144 5145 5146
subst 187 0 123 1228 4461
mp 663 1228 5148
intro 5149
mp 5140 5147 5150
mp 668 5138 5151
mp 672 1228 1228
intro 5153
intro 5154
mp 679 5152 5155
intro 5156
dne 5157
mp 672 5132 5158
mp 694 1228 1228
intro 5160
intro 5161
mp 696 1228 5162
intro 5163
dne 5164
mp 668 5165 5151
mp 271 1228 1228
intro 5167
intro 5168
mp 692 5166 5169
intro 5170
dne 5171
mp 271 5159 5172
mp 100 1228 5173
intro 5174
= 123 1
mp 685 1228 1228
intro 5177
intro 5178
mp 696 1228 5179
intro 5180
dne 5181
mp 663 5182 1228
subst 900 1 17 5183 3531
+ 235 646
+ 123 48
= 5185 5186
imp 5187 80
all 5188
imp 5189 80
imp 5190 80
all 5191
imp 5192 80
= 108 17
imp 5193 5194
imp 5194 5193
imp 5196 80
imp 5195 5197
+ 698 646
= 5199 648
imp 5200 80
all 5201
imp 5202 80
imp 5203 80
all 5204
imp 5205 80
imp 5206 5176
imp 5176 5206
imp 5208 80
imp 5207 5209
imp 5210 80
spec 661 108 1228
spec 5211 17 5212
mp 5195 1228 1228
intro 5214
intro 5215
mp 5198 5213 5216
intro 5217
dne 5218
+ 698 66
+ 235 67
= 5220 5221
imp 5222 80
all 5223
imp 5224 80
imp 5225 80
all 5226
imp 5227 80
subst 5228 123 0 1228 1228
mp 5193 5219 5229
subst 5176 17 1 5184 5230
mp 664 1228 1228
intro 5232
intro 5233
mp 683 1228 5234
intro 5235
dne 5236
mp 663 5237 1228
subst 279 108 1 5231 5238
mp 100 1228 5239
intro 5240
mp 4901 5175 5241
intro 5242
dne 5243
intro 5244
mp 710 1228 5245
= 4902 702
imp 5247 80
all 5248
imp 5249 80
imp 5250 80
all 5251
imp 5252 80
+ 108 701
= 700 5254
imp 5255 80
all 5256
imp 5257 80
imp 5258 80
all 5259
imp 5260 80
imp 4919 4966
imp 3162 5262
spec 5066 5 5067
spec 5263 17 5264
= 5021 3155
imp 5266 80
all 5267
imp 5268 80
imp 5269 80
all 5270
imp 5271 80
imp 4919 5272
spec 5102 5 5103
spec 5273 108 5274
mp 4952 5275 5032
mp 5261 5265 5276
subst 610 5 1 1228 4582
subst 5124 1 5 5278 5128
mp 5253 5277 5279
intro 5280
mp 711 5246 5281
intro 5282
intro 5283
intro 5284
gen 5285
gen 5286
gen 5287
gen 5288
gen 5289
mp 721 4900 5290
intro 5291
* 0 17
+ 123 5293
= 5294 1
= 647 1
+ 17 0
add0 17
law 5298
= 647 109
spec 49 1 1228
refl 648
law 5302
subst 5300 48 0 5301 5303
subst 5296 5297 17 5299 5304
subst 5295 648 17 5305 1228
= 1 5294
= 5294 124
spec 49 5 1228
refl 647
law 5310
subst 5308 646 0 5309 5311
subst 5295 3767 108 3773 5312
subst 5307 647 108 5313 5311
subst 5176 647 17 5306 5314
mp 5194 1228 5315
intro 5316
gen 5317
mp 651 1228 5318
intro 5319
dne 5320
mp 37 1228 5321
intro 5322
gen 5323
mp 654 1228 5324
intro 5325
dne 5326
intro 5327
mp 656 1228 5328
+ 123 646
= 5330 648
imp 5331 80
all 5332
imp 5333 80
imp 5334 80
all 5335
imp 5336 80
+ 17 646
= 5338 648
imp 5339 80
all 5340
imp 5341 80
imp 5342 80
all 5343
imp 5344 80
spec 644 0 1228
spec 5345 5 5346
subst 5337 5 1 1228 5347
intro 5348
mp 657 5329 5349
intro 5350
gen 5351
gen 5352
mp 662 5292 5353
intro 5354
+ 5 3613
+ 5 67
= 5356 5357
imp 5358 80
all 5359
imp 5360 80
spec 641 0 1228
+ 1 3607
= 5363 5363
spec 5359 0 1228
refl 5363
law 5366
mp 5364 5365 5367
intro 5368
mp 5361 5362 5369
intro 5370
gen 5371
gen 5372
mp 645 5355 5373
intro 5374
imp 3624 80
all 5376
imp 5377 80
imp 297 5378
imp 5379 80
imp 4230 5380
imp 5381 80
imp 5382 80
all 5383
imp 3630 80
all 5385
imp 5386 80
imp 587 5387
imp 5388 80
imp 583 5389
imp 5390 80
imp 5391 80
all 5392
imp 5393 80
spec 595 17 1228
spec 5394 5 5395
spec 3054 1 1228
+ 108 3613
= 5357 5398
spec 626 0 1228
= 392 1
+ 144 17
= 5402 1
* 108 0
+ 123 5404
= 1 5405
= 5405 1
= 5405 124
mul0 17
law 5409
refl 5398
law 5411
subst 5408 3613 0 5410 5412
subst 5407 3767 108 3773 5413
subst 5406 5398 108 5414 5412
= 143 235
imp 5416 80
imp 271 5417
imp 5418 80
imp 5419 80
all 5420
imp 5421 80
imp 838 5422
imp 5423 80
imp 4438 5424
imp 5425 80
imp 3086 3621
imp 5426 5427
imp 663 559
* 235 17
+ 5430 1
= 5431 698
imp 5432 80
imp 941 5433
imp 5434 80
imp 5435 80
all 5436
imp 5437 80
imp 668 5438
imp 5439 80
imp 5429 5440
imp 5441 80
imp 3113 274
imp 5442 5443
all 5444
= 566 970
imp 5446 80
imp 564 5447
imp 5448 80
imp 5449 80
all 5450
imp 5451 80
imp 297 5452
imp 5453 80
imp 560 5454
imp 5455 80
imp 4541 4526
imp 5456 5457
all 5458
all 5459
spec 608 108 1228
spec 5460 17 5461
spec 5445 1 5462
spec 5428 5 5463
mp 5382 5464 1228
mp 314 5465 1228
subst 5403 108 5398 5415 5466
+ 1349 5
= 1 5402
= 5402 42
* 1 108
= 302 5471
spec 63 17 1228
spec 5472 1 5473
refl 612
law 5475
subst 5470 67 1349 5474 5476
subst 5469 612 5468 5477 5476
+ 5 1349
spec 1229 1349 1230
= 392 25
refl 5357
law 5482
subst 5481 67 1349 5474 5483
subst 5401 5479 5468 5480 5484
subst 5401 5468 612 5478 5485
subst 5401 612 5398 5467 5486
mp 5399 5400 5487
intro 5488
mp 628 5397 5489
intro 5490
mp 3056 1228 5491
intro 5492
gen 5493
mp 5384 5396 5494
intro 5495
dne 5496
intro 5497
gen 5498
gen 5499
gen 5500
mp 635 5375 5501
intro 5502
imp 291 80
imp 832 291
+ 262 1
= 5506 235
imp 5507 80
imp 271 5508
imp 5509 80
imp 5510 80
all 5511
imp 5512 80
imp 838 5513
imp 5514 80
imp 5505 5515
imp 5516 80
imp 3086 570
imp 5517 5518
imp 838 5519
imp 3113 277
imp 5442 5521
imp 668 5522
all 5523
imp 4541 4529
imp 5456 5525
imp 297 5526
all 5527
all 5528
spec 602 108 1228
spec 5529 17 5530
spec 5524 5 5531
spec 5520 1 5532
= 0 17
imp 5534 80
= 2 108
imp 5536 80
all 5537
imp 5538 80
spec 4507 17 4508
spec 93 17 1228
mp 5539 5540 5541
subst 187 0 17 1228 4461
mp 291 1228 5543
intro 5544
mp 5535 5542 5545
mp 297 5533 5546
mp 577 5547 1228
mp 332 5548 1228
mp 340 1228 1228
intro 5550
intro 5551
mp 342 5549 5552
intro 5553
dne 5554
mp 340 1228 5555
intro 5556
+ 565 5
= 5558 1
mp 316 1228 1228
intro 5560
intro 5561
mp 331 1228 5562
intro 5563
dne 5564
mp 291 5565 1228
spec 3 1 1228
= 5558 13
= 565 1
= 565 1349
subst 5570 17 0 1228 2249
subst 5569 646 0 5309 5571
refl 339
law 5573
subst 5568 66 0 5572 5574
subst 5559 2 1 5567 5575
subst 5559 1 108 5566 5576
mp 340 1228 5577
intro 5578
mp 5504 5557 5579
intro 5580
dne 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
mp 609 5503 5588
intro 5589
mp 574 1228 1228
intro 5591
intro 5592
mp 576 1228 5593
intro 5594
dne 5595
mp 297 5596 1228
= 5558 123
imp 5598 80
imp 861 5599
imp 5600 80
imp 261 3560
imp 5602 80
+ 2213 1
= 5604 698
imp 5605 80
imp 941 5606
imp 5607 80
imp 3061 80
imp 2897 5609
+ 262 5
= 5611 235
imp 5612 80
imp 672 5613
imp 5614 80
+ 2213 17
= 5616 698
imp 5617 80
imp 922 5618
imp 5619 80
+ 405 1
= 5621 698
imp 5622 80
imp 941 5623
imp 5624 80
= 123 5
imp 5626 280
imp 5627 80
imp 5625 5628
imp 5620 5629
= 234 970
imp 5631 80
all 5632
imp 5633 80
* 698 235
+ 5635 108
= 5636 970
imp 5637 80
imp 5634 5638
imp 5639 80
+ 699 1
= 5641 970
imp 5642 80
imp 1017 5643
imp 5644 80
= 235 5
imp 2897 80
imp 5646 5647
imp 5648 80
imp 5645 5649
imp 5640 5650
all 5651
* 970 698
+ 5653 17
= 5654 1684
imp 5655 80
imp 2291 5656
imp 5657 80
= 2821 1684
imp 5659 80
imp 1731 5660
imp 5661 80
= 698 5
imp 5663 280
imp 5664 80
imp 5662 5665
imp 5658 5666
all 5667
all 5668
= 257 1745
imp 5670 80
all 5671
imp 5672 80
* 1684 108
+ 5674 17
= 5675 1745
imp 5676 80
imp 5673 5677
imp 5678 80
+ 1685 1
= 5680 1745
imp 5681 80
imp 1792 5682
imp 5683 80
imp 5684 282
imp 5679 5685
all 5686
all 5687
all 5688
= 263 1806
imp 5690 80
imp 261 5691
imp 5692 80
= 273 1806
imp 5694 80
imp 271 5695
imp 5696 80
imp 5697 282
imp 5693 5698
all 5699
all 5700
all 5701
all 5702
spec 289 235 1228
spec 5703 123 5704
spec 5689 108 5705
spec 5669 5 5706
spec 5652 1 5707
spec 5630 17 5708
mp 5615 5709 1228
mp 5603 5710 1228
mp 3061 1228 1228
intro 5712
intro 5713
mp 5610 5711 5714
intro 5715
dne 5716
subst 5608 5 17 5717 1228
intro 5718
mp 261 1228 1228
mp 3559 5720 1228
intro 5721
mp 5603 5719 5722
mp 267 1228 5723
intro 5724
gen 5725
mp 3561 1228 5726
intro 5727
dne 5728
intro 5729
mp 3562 1228 1228
intro 5731
intro 5732
mp 3564 1228 5733
intro 5734
dne 5735
mp 3562 5730 5736
intro 5737
mp 861 1228 1228
intro 5739
intro 5740
mp 3564 1228 5741
intro 5742
dne 5743
mp 861 5738 5744
intro 5745
mp 3566 1228 1228
intro 5747
intro 5748
mp 3568 1228 5749
intro 5750
dne 5751
mp 838 5752 1228
mp 3565 5746 5753
intro 5754
mp 567 1228 1228
intro 5756
intro 5757
mp 569 1228 5758
intro 5759
dne 5760
mp 567 5755 5761
intro 5762
mp 564 1228 1228
intro 5764
intro 5765
mp 569 1228 5766
intro 5767
dne 5768
mp 564 5763 5769
intro 5770
mp 570 5771 1228
mp 5601 1228 5772
intro 5773
gen 5774
mp 572 5597 5775
intro 5776
dne 5777
intro 5778
intro 5779
intro 5780
gen 5781
gen 5782
gen 5783
gen 5784
mp 603 5590 5785
intro 5786
imp 5384 80
imp 277 80
all 5789
imp 5790 80
imp 838 5791
imp 5792 80
imp 4249 5793
imp 5794 80
imp 5795 80
all 5796
imp 5797 80
spec 5796 5 1228
imp 570 5517
imp 277 5442
all 5801
imp 4529 5456
all 5803
all 5804
spec 581 108 1228
spec 5805 17 5806
spec 5802 5 5807
spec 5800 1 5808
mp 343 5809 1228
mp 577 5799 5810
intro 5811
mp 5798 1228 5812
intro 5813
gen 5814
mp 551 1228 5815
intro 5816
dne 5817
mp 5788 1228 5818
intro 5819
gen 5820
mp 554 4515 5821
intro 5822
dne 5823
mp 594 1228 5824
intro 5825
imp 187 4411
+ 3607 1
= 5828 17
imp 5829 80
imp 215 5830
imp 5831 80
imp 5832 80
all 5833
imp 5834 80
imp 230 5835
imp 5836 80
imp 5827 5837
imp 5838 80
spec 592 0 1228
mp 5827 1228 4462
mp 5836 5841 4593
intro 5842
mp 5839 5840 5843
intro 5844
mp 594 1228 5845
intro 5846
mp 188 5826 5847
intro 5848
dne 5849
gen 5850
gen 5851
mp 596 5787 5852
intro 5853
spec 4585 17 4586
= 226 164
imp 5856 80
all 5857
imp 5858 80
imp 182 230
imp 5859 5860
imp 104 230
imp 587 5862
all 5863
spec 121 51 1228
spec 5864 189 5865
spec 5861 17 5866
mp 530 5867 4100
mp 320 1228 1228
intro 5869
intro 5870
mp 342 1228 5871
intro 5872
dne 5873
mp 320 5868 5874
mp 297 5855 5875
refl 17
law 5877
subst 315 17 0 1228 5878
mp 5534 5876 5879
intro 5880
dne 5881
intro 5882
mp 560 1228 5883
spec 571 1 1228
mp 343 5885 1228
intro 5886
intro 5887
mp 574 5884 5888
intro 5889
intro 5890
gen 5891
gen 5892
gen 5893
gen 5894
mp 582 5854 5895
intro 5896
spec 231 1 1228
mp 230 5898 1228
imp 5378 80
all 5900
imp 5901 80
imp 5387 80
all 5903
imp 5904 80
subst 610 5 189 1228 4582
= 7 164
imp 5907 80
all 5908
imp 5909 80
* 164 1
+ 5911 5
= 5912 123
imp 5913 80
all 5914
imp 5915 80
imp 5916 80
imp 5910 5917
imp 5918 80
imp 5919 80
all 5920
spec 548 1 1228
spec 547 17 5922
= 7 233
imp 5924 80
all 5925
imp 5926 80
* 256 5
+ 5928 1
= 5929 235
imp 5930 80
imp 5927 5931
imp 5932 80
imp 5933 80
all 5934
imp 5935 80
imp 5936 80
all 5937
imp 5938 80
= 7 236
imp 5940 80
all 5941
imp 5942 80
+ 241 1
= 5944 698
imp 5945 80
imp 5943 5946
imp 5947 80
imp 5948 80
all 5949
imp 5950 80
imp 5951 80
all 5952
imp 5953 80
spec 5952 1 1228
= 165 256
imp 5956 80
all 5957
imp 5958 80
imp 5959 5914
imp 5960 80
spec 5934 5 1228
mp 5959 1228 1228
mp 5913 5963 1228
intro 5964
mp 5961 5962 5965
intro 5966
mp 5936 5955 5967
intro 5968
mp 5954 1228 5969
intro 5970
gen 5971
mp 5915 1228 5972
intro 5973
dne 5974
intro 5975
mp 5916 1228 1228
intro 5977
intro 5978
mp 5918 1228 5979
intro 5980
dne 5981
mp 5916 5976 5982
intro 5983
mp 5910 1228 1228
intro 5985
intro 5986
mp 5918 1228 5987
intro 5988
dne 5989
mp 5910 5984 5990
intro 5991
mp 5919 5992 1228
mp 5939 1228 5993
intro 5994
gen 5995
mp 5921 5923 5996
intro 5997
dne 5998
subst 5905 189 5 5906 5999
mp 5902 1228 6000
intro 6001
gen 6002
mp 192 5899 6003
intro 6004
dne 6005
intro 6006
gen 6007
gen 6008
mp 558 5897 6009
intro 6010
= 537 164
imp 6012 80
all 6013
imp 6014 80
imp 6015 80
imp 535 6016
imp 6017 80
imp 6018 80
all 6019
imp 6020 80
imp 547 6021
all 6022
= 5912 0
imp 6024 80
all 6025
imp 6026 80
imp 6027 80
imp 5910 6028
imp 6029 80
imp 6030 80
all 6031
imp 6032 80
ind 547
+ 55 0
= 6035 0
imp 6036 80
all 6037
imp 6038 80
imp 6039 80
imp 530 6040
imp 6041 80
spec 6031 0 1228
spec 530 1 1228
mp 530 1228 6044
* 189 0
+ 6046 0
= 6047 0
spec 6037 0 1228
* 6 0
+ 6050 0
= 6051 1
mul0 189
law 6053
add0 6046
law 6055
subst 6052 6046 0 6054 6056
mp 6048 6049 6057
intro 6058
mp 6039 6045 6059
intro 6060
mp 6042 6043 6061
intro 6062
mp 6033 6034 6063
+ 244 5
= 6065 256
imp 6066 80
all 6067
imp 6068 80
imp 6069 80
imp 5927 6070
imp 6071 80
imp 6072 80
all 6073
imp 6074 80
mp 541 1228 1228
intro 6076
intro 6077
mp 543 1228 6078
intro 6079
dne 6080
* 236 1
+ 6082 5
= 6083 233
imp 6084 80
all 6085
imp 6086 80
imp 6087 80
imp 5943 6088
imp 6089 80
imp 6090 80
all 6091
imp 6092 80
= 6 256
imp 6094 80
= 4105 233
imp 6096 80
all 6097
imp 6098 80
+ 244 164
= 6100 256
imp 6101 80
all 6102
imp 6103 80
imp 6104 80
imp 6099 6105
imp 6106 80
spec 6091 6 1228
= 165 233
imp 6109 80
all 6110
imp 6111 80
= 164 1
imp 6113 80
s 256
+ 6115 1
= 6116 5
imp 6117 80
all 6118
imp 6119 80
imp 6114 6120
imp 801 6121
spec 206 6 1228
spec 6122 256 6123
mp 6112 6124 1228
mp 6095 6125 1228
mp 6099 1228 6126
+ 536 6
= 6128 164
spec 6102 1 1228
+ 241 164
= 6131 1
s 537
+ 241 17
s 6134
= 6135 189
refl 6133
law 6137
subst 6136 537 17 1228 6138
addS 536 5
law 6140
subst 6132 6133 164 6139 6141
mp 6129 6130 6142
intro 6143
mp 6104 6127 6144
intro 6145
mp 6107 6108 6146
intro 6147
mp 6093 1228 6148
intro 6149
= 226 233
imp 6151 80
all 6152
imp 6153 80
+ 244 0
= 6155 256
imp 6156 80
all 6157
imp 6158 80
imp 6159 80
imp 6154 6160
imp 6161 80
spec 6091 0 1228
spec 530 108 1228
mp 6154 1228 6164
* 256 189
+ 6166 0
= 6167 164
spec 6157 189 1228
* 233 6
+ 6170 0
= 6171 1
+ 536 256
+ 241 233
= 6174 1
+ 61 1
+ 61 164
= 6176 6177
= 1 233
= 1 164
refl 6
law 6181
subst 6180 6 256 1228 6182
refl 256
law 6184
subst 6179 256 6 6183 6185
+ 55 6
refl 6187
law 6188
subst 6178 6 256 6186 6189
subst 6175 6128 164 6142 6190
mulS 256 1
law 6192
add0 6166
law 6194
subst 6172 6166 6173 6193 6195
subst 6172 6173 164 6191 6196
mp 6168 6169 6197
intro 6198
mp 6159 6165 6199
intro 6200
mp 6162 6163 6201
intro 6202
mp 6093 1228 6203
intro 6204
mp 6095 6150 6205
intro 6206
dne 6207
mp 6093 1228 6208
intro 6209
gen 6210
mp 540 6081 6211
intro 6212
dne 6213
intro 6214
mp 535 1228 1228
intro 6216
intro 6217
mp 543 1228 6218
intro 6219
dne 6220
mp 535 6215 6221
mp 6075 1228 6222
intro 6223
gen 6224
mp 546 1228 6225
intro 6226
dne 6227
intro 6228
gen 6229
mp 6023 6064 6230
gen 6231
mp 549 6011 6232
intro 6233
mp 531 6234 4101
intro 6235
= 1996 3155
imp 6237 80
all 6238
imp 6239 80
imp 6240 80
all 6241
+ 235 1687
= 1929 6243
imp 6244 80
all 6245
imp 6246 80
imp 6247 80
all 6248
imp 6249 80
+ 698 1748
= 1950 6251
imp 6252 80
all 6253
imp 6254 80
imp 6255 80
all 6256
imp 6257 80
* 1684 129
+ 970 6259
= 6260 6243
imp 6261 80
all 6262
imp 6263 80
spec 6256 131 1228
* 970 131
+ 698 6266
* 970 25
+ 123 6268
= 6267 6269
spec 6262 25 1228
= 6260 1
* 970 108
+ 698 6273
+ 6274 1639
* 1684 123
+ 970 6276
* 1684 17
+ 6277 6278
= 6279 1
* 970 17
+ 235 6281
+ 6282 1639
+ 698 5674
+ 6284 6278
= 6285 1
+ 1996 6281
+ 698 6278
+ 6288 5674
= 6289 1
+ 3155 6281
+ 3196 5674
= 6292 1
* 1 970
+ 4709 123
+ 6294 6295
* 1684 131
+ 235 6297
= 1 6298
= 6298 1
+ 6294 4709
+ 123 6301
* 5 1684
* 108 1684
+ 6303 6304
+ 235 6305
= 6306 1
+ 123 4709
+ 6294 6308
+ 235 6304
+ 6303 6310
+ 6303 1
= 6311 6312
spec 2530 4709 2531
refl 6309
law 6315
subst 6313 6308 6295 6314 6316
+ 235 6312
+ 6303 2528
= 6318 6319
+ 698 8
+ 5 2507
= 6321 6322
all 6323
spec 34 123 1228
spec 6324 6294 6325
spec 6320 4709 6326
subst 6307 6309 6296 6317 6327
= 6298 2528
= 6297 1
* 970 42
* 1684 489
= 6332 1
+ 979 6281
+ 1685 5674
= 6335 1
+ 6294 6281
+ 6303 5674
= 6338 6312
* 1 1684
= 1687 6340
spec 63 970 1228
spec 6341 17 6342
refl 6337
law 6344
subst 6339 6281 4709 6343 6345
+ 1 5674
= 6335 6347
spec 6341 1 6342
refl 6334
law 6350
subst 6348 979 6294 6349 6351
subst 6336 6337 6301 6346 6352
* 1684 8
+ 1685 1687
= 6354 6355
* 1745 8
+ 1746 1748
= 6357 6358
all 6359
spec 71 970 1228
spec 6360 1 6361
spec 6356 17 6362
subst 6333 6334 6301 6353 6363
= 6297 1687
refl 6268
law 6366
subst 6365 25 42 1444 6367
subst 6330 6331 6301 6364 6368
refl 6269
law 6370
subst 6329 6268 6301 6369 6371
subst 6300 6302 6296 6328 6372
subst 6299 6269 6296 6373 6371
+ 6294 123
+ 6375 4709
+ 6303 235
+ 6377 6304
= 6378 1
+ 6377 1
= 6380 6319
* 17 1745
+ 6382 5
+ 6383 1
+ 6382 8
= 6384 6385
all 6386
spec 23 6294 1228
spec 6387 123 6388
spec 6381 4709 6389
subst 6379 6309 6296 6317 6390
+ 6375 6281
+ 6377 5674
= 6393 6380
refl 6392
law 6395
subst 6394 6281 4709 6343 6396
= 6292 6347
= 3196 1
+ 123 6294
spec 2530 6294 2531
= 3196 2528
refl 3155
law 6403
subst 6402 979 6294 6349 6404
subst 6399 6400 6375 6401 6405
refl 6291
law 6407
subst 6398 3155 6375 6406 6408
subst 6293 6392 6376 6397 6409
subst 6293 6376 6296 6391 6410
subst 6293 6296 6269 6374 6411
= 6289 6347
refl 6287
law 6414
subst 6413 1996 3155 1228 6415
subst 6290 6291 6269 6412 6416
* 5 970
+ 4709 235
+ 6418 6419
= 1 6289
+ 6418 235
+ 6422 4709
* 17 1684
+ 6424 698
+ 6425 6304
= 6426 1
+ 235 4709
+ 6418 6428
+ 698 6304
+ 6424 6430
+ 6424 1
= 6431 6432
spec 2509 4709 2510
refl 6429
law 6435
subst 6433 6428 6419 6434 6436
+ 6425 1
+ 6424 2507
= 6438 6439
* 108 1745
+ 6441 5
+ 6442 1
+ 6441 8
= 6443 6444
all 6445
spec 23 6418 1228
spec 6446 235 6447
spec 6440 4709 6448
subst 6427 6429 6420 6437 6449
+ 6422 6281
+ 6425 5674
= 6452 6438
refl 6451
law 6454
subst 6453 6281 4709 6343 6455
= 6288 1
+ 235 6418
spec 2509 6418 2510
= 6288 2507
spec 6341 5 6342
refl 1996
law 6462
subst 6460 1639 6418 6461 6463
subst 6457 6458 6422 6459 6464
subst 6413 1996 6422 6465 6415
subst 6290 6451 6423 6456 6466
subst 6290 6423 6420 6450 6467
subst 6421 6287 6420 6468 6415
+ 6419 6418
+ 6304 698
+ 6471 6424
= 6472 1
+ 4709 6422
+ 6304 6432
+ 6304 1
+ 6424 6476
= 6475 6477
* 123 1745
+ 6479 8
+ 6479 1
+ 5 6481
= 6480 6482
all 6483
spec 34 4709 1228
spec 6484 6418 6485
spec 6478 235 6486
+ 4709 6458
+ 698 6424
+ 6304 6489
= 6490 6476
refl 6488
law 6492
subst 6491 6458 6422 6459 6493
+ 6471 1
+ 6304 2507
= 6495 6496
+ 6479 5
+ 6498 1
= 6499 6480
all 6500
spec 23 4709 1228
spec 6501 235 6502
spec 6497 6418 6503
subst 6473 6488 6474 6494 6504
subst 6473 6474 6420 6487 6505
+ 6419 1639
+ 6471 6278
= 6508 6495
refl 6507
law 6510
subst 6509 1639 6418 6461 6511
+ 1 6278
= 6285 6513
= 6284 1
= 6284 2507
refl 6282
law 6517
subst 6516 6281 4709 6343 6518
subst 6515 6428 6419 6434 6519
refl 6283
law 6521
subst 6514 6282 6419 6520 6522
subst 6286 6507 6470 6512 6523
subst 6286 6470 6420 6506 6524
subst 6286 6420 6287 6469 6525
subst 6286 6287 6269 6417 6526
= 6279 6513
refl 6275
law 6529
subst 6528 6274 6282 1228 6530
subst 6280 6283 6269 6527 6531
+ 4756 698
+ 6418 6533
= 1 6279
+ 6533 6418
* 123 1684
+ 6537 970
+ 6538 6424
= 6539 1
+ 6418 698
+ 4756 6541
+ 6537 6432
+ 6537 1
+ 6424 6544
= 6543 6545
* 235 1745
+ 6547 8
+ 6547 1
+ 5 6549
= 6548 6550
all 6551
spec 34 4756 1228
spec 6552 6418 6553
spec 6546 698 6554
+ 698 6418
+ 4756 6556
+ 970 6424
+ 6537 6558
= 6559 6544
+ 1 970
= 2519 6561
spec 15 698 1228
spec 6562 6418 6563
refl 6557
law 6565
subst 6560 6556 6541 6564 6566
+ 6538 1
+ 6537 2519
= 6568 6569
+ 6547 5
+ 6571 1
= 6572 6548
all 6573
spec 23 4756 1228
spec 6574 698 6575
spec 6570 6418 6576
subst 6540 6557 6542 6567 6577
subst 6540 6542 6534 6555 6578
+ 6533 1639
+ 6538 6278
= 6581 6568
refl 6580
law 6583
subst 6582 1639 6418 6461 6584
= 6277 1
+ 698 4756
spec 6562 4756 6563
= 6277 2519
spec 6341 108 6342
refl 6274
law 6591
subst 6589 6273 4756 6590 6592
subst 6586 6587 6533 6588 6593
subst 6528 6274 6533 6594 6530
subst 6280 6580 6536 6585 6595
subst 6280 6536 6534 6579 6596
subst 6535 6275 6534 6597 6530
+ 6418 4756
+ 698 6599
+ 6424 6537
+ 970 6601
= 6602 1
+ 6418 6587
+ 970 6537
+ 6424 6605
= 6606 6432
refl 6604
law 6608
subst 6607 6587 6533 6588 6609
+ 970 6432
+ 6424 2519
= 6611 6612
+ 1684 8
+ 1684 1
+ 5 6615
= 6614 6616
all 6617
spec 34 698 1228
spec 6618 6418 6619
spec 6613 4756 6620
subst 6603 6604 6534 6610 6621
= 6260 2519
= 6259 1
* 970 489
* 1684 404
= 6626 1
+ 1639 6273
+ 6278 6276
= 6629 1
+ 6418 6273
+ 6424 6276
= 6632 6432
refl 6631
law 6634
subst 6633 6273 4756 6590 6635
+ 1 6276
= 6629 6637
refl 6628
law 6639
subst 6638 1639 6418 6461 6640
subst 6630 6631 6599 6636 6641
* 1684 25
+ 6278 1687
= 6643 6644
spec 6360 5 6361
spec 6645 108 6646
subst 6627 6628 6599 6642 6647
= 6259 1687
refl 6266
law 6650
subst 6649 131 489 2901 6651
subst 6624 6625 6599 6648 6652
refl 6267
law 6654
subst 6623 6266 6599 6653 6655
subst 6272 6600 6534 6622 6656
subst 6272 6534 6275 6598 6657
subst 6272 6275 6269 6532 6658
mp 6270 6271 6659
intro 6660
mp 6264 6265 6661
intro 6662
mp 6258 1228 6663
intro 6664
gen 6665
mp 6239 1228 6666
intro 6667
dne 6668
mp 6250 1228 6669
intro 6670
gen 6671
mp 6242 1228 6672
intro 6673
dne 6674
mp 3162 1228 6675
intro 6676
gen 6677
mp 421 1228 6678
intro 6679
dne 6680
mp 5261 1228 6681
intro 6682
gen 6683
mp 424 1228 6684
intro 6685
dne 6686
intro 6687
intro 6688
gen 6689
gen 6690
gen 6691
gen 6692
mp 526 6236 6693
intro 6694
= 257 2984
imp 6696 80
all 6697
imp 6698 80
imp 6699 117
imp 520 6700
= 165 3020
imp 6702 80
all 6703
imp 6704 80
imp 6705 104
imp 4910 6706
all 6707
spec 497 17 1228
spec 6708 5 6709
spec 6701 1 6710
mp 440 6711 1228
= 109 489
imp 6713 80
all 6714
imp 6715 80
imp 4044 801
imp 842 6717
spec 2859 17 2860
spec 6718 42 6719
mp 301 6720 1228
spec 6714 1 1228
mp 1229 6722 1444
intro 6723
mp 6716 6721 6724
mp 493 6712 6725
mp 104 4143 6726
= 7 407
imp 6728 80
all 6729
imp 6730 80
= 165 2984
imp 6732 80
all 6733
imp 6734 80
imp 6735 104
imp 513 6736
spec 6708 1 6709
spec 6737 5 6738
+ 123 408
= 3228 6740
imp 6741 80
all 6742
imp 6743 80
imp 6744 80
all 6745
imp 6746 80
imp 520 6747
= 3516 5254
imp 6749 80
all 6750
imp 6751 80
imp 6752 80
all 6753
imp 6754 80
imp 4910 6755
all 6756
spec 452 17 1228
spec 6757 5 6758
spec 6748 1 6759
mp 440 6760 1228
mp 449 6739 6761
= 109 407
imp 6763 80
all 6764
imp 6765 80
imp 4044 182
imp 861 6767
imp 104 801
imp 731 6769
all 6770
spec 121 189 1228
spec 6771 17 6772
spec 6768 1242 6773
mp 320 6774 1228
= 18 1242
spec 6764 5 1228
mp 6776 6777 1419
intro 6778
mp 6766 6775 6779
mp 6731 6762 6780
mp 200 6727 6781
intro 6782
intro 6783
intro 6784
gen 6785
gen 6786
gen 6787
mp 504 6695 6788
intro 6789
= 165 17
imp 6791 80
all 6792
imp 6793 80
spec 177 5 1228
+ 489 1
= 6796 17
imp 6797 80
all 6798
imp 6799 80
= 257 404
imp 6801 80
all 6802
imp 6803 80
= 2965 5
imp 6805 80
all 6806
imp 6807 80
imp 6808 801
imp 6804 6809
spec 2859 42 2860
spec 6810 5 6811
mp 493 6812 1228
imp 182 6808
imp 513 6814
+ 3460 1
= 6816 5
imp 6817 80
all 6818
imp 6819 80
imp 182 6820
imp 4910 6821
all 6822
spec 487 17 1228
spec 6823 1 6824
spec 6815 5 6825
mp 449 6826 6761
imp 117 80
imp 6828 320
spec 217 5 1228
spec 6829 1 6830
mp 196 6831 1228
mp 215 6827 6832
mp 6800 6813 6833
mp 6794 6795 6834
intro 6835
dne 6836
intro 6837
intro 6838
gen 6839
gen 6840
gen 6841
mp 498 6790 6842
intro 6843
= 4667 17
imp 6845 80
all 6846
imp 6847 80
= 155 17
imp 6849 80
all 6850
imp 6851 80
= 4667 131
imp 6853 80
all 6854
imp 6855 80
= 3001 129
imp 6857 80
all 6858
imp 6859 80
= 3001 5
imp 6861 80
all 6862
imp 6863 80
imp 3850 6864
imp 6860 6865
+ 235 698
+ 6867 1
= 6868 17
imp 6869 80
all 6870
imp 6871 80
= 6868 5
imp 6873 80
all 6874
imp 6875 80
imp 104 6876
imp 6872 6877
all 6878
spec 121 407 1228
spec 6879 25 6880
spec 6866 5 6881
= 109 108
imp 6883 80
all 6884
imp 6885 80
= 124 123
imp 6887 80
all 6888
imp 6889 80
= 2528 5
imp 6891 80
all 6892
imp 6893 80
= 3001 2875
imp 6895 80
all 6896
imp 6897 80
imp 6894 6898
imp 6890 6899
= 2528 235
imp 6901 80
all 6902
imp 6903 80
+ 875 1
= 6905 2543
imp 6906 80
all 6907
imp 6908 80
imp 104 6909
imp 6904 6910
all 6911
= 2507 108
imp 6913 80
all 6914
imp 6915 80
+ 1940 1
= 6917 131
imp 6918 80
all 6919
imp 6920 80
imp 104 6921
imp 6916 6922
all 6923
all 6924
spec 140 17 1228
spec 6925 17 6926
spec 6912 108 6927
spec 6900 1 6928
spec 88 17 1228
mp 6886 6929 6930
= 408 5
imp 6932 80
all 6933
imp 6934 80
imp 188 6894
imp 6935 6936
spec 362 108 1228
spec 6937 1 6938
+ 129 408
= 417 6940
imp 6941 80
all 6942
imp 6943 80
imp 6944 80
all 6945
imp 6946 80
imp 6947 4382
imp 4382 6947
imp 6949 80
imp 6948 6950
+ 875 701
= 700 6952
imp 6953 80
all 6954
imp 6955 80
imp 6956 80
all 6957
imp 6958 80
imp 6959 6935
imp 6935 6959
imp 6961 80
imp 6960 6962
imp 6963 80
+ 462 979
= 5078 6965
imp 6966 80
all 6967
imp 6968 80
imp 6969 80
all 6970
imp 6971 80
= 701 5
imp 6973 80
all 6974
imp 6975 80
imp 6972 6976
imp 6976 6972
imp 6978 80
imp 6977 6979
imp 6980 80
all 6981
spec 477 108 1228
spec 6982 17 6983
spec 6964 1 6984
mp 6948 1228 1228
intro 6986
intro 6987
mp 6951 6985 6988
intro 6989
dne 6990
refl 25
law 6992
subst 1078 25 5 1228 6993
subst 4944 5 25 6994 1228
mp 6947 6991 6995
mp 4382 6939 6996
mp 188 6997 1228
mp 4044 6931 6998
mp 6856 6882 6999
= 131 1
imp 7001 3850
spec 106 25 1228
spec 7002 5 7003
mp 101 7004 1228
mp 6852 7000 7005
intro 7006
imp 2856 5647
spec 185 17 1228
spec 7008 5 7009
mp 731 7010 1228
= 3767 1
= 3767 109
refl 5297
law 7014
subst 7013 0 1 4589 7015
subst 7012 25 5 1228 7016
= 1 3767
subst 7018 5297 17 5299 7015
subst 2897 5297 5 7017 7019
mp 37 7011 7020
intro 7021
mp 188 7007 7022
mp 6848 1228 7023
intro 7024
gen 7025
mp 103 4053 7026
intro 7027
dne 7028
intro 7029
intro 7030
gen 7031
gen 7032
gen 7033
mp 488 6844 7034
intro 7035
imp 4389 4382
spec 402 17 1228
spec 7037 1 7038
+ 462 272
+ 3767 432
= 7040 7041
imp 7042 80
all 7043
imp 7044 80
imp 7045 80
all 7046
imp 7047 80
+ 407 405
+ 5297 408
= 7049 7050
imp 7051 80
all 7052
imp 7053 80
imp 7054 80
all 7055
imp 7056 80
= 505 4277
imp 7058 80
all 7059
imp 7060 80
imp 7061 80
all 7062
imp 7063 80
imp 7057 7064
+ 404 699
+ 407 701
= 7066 7067
imp 7068 80
all 7069
imp 7070 80
imp 7071 80
all 7072
imp 7073 80
= 4638 5254
imp 7075 80
all 7076
imp 7077 80
imp 7078 80
all 7079
imp 7080 80
imp 7074 7081
all 7082
+ 404 1639
= 7084 3482
imp 7085 80
all 7086
imp 7087 80
imp 7088 80
all 7089
imp 7090 80
= 4911 3472
imp 7092 80
all 7093
imp 7094 80
imp 7095 80
all 7096
imp 7097 80
imp 7091 7098
all 7099
all 7100
spec 429 17 1228
spec 7101 1 7102
spec 7083 0 7103
spec 7065 5 7104
+ 928 405
= 7106 506
imp 7107 80
all 7108
imp 7109 80
imp 7110 80
all 7111
imp 7112 80
= 1 5297
add0 5
law 7115
refl 1320
law 7117
subst 7114 1320 5 7116 7118
spec 6748 8 6759
mp 470 7120 1228
subst 6747 8 8 2262 7121
subst 7113 5 1320 7119 7122
mp 7048 7105 7123
mp 4167 7039 7124
intro 7125
mp 471 1228 7126
= 7040 442
imp 7128 80
all 7129
imp 7130 80
imp 7131 80
all 7132
imp 7133 80
+ 928 408
= 3228 7135
imp 7136 80
all 7137
imp 7138 80
imp 7139 80
all 7140
imp 7141 80
imp 7113 7142
spec 6757 8 6758
spec 7143 5 7144
+ 3769 408
= 3228 7146
imp 7147 80
all 7148
imp 7149 80
imp 7150 80
all 7151
imp 7152 80
imp 7064 7057
imp 7081 7074
all 7155
imp 7098 7091
all 7157
all 7158
spec 457 17 1228
spec 7159 1 7160
spec 7156 0 7161
spec 7154 5 7162
spec 4390 1 4391
mp 381 7164 1228
mp 4167 7163 7165
subst 7153 8 8 2262 7166
subst 7113 1320 5 7116 7167
mp 7134 7145 7168
intro 7169
mp 472 7127 7170
intro 7171
gen 7172
gen 7173
gen 7174
mp 478 7036 7175
intro 7176
= 431 4160
imp 7178 80
all 7179
imp 7180 80
imp 7181 80
all 7182
imp 7183 80
+ 17 5404
= 7185 393
imp 7186 80
all 7187
imp 7188 80
spec 7182 0 1228
+ 0 67
= 5356 7191
spec 7187 1 1228
= 7185 1
= 144 1
+ 0 144
= 1 7196
= 7196 1
+ 0 1349
spec 3 1349 1228
= 7196 2
refl 7191
law 7202
subst 7201 67 1349 5474 7203
subst 7198 7199 1349 7200 7204
subst 7197 7191 1349 7205 7203
subst 7195 1349 7191 7206 5474
= 1 144
refl 67
law 7209
subst 7208 67 5 1228 7210
subst 279 67 7191 7207 7211
= 7185 25
refl 5356
law 7214
subst 7213 3613 0 5410 7215
subst 7194 1320 5 7116 7216
subst 7194 5 7191 7212 7217
mp 7192 7193 7218
intro 7219
mp 7189 7190 7220
intro 7221
mp 7184 1228 7222
intro 7223
gen 7224
mp 358 1228 7225
intro 7226
dne 7227
intro 7228
gen 7229
gen 7230
mp 461 7177 7231
intro 7232
+ 943 699
+ 2500 701
= 7234 7235
imp 7236 80
all 7237
imp 7238 80
imp 7239 80
all 7240
imp 7241 80
+ 2271 1639
+ 2497 979
= 7243 7244
imp 7245 80
all 7246
imp 7247 80
imp 7248 80
all 7249
imp 7250 80
= 4801 7235
imp 7252 80
all 7253
imp 7254 80
spec 7249 5 1228
spec 7253 1 1228
= 4801 1
+ 17 417
+ 108 4634
= 7260 1
+ 17 418
+ 108 4638
= 7263 1
= 1 4678
= 4678 1
subst 7266 4646 4642 4677 4686
subst 7265 409 4642 7267 4685
= 7263 109
refl 7262
law 7270
subst 7269 418 4650 4725 7271
subst 7264 4651 4642 4657 7272
subst 7264 4642 409 7268 7273
= 7260 109
refl 7259
law 7276
subst 7275 417 418 1228 7277
subst 7261 7262 409 7274 7278
= 1 7260
subst 7275 417 4739 4774 7277
subst 7261 4781 4737 4786 7281
subst 7280 7259 4737 7282 7277
subst 7258 4778 4737 4800 4805
subst 7258 4737 7259 7283 7284
subst 7258 7259 409 7279 7285
mp 410 7257 7286
intro 7287
mp 7255 7256 7288
intro 7289
mp 7251 1228 7290
intro 7291
gen 7292
mp 421 1228 7293
intro 7294
dne 7295
mp 7242 1228 7296
intro 7297
gen 7298
mp 424 1228 7299
intro 7300
dne 7301
intro 7302
gen 7303
gen 7304
gen 7305
gen 7306
mp 458 7233 7307
intro 7308
= 505 6740
imp 7310 80
all 7311
imp 7312 80
imp 7313 80
all 7314
imp 7315 80
= 4638 4945
imp 7317 80
all 7318
imp 7319 80
imp 7320 80
all 7321
imp 7322 80
spec 7321 1 1228
= 433 431
spec 7311 5 1228
+ 123 5430
= 1 7327
refl 431
law 7329
subst 7328 431 433 1228 7330
mp 7325 7326 7331
intro 7332
mp 7313 7324 7333
intro 7334
mp 7323 1228 7335
intro 7336
gen 7337
mp 436 1228 7338
intro 7339
dne 7340
mp 7316 1228 7341
intro 7342
gen 7343
mp 439 1228 7344
intro 7345
dne 7346
intro 7347
gen 7348
gen 7349
gen 7350
mp 453 7309 7351
intro 7352
= 4634 702
imp 7354 80
all 7355
imp 7356 80
spec 1926 5 1228
spec 7355 1 1228
= 7259 7262
+ 1 4634
+ 1 4638
= 7361 7362
= 4634 4638
imp 7363 7364
+ 1 6274
= 7366 13
= 6274 5
imp 7367 7368
all 7369
spec 46 417 1228
spec 7370 418 7371
spec 7365 17 7372
= 1 7263
subst 7374 7262 4642 7273 7271
subst 7266 4642 7262 7375 7267
subst 7258 409 7262 7376 1228
= 1 4801
subst 7378 406 4737 7284 4804
subst 7261 4737 406 7379 7282
subst 7261 406 7262 7377 7380
mp 7360 7373 7381
mp 419 7359 7382
intro 7383
mp 7357 7358 7384
intro 7385
mp 1928 1228 7386
intro 7387
gen 7388
mp 412 1228 7389
intro 7390
dne 7391
mp 709 1228 7392
intro 7393
gen 7394
mp 415 1228 7395
intro 7396
dne 7397
intro 7398
gen 7399
gen 7400
gen 7401
gen 7402
mp 430 7353 7403
intro 7404
= 432 108
imp 7406 80
all 7407
imp 7408 80
+ 108 142
= 432 7410
imp 7411 80
all 7412
imp 7413 80
= 432 142
imp 7415 80
all 7416
imp 7417 80
= 408 2875
imp 7419 80
all 7420
imp 7421 80
= 408 123
imp 7423 80
all 7424
imp 7425 80
imp 7422 7426
imp 6935 7427
= 701 18
imp 7429 80
all 7430
imp 7431 80
= 701 17
imp 7433 80
all 7434
imp 7435 80
imp 7432 7436
imp 6976 7437
all 7438
spec 390 108 1228
spec 7439 17 7440
spec 7428 144 7441
= 144 144
spec 7416 5 1228
refl 144
law 7445
mp 7443 7444 7446
intro 7447
mp 7418 7442 7448
= 302 392
spec 7412 1 1228
= 272 1
= 1 7410
refl 392
law 7454
subst 7453 392 393 1228 7455
+ 0 272
= 1 7457
= 7457 1
+ 0 5471
spec 3 5471 1228
= 7457 2
* 1 123
= 432 7463
spec 63 108 1228
spec 7464 1 7465
refl 393
law 7467
subst 7462 302 5471 7466 7468
subst 7459 7460 5471 7461 7469
subst 7458 393 5471 7470 7468
subst 7452 5471 393 7471 7466
subst 7452 393 392 7456 7472
mp 7450 7451 7473
intro 7474
mp 7414 7449 7475
mp 7409 1228 7476
intro 7477
gen 7478
mp 396 1228 7479
intro 7480
dne 7481
mp 373 1228 7482
intro 7483
gen 7484
mp 399 1228 7485
intro 7486
dne 7487
intro 7488
gen 7489
gen 7490
mp 403 7405 7491
intro 7492
= 302 1242
imp 7494 80
all 7495
imp 7496 80
= 432 17
imp 7498 80
all 7499
imp 7500 80
= 432 18
imp 7502 80
all 7503
imp 7504 80
imp 7505 4382
imp 7501 7506
= 408 17
imp 7508 80
all 7509
imp 7510 80
= 408 18
imp 7512 80
all 7513
imp 7514 80
imp 7515 6935
imp 7511 7516
all 7517
spec 385 17 1228
spec 7518 1 7519
spec 7507 5 7520
mp 381 7521 1228
subst 4382 8 13 1231 1228
mp 7497 7522 7523
intro 7524
intro 7525
gen 7526
gen 7527
gen 7528
mp 391 7493 7529
intro 7530
= 432 462
imp 7532 80
all 7533
= 408 108
imp 7535 80
all 7536
imp 7537 80
+ 928 1
= 7539 123
imp 7540 80
all 7541
imp 7542 80
spec 83 123 1228
subst 6976 0 17 5879 7544
intro 7545
= 109 0
imp 7547 80
all 7548
imp 7549 80
spec 368 17 1228
+ 0 123
= 4667 7552
imp 7553 80
all 7554
imp 7555 80
+ 0 5
= 4670 7557
imp 7558 80
all 7559
imp 7560 80
= 124 0
imp 7562 80
all 7563
imp 7564 80
imp 7561 7565
= 2544 18
imp 7567 80
all 7568
imp 7569 80
= 2528 17
imp 7571 80
all 7572
imp 7573 80
imp 7570 7574
all 7575
spec 162 17 1228
spec 7576 0 7577
spec 7566 108 7578
= 7539 7552
imp 7580 80
all 7581
imp 7582 80
= 4667 928
imp 7584 80
all 7585
imp 7586 80
= 3001 855
imp 7588 80
all 7589
imp 7590 80
+ 855 1
= 7592 5
imp 7593 80
all 7594
imp 7595 80
imp 7596 6864
imp 7591 7597
+ 0 108
spec 6879 462 6880
spec 7598 7599 7600
= 407 462
= 2500 1
imp 7603 6864
spec 106 407 1228
spec 7604 462 7605
= 1 928
refl 462
law 7608
subst 7607 462 407 4689 7609
mp 7602 7606 7610
mp 7587 7601 7611
= 124 7552
imp 7613 80
all 7614
imp 7615 80
= 7592 235
imp 7617 80
all 7618
imp 7619 80
imp 6894 7596
imp 7620 7621
+ 863 1
= 7623 17
imp 7624 80
all 7625
imp 7626 80
= 7623 5
imp 7628 80
all 7629
imp 7630 80
imp 104 7631
imp 7627 7632
all 7633
spec 121 462 1228
spec 7634 108 7635
spec 7622 7599 7636
mp 7543 7637 1228
= 108 7599
imp 5176 6894
spec 106 108 1228
spec 7640 7599 7641
= 1 7552
spec 3 108 1228
refl 7599
law 7645
subst 7643 7599 108 7644 7646
mp 7639 7642 7647
mp 7616 7638 7648
mp 7583 7612 7649
mp 7556 7579 7650
mp 7550 7551 7651
mp 291 7546 7652
intro 7653
= 5621 123
imp 7655 80
all 7656
imp 7657 80
= 7539 405
imp 7659 80
all 7660
imp 7661 80
= 7592 4624
imp 7663 80
all 7664
imp 7665 80
+ 4624 1
= 7667 5
imp 7668 80
all 7669
imp 7670 80
imp 7671 7596
imp 7666 7672
spec 7634 432 7635
spec 7673 108 7674
= 462 432
= 928 1
imp 7677 7596
spec 106 462 1228
spec 7678 432 7679
= 1 405
refl 432
law 7682
subst 7681 432 462 1228 7683
mp 7676 7680 7684
mp 7662 7675 7685
= 5431 123
imp 7687 80
all 7688
imp 7689 80
= 5621 5430
imp 7691 80
all 7692
imp 7693 80
* 698 108
= 7667 7695
imp 7696 80
all 7697
imp 7698 80
+ 7695 1
= 7700 5
imp 7701 80
all 7702
imp 7703 80
imp 7704 7671
imp 7699 7705
+ 6273 1
= 7707 17
imp 7708 80
all 7709
imp 7710 80
= 7707 5
imp 7712 80
all 7713
imp 7714 80
imp 104 7715
imp 7711 7716
all 7717
spec 121 432 1228
spec 7718 272 7719
spec 7706 108 7720
= 2507 698
imp 7722 80
all 7723
imp 7724 80
= 7667 699
imp 7726 80
all 7727
imp 7728 80
imp 104 7729
imp 7725 7730
= 2519 970
imp 7732 80
all 7733
imp 7734 80
+ 6281 1
= 7736 1639
imp 7737 80
all 7738
imp 7739 80
imp 104 7740
imp 7735 7741
all 7742
= 6615 108
imp 7744 80
all 7745
imp 7746 80
+ 6278 1
= 7748 144
imp 7749 80
all 7750
imp 7751 80
imp 104 7752
imp 7747 7753
all 7754
all 7755
spec 153 123 1228
spec 7756 123 7757
spec 7743 1 7758
spec 7731 5 7759
spec 88 123 1228
mp 6904 7760 7761
imp 6828 4139
spec 202 5 1228
spec 7763 1 7764
mp 196 7765 1228
mp 200 7762 7766
mp 7694 7721 7767
= 272 108
= 5430 1
imp 7770 7704
spec 106 272 1228
spec 7771 108 7772
mp 7769 7773 1228
mp 7690 7768 7774
mp 7658 7686 7775
mp 7543 7654 7776
mp 7538 1228 7777
intro 7778
= 701 123
imp 7780 80
all 7781
imp 7782 80
spec 7781 1 1228
= 6740 928
= 4687 2898
= 699 123
imp 7786 7787
+ 1 6281
= 7789 13
= 6281 5
imp 7790 7791
all 7792
spec 46 408 1228
spec 7793 108 7794
spec 7788 123 7795
= 700 1
+ 5430 408
+ 7695 699
= 7799 1
* 235 25
* 698 131
= 7802 1
= 7802 701
refl 7801
law 7805
subst 7804 25 5 1228 7806
subst 7803 405 928 1228 7807
= 1 7802
* 698 109
+ 7695 701
= 7810 7811
* 970 8
+ 1639 979
= 7813 7814
all 7815
spec 71 235 1228
spec 7816 17 7817
spec 7812 1 7818
subst 7809 7801 7798 7819 7806
subst 7800 7801 928 7808 7820
= 700 4687
= 1 7695
refl 5430
law 7824
subst 7823 5430 123 1228 7825
refl 6740
law 7827
subst 7822 123 5430 7826 7828
subst 7797 7798 928 7821 7829
mp 7785 7796 7830
mp 7535 7784 7831
intro 7832
mp 7783 1228 7833
intro 7834
gen 7835
mp 103 1228 7836
intro 7837
dne 7838
mp 7538 1228 7839
intro 7840
mp 196 7779 7841
intro 7842
dne 7843
mp 7538 1228 7844
intro 7845
gen 7846
mp 7534 1228 7847
intro 7848
dne 7849
mp 7501 1228 7850
intro 7851
gen 7852
mp 372 1228 7853
intro 7854
dne 7855
intro 7856
intro 7857
gen 7858
gen 7859
gen 7860
mp 386 7531 7861
intro 7862
spec 210 1 1228
spec 209 0 7864
mp 367 7865 1228
mp 93 7866 4099
intro 7867
gen 7868
mp 369 7863 7869
intro 7870
= 3620 17
imp 7872 80
all 7873
imp 7874 80
= 109 144
imp 7876 80
all 7877
imp 7878 80
= 124 142
imp 7880 80
all 7881
imp 7882 80
= 143 5
imp 7884 80
all 7885
imp 7886 80
imp 7887 4044
imp 7883 7888
imp 104 6894
imp 7574 7890
all 7891
spec 121 17 1228
spec 7892 67 7893
spec 7889 5 7894
= 124 272
imp 7896 80
all 7897
imp 7898 80
imp 230 7899
spec 354 17 1228
spec 7900 1 7901
mp 230 7902 4514
mp 7879 7895 7903
imp 7195 7887
spec 106 67 1228
spec 7905 5 7906
mp 356 7907 1228
mp 7875 7904 7908
intro 7909
= 144 302
subst 7911 1 0 1228 7210
subst 7195 3613 0 5410 7912
subst 279 67 0 7913 7211
mp 559 1228 7914
intro 7915
mp 188 7910 7916
mp 113 1228 7917
intro 7918
gen 7919
mp 358 1228 7920
intro 7921
dne 7922
intro 7923
intro 7924
gen 7925
gen 7926
mp 363 7871 7927
intro 7928
+ 1364 1
= 7930 66
imp 7931 80
all 7932
imp 7933 80
= 25 1364
imp 7935 80
all 7936
imp 7937 80
* 108 51
= 109 7939
imp 7940 80
all 7941
imp 7942 80
+ 7939 1
= 7944 5
imp 7945 80
all 7946
imp 7947 80
imp 7948 117
imp 7943 7949
spec 4047 1362 4048
spec 7950 56 7951
= 5 1362
imp 279 117
spec 106 5 1228
spec 7954 1362 7955
= 1 1364
refl 1362
law 7958
subst 7957 1362 5 1375 7959
mp 7953 7956 7960
mp 7938 7952 7961
= 25 17
imp 7963 80
all 7964
imp 7965 80
= 7944 144
imp 7967 80
all 7968
imp 7969 80
imp 230 7970
imp 6886 7971
= 143 272
imp 7973 80
all 7974
imp 7975 80
imp 104 7976
imp 6890 7977
all 7978
= 2528 108
imp 7980 80
all 7981
imp 7982 80
= 5431 144
imp 7984 80
all 7985
imp 7986 80
imp 104 7987
imp 7983 7988
all 7989
all 7990
spec 153 5 1228
spec 7991 5 7992
spec 7979 51 7993
spec 7972 1 7994
spec 88 5 1228
mp 7966 7995 7996
mp 230 7997 1228
mp 7934 7962 7998
intro 7999
gen 8000
gen 8001
mp 355 7929 8002
intro 8003
mp 316 1228 5883
mp 320 1228 5874
spec 323 5 1228
mp 342 1228 5552
intro 8008
dne 8009
mp 340 8007 8010
intro 8011
mp 325 8006 8012
intro 8013
intro 8014
mp 329 8005 8015
intro 8016
intro 8017
gen 8018
gen 8019
gen 8020
gen 8021
mp 348 8004 8022
intro 8023
imp 842 305
imp 8025 80
imp 5194 80
imp 100 8027
= 234 235
imp 8029 80
all 8030
imp 8031 80
+ 272 108
= 8033 235
imp 8034 80
imp 8032 8035
imp 8036 80
+ 5430 123
= 8038 698
imp 8039 80
imp 927 8040
imp 8041 80
imp 5176 80
imp 37 8043
imp 8044 80
imp 5625 8045
imp 8042 8046
= 2920 970
imp 8048 80
all 8049
imp 8050 80
+ 7695 235
= 8052 970
imp 8053 80
imp 8051 8054
imp 8055 80
imp 3956 80
imp 278 8057
imp 8058 80
imp 5645 8059
imp 8056 8060
all 8061
* 970 123
+ 8063 17
= 8064 1684
imp 8065 80
imp 2291 8066
imp 8067 80
imp 5662 5628
imp 8068 8069
all 8070
all 8071
spec 5689 5 5705
spec 8072 108 8073
spec 8062 1 8074
spec 8047 17 8075
mp 8037 8076 1228
mp 5603 8077 1228
mp 5194 1228 1228
intro 8079
intro 8080
mp 8028 8078 8081
intro 8082
dne 8083
intro 8084
mp 5603 8085 5722
mp 5194 1228 8086
intro 8087
gen 8088
mp 3561 1228 8089
intro 8090
dne 8091
intro 8092
mp 3562 8093 5736
intro 8094
mp 861 8095 5744
intro 8096
= 0 108
imp 8098 80
= 2 123
imp 8100 80
all 8101
imp 8102 80
spec 4507 108 4508
spec 93 108 1228
mp 8103 8104 8105
subst 187 0 108 1228 4461
mp 832 1228 8107
intro 8108
mp 8099 8106 8109
mp 838 5752 8110
mp 3565 8097 8111
intro 8112
mp 842 1228 1228
mp 304 8114 1228
intro 8115
mp 8026 8113 8116
mp 37 1228 8117
intro 8118
gen 8119
mp 306 1228 8120
intro 8121
dne 8122
intro 8123
mp 307 1228 1228
intro 8125
intro 8126
mp 309 1228 8127
intro 8128
dne 8129
mp 307 8124 8130
intro 8131
mp 301 1228 1228
intro 8133
intro 8134
mp 309 1228 8135
intro 8136
dne 8137
mp 301 8132 8138
intro 8139
mp 311 1228 1228
intro 8141
intro 8142
mp 313 1228 8143
intro 8144
dne 8145
mp 297 8146 5546
mp 310 8140 8147
mp 100 1228 8148
intro 8149
subst 900 1 108 5566 3531
mp 293 1228 1228
intro 8152
intro 8153
mp 313 1228 8154
intro 8155
dne 8156
mp 291 8157 1228
subst 279 108 1 8151 8158
mp 100 1228 8159
intro 8160
mp 5504 8150 8161
intro 8162
dne 8163
intro 8164
intro 8165
gen 8166
gen 8167
gen 8168
gen 8169
mp 338 8024 8170
intro 8171
= 235 189
imp 8173 80
all 8174
spec 231 123 1228
= 226 256
imp 8177 80
all 8178
imp 8179 80
imp 2856 230
imp 6154 8181
spec 5864 164 5865
spec 8182 123 8183
spec 4096 17 4097
mp 5539 8185 5541
mp 8180 8184 8186
intro 5720
intro 8188
mp 266 1228 8189
intro 8190
dne 8191
mp 261 8187 8192
mp 668 8176 8193
= 123 17
imp 278 80
imp 8195 8196
imp 8197 80
= 234 6
imp 8199 80
all 8200
imp 8201 80
* 189 123
+ 8203 108
= 8204 698
imp 8205 80
imp 8202 8206
imp 8207 80
* 189 17
+ 8209 5
= 8210 698
imp 8211 80
imp 169 8212
imp 8213 80
= 109 235
imp 8215 80
all 8216
imp 8217 80
= 8 698
imp 8219 80
all 8220
imp 8221 80
imp 8222 3956
imp 2846 8223
spec 210 123 1228
spec 8224 17 8225
= 257 164
imp 8227 80
all 8228
imp 8229 80
* 6 108
+ 8231 17
= 8232 970
+ 55 123
= 8234 970
= 8 123
imp 8236 80
all 8237
imp 8238 80
imp 8235 8239
imp 8233 8240
imp 8230 8241
= 234 256
imp 8243 80
all 8244
imp 8245 80
* 164 5
+ 8247 108
= 8248 1684
+ 5911 235
= 8250 1684
imp 8251 200
imp 8249 8252
imp 8246 8253
all 8254
= 923 233
imp 8256 80
all 8257
imp 8258 80
+ 5928 123
= 8260 1745
+ 536 17
= 8262 1745
imp 8263 200
imp 8261 8264
imp 8259 8265
all 8266
all 8267
= 242 1806
= 245 1806
imp 8270 200
imp 8269 8271
imp 240 8272
all 8273
all 8274
all 8275
= 242 1866
= 245 1866
imp 8278 200
imp 8277 8279
imp 240 8280
all 8281
all 8282
all 8283
all 8284
spec 254 698 1228
spec 8285 1 8286
spec 8276 5 8287
spec 8268 108 8288
spec 8255 17 8289
spec 8242 123 8290
mp 169 8291 1228
mp 8211 8292 1228
mp 8205 8293 1228
mp 7983 8226 8294
= 923 164
imp 8296 80
all 8297
imp 8298 80
* 6 235
+ 8300 123
= 8301 970
+ 55 17
= 8303 970
imp 8304 8222
imp 8302 8305
imp 8299 8306
= 2920 256
imp 8308 80
all 8309
imp 8310 80
+ 8247 235
= 8312 1684
+ 5911 108
= 8314 1684
imp 8315 200
imp 8313 8316
imp 8311 8317
all 8318
= 3879 233
imp 8320 80
all 8321
imp 8322 80
+ 5928 698
= 8324 1745
imp 8325 8264
imp 8323 8326
all 8327
all 8328
spec 8276 108 8287
spec 8329 5 8330
spec 8319 123 8331
spec 8307 17 8332
mp 8202 8333 1228
mp 8205 8334 1228
mp 8211 8335 1228
mp 8218 8295 8336
mp 8195 1228 8337
+ 8203 5
= 8204 8339
= 2898 42
imp 8341 8195
= 2529 13
imp 8343 5646
all 8344
spec 46 108 1228
spec 8345 5 8346
spec 8342 8203 8347
= 8301 1
= 970 1
= 8232 8303
refl 123
law 8352
subst 1606 123 17 8337 8353
refl 8210
law 8355
subst 8351 17 123 8354 8356
= 1 8232
subst 8358 8210 698 1228 8356
subst 8350 8210 8339 8357 8359
subst 8349 698 8339 8360 1228
mp 8340 8348 8361
mp 278 8338 8362
intro 8363
intro 8364
mp 8211 1228 1228
intro 8366
intro 8367
mp 8213 1228 8368
intro 8369
dne 8370
mp 8211 8365 8371
intro 8372
mp 169 1228 1228
intro 8374
intro 8375
mp 8213 1228 8376
intro 8377
dne 8378
mp 169 8373 8379
intro 8380
+ 5471 17
= 8382 970
imp 8383 80
imp 801 8384
imp 8385 80
subst 8386 235 189 1228 1228
mp 8214 8381 8387
intro 8388
mp 8205 1228 1228
intro 8390
intro 8391
mp 8207 1228 8392
intro 8393
dne 8394
mp 8205 8389 8395
intro 8396
mp 8202 1228 1228
intro 8398
intro 8399
mp 8207 1228 8400
intro 8401
dne 8402
mp 8202 8397 8403
intro 8404
+ 4641 123
= 8406 970
imp 8407 80
imp 4019 8408
imp 8409 80
subst 8410 235 189 1228 1228
mp 8208 8405 8411
mp 8198 1228 8412
intro 8413
gen 8414
mp 8175 8194 8415
intro 8416
dne 8417
intro 8418
intro 8419
gen 8420
gen 8421
gen 8422
gen 8423
gen 8424
gen 8425
mp 290 8172 8426
intro 8427
* 236 17
+ 8429 123
s 8430
+ 8431 1
= 8432 8430
imp 8433 80
all 8434
imp 8435 80
spec 177 242 1228
* 236 5
+ 8438 108
+ 8439 1
= 8440 8430
imp 8441 80
all 8442
imp 8443 80
= 8432 8439
imp 8445 80
all 8446
imp 8447 80
* 2915 108
+ 8449 235
s 8450
+ 8451 1
* 2915 17
+ 8453 123
= 8452 8454
imp 8455 80
all 8456
imp 8457 80
+ 8454 1
= 8459 5
imp 8460 80
all 8461
imp 8462 80
= 8452 5
imp 8464 80
all 8465
imp 8466 80
imp 8463 8467
imp 8458 8468
* 3878 123
+ 8470 698
s 8471
+ 8472 1
= 8473 17
imp 8474 80
all 8475
imp 8476 80
= 8473 5
imp 8478 80
all 8479
imp 8480 80
imp 104 8481
imp 8477 8482
all 8483
s 242
spec 121 8485 1228
spec 8484 245 8486
spec 8469 242 8487
+ 8429 236
+ 8489 1
= 8490 8439
imp 8491 80
all 8492
imp 8493 80
= 8432 8489
imp 8495 80
all 8496
imp 8497 80
+ 8449 2915
= 8452 8499
imp 8500 80
all 8501
imp 8502 80
+ 8499 1
= 8504 5
imp 8505 80
all 8506
imp 8507 80
imp 8508 8467
imp 8503 8509
spec 8484 6174 8486
spec 8510 245 8511
+ 8429 233
+ 8513 1
= 8514 8489
imp 8515 80
all 8516
imp 8517 80
= 8432 8513
imp 8519 80
all 8520
imp 8521 80
+ 8449 236
= 8452 8523
imp 8524 80
all 8525
imp 8526 80
+ 8523 1
= 8528 5
imp 8529 80
all 8530
imp 8531 80
imp 8532 8467
imp 8527 8533
+ 241 256
spec 8484 8535 8486
spec 8534 6174 8536
= 8485 8535
= 8431 1
imp 8539 8467
spec 106 8485 1228
spec 8540 8535 8541
= 1 8513
addS 241 108
law 8544
refl 8535
law 8546
subst 8543 8535 8485 8545 8547
mp 8538 8542 8548
mp 8522 8537 8549
+ 8429 1
= 8551 8429
imp 8552 80
all 8553
imp 8554 80
+ 8449 1
= 8556 8449
imp 8557 80
all 8558
imp 8559 80
+ 8449 5
= 8528 8561
imp 8562 80
all 8563
imp 8564 80
imp 4019 8565
imp 8560 8566
+ 8470 1
= 8568 8470
imp 8569 80
all 8570
imp 8571 80
+ 8470 17
+ 8573 1
+ 8470 5
= 8574 8575
imp 8576 80
all 8577
imp 8578 80
imp 104 8579
imp 8572 8580
all 8581
s 1684
* 8583 235
+ 8584 1
= 8585 108
imp 8586 80
all 8587
imp 8588 80
+ 8584 17
+ 8590 1
= 8591 131
imp 8592 80
all 8593
imp 8594 80
imp 104 8595
imp 8589 8596
all 8597
all 8598
spec 140 241 1228
spec 8599 241 8600
spec 8582 256 8601
spec 8567 233 8602
spec 88 241 1228
mp 8555 8603 8604
mp 240 8605 1228
mp 8518 8550 8606
mp 8498 8512 8607
+ 8438 1
= 8609 8439
imp 8610 80
all 8611
imp 8612 80
= 8490 8438
imp 8614 80
all 8615
imp 8616 80
= 8504 8453
imp 8618 80
all 8619
imp 8620 80
+ 8453 1
= 8622 5
imp 8623 80
all 8624
imp 8625 80
imp 8626 8508
imp 8621 8627
+ 8470 3878
+ 8629 1
= 8630 17
imp 8631 80
all 8632
imp 8633 80
= 8630 5
imp 8635 80
all 8636
imp 8637 80
imp 104 8638
imp 8634 8639
all 8640
spec 121 6174 1228
spec 8641 244 8642
spec 8628 245 8643
* 236 164
+ 8645 1
= 8646 8438
imp 8647 80
all 8648
imp 8649 80
= 8490 8645
imp 8651 80
all 8652
imp 8653 80
* 2915 256
= 8504 8655
imp 8656 80
all 8657
imp 8658 80
+ 8655 1
= 8660 5
imp 8661 80
all 8662
imp 8663 80
imp 8664 8508
imp 8659 8665
spec 8641 6170 8642
spec 8666 244 8667
= 6174 6170
= 8489 1
imp 8670 8508
spec 106 6174 1228
spec 8671 6170 8672
= 1 8645
mulS 233 5
law 8675
refl 6170
law 8677
subst 8674 6170 6174 8676 8678
mp 8669 8673 8679
mp 8654 8668 8680
= 923 236
imp 8682 80
all 8683
imp 8684 80
= 2920 2915
imp 8686 80
all 8687
imp 8688 80
* 2915 5
= 8660 8690
imp 8691 80
all 8692
imp 8693 80
imp 801 8694
imp 8689 8695
= 3879 3878
imp 8697 80
all 8698
imp 8699 80
* 3878 17
+ 8701 1
* 3878 5
= 8702 8703
imp 8704 80
all 8705
imp 8706 80
imp 104 8707
imp 8700 8708
all 8709
+ 8583 1
= 8711 108
imp 8712 80
all 8713
imp 8714 80
* 8583 17
+ 8716 1
= 8717 144
imp 8718 80
all 8719
imp 8720 80
imp 104 8721
imp 8715 8722
all 8723
all 8724
spec 153 233 1228
spec 8725 233 8726
spec 8710 6 8727
spec 8696 1 8728
spec 88 233 1228
mp 8685 8729 8730
mp 182 8731 1228
mp 8650 8681 8732
mp 8617 8644 8733
= 245 245
spec 8611 17 1228
refl 245
law 8737
mp 8735 8736 8738
intro 8739
mp 8613 8734 8740
mp 8494 8608 8741
mp 8448 8488 8742
= 245 242
= 8439 1
imp 8745 8463
spec 106 245 1228
spec 8746 242 8747
= 1 8430
refl 242
law 8750
subst 8749 242 235 1228 8751
subst 8745 235 242 8752 1228
mp 8744 8748 8753
mp 8444 8743 8754
mp 8436 8437 8755
intro 8756
imp 200 80
spec 217 1 1228
spec 216 5 8759
mp 8758 8760 1228
mp 182 8757 8761
intro 8762
dne 8763
intro 8764
intro 8765
intro 8766
gen 8767
gen 8768
gen 8769
gen 8770
gen 8771
gen 8772
mp 255 8428 8773
intro 8774
spec 194 1 1228
mp 188 8776 4591
intro 8777
gen 8778
mp 232 8775 8779
intro 8780
+ 1255 1
= 8782 1253
imp 8783 80
all 8784
imp 8785 80
= 4670 18
imp 8787 80
all 8788
imp 8789 80
imp 8790 4040
all 8791
spec 162 5 1228
spec 8792 1 8793
spec 160 51 8794
= 165 1253
imp 8796 80
all 8797
imp 8798 80
= 8782 164
imp 8800 80
all 8801
imp 8802 80
+ 3762 1
= 8804 256
imp 8805 80
all 8806
imp 8807 80
= 8804 5
imp 8809 80
all 8810
imp 8811 80
imp 801 8812
imp 8808 8813
+ 3764 1
= 8815 17
imp 8816 80
all 8817
imp 8818 80
= 8815 5
imp 8820 80
all 8821
imp 8822 80
imp 104 8823
imp 8819 8824
all 8825
spec 121 1253 1228
spec 8826 6 8827
spec 8814 1314 8828
= 1253 6
= 1255 1
imp 8831 8812
spec 106 1253 1228
spec 8832 6 8833
= 1 1255
s 5297
= 8836 189
refl 1321
law 8838
subst 8837 1320 5 7116 8839
addS 5 0
law 8841
subst 8831 1321 6 8840 8842
refl 1253
law 8844
subst 8835 1253 6 8843 8845
subst 6113 1253 1245 1258 8846
subst 6180 6 1245 8847 6182
subst 8831 1245 6 8848 1258
mp 8830 8834 8849
mp 8803 8829 8850
= 7 1253
imp 8852 80
all 8853
imp 8854 80
imp 8230 802
spec 2859 189 2860
spec 8856 1314 8857
mp 169 8858 1228
= 189 1314
imp 1313 182
spec 106 189 1228
spec 8861 1314 8862
subst 1317 1314 226 1316 1332
subst 1313 226 1314 8864 1334
mp 8860 8863 8865
mp 8855 8859 8866
mp 8799 8851 8867
mp 8786 8795 8868
intro 8869
gen 8870
gen 8871
mp 225 8781 8872
intro 8873
mp 182 1228 8761
intro 8875
dne 8876
intro 8877
gen 8878
gen 8879
mp 222 8874 8880
intro 8881
imp 900 80
spec 206 1 1228
spec 205 5 8884
mp 200 8885 7766
spec 7954 1 7955
subst 900 1 5 1228 3531
mp 100 8887 8888
mp 104 1228 8889
intro 8890
mp 8883 8886 8891
intro 8892
gen 8893
gen 8894
mp 218 8882 8895
intro 8896
spec 2859 1 2860
spec 6770 5 8898
mp 182 8899 4067
mp 200 8900 1228
mp 6794 6795 8901
intro 8902
dne 8903
intro 8904
intro 8905
gen 8906
gen 8907
mp 211 8897 8908
intro 8909
mp 188 8776 1228
spec 816 1 1228
subst 315 17 131 2905 5878
= 3685 124
+ 108 189
+ 123 6
= 1 8916
= 8916 1
+ 108 226
+ 123 1245
= 8920 1
+ 123 226
= 8922 3751
spec 2990 51 2991
spec 8923 1 8924
subst 8921 3743 3735 3749 8925
= 8916 124
refl 8915
law 8928
subst 8927 189 226 1334 8929
subst 8918 8919 3735 8926 8930
subst 8917 8915 3735 8931 8929
subst 3737 3735 8915 8932 3787
subst 8914 189 5 5906 8933
subst 3737 131 17 8913 8934
mp 728 8912 8935
intro 8936
mp 818 1228 8937
intro 8938
gen 8939
mp 192 8911 8940
intro 8941
dne 8942
mp 731 1228 8943
intro 8944
= 108 109
subst 8946 0 1 4589 7019
subst 2897 25 5 1228 8947
mp 37 1228 8948
intro 8949
dne 8950
mp 731 1228 8951
intro 8952
mp 188 8945 8953
intro 8954
dne 8955
mp 731 1228 8956
intro 8957
gen 8958
mp 103 1228 8959
intro 8960
dne 8961
intro 8962
intro 8963
gen 8964
gen 8965
mp 207 8910 8966
intro 8967
= 8 164
imp 8969 80
all 8970
imp 8971 80
imp 219 8972
all 8973
imp 202 8974
all 8975
imp 93 80
imp 8977 367
all 8978
ind 202
mp 93 1228 4099
intro 8981
dne 8982
intro 8983
gen 8984
mp 8979 8980 8985
= 25 256
imp 8987 80
all 8988
imp 8989 80
= 8 233
imp 8991 80
all 8992
imp 8993 80
spec 171 1 1228
spec 170 17 8995
imp 4044 80
imp 8997 8239
spec 8998 1 1228
imp 4044 8202
spec 171 17 1228
spec 9000 1 9001
mp 117 9002 1228
subst 2856 189 5 5906 9003
mp 731 1228 9004
intro 9005
mp 6828 8999 9006
mp 4139 8996 9007
subst 8994 189 5 5906 9008
mp 8990 1228 9009
intro 9010
gen 9011
mp 192 8911 9012
intro 9013
dne 9014
mp 8972 1228 9015
intro 9016
= 8 256
imp 9018 80
all 9019
imp 9020 80
spec 93 6 1228
subst 9021 0 1 4589 9022
mp 8972 1228 9023
intro 9024
mp 188 9017 9025
intro 9026
dne 9027
intro 9028
gen 9029
intro 9030
gen 9031
mp 8976 8986 9032
mp 203 8968 9033
intro 9034
= 189 0
imp 9036 80
= 6 189
imp 9038 80
all 9039
imp 9040 80
imp 9037 9041
imp 194 9042
all 9043
imp 4411 80
= 0 189
imp 9046 80
all 9047
imp 9048 80
imp 9045 9049
ind 194
mp 4411 1228 4461
intro 9052
dne 9053
intro 9054
mp 9050 9051 9055
= 189 189
spec 9039 1 1228
refl 189
law 9059
mp 9057 9058 9060
intro 9061
intro 9062
intro 9063
gen 9064
mp 9044 9056 9065
mp 195 9035 9066
intro 9067
mp 182 8899 1228
spec 106 1 1228
spec 105 5 9070
mp 900 9071 5278
mp 200 9069 9072
mp 6794 6795 9073
intro 9074
intro 9075
gen 9076
gen 9077
mp 186 9068 9078
intro 9079
nz 1
law 9081
= 1120 1320
+ 1 6
= 9084 1129
= 6 0
imp 9085 9086
+ 1 164
= 9088 13
= 164 5
imp 9089 9090
all 9091
spec 46 189 1228
spec 9092 0 9093
spec 9087 5 9094
= 3667 1
subst 9096 5 1320 7119 1228
= 1 3667
+ 51 17
+ 9099 5
= 9100 1
+ 9099 1
= 9102 1302
spec 3755 5 3756
spec 9103 1 9104
subst 9101 1248 1237 1300 9105
= 3667 13
refl 7
law 9108
subst 9107 6 1245 8847 9109
subst 9096 3753 1237 9106 9110
subst 9098 7 1237 9111 9109
subst 1236 1237 7 9112 1338
subst 1236 7 1320 9097 9113
mp 9083 9095 9114
mp 9036 9082 9115
mp 80 1228 9116
intro 9117
gen 9118
mp 175 1228 9119
intro 9120
dne 9121
intro 9122
gen 9123
mp 178 9080 9124
intro 9125
spec 8228 1 1228
= 3674 189
subst 610 5 25 6994 4582
+ 51 42
= 1 722
+ 42 51
+ 489 51
= 9133 1
+ 1 9099
spec 1249 17 1251
+ 1 1255
+ 5 3762
= 9138 8
spec 1417 51 1418
refl 9137
law 9141
subst 9139 1255 9099 9140 9142
= 6796 1305
spec 22 17 1264
spec 9144 51 9145
subst 9134 9137 9135 9143 9146
subst 9134 9135 9130 9136 9147
s 42
= 1 9133
+ 42 0
s 9151
+ 489 0
s 9153
= 9154 189
add0 42
law 9156
refl 9152
law 9158
subst 9155 9151 42 9157 9159
addS 42 0
law 9161
subst 9134 9152 9149 9160 9162
refl 9132
law 9164
subst 9150 9132 9149 9163 9165
= 722 189
refl 813
law 9168
subst 9167 25 42 1444 9169
subst 3949 9149 9132 9166 9170
subst 3949 9132 9130 9148 9171
subst 9131 813 9130 9172 9169
+ 3738 5
= 9174 1
+ 51 131
= 9176 226
refl 1302
law 9178
subst 9177 25 42 1444 9179
= 3739 3743
spec 3755 17 3756
spec 9181 1 9182
subst 9175 1302 9130 9180 9183
= 3674 13
= 256 1
= 1 3762
= 3762 1
= 3768 189
refl 8836
law 9190
subst 9189 5297 17 5299 9191
addS 17 0
law 9193
subst 9188 8836 164 9192 9194
refl 1255
law 9196
subst 9187 1255 164 9195 9197
subst 9186 1255 9099 9140 9198
refl 165
law 9200
subst 9185 164 9099 9199 9201
subst 4883 9102 9130 9184 9202
subst 4883 9130 813 9173 9203
subst 9128 25 5 9129 9204
mp 166 9127 9205
intro 9206
mp 8230 1228 9207
intro 9208
gen 9209
mp 103 1228 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
mp 172 9126 9216
intro 9217
spec 126 1 1228
+ 109 5
= 9220 18
= 4670 109
= 2875 108
imp 9222 9223
= 6905 8
= 875 5
imp 9225 9226
all 9227
spec 40 109 1228
spec 9228 17 9229
spec 9224 5 9230
+ 2875 17
= 9232 1
+ 1 489
+ 129 5
= 1 9235
= 9235 1
+ 404 5
= 9238 1
+ 5 1416
spec 32 108 1440
+ 17 2875
= 9242 25
refl 1305
law 9244
subst 9243 109 1416 3746 9245
spec 2967 1 2968
subst 9239 1305 9240 9246 9247
subst 9239 9240 9234 9241 9248
= 9235 13
refl 155
law 9251
subst 9250 131 489 2901 9252
subst 9237 6796 9234 9249 9253
subst 9236 155 9234 9254 9252
+ 1416 5
+ 2984 17
= 9257 1
+ 1 131
+ 5 129
= 9260 8
refl 9259
law 9262
subst 9261 131 489 2901 9263
+ 2984 1
= 9265 1424
spec 22 108 1264
spec 9266 5 9267
subst 9258 9259 9234 9264 9268
= 9232 42
refl 9220
law 9271
subst 9270 109 1416 3746 9272
subst 9233 9256 9234 9269 9273
subst 9233 9234 155 9255 9274
subst 9233 155 18 1228 9275
mp 9221 9231 9276
mp 110 9219 9277
intro 9278
mp 128 1228 9279
intro 9280
gen 9281
mp 158 1228 9282
intro 9283
dne 9284
intro 9285
gen 9286
gen 9287
gen 9288
mp 163 9218 9289
intro 9290
* 235 108
+ 9292 1
= 9293 142
imp 9294 80
all 9295
imp 9296 80
* 698 123
+ 9298 1
= 9299 9292
imp 9300 80
all 9301
imp 9302 80
* 5 108
+ 9304 432
+ 9292 9305
= 9306 142
spec 9301 9305 1228
* 17 123
+ 9309 61
+ 9298 9310
= 9311 5471
subst 3021 2543 123 1228 3017
subst 1606 123 2543 9313 8353
* 1940 5
+ 9309 9315
+ 9298 9316
* 1940 1
= 9317 9318
= 1 2875
refl 109
law 9321
subst 9320 109 17 1228 9322
subst 315 17 109 9323 5878
= 9317 1
* 108 235
+ 9304 9326
+ 4641 9327
+ 61 9328
* 2543 109
* 1940 2875
= 1 9331
= 9331 1
* 3020 1416
* 3480 2984
= 9335 1
+ 61 9304
+ 4641 9326
+ 9337 9338
* 5 17
+ 9340 9309
* 123 698
+ 4647 9342
+ 9341 9343
= 9344 1
+ 9304 9338
+ 61 9346
+ 9309 9343
+ 9340 9348
+ 9340 1
= 9349 9350
+ 9309 4652
+ 9309 1
+ 4647 9353
= 9352 9354
+ 9326 8
+ 9326 1
+ 5 9357
= 9356 9358
all 9359
spec 34 9304 1228
spec 9360 4641 9361
spec 9355 9326 9362
refl 9347
law 9364
subst 9351 9346 9328 9363 9365
+ 9341 1
+ 9340 9353
= 9367 9368
* 17 108
+ 9370 5
+ 9371 1
+ 9370 8
= 9372 9373
all 9374
spec 23 61 1228
spec 9375 9304 9376
spec 9369 9338 9377
subst 9345 9347 9329 9366 9378
* 5 1416
* 235 1416
+ 9380 9381
* 17 2984
* 698 2984
+ 9383 9384
= 9385 1
+ 9337 9381
+ 9341 9384
= 9388 9367
= 9384 1
+ 408 9292
+ 699 9298
= 9392 1
+ 4641 9292
+ 4647 9298
= 9395 4652
spec 4681 108 4682
refl 9394
law 9398
subst 9396 9292 9326 9397 9399
+ 1 9298
= 9392 9401
refl 9391
law 9403
subst 9402 408 4641 4683 9404
subst 9393 9394 9338 9400 9405
* 698 8
+ 699 701
= 9407 9408
spec 7816 1 7817
spec 9409 108 9410
subst 9390 9391 9338 9406 9411
refl 9387
law 9413
subst 9389 9381 9338 9412 9414
+ 1 9384
= 9385 9416
= 9383 1
+ 56 9304
+ 66 9309
+ 1 9309
= 9420 9421
refl 9419
law 9423
subst 9422 56 61 1352 9424
spec 1386 1 1387
spec 69 108 9426
subst 9418 9419 9337 9425 9427
refl 9382
law 9429
subst 9417 9380 9337 9428 9430
subst 9386 9387 9339 9415 9431
* 3480 1
+ 67 701
= 9433 9434
* 131 1
+ 302 56
= 9436 9437
all 9438
spec 77 5 1228
spec 9439 235 9440
spec 9435 1416 9441
subst 9336 9382 9339 9432 9442
subst 9336 9339 9329 9379 9443
* 3020 109
* 3480 2875
= 9446 9433
refl 9445
law 9448
subst 9447 109 1416 3746 9449
* 1 2875
= 9331 9451
refl 9330
law 9453
subst 9452 2543 3020 3022 9454
subst 9333 9445 9334 9450 9455
subst 9333 9334 9329 9444 9456
subst 9332 9330 9329 9457 9454
+ 4641 9304
+ 61 9459
+ 9326 9460
+ 4647 9309
+ 9340 9462
+ 9342 9463
= 9464 1
+ 9326 9459
+ 61 9466
+ 9342 9462
+ 9340 9468
= 9469 9350
= 9468 1
+ 9326 9304
+ 4641 9472
+ 9342 9309
+ 4647 9474
= 9475 4652
+ 9342 1
+ 1 9342
= 9477 9478
spec 15 9326 1228
spec 9479 9304 9480
refl 9473
law 9482
subst 9476 9472 9327 9481 9483
+ 9342 4652
+ 4647 9477
= 9485 9486
* 235 970
+ 9488 8
+ 9488 1
+ 5 9490
= 9489 9491
all 9492
spec 34 9326 1228
spec 9493 4641 9494
spec 9487 9304 9495
subst 9471 9473 9328 9484 9496
refl 9467
law 9498
subst 9470 9466 9328 9497 9499
+ 9342 9350
+ 9340 9477
= 9501 9502
spec 9493 61 9494
spec 9503 9459 9504
subst 9465 9467 9329 9500 9505
* 2543 1
+ 9304 9507
+ 9326 9508
+ 9342 9316
= 9510 9477
= 9316 1
+ 61 4641
+ 9304 9513
+ 9340 4647
+ 9309 9515
= 9516 1
+ 9304 4641
+ 61 9518
+ 9309 4647
+ 9340 9520
= 9521 9350
= 9353 9421
spec 15 9304 1228
spec 9523 4641 9524
refl 9519
law 9526
subst 9522 9518 9459 9525 9527
+ 9309 9350
= 9529 9368
spec 9360 61 9361
spec 9530 4641 9531
subst 9517 9519 9460 9528 9532
= 9316 9353
= 9315 1
* 3020 1
* 3480 5
= 9537 1
+ 56 408
+ 66 699
= 9540 1
+ 61 408
+ 9340 699
= 9543 9350
refl 9542
law 9545
subst 9544 408 4641 4683 9546
= 9540 4687
refl 9539
law 9549
subst 9548 56 61 1352 9550
subst 9541 9542 9513 9547 9551
spec 9435 1 9441
subst 9538 9539 9513 9552 9553
= 9315 61
refl 9507
law 9556
subst 9555 2543 3020 3022 9557
subst 9535 9536 9513 9554 9558
refl 9508
law 9560
subst 9534 9507 9513 9559 9561
subst 9512 9514 9460 9533 9562
refl 9509
law 9564
subst 9511 9508 9460 9563 9565
+ 1 9316
= 9317 9567
+ 9292 9508
refl 9569
law 9570
subst 9568 9292 9326 9397 9571
subst 9325 9509 9461 9566 9572
subst 9325 9461 9329 9506 9573
subst 9325 9329 9330 9458 9574
subst 9319 109 17 9324 9575
subst 9312 2543 123 9314 9576
mp 9307 9308 9577
intro 9578
mp 9303 1228 9579
intro 9580
gen 9581
mp 112 1228 9582
intro 9583
dne 9584
mp 9297 1228 9585
intro 9586
gen 9587
mp 127 1228 9588
intro 9589
dne 9590
intro 9591
intro 9592
gen 9593
gen 9594
gen 9595
gen 9596
mp 154 9291 9597
intro 9598
= 3812 129
imp 9600 80
all 9601
imp 9602 80
+ 981 1
= 9604 967
imp 9605 80
all 9606
imp 9607 80
+ 967 8
= 9609 129
spec 9606 8 1228
+ 981 18
= 9612 1416
= 9612 6917
= 9612 1
+ 5 943
+ 1 9616
+ 2543 109
+ 1940 2875
= 1 9619
= 9619 1
+ 3020 1416
+ 3480 2984
= 9623 1
+ 1 943
+ 5 9625
spec 32 943 1440
+ 235 1416
+ 5 9628
+ 698 2984
+ 17 9630
= 9631 25
= 9630 1
+ 1 967
+ 5 981
= 9635 8
refl 9634
law 9637
subst 9636 967 943 2553 9638
spec 2522 1 2523
spec 6323 108 9640
subst 9633 9634 9625 9639 9641
refl 9629
law 9643
subst 9632 9628 9625 9642 9644
+ 3480 1
+ 17 2507
= 9646 9647
spec 1451 235 1452
spec 9648 1416 9649
subst 9624 9629 9626 9645 9650
subst 9624 9626 9617 9627 9651
+ 3020 109
+ 3480 2875
= 9654 9646
refl 9653
law 9656
subst 9655 109 1416 3746 9657
+ 1 2875
= 9619 9659
refl 9618
law 9661
subst 9660 2543 3020 3022 9662
subst 9621 9653 9622 9658 9663
subst 9621 9622 9617 9652 9664
subst 9620 9618 9617 9665 9662
+ 943 13
+ 2271 1242
= 9668 1
+ 1 3020
+ 108 9670
+ 5 3480
+ 123 9672
= 9673 1
+ 108 3020
+ 1 9675
+ 123 3480
+ 5 9677
= 9678 8
spec 2987 235 2992
refl 9676
law 9681
subst 9679 9675 9616 9680 9682
spec 2990 1 2991
spec 1425 3020 9684
subst 9674 9676 9617 9683 9685
+ 235 13
+ 108 9687
+ 698 1242
+ 123 9689
= 9690 124
= 9689 1
+ 1 2543
+ 5 1940
= 9694 8
refl 9693
law 9696
subst 9695 2543 3020 3022 9697
spec 6323 5 9640
subst 9692 9693 9670 9698 9699
refl 9688
law 9701
subst 9691 9687 9670 9700 9702
spec 2542 13 2549
subst 9669 9688 9671 9703 9704
subst 9669 9671 9617 9686 9705
+ 943 8
+ 2271 18
= 9708 2541
refl 9707
law 9710
subst 9709 8 13 1231 9711
= 9612 1413
refl 9609
law 9714
subst 9713 967 943 2553 9715
subst 9615 9707 9667 9712 9716
subst 9615 9667 9617 9706 9717
subst 9615 9617 9618 9666 9718
subst 9614 109 17 9324 9719
subst 9613 2543 123 9314 9720
mp 9610 9611 9721
intro 9722
mp 9608 1228 9723
intro 9724
gen 9725
mp 112 1228 9726
intro 9727
dne 9728
mp 9603 1228 9729
intro 9730
gen 9731
mp 127 1228 9732
intro 9733
dne 9734
intro 9735
intro 9736
gen 9737
gen 9738
gen 9739
gen 9740
mp 141 9599 9741
intro 9742
= 1423 17
spec 7981 8 1228
+ 235 18
= 9746 1
= 9746 13
refl 2875
law 9749
subst 876 2875 108 1228 9750
refl 108
law 9752
subst 3074 108 2875 9751 9753
+ 1 2984
+ 875 5
= 1 9756
= 9756 1
+ 3460 5
= 9759 1
+ 5 2898
spec 32 123 1440
+ 17 2543
= 9763 25
spec 2530 1 2531
refl 1424
law 9766
subst 9764 124 2898 9765 9767
+ 17 2528
= 6816 9769
spec 1451 123 1452
spec 9770 1 9771
subst 9760 1424 9761 9768 9772
subst 9760 9761 9755 9762 9773
= 9756 13
refl 4670
law 9776
subst 9775 2875 2984 2997 9777
subst 9758 9265 9755 9774 9778
subst 9757 4670 9755 9779 9777
+ 123 13
+ 235 1242
= 9782 1
+ 5 875
= 9784 8
refl 9659
law 9786
subst 9785 2875 2984 2997 9787
spec 6324 1 6325
spec 2989 5 9789
subst 9783 9659 9755 9788 9790
= 9746 2528
refl 1423
law 9793
subst 9792 8 13 1231 9794
subst 9747 9781 9755 9791 9795
subst 9747 9755 4670 9780 9796
subst 9748 2875 108 9754 9797
subst 9747 109 17 9324 9798
mp 9744 9745 9799
intro 9800
mp 7983 1228 9801
intro 9802
gen 9803
mp 112 1228 9804
intro 9805
dne 9806
mp 4040 1228 9807
intro 9808
gen 9809
mp 112 1228 9810
intro 9811
dne 9812
intro 9813
intro 9814
gen 9815
gen 9816
gen 9817
mp 122 9743 9818
intro 9819
= 1320 1
spec 102 0 1228
= 5297 1
subst 9823 5 1 1228 7116
mp 9821 9822 9824
intro 9825
intro 9826
gen 9827
gen 9828
mp 107 9820 9829
intro 9830
= 1314 189
spec 96 51 1228
= 1 6
subst 9834 189 226 1334 9060
subst 1318 226 189 9835 1316
mp 9832 9833 9836
intro 9837
gen 9838
mp 99 9831 9839
intro 9840
spec 91 1 1228
mp 3 9842 5567
intro 9843
gen 9844
mp 94 9841 9845
intro 9846
spec 86 0 1228
mp 1130 9848 1324
intro 9849
gen 9850
mp 89 9847 9851
intro 9852
spec 81 0 1228
mp 1133 9854 1470
intro 9855
gen 9856
mp 84 9853 9857
intro 9858
* 462 5
= 9860 1
* 1 18
* 5 462
= 9863 1
+ 1349 61
+ 9304 9340
= 9866 1
+ 67 61
+ 144 9340
= 9869 3620
spec 63 1 1228
spec 62 5 9871
refl 9868
law 9873
subst 9870 61 56 9872 9874
+ 1 9340
= 9866 9876
spec 62 17 9871
refl 9865
law 9879
subst 9877 1349 67 9878 9880
subst 9867 9868 74 9875 9881
* 5 109
+ 9304 56
= 9883 9884
spec 71 1 1228
spec 70 17 9886
spec 9885 5 9887
subst 9864 9865 74 9882 9888
* 462 1
* 1 462
= 9890 9891
spec 63 18 1228
spec 9892 1 9893
subst 9861 9862 74 9889 9894
gen 9895
gen 9896
gen 9897
mp 78 9859 9898
intro 9899
* 17 1120
* 17 189
+ 66 9902
= 9901 9903
imp 69 9904
all 9905
* 5 1129
+ 56 3607
= 9907 9908
ind 69
* 17 1320
= 9911 1
= 66 1
+ 56 0
+ 66 0
= 9915 339
= 1 3613
refl 3607
law 9918
subst 9917 3607 0 3645 9919
refl 9914
law 9921
subst 9916 0 3607 9920 9922
= 1 9915
add0 56
law 9925
subst 9924 9914 56 9926 9922
subst 9913 9914 9908 9923 9927
= 9911 67
refl 9907
law 9930
subst 9929 1129 1 1324 9931
subst 9912 56 9908 9928 9932
mp 9909 9910 9933
* 108 1235
= 9935 1
* 17 9
* 108 1238
= 9938 1
+ 65 17
* 108 18
+ 9941 108
= 9942 1
+ 68 17
+ 565 144
+ 9945 108
= 9946 1
+ 67 17
+ 66 9948
+ 144 108
+ 565 9950
= 9951 566
* 108 6
= 1 9953
mulS 17 1
law 9955
refl 9902
law 9957
subst 9954 9902 9948 9956 9958
refl 9949
law 9960
subst 9952 9948 9902 9959 9961
+ 9945 1
+ 565 3620
= 9963 9964
+ 5611 1
+ 262 8
= 9966 9967
all 9968
spec 23 66 1228
spec 9969 67 9970
spec 9965 17 9971
subst 9947 9949 9903 9962 9972
= 9942 1416
refl 9940
law 9975
subst 9974 65 68 1228 9976
subst 9943 9944 9903 9973 9977
mulS 17 8
law 9979
subst 9939 9940 9903 9978 9980
= 9935 302
addS 5 1
law 9983
refl 9901
law 9985
subst 9982 1120 9 9984 9986
subst 9936 9937 9903 9981 9987
intro 9988
gen 9989
mp 9906 9934 9990
gen 9991
gen 9992
mp 72 9900 9993
intro 9994
* 189 5
= 1124 9996
imp 62 9997
all 9998
= 1132 48
ind 62
= 3607 1
= 1 646
refl 48
law 10004
subst 10003 48 0 5301 10005
subst 10002 0 48 10006 1470
mp 10000 10001 10007
= 1346 1
* 6 17
= 1 10010
spec 59 1 1228
spec 58 5 10012
refl 9996
law 10014
subst 10011 9996 1345 10013 10015
subst 1348 56 61 1228 1354
subst 10009 1345 9996 10016 10017
mulS 5 1
law 10019
subst 1344 1125 9996 10018 10020
intro 10021
gen 10022
mp 9999 10008 10023
gen 10024
mp 64 9995 10025
intro 10026
* 6 189
+ 1124 189
= 10028 10029
imp 58 10030
all 10031
+ 1132 0
= 6046 10033
ind 58
= 6050 1
= 1 4465
add0 1132
law 10038
refl 10033
law 10040
subst 10037 10033 1132 10039 10041
= 1 3607
refl 1132
law 10044
subst 10043 1132 0 1470 10045
subst 4504 1132 10033 10042 10046
subst 10036 0 10033 10047 6054
mp 10034 10035 10048
* 164 6
= 10050 1
+ 8247 164
= 10052 1
+ 57 6
+ 66 5
+ 10055 164
= 10056 1
+ 57 5
s 10058
+ 10055 17
s 10060
= 10061 1
+ 1125 1
s 10063
+ 1346 5
s 10065
= 10066 1
+ 1125 189
+ 1346 6
= 10069 9084
= 1 1343
subst 10071 1124 1125 10020 1394
refl 10068
law 10073
subst 10070 1125 1124 10072 10074
= 1 10069
addS 1125 1
law 10077
subst 10076 10068 10064 10078 10074
subst 10067 10068 10029 10075 10079
= 10061 189
+ 10055 1
+ 339 5
= 10082 10083
+ 5558 1
+ 566 5
= 10085 10086
all 10087
spec 29 56 1228
spec 10088 1 10089
spec 10084 5 10090
refl 10059
law 10092
subst 10081 10058 10063 10091 10093
subst 10062 10064 10029 10080 10094
addS 57 5
law 10096
subst 10057 10059 10029 10095 10097
= 10052 9088
subst 10099 55 57 1228 6189
subst 10053 10054 10029 10098 10100
mulS 6 1
law 10102
subst 10051 6187 10029 10101 10103
intro 10104
gen 10105
mp 10032 10049 10106
gen 10107
mp 60 10027 10108
intro 10109
= 1362 1
+ 1132 1
+ 3607 5
= 10113 1
= 10113 13
refl 10112
law 10116
subst 10115 1132 0 1470 10117
subst 10114 2 1 5567 10118
mulS 1 0
law 10120
subst 10111 10112 1 10119 10121
gen 10122
mp 54 10110 10123
intro 10124
* 0 189
= 10126 0
imp 49 10127
all 10128
* 0 0
= 10130 0
ind 49
mul0 0
law 10133
mp 10131 10132 10134
* 0 6
= 10136 1
+ 48 0
+ 646 0
= 10139 1
add0 48
law 10141
subst 10140 48 0 1228 10142
mulS 0 1
law 10144
subst 10137 10138 0 10143 10145
intro 10146
gen 10147
mp 10129 10135 10148
mp 50 10125 10149
intro 10150
= 109 25
imp 10152 5194
= 124 8
imp 10154 5626
all 10155
spec 40 17 1228
spec 10156 5 10157
spec 10153 1 10158
= 489 1
spec 14 5 1315
subst 10160 13 8 10161 1228
subst 7001 42 8 10162 1444
mp 36 10159 10163
intro 10164
gen 10165
gen 10166
gen 10167
mp 47 10151 10168
intro 10169
+ 17 189
= 10171 1120
imp 10172 37
imp 38 10173
all 10174
= 1320 1129
imp 10176 100
ind 38
subst 9823 1129 1 1324 1228
subst 279 1320 1 10179 7119
intro 10180
mp 10177 10178 10181
= 813 9
inj 25 8
law 10184
+ 108 6
= 10186 1
subst 10187 1120 9 9984 1228
= 1 10186
addS 17 1
law 10190
refl 10171
law 10192
subst 10189 10171 813 10191 10193
subst 3949 10171 9 10188 10194
mp 10183 10185 10195
mp 36 1228 10196
intro 10197
intro 10198
gen 10199
mp 10175 10182 10200
gen 10201
gen 10202
mp 41 10170 10203
intro 10204
subst 1405 1262 31 1454 1460
= 1 1404
+ 462 1
+ 108 25
= 10208 10209
spec 4672 5 4673
spec 10210 1 10211
subst 10207 19 20 10212 1459
subst 1409 19 31 10206 10213
gen 10214
gen 10215
gen 10216
mp 35 10205 10217
intro 10218
+ 131 17
= 1 10220
spec 4672 1 4673
spec 1450 5 10222
refl 26
law 10224
subst 10221 26 1410 10223 10225
subst 1409 1410 26 10226 1434
subst 1405 20 26 10227 10212
gen 10228
gen 10229
gen 10230
mp 30 10219 10231
intro 10232
+ 18 189
+ 17 1120
= 10234 10235
imp 21 10236
all 10237
+ 8 0
+ 5 1129
= 10239 10240
ind 21
+ 18 0
= 10243 1
= 18 25
= 1 1320
refl 1129
law 10247
subst 10246 1129 1 1324 10248
subst 10245 1 1129 10249 2262
add0 8
law 10251
subst 10244 8 10240 10250 10252
mp 10241 10242 10253
+ 462 6
= 10255 1
s 19
s 1404
= 10258 1
s 20
s 1407
= 10261 1
+ 17 9
+ 108 1238
= 10264 109
= 1 1235
subst 10266 1120 9 9984 1336
refl 10263
law 10268
subst 10265 9 1120 10267 10269
= 1 10264
addS 17 8
law 10272
subst 10271 10263 10260 10273 10269
subst 10262 10263 10235 10270 10274
= 10258 189
refl 10257
law 10277
subst 10276 19 20 1228 10278
subst 10259 10260 10235 10275 10279
addS 18 1
law 10281
subst 10256 10257 10235 10280 10282
intro 10283
gen 10284
mp 10238 10254 10285
gen 10286
gen 10287
mp 24 10233 10288
intro 10289
= 1120 3988
imp 14 10291
all 10292
= 1129 2
ind 14
= 1 7557
refl 2
law 10297
subst 10296 2 1 5567 10298
subst 9821 1 2 10299 1324
mp 10294 10295 10300
= 1 3991
spec 11 1 1228
spec 10 5 10303
subst 10302 3988 1269 10304 3997
subst 1287 8 13 1228 1289
subst 1240 1269 3988 10305 10306
subst 1236 9 3988 10307 9984
intro 10308
gen 10309
mp 10293 10301 10310
gen 10311
mp 16 10290 10312
intro 10313
+ 6 189
s 1120
= 10315 10316
imp 10 10317
all 10318
+ 189 0
= 10320 1319
ind 10
+ 6 0
= 10323 1
subst 9038 1 1129 10249 9060
add0 189
law 10326
subst 10324 189 1319 10325 10327
mp 10321 10322 10328
+ 164 6
= 10330 1
s 7
s 3667
= 10333 1
s 9
s 1238
= 10336 189
refl 10335
law 10338
subst 10337 9 1120 10267 10339
= 10333 189
refl 10332
law 10342
subst 10341 7 9 1228 10343
subst 10334 10335 10316 10340 10344
addS 6 1
law 10346
subst 10331 10332 10316 10345 10347
intro 10348
gen 10349
mp 10319 10329 10350
gen 10351
mp 12 10314 10352
intro 10353
+ 0 189
= 10355 189
imp 3 10356
all 10357
= 4470 0
ind 3
mp 10359 10360 4472
+ 0 6
= 10362 1
s 2
s 7557
= 10365 189
refl 10364
law 10367
subst 10366 2 1 1228 10368
addS 0 1
law 10370
subst 10363 10364 189 10369 10371
intro 10372
gen 10373
mp 10358 10361 10374
mp 4 10354 10375"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 18
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 18 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (((((((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n1 + (n2 + n3))) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = (n0 * n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = n0) → (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = (n1 + n3)))))) → ((((n0 = 0) → (n5 = (n4 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n4 + n2)))))) → ((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n1 + (n2 + n3))))))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = (n0 * n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (n0 * n1)))))) → (n2 = 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n2) = n1))))) → (((n2 + n3) = n0) → ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + n3)))))) → (n4 = 0))))))))))))))))) :=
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
