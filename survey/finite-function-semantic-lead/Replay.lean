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
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10
= 393 6
imp 432 10
all 433
imp 434 10
= 3 222
imp 436 10
all 437
imp 438 10
+ 123 2
= 440 4
imp 441 10
all 442
imp 443 10
* 1 110
s 445
= 25 446
imp 447 10
all 448
imp 449 10
* 2 446
+ 451 14
= 86 452
imp 453 10
all 454
imp 455 10
imp 456 10
imp 450 457
imp 458 10
* 123 152
s 460
= 32 461
imp 462 10
all 463
imp 464 10
* 2 461
+ 466 6
= 103 467
imp 468 10
all 469
imp 470 10
imp 471 10
imp 465 472
imp 473 10
+ 14 6
s 475
+ 476 2
* 1 152
s 478
= 477 479
imp 480 10
all 481
imp 482 10
* 2 479
+ 484 475
= 103 485
imp 486 10
all 487
imp 488 10
imp 489 10
imp 483 490
imp 491 10
imp 474 492
imp 459 493
imp 444 494
imp 439 495
all 496
all 497
all 498
= 25 4
imp 500 10
all 501
imp 502 10
= 31 14
* 24 103
s 505
= 32 506
imp 507 10
all 508
imp 509 10
* 2 506
+ 511 6
= 110 512
imp 513 10
all 514
imp 515 10
imp 516 10
imp 510 517
imp 518 10
* 24 145
s 520
= 32 521
imp 522 10
all 523
imp 524 10
* 2 521
+ 526 6
= 152 527
imp 528 10
all 529
imp 530 10
imp 531 10
imp 525 532
imp 533 10
imp 519 534
imp 504 535
imp 503 536
all 537
all 538
= 260 6
imp 540 10
all 541
imp 542 10
* 31 40
s 544
= 200 545
imp 546 10
all 547
imp 548 10
* 2 545
+ 550 198
= 145 551
imp 552 10
all 553
imp 554 10
imp 555 10
imp 549 556
imp 557 10
imp 375 558
imp 543 559
all 560
imp 561 10
imp 539 562
imp 563 10
imp 564 10
imp 499 565
imp 566 10
* 1 40
s 568
= 25 569
imp 570 10
all 571
imp 572 10
* 2 569
+ 574 14
= 145 575
imp 576 10
all 577
imp 578 10
imp 579 10
imp 573 580
imp 581 10
* 123 26
s 583
= 32 584
imp 585 10
all 586
imp 587 10
* 2 584
+ 589 6
= 33 590
imp 591 10
all 592
imp 593 10
imp 594 10
imp 588 595
imp 596 10
* 1 26
s 598
= 477 599
imp 600 10
all 601
imp 602 10
* 2 599
+ 604 475
= 33 605
imp 606 10
all 607
imp 608 10
imp 609 10
imp 603 610
imp 611 10
imp 597 612
imp 582 613
imp 444 614
imp 439 615
all 616
all 617
all 618
* 24 222
s 620
= 32 621
imp 622 10
all 623
imp 624 10
* 2 621
+ 626 6
= 26 627
imp 628 10
all 629
imp 630 10
imp 631 10
imp 625 632
imp 633 10
imp 49 634
imp 504 635
imp 503 636
all 637
all 638
* 31 4
s 640
= 200 641
imp 642 10
all 643
imp 644 10
* 2 641
+ 646 198
= 222 647
imp 648 10
all 649
imp 650 10
imp 651 10
imp 645 652
imp 653 10
imp 375 654
imp 543 655
all 656
imp 657 10
imp 639 658
imp 659 10
imp 660 10
imp 619 661
imp 662 10
= 25 479
imp 664 10
all 665
imp 666 10
+ 484 14
= 103 668
imp 669 10
all 670
imp 671 10
imp 672 10
imp 667 673
imp 674 10
= 32 599
imp 676 10
all 677
imp 678 10
+ 604 6
= 33 680
imp 681 10
all 682
imp 683 10
imp 684 10
imp 679 685
imp 686 10
imp 687 249
imp 675 688
imp 320 689
all 690
all 691
all 692
= 32 569
imp 694 10
all 695
imp 696 10
+ 574 6
= 145 698
imp 699 10
all 700
imp 701 10
imp 702 10
imp 697 703
imp 704 10
imp 705 249
imp 459 706
imp 439 707
all 708
all 709
all 710
imp 693 711
imp 663 712
imp 567 713
imp 435 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
imp 725 10
imp 431 726
imp 727 10"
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
imp 186 89
imp 717 204
all 718
all 719
= 665 364
imp 721 89
all 722
imp 723 89
s 283
+ 725 1
= 726 127
imp 727 89
all 728
imp 729 89
v n12
* 283 731
s 732
= 169 733
imp 734 89
all 735
imp 736 89
v n13
* 1 733
+ 739 17
= 738 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 737 745
imp 746 89
v n10
* 725 748
s 749
= 7 750
imp 751 89
all 752
imp 753 89
v n11
* 1 750
+ 756 5
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
s 18
+ 765 1
* 283 748
s 767
= 766 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 18
= 755 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 764 781
imp 747 782
imp 730 783
imp 724 784
all 785
all 786
all 787
= 169 127
imp 789 89
all 790
imp 791 89
= 6 17
* 168 755
s 794
= 7 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 5
= 731 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
v n9
* 168 809
s 810
= 7 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 5
= 748 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 808 824
imp 793 825
imp 792 826
all 827
all 828
* 6 690
s 830
= 216 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 0
= 809 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 379 844
imp 121 845
all 846
imp 847 89
imp 829 848
imp 849 89
imp 850 89
imp 788 851
imp 852 89
* 283 690
s 854
= 169 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 17
= 809 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
* 725 512
s 869
= 7 870
imp 871 89
all 872
imp 873 89
* 1 870
+ 875 5
= 519 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
* 283 512
s 884
= 766 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 18
= 519 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 883 898
imp 868 899
imp 730 900
imp 724 901
all 902
all 903
all 904
= 7 381
imp 906 89
all 907
imp 908 89
* 1 381
+ 910 5
= 512 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 699 918
imp 793 919
imp 792 920
all 921
all 922
= 216 425
imp 924 89
all 925
imp 926 89
* 1 425
+ 928 0
= 364 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 379 936
imp 121 937
all 938
imp 939 89
imp 923 940
imp 941 89
imp 942 89
imp 905 943
imp 944 89
= 665 127
imp 946 89
all 947
imp 948 89
= 169 768
imp 950 89
all 951
imp 952 89
+ 773 17
= 755 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
= 7 885
imp 962 89
all 963
imp 964 89
+ 890 5
= 519 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 104
imp 961 974
imp 949 975
all 976
all 977
all 978
= 7 855
imp 980 89
all 981
imp 982 89
+ 860 5
= 809 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
imp 991 104
imp 747 992
imp 724 993
all 994
all 995
all 996
imp 979 997
imp 945 998
imp 853 999
imp 108 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
= 665 512
imp 1012 89
all 1013
imp 1014 89
* 283 738
s 1016
= 169 1017
imp 1018 89
all 1019
imp 1020 89
v n14
* 1 1017
+ 1023 17
= 1022 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1021 1029
imp 1030 89
* 283 755
s 1032
= 7 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 5
= 731 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
+ 5 17
s 1047
+ 1048 1
* 725 755
s 1050
= 1049 1051
imp 1052 89
all 1053
imp 1054 89
* 1 1051
+ 1056 1047
= 731 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1055 1062
imp 1063 89
imp 1046 1064
imp 1031 1065
imp 1015 1066
all 1067
all 1068
all 1069
* 283 809
s 1071
= 169 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 17
= 748 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
* 283 519
s 1086
= 7 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 5
= 690 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
* 725 519
s 1101
= 1049 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 1047
= 690 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1100 1115
imp 1085 1116
imp 1015 1117
all 1118
all 1119
all 1120
* 51 690
s 1122
= 216 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 0
= 809 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
* 51 127
s 1137
= 216 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 0
= 364 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
= 7 1072
imp 1152 89
all 1153
imp 1154 89
+ 1077 5
= 748 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1155 1161
imp 1162 89
= 17 127
+ 1 112
= 5 1165
imp 1164 1166
imp 1164 89
imp 1168 104
imp 1169 89
imp 1167 1170
imp 1171 89
imp 1163 1172
imp 1031 1173
imp 1015 1174
all 1175
all 1176
all 1177
= 113 512
imp 1179 89
all 1180
imp 1181 89
= 169 1087
imp 1183 89
all 1184
imp 1185 89
+ 1092 17
= 690 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
= 113 364
imp 1195 89
all 1196
imp 1197 89
= 1 5
imp 1198 1199
+ 563 1
= 1201 112
imp 1202 89
all 1203
imp 1204 89
+ 5 112
= 1 1206
imp 1205 1207
imp 1208 89
imp 1200 1209
imp 1210 89
imp 1046 1211
imp 1194 1212
imp 1182 1213
all 1214
all 1215
all 1216
imp 1178 1217
imp 1151 1218
imp 1136 1219
imp 1121 1220
imp 1070 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
all 1231
all 1232
= 7 384
imp 1234 89
all 1235
imp 1236 89
* 1 384
+ 1238 5
= 512 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
* 725 364
s 1247
= 1049 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 1047
= 512 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1246 1261
imp 1194 1262
imp 949 1263
all 1264
all 1265
all 1266
* 51 17
s 1268
= 216 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 0
= 112 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
* 6 364
s 1283
= 216 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 0
= 512 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
imp 379 1297
all 1298
= 364 643
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 641 1304
imp 1305 89
imp 1306 191
imp 375 1307
all 1308
all 1309
imp 1299 1310
imp 1282 1311
imp 1267 1312
all 1313
all 1314
all 1315
all 1316
all 1317
imp 1318 89
imp 1233 1319
imp 1320 89
imp 1321 89
imp 716 1322
imp 1323 89
hyp
mp 716 1325 1325
= 169 1102
imp 1327 89
all 1328
imp 1329 89
+ 1107 17
= 690 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
= 7 1051
imp 1339 89
all 1340
imp 1341 89
+ 1056 5
= 731 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 724 1199
= 1201 283
imp 1352 89
all 1353
imp 1354 89
imp 1355 1207
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1350 1359
imp 1338 1360
imp 1015 1361
all 1362
all 1363
imp 1216 1364
all 1365
= 2 364
imp 1367 89
all 1368
imp 1369 89
* 51 512
s 1371
= 169 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 17
= 519 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
* 51 748
s 1386
= 7 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 5
= 755 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
= 2 127
imp 1401 89
all 1402
imp 1403 89
imp 1404 1199
= 562 0
imp 1406 89
all 1407
imp 1408 89
= 1 1047
imp 1409 1410
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1400 1414
imp 1385 1415
imp 1370 1416
all 1417
all 1418
ind 1216
= 5 0
= 1 17
refl 5
law 1423
subst 1422 5 0 1325 1424
subst 104 0 5 1425 1325
intro 1426
mp 1405 1325 1427
= 562 127
imp 1429 89
all 1430
imp 1431 89
spec 181 112 1325
= 1201 0
imp 1434 89
all 1435
imp 1436 89
= 1201 5
imp 1438 89
all 1439
imp 1440 89
imp 97 1441
imp 1437 1442
s 512
+ 1444 1
= 1445 17
imp 1446 89
all 1447
imp 1448 89
= 1445 5
imp 1450 89
all 1451
imp 1452 89
imp 108 1453
imp 1449 1454
all 1455
spec 125 283 1325
spec 1456 0 1457
spec 1443 112 1458
mp 1409 1459 1325
spec 97 112 1325
mp 1404 1460 1461
mp 1432 1433 1462
intro 1463
dne 1464
intro 1465
mp 1411 1428 1466
intro 1467
intro 1468
= 216 1387
imp 1470 89
all 1471
imp 1472 89
+ 1392 0
= 755 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
* 51 755
s 1482
= 169 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 17
= 731 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
= 7 1483
imp 1497 89
all 1498
imp 1499 89
+ 1488 5
= 731 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 104
imp 1496 1509
* 51 731
s 1511
= 169 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 17
= 738 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
= 7 1512
imp 1526 89
all 1527
imp 1528 89
+ 1517 5
= 738 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 104
imp 1525 1538
all 1539
= 7 1017
imp 1541 89
all 1542
imp 1543 89
+ 1023 5
= 1022 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 104
imp 1031 1553
all 1554
all 1555
v n15
= 1557 462
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 460 1562
imp 1563 89
= 1557 617
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 616 1569
imp 1570 89
imp 1571 104
imp 1564 1572
all 1573
all 1574
all 1575
spec 630 748 1325
spec 1576 809 1577
spec 1556 0 1578
spec 1540 1 1579
spec 1510 0 1580
mp 1400 1581 1325
mp 1481 1582 1325
mp 191 1469 1583
intro 1584
= 216 1372
imp 1586 89
all 1587
imp 1588 89
+ 1377 0
= 519 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
* 51 519
s 1598
= 665 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 112
= 690 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
= 7 1599
imp 1613 89
all 1614
imp 1615 89
+ 1604 5
= 690 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
= 17 1
imp 1624 1625
imp 1612 1626
= 169 1123
imp 1628 89
all 1629
imp 1630 89
+ 1128 17
= 809 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
= 7 1123
imp 1640 89
all 1641
imp 1642 89
+ 1128 5
= 809 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 1651 104
imp 1639 1652
all 1653
imp 1163 104
imp 1085 1655
all 1656
all 1657
= 755 462
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 460 1663
imp 1664 89
= 755 617
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 616 1670
imp 1671 89
imp 1672 104
imp 1665 1673
all 1674
all 1675
all 1676
spec 630 512 1325
spec 1677 364 1678
spec 1658 0 1679
spec 1654 5 1680
spec 1627 0 1681
mp 1385 1682 1325
mp 1597 1683 1325
mp 1421 1585 1684
intro 1685
intro 1686
intro 1687
gen 1688
gen 1689
mp 1419 1420 1690
* 561 1022
s 1692
= 7 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 5
= 1557 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
all 1707
* 168 1557
s 1709
= 7 1710
imp 1711 89
all 1712
imp 1713 89
v n16
* 1 1710
+ 1716 5
= 1715 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1714 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
v n17
= 1728 318
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 307 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
spec 335 738 1325
spec 1739 731 1740
spec 1727 17 1741
= 562 512
imp 1743 89
all 1744
imp 1745 89
= 5 17
imp 1746 1747
= 1445 561
imp 1749 89
all 1750
imp 1751 89
+ 17 127
= 5 1753
imp 1752 1754
imp 1755 89
imp 1748 1756
imp 1757 89
* 563 755
s 1759
= 7 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 5
= 731 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
all 1774
* 168 731
s 1776
= 7 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 5
= 738 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
= 1022 318
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 307 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
all 1803
spec 335 748 1325
spec 1804 809 1805
spec 1793 112 1806
= 1201 519
imp 1808 89
all 1809
imp 1810 89
= 17 112
imp 1811 1812
s 519
+ 1814 1
= 1815 563
imp 1816 89
all 1817
imp 1818 89
+ 112 364
= 17 1820
imp 1819 1821
imp 1822 89
imp 1813 1823
imp 1824 89
* 1444 1022
s 1826
= 7 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 5
= 1557 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
all 1841
spec 1727 127 1741
= 1445 690
imp 1844 89
all 1845
imp 1846 89
= 112 127
imp 1847 1848
s 690
+ 1850 1
= 1851 1444
imp 1852 89
all 1853
imp 1854 89
+ 127 512
= 112 1856
imp 1855 1857
imp 1858 89
imp 1849 1859
imp 1860 89
* 1814 755
s 1862
= 7 1863
imp 1864 89
all 1865
imp 1866 89
* 1 1863
+ 1868 5
= 731 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1867 1874
imp 1875 89
imp 1876 89
all 1877
spec 1793 364 1806
= 1815 809
imp 1880 89
all 1881
imp 1882 89
= 127 364
imp 1883 1884
s 809
+ 1886 1
= 1887 1814
imp 1888 89
all 1889
imp 1890 89
+ 364 519
= 127 1892
imp 1891 1893
imp 1894 89
imp 1885 1895
imp 1896 89
+ 519 1
= 1898 809
imp 1899 89
all 1900
imp 1901 89
imp 1902 104
= 1887 519
imp 1904 89
all 1905
imp 1906 89
+ 1 519
= 5 1908
imp 1907 1909
imp 1910 89
imp 1903 1911
imp 1912 89
= 512 690
+ 17 519
= 112 1915
imp 1914 1916
imp 1914 89
= 112 17
imp 1918 1919
imp 1920 89
imp 1917 1921
imp 1922 89
= 364 42
= 127 1206
= 1 512
= 1 364
refl 127
law 1928
subst 1927 127 1206 1325 1929
= 1753 1
refl 364
law 1932
subst 1926 364 42 1325 1933
+ 1 127
= 1935 1206
subst 1422 5 1 1325 1424
= 8 1206
= 1 127
refl 112
law 1940
subst 1939 112 17 1325 1941
refl 42
law 1943
subst 1938 17 112 1942 1944
subst 1936 1 5 1937 1945
subst 1931 42 364 1934 1946
subst 1926 1206 127 1930 1947
intro 1948
= 1851 5
imp 1950 89
all 1951
imp 1952 89
= 519 1
imp 1954 89
imp 1953 1955
spec 189 512 1325
spec 1956 690 1957
mp 1883 1958 1325
mp 1918 1325 1959
mp 1919 1949 1960
intro 1961
= 1898 1814
imp 1963 89
all 1964
imp 1965 89
+ 690 1
= 1967 1850
imp 1968 89
all 1969
imp 1970 89
= 1967 5
imp 1972 89
all 1973
imp 1974 89
imp 1953 1975
imp 1971 1976
+ 809 1
= 1978 17
imp 1979 89
all 1980
imp 1981 89
= 1978 5
imp 1983 89
all 1984
imp 1985 89
imp 108 1986
imp 1982 1987
all 1988
spec 125 512 1325
spec 1989 1444 1990
spec 1977 690 1991
spec 102 512 1325
mp 1966 1992 1993
mp 1883 1994 1325
mp 1902 1325 1995
mp 104 1962 1996
intro 1997
mp 1885 1325 1998
+ 512 690
= 1 2000
+ 1 690
= 1753 2002
+ 1206 690
= 1935 2004
subst 1422 5 1908 1325 1424
+ 5 690
+ 2007 1
= 2008 2004
+ 2007 112
= 2010 1
+ 1 1915
+ 42 519
= 1 2004
+ 1206 1
+ 5 113
= 2015 2016
spec 23 1 1325
spec 22 17 2018
spec 2017 519 2019
refl 2013
law 2021
subst 2014 2013 2012 2020 2022
+ 519 17
+ 1 2024
+ 690 112
+ 5 2026
= 2027 8
= 1967 2002
spec 15 519 1325
spec 2029 17 2030
refl 2025
law 2032
subst 2028 2024 1915 2031 2033
+ 5 1967
= 2008 2035
spec 22 519 2018
spec 2036 17 2037
subst 2011 2025 2012 2034 2038
subst 2011 2012 2013 2023 2039
subst 2009 17 112 1942 2040
subst 2005 1908 5 2006 2041
subst 2003 42 364 1934 2042
subst 2001 1206 127 1930 2043
intro 2044
mp 1918 1325 1325
mp 1919 2045 2046
intro 2047
= 690 512
imp 2049 89
= 1978 519
imp 2051 89
all 2052
imp 2053 89
+ 748 1
= 2055 5
imp 2056 89
all 2057
imp 2058 89
= 809 1
imp 2060 89
s 748
+ 2062 1
= 2063 5
imp 2064 89
all 2065
imp 2066 89
imp 2061 2067
imp 2059 2068
spec 210 690 1325
spec 2069 512 2070
= 2063 6
imp 2072 89
all 2073
imp 2074 89
imp 2075 2059
spec 252 690 1325
spec 2076 512 2077
mp 1891 2078 1325
mp 2054 2071 2079
= 1 809
refl 690
law 2082
subst 2081 690 512 1325 2083
mp 1914 1325 2084
intro 2085
mp 2050 2080 2086
mp 1907 1325 2087
mp 1909 2048 2088
mp 1893 1325 2089
intro 2090
= 8 2004
subst 1939 112 1915 1325 1941
subst 2092 1915 112 2093 2023
subst 2005 1 5 1937 2094
subst 2003 42 364 1934 2095
subst 2001 1206 127 1930 2096
intro 2097
mp 1914 1325 1325
mp 1916 2098 2099
intro 2100
imp 1954 1975
spec 110 512 1325
spec 2102 690 2103
mp 1914 2104 1325
mp 1902 1325 2105
mp 104 2101 2106
mp 1893 1325 2107
intro 2108
mp 1918 2091 2109
intro 2110
dne 2111
intro 2112
mp 1894 1999 2113
intro 2114
intro 2115
s 1753
+ 2117 1
s 1814
* 2119 1557
s 2120
= 2118 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 1753
= 1715 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
= 1201 2121
imp 2135 89
all 2136
imp 2137 89
+ 2126 364
= 1715 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
s 1850
* 2147 1715
s 2148
= 1445 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 512
= 1728 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
= 7 2149
imp 2163 89
all 2164
imp 2165 89
+ 2154 5
= 1728 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
= 364 1
imp 2174 2175
imp 2162 2176
s 1886
* 2178 1728
s 2179
= 169 2180
imp 2181 89
all 2182
imp 2183 89
v n18
* 1 2180
+ 2186 17
= 2185 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2184 2192
imp 2193 89
= 7 2180
imp 2195 89
all 2196
imp 2197 89
+ 2186 5
= 2185 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 104
imp 2194 2207
all 2208
* 283 2185
s 2210
= 169 2211
imp 2212 89
all 2213
imp 2214 89
v n19
* 1 2211
+ 2217 17
= 2216 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2215 2223
imp 2224 89
= 7 2211
imp 2226 89
all 2227
imp 2228 89
+ 2217 5
= 2216 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 104
imp 2225 2238
all 2239
all 2240
v n20
= 2242 462
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 460 2247
imp 2248 89
= 2242 617
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 616 2254
imp 2255 89
imp 2256 104
imp 2249 2257
all 2258
all 2259
all 2260
spec 630 1557 1325
spec 2261 1022 2262
spec 2241 1444 2263
spec 2209 127 2264
spec 2177 1206 2265
mp 2146 2266 1325
* 1814 1557
s 2268
= 169 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 17
= 1715 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
* 1814 1728
s 2283
= 562 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 127
= 2185 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
= 1815 748
imp 2298 89
all 2299
imp 2300 89
= 1851 755
imp 2302 89
all 2303
imp 2304 89
* 1850 2185
s 2306
= 1201 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 364
= 2216 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
* 1850 1715
s 2321
= 7 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 5
= 1728 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
+ 5 364
s 2336
+ 2337 1
= 2338 2149
imp 2339 89
all 2340
imp 2341 89
+ 2154 2336
= 1728 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2335 2350
imp 2320 2351
imp 2305 2352
= 1887 731
imp 2354 89
all 2355
imp 2356 89
* 1886 2216
s 2358
= 169 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 17
= 2242 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
* 1886 1728
s 2373
= 7 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 5
= 2185 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
= 1049 2180
imp 2388 89
all 2389
imp 2390 89
+ 2186 1047
= 2185 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2391 2397
imp 2398 89
imp 2387 2399
imp 2372 2400
imp 2357 2401
all 2402
= 665 738
imp 2404 89
all 2405
imp 2406 89
* 283 2242
s 2408
= 169 2409
imp 2410 89
all 2411
imp 2412 89
v n21
* 1 2409
+ 2415 17
= 2414 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2413 2421
imp 2422 89
* 725 2185
s 2424
= 1049 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 1047
= 2216 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2237 2438
imp 2423 2439
imp 2407 2440
all 2441
all 2442
spec 2443 512 1325
spec 2403 112 2444
spec 2353 5 2445
mp 2301 2446 1325
mp 2297 2447 1325
mp 2282 2448 1325
mp 2134 2267 2449
mp 1925 2116 2450
intro 2451
s 1206
+ 2453 1
* 2119 755
s 2455
= 2454 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 1206
= 731 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
= 1445 2456
imp 2470 89
all 2471
imp 2472 89
+ 2461 512
= 731 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
* 2147 731
s 2482
= 1815 2483
imp 2484 89
all 2485
imp 2486 89
* 1 2483
+ 2488 519
= 738 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2487 2494
imp 2495 89
= 7 2483
imp 2497 89
all 2498
imp 2499 89
+ 2488 5
= 738 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
= 512 1
imp 2508 2509
imp 2496 2510
* 2178 738
s 2512
= 169 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 17
= 1022 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
= 7 2513
imp 2527 89
all 2528
imp 2529 89
+ 2518 5
= 1022 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 2538 104
imp 2526 2539
all 2540
* 283 1022
s 2542
= 169 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 17
= 1557 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
= 7 2543
imp 2557 89
all 2558
imp 2559 89
+ 2548 5
= 1557 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 2568 104
imp 2556 2569
all 2570
all 2571
= 1715 462
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 460 2577
imp 2578 89
= 1715 617
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 616 2584
imp 2585 89
imp 2586 104
imp 2579 2587
all 2588
all 2589
all 2590
spec 630 755 1325
spec 2591 748 2592
spec 2572 1444 2593
spec 2541 364 2594
spec 2511 42 2595
mp 2481 2596 1325
* 1814 738
s 2598
= 665 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 112
= 1022 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
* 1850 1022
s 2613
= 562 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 127
= 1557 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
* 1850 731
s 2628
= 7 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 5
= 738 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
+ 5 127
s 2643
+ 2644 1
= 2645 2483
imp 2646 89
all 2647
imp 2648 89
+ 2488 2643
= 738 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
imp 2642 2657
imp 2627 2658
imp 2305 2659
* 1886 1557
s 2661
= 169 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 17
= 1715 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
* 1886 738
s 2676
= 7 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 5
= 1022 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
= 1049 2513
imp 2691 89
all 2692
imp 2693 89
+ 2518 1047
= 1022 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2690 2702
imp 2675 2703
imp 2357 2704
all 2705
* 283 1715
s 2707
= 169 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 17
= 1728 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
* 725 1022
s 2722
= 1049 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 1047
= 1557 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2568 2736
imp 2721 2737
imp 2407 2738
all 2739
all 2740
spec 2741 512 1325
spec 2706 17 2742
spec 2660 1 2743
mp 2301 2744 1325
mp 2612 2745 1325
mp 1876 2746 1325
mp 2469 2597 2747
mp 1924 2452 2748
intro 2749
mp 1920 1325 1325
intro 2751
intro 2752
mp 1922 1325 2753
intro 2754
dne 2755
mp 1920 2750 2756
intro 2757
mp 1917 1325 1325
intro 2759
intro 2760
mp 1922 1325 2761
intro 2762
dne 2763
mp 1917 2758 2764
intro 2765
= 7 2614
imp 2767 89
all 2768
imp 2769 89
+ 2619 5
= 1557 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
= 519 809
= 127 2002
imp 2779 2780
imp 2779 89
= 127 1
imp 2782 2783
imp 2784 89
imp 2781 2785
imp 2786 89
imp 2778 2787
imp 2320 2788
imp 2305 2789
= 7 2662
imp 2791 89
all 2792
imp 2793 89
+ 2667 5
= 1715 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
= 690 748
+ 1 809
= 5 2804
imp 2803 2805
imp 2803 89
imp 2807 104
imp 2808 89
imp 2806 2809
imp 2810 89
imp 2802 2811
imp 2372 2812
imp 2357 2813
all 2814
= 7 2708
imp 2816 89
all 2817
imp 2818 89
+ 2713 5
= 1728 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
= 17 755
+ 1 748
= 5 2829
imp 2828 2830
imp 2828 89
imp 2832 104
imp 2833 89
imp 2831 2834
imp 2835 89
imp 2827 2836
imp 2423 2837
imp 2407 2838
all 2839
all 2840
spec 2841 512 1325
spec 2815 112 2842
spec 2790 17 2843
mp 2301 2844 1325
mp 2297 2845 1325
mp 2612 2846 1325
mp 1923 2766 2847
intro 2848
mp 1910 1325 1325
intro 2850
intro 2851
mp 1912 1325 2852
intro 2853
dne 2854
mp 1910 2849 2855
intro 2856
mp 1903 1325 1325
intro 2858
intro 2859
mp 1912 1325 2860
intro 2861
dne 2862
mp 1903 2857 2863
intro 2864
= 1898 748
imp 2866 89
all 2867
imp 2868 89
= 1967 755
imp 2870 89
all 2871
imp 2872 89
= 169 2629
imp 2874 89
all 2875
imp 2876 89
+ 2634 17
= 738 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
= 1967 748
imp 2886 89
all 2887
imp 2888 89
imp 2889 1199
= 2063 690
imp 2891 89
all 2892
imp 2893 89
= 1 2007
imp 2894 2895
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2335 2899
imp 2885 2900
imp 2873 2901
= 1978 731
imp 2903 89
all 2904
imp 2905 89
= 169 2677
imp 2907 89
all 2908
imp 2909 89
+ 2682 17
= 1022 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
= 1978 755
imp 2919 89
all 2920
imp 2921 89
imp 2922 1199
s 755
+ 2924 1
= 2925 809
imp 2926 89
all 2927
imp 2928 89
+ 5 809
= 1 2930
imp 2929 2931
imp 2932 89
imp 2923 2933
imp 2934 89
imp 2387 2935
imp 2918 2936
imp 2906 2937
all 2938
spec 2939 1 1325
spec 2902 5 2940
spec 1977 809 1991
mp 1966 2942 1993
mp 2301 2943 1325
mp 2869 2941 2944
mp 1876 2945 1325
mp 2282 2946 1325
mp 1913 2865 2947
mp 1897 1325 2948
intro 2949
gen 2950
mp 1878 1879 2951
intro 2952
dne 2953
mp 1861 1325 2954
intro 2955
gen 2956
mp 1842 1843 2957
intro 2958
dne 2959
mp 1825 1325 2960
intro 2961
gen 2962
mp 1775 1807 2963
intro 2964
dne 2965
mp 1758 1325 2966
intro 2967
gen 2968
mp 1708 1742 2969
intro 2970
dne 2971
intro 2972
intro 2973
intro 2974
gen 2975
gen 2976
intro 2977
gen 2978
mp 1366 1691 2979
intro 2980
intro 2981
intro 2982
intro 2983
intro 2984
gen 2985
gen 2986
gen 2987
gen 2988
gen 2989
gen 2990
gen 2991
gen 2992
gen 2993
gen 2994
gen 2995
mp 1233 1325 2996
= 169 112
imp 2998 89
all 2999
imp 3000 89
s 168
* 3002 127
s 3003
= 7 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 5
= 364 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 191
imp 3001 3018
all 3019
imp 1309 3020
all 3021
= 2 17
imp 3023 89
all 3024
imp 3025 89
* 51 112
s 3027
= 7 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 5
= 127 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3041 191
imp 3026 3042
all 3043
ind 1309
= 216 3028
imp 3046 89
all 3047
imp 3048 89
+ 3033 0
= 127 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
= 169 1138
imp 3058 89
all 3059
imp 3060 89
+ 1143 17
= 364 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
= 7 1138
imp 3070 89
all 3071
imp 3072 89
+ 1143 5
= 364 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
imp 3081 104
imp 3069 3082
* 51 364
s 3084
= 169 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 17
= 512 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
= 7 3085
imp 3099 89
all 3100
imp 3101 89
+ 3090 5
= 512 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 104
imp 3098 3111
all 3112
= 169 885
imp 3114 89
all 3115
imp 3116 89
+ 890 17
= 519 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 974
all 3126
all 3127
= 690 462
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 460 3133
imp 3134 89
= 690 617
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 616 3140
imp 3141 89
imp 3142 104
imp 3135 3143
all 3144
all 3145
all 3146
spec 630 112 1325
spec 3147 17 3148
spec 3128 0 3149
spec 3113 1 3150
spec 3083 0 3151
mp 3041 3152 1325
mp 3057 3153 1325
intro 3154
intro 3155
gen 3156
mp 3044 3045 3157
imp 1246 89
all 3159
imp 528 89
all 3161
imp 3162 89
= 690 318
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 307 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
all 3173
spec 335 127 1325
spec 3174 112 3175
spec 3163 5 3176
+ 1 0
= 5 3178
subst 1422 5 3178 1325 1424
= 3178 0
refl 1
law 3182
subst 1199 1 0 1325 3183
add0 0
law 3185
subst 3181 0 1 3184 3186
subst 191 3178 5 3180 3187
intro 3188
+ 5 0
s 3190
+ 3191 1
= 3192 1248
imp 3193 89
all 3194
imp 3195 89
+ 1253 3190
= 512 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
= 169 1248
imp 3205 89
all 3206
imp 3207 89
+ 1253 17
= 512 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
s 561
* 3217 512
s 3218
= 665 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 112
= 519 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
= 7 3219
imp 3233 89
all 3234
imp 3235 89
+ 3224 5
= 519 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3236 3242
imp 3243 89
imp 3244 1625
imp 3232 3245
s 563
* 3247 519
s 3248
= 169 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 17
= 690 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
= 7 3249
imp 3263 89
all 3264
imp 3265 89
+ 3254 5
= 690 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 3274 104
imp 3262 3275
all 3276
imp 868 992
all 3278
all 3279
= 748 462
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 460 3285
imp 3286 89
= 748 617
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 616 3292
imp 3293 89
imp 3294 104
imp 3287 3295
all 3296
all 3297
all 3298
spec 630 364 1325
spec 3299 127 3300
spec 3280 168 3301
spec 3277 5 3302
spec 3246 3178 3303
mp 3216 3304 1325
= 216 1087
imp 3306 89
all 3307
imp 3308 89
+ 1092 0
= 690 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3309 3315
imp 3316 89
= 562 364
imp 3318 89
all 3319
imp 3320 89
* 561 690
s 3322
= 216 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 0
= 809 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
* 561 512
s 3337
= 7 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 5
= 519 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
= 3192 3219
imp 3352 89
all 3353
imp 3354 89
+ 3224 3190
= 519 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3351 3363
imp 3336 3364
imp 3321 3365
= 1201 512
imp 3367 89
all 3368
imp 3369 89
* 563 809
s 3371
= 169 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 17
= 748 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
* 563 519
s 3386
= 7 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 5
= 690 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
= 1049 3249
imp 3401 89
all 3402
imp 3403 89
+ 3254 1047
= 690 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3404 3410
imp 3411 89
imp 3400 3412
imp 3385 3413
imp 3370 3414
all 3415
= 665 519
imp 3417 89
all 3418
imp 3419 89
* 725 690
s 3421
= 1049 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 1047
= 809 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 991 3435
imp 961 3436
imp 3420 3437
all 3438
all 3439
spec 3440 17 1325
spec 3416 0 3441
spec 3366 1 3442
mp 949 3443 1325
= 7 364
imp 3445 89
all 3446
imp 3447 89
imp 3448 844
spec 3449 17 1325
mp 949 3450 1325
mp 3317 3444 3451
mp 1246 3452 1325
mp 3204 3305 3453
mp 3179 3189 3454
intro 3455
= 113 127
imp 3457 89
all 3458
imp 3459 89
= 128 364
imp 3461 89
all 3462
imp 3463 89
imp 3351 191
imp 3464 3465
spec 3466 1 1325
= 113 283
imp 3468 89
all 3469
imp 3470 89
= 128 561
imp 3472 89
all 3473
imp 3474 89
= 562 5
imp 3476 89
all 3477
imp 3478 89
imp 3479 635
imp 3475 3480
+ 364 1
= 3482 17
imp 3483 89
all 3484
imp 3485 89
= 3482 5
imp 3487 89
all 3488
imp 3489 89
imp 108 3490
imp 3486 3491
all 3492
spec 125 17 1325
spec 3493 168 3494
spec 3481 112 3495
spec 102 17 1325
mp 3471 3496 3497
mp 949 3498 1325
mp 3460 3467 3499
mp 1246 3500 1325
mp 191 3456 3501
mp 1421 1325 3502
intro 3503
gen 3504
mp 3160 3177 3505
intro 3506
dne 3507
intro 3508
intro 3509
gen 3510
intro 3511
gen 3512
mp 3022 3158 3513
intro 3514
intro 3515
intro 3516
gen 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 1318 2997 3522
intro 3523
mp 1321 1326 3524
intro 3525
mp 1324 1325 3526
imp 730 89
= 168 112
* 561 755
s 3530
= 665 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 112
= 731 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
* 561 519
s 3545
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 690 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 1625
imp 3544 3560
imp 3321 3561
* 563 731
s 3563
= 169 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 17
= 738 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
* 563 690
s 3578
= 7 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 5
= 809 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
imp 3592 104
imp 3577 3593
imp 3370 3594
all 3595
imp 1031 1655
imp 3420 3597
all 3598
all 3599
spec 3600 17 1325
spec 3596 5 3601
spec 3562 1 3602
= 3482 127
imp 3604 89
all 3605
imp 3606 89
+ 512 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
imp 3612 3479
imp 1746 3613
= 1201 17
imp 3615 89
all 3616
imp 3617 89
imp 108 1441
imp 3618 3619
all 3620
spec 125 168 1325
spec 3621 127 3622
spec 3614 112 3623
mp 724 3624 1325
mp 3607 3625 1325
mp 949 3603 3626
= 283 127
* 561 738
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 1022 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
= 7 3531
imp 3644 89
all 3645
imp 3646 89
+ 3536 5
= 731 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
imp 3643 3655
imp 3628 3656
imp 1746 3657
= 169 519
imp 3659 89
all 3660
imp 3661 89
= 6 364
* 168 1022
s 3664
= 7 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 5
= 1557 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 1790
imp 3663 3679
imp 3662 3680
all 3681
spec 3682 17 1325
spec 3658 5 3683
mp 724 3684 1325
mp 3529 3685 1325
mp 747 3686 1325
mp 961 3627 3687
* 561 809
s 3689
= 7 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 5
= 748 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3703 3559
imp 3628 3704
imp 1746 3705
* 168 748
s 3707
= 7 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 5
= 755 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
* 168 690
s 3722
= 7 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 5
= 809 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3721 3736
imp 3663 3737
imp 3662 3738
all 3739
spec 3740 17 1325
spec 3706 1 3741
mp 724 3742 1325
mp 3529 3743 1325
mp 991 3744 1325
mp 973 3688 3745
intro 3746
= 128 283
imp 3748 89
all 3749
imp 3750 89
= 8 561
imp 3752 89
all 3753
imp 3754 89
= 283 1
imp 3755 3756
imp 3479 3757
spec 214 168 1325
spec 3758 112 3759
mp 949 3760 3626
+ 3217 1
= 3762 5
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3767 3755
spec 719 168 1325
spec 3768 112 3769
mp 3528 3770 1325
mp 3751 3761 3771
mp 3529 3747 3772
mp 104 1325 3773
intro 3774
* 3217 755
s 3776
= 7 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 5
= 731 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
all 3791
spec 1793 168 1806
* 3247 690
s 3794
= 7 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 5
= 809 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 89
all 3809
imp 824 89
all 3811
imp 3812 89
= 755 318
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 307 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
all 3823
spec 335 519 1325
spec 3824 512 3825
spec 3813 283 3826
= 135 25
= 135 18
= 128 113
= 127 112
imp 3830 3831
= 3482 8
= 364 5
imp 3833 3834
all 3835
spec 40 112 1325
spec 3836 17 3837
spec 3832 5 3838
= 133 1
+ 112 17
= 113 3841
subst 1199 1 5 1937 3183
refl 18
law 3844
subst 3842 5 1 3843 3845
subst 3840 25 18 3846 1325
mp 3829 3839 3847
intro 3848
s 135
+ 3850 1
= 3851 3579
imp 3852 89
all 3853
imp 3854 89
+ 3584 135
= 809 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
s 133
+ 3864 1
= 3865 3564
imp 3866 89
all 3867
imp 3868 89
+ 3569 133
= 738 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3869 3875
imp 3876 89
= 1445 519
imp 3878 89
all 3879
imp 3880 89
+ 364 112
s 3882
+ 3883 1
* 1444 738
s 3885
= 3884 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 3882
= 1022 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
* 1444 809
s 3900
= 7 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 5
= 748 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 3840
imp 3899 3915
imp 3881 3916
= 1815 690
imp 3918 89
all 3919
imp 3920 89
* 1814 1022
s 3922
= 169 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 17
= 1557 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
* 1814 748
s 3937
= 7 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 5
= 755 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
imp 3951 104
imp 3936 3952
imp 3921 3953
all 3954
= 665 809
imp 3956 89
all 3957
imp 3958 89
* 283 1557
s 3960
= 169 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 17
= 1715 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
imp 1046 104
imp 3974 3975
imp 3959 3976
all 3977
all 3978
spec 3979 127 1325
spec 3955 135 3980
spec 3917 25 3981
= 1898 512
imp 3983 89
all 3984
imp 3985 89
imp 1975 1453
imp 1847 3987
= 1815 17
imp 3989 89
all 3990
imp 3991 89
= 1815 5
imp 3993 89
all 3994
imp 3995 89
imp 108 3996
imp 3992 3997
all 3998
spec 125 561 1325
spec 3999 512 4000
spec 3988 364 4001
mp 1811 4002 1325
mp 3986 4003 1325
mp 3370 3982 4004
* 3247 731
s 4006
= 169 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 17
= 738 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
* 563 1022
s 4021
= 562 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 127
= 1557 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
+ 3247 1
= 4036 512
imp 4037 89
all 4038
imp 4039 89
s 1444
+ 4041 1
= 4042 519
imp 4043 89
all 4044
imp 4045 89
* 1444 1557
s 4047
= 1201 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 364
= 1715 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
* 4041 738
s 4062
= 7 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 5
= 1022 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
s 475
+ 4077 1
= 4078 3886
imp 4079 89
all 4080
imp 4081 89
+ 3891 475
= 1022 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4076 4090
imp 4061 4091
imp 4046 4092
imp 1847 4093
+ 2119 1
= 4095 690
imp 4096 89
all 4097
imp 4098 89
* 1814 1715
s 4100
= 169 4101
imp 4102 89
all 4103
imp 4104 89
* 1 4101
+ 4106 17
= 1728 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4105 4112
imp 4113 89
* 2119 1022
s 4115
= 7 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 5
= 1557 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
= 766 3923
imp 4130 89
all 4131
imp 4132 89
+ 3928 18
= 1557 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4129 4141
imp 4114 4142
imp 4099 4143
imp 1883 4144
all 4145
= 665 748
imp 4147 89
all 4148
imp 4149 89
= 726 809
imp 4151 89
all 4152
imp 4153 89
* 283 1728
s 4155
= 169 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 17
= 2185 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
* 725 1557
s 4170
= 7 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 5
= 1715 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 766 3961
imp 4185 89
all 4186
imp 4187 89
+ 3966 18
= 1715 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4184 4196
imp 4169 4197
imp 4154 4198
imp 4150 4199
all 4200
all 4201
spec 4202 127 1325
spec 4146 112 4203
spec 4094 5 4204
mp 1811 4205 1325
mp 4040 4206 1325
mp 4035 4207 1325
mp 4020 4208 1325
mp 3877 4005 4209
* 563 748
s 4211
= 665 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 112
= 755 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
* 1444 755
s 4226
= 562 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 127
= 731 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
* 4041 809
s 4241
= 7 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 5
= 748 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
+ 127 5
s 4256
+ 4257 1
= 4258 3901
imp 4259 89
all 4260
imp 4261 89
+ 3906 4256
= 748 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4255 4270
imp 4240 4271
imp 4046 4272
imp 1847 4273
* 1814 731
s 4275
= 169 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 17
= 738 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
* 2119 748
s 4290
= 7 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 5
= 755 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
= 766 3938
imp 4305 89
all 4306
imp 4307 89
+ 3943 18
= 755 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
imp 4304 4316
imp 4289 4317
imp 4099 4318
imp 1883 4319
all 4320
= 766 1033
imp 4322 89
all 4323
imp 4324 89
+ 1038 18
= 731 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4325 4331
imp 4332 89
imp 1350 4333
imp 1031 4334
imp 4154 4335
imp 4150 4336
all 4337
all 4338
spec 4339 127 1325
spec 4321 17 4340
spec 4274 1 4341
mp 1811 4342 1325
mp 4040 4343 1325
mp 4225 4344 1325
mp 3808 4345 1325
mp 3863 4210 4346
mp 3828 3849 4347
intro 4348
= 665 4063
imp 4350 89
all 4351
imp 4352 89
+ 4068 112
= 1022 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4255 1625
imp 4361 4362
imp 4046 4363
= 169 4116
imp 4365 89
all 4366
imp 4367 89
+ 4121 17
= 1557 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4304 104
imp 4376 4377
imp 4099 4378
all 4379
spec 3979 561 1325
spec 4380 5 4381
spec 4364 1 4382
mp 4040 4383 1325
mp 4020 4384 1325
mp 3808 4385 1325
mp 104 4349 4386
mp 1919 1325 4387
intro 4388
gen 4389
mp 3810 3827 4390
intro 4391
dne 4392
mp 37 1325 4393
intro 4394
gen 4395
mp 3792 3793 4396
intro 4397
dne 4398
mp 104 1325 4399
intro 4400
mp 3528 3775 4401
intro 4402
dne 4403
intro 4404
intro 4405
intro 4406
gen 4407
gen 4408
gen 4409
intro 4410
mp 939 1325 1325
intro 4412
intro 4413
mp 941 1325 4414
intro 4415
dne 4416
mp 939 4411 4417
intro 4418
mp 923 1325 1325
intro 4420
intro 4421
mp 941 1325 4422
intro 4423
dne 4424
mp 923 4419 4425
intro 4426
mp 942 1325 1325
intro 4428
intro 4429
mp 944 1325 4430
intro 4431
dne 4432
mp 942 4427 4433
intro 4434
mp 905 1325 1325
intro 4436
intro 4437
mp 944 1325 4438
intro 4439
dne 4440
mp 905 4435 4441
intro 4442
mp 945 4443 1325
intro 4444
mp 847 1325 1325
intro 4446
intro 4447
mp 849 1325 4448
intro 4449
dne 4450
mp 847 4445 4451
intro 4452
mp 829 1325 1325
intro 4454
intro 4455
mp 849 1325 4456
intro 4457
dne 4458
mp 829 4453 4459
intro 4460
mp 850 1325 1325
intro 4462
intro 4463
mp 852 1325 4464
intro 4465
dne 4466
mp 850 4461 4467
intro 4468
mp 788 1325 1325
intro 4470
intro 4471
mp 852 1325 4472
intro 4473
dne 4474
mp 788 4469 4475
intro 4476
mp 853 4477 1325
intro 4478
intro 4479
intro 4480
intro 4481
gen 4482
gen 4483
gen 4484
gen 4485
gen 4486
gen 4487
gen 4488
gen 4489
gen 4490
gen 4491
mp 1011 3527 4492
intro 4493
intro 4494
imp 204 89
spec 559 1 1325
spec 558 5 4497
mp 4496 4498 1325
mp 186 1325 4499
intro 4500
dne 4501
intro 4502
gen 4503
gen 4504
mp 720 4495 4505
intro 4506
imp 363 268
imp 229 4508
all 4509
+ 364 17
+ 4511 1
= 4512 5
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4510 4517
imp 4518 89
imp 4519 89
imp 229 4520
imp 4521 89
imp 4522 89
all 4523
+ 512 112
+ 4525 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 271 4531
imp 4532 89
imp 4533 89
imp 229 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
spec 281 113 1325
spec 4539 5 4540
* 563 5
s 4542
= 562 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 127
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 3736 325
imp 3662 4557
all 4558
all 4559
imp 4560 89
imp 4556 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 699 650
imp 683 4570
all 4571
all 4572
imp 4573 89
all 4574
= 8 364
imp 4576 89
all 4577
imp 4578 89
imp 4579 268
imp 229 4580
all 4581
imp 3736 650
imp 3662 4583
all 4584
all 4585
imp 4586 89
all 4587
imp 4588 89
imp 3612 4589
imp 4582 4590
imp 229 4591
= 1898 5
imp 4593 89
all 4594
imp 4595 89
imp 824 650
imp 511 4597
all 4598
all 4599
imp 4600 89
all 4601
imp 4602 89
imp 4596 4603
imp 271 4604
imp 229 4605
all 4606
= 755 521
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 518 4612
imp 4613 89
imp 4614 650
imp 511 4615
all 4616
all 4617
imp 4618 89
all 4619
imp 4620 89
imp 1975 4621
imp 271 4622
imp 229 4623
all 4624
all 4625
spec 663 127 1325
spec 4626 112 4627
spec 4607 17 4628
spec 4592 1 4629
mp 229 4630 1325
mp 4510 4631 1325
= 3482 4511
imp 4633 89
all 4634
imp 4635 89
= 3608 4525
imp 4637 89
all 4638
imp 4639 89
imp 4530 3612
imp 4640 4641
= 1898 17
imp 4643 89
all 4644
imp 4645 89
imp 108 4596
imp 4646 4647
all 4648
spec 125 127 1325
spec 4649 4256 4650
spec 4642 1 4651
= 4256 4256
spec 4634 5 1325
refl 4256
law 4655
mp 4653 4654 4656
intro 4657
mp 4636 4652 4658
mp 4516 4659 1325
mp 3490 4632 4660
* 1444 5
s 4662
= 1201 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 364
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
= 169 690
imp 4677 89
all 4678
imp 4679 89
imp 824 325
imp 4680 4681
all 4682
all 4683
imp 4684 89
imp 4676 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
* 563 112
s 4694
= 562 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 127
= 5 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 127 911
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 909 4713
imp 4714 89
= 112 911
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 909 4720
imp 4721 89
imp 4715 4722
imp 3662 4723
all 4724
all 4725
imp 4726 89
imp 4708 4727
imp 4728 89
imp 4729 89
all 4730
imp 4579 416
imp 229 4732
all 4733
= 8 512
imp 4735 89
all 4736
imp 4737 89
imp 4738 497
imp 229 4739
all 4740
* 1444 127
s 4742
= 169 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 17
= 5 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
= 364 521
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 518 4761
imp 4762 89
imp 4763 535
imp 4680 4764
all 4765
all 4766
imp 4767 89
imp 4756 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 264 4773
imp 4741 4774
imp 493 4775
imp 264 368
imp 229 4777
all 4778
= 169 384
imp 4780 89
all 4781
imp 4782 89
+ 1238 17
= 5 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
= 512 692
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 689 4796
imp 4797 89
= 112 692
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 689 4803
imp 4804 89
imp 4798 4805
imp 511 4806
all 4807
all 4808
imp 4809 89
imp 4791 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 363 4815
imp 4779 4816
imp 359 4817
all 4818
spec 551 1 1325
spec 550 5 4820
spec 4819 112 4821
spec 4776 17 4822
mp 225 4823 1325
mp 4734 4824 1325
= 4526 17
imp 4826 89
all 4827
imp 4828 89
= 113 4525
imp 4830 89
all 4831
imp 4832 89
+ 519 127
= 128 4834
imp 4835 89
all 4836
imp 4837 89
+ 4834 1
= 4839 5
imp 4840 89
all 4841
imp 4842 89
imp 4843 635
imp 4838 4844
spec 3493 4511 3494
spec 4845 5 4846
+ 17 364
= 4848 4511
spec 4831 364 1325
= 113 1165
spec 15 17 1325
spec 4851 364 4852
mp 4849 4850 4853
intro 4854
mp 4833 4847 4855
mp 4829 4856 1325
mp 117 4825 4857
* 1814 5
s 4859
= 1445 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 512
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
= 169 809
imp 4874 89
all 4875
imp 4876 89
imp 3721 325
imp 4877 4878
all 4879
all 4880
imp 4881 89
imp 4873 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
spec 4888 1 1325
imp 3736 4722
imp 3662 4892
all 4893
all 4894
imp 4895 89
imp 4708 4896
imp 4897 89
spec 4688 17 1325
mp 4708 1325 1325
= 665 690
imp 4901 89
all 4902
imp 4903 89
= 364 966
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 965 4909
imp 4910 89
= 127 966
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 965 4916
imp 4917 89
imp 4911 4918
imp 4904 4919
= 364 692
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 689 4925
imp 4926 89
imp 4798 4927
imp 4877 4928
all 4929
spec 4930 5 1325
spec 4920 1 4931
mp 3662 4932 1325
imp 1163 4911
imp 4904 4934
imp 3721 4798
imp 4877 4936
all 4937
spec 4938 5 1325
spec 4935 1 4939
mp 3662 4940 1325
mp 3736 4941 1325
mp 4715 4933 4942
intro 4943
intro 4944
gen 4945
gen 4946
mp 4895 4900 4947
intro 4948
mp 4898 4899 4949
intro 4950
mp 4690 4891 4951
intro 4952
intro 4953
mp 4726 1325 1325
intro 4955
intro 4956
mp 4728 1325 4957
intro 4958
dne 4959
mp 4726 4954 4960
intro 4961
intro 4900
intro 4963
mp 4728 1325 4964
intro 4965
dne 4966
mp 4708 4962 4967
intro 4968
mp 4729 4969 1325
mp 4890 1325 4970
intro 4971
gen 4972
mp 4731 4858 4973
intro 4974
dne 4975
mp 4693 1325 4976
intro 4977
gen 4978
mp 4575 4661 4979
intro 4980
dne 4981
intro 4982
mp 4516 1325 1325
intro 4984
intro 4985
mp 4518 1325 4986
intro 4987
dne 4988
mp 4516 4983 4989
intro 4990
mp 4510 1325 1325
intro 4992
intro 4993
mp 4518 1325 4994
intro 4995
dne 4996
mp 4510 4991 4997
intro 4998
mp 4519 1325 1325
intro 5000
intro 5001
mp 4521 1325 5002
intro 5003
dne 5004
mp 4519 4999 5005
intro 5006
mp 229 1325 1325
intro 5008
intro 5009
mp 4521 1325 5010
intro 5011
dne 5012
mp 229 5007 5013
intro 5014
mp 4522 5015 1325
mp 4569 1325 5016
intro 5017
gen 5018
mp 4524 4541 5019
intro 5020
dne 5021
gen 5022
gen 5023
gen 5024
gen 5025
mp 716 4507 5026
intro 5027
imp 699 4722
imp 792 5029
all 5030
all 5031
imp 5032 89
all 5033
imp 5034 89
imp 264 5035
all 5036
= 25 17
imp 5038 89
all 5039
imp 5040 89
spec 5036 5 1325
spec 92 5 1325
mp 5041 5042 5043
intro 5044
= 169 561
imp 5046 89
all 5047
imp 5048 89
imp 5049 5029
all 5050
all 5051
imp 5052 89
all 5053
imp 5054 89
imp 423 5055
imp 5036 5056
all 5057
= 169 0
imp 5059 89
all 5060
imp 5061 89
imp 5062 651
all 5063
all 5064
imp 5065 89
all 5066
imp 5067 89
imp 3026 5068
ind 5036
= 0 318
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 307 5075
imp 5076 89
imp 918 5077
imp 5062 5078
all 5079
all 5080
spec 5066 0 1325
= 169 17
imp 5083 89
all 5084
imp 5085 89
spec 181 5 1325
= 665 0
imp 5088 89
all 5089
imp 5090 89
= 665 5
imp 5092 89
all 5093
imp 5094 89
imp 97 5095
imp 5091 5096
= 562 17
imp 5098 89
all 5099
imp 5100 89
imp 108 3479
imp 5101 5102
all 5103
spec 125 6 1325
spec 5104 0 5105
spec 5097 5 5106
mp 5062 5107 1325
spec 97 5 1325
mp 3026 5108 5109
mp 5086 5087 5110
intro 5111
dne 5112
intro 5113
intro 5114
gen 5115
gen 5116
mp 5081 5082 5117
intro 5118
intro 5119
mp 5069 5070 5120
mp 264 1325 1325
= 169 563
imp 5123 89
all 5124
imp 5125 89
imp 3736 535
imp 5126 5127
all 5128
all 5129
imp 5130 89
all 5131
imp 5132 89
imp 973 89
all 5134
imp 699 89
all 5136
imp 5137 89
= 809 318
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 307 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
all 5148
spec 335 364 1325
spec 5149 127 5150
spec 5138 5 5151
= 169 1444
imp 5153 89
all 5154
imp 5155 89
imp 824 4805
imp 5156 5157
all 5158
all 5159
imp 5160 89
all 5161
imp 5162 89
* 561 364
s 5164
= 169 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 17
= 5 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
imp 4927 4805
imp 683 5179
all 5180
all 5181
imp 5182 89
imp 5178 5183
imp 5184 89
imp 5185 89
all 5186
= 216 364
imp 5188 89
all 5189
imp 5190 89
= 59 512
imp 5192 89
all 5193
imp 5194 89
imp 4579 5195
imp 229 5196
all 5197
* 563 512
s 5199
= 169 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 17
= 5 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
= 512 3729
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 3727 5218
imp 5219 89
= 112 3729
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 3727 5225
imp 5226 89
imp 5220 5227
imp 3662 5228
all 5229
all 5230
imp 5231 89
imp 5213 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 4579 5237
imp 5198 5238
imp 5191 5239
= 216 512
imp 5241 89
all 5242
imp 5243 89
= 59 519
imp 5245 89
all 5246
imp 5247 89
imp 264 5248
imp 229 5249
all 5250
= 5 1187
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 1186 5256
imp 5257 89
= 519 817
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 815 5263
imp 5264 89
= 112 817
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 815 5270
imp 5271 89
imp 5265 5272
imp 511 5273
all 5274
all 5275
imp 5276 89
imp 5258 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 4738 5282
imp 5251 5283
imp 5244 5284
all 5285
= 690 521
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 518 5291
imp 5292 89
imp 5293 535
imp 511 5294
all 5295
all 5296
imp 5297 89
imp 507 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 264 5303
imp 500 5304
imp 493 5305
all 5306
all 5307
spec 551 5 1325
spec 5308 112 5309
spec 5286 17 5310
spec 5240 1 5311
mp 359 5312 1325
= 8 519
imp 5314 89
all 5315
imp 5316 89
imp 5317 5195
imp 229 5318
spec 5319 1 1325
mp 229 5320 1325
= 128 512
imp 5322 89
all 5323
imp 5324 89
= 25 364
imp 5326 89
all 5327
imp 5328 89
imp 3490 108
imp 5329 5330
spec 125 1 1325
spec 124 112 5332
spec 5331 364 5333
mp 363 5334 1325
mp 5325 5335 1325
mp 4738 5321 5336
intro 5337
intro 5338
gen 5339
mp 371 5313 5340
= 1898 127
imp 5342 89
all 5343
imp 5344 89
= 25 690
imp 5346 89
all 5347
imp 5348 89
imp 1975 108
imp 5349 5350
spec 124 512 5332
spec 5351 112 5352
= 8 690
imp 5354 89
all 5355
imp 5356 89
imp 3559 5357
= 8 809
imp 5359 89
all 5360
imp 5361 89
imp 3736 5362
all 5363
= 748 318
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 307 5369
imp 5370 89
= 8 748
imp 5372 89
all 5373
imp 5374 89
imp 5371 5375
all 5376
all 5377
spec 556 512 1325
spec 5378 364 5379
spec 5364 17 5380
spec 5358 1 5381
mp 973 5382 1325
mp 5317 5353 5383
mp 5345 5384 1325
mp 363 5341 5385
= 169 1814
imp 5387 89
all 5388
imp 5389 89
imp 3721 5227
imp 5390 5391
all 5392
all 5393
imp 5394 89
all 5395
imp 5396 89
spec 5395 1 1325
= 5 364
imp 5399 89
= 512 984
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 983 5405
imp 5406 89
= 127 984
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 983 5412
imp 5413 89
imp 5407 5414
imp 3420 5415
= 364 817
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 815 5421
imp 5422 89
imp 5265 5423
imp 4680 5424
all 5425
spec 5426 5 1325
spec 5416 1 5427
mp 683 5428 1325
= 7 768
imp 5430 89
all 5431
imp 5432 89
+ 773 5
= 755 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5433 5439
imp 5440 89
imp 5441 5407
imp 3420 5442
imp 808 5265
imp 4680 5444
all 5445
spec 5446 5 1325
spec 5443 1 5447
mp 683 5448 1325
mp 824 5449 1325
mp 4927 5429 5450
intro 5451
= 25 512
imp 5453 89
all 5454
imp 5455 89
imp 1625 89
imp 5457 5095
imp 121 5458
spec 210 5 1325
spec 5459 364 5460
= 665 6
imp 5462 89
all 5463
imp 5464 89
imp 5465 121
spec 252 5 1325
spec 5466 364 5467
mp 5156 5468 1325
mp 5456 5461 5469
mp 5400 5470 1325
mp 683 5452 5471
mp 4805 1325 5472
intro 5473
= 169 831
imp 5475 89
all 5476
imp 5477 89
+ 836 17
= 127 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5478 5484
imp 5485 89
subst 1422 5 364 1325 1424
* 1814 690
s 5488
= 7 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 5
= 127 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
= 562 3901
imp 5503 89
all 5504
imp 5505 89
+ 3906 127
= 748 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
= 1201 3938
imp 5515 89
all 5516
imp 5517 89
+ 3943 364
= 755 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 3951 2783
imp 5526 5527
* 1850 755
s 5529
= 169 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 17
= 731 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
= 7 5530
imp 5544 89
all 5545
imp 5546 89
+ 5535 5
= 731 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5547 5553
imp 5554 89
imp 5555 104
imp 5543 5556
all 5557
= 7 733
imp 5559 89
all 5560
imp 5561 89
+ 739 5
= 738 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 104
imp 747 5571
all 5572
all 5573
= 1022 462
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 460 5579
imp 5580 89
= 1022 617
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 616 5586
imp 5587 89
imp 5588 104
imp 5581 5589
all 5590
all 5591
all 5592
spec 630 809 1325
spec 5593 690 5594
spec 5574 364 5595
spec 5558 112 5596
spec 5528 1 5597
mp 5514 5598 1325
mp 3914 5599 1325
subst 5502 112 1 5600 1325
intro 5601
* 6 748
s 5603
= 169 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 17
= 755 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
subst 1926 364 5 5487 1933
subst 5617 5 364 5618 1325
mp 3914 5602 5619
subst 5486 364 5 5487 5620
mp 4805 1325 5621
intro 5622
mp 5400 5474 5623
intro 5624
dne 5625
intro 5626
intro 5627
gen 5628
gen 5629
mp 5160 5398 5630
intro 5631
intro 5632
mp 5182 1325 1325
intro 5634
intro 5635
mp 5184 1325 5636
intro 5637
dne 5638
mp 5182 5633 5639
intro 5640
mp 5178 1325 1325
intro 5642
intro 5643
mp 5184 1325 5644
intro 5645
dne 5646
mp 5178 5641 5647
intro 5648
mp 5185 5649 1325
mp 5397 1325 5650
intro 5651
gen 5652
mp 5187 5386 5653
intro 5654
dne 5655
mp 5163 1325 5656
intro 5657
gen 5658
mp 5135 5152 5659
intro 5660
dne 5661
mp 5133 1325 5662
intro 5663
gen 5664
mp 5034 5122 5665
intro 5666
dne 5667
intro 5668
= 25 168
imp 5670 89
all 5671
imp 5672 89
imp 186 108
imp 5673 5674
spec 124 193 5332
spec 5675 17 5676
spec 102 1 1325
mp 102 5677 5678
mp 423 5679 1325
mp 264 5669 5680
intro 5681
intro 5682
gen 5683
mp 5058 5121 5684
mp 5037 5045 5685
intro 5686
intro 5687
intro 5688
gen 5689
gen 5690
gen 5691
gen 5692
mp 664 5028 5693
intro 5694
+ 470 5
= 5696 364
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 616 5701
imp 5702 89
+ 470 17
= 5704 364
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 460 5709
imp 5710 89
= 665 5165
imp 5712 89
all 5713
imp 5714 89
* 5165 1
+ 5716 112
= 5717 512
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
= 7 5165
imp 5725 89
all 5726
imp 5727 89
+ 5716 5
= 5729 512
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5728 5734
imp 5735 89
imp 5736 1625
imp 5724 5737
* 5200 1
+ 5739 17
= 5740 519
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5204 5745
imp 5746 89
= 7 5200
imp 5748 89
all 5749
imp 5750 89
+ 5739 5
= 5752 519
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5751 5757
imp 5758 89
imp 5759 104
imp 5747 5760
all 5761
= 587 690
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 586 5767
imp 5768 89
= 289 690
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 287 5774
imp 5775 89
imp 5776 104
imp 5769 5777
all 5778
all 5779
spec 606 127 1325
spec 5780 302 5781
spec 5762 5 5782
spec 5738 1 5783
+ 5170 5
= 512 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5728 5790
imp 5791 89
imp 5792 5736
* 514 1
+ 5794 5
= 5795 519
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 518 5800
imp 5801 89
imp 528 5802
all 5803
= 309 690
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 307 5809
imp 5810 89
imp 3170 5811
all 5812
all 5813
spec 611 127 1325
spec 5814 112 5815
spec 5804 17 5816
spec 5793 5 5817
mp 469 5818 1325
mp 5711 5784 5819
spec 5793 1 5817
mp 624 5821 1325
mp 5703 5820 5822
intro 5823
intro 5824
gen 5825
gen 5826
gen 5827
gen 5828
gen 5829
mp 631 5695 5830
intro 5831
mp 307 1325 1325
intro 5833
intro 5834
mp 324 1325 5835
intro 5836
dne 5837
mp 307 1325 5838
mp 322 1325 1325
intro 5840
intro 5841
mp 324 1325 5842
intro 5843
dne 5844
spec 5706 1 1325
* 428 5
+ 5847 17
= 5848 1
subst 1927 127 318 1325 1929
= 5848 42
= 470 461
spec 66 303 1325
spec 5852 1 5853
refl 309
law 5855
subst 5851 308 317 5854 5856
subst 5849 318 127 5850 5857
mp 310 5846 5858
intro 5859
mp 5708 1325 5860
intro 5861
gen 5862
mp 321 5845 5863
intro 5864
dne 5865
mp 313 5839 5866
intro 5867
intro 5868
gen 5869
gen 5870
gen 5871
gen 5872
mp 612 5832 5873
intro 5874
imp 573 89
all 5876
+ 568 17
= 569 5878
= 1935 1165
imp 5880 3831
+ 1 364
= 5882 13
imp 5883 3834
all 5884
spec 46 112 1325
spec 5885 17 5886
spec 5881 568 5887
* 563 17
+ 5889 127
= 5890 1
* 563 1
+ 5892 112
+ 5889 112
= 5893 5894
imp 264 1625
imp 121 5896
spec 214 5 1325
spec 5897 1 5898
= 665 563
imp 5900 89
all 5901
imp 5902 89
= 562 1444
imp 5904 89
all 5905
imp 5906 89
+ 4542 112
= 5908 512
+ 5892 127
= 5910 512
imp 5911 204
imp 5909 5912
imp 5907 5913
= 1201 1814
imp 5915 89
all 5916
imp 5917 89
+ 4662 127
= 5919 519
* 1444 1
+ 5921 364
= 5922 519
imp 5923 204
imp 5920 5924
imp 5918 5925
all 5926
= 1445 1850
imp 5928 89
all 5929
imp 5930 89
+ 4859 364
= 5932 690
* 1814 1
+ 5934 17
= 5935 690
imp 5936 204
imp 5933 5937
imp 5931 5938
all 5939
all 5940
= 562 1886
imp 5942 89
all 5943
imp 5944 89
* 1850 5
+ 5946 112
= 5947 809
* 1850 1
+ 5949 17
= 5950 809
imp 5951 204
imp 5948 5952
imp 5945 5953
all 5954
all 5955
all 5956
= 569 748
= 572 748
imp 5959 204
imp 5958 5960
imp 567 5961
all 5962
all 5963
all 5964
all 5965
spec 581 364 1325
spec 5966 127 5967
spec 5957 17 5968
spec 5941 112 5969
spec 5927 1 5970
spec 5914 5 5971
mp 5903 5972 1325
mp 573 5973 1325
mp 570 5974 1325
mp 108 5899 5975
= 1201 1444
imp 5977 89
all 5978
imp 5979 89
= 5890 512
= 5893 512
imp 5982 264
imp 5981 5983
imp 5980 5984
= 1445 1814
imp 5986 89
all 5987
imp 5988 89
+ 4662 364
= 5990 519
+ 5921 127
= 5992 519
imp 5993 204
imp 5991 5994
imp 5989 5995
all 5996
= 1815 1850
imp 5998 89
all 5999
imp 6000 89
+ 4859 512
= 6002 690
imp 6003 5937
imp 6001 6004
all 6005
all 6006
spec 5957 112 5968
spec 6007 17 6008
spec 5997 5 6009
spec 5985 1 6010
mp 567 6011 1325
mp 570 6012 1325
mp 573 6013 1325
mp 204 5976 6014
subst 1422 5 1 6015 1424
subst 1199 1 5 6016 3183
refl 5878
law 6018
subst 5895 5 1 6017 6019
= 1 5908
refl 572
law 6022
subst 6021 572 364 1325 6023
subst 2509 572 5878 6020 6024
subst 5891 364 5878 6025 1325
mp 5879 5888 6026
mp 1919 1325 6027
intro 6028
gen 6029
mp 5877 1325 6030
intro 6031
dne 6032
mp 37 1325 6033
intro 6034
gen 6035
mp 590 1325 6036
intro 6037
dne 6038
intro 6039
mp 598 1325 1325
intro 6041
intro 6042
mp 600 1325 6043
intro 6044
dne 6045
mp 598 6040 6046
intro 6047
mp 287 1325 1325
intro 6049
intro 6050
mp 600 1325 6051
intro 6052
dne 6053
mp 287 6048 6054
intro 6055
mp 601 6056 1325
intro 6057
mp 591 1325 1325
intro 6059
intro 6060
mp 593 1325 6061
intro 6062
dne 6063
mp 591 6058 6064
intro 6065
mp 586 1325 1325
intro 6067
intro 6068
mp 593 1325 6069
intro 6070
dne 6071
mp 586 6066 6072
intro 6073
mp 594 6074 1325
intro 6075
intro 6076
gen 6077
gen 6078
gen 6079
gen 6080
mp 607 5875 6081
intro 6082
s 5890
+ 6084 1
= 6085 5890
imp 6086 89
all 6087
imp 6088 89
spec 181 569 1325
+ 5908 1
= 6091 5890
imp 6092 89
all 6093
imp 6094 89
= 6085 5908
imp 6096 89
all 6097
imp 6098 89
* 1444 112
+ 6100 364
s 6101
+ 6102 1
* 1444 17
+ 6104 127
= 6103 6105
imp 6106 89
all 6107
imp 6108 89
+ 6105 1
= 6110 5
imp 6111 89
all 6112
imp 6113 89
= 6103 5
imp 6115 89
all 6116
imp 6117 89
imp 6114 6118
imp 6109 6119
* 1814 127
+ 6121 512
s 6122
+ 6123 1
= 6124 17
imp 6125 89
all 6126
imp 6127 89
= 6124 5
imp 6129 89
all 6130
imp 6131 89
imp 108 6132
imp 6128 6133
all 6134
s 569
spec 125 6136 1325
spec 6135 572 6137
spec 6120 569 6138
+ 5889 563
+ 6140 1
= 6141 5908
imp 6142 89
all 6143
imp 6144 89
= 6085 6140
imp 6146 89
all 6147
imp 6148 89
+ 6100 1444
= 6103 6150
imp 6151 89
all 6152
imp 6153 89
+ 6150 1
= 6155 5
imp 6156 89
all 6157
imp 6158 89
imp 6159 6118
imp 6154 6160
+ 568 561
spec 6135 6162 6137
spec 6161 572 6163
+ 5889 561
+ 6165 1
= 6166 6140
imp 6167 89
all 6168
imp 6169 89
= 6085 6165
imp 6171 89
all 6172
imp 6173 89
+ 6100 563
= 6103 6175
imp 6176 89
all 6177
imp 6178 89
+ 6175 1
= 6180 5
imp 6181 89
all 6182
imp 6183 89
imp 6184 6118
imp 6179 6185
+ 568 283
spec 6135 6187 6137
spec 6186 6162 6188
= 6136 6187
= 6084 1
imp 6191 6118
spec 110 6136 1325
spec 6192 6187 6193
= 1 6165
addS 568 112
law 6196
refl 6187
law 6198
subst 6195 6187 6136 6197 6199
mp 6190 6194 6200
mp 6174 6189 6201
+ 5889 1
= 6203 5889
imp 6204 89
all 6205
imp 6206 89
+ 6100 1
= 6208 6100
imp 6209 89
all 6210
imp 6211 89
+ 6100 5
= 6180 6213
imp 6214 89
all 6215
imp 6216 89
imp 1441 6217
imp 6212 6218
+ 6121 1
= 6220 6121
imp 6221 89
all 6222
imp 6223 89
+ 6121 17
+ 6225 1
+ 6121 5
= 6226 6227
imp 6228 89
all 6229
imp 6230 89
imp 108 6231
imp 6224 6232
all 6233
* 1850 364
+ 6235 1
= 6236 112
imp 6237 89
all 6238
imp 6239 89
+ 6235 17
+ 6241 1
= 6242 135
imp 6243 89
all 6244
imp 6245 89
imp 108 6246
imp 6240 6247
all 6248
all 6249
spec 144 568 1325
spec 6250 568 6251
spec 6234 283 6252
spec 6219 561 6253
spec 92 568 1325
mp 6207 6254 6255
mp 567 6256 1325
mp 6170 6202 6257
mp 6149 6164 6258
+ 4542 1
= 6260 5908
imp 6261 89
all 6262
imp 6263 89
= 6141 4542
imp 6265 89
all 6266
imp 6267 89
= 6155 6104
imp 6269 89
all 6270
imp 6271 89
+ 6104 1
= 6273 5
imp 6274 89
all 6275
imp 6276 89
imp 6277 6159
imp 6272 6278
+ 6121 1814
+ 6280 1
= 6281 17
imp 6282 89
all 6283
imp 6284 89
= 6281 5
imp 6286 89
all 6287
imp 6288 89
imp 108 6289
imp 6285 6290
all 6291
spec 125 6162 1325
spec 6292 571 6293
spec 6279 572 6294
* 563 168
+ 6296 1
= 6297 4542
imp 6298 89
all 6299
imp 6300 89
= 6141 6296
imp 6302 89
all 6303
imp 6304 89
* 1444 283
= 6155 6306
imp 6307 89
all 6308
imp 6309 89
+ 6306 1
= 6311 5
imp 6312 89
all 6313
imp 6314 89
imp 6315 6159
imp 6310 6316
* 561 6
spec 6292 6318 6293
spec 6317 571 6319
= 6162 6318
= 6140 1
imp 6322 6159
spec 110 6162 1325
spec 6323 6318 6324
= 1 6296
mulS 561 5
law 6327
refl 6318
law 6329
subst 6326 6318 6162 6328 6330
mp 6321 6325 6331
mp 6305 6320 6332
= 1201 563
imp 6334 89
all 6335
imp 6336 89
= 1445 1444
imp 6338 89
all 6339
imp 6340 89
= 6311 4662
imp 6342 89
all 6343
imp 6344 89
imp 5095 6345
imp 6341 6346
= 1815 1814
imp 6348 89
all 6349
imp 6350 89
* 1814 17
+ 6352 1
= 6353 4859
imp 6354 89
all 6355
imp 6356 89
imp 108 6357
imp 6351 6358
all 6359
= 1851 112
imp 6361 89
all 6362
imp 6363 89
* 1850 17
+ 6365 1
= 6366 148
imp 6367 89
all 6368
imp 6369 89
imp 108 6370
imp 6364 6371
all 6372
all 6373
spec 157 561 1325
spec 6374 561 6375
spec 6360 6 6376
spec 6347 1 6377
spec 92 561 1325
mp 6337 6378 6379
mp 186 6380 1325
mp 6301 6333 6381
mp 6268 6295 6382
= 572 572
spec 6262 17 1325
mp 6384 6385 6023
intro 6386
mp 6264 6383 6387
mp 6145 6259 6388
mp 6099 6139 6389
= 572 569
= 5908 1
imp 6392 6114
spec 110 572 1325
spec 6393 569 6394
= 1 5890
refl 569
law 6397
subst 6396 569 364 1325 6398
subst 6392 364 569 6399 1325
mp 6391 6395 6400
mp 6095 6390 6401
mp 6089 6090 6402
intro 6403
mp 186 6404 4499
intro 6405
dne 6406
intro 6407
intro 6408
intro 6409
gen 6410
gen 6411
gen 6412
gen 6413
gen 6414
gen 6415
mp 582 6083 6416
intro 6417
imp 1199 89
spec 210 1 1325
spec 209 5 6420
imp 272 264
spec 206 5 1325
spec 6422 1 6423
mp 200 6424 1325
mp 204 6421 6425
imp 1625 121
spec 110 5 1325
spec 6427 1 6428
subst 1199 1 5 1325 3183
mp 104 6429 6430
mp 108 1325 6431
intro 6432
mp 6419 6426 6433
intro 6434
gen 6435
gen 6436
mp 560 6418 6437
intro 6438
+ 5 317
= 6440 127
spec 5327 317 1325
* 5 428
+ 17 6443
= 6444 1
= 25 42
spec 15 5 1325
spec 6446 317 6447
subst 6445 318 127 5850 6448
mp 6441 6442 6449
intro 6450
mp 5329 1325 6451
intro 6452
gen 6453
mp 321 5845 6454
intro 6455
dne 6456
intro 6457
gen 6458
gen 6459
gen 6460
gen 6461
mp 557 6439 6462
intro 6463
= 7 127
imp 6465 89
all 6466
imp 6467 89
* 1284 1
* 5165 17
s 6470
= 6469 6471
imp 6472 89
all 6473
imp 6474 89
imp 6468 6475
all 6476
imp 6477 89
all 6478
imp 204 368
imp 229 6480
all 6481
* 6 512
s 6483
* 6484 1
* 885 17
s 6486
= 6485 6487
imp 6488 89
all 6489
imp 6490 89
imp 423 6491
all 6492
imp 6493 89
all 6494
imp 6495 89
imp 6482 6496
imp 359 6497
spec 442 17 1325
spec 6498 5 6499
mp 493 6500 1325
mp 500 6501 1325
+ 5170 112
= 5 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 5715 6508
imp 6509 89
imp 699 4805
imp 683 6511
all 6512
all 6513
imp 6514 89
imp 6510 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
s 5847
* 427 364
+ 6522 17
* 6521 6523
+ 364 6524
= 6525 462
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 460 6530
imp 6531 89
* 5200 112
s 6533
* 5199 519
+ 6535 127
* 6534 6536
+ 519 6537
= 6538 521
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 518 6543
imp 6544 89
imp 528 6545
imp 511 6546
all 6547
all 6548
imp 6549 89
imp 6532 6550
imp 6551 89
s 308
* 302 127
+ 6554 5
* 6553 6555
+ 127 6556
spec 6518 6557 1325
= 25 427
imp 6559 89
all 6560
imp 6561 89
imp 121 5465
spec 175 5 1325
spec 6563 302 6564
= 128 427
imp 6566 89
all 6567
imp 6568 89
= 25 127
imp 6570 89
all 6571
imp 6572 89
imp 3490 121
imp 1198 6574
= 128 17
imp 6576 89
all 6577
imp 6578 89
imp 108 635
imp 6579 6580
all 6581
spec 125 5 1325
spec 6582 112 6583
spec 6575 302 6584
mp 6573 6585 1325
+ 1137 1
= 6587 427
imp 6588 89
all 6589
imp 6590 89
= 128 1137
imp 6592 89
all 6593
imp 6594 89
= 3482 3084
imp 6596 89
all 6597
imp 6598 89
+ 3084 1
= 6600 5
imp 6601 89
all 6602
imp 6603 89
imp 6604 3490
imp 6599 6605
= 3608 17
imp 6607 89
all 6608
imp 6609 89
imp 108 3612
imp 6610 6611
all 6612
spec 125 112 1325
spec 6613 3027 6614
spec 6606 302 6615
= 112 3027
imp 2783 3490
spec 110 112 1325
spec 6618 3027 6619
= 1 1137
spec 56 112 1325
refl 3027
law 6623
subst 6621 3027 112 6622 6624
mp 6617 6620 6625
mp 6595 6616 6626
= 128 127
imp 6628 89
all 6629
imp 6630 89
= 216 283
imp 6632 89
all 6633
imp 6634 89
= 216 561
imp 6636 89
all 6637
imp 6638 89
= 6600 568
imp 6640 89
all 6641
imp 6642 89
imp 3490 6643
imp 6639 6644
= 216 563
imp 6646 89
all 6647
imp 6648 89
+ 1268 1
= 6650 4542
imp 6651 89
all 6652
imp 6653 89
imp 108 6654
imp 6649 6655
all 6656
= 6650 148
imp 6658 89
all 6659
imp 6660 89
imp 108 6661
imp 493 6662
all 6663
all 6664
spec 157 51 1325
spec 6665 168 6666
spec 6657 112 6667
spec 6645 112 6668
spec 220 17 1325
mp 6635 6669 6670
spec 92 112 1325
mp 6631 6671 6672
mp 6591 6627 6673
mp 6569 6586 6674
mp 6562 6565 6675
mp 460 1325 6676
* 1 6555
+ 6678 127
* 6679 303
+ 6680 5
= 6557 6681
spec 6527 6679 1325
s 470
* 6684 6523
+ 364 6685
* 1 6523
+ 6687 364
* 6688 428
+ 6689 17
= 6686 6690
s 5716
* 5164 512
+ 6693 5
* 6692 6694
+ 512 6695
* 1 6694
+ 6697 512
* 6698 5165
+ 6699 5
= 6696 6700
all 6701
s 5739
* 5199 17
+ 6704 5
* 6703 6705
+ 17 6706
* 1 6705
+ 6708 17
* 6709 5200
+ 6710 5
= 6707 6711
all 6712
all 6713
spec 455 302 1325
spec 6714 127 6715
spec 6702 5 6716
spec 6691 1 6717
mp 6682 6683 6718
intro 6719
mp 6529 6677 6720
intro 6721
mp 6532 1325 6722
= 5794 6537
imp 6724 89
all 6725
imp 6726 89
* 1087 1
= 6728 5
imp 6729 89
all 6730
imp 6731 89
+ 690 5
= 6733 1187
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 1186 6738
imp 6739 89
imp 6732 6740
imp 1194 6741
+ 6693 112
* 6471 6743
= 169 3323
imp 6745 89
all 6746
imp 6747 89
+ 3328 17
= 809 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
* 3323 1
= 6757 5
imp 6758 89
all 6759
imp 6760 89
+ 809 5
= 6762 6749
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6748 6767
imp 6768 89
imp 6761 6769
imp 6756 6770
all 6771
* 1072 1
= 6773 5
imp 6774 89
all 6775
imp 6776 89
+ 748 5
= 6778 1078
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 1076 6783
imp 6784 89
imp 6777 6785
imp 1085 6786
all 6787
all 6788
+ 755 5
= 6790 462
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 460 6795
imp 6796 89
imp 474 6797
imp 1665 6798
all 6799
all 6800
all 6801
spec 488 512 1325
spec 6802 364 6803
spec 6789 5 6804
spec 6772 1 6805
spec 6742 6744 6806
mp 528 6807 1325
= 5794 6534
imp 6809 89
all 6810
imp 6811 89
* 1444 519
s 6813
* 6814 127
s 6815
= 6728 6816
imp 6817 89
all 6818
imp 6819 89
* 6816 5
= 6728 6821
imp 6822 89
all 6823
imp 6824 89
imp 6820 6825
= 6757 17
imp 6827 89
all 6828
imp 6829 89
= 6757 69
imp 6831 89
all 6832
imp 6833 89
imp 6830 6834
all 6835
spec 249 1284 1325
spec 6836 6471 6837
spec 6826 6743 6838
= 7 512
imp 6840 89
all 6841
imp 6842 89
* 6 519
s 6844
* 6845 1
= 6846 6816
imp 6847 89
all 6848
imp 6849 89
imp 6843 6850
spec 6851 5 1325
mp 511 6852 1325
mp 6812 6839 6853
mp 6727 6808 6854
intro 6855
intro 6856
gen 6857
gen 6858
mp 6549 6723 6859
intro 6860
mp 6552 6558 6861
intro 6862
mp 6520 1325 6863
intro 6864
gen 6865
mp 6479 6502 6866
intro 6867
dne 6868
intro 6869
intro 6870
intro 6871
gen 6872
gen 6873
gen 6874
gen 6875
mp 552 6464 6876
intro 6877
mp 460 1325 1325
intro 6879
intro 6880
mp 468 1325 6881
intro 6882
dne 6883
mp 460 1325 6884
mp 466 1325 1325
intro 6886
intro 6887
mp 468 1325 6888
intro 6889
dne 6890
+ 512 17
= 6892 6503
imp 6893 89
all 6894
imp 6895 89
= 5716 17
imp 6897 89
all 6898
+ 519 112
+ 5205 127
= 6900 6901
imp 6902 89
all 6903
imp 6904 89
* 8 5165
+ 6906 112
= 6892 6907
spec 6903 8 1325
* 18 5200
+ 6910 127
= 1165 6911
* 5 5165
+ 6913 112
= 1 519
refl 512
law 6916
subst 6915 512 6914 1325 6917
* 17 5200
+ 6919 127
+ 6920 1
= 6921 6911
= 1 112
* 5200 5
= 1 6924
refl 5716
law 6926
subst 6925 5716 17 1325 6927
refl 17
law 6929
subst 6923 17 5716 6928 6930
+ 6920 6924
= 6932 1
* 127 364
* 1 6934
* 1 364
* 5 6934
* 5 364
+ 6938 112
+ 6937 6939
+ 5 6940
+ 6936 6941
+ 6935 6942
+ 1 6943
= 1 6911
= 6911 1
+ 6937 6938
+ 5 6947
+ 6936 6948
+ 6935 6949
+ 1 6950
+ 6951 112
* 364 512
* 5 6953
* 5 512
* 17 6953
* 17 512
+ 6956 6957
+ 17 6958
+ 6955 6959
+ 6954 6960
+ 5 6961
+ 6962 127
= 6963 1
+ 6950 112
+ 1 6965
+ 6961 127
+ 5 6967
= 6968 8
= 6967 1
+ 6949 112
+ 6935 6971
+ 6960 127
+ 6954 6973
+ 6954 1
= 6974 6975
= 6973 1
+ 6948 112
+ 6936 6978
+ 6959 127
+ 6955 6980
+ 6955 1
= 6981 6982
= 6980 1
+ 6947 112
+ 5 6985
+ 6958 127
+ 17 6987
= 6988 25
+ 6958 1
+ 6957 1
+ 6956 6991
= 6990 6992
* 512 519
* 112 6994
+ 6995 5
+ 6996 1
+ 6995 8
= 6997 6998
all 6999
spec 23 6937 1325
spec 7000 6938 7001
spec 6993 112 7002
refl 6986
law 7004
subst 6989 6985 6940 7003 7005
+ 6959 1
+ 17 6990
= 7007 7008
+ 112 8
= 159 7010
all 7011
spec 23 5 1325
spec 7012 6947 7013
spec 7009 112 7014
subst 6984 6986 6941 7006 7015
refl 6979
law 7017
subst 6983 6978 6941 7016 7018
+ 6960 1
+ 6955 7007
= 7020 7021
* 17 519
+ 7023 5
+ 7024 1
+ 7023 8
= 7025 7026
all 7027
spec 23 6936 1325
spec 7028 6948 7029
spec 7022 112 7030
subst 6977 6979 6942 7019 7031
refl 6972
law 7033
subst 6976 6971 6942 7032 7034
+ 6961 1
+ 6954 7020
= 7036 7037
* 17 6994
+ 7039 5
+ 7040 1
+ 7039 8
= 7041 7042
all 7043
spec 23 6935 1325
spec 7044 6949 7045
spec 7038 112 7046
subst 6970 6972 6943 7035 7047
refl 6966
law 7049
subst 6969 6965 6943 7048 7050
+ 6962 1
+ 5 7036
= 7052 7053
spec 22 6950 2018
spec 7054 112 7055
subst 6964 6966 6944 7051 7056
= 6911 1935
= 6910 1
+ 6934 364
+ 51 7060
* 13 7061
+ 6953 512
+ 51 7063
* 1047 7064
= 7065 1
+ 6935 6936
+ 1 7067
+ 7068 6948
+ 6954 6955
+ 5 7070
+ 7071 6959
= 7072 1
+ 7067 6948
+ 1 7074
+ 7070 6959
+ 5 7076
= 7077 8
+ 7070 1
+ 6954 6982
= 7079 7080
spec 7044 6936 7045
spec 7081 6948 7082
refl 7075
law 7084
subst 7078 7074 6950 7083 7085
+ 7071 1
+ 5 7079
= 7087 7088
spec 22 7067 2018
spec 7089 6948 7090
subst 7073 7075 6951 7086 7091
* 1 7061
* 5 7061
+ 7093 7094
* 5 7064
* 17 7064
+ 7096 7097
= 7098 1
+ 7068 7094
+ 7071 7097
= 7101 7087
= 7097 1
* 5 51
* 5 7060
+ 7104 7105
* 17 51
* 17 7063
+ 7107 7108
= 7109 1
+ 5 7105
+ 17 7108
= 7112 25
+ 6953 1
* 17 7114
+ 6956 70
= 7115 7116
* 112 8
+ 148 238
= 7118 7119
all 7120
spec 74 5 1325
spec 7121 6934 7122
spec 7117 364 7123
refl 7111
law 7125
subst 7113 7105 6947 7124 7126
+ 1 7108
= 7109 7128
spec 53 5 1325
refl 7106
law 7131
subst 7129 7104 5 7130 7132
subst 7110 7111 6948 7127 7133
* 17 216
+ 7107 70
= 7135 7136
spec 7121 51 7122
spec 7137 7060 7138
subst 7103 7106 6948 7134 7139
refl 7100
law 7141
subst 7102 7094 6948 7140 7142
+ 1 7097
= 7098 7144
= 7096 1
* 1 7060
+ 52 7147
* 5 7063
+ 7104 7149
= 7150 1
+ 1 7147
+ 5 7149
= 7153 8
* 5 7114
+ 6954 59
= 7155 7156
spec 74 1 1325
spec 73 6934 7158
spec 7157 364 7159
refl 7152
law 7161
subst 7154 7147 7067 7160 7162
+ 1 7149
= 7150 7164
spec 53 1 1325
refl 7148
law 7167
subst 7165 52 1 7166 7168
subst 7151 7152 7068 7163 7169
* 5 216
+ 7104 59
= 7171 7172
spec 73 51 7158
spec 7173 7060 7174
subst 7146 7148 7068 7170 7175
refl 7095
law 7177
subst 7145 7093 7068 7176 7178
subst 7099 7100 7069 7143 7179
* 1047 1
+ 59 70
= 7181 7182
spec 80 1 1325
spec 79 5 7184
spec 7183 7061 7185
subst 7066 7095 7069 7180 7186
subst 7066 7069 6951 7092 7187
* 13 5165
* 1047 5200
= 7190 7181
= 5200 1
+ 7060 51
+ 7063 51
= 7194 1
+ 51 364
+ 6934 7196
+ 6953 216
+ 51 7114
= 7198 7199
+ 6994 8
+ 6994 1
+ 5 7202
= 7201 7203
all 7204
spec 34 6934 1325
spec 7205 51 7206
spec 7200 364 7207
+ 364 51
+ 6934 7209
+ 512 51
+ 6953 7211
= 7212 7114
+ 1 512
= 3608 7214
spec 15 364 1325
spec 7215 51 7216
refl 7210
law 7218
subst 7213 7209 7196 7217 7219
+ 7063 1
+ 6953 3608
= 7221 7222
+ 6994 5
+ 7224 1
= 7225 7201
all 7226
spec 23 6934 1325
spec 7227 364 7228
spec 7223 51 7229
subst 7195 7210 7197 7220 7230
subst 7195 7197 7061 7208 7231
s 7060
= 1 7194
+ 7060 0
s 7235
+ 7063 0
s 7237
= 7238 193
add0 7060
law 7240
refl 7236
law 7242
subst 7239 7235 7060 7241 7243
addS 7060 0
law 7245
subst 7195 7236 7233 7244 7246
refl 7193
law 7248
subst 7234 7193 7233 7247 7249
= 5200 193
= 5199 1
+ 51 127
* 7253 364
* 7196 512
= 7255 1
+ 364 6934
spec 7215 6934 7216
+ 3084 6934
+ 1371 6953
+ 1 6953
= 7260 7261
spec 56 364 1325
refl 7259
law 7264
subst 7262 3084 364 7263 7265
* 7196 1
* 364 1
+ 55 7268
= 7267 7269
+ 51 5
* 7271 1
+ 55 59
= 7272 7273
all 7274
spec 80 51 1325
spec 7275 127 7276
spec 7270 364 7277
subst 7256 7259 7257 7266 7278
subst 7256 7257 7060 7258 7279
* 1 512
= 5199 7281
= 563 1
+ 127 51
= 3482 5882
spec 15 127 1325
spec 7285 51 7286
= 1 7209
= 7209 1
+ 127 0
s 7290
+ 364 0
s 7292
= 7293 193
add0 127
law 7295
refl 7291
law 7297
subst 7294 7290 127 7296 7298
addS 127 0
law 7300
subst 7289 7291 561 7299 7301
refl 7284
law 7303
subst 7288 7284 561 7302 7304
subst 7283 7284 7253 7287 7305
refl 5164
law 7307
subst 7282 561 7253 7306 7308
subst 7252 7254 7060 7280 7309
refl 5165
law 7311
subst 7251 5164 7060 7310 7312
subst 7192 7233 7193 7250 7313
subst 7192 7193 7061 7232 7314
refl 7189
law 7316
subst 7191 5165 7061 7315 7317
= 6910 5205
spec 6446 1 6447
refl 6906
law 7321
subst 7319 8 13 7320 7322
subst 7059 7189 7062 7318 7323
subst 7059 7062 6951 7188 7324
refl 6907
law 7326
subst 7058 6906 6951 7325 7327
subst 6946 6952 6944 7057 7328
subst 6945 6907 6944 7329 7327
+ 6941 7068
+ 6957 127
+ 6956 7332
+ 17 7333
+ 7334 7071
= 7335 1
+ 6936 6940
+ 6935 7337
+ 1 7338
+ 5 7339
+ 6955 7333
+ 6954 7341
+ 5 7342
+ 17 7343
= 7344 1
+ 5 7338
+ 1 7346
+ 17 7342
+ 5 7348
= 7349 8
= 7348 1
+ 5 7337
+ 6935 7352
+ 17 7341
+ 6954 7354
= 7355 6975
+ 17 6982
+ 6955 25
= 7357 7358
= 7010 2016
all 7360
spec 34 5 1325
spec 7361 6936 7362
spec 7359 6940 7363
refl 7353
law 7365
subst 7356 7352 6942 7364 7366
+ 17 6975
+ 6954 25
= 7368 7369
spec 7361 6935 7362
spec 7370 7337 7371
subst 7351 7353 6943 7367 7372
refl 7347
law 7374
subst 7350 7346 6943 7373 7375
spec 7361 1 7362
spec 32 7338 7377
subst 7345 7347 6944 7376 7378
+ 6940 7068
+ 5 7380
+ 7333 7071
+ 17 7382
= 7383 25
= 7382 1
+ 6936 6939
+ 6935 7386
+ 1 7387
+ 6937 7388
+ 6955 7332
+ 6954 7390
+ 5 7391
+ 6956 7392
= 7393 1
+ 6937 7387
+ 1 7395
+ 6956 7391
+ 5 7397
= 7398 8
= 7397 1
+ 6937 7386
+ 6935 7401
+ 6956 7390
+ 6954 7403
= 7404 6975
+ 6956 6982
+ 6956 1
+ 6955 7407
= 7406 7408
+ 6995 1
+ 5 7410
= 6998 7411
all 7412
spec 34 6937 1325
spec 7413 6936 7414
spec 7409 6939 7415
refl 7402
law 7417
subst 7405 7401 7337 7416 7418
+ 6956 6975
+ 6954 7407
= 7420 7421
spec 7413 6935 7414
spec 7422 7386 7423
subst 7400 7402 7338 7419 7424
refl 7396
law 7426
subst 7399 7395 7338 7425 7427
+ 6956 8
+ 5 7407
= 7429 7430
spec 7413 1 7414
spec 7431 7387 7432
subst 7394 7396 7339 7428 7433
+ 6939 7068
+ 6937 7435
+ 7332 7071
+ 6956 7437
= 7438 7407
= 7437 1
+ 6936 112
+ 6935 7441
+ 1 7442
+ 6938 7443
+ 6955 127
+ 6954 7445
+ 5 7446
+ 6957 7447
= 7448 1
+ 6938 7442
+ 1 7450
+ 6957 7446
+ 5 7452
= 7453 8
= 7452 1
+ 6938 7441
+ 6935 7456
+ 6957 7445
+ 6954 7458
= 7459 6975
+ 6957 6982
+ 6955 6991
= 7461 7462
* 112 519
+ 7464 8
+ 7464 1
+ 5 7466
= 7465 7467
all 7468
spec 34 6938 1325
spec 7469 6936 7470
spec 7463 112 7471
refl 7457
law 7473
subst 7460 7456 7386 7472 7474
+ 6957 6975
+ 6954 6991
= 7476 7477
spec 7469 6935 7470
spec 7478 7441 7479
subst 7455 7457 7387 7475 7480
refl 7451
law 7482
subst 7454 7450 7387 7481 7483
+ 6957 8
+ 5 6991
= 7485 7486
spec 7469 1 7470
spec 7487 7442 7488
subst 7449 7451 7388 7484 7489
+ 112 7068
+ 6938 7491
+ 127 7071
+ 6957 7493
= 7494 6991
= 7493 1
+ 112 7067
+ 1 7497
+ 127 7070
+ 5 7499
= 7500 8
= 7499 1
+ 112 6936
+ 6935 7503
+ 127 6955
+ 6954 7505
= 7506 6975
= 128 1935
spec 15 112 1325
spec 7508 6936 7509
refl 7504
law 7511
subst 7507 7503 7441 7510 7512
+ 127 6975
+ 6954 128
= 7514 7515
+ 364 8
+ 5 3482
= 7517 7518
all 7519
spec 34 112 1325
spec 7520 6935 7521
spec 7516 6936 7522
subst 7502 7504 7442 7513 7523
refl 7498
law 7525
subst 7501 7497 7442 7524 7526
+ 127 8
+ 5 128
= 7528 7529
spec 7520 1 7521
spec 7530 7067 7531
subst 7496 7498 7443 7527 7532
refl 7492
law 7534
subst 7495 7491 7443 7533 7535
+ 7332 1
+ 6957 128
= 7537 7538
+ 7464 5
+ 7540 1
= 7541 7465
all 7542
spec 23 6938 1325
spec 7543 112 7544
spec 7539 7068 7545
subst 7440 7492 7444 7536 7546
subst 7440 7444 7388 7490 7547
refl 7436
law 7549
subst 7439 7435 7388 7548 7550
+ 7333 1
+ 6956 7537
= 7552 7553
spec 7000 6939 7001
spec 7554 7068 7555
subst 7385 7436 7389 7551 7556
subst 7385 7389 7339 7434 7557
refl 7381
law 7559
subst 7384 7380 7339 7558 7560
+ 7334 1
+ 17 7552
= 7562 7563
spec 7012 6940 7013
spec 7564 7068 7565
subst 7336 7381 7340 7561 7566
subst 7336 7340 6944 7379 7567
+ 6941 5716
+ 7334 6924
= 7570 7562
= 6924 1
* 7061 1
* 7064 5
= 7574 1
* 7060 1
+ 55 7576
* 51 5
* 7063 5
+ 7578 7579
= 7580 1
+ 1 7576
+ 5 7579
= 7583 8
= 7579 1
* 6934 1
+ 7586 7268
* 6953 5
* 512 5
+ 7588 7589
= 7590 1
+ 6935 7268
+ 6954 7589
= 7593 6975
* 512 1
= 7595 7281
spec 66 364 1325
spec 7596 1 7597
refl 7592
law 7599
subst 7594 7268 6936 7598 7600
+ 1 7589
= 7590 7602
= 7588 1
* 127 6936
* 364 6955
= 7606 1
* 1 127
* 7608 364
* 6938 1
* 5 7268
= 7610 7611
spec 86 1 1325
spec 85 127 7613
spec 7612 364 7614
* 127 1
* 7616 364
* 364 5
* 7618 512
= 7619 7281
= 7268 6936
spec 66 127 1325
spec 7621 1 7622
refl 7617
law 7624
subst 7620 7616 7608 7623 7625
= 1 7619
* 7618 1
* 364 59
= 7628 7629
* 7589 1
* 512 59
= 7631 7632
all 7633
spec 86 127 1325
spec 7634 1 7635
spec 7630 364 7636
subst 7627 7617 7605 7637 7625
subst 7607 7617 7609 7626 7638
subst 7607 7609 6935 7615 7639
* 127 7268
* 364 7589
= 7642 7268
refl 7641
law 7644
subst 7643 7268 6936 7598 7645
* 6953 1
* 364 7595
= 7647 7648
spec 7634 364 7635
spec 7649 1 7650
subst 7604 7641 7605 7646 7651
subst 7604 7605 6935 7640 7652
refl 7587
law 7654
subst 7603 7586 6935 7653 7655
subst 7591 7592 7067 7601 7656
* 7063 1
+ 7647 7595
= 7658 7659
* 7224 1
* 6994 1
+ 7662 59
= 7661 7663
all 7664
spec 80 6934 1325
spec 7665 364 7666
spec 7660 1 7667
subst 7585 7587 7067 7657 7668
refl 7582
law 7670
subst 7584 7576 7067 7669 7671
+ 1 7579
= 7580 7673
spec 56 1 1325
refl 7577
law 7676
subst 7674 55 1 7675 7677
subst 7581 7582 7068 7672 7678
* 7064 1
+ 55 7658
= 7680 7681
spec 7275 7060 7276
spec 7682 1 7683
subst 7575 7577 7068 7679 7684
= 6924 64
subst 7686 5165 7061 7315 6927
subst 7572 7573 7068 7685 7687
refl 7569
law 7689
subst 7571 5716 7068 7688 7690
+ 1 6924
= 6932 7692
= 6920 1
= 6920 1935
= 6919 1
= 6919 70
refl 6913
law 7698
subst 7697 5165 7061 7315 7699
subst 7696 7094 6948 7140 7700
refl 6914
law 7702
subst 7695 6913 6948 7701 7703
subst 7694 6978 6941 7016 7704
+ 6914 5716
refl 7706
law 7707
subst 7693 6914 6941 7705 7708
subst 6933 7569 7331 7691 7709
subst 6933 7331 6944 7568 7710
subst 6933 6944 6907 7330 7711
subst 6922 5716 17 6931 7712
subst 6912 6914 512 6918 7713
mp 6908 6909 7714
intro 7715
mp 6905 1325 7716
intro 7717
gen 7718
mp 6899 1325 7719
intro 7720
dne 7721
mp 6896 1325 7722
intro 7723
gen 7724
mp 465 6891 7725
intro 7726
dne 7727
mp 479 6885 7728
intro 7729
intro 7730
intro 7731
gen 7732
gen 7733
gen 7734
gen 7735
gen 7736
mp 489 6878 7737
intro 7738
* 127 112
+ 7740 17
* 666 7741
+ 112 7742
= 7743 1
* 5 112
* 1 7745
* 17 112
* 1 7747
* 112 112
* 17 7749
* 1 7750
+ 17 7747
+ 5 7752
+ 7751 7753
+ 7748 7754
+ 7746 7755
+ 64 7756
* 5 7741
+ 7758 112
* 7759 561
+ 7760 17
= 1 7761
= 7761 1
+ 7751 7752
+ 7748 7764
+ 7746 7765
+ 64 7766
+ 7767 5
* 5 17
* 17 127
* 5 7770
* 112 127
* 5 7772
* 127 127
* 112 7774
* 5 7775
+ 112 7772
+ 7776 7777
+ 7773 7778
+ 7771 7779
+ 7769 7780
+ 7781 17
= 7782 1
+ 7766 5
+ 64 7784
+ 7780 17
+ 7769 7786
+ 7769 1
= 7787 7788
= 7786 1
+ 7765 5
+ 7746 7791
+ 7779 17
+ 7771 7793
+ 7771 1
= 7794 7795
= 7793 1
+ 7764 5
+ 7748 7798
+ 7778 17
+ 7773 7800
+ 7773 1
= 7801 7802
= 7800 1
+ 7752 5
+ 7751 7805
+ 7777 17
+ 7776 7807
+ 7776 1
= 7808 7809
= 7807 1
+ 5 7747
+ 17 7812
+ 112 25
+ 17 113
= 7814 7815
all 7530
spec 34 17 1325
spec 7817 5 7818
spec 7816 7747 7819
+ 7747 5
+ 17 7821
+ 7772 17
+ 112 7823
= 7824 113
+ 7772 1
+ 1 7772
= 7826 7827
spec 15 7747 1325
spec 7828 5 7829
refl 7822
law 7831
subst 7825 7821 7812 7830 7832
+ 7777 1
+ 112 7826
= 7834 7835
+ 4256 1
= 7837 7528
all 7838
spec 23 17 1325
spec 7839 7747 7840
spec 7836 5 7841
subst 7811 7822 7813 7833 7842
subst 7811 7813 7753 7820 7843
refl 7806
law 7845
subst 7810 7805 7753 7844 7846
+ 7778 1
+ 7776 7834
= 7848 7849
* 364 364
* 127 7851
* 17 7852
+ 7853 5
+ 7854 1
+ 7853 8
= 7855 7856
all 7857
spec 23 7751 1325
spec 7858 7752 7859
spec 7850 5 7860
subst 7804 7806 7754 7847 7861
refl 7799
law 7863
subst 7803 7798 7754 7862 7864
+ 7779 1
+ 7773 7848
= 7866 7867
* 17 6934
+ 7869 5
+ 7870 1
+ 7869 8
= 7871 7872
all 7873
spec 23 7748 1325
spec 7874 7764 7875
spec 7868 5 7876
subst 7797 7799 7755 7865 7877
refl 7792
law 7879
subst 7796 7791 7755 7878 7880
+ 7780 1
+ 7771 7866
= 7882 7883
* 112 364
* 17 7885
+ 7886 5
+ 7887 1
+ 7886 8
= 7888 7889
all 7890
spec 23 7746 1325
spec 7891 7765 7892
spec 7884 5 7893
subst 7790 7792 7756 7881 7894
refl 7785
law 7896
subst 7789 7784 7756 7895 7897
+ 7781 1
+ 7769 7882
= 7899 7900
+ 7821 1
+ 7747 8
= 7902 7903
all 7904
spec 23 64 1325
spec 7905 7766 7906
spec 7901 5 7907
subst 7783 7785 7757 7898 7908
= 7761 42
= 7760 1
+ 7748 17
+ 64 7912
+ 51 112
* 7913 7914
+ 7773 112
+ 7769 7916
* 7917 7253
= 7918 1
+ 64 7746
+ 7920 7765
+ 7769 7771
+ 7922 1
+ 7769 7795
= 7923 7924
spec 7905 7746 7906
spec 7925 7765 7926
* 64 7914
* 7912 7914
+ 7928 7929
* 7769 7253
* 7916 7253
+ 7931 7932
= 7933 1
+ 7920 7929
+ 7922 7932
= 7936 7923
= 7932 1
+ 7748 7751
+ 7939 7752
+ 7773 7776
+ 7941 1
+ 7773 7809
= 7942 7943
spec 7874 7751 7875
spec 7944 7752 7945
* 7748 7914
* 17 7914
+ 7947 7948
* 7773 7253
* 112 7253
+ 7950 7951
= 7952 1
+ 7939 7948
+ 7941 7951
= 7955 7942
= 7951 1
+ 7107 7747
* 112 51
+ 7959 7772
= 7960 7827
spec 53 17 1325
refl 7958
law 7963
subst 7961 7107 17 7962 7964
* 112 216
+ 7959 238
= 7966 7967
* 127 8
* 127 5
+ 7970 7616
= 7969 7971
all 7972
spec 74 17 1325
spec 7973 51 7974
spec 7968 112 7975
subst 7957 7958 7752 7965 7976
refl 7954
law 7978
subst 7956 7948 7752 7977 7979
+ 1 7951
= 7952 7981
= 7950 1
* 7748 51
* 7748 112
+ 7984 7985
* 7773 51
* 7773 127
+ 7987 7988
= 7989 1
+ 7748 7985
+ 7773 7988
= 7992 7802
= 7988 1
* 7747 112
* 1 7995
* 7772 127
* 5 7997
= 7998 59
* 7772 1
* 112 7616
= 8000 8001
* 7970 1
* 127 59
= 8003 8004
all 8005
spec 86 17 1325
spec 8006 112 8007
spec 8002 112 8008
refl 7996
law 8010
subst 7999 7995 7750 8009 8011
* 7773 1
* 5 8000
= 8013 8014
spec 85 7747 7613
spec 8015 112 8016
subst 7994 7996 7751 8012 8017
refl 7991
law 8019
subst 7993 7985 7751 8018 8020
+ 1 7988
= 7989 8022
spec 53 7748 1325
refl 7986
law 8025
subst 8023 7984 7748 8024 8026
subst 7990 7991 7939 8021 8027
* 7773 216
+ 7987 8013
= 8029 8030
* 7869 8
* 7869 5
* 7869 1
+ 8033 8034
= 8032 8035
all 8036
spec 74 7748 1325
spec 8037 51 8038
spec 8031 112 8039
subst 7983 7986 7939 8028 8040
refl 7949
law 8042
subst 7982 7947 7939 8041 8043
subst 7953 7954 7940 7980 8044
* 7916 1
+ 8013 238
= 8046 8047
* 7870 1
+ 8034 59
= 8049 8050
all 8051
spec 80 7748 1325
spec 8052 17 8053
spec 8048 7914 8054
subst 7938 7949 7940 8045 8055
subst 7938 7940 7765 7946 8056
refl 7935
law 8058
subst 7937 7929 7765 8057 8059
+ 1 7932
= 7933 8061
= 7931 1
* 64 51
* 64 112
+ 8064 8065
* 7769 51
* 7769 127
+ 8067 8068
= 8069 1
+ 64 8065
+ 7769 8068
= 8072 7788
* 7769 1
* 5 70
= 8074 8075
spec 85 5 7613
spec 8076 112 8077
refl 8071
law 8079
subst 8073 8065 7746 8078 8080
+ 1 8068
= 8069 8082
spec 53 64 1325
refl 8066
law 8085
subst 8083 8064 64 8084 8086
subst 8070 8071 7920 8081 8087
* 7769 216
+ 8067 8074
= 8089 8090
* 7747 8
* 7747 5
* 7747 1
+ 8093 8094
= 8092 8095
all 8096
spec 74 64 1325
spec 8097 51 8098
spec 8091 112 8099
subst 8063 8066 7920 8088 8100
refl 7930
law 8102
subst 8062 7928 7920 8101 8103
subst 7934 7935 7921 8060 8104
* 7917 1
+ 8074 8046
= 8106 8107
* 7821 1
+ 8094 59
= 8109 8110
all 8111
spec 80 64 1325
spec 8112 7912 8113
spec 8108 7914 8114
subst 7919 7930 7921 8105 8115
subst 7919 7921 7767 7927 8116
* 7913 283
* 7917 561
= 8119 8106
= 561 1
+ 112 51
spec 7508 51 7509
= 1 7284
= 7284 1
+ 112 0
s 8126
= 7291 193
add0 112
law 8129
refl 8127
law 8131
subst 8128 8126 112 8130 8132
addS 112 0
law 8134
subst 8125 8127 283 8133 8135
refl 8122
law 8137
subst 8124 8122 283 8136 8138
subst 8121 8122 7914 8123 8139
refl 8118
law 8141
subst 8120 283 7914 8140 8142
* 1 561
= 7760 8144
= 7759 1
+ 64 7748
+ 8147 17
+ 7769 7773
+ 8149 1
+ 7769 7802
= 8150 8151
spec 7905 7748 7906
spec 8152 17 8153
= 7759 1165
= 7758 1
* 1 7812
* 5 25
+ 7769 59
= 8158 8159
spec 73 5 7158
spec 8160 7747 8161
= 7758 59
= 7741 1
= 7741 42
= 7616 7608
spec 66 112 1325
spec 8166 17 8167
refl 445
law 8169
subst 8165 348 7747 8168 8170
subst 8164 7821 7812 7830 8171
refl 448
law 8173
subst 8163 445 7812 8172 8174
subst 8156 8157 8147 8162 8175
refl 449
law 8177
subst 8155 448 8147 8176 8178
subst 8146 8148 7913 8154 8179
refl 450
law 8181
subst 8145 449 7913 8180 8182
subst 7911 8118 7915 8143 8183
subst 7911 7915 7767 8117 8184
refl 451
law 8186
subst 7910 450 7767 8185 8187
subst 7763 7768 7757 7909 8188
subst 7762 451 7757 8189 8187
+ 7751 7812
+ 7748 8191
+ 7746 8192
+ 64 8193
+ 17 8194
+ 17 7772
+ 7776 8196
+ 7773 8197
+ 7771 8198
+ 7769 8199
+ 112 8200
= 8201 1
+ 17 8193
+ 64 8203
+ 112 8199
+ 7769 8205
= 8206 7788
= 8205 1
+ 17 8192
+ 7746 8209
+ 112 8198
+ 7771 8211
= 8212 7795
= 8211 1
+ 17 8191
+ 7748 8215
+ 112 8197
+ 7773 8217
= 8218 7802
= 8217 1
+ 7751 7813
+ 112 8196
+ 7776 8222
= 8223 7809
refl 8221
law 8225
subst 8224 7813 7753 7820 8226
+ 112 7809
+ 7776 113
= 8228 8229
spec 7817 7751 7818
spec 8230 7812 8231
subst 8220 8221 7754 8227 8232
refl 8216
law 8234
subst 8219 8215 7754 8233 8235
+ 112 7802
+ 7773 113
= 8237 8238
spec 7817 7748 7818
spec 8239 8191 8240
subst 8214 8216 7755 8236 8241
refl 8210
law 8243
subst 8213 8209 7755 8242 8244
+ 112 7795
+ 7771 113
= 8246 8247
spec 7817 7746 7818
spec 8248 8192 8249
subst 8208 8210 7756 8245 8250
refl 8204
law 8252
subst 8207 8203 7756 8251 8253
+ 112 7788
+ 7769 113
= 8255 8256
spec 7817 64 7818
spec 8257 8193 8258
subst 8202 8204 7757 8254 8259
= 7743 113
= 7742 1
* 1 112
+ 1 8263
+ 51 8264
* 8265 7812
* 5 127
+ 5 8267
+ 51 8268
* 8269 8196
= 8270 1
+ 7746 7939
+ 64 8272
+ 7812 8273
+ 7771 7941
+ 7769 8275
+ 8196 8276
= 8277 1
+ 7751 7747
+ 7748 8279
+ 7746 8280
+ 64 8281
+ 5 8282
+ 7776 7772
+ 7773 8284
+ 7771 8285
+ 7769 8286
+ 17 8287
= 8288 1
+ 5 8281
+ 64 8290
+ 17 8286
+ 7769 8292
= 8293 7788
= 8292 1
+ 5 8280
+ 7746 8296
+ 17 8285
+ 7771 8298
= 8299 7795
= 8298 1
+ 5 8279
+ 7748 8302
+ 17 8284
+ 7773 8304
= 8305 7802
+ 17 7809
+ 7776 25
= 8307 8308
spec 7361 7751 7362
spec 8309 7747 8310
refl 8303
law 8312
subst 8306 8302 8191 8311 8313
+ 17 7802
+ 7773 25
= 8315 8316
spec 7361 7748 7362
spec 8317 8279 8318
subst 8301 8303 8192 8314 8319
refl 8297
law 8321
subst 8300 8296 8192 8320 8322
+ 17 7795
+ 7771 25
= 8324 8325
spec 7361 7746 7362
spec 8326 8280 8327
subst 8295 8297 8193 8323 8328
refl 8291
law 8330
subst 8294 8290 8193 8329 8331
+ 17 7788
+ 7769 25
= 8333 8334
spec 7361 64 7362
spec 8335 8281 8336
subst 8289 8291 8194 8332 8337
+ 7747 8273
+ 5 8339
+ 7772 8276
+ 17 8341
= 8342 25
= 8341 1
+ 7747 8272
+ 64 8345
+ 7772 8275
+ 7769 8347
= 8348 7788
= 8347 1
+ 7747 7939
+ 7746 8351
+ 7772 7941
+ 7771 8353
= 8354 7795
= 8353 1
+ 7747 7751
+ 7748 8357
+ 7772 7776
+ 7773 8359
= 8360 7802
spec 7828 7751 7829
refl 8358
law 8363
subst 8361 8357 8279 8362 8364
+ 7772 7802
+ 7773 7826
= 8366 8367
+ 6934 8
+ 6934 1
+ 5 8370
= 8369 8371
all 8372
spec 34 7747 1325
spec 8373 7748 8374
spec 8368 7751 8375
subst 8356 8358 8280 8365 8376
refl 8352
law 8378
subst 8355 8351 8280 8377 8379
+ 7772 7795
+ 7771 7826
= 8381 8382
spec 8373 7746 8374
spec 8383 7939 8384
subst 8350 8352 8281 8380 8385
refl 8346
law 8387
subst 8349 8345 8281 8386 8388
+ 7772 7788
+ 7769 7826
= 8390 8391
spec 8373 64 8374
spec 8392 8272 8393
subst 8344 8346 8282 8389 8394
refl 8340
law 8396
subst 8343 8339 8282 8395 8397
+ 8196 1
+ 17 7826
= 8399 8400
spec 7012 7747 7013
spec 8401 8273 8402
subst 8278 8340 8283 8398 8403
subst 8278 8283 8194 8338 8404
* 51 7812
* 8264 7812
+ 8406 8407
* 51 8196
* 8268 8196
+ 8409 8410
= 8411 1
+ 7812 8407
+ 8196 8410
= 8414 8399
= 8410 1
+ 7746 7751
+ 8147 8417
+ 7771 7776
+ 8149 8419
= 8420 1
+ 7748 8417
+ 64 8422
+ 7773 8419
+ 7769 8424
= 8425 7788
+ 7773 7795
+ 7771 7802
= 8427 8428
+ 7869 1
+ 5 8430
= 7872 8431
all 8432
spec 34 7748 1325
spec 8433 7746 8434
spec 8429 7751 8435
refl 8423
law 8437
subst 8426 8422 8272 8436 8438
spec 8152 8417 8153
subst 8421 8423 8273 8439 8440
* 8263 7812
+ 8157 8442
* 5 8196
* 8267 8196
+ 8444 8445
= 8446 1
+ 8147 8442
+ 8149 8445
= 8449 8150
= 8445 1
* 8263 5
* 8263 7747
+ 8452 8453
* 8267 17
* 8267 7772
+ 8455 8456
= 8457 1
+ 7746 8453
+ 7771 8456
= 8460 7795
= 8456 1
* 112 7747
* 1 8463
* 127 7772
* 5 8465
= 8466 59
= 8465 1
* 348 112
* 7740 127
= 8470 7608
refl 8469
law 8472
subst 8471 348 7747 8168 8473
= 1 8470
* 7740 1
* 127 238
= 8476 8477
all 7630
spec 86 112 1325
spec 8479 17 8480
spec 8478 112 8481
subst 8475 8469 8463 8482 8473
subst 8468 8469 7995 8474 8483
subst 8468 7995 7750 8009 8484
refl 8464
law 8486
subst 8467 8463 7750 8485 8487
* 8267 1
* 5 7616
= 8489 8490
spec 85 112 7613
spec 8491 7747 8492
subst 8462 8464 7751 8488 8493
refl 8459
law 8495
subst 8461 8453 7751 8494 8496
+ 1 8456
= 8457 8498
= 8455 1
* 1 148
* 5 146
= 8502 59
spec 8166 5 8167
refl 8501
law 8505
subst 8503 148 7745 8504 8506
spec 8491 5 8492
subst 8500 8501 7746 8507 8508
refl 8454
law 8510
subst 8499 8452 7746 8509 8511
subst 8458 8459 8417 8497 8512
* 8267 25
+ 8455 8489
= 8514 8515
* 17 364
* 8517 8
* 8517 5
* 8517 1
+ 8519 8520
= 8518 8521
all 8522
spec 74 8263 1325
spec 8523 5 8524
spec 8516 7747 8525
subst 8451 8454 8417 8513 8526
refl 8448
law 8528
subst 8450 8442 8417 8527 8529
+ 1 8445
= 8446 8531
refl 8443
law 8533
subst 8532 8157 8147 8162 8534
subst 8447 8448 8418 8530 8535
* 8268 1
+ 59 8489
= 8537 8538
spec 79 8263 7184
spec 8539 7812 8540
subst 8416 8443 8418 8536 8541
subst 8416 8418 8273 8441 8542
refl 8413
law 8544
subst 8415 8407 8273 8543 8545
+ 1 8410
= 8411 8547
= 8409 1
* 51 7747
+ 7578 8550
* 51 7772
+ 1268 8552
= 8553 1
+ 5 8550
+ 17 8552
= 8556 25
spec 56 7747 1325
refl 8555
law 8559
subst 8557 8550 7747 8558 8560
+ 1 8552
= 8553 8562
spec 56 5 1325
refl 8551
law 8565
subst 8563 7578 5 8564 8566
subst 8554 8555 7812 8561 8567
* 51 25
+ 1268 55
= 8569 8570
* 51 8
+ 7578 55
= 8572 8573
all 8574
spec 74 51 1325
spec 8575 5 8576
spec 8571 7747 8577
subst 8549 8551 7812 8568 8578
refl 8408
law 8580
subst 8548 8406 7812 8579 8581
subst 8412 8413 8274 8546 8582
* 8269 1
+ 55 8537
= 8584 8585
spec 7275 8264 7276
spec 8586 7812 8587
subst 8271 8408 8274 8583 8588
subst 8271 8274 8194 8405 8589
* 8265 445
* 8269 7741
= 8592 8584
refl 8591
law 8594
subst 8593 445 7812 8172 8595
* 1 7741
= 7742 8597
= 666 1
+ 8264 51
+ 8268 51
= 8601 1
+ 51 8263
+ 1 8603
+ 5 216
+ 51 8
= 8605 8606
spec 34 1 1325
spec 33 51 8608
spec 8607 8263 8609
+ 8263 51
+ 1 8611
+ 8267 51
+ 5 8613
= 8614 8
+ 8267 1
+ 1 8267
= 8616 8617
spec 15 8263 1325
spec 8618 51 8619
refl 8612
law 8621
subst 8615 8611 8603 8620 8622
+ 8268 1
+ 5 8616
= 8624 8625
spec 22 8263 2018
spec 8626 51 8627
subst 8602 8612 8604 8623 8628
subst 8602 8604 8265 8610 8629
s 8264
= 1 8601
+ 8264 0
s 8633
+ 8268 0
s 8635
= 8636 193
add0 8264
law 8638
refl 8634
law 8640
subst 8637 8633 8264 8639 8641
addS 8264 0
law 8643
subst 8602 8634 8631 8642 8644
refl 8600
law 8646
subst 8632 8600 8631 8645 8647
= 666 193
= 568 1
* 7914 1
* 7253 5
= 8652 1
+ 55 238
+ 7578 7970
= 8655 1
+ 1 238
+ 5 7970
= 8658 8
spec 8166 1 8167
refl 8657
law 8661
subst 8659 238 8263 8660 8662
+ 1 7970
= 8655 8664
refl 8654
law 8666
subst 8665 55 1 7675 8667
subst 8656 8657 8264 8663 8668
* 7253 1
+ 55 7616
= 8670 8671
spec 7275 112 7276
spec 8672 1 8673
subst 8653 8654 8264 8669 8674
= 568 64
refl 288
law 8677
subst 8676 283 7914 8140 8678
subst 8650 8651 8264 8675 8679
refl 444
law 8681
subst 8649 288 8264 8680 8682
subst 8599 8631 8600 8648 8683
subst 8599 8600 8265 8630 8684
refl 446
law 8686
subst 8598 444 8265 8685 8687
subst 8262 8591 8266 8596 8688
subst 8262 8266 8194 8590 8689
refl 447
law 8691
subst 8261 446 8194 8690 8692
subst 7744 8195 7757 8260 8693
subst 7744 7757 451 8190 8694
gen 8695
gen 8696
gen 8697
gen 8698
mp 456 7739 8699
intro 8700
imp 423 6475
all 8702
imp 8703 89
all 8704
imp 8705 89
imp 204 8706
all 8707
spec 8707 1 1325
spec 92 1 1325
mp 92 8709 8710
intro 8711
imp 287 6475
all 8713
imp 8714 89
all 8715
imp 8716 89
imp 379 8717
imp 8707 8718
all 8719
= 7 0
imp 8721 89
all 8722
imp 8723 89
imp 8724 434
all 8725
imp 8726 89
all 8727
imp 8728 89
imp 97 8729
ind 8707
* 6 112
s 8732
* 8733 1
* 303 0
s 8735
= 8734 8736
imp 8737 89
all 8738
imp 8739 89
imp 8724 8740
all 8741
spec 8727 0 1325
spec 181 1 1325
imp 97 186
imp 5062 8745
= 665 17
imp 8747 89
all 8748
imp 8749 89
imp 108 5095
imp 8750 8751
all 8752
spec 125 193 1325
spec 8753 0 8754
spec 8746 1 8755
mp 8724 8756 1325
spec 97 1 1325
mp 97 8757 8758
mp 180 8744 8759
intro 8760
dne 8761
intro 8762
gen 8763
mp 8742 8743 8764
intro 8765
intro 8766
mp 8730 8731 8767
spec 5675 5 5676
mp 102 8769 5678
mp 379 8770 1325
mp 204 1325 8771
= 7 561
imp 8773 89
all 8774
imp 8775 89
* 5200 17
s 8777
= 6485 8778
imp 8779 89
all 8780
imp 8781 89
imp 8776 8782
all 8783
imp 8784 89
all 8785
imp 8786 89
* 384 5
= 8788 6692
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
= 113 112
imp 8795 89
all 8796
imp 8797 89
* 514 5
= 8799 6703
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 6468 8806
imp 6631 8807
imp 5198 8808
imp 5191 8809
imp 4738 5248
imp 229 8811
all 8812
* 685 5
s 6728
= 8814 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 379 8822
imp 5329 8823
imp 8813 8824
imp 5244 8825
all 8826
= 216 519
imp 8828 89
all 8829
imp 8830 89
= 59 690
imp 8832 89
all 8833
imp 8834 89
imp 363 8835
imp 229 8836
all 8837
* 3723 5
* 855 1
s 8840
= 8839 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 379 8848
imp 375 8849
imp 8838 8850
imp 8831 8851
all 8852
all 8853
spec 400 112 1325
spec 8854 17 8855
spec 8827 17 8856
spec 8810 5 8857
mp 359 8858 1325
mp 371 8859 1325
spec 92 17 1325
mp 8798 8860 8861
mp 3001 8862 1325
= 7 563
imp 8864 89
all 8865
imp 8866 89
* 6814 17
s 8868
= 6846 8869
imp 8870 89
all 8871
imp 8872 89
imp 8867 8873
all 8874
imp 8875 89
all 8876
imp 8877 89
= 7 1444
imp 8879 89
all 8880
imp 8881 89
* 831 1
* 5489 17
s 8884
= 8883 8885
imp 8886 89
all 8887
imp 8888 89
imp 8882 8889
all 8890
imp 8891 89
all 8892
imp 8893 89
* 127 8869
+ 8895 17
* 6814 8896
s 8897
= 6846 8898
imp 8899 89
all 8900
imp 8901 89
imp 8867 8902
all 8903
* 17 6692
+ 8905 1
spec 8892 8906 1325
* 3723 1
= 8908 5
imp 8909 89
all 8910
imp 8911 89
s 6924
* 6534 8913
* 112 8913
+ 8915 5
* 5200 8916
s 8917
= 1 8898
* 6814 1
s 8920
* 127 8921
+ 8922 1
* 6814 8923
s 8924
* 6816 8921
= 8925 8926
* 5489 1
s 8928
* 5 8929
+ 8930 1
* 5489 8931
s 8932
* 5489 5
s 8934
* 8935 8929
= 8933 8936
all 8937
spec 411 5200 1325
spec 8938 112 8939
spec 8927 5 8940
refl 8918
law 8942
subst 8919 8918 8914 8941 8943
imp 1939 89
* 6816 8869
= 6846 8946
imp 8947 89
all 8948
imp 8949 89
* 5489 364
s 8951
= 8908 8952
imp 8953 89
all 8954
imp 8955 89
* 8952 5
= 8908 8957
imp 8958 89
all 8959
imp 8960 89
imp 8956 8961
= 6773 17
imp 8963 89
all 8964
imp 8965 89
= 6773 69
imp 8967 89
all 8968
imp 8969 89
imp 8966 8970
all 8971
* 193 512
s 8973
spec 249 8974 1325
spec 8972 6534 8975
spec 8962 8913 8976
= 8883 8952
imp 8978 89
all 8979
imp 8980 89
imp 6843 8981
spec 8982 1 1325
spec 209 127 6420
spec 252 1 1325
spec 251 127 8985
mp 8867 8986 1325
mp 4579 8984 8987
mp 8945 8988 1325
mp 3448 8983 8989
mp 6850 8977 8990
mp 8950 1325 8991
intro 8992
* 5489 112
s 8994
* 8952 8995
= 8883 8996
imp 8997 89
all 8998
imp 8999 89
subst 1199 1 127 1325 3183
* 1444 690
s 9002
* 9003 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
* 8913 6534
= 1 8946
* 6816 1
* 1 6816
= 9011 9012
spec 66 6534 1325
spec 9013 8913 9014
refl 8914
law 9016
subst 9010 8914 9009 9015 9017
* 3387 1
= 9019 8869
imp 9020 89
all 9021
imp 9022 89
= 9004 8995
imp 9024 89
all 9025
imp 9026 89
* 8995 5
= 9004 9028
imp 9029 89
all 9030
imp 9031 89
imp 9027 9032
* 1814 809
s 9034
* 9035 1
= 9036 17
imp 9037 89
all 9038
imp 9039 89
= 9036 69
imp 9041 89
all 9042
imp 9043 89
imp 9040 9044
all 9045
spec 249 3338 1325
spec 9046 8913 9047
spec 9033 6534 9048
* 3338 17
= 9050 8913
spec 9021 17 1325
mp 9051 9052 1325
intro 9053
mp 9023 9049 9054
subst 9008 9009 8914 9018 9055
subst 9000 127 1 9001 9056
mp 8950 1325 9057
intro 9058
mp 8945 8993 9059
intro 9060
dne 9061
subst 8912 8914 8918 8944 9062
intro 9063
gen 9064
mp 8904 8907 9065
intro 9066
mp 8894 1325 9067
intro 9068
gen 9069
mp 8791 1325 9070
intro 9071
dne 9072
mp 8878 1325 9073
intro 9074
gen 9075
mp 8794 8863 9076
intro 9077
dne 9078
mp 8787 1325 9079
intro 9080
gen 9081
mp 8705 8772 9082
intro 9083
dne 9084
intro 9085
intro 9086
gen 9087
mp 8720 8768 9088
mp 8708 8712 9089
intro 9090
intro 9091
gen 9092
gen 9093
mp 443 8701 9094
intro 9095
s 148
* 17 9097
+ 9098 5
* 112 9099
s 9100
= 9101 1
* 17 17
* 5 9103
* 1 9104
* 1 17
+ 9106 7769
+ 9105 9107
+ 51 9108
s 348
* 9110 9097
= 1 9111
= 9111 1
+ 51 7769
+ 51 9106
* 9114 9115
+ 51 7747
+ 51 7745
* 9117 9118
= 9119 1
+ 9105 7769
+ 9115 9121
* 5 7750
+ 9123 7747
+ 9118 9124
= 9125 1
+ 9106 9121
+ 51 9127
+ 7745 9124
+ 51 9129
= 9130 216
+ 9123 1
+ 7745 9132
+ 7745 1
+ 9123 9134
= 9133 9135
+ 7770 8
+ 7770 1
+ 5 9138
= 9137 9139
all 9140
spec 34 9106 1325
spec 9141 9105 9142
spec 9136 7769 9143
refl 9128
law 9145
subst 9131 9127 9108 9144 9146
+ 9118 1
+ 51 9134
= 9148 9149
+ 7271 1
= 9151 8606
all 9152
spec 23 51 1325
spec 9153 9106 9154
spec 9150 9121 9155
subst 9126 9128 9109 9147 9156
* 51 9115
* 7769 9115
+ 9158 9159
* 51 9118
* 7747 9118
+ 9161 9162
= 9163 1
+ 9115 9159
+ 9118 9162
= 9166 9148
= 9162 1
+ 7769 9105
+ 7747 1
+ 1 7747
= 9170 9171
spec 15 7769 1325
spec 9172 9105 9173
* 7769 9106
+ 8067 9175
* 7747 51
* 7747 7745
+ 9177 9178
= 9179 1
+ 7769 9175
+ 7747 9178
= 9182 9170
= 9178 1
* 1 9103
* 5 9185
* 5 7749
* 17 9187
= 9188 1
* 64 9103
spec 8076 9103 8077
* 59 9103
* 69 7749
* 1 7749
= 9193 9194
= 70 9106
spec 66 5 1325
spec 9196 1 9197
refl 9192
law 9199
subst 9195 59 64 9198 9200
= 1 9193
* 148 1
* 112 59
= 9203 9204
all 9205
spec 86 5 1325
spec 9206 1 9207
spec 84 9103 9208
subst 9202 9192 9186 9209 9200
subst 9189 9192 9190 9201 9210
subst 9189 9190 9105 9191 9211
* 17 9106
* 5 9213
* 112 7745
* 17 9215
= 9216 70
= 9215 1
* 9106 17
* 7745 1
* 5 238
= 9220 9221
spec 85 17 7613
spec 9222 17 9223
* 70 17
* 148 112
= 9226 8263
= 238 8263
spec 66 17 1325
spec 9228 1 9229
refl 9225
law 9231
subst 9227 70 9106 9230 9232
= 1 9226
spec 8006 1 8007
spec 9205 17 9235
subst 9234 9225 9213 9236 9232
subst 9218 9225 9219 9233 9237
subst 9218 9219 9185 9224 9238
refl 9214
law 9240
subst 9217 9213 9185 9239 9241
* 17 238
= 8094 9243
spec 9206 17 9207
spec 9244 9106 9245
subst 9184 9214 9186 9242 9246
subst 9184 9186 9105 9212 9247
refl 9181
law 9249
subst 9183 9175 9105 9248 9250
+ 1 9178
= 9179 9252
spec 53 7769 1325
refl 9176
law 9255
subst 9253 8067 7769 9254 9256
subst 9180 9181 9169 9251 9257
* 7747 216
+ 9177 8094
= 9259 9260
* 7772 8
* 7772 5
+ 9263 8000
= 9262 9264
all 9265
spec 74 7769 1325
spec 9266 51 9267
spec 9261 9106 9268
subst 9168 9176 9169 9258 9269
subst 9168 9169 9121 9174 9270
refl 9165
law 9272
subst 9167 9159 9121 9271 9273
+ 1 9162
= 9163 9275
= 9161 1
* 51 51
* 51 9106
+ 9278 9279
* 51 7745
+ 9278 9281
= 9282 1
+ 51 9279
+ 51 9281
= 9285 216
spec 56 9106 1325
refl 9284
law 9288
subst 9286 9279 9106 9287 9289
+ 1 9281
= 9282 9291
spec 56 51 1325
refl 9280
law 9294
subst 9292 9278 51 9293 9295
subst 9283 9284 9115 9290 9296
* 51 216
+ 9278 55
= 9298 9299
spec 8575 51 8576
spec 9300 9106 9301
subst 9277 9280 9115 9297 9302
refl 9160
law 9304
subst 9276 9158 9115 9303 9305
subst 9164 9165 9122 9274 9306
* 9117 1
+ 55 8094
= 9308 9309
spec 7275 7769 7276
spec 9310 9115 9311
subst 9120 9160 9122 9307 9312
subst 9120 9122 9109 9157 9313
* 9114 402
* 9117 9097
= 9316 9308
= 9097 1
+ 9106 51
+ 1 7745
= 9134 9320
spec 15 9106 1325
spec 9321 51 9322
s 9106
+ 7745 51
= 1 9325
= 9325 1
+ 9106 0
s 9328
+ 7745 0
s 9330
= 9331 193
add0 9106
law 9333
refl 9329
law 9335
subst 9332 9328 9106 9334 9336
addS 9106 0
law 9338
subst 9327 9329 9324 9337 9339
refl 9319
law 9341
subst 9326 9319 9324 9340 9342
= 9097 193
refl 402
law 9345
subst 9344 70 9106 9230 9346
subst 9318 9324 9319 9343 9347
subst 9318 9319 9115 9323 9348
refl 9315
law 9350
subst 9317 402 9115 9349 9351
* 1 9097
= 9111 9353
= 9110 1
+ 7769 51
spec 9172 51 9173
s 7769
+ 7747 51
= 1 9359
= 9359 1
+ 7769 0
s 9362
+ 7747 0
s 9364
= 9365 193
add0 7769
law 9367
refl 9363
law 9369
subst 9366 9362 7769 9368 9370
addS 7769 0
law 9372
subst 9361 9363 9358 9371 9373
refl 9356
law 9375
subst 9360 9356 9358 9374 9376
= 9110 193
spec 9228 5 9229
refl 407
law 9380
subst 9378 69 7769 9379 9381
subst 9355 9358 9356 9377 9382
subst 9355 9356 9114 9357 9383
refl 408
law 9385
subst 9354 407 9114 9384 9386
subst 9113 9315 9116 9352 9387
subst 9113 9116 9109 9314 9388
subst 9112 408 9109 9389 9386
+ 9108 51
+ 7745 7747
+ 9123 9392
+ 9393 51
= 9394 1
+ 51 9107
+ 9105 9396
+ 9123 216
+ 51 9132
= 9398 9399
* 17 7775
+ 9401 8
+ 9401 1
+ 5 9403
= 9402 9404
all 9405
spec 34 9105 1325
spec 9406 51 9407
spec 9400 9107 9408
+ 9107 51
+ 9105 9410
+ 9392 51
+ 9123 9412
= 9413 9132
= 9412 1
+ 9106 9114
+ 7745 216
= 9417 9149
spec 9141 51 9142
spec 9418 7769 9419
+ 9106 9356
+ 7745 9359
= 9422 9134
refl 9421
law 9424
subst 9423 9356 9114 9357 9425
+ 9392 1
+ 7745 9170
= 9427 9428
+ 7770 5
+ 9430 1
= 9431 9137
all 9432
spec 23 9106 1325
spec 9433 7769 9434
spec 9429 51 9435
subst 9415 9421 9416 9426 9436
subst 9415 9416 9396 9420 9437
refl 9411
law 9439
subst 9414 9410 9396 9438 9440
+ 9393 1
+ 9123 9427
= 9442 9443
+ 9401 5
+ 9445 1
= 9446 9402
all 9447
spec 23 9105 1325
spec 9448 9107 9449
spec 9444 51 9450
subst 9395 9411 9397 9441 9451
subst 9395 9397 9109 9409 9452
s 9108
= 1 9394
+ 9108 0
s 9456
+ 9393 0
s 9458
= 9459 193
add0 9108
law 9461
refl 9457
law 9463
subst 9460 9456 9108 9462 9464
addS 9108 0
law 9466
subst 9395 9457 9454 9465 9467
refl 9391
law 9469
subst 9455 9391 9454 9468 9470
= 9101 193
= 9100 1
* 1 7769
+ 9474 5
+ 1 9475
* 17 9476
* 5 7747
+ 9478 17
+ 5 9479
* 112 9480
= 9481 1
* 17 9475
+ 70 9483
* 112 9479
+ 148 9485
= 9486 1
+ 9106 9483
+ 7745 9485
= 9489 9134
= 9485 1
* 17 9474
+ 9492 69
* 112 9478
+ 9494 348
= 9495 1
+ 9105 69
+ 9123 348
= 9498 9132
refl 9497
law 9500
subst 9499 69 7769 9379 9501
+ 1 348
= 9495 9503
= 9494 1
* 17 7769
* 1 9506
* 5 8463
= 9508 59
= 8463 1
* 7769 17
spec 9244 17 9245
* 69 17
= 8469 8263
refl 9513
law 9515
subst 9514 69 7769 9379 9516
= 1 8469
* 348 1
* 112 70
= 9519 9520
spec 8006 5 8007
spec 9521 17 9522
subst 9518 9513 9506 9523 9516
subst 9510 9513 9511 9517 9524
subst 9510 9511 9104 9512 9525
refl 9507
law 9527
subst 9509 9506 9104 9526 9528
* 9106 7769
spec 9222 7769 9223
* 70 7769
* 148 7747
= 9533 7748
refl 9532
law 9535
subst 9534 70 9106 9230 9536
= 1 9533
spec 9205 7769 9235
subst 9538 9532 9492 9539 9536
subst 9505 9532 9530 9537 9540
subst 9505 9530 9507 9531 9541
subst 9505 9507 9105 9529 9542
refl 9493
law 9544
subst 9504 9492 9105 9543 9545
subst 9496 9497 9121 9502 9546
+ 9478 1
* 112 9548
+ 9494 238
= 9549 9550
spec 7973 9474 7974
spec 9551 5 9552
subst 9491 9493 9121 9547 9553
refl 9488
law 9555
subst 9490 9483 9121 9554 9556
+ 1 9485
= 9486 9558
refl 9484
law 9560
subst 9559 70 9106 9230 9561
subst 9487 9488 9127 9557 9562
spec 7973 1 7974
spec 7120 9475 9564
subst 9482 9484 9127 9563 9565
subst 9482 9127 9108 9144 9566
= 9100 238
= 9099 1
+ 9475 1
+ 9479 5
= 9571 1
+ 9474 13
+ 9478 8
+ 5 9548
= 9574 9575
* 17 7772
+ 9577 8
+ 9577 1
+ 5 9579
= 9578 9580
all 9581
spec 34 9474 1325
spec 9582 1 9583
spec 9576 5 9584
+ 9474 8
+ 9478 18
= 9587 9548
refl 9586
law 9589
subst 9588 8 13 7320 9590
+ 9479 1
+ 9478 25
= 9592 9593
+ 9577 5
+ 9595 1
= 9596 9578
all 9597
spec 23 9474 1325
spec 9598 5 9599
spec 9594 1 9600
subst 9572 9586 9573 9591 9601
subst 9572 9573 9476 9585 9602
= 9099 13
= 9098 1
* 5 9115
* 17 9118
= 9607 1
+ 5 9474
spec 6446 9474 6447
* 5 9106
+ 7104 9611
* 17 7745
+ 7107 9613
= 9614 1
+ 5 9611
+ 17 9613
= 9617 25
= 9613 1
* 64 17
spec 8076 17 8077
* 59 17
* 69 112
= 9623 8263
refl 9622
law 9625
subst 9624 59 64 9198 9626
= 1 9623
spec 84 17 9208
subst 9628 9622 9611 9629 9626
subst 9619 9622 9620 9627 9630
subst 9619 9620 9474 9621 9631
refl 9616
law 9633
subst 9618 9611 9474 9632 9634
+ 1 9613
= 9614 9636
refl 9612
law 9638
subst 9637 7104 5 7130 9639
subst 9615 9616 9609 9635 9640
spec 7137 9106 7138
subst 9608 9612 9609 9641 9642
subst 9608 9609 9475 9610 9643
= 9098 70
refl 403
law 9646
subst 9645 402 9115 9349 9647
subst 9605 9606 9475 9644 9648
refl 404
law 9650
subst 9604 403 9475 9649 9651
subst 9569 9570 9476 9603 9652
refl 405
law 9654
subst 9568 404 9476 9653 9655
subst 9473 9477 9108 9567 9656
refl 406
law 9658
subst 9472 405 9108 9657 9659
subst 9102 9454 9391 9471 9660
subst 9102 9391 9109 9453 9661
subst 9102 9109 408 9390 9662
gen 9663
gen 9664
gen 9665
mp 412 9096 9666
intro 9667
* 885 5
* 3338 1
s 9670
= 9669 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
= 58 364
imp 9679 89
all 9680
spec 5197 193 1325
spec 220 1 1325
mp 220 9682 9683
imp 635 186
imp 792 9685
spec 8753 17 8754
spec 9686 112 9687
+ 193 5
= 9689 17
spec 421 5 1325
+ 6 17
= 9692 1
+ 51 13
+ 168 5
= 1 9695
= 9695 1
+ 51 17
+ 9698 5
= 9699 1
+ 51 18
= 9701 216
refl 8606
law 9703
subst 9702 8 13 7320 9704
+ 9698 1
+ 51 25
= 9706 9707
spec 9153 5 9154
spec 9708 1 9709
subst 9700 8606 9694 9705 9710
= 9695 13
= 168 1
+ 5 51
spec 6446 51 6447
+ 17 51
= 1 9716
= 9716 1
+ 17 0
s 9719
= 9720 193
add0 5
law 9722
refl 3191
law 9724
subst 9721 3190 5 9723 9725
addS 5 0
law 9727
subst 9718 3191 6 9726 9728
refl 9714
law 9730
subst 9717 9714 6 9729 9731
subst 9713 9714 7271 9715 9732
refl 7
law 9734
subst 9712 6 7271 9733 9735
subst 9697 9151 9694 9711 9736
subst 9696 7 9694 9737 9735
+ 216 5
spec 9153 1 9154
spec 9152 5 9740
= 9692 42
= 6 1
+ 1 51
spec 15 1 1325
spec 14 51 9745
= 1 9714
= 9714 1
s 3178
= 3191 193
add0 1
law 9751
refl 9749
law 9753
subst 9750 3178 1 9752 9754
addS 1 0
law 9756
subst 9748 9749 193 9755 9757
refl 9744
law 9759
subst 9747 9744 193 9758 9760
subst 9743 9744 216 9746 9761
refl 9689
law 9763
subst 9742 193 216 9762 9764
subst 9693 9739 9694 9741 9765
subst 9693 9694 7 9738 9766
subst 9693 7 17 1325 9767
mp 9690 9691 9768
intro 9769
mp 423 9688 9770
mp 3460 9771 1325
mp 6468 9684 9772
* 3546 5
s 9019
= 9774 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
* 885 1
* 884 884
* 884 9784
s 9785
= 9783 9786
imp 9787 89
all 9788
= 216 884
imp 9790 89
all 9791
imp 9792 89
spec 346 380 1325
= 216 568
imp 9795 89
all 9796
imp 9797 89
imp 229 9798
imp 6639 9799
spec 236 168 1325
spec 9800 364 9801
mp 6635 9802 6670
mp 5244 9803 1325
mp 9793 9794 9804
* 3579 5
s 9004
= 9806 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
* 561 17
* 561 3545
* 9815 9816
+ 9817 5
* 3546 9818
= 9819 9775
imp 9820 89
all 9821
imp 9822 89
* 283 5
* 283 884
* 9824 9825
+ 9826 1
spec 9812 9827 1325
* 885 9827
* 3338 9826
s 9830
= 9829 9831
spec 9821 9826 1325
= 9819 1
* 885 9826
+ 9835 9783
* 3546 9817
+ 9837 9774
= 9838 1
+ 9835 9786
* 3545 3545
* 3545 9841
s 9842
+ 9837 9843
= 9844 1
* 513 9826
s 9846
+ 9835 9847
* 1086 9817
s 9849
+ 9837 9850
= 9851 1
+ 885 513
* 9853 9826
s 9854
+ 3546 1086
* 9856 9817
s 9857
* 1 9817
s 9859
= 9858 9860
= 1 3387
= 3387 1
+ 283 168
* 9864 512
s 9865
+ 561 283
* 9867 519
s 9868
= 9869 1
+ 884 513
s 9871
= 1 9856
+ 3546 1
+ 3545 1
s 9875
= 9874 9876
spec 11 884 1325
spec 9877 513 9878
refl 9853
law 9880
subst 9873 9853 9872 9879 9881
= 9869 193
* 9867 1
+ 571 288
= 9884 9885
+ 563 5
* 9887 1
+ 5892 59
= 9888 9889
all 9890
spec 80 283 1325
spec 9891 168 9892
spec 9886 512 9893
refl 9866
law 9895
subst 9883 9865 9871 9894 9896
subst 9870 9872 9853 9882 9897
* 1 519
s 9899
= 3387 9900
+ 283 17
s 9902
= 1 9867
addS 283 17
law 9905
refl 9864
law 9907
subst 9904 9864 9903 9906 9908
= 563 193
+ 561 112
= 1 9911
refl 9902
law 9913
subst 9912 9902 127 1325 9914
refl 561
law 9916
subst 9910 127 9902 9915 9917
subst 7283 9903 9864 9909 9918
refl 3338
law 9920
subst 9901 561 9864 9919 9921
subst 9863 9866 9853 9898 9922
subst 9862 3338 9853 9923 9921
refl 9855
law 9925
subst 9861 9853 3338 9924 9926
+ 9835 9846
s 9928
+ 9837 9849
s 9930
= 9931 193
= 1 9857
* 9856 1
* 3546 1
* 1086 1
+ 9935 9936
= 9934 9937
+ 3579 5
* 9939 1
* 3579 1
+ 9941 59
= 9940 9942
all 9943
spec 80 885 1325
spec 9944 513 9945
spec 9938 9826 9946
refl 9854
law 9948
subst 9933 9854 9928 9947 9949
refl 9929
law 9951
subst 9932 9928 9854 9950 9952
addS 9835 9846
law 9954
subst 9852 9929 9855 9953 9955
subst 9852 9855 9831 9927 9956
+ 9837 193
= 9844 9958
= 1 9849
= 9849 1
* 168 9824
* 512 9825
* 9962 9963
* 519 9816
* 1 9965
= 9966 9842
* 283 9815
= 1 9968
= 9968 1
* 168 5
* 283 9971
* 283 17
* 561 9973
= 9974 571
refl 9972
law 9976
subst 9975 9971 512 1325 9977
+ 9478 7745
+ 7769 9979
+ 5 9980
= 1 9974
= 9974 1
+ 5 7769
* 7914 9984
* 7253 7752
= 9986 1
+ 9984 9979
+ 7752 1
+ 17 9170
= 9989 9990
spec 7012 7769 7013
spec 9991 9979 9992
* 51 9984
* 112 9984
+ 9994 9995
* 51 7752
* 127 7752
+ 9997 9998
= 9999 1
+ 9984 9995
+ 7752 9998
= 10002 9989
= 9998 1
+ 7745 9478
+ 1 7770
= 9138 10006
spec 15 7745 1325
spec 10007 9478 10008
* 112 7769
+ 148 10010
* 127 7747
+ 146 10012
= 10013 1
+ 7745 10010
+ 7770 10012
= 10016 9138
= 10012 1
* 5 348
* 17 7740
= 10020 70
refl 10019
law 10022
subst 10021 348 7747 8168 10023
* 7745 17
* 7770 1
* 17 7616
= 10026 10027
spec 9206 112 9207
spec 10028 17 10029
* 148 17
* 146 112
= 10032 8263
refl 10031
law 10034
subst 10033 148 7745 8504 10035
= 1 10032
* 146 1
* 127 70
= 10038 10039
spec 8479 5 8480
spec 10040 17 10041
subst 10037 10031 10010 10042 10035
subst 10018 10031 10025 10036 10043
subst 10018 10025 10019 10030 10044
subst 10018 10019 9478 10024 10045
refl 10015
law 10047
subst 10017 10010 9478 10046 10048
+ 1 10012
= 10013 10050
refl 10011
law 10052
subst 10051 148 7745 8504 10053
subst 10014 10015 10005 10049 10054
* 127 25
+ 146 7616
= 10056 10057
* 364 8
+ 7618 7268
= 10059 10060
all 10061
spec 74 112 1325
spec 10062 5 10063
spec 10058 7769 10064
subst 10004 10011 10005 10055 10065
subst 10004 10005 9979 10009 10066
refl 10001
law 10068
subst 10003 9995 9979 10067 10069
+ 1 9998
= 9999 10071
= 9997 1
* 51 7769
+ 7578 10074
+ 1268 8550
= 10076 1
+ 5 10074
+ 17 8550
= 10079 25
spec 56 7769 1325
refl 10078
law 10082
subst 10080 10074 7769 10081 10083
+ 1 8550
= 10076 10085
refl 10075
law 10087
subst 10086 7578 5 8564 10088
subst 10077 10078 9984 10084 10089
spec 8571 7769 8577
subst 10073 10075 9984 10090 10091
refl 9996
law 10093
subst 10072 9994 9984 10092 10094
subst 10000 10001 9988 10070 10095
spec 8672 9984 8673
subst 9987 9996 9988 10096 10097
subst 9987 9988 9981 9993 10098
* 7914 9971
* 7253 9973
= 10101 8670
= 9973 1
* 9698 5
* 7914 17
= 10105 1
+ 7578 69
+ 1268 348
= 10108 1
+ 5 69
+ 17 348
= 10111 25
refl 10110
law 10113
subst 10112 69 7769 9379 10114
= 10108 9503
refl 10107
law 10117
subst 10116 7578 5 8564 10118
subst 10109 10110 9984 10115 10119
= 8651 8654
spec 7275 17 7276
spec 10121 5 10122
subst 10106 10107 9984 10120 10123
= 9973 9106
spec 4851 51 4852
= 1 8122
= 8122 1
= 8127 193
add0 17
law 10130
refl 9720
law 10132
subst 10129 9719 17 10131 10133
addS 17 0
law 10135
subst 10128 9720 168 10134 10136
refl 9716
law 10138
subst 10127 9716 168 10137 10139
subst 3756 9716 9698 10126 10140
refl 9971
law 10142
subst 10125 168 9698 10141 10143
subst 10103 10104 9984 10124 10144
refl 10100
law 10146
subst 10102 9971 9984 10145 10147
* 1 9973
= 9974 10149
subst 10150 283 7914 8140 9977
subst 9983 10100 9985 10148 10151
subst 9983 9985 9981 10099 10152
subst 9982 9972 9981 10153 9977
+ 5 7745
* 9698 10155
+ 17 7770
* 7914 10157
= 10158 1
+ 7769 9478
+ 10155 10160
+ 7747 9577
+ 10157 10162
= 10163 1
+ 7745 10160
+ 5 10165
+ 7770 10162
+ 17 10167
= 10168 25
= 10167 1
+ 7769 10005
+ 7770 9577
+ 7747 10172
= 10173 9170
refl 10171
law 10175
subst 10174 10005 9979 10009 10176
+ 7770 9170
+ 7747 9138
= 10178 10179
+ 7885 8
+ 7885 1
+ 5 10182
= 10181 10183
all 10184
spec 34 7745 1325
spec 10185 7769 10186
spec 10180 9478 10187
subst 10170 10171 9980 10177 10188
refl 10166
law 10190
subst 10169 10165 9980 10189 10191
+ 10157 1
+ 17 9138
= 10193 10194
spec 7012 7745 7013
spec 10195 10160 10196
subst 10164 10166 9981 10192 10197
* 51 10155
* 17 10155
+ 10199 10200
* 51 10157
* 112 10157
+ 10202 10203
= 10204 1
+ 10155 10200
+ 10157 10203
= 10207 10193
= 10203 1
+ 69 9613
* 112 7770
+ 348 10211
= 10212 1
+ 7769 9613
+ 7747 10211
= 10215 9170
= 10211 1
* 7769 112
spec 9244 112 9245
* 348 127
= 10220 7608
refl 9623
law 10222
subst 10221 69 7769 9379 10223
= 1 10220
spec 9521 112 9522
subst 10225 9623 9613 10226 10223
subst 10217 9623 10218 10224 10227
subst 10217 10218 9478 10219 10228
refl 10214
law 10230
subst 10216 9613 9478 10229 10231
+ 1 10211
= 10212 10233
refl 10210
law 10235
subst 10234 69 7769 9379 10236
subst 10213 10214 10160 10232 10237
* 112 25
+ 348 238
= 10239 10240
spec 7973 5 7974
spec 10241 7745 10242
subst 10209 10210 10160 10238 10243
refl 10206
law 10245
subst 10208 10200 10160 10244 10246
+ 1 10203
= 10204 10248
= 10202 1
+ 7578 9281
* 51 7770
+ 1268 10252
= 10253 1
+ 5 9281
+ 17 10252
= 10256 25
spec 56 7745 1325
refl 10255
law 10259
subst 10257 9281 7745 10258 10260
+ 1 10252
= 10253 10262
refl 10251
law 10264
subst 10263 7578 5 8564 10265
subst 10254 10255 10155 10261 10266
spec 8571 7745 8577
subst 10250 10251 10155 10267 10268
refl 10201
law 10270
subst 10249 10199 10155 10269 10271
subst 10205 10206 10161 10247 10272
spec 10121 10155 10122
subst 10159 10201 10161 10273 10274
subst 10159 10161 9981 10198 10275
* 9698 9824
* 7914 9815
= 10278 8651
= 9815 1
* 7914 5
* 7253 17
= 10282 1
+ 7578 148
+ 1268 146
= 10285 1
+ 5 148
+ 17 146
= 10288 25
refl 10287
law 10290
subst 10289 148 7745 8504 10291
+ 1 146
= 10285 10293
refl 10284
law 10295
subst 10294 7578 5 8564 10296
subst 10286 10287 10155 10292 10297
spec 8672 5 8673
subst 10283 10284 10155 10298 10299
= 9815 9106
refl 9824
law 10302
subst 10301 283 7914 8140 10303
subst 10280 10281 10155 10300 10304
refl 10277
law 10306
subst 10279 9824 10155 10305 10307
* 1 9815
= 9968 10309
refl 9962
law 10311
subst 10310 168 9698 10141 10312
subst 9970 10277 10156 10308 10313
subst 9970 10156 9981 10276 10314
subst 9970 9981 9972 10154 10315
subst 9970 9972 884 9978 10316
subst 9969 9962 884 10317 10312
* 3545 1
= 10319 9842
= 1 9965
= 9965 1
* 512 283
* 10323 884
* 519 561
* 10325 3545
* 1 3545
= 10326 10327
* 519 1
= 10329 9899
spec 66 512 1325
spec 10330 283 10331
refl 10324
law 10333
subst 10328 10323 884 10332 10334
= 1 10326
* 10325 1
* 519 571
= 10337 10338
* 690 5
* 10340 1
* 690 59
= 10341 10342
all 10343
spec 86 512 1325
spec 10344 283 10345
spec 10339 884 10346
subst 10336 10324 9963 10347 10334
subst 10322 10324 9784 10335 10348
refl 9963
law 10350
subst 10321 9963 9784 10349 10351
refl 9785
law 10353
subst 10320 9784 9963 10352 10354
subst 9967 884 9962 10318 10355
* 9815 1
* 1086 10357
* 9968 10329
= 10358 10359
* 3322 59
* 690 1
* 568 10362
= 10361 10363
all 10364
* 5889 59
* 4542 70
= 10366 10367
all 10368
all 10369
spec 354 168 1325
spec 10370 512 10371
spec 10365 9824 10372
spec 10360 9825 10373
subst 9961 9964 9785 10356 10374
refl 9846
law 10376
subst 9960 9846 9785 10375 10377
refl 9840
law 10379
subst 9959 9785 9846 10378 10380
subst 9845 9848 9831 9957 10381
+ 9837 1
= 9838 10383
refl 9836
law 10385
subst 10384 9783 9786 1325 10386
subst 9839 9840 9831 10382 10387
+ 9817 1
* 3546 10389
+ 9837 9935
= 10390 10391
* 3579 8
+ 9806 9941
= 10393 10394
all 10395
spec 74 885 1325
spec 10396 9826 10397
spec 10392 1 10398
subst 9834 9836 9831 10388 10399
mp 9832 9833 10400
intro 10401
mp 9823 9828 10402
intro 10403
mp 9814 1325 10404
intro 10405
gen 10406
mp 9789 9805 10407
intro 10408
dne 10409
mp 9782 1325 10410
intro 10411
gen 10412
mp 9681 9773 10413
intro 10414
dne 10415
mp 9678 1325 10416
intro 10417
gen 10418
mp 378 1325 10419
intro 10420
dne 10421
intro 10422
intro 10423
intro 10424
intro 10425
gen 10426
gen 10427
gen 10428
gen 10429
mp 401 9668 10430
intro 10431
* 7740 69
= 10433 1
* 112 83
* 112 69
* 127 10436
= 10437 1
* 112 8075
* 146 148
= 1 10440
spec 10040 70 10041
refl 350
law 10443
subst 10441 350 10439 10442 10444
= 10437 7616
= 10436 1
* 17 148
= 1 10448
= 10448 1
= 10448 70
refl 8075
law 10452
subst 10451 70 9106 9230 10453
subst 10450 9611 9474 9632 10454
subst 10449 8075 9474 10455 10453
* 17 64
= 10010 1
* 1 69
= 10019 59
refl 10459
law 10461
subst 10460 69 7769 9379 10462
* 9106 5
spec 9222 5 9223
* 70 5
= 10031 9106
refl 10466
law 10468
subst 10467 70 9106 9230 10469
= 1 10031
spec 9205 5 9235
subst 10471 10466 10457 10472 10469
subst 10458 10466 10464 10470 10473
subst 10458 10464 10459 10465 10474
subst 10458 10459 9474 10463 10475
= 10436 238
refl 83
law 10478
subst 10477 59 64 9198 10479
subst 10447 10457 9474 10476 10480
subst 10447 9474 8075 10456 10481
refl 10435
law 10483
subst 10446 83 8075 10482 10484
subst 10438 10439 350 10445 10485
spec 8478 59 8481
subst 10434 10435 350 10486 10487
gen 10488
gen 10489
gen 10490
gen 10491
mp 355 10432 10492
intro 10493
spec 337 1 1325
mp 229 10495 1325
* 168 1
* 17 9103
s 10498
= 10497 10499
imp 10500 89
all 10501
imp 10502 89
s 59
* 6 10504
= 10505 341
spec 10501 10504 1325
s 64
* 193 10508
* 1 1
* 1 10510
s 10511
= 10509 10512
subst 1422 5 193 1325 1424
s 6
* 6 5
s 10516
* 10515 10517
= 10518 1
+ 10510 10511
+ 10510 10520
+ 10510 10521
+ 1 10522
+ 1 10523
+ 1 10524
+ 51 10525
+ 51 10526
* 193 193
* 193 10528
s 10529
* 6 6
* 6 10531
s 10532
= 1 10533
= 10533 1
+ 10526 51
+ 339 340
+ 339 10537
+ 339 10538
+ 5 10539
+ 5 10540
+ 5 10541
+ 51 10542
+ 10543 51
= 10544 1
+ 10525 51
+ 51 10546
+ 10542 51
+ 51 10548
= 10549 216
= 10548 1
+ 51 10524
+ 1 10552
spec 8607 10524 8609
+ 10524 51
+ 1 10555
+ 10541 51
+ 5 10557
= 10558 8
= 10557 1
+ 51 10523
+ 1 10561
spec 8607 10523 8609
+ 10523 51
+ 1 10564
+ 10540 51
+ 5 10566
= 10567 8
= 10566 1
+ 51 10522
+ 1 10570
spec 8607 10522 8609
+ 10522 51
+ 1 10573
+ 10539 51
+ 5 10575
= 10576 8
= 10575 1
+ 51 10521
+ 10510 10579
+ 339 216
+ 339 1
+ 51 10582
= 10581 10583
+ 9103 8
+ 9103 1
+ 5 10586
= 10585 10587
all 10588
spec 34 10510 1325
spec 10589 51 10590
spec 10584 10521 10591
+ 10521 51
+ 10510 10593
+ 10538 51
+ 339 10595
= 10596 10582
= 10595 1
+ 51 10520
+ 10510 10599
spec 10584 10520 10591
+ 10520 51
+ 10510 10602
+ 10537 51
+ 339 10604
= 10605 10582
= 10604 1
+ 51 10511
+ 10510 10608
spec 10584 10511 10591
+ 10511 51
+ 10510 10611
+ 340 51
+ 339 10613
= 10614 10582
+ 340 1
+ 1 340
= 10616 10617
spec 15 10511 1325
spec 10618 51 10619
refl 10612
law 10621
subst 10615 10611 10608 10620 10622
+ 10537 1
+ 339 10616
= 10624 10625
+ 9103 5
+ 10627 1
= 10628 10585
all 10629
spec 23 10510 1325
spec 10630 10511 10631
spec 10626 51 10632
subst 10607 10612 10609 10623 10633
subst 10607 10609 10599 10610 10634
refl 10603
law 10636
subst 10606 10602 10599 10635 10637
+ 10538 1
+ 339 10624
= 10639 10640
spec 10630 10520 10631
spec 10641 51 10642
subst 10598 10603 10600 10638 10643
subst 10598 10600 10579 10601 10644
refl 10594
law 10646
subst 10597 10593 10579 10645 10647
+ 10539 1
+ 339 10639
= 10649 10650
spec 10630 10521 10631
spec 10651 51 10652
subst 10578 10594 10580 10648 10653
subst 10578 10580 10570 10592 10654
refl 10574
law 10656
subst 10577 10573 10570 10655 10657
+ 10540 1
+ 5 10649
= 10659 10660
spec 22 10522 2018
spec 10661 51 10662
subst 10569 10574 10571 10658 10663
subst 10569 10571 10561 10572 10664
refl 10565
law 10666
subst 10568 10564 10561 10665 10667
+ 10541 1
+ 5 10659
= 10669 10670
spec 22 10523 2018
spec 10671 51 10672
subst 10560 10565 10562 10668 10673
subst 10560 10562 10552 10563 10674
refl 10556
law 10676
subst 10559 10555 10552 10675 10677
+ 10542 1
+ 5 10669
= 10679 10680
spec 22 10524 2018
spec 10681 51 10682
subst 10551 10556 10553 10678 10683
subst 10551 10553 10526 10554 10684
refl 10547
law 10686
subst 10550 10546 10526 10685 10687
+ 10543 1
+ 51 10679
= 10689 10690
spec 9153 10525 9154
spec 10691 51 10692
subst 10545 10547 10527 10688 10693
s 10526
= 1 10544
+ 10526 0
s 10697
+ 10543 0
s 10699
= 10700 193
add0 10526
law 10702
refl 10698
law 10704
subst 10701 10697 10526 10703 10705
addS 10526 0
law 10707
subst 10545 10698 10695 10706 10708
refl 10536
law 10710
subst 10696 10536 10695 10709 10711
= 10533 193
= 10532 1
+ 1 10510
+ 1 10715
+ 51 10716
* 216 10717
+ 5 339
+ 5 10719
+ 51 10720
* 7271 10721
= 10722 1
+ 1 10521
+ 10717 10724
+ 5 10538
+ 10721 10726
= 10727 1
+ 10716 10724
+ 51 10729
+ 10720 10726
+ 51 10731
= 10732 216
= 10731 1
+ 10715 10724
+ 1 10735
+ 10719 10726
+ 5 10737
= 10738 8
= 10737 1
+ 10510 10724
+ 1 10741
+ 339 10726
+ 5 10743
= 10744 8
+ 339 8
+ 5 10582
= 10746 10747
spec 10589 1 10590
spec 10748 10521 10749
refl 10742
law 10751
subst 10745 10741 10523 10750 10752
+ 10719 1
= 10754 10747
spec 22 10510 2018
spec 10755 10724 10756
subst 10740 10742 10524 10753 10757
refl 10736
law 10759
subst 10739 10735 10524 10758 10760
+ 10720 1
+ 5 10754
= 10762 10763
spec 22 10715 2018
spec 10764 10724 10765
subst 10734 10736 10525 10761 10766
refl 10730
law 10768
subst 10733 10729 10525 10767 10769
+ 10721 1
+ 51 10762
= 10771 10772
spec 9153 10716 9154
spec 10773 10724 10774
subst 10728 10730 10526 10770 10775
* 51 10717
* 1 10717
+ 10777 10778
* 51 10721
* 5 10721
+ 10780 10781
= 10782 1
+ 10717 10778
+ 10721 10781
= 10785 10771
= 10781 1
* 1 10716
+ 52 10788
* 5 10720
+ 7104 10790
= 10791 1
+ 1 10788
+ 5 10790
= 10794 8
= 10790 1
* 1 10715
+ 10510 10797
* 5 10719
+ 339 10799
= 10800 10582
* 5 8
+ 339 59
= 10802 10803
spec 73 1 7158
spec 10804 10510 10805
refl 10798
law 10807
subst 10801 10797 10520 10806 10808
spec 10804 10715 10805
subst 10796 10798 10521 10809 10810
refl 10793
law 10812
subst 10795 10788 10521 10811 10813
+ 1 10790
= 10791 10815
refl 10789
law 10817
subst 10816 52 1 7166 10818
subst 10792 10793 10724 10814 10819
spec 7173 10716 7174
subst 10787 10789 10724 10820 10821
refl 10784
law 10823
subst 10786 10778 10724 10822 10824
+ 1 10781
= 10782 10826
= 10780 1
* 51 10716
+ 9278 10829
* 51 10720
+ 9278 10831
= 10832 1
+ 51 10829
+ 51 10831
= 10835 216
= 10831 1
* 51 10715
+ 55 10838
* 51 10719
+ 7578 10840
= 10841 1
+ 1 10838
+ 5 10840
= 10844 8
= 10840 1
* 51 10510
+ 55 10847
* 51 339
+ 7578 10849
= 10850 1
+ 1 10847
+ 5 10849
= 10853 8
spec 56 10510 1325
refl 10852
law 10856
subst 10854 10847 10510 10855 10857
+ 1 10849
= 10850 10859
refl 10848
law 10861
subst 10860 55 1 7675 10862
subst 10851 10852 10715 10858 10863
spec 8575 1 8576
spec 8574 10510 10865
subst 10846 10848 10715 10864 10866
refl 10843
law 10868
subst 10845 10838 10715 10867 10869
+ 1 10840
= 10841 10871
refl 10839
law 10873
subst 10872 55 1 7675 10874
subst 10842 10843 10716 10870 10875
spec 8574 10715 10865
subst 10837 10839 10716 10876 10877
refl 10834
law 10879
subst 10836 10829 10716 10878 10880
+ 1 10831
= 10832 10882
refl 10830
law 10884
subst 10883 9278 51 9293 10885
subst 10833 10834 10717 10881 10886
spec 9300 10716 9301
subst 10828 10830 10717 10887 10888
refl 10779
law 10890
subst 10827 10777 10717 10889 10891
subst 10783 10784 10725 10825 10892
spec 7275 1 7276
spec 7274 10717 10894
subst 10723 10779 10725 10893 10895
subst 10723 10725 10526 10776 10896
* 216 10528
* 7271 10531
= 10899 7272
= 10531 1
* 216 216
* 7271 7271
= 10903 1
+ 216 10715
spec 9152 10715 9740
* 1 216
+ 9298 10907
* 51 7271
* 5 7271
+ 10909 10910
= 10911 1
+ 216 10907
+ 7271 10910
= 10914 9151
= 10910 1
+ 52 10510
+ 7104 339
+ 1 339
= 10918 10919
refl 10917
law 10921
subst 10920 52 1 7166 10922
spec 7173 1 7174
subst 10916 10917 10715 10923 10924
refl 10913
law 10926
subst 10915 10907 10715 10925 10927
+ 1 10910
= 10911 10929
= 10909 1
+ 9278 7578
= 10932 1
+ 51 55
+ 51 7578
= 10935 216
refl 10934
law 10937
subst 10936 55 1 7675 10938
+ 1 7578
= 10932 10940
refl 9299
law 10942
subst 10941 9278 51 9293 10943
subst 10933 10934 216 10939 10944
spec 9300 1 9301
subst 10931 9299 216 10945 10946
refl 10908
law 10948
subst 10930 9298 216 10947 10949
subst 10912 10913 10905 10928 10950
spec 7274 216 10894
subst 10904 10908 10905 10951 10952
subst 10904 10905 10717 10906 10953
* 216 193
* 7271 6
= 10956 7272
refl 10955
law 10958
subst 10957 193 216 9762 10959
* 1 6
= 10531 10961
refl 10528
law 10963
subst 10962 193 216 9762 10964
subst 10901 10955 10902 10960 10965
subst 10901 10902 10717 10954 10966
refl 10898
law 10968
subst 10900 10528 10717 10967 10969
* 1 10531
= 10532 10971
refl 10529
law 10973
subst 10972 193 216 9762 10974
subst 10714 10898 10718 10970 10975
subst 10714 10718 10526 10897 10976
refl 10530
law 10978
subst 10713 10529 10526 10977 10979
subst 10535 10695 10536 10712 10980
subst 10535 10536 10527 10694 10981
subst 10534 10530 10527 10982 10979
+ 51 216
+ 51 10715
* 10984 10985
+ 51 7271
+ 51 10719
* 10987 10988
= 10989 1
+ 1 10724
+ 51 10991
+ 10985 10992
+ 5 10726
+ 51 10994
+ 10988 10995
= 10996 1
+ 10715 10992
+ 51 10998
+ 10719 10995
+ 51 11000
= 11001 216
= 11000 1
+ 10510 10992
+ 1 11004
+ 339 10995
+ 5 11006
= 11007 8
= 11006 1
+ 10510 10991
+ 51 11010
+ 339 10994
+ 51 11012
= 11013 216
= 11012 1
spec 10748 10724 10749
subst 11015 10742 10524 10753 11016
refl 11011
law 11018
subst 11014 11010 10524 11017 11019
spec 10584 10991 10591
subst 11009 11011 10552 11020 11021
refl 11005
law 11023
subst 11008 11004 10552 11022 11024
spec 10755 10992 10756
subst 11003 11005 10553 11025 11026
subst 11003 10553 10526 10554 11027
refl 10999
law 11029
subst 11002 10998 10526 11028 11030
+ 10988 1
+ 51 10754
= 11032 11033
spec 9153 10715 9154
spec 11034 10992 11035
subst 10997 10999 10527 11031 11036
* 51 10985
* 216 10985
+ 11038 11039
* 51 10988
* 7271 10988
+ 11041 11042
= 11043 1
+ 10985 11039
+ 10988 11042
= 11046 11032
= 11042 1
+ 1 10520
+ 10985 11049
+ 5 10537
+ 10988 11051
= 11052 1
+ 10715 11049
+ 51 11054
+ 10719 11051
+ 51 11056
= 11057 216
= 11056 1
+ 10510 11049
+ 1 11060
+ 339 11051
+ 5 11062
= 11063 8
spec 10748 10520 10749
refl 11061
law 11066
subst 11064 11060 10724 11065 11067
spec 10755 11049 10756
subst 11059 11061 10991 11068 11069
refl 11055
law 11071
subst 11058 11054 10991 11070 11072
spec 11034 11049 11035
subst 11053 11055 10992 11073 11074
* 1 10985
+ 11038 11076
* 5 10988
+ 11041 11078
= 11079 1
+ 10985 11076
+ 10988 11078
= 11082 11032
= 11078 1
+ 52 10797
+ 7104 10799
= 11086 1
+ 1 10797
+ 5 10799
= 11089 8
refl 11088
law 11091
subst 11090 10797 10520 10806 11092
+ 1 10799
= 11086 11094
refl 11085
law 11096
subst 11095 52 1 7166 11097
subst 11087 11088 11049 11093 11098
spec 7173 10715 7174
subst 11084 11085 11049 11099 11100
refl 11081
law 11102
subst 11083 11076 11049 11101 11103
+ 1 11078
= 11079 11105
= 11041 1
+ 9278 10838
+ 9278 10840
= 11109 1
+ 51 10838
+ 51 10840
= 11112 216
refl 11111
law 11114
subst 11113 10838 10715 10867 11115
= 11109 10871
refl 11108
law 11118
subst 11117 9278 51 9293 11119
subst 11110 11111 10985 11116 11120
spec 9300 10715 9301
subst 11107 11108 10985 11121 11122
refl 11077
law 11124
subst 11106 11038 10985 11123 11125
subst 11080 11081 11050 11104 11126
spec 7274 10985 10894
subst 11048 11077 11050 11127 11128
subst 11048 11050 10992 11075 11129
refl 11045
law 11131
subst 11047 11039 10992 11130 11132
+ 1 11042
= 11043 11134
refl 11040
law 11136
subst 11135 11038 10985 11123 11137
subst 11044 11045 10993 11133 11138
* 10987 1
+ 55 7272
= 11140 11141
spec 7275 216 7276
spec 11142 10985 11143
subst 10990 11040 10993 11139 11144
subst 10990 10993 10527 11037 11145
* 193 1
s 11147
* 10984 11148
* 10987 10517
= 11150 11140
= 10517 1
+ 10715 51
+ 10719 51
= 11154 1
+ 51 10510
+ 1 11156
spec 8607 10510 8609
+ 10510 51
+ 1 11159
+ 339 51
+ 5 11161
= 11162 8
= 10582 10919
spec 15 10510 1325
spec 11164 51 11165
refl 11160
law 11167
subst 11163 11159 11156 11166 11168
spec 10755 51 10756
subst 11155 11160 11157 11169 11170
subst 11155 11157 10985 11158 11171
s 10715
= 1 11154
+ 10715 0
s 11175
+ 10719 0
s 11177
= 11178 193
add0 10715
law 11180
refl 11176
law 11182
subst 11179 11175 10715 11181 11183
addS 10715 0
law 11185
subst 11155 11176 11173 11184 11186
refl 11153
law 11188
subst 11174 11153 11173 11187 11189
= 10517 193
= 10516 1
* 216 1
* 7271 5
= 11194 1
+ 55 10510
+ 7578 339
= 11197 10919
refl 11196
law 11199
subst 11198 55 1 7675 11200
spec 7274 1 10894
subst 11195 11196 10715 11201 11202
= 10516 64
refl 11147
law 11205
subst 11204 193 216 9762 11206
subst 11192 11193 10715 11203 11207
refl 11148
law 11209
subst 11191 11147 10715 11208 11210
subst 11152 11173 11153 11190 11211
subst 11152 11153 10985 11172 11212
refl 11149
law 11214
subst 11151 11148 10985 11213 11215
* 1 10517
= 10518 11217
s 193
= 10515 1
+ 216 51
+ 7271 51
= 11222 1
+ 51 9744
+ 51 9714
= 11225 216
refl 11224
law 11227
subst 11226 9744 216 9746 11228
spec 9152 51 9740
subst 11223 11224 10984 11229 11230
s 216
= 1 11222
+ 216 0
s 11234
+ 7271 0
s 11236
= 11237 193
add0 216
law 11239
refl 11235
law 11241
subst 11238 11234 216 11240 11242
addS 216 0
law 11244
subst 11223 11235 11232 11243 11245
refl 11221
law 11247
subst 11233 11221 11232 11246 11248
= 10515 193
refl 11219
law 11251
subst 11250 193 216 9762 11252
subst 11220 11232 11221 11249 11253
subst 11220 11221 10984 11231 11254
* 11219 11148
refl 11256
law 11257
subst 11218 11219 10984 11255 11258
subst 10519 11149 10986 11216 11259
subst 10519 10986 10527 11146 11260
subst 10519 10527 10530 10983 11261
subst 10513 193 5 10514 11262
mp 10506 10507 11263
intro 11264
mp 10503 1325 11265
intro 11266
gen 11267
mp 196 10496 11268
intro 11269
dne 11270
intro 11271
gen 11272
mp 347 10494 11273
intro 11274
spec 198 1 1325
= 0 1
imp 11277 89
imp 229 11278
spec 189 0 1325
spec 11279 1 11280
mp 229 11281 1325
mp 11277 11282 3184
intro 11283
mp 192 11276 11284
intro 11285
gen 11286
mp 338 11275 11287
intro 11288
imp 316 89
all 11290
= 5696 17
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 616 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
* 193 5
spec 300 11302 1325
spec 11301 17 11303
imp 624 89
all 11305
imp 11306 89
spec 11305 1 1325
imp 5703 624
* 381 1
+ 11310 5
= 11311 512
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 909 11316
imp 11317 89
imp 11318 918
all 11319
= 309 519
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 307 11325
imp 11326 89
= 519 318
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 307 11332
imp 11333 89
imp 11327 11334
all 11335
all 11336
spec 329 112 1325
spec 11337 17 11338
spec 11320 5 11339
spec 11309 1 11340
mp 316 11341 1325
mp 325 11308 11342
intro 11343
mp 11307 1325 11344
intro 11345
gen 11346
mp 11291 11304 11347
intro 11348
dne 11349
gen 11350
gen 11351
gen 11352
mp 336 11289 11353
intro 11354
mp 315 1325 5835
intro 11356
dne 11357
mp 307 1325 11358
mp 313 1325 1325
intro 11360
intro 11361
mp 315 1325 11362
intro 11363
dne 11364
spec 464 1 1325
= 1 5848
subst 11367 309 127 1325 5856
subst 2175 309 318 5857 11368
mp 319 11366 11369
intro 11370
mp 466 1325 11371
intro 11372
gen 11373
mp 312 11365 11374
intro 11375
dne 11376
mp 322 11359 11377
intro 11378
intro 11379
gen 11380
gen 11381
gen 11382
gen 11383
mp 330 11355 11384
intro 11385
= 289 168
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 287 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 299 11396
all 11397
= 7 168
imp 11399 89
all 11400
imp 11401 89
+ 10497 5
= 11403 0
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
ind 299
+ 58 0
= 11415 0
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 220 11420
imp 11421 89
spec 11411 0 1325
mp 220 1325 9683
* 193 0
+ 11425 0
= 11426 0
spec 11417 0 1325
* 6 0
+ 11429 0
= 11430 1
mul0 193
law 11432
add0 11425
law 11434
subst 11431 11425 0 11433 11435
mp 11427 11428 11436
intro 11437
mp 11419 11424 11438
intro 11439
mp 11422 11423 11440
intro 11441
mp 11413 11414 11442
+ 571 5
= 11444 283
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 8776 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
mp 293 1325 1325
intro 11455
intro 11456
mp 295 1325 11457
intro 11458
dne 11459
+ 5892 5
= 11461 561
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 8867 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
= 6 283
imp 11472 89
+ 3002 1
= 11474 561
imp 11475 89
all 11476
imp 11477 89
+ 571 168
= 11479 283
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
spec 11469 6 1325
imp 9713 89
= 726 5
imp 11489 89
all 11490
imp 11491 89
imp 11488 11492
imp 5095 11493
spec 210 6 1325
spec 11494 283 11495
mp 5049 11496 1325
mp 11473 11497 1325
mp 11478 1325 11498
+ 288 6
= 11500 168
spec 11481 1 1325
+ 568 168
= 11503 1
s 289
s 5878
= 11506 193
refl 11505
law 11508
subst 11507 289 17 1325 11509
addS 288 5
law 11511
subst 11504 11505 168 11510 11512
mp 11501 11502 11513
intro 11514
mp 11483 11499 11515
intro 11516
mp 11486 11487 11517
intro 11518
mp 11471 1325 11519
intro 11520
+ 571 0
= 11522 283
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 6639 11527
imp 11528 89
spec 11469 0 1325
spec 220 112 1325
mp 6639 1325 11531
* 283 193
+ 11533 0
= 11534 168
spec 11524 193 1325
+ 6318 0
= 11537 1
+ 288 283
= 6162 1
+ 64 1
+ 64 168
= 11541 11542
= 1 561
= 1 168
refl 6
law 11546
subst 11545 6 283 1325 11547
refl 283
law 11549
subst 11544 283 6 11548 11550
+ 58 6
refl 11552
law 11553
subst 11543 6 283 11551 11554
subst 11540 11500 168 11513 11555
mulS 283 1
law 11557
add0 11533
law 11559
subst 11538 11533 11539 11558 11560
subst 11538 11539 168 11556 11561
mp 11535 11536 11562
intro 11563
mp 11526 11532 11564
intro 11565
mp 11529 11530 11566
intro 11567
mp 11471 1325 11568
intro 11569
mp 11473 11521 11570
intro 11571
dne 11572
mp 11471 1325 11573
intro 11574
gen 11575
mp 292 11460 11576
intro 11577
dne 11578
intro 11579
mp 295 1325 6051
intro 11581
dne 11582
mp 287 11580 11583
mp 11454 1325 11584
intro 11585
gen 11586
mp 298 1325 11587
intro 11588
dne 11589
intro 11590
gen 11591
mp 11398 11443 11592
gen 11593
mp 301 11386 11594
intro 11595
= 8 283
imp 11597 89
all 11598
imp 11599 89
imp 11600 268
imp 229 11601
all 11602
imp 11603 272
imp 11604 89
imp 11605 89
imp 229 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 280 11611
all 11612
= 8 0
imp 11614 89
all 11615
imp 11616 89
imp 11617 268
imp 229 11618
all 11619
imp 11620 200
imp 11621 89
imp 11622 89
imp 229 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
ind 280
= 59 168
imp 11630 89
all 11631
imp 11632 89
imp 11617 11633
imp 229 11634
all 11635
imp 102 89
imp 11636 11637
imp 11638 89
imp 11639 89
imp 220 11640
imp 11641 89
spec 11626 193 1325
= 216 0
imp 11644 89
all 11645
imp 11646 89
spec 181 0 1325
imp 108 229
imp 225 11649
all 11650
spec 125 51 1325
spec 11651 1 11652
spec 11650 0 11653
mp 229 11654 1325
mp 11617 11655 1325
mp 11647 11648 11656
intro 11657
dne 11658
intro 11659
intro 11660
gen 11661
mp 11636 1325 11662
mp 102 11663 5678
intro 11664
mp 11639 11424 11665
intro 11666
mp 11642 11643 11667
intro 11668
mp 11628 11629 11669
imp 3755 268
imp 229 11671
all 11672
imp 635 89
imp 11673 11674
imp 11675 89
imp 11676 89
imp 229 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
* 5 168
= 216 11683
imp 11684 89
all 11685
imp 11686 89
* 17 283
= 59 11688
imp 11689 89
all 11690
imp 11691 89
imp 11600 11692
imp 229 11693
all 11694
= 113 11683
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 11695 11700
imp 11701 89
imp 11702 89
imp 11687 11703
imp 11704 89
spec 11680 10961 1325
= 216 168
imp 11707 89
all 11708
imp 11709 89
spec 236 1 1325
spec 235 6 11711
mp 229 11712 1325
spec 220 5 1325
mp 11710 11713 11714
mp 11687 1325 11715
imp 11545 89
= 70 112
imp 11718 89
all 11719
imp 11720 89
= 70 148
imp 11722 89
all 11723
imp 11724 89
imp 11721 11725
spec 249 1 1325
spec 248 5 11727
spec 11726 168 11728
imp 363 416
imp 229 11730
spec 11731 1 1325
mp 229 11732 1325
spec 251 17 8985
spec 209 168 6420
mp 11600 11735 1325
mp 11717 11736 1325
mp 287 11734 11737
mp 264 11733 11738
mp 268 11729 11739
mp 11692 1325 11740
intro 11741
= 64 11683
spec 11690 5 1325
= 9106 11688
subst 1199 1 168 1325 3183
* 1 283
= 288 11747
spec 66 168 1325
spec 11748 5 11749
subst 11745 168 1 11746 11750
mp 11743 11744 11751
intro 11752
mp 11692 1325 11753
intro 11754
mp 11717 11742 11755
intro 11756
dne 11757
intro 11758
intro 11759
gen 11760
mp 11695 1325 11761
= 8 11683
imp 11763 89
all 11764
imp 11765 89
spec 3493 1 3494
spec 6581 10961 11767
mp 121 11768 1325
spec 259 1 1325
spec 258 6 11770
mp 11710 11771 11714
mp 11766 11769 11772
mp 11699 11762 11773
intro 11774
mp 11702 11716 11775
intro 11776
mp 11705 11706 11777
intro 11778
intro 11779
mp 121 1325 1325
intro 11781
intro 11782
mp 273 1325 11783
intro 11784
dne 11785
mp 121 11780 11786
intro 11787
mp 271 1325 1325
intro 11789
intro 11790
mp 273 1325 11791
intro 11792
dne 11793
mp 271 11788 11794
intro 11795
mp 274 1325 1325
intro 11797
intro 11798
mp 276 1325 11799
intro 11800
dne 11801
mp 274 11796 11802
intro 11803
mp 276 1325 5010
intro 11805
dne 11806
mp 229 11804 11807
intro 11808
mp 277 11809 1325
mp 11682 1325 11810
intro 11811
gen 11812
mp 279 1325 11813
intro 11814
dne 11815
intro 11816
gen 11817
mp 11613 11670 11818
gen 11819
mp 282 11596 11820
intro 11821
+ 7107 1
= 11823 69
imp 11824 89
all 11825
imp 11826 89
= 25 7107
imp 11828 89
all 11829
imp 11830 89
= 113 7959
imp 11832 89
all 11833
imp 11834 89
+ 7959 1
= 11836 5
imp 11837 89
all 11838
imp 11839 89
imp 11840 121
imp 11835 11841
spec 6582 7104 6583
spec 11842 59 11843
= 5 7104
spec 6427 7104 6428
= 1 7107
refl 7104
law 11848
subst 11847 7104 5 7130 11849
mp 11845 11846 11850
mp 11831 11844 11851
= 11836 148
imp 11853 89
all 11854
imp 11855 89
imp 229 11856
imp 8798 11857
= 147 7970
imp 11859 89
all 11860
imp 11861 89
imp 108 11862
imp 6631 11863
all 11864
= 3482 112
imp 11866 89
all 11867
imp 11868 89
* 364 17
+ 11870 1
= 11871 148
imp 11872 89
all 11873
imp 11874 89
imp 108 11875
imp 11869 11876
all 11877
all 11878
spec 157 5 1325
spec 11879 5 11880
spec 11865 51 11881
spec 11858 1 11882
mp 5041 11883 5043
mp 229 11884 1325
mp 11827 11852 11885
intro 11886
gen 11887
gen 11888
mp 260 11822 11889
intro 11890
+ 9716 1
= 11892 9714
imp 11893 89
all 11894
imp 11895 89
= 7837 18
imp 11897 89
all 11898
imp 11899 89
imp 11900 6579
all 11901
spec 166 5 1325
spec 11902 1 11903
spec 164 51 11904
= 169 9714
imp 11906 89
all 11907
imp 11908 89
= 11892 168
imp 11910 89
all 11911
imp 11912 89
+ 8122 1
= 11914 283
imp 11915 89
all 11916
imp 11917 89
= 11914 5
imp 11919 89
all 11920
imp 11921 89
imp 5095 11922
imp 11918 11923
+ 7284 1
= 11925 17
imp 11926 89
all 11927
imp 11928 89
= 11925 5
imp 11930 89
all 11931
imp 11932 89
imp 108 11933
imp 11929 11934
all 11935
spec 125 9714 1325
spec 11936 6 11937
spec 11924 9744 11938
= 9714 6
imp 9718 11922
spec 110 9714 1325
spec 11941 6 11942
subst 11545 6 7271 9733 11547
subst 9718 7271 6 11944 9715
mp 11940 11943 11945
mp 11913 11939 11946
= 7 9714
imp 11948 89
all 11949
imp 11950 89
= 665 168
imp 11952 89
all 11953
imp 11954 89
imp 186 5095
imp 11955 11956
spec 5104 193 5105
spec 11957 9744 11958
mp 173 11959 1325
= 193 9744
imp 9743 186
spec 110 193 1325
spec 11962 9744 11963
subst 9747 9744 216 9746 9760
subst 9743 216 9744 11965 9762
mp 11961 11964 11966
mp 11951 11960 11967
mp 11909 11947 11968
mp 11896 11905 11969
intro 11970
gen 11971
gen 11972
mp 253 11891 11973
intro 11974
= 7616 348
imp 11976 89
all 11977
imp 11978 89
* 112 64
= 11980 69
spec 11977 64 1325
* 127 7769
= 11983 1
* 238 5
* 7970 17
= 11986 9106
refl 11985
law 11988
subst 11987 238 17 1325 11989
= 1 11986
spec 8479 1 8480
spec 8005 5 11992
subst 11991 11985 11980 11993 11989
subst 11984 11985 69 11990 11994
mp 11981 11982 11995
intro 11996
mp 11979 1325 11997
intro 11998
gen 11999
mp 241 1325 12000
intro 12001
dne 12002
intro 12003
gen 12004
gen 12005
gen 12006
mp 250 11975 12007
intro 12008
+ 9278 1
= 12010 69
imp 12011 89
all 12012
imp 12013 89
= 216 9278
imp 12015 89
all 12016
imp 12017 89
= 12010 5
imp 12019 89
all 12020
imp 12021 89
imp 12022 229
imp 12018 12023
spec 11651 9278 11652
spec 12024 59 12025
= 51 9278
= 51 1
imp 12028 229
spec 110 51 1325
spec 12029 9278 12030
= 1 9278
refl 9278
law 12033
subst 12032 9278 51 9293 12034
mp 12027 12031 12035
mp 12018 12026 12036
= 12010 148
imp 12038 89
all 12039
imp 12040 89
imp 229 12041
imp 493 12042
= 6650 7970
imp 12044 89
all 12045
imp 12046 89
imp 108 12047
imp 359 12048
all 12049
spec 6665 5 6666
spec 12050 51 12051
spec 12043 1 12052
mp 225 12053 1325
mp 229 12054 1325
mp 12014 12037 12055
intro 12056
intro 12057
gen 12058
gen 12059
mp 237 12009 12060
intro 12061
imp 97 220
spec 175 0 1325
spec 12063 1 12064
mp 97 12065 8758
gen 12066
mp 221 12062 12067
intro 12068
spec 5104 1 5105
spec 8752 5 12070
spec 5459 1 5460
mp 108 12072 1325
mp 187 12073 1325
mp 186 12071 12074
mp 204 12075 1325
mp 5086 5087 12076
intro 12077
dne 12078
intro 12079
intro 12080
gen 12081
gen 12082
mp 215 12069 12083
intro 12084
mp 192 11276 1325
= 562 112
imp 12087 89
all 12088
imp 12089 89
spec 12088 1 1325
+ 561 5
= 12092 1
= 1 133
refl 135
law 12095
subst 12094 135 17 1325 12096
subst 6923 17 135 12097 6930
= 12092 128
+ 51 1165
+ 112 193
+ 127 6
= 1 12102
= 12102 1
+ 112 216
+ 127 7271
= 12106 1
+ 51 113
+ 51 4256
= 12109 216
spec 7508 1 7509
refl 12108
law 12112
subst 12110 113 1165 12111 12113
+ 127 216
+ 51 128
= 12115 12116
spec 7520 51 7521
spec 12117 1 12118
subst 12107 12108 12100 12114 12119
= 12102 128
refl 12101
law 12122
subst 12121 193 216 9762 12123
subst 12104 12105 12100 12120 12124
subst 12103 12101 12100 12125 12123
+ 7914 1
+ 7253 5
= 12128 1
+ 7253 1
= 12130 12116
spec 9153 112 9154
spec 12131 1 12132
subst 12129 12108 12100 12114 12133
= 12092 13
refl 665
law 12136
subst 12135 283 7914 8140 12137
subst 12093 12127 12100 12134 12138
subst 12093 12100 12101 12126 12139
subst 12099 193 5 10514 12140
subst 12093 135 17 12098 12141
mp 8747 12091 12142
intro 12143
mp 12090 1325 12144
intro 12145
gen 12146
mp 196 12086 12147
intro 12148
dne 12149
mp 8750 1325 12150
intro 12151
= 112 1
= 112 113
= 1 8126
refl 9719
law 12156
subst 12155 9719 17 10131 12157
subst 12154 0 1 3184 12158
subst 12153 25 5 1325 12159
mp 37 1325 12160
intro 12161
dne 12162
mp 8750 1325 12163
intro 12164
mp 192 12152 12165
intro 12166
dne 12167
mp 8750 1325 12168
intro 12169
gen 12170
mp 107 1325 12171
intro 12172
dne 12173
intro 12174
intro 12175
gen 12176
gen 12177
mp 211 12085 12178
intro 12179
= 8 168
imp 12181 89
all 12182
imp 12183 89
imp 717 12184
all 12185
imp 206 12186
all 12187
imp 97 89
imp 12189 11617
all 12190
ind 206
mp 97 1325 8758
intro 12193
dne 12194
intro 12195
gen 12196
mp 12191 12192 12197
= 25 283
imp 12199 89
all 12200
imp 12201 89
spec 175 1 1325
spec 174 17 12203
imp 11674 363
spec 12205 1 1325
= 562 6
imp 12207 89
all 12208
imp 12209 89
imp 635 12210
spec 175 17 1325
spec 12211 1 12212
mp 121 12213 1325
subst 3479 193 5 10514 12214
mp 8750 1325 12215
intro 12216
mp 272 12206 12217
mp 264 12204 12218
subst 3755 193 5 10514 12219
mp 12202 1325 12220
intro 12221
gen 12222
mp 196 12086 12223
intro 12224
dne 12225
mp 12184 1325 12226
intro 12227
spec 97 6 1325
subst 11600 0 1 3184 12229
mp 12184 1325 12230
intro 12231
mp 192 12228 12232
intro 12233
dne 12234
intro 12235
gen 12236
intro 12237
gen 12238
mp 12188 12198 12239
mp 207 12180 12240
intro 12241
= 193 0
imp 12243 89
= 6 193
imp 12245 89
all 12246
imp 12247 89
imp 12244 12248
imp 198 12249
all 12250
= 0 0
imp 12252 89
= 0 193
imp 12254 89
all 12255
imp 12256 89
imp 12253 12257
ind 198
refl 0
law 12260
mp 12252 1325 12261
intro 12262
dne 12263
intro 12264
mp 12258 12259 12265
= 193 193
spec 12246 1 1325
refl 193
law 12269
mp 12267 12268 12270
intro 12271
intro 12272
intro 12273
gen 12274
mp 12251 12266 12275
mp 199 12242 12276
intro 12277
mp 186 12071 1325
spec 110 1 1325
spec 109 5 12280
mp 1199 12281 1937
mp 204 12279 12282
mp 5086 5087 12283
intro 12284
intro 12285
gen 12286
gen 12287
mp 190 12278 12288
intro 12289
nz 1
law 12291
+ 5 193
= 12293 3190
+ 1 6
= 12295 3178
= 6 0
imp 12296 12297
+ 1 168
= 12299 13
= 168 5
imp 12300 12301
all 12302
spec 46 193 1325
spec 12303 0 12304
spec 12298 5 12305
+ 17 6
= 12307 1
= 1 9719
refl 3190
law 12310
subst 12309 3190 5 9723 12311
subst 9697 5 3190 12312 1325
+ 17 7271
= 12314 1
+ 17 216
= 12316 9707
spec 7361 51 7362
spec 12317 1 12318
subst 12315 8606 9694 9705 12319
= 12307 25
refl 12293
law 12322
subst 12321 193 216 9762 12323
subst 12308 8605 9694 12320 12324
subst 12308 9694 7 9738 12325
subst 12308 7 3190 12313 12326
mp 12294 12306 12327
mp 12243 12292 12328
mp 89 1325 12329
intro 12330
gen 12331
mp 179 1325 12332
intro 12333
dne 12334
intro 12335
gen 12336
mp 182 12290 12337
intro 12338
spec 11953 1 1325
+ 283 5
= 12341 193
= 1 135
refl 25
law 12344
subst 12343 25 5 1325 12345
subst 1422 5 25 12346 1424
= 12341 1
+ 51 42
s 25
= 1 3850
= 3850 1
+ 42 51
+ 1206 51
= 12354 1
+ 1 9698
spec 8607 17 8609
+ 1 9716
+ 5 8122
= 12359 8
refl 12358
law 12361
subst 12360 9716 9698 10126 12362
spec 2017 51 2019
subst 12355 12358 12356 12363 12364
subst 12355 12356 12349 12357 12365
s 42
= 1 12354
+ 42 0
s 12369
+ 1206 0
s 12371
= 12372 193
add0 42
law 12374
refl 12370
law 12376
subst 12373 12369 42 12375 12377
addS 42 0
law 12379
subst 12355 12370 12367 12378 12380
refl 12353
law 12382
subst 12368 12353 12367 12381 12383
= 3850 193
spec 4851 1 4852
refl 12350
law 12387
subst 12385 25 42 12386 12388
subst 12352 12367 12353 12384 12389
subst 12352 12353 12349 12366 12390
subst 12351 12350 12349 12391 12388
+ 7914 5
= 12393 1
+ 51 135
= 12395 216
refl 9707
law 12397
subst 12396 25 42 12386 12398
= 12127 12108
spec 9153 17 9154
spec 12400 1 12401
subst 12394 9707 12349 12399 12402
= 12341 13
refl 169
law 12405
subst 12404 168 9698 10141 12406
subst 12348 9706 12349 12403 12407
subst 12348 12349 12350 12392 12408
subst 12342 25 5 12347 12409
mp 170 12340 12410
intro 12411
mp 11955 1325 12412
intro 12413
gen 12414
mp 107 1325 12415
intro 12416
dne 12417
intro 12418
gen 12419
gen 12420
mp 176 12339 12421
intro 12422
spec 130 1 1325
+ 113 5
= 12425 18
= 7837 113
= 4256 112
imp 12427 12428
= 4512 8
= 4511 5
imp 12430 12431
all 12432
spec 40 113 1325
spec 12433 17 12434
spec 12429 5 12435
+ 4256 17
= 12437 1
+ 1 1206
+ 133 5
= 1 12440
= 12440 1
+ 1753 5
= 12443 1
+ 5 1165
spec 32 112 7377
+ 17 4256
= 12447 25
refl 2016
law 12449
subst 12448 113 1165 12111 12450
+ 1753 1
+ 17 128
= 12452 12453
spec 7012 112 7013
spec 12454 1 12455
subst 12444 2016 12445 12451 12456
subst 12444 12445 12439 12446 12457
= 12440 13
spec 7508 5 7509
refl 159
law 12461
subst 12459 135 1206 12460 12462
subst 12442 2015 12439 12458 12463
subst 12441 159 12439 12464 12462
+ 1165 5
+ 2643 17
= 12467 1
+ 1 135
+ 5 133
= 12470 8
refl 12469
law 12472
subst 12471 135 1206 12460 12473
+ 2643 1
= 12475 7529
spec 22 112 2018
spec 12476 5 12477
subst 12468 12469 12439 12474 12478
= 12437 42
refl 12425
law 12481
subst 12480 113 1165 12111 12482
subst 12438 12466 12439 12479 12483
subst 12438 12439 159 12465 12484
subst 12438 159 18 1325 12485
mp 12426 12436 12486
mp 114 12424 12487
intro 12488
mp 132 1325 12489
intro 12490
gen 12491
mp 162 1325 12492
intro 12493
dne 12494
intro 12495
gen 12496
gen 12497
gen 12498
mp 167 12423 12499
intro 12500
* 364 112
+ 12502 1
= 12503 146
imp 12504 89
all 12505
imp 12506 89
* 512 127
+ 12508 1
= 12509 12502
imp 12510 89
all 12511
imp 12512 89
+ 7745 7616
+ 12502 12514
= 12515 146
spec 12511 12514 1325
+ 7770 64
+ 12508 12518
= 12519 8263
= 1 6892
refl 475
law 12522
subst 12521 475 127 1325 12523
subst 1927 127 475 12524 1929
* 6892 5
+ 7770 12526
+ 12508 12527
* 6892 1
= 12528 12529
= 1 4256
refl 113
law 12532
subst 12531 113 17 1325 12533
subst 6923 17 113 12534 6930
= 12528 1
+ 7745 7885
+ 6936 12537
+ 64 12538
* 475 113
* 6892 4256
= 1 12541
= 12541 1
* 2336 1165
+ 17 512
* 12545 2643
= 12546 1
+ 64 7745
+ 6936 7885
+ 12548 12549
+ 7769 7770
* 127 512
+ 6955 12552
+ 12551 12553
= 12554 1
+ 7745 12549
+ 64 12556
+ 7770 12553
+ 7769 12558
= 12559 7788
+ 7770 6982
+ 6955 9138
= 12561 12562
spec 10185 6936 10186
spec 12563 7885 12564
refl 12557
law 12566
subst 12560 12556 12538 12565 12567
+ 12551 1
+ 7769 9138
= 12569 12570
spec 7905 7745 7906
spec 12571 12549 12572
subst 12555 12557 12539 12568 12573
* 5 1165
* 364 1165
+ 12575 12576
* 17 2643
* 512 2643
+ 12578 12579
= 12580 1
+ 12548 12576
+ 12551 12579
= 12583 12569
= 12579 1
+ 7268 12502
+ 7589 12508
= 12587 1
+ 6936 12502
+ 6955 12508
= 12590 6982
spec 7596 112 7597
refl 12589
law 12593
subst 12591 12502 7885 12592 12594
+ 1 12508
= 12587 12596
refl 12586
law 12598
subst 12597 7268 6936 7598 12599
subst 12588 12589 12549 12595 12600
* 512 8
+ 7589 7595
= 12602 12603
* 519 8
* 519 5
+ 12606 10329
= 12605 12607
all 12608
spec 74 364 1325
spec 12609 1 12610
spec 12604 112 12611
subst 12585 12586 12549 12601 12612
refl 12582
law 12614
subst 12584 12576 12549 12613 12615
+ 1 12579
= 12580 12617
= 12578 1
+ 59 7745
+ 69 7770
= 12621 10006
refl 12620
law 12623
subst 12622 59 64 9198 12624
spec 7121 1 7122
spec 72 112 12626
subst 12619 12620 12548 12625 12627
refl 12577
law 12629
subst 12618 12575 12548 12628 12630
subst 12581 12582 12550 12616 12631
* 12545 1
+ 70 7595
= 12633 12634
* 135 1
+ 238 59
= 12636 12637
all 12638
spec 80 5 1325
spec 12639 364 12640
spec 12635 1165 12641
subst 12547 12577 12550 12632 12642
subst 12547 12550 12539 12574 12643
* 2336 113
* 12545 4256
= 12646 12633
refl 12645
law 12648
subst 12647 113 1165 12111 12649
* 1 4256
= 12541 12651
spec 7215 5 7216
refl 12540
law 12654
subst 12652 475 2336 12653 12655
subst 12543 12645 12544 12650 12656
subst 12543 12544 12539 12644 12657
subst 12542 12540 12539 12658 12655
+ 6936 7745
+ 64 12660
+ 7885 12661
+ 6955 7770
+ 7769 12663
+ 12552 12664
= 12665 1
+ 7885 12660
+ 64 12667
+ 12552 12663
+ 7769 12669
= 12670 7788
= 12669 1
+ 7885 7745
+ 6936 12673
+ 12552 7770
+ 6955 12675
= 12676 6982
+ 12552 1
+ 1 12552
= 12678 12679
spec 15 7885 1325
spec 12680 7745 12681
refl 12674
law 12683
subst 12677 12673 12537 12682 12684
+ 12552 6982
+ 6955 12678
= 12686 12687
* 364 519
+ 12689 8
+ 12689 1
+ 5 12691
= 12690 12692
all 12693
spec 34 7885 1325
spec 12694 6936 12695
spec 12688 7745 12696
subst 12672 12674 12538 12685 12697
refl 12668
law 12699
subst 12671 12667 12538 12698 12700
+ 12552 7788
+ 7769 12678
= 12702 12703
spec 12694 64 12695
spec 12704 12660 12705
subst 12666 12668 12539 12701 12706
* 475 1
+ 7745 12708
+ 7885 12709
+ 12552 12527
= 12711 12678
= 12527 1
+ 64 6936
+ 7745 12714
+ 7769 6955
+ 7770 12716
= 12717 1
+ 7745 6936
+ 64 12719
+ 7770 6955
+ 7769 12721
= 12722 7788
spec 10007 6936 10008
refl 12720
law 12725
subst 12723 12719 12660 12724 12726
+ 7770 7788
= 12728 12570
spec 10185 64 10186
spec 12729 6936 12730
subst 12718 12720 12661 12727 12731
= 12527 9138
= 12526 1
* 2336 1
* 12545 5
= 12736 1
+ 59 7268
+ 69 7589
= 12739 1
+ 64 7268
+ 7769 7589
= 12742 7788
refl 12741
law 12744
subst 12743 7268 6936 7598 12745
= 12739 7602
refl 12738
law 12748
subst 12747 59 64 9198 12749
subst 12740 12741 12714 12746 12750
spec 12635 1 12641
subst 12737 12738 12714 12751 12752
= 12526 64
refl 12708
law 12755
subst 12754 475 2336 12653 12756
subst 12734 12735 12714 12753 12757
refl 12709
law 12759
subst 12733 12708 12714 12758 12760
subst 12713 12715 12661 12732 12761
refl 12710
law 12763
subst 12712 12709 12661 12762 12764
+ 1 12527
= 12528 12766
+ 12502 12709
refl 12768
law 12769
subst 12767 12502 7885 12592 12770
subst 12536 12710 12662 12765 12771
subst 12536 12662 12539 12707 12772
subst 12536 12539 12540 12659 12773
subst 12530 113 17 12535 12774
subst 12520 475 127 12525 12775
mp 12516 12517 12776
intro 12777
mp 12513 1325 12778
intro 12779
gen 12780
mp 116 1325 12781
intro 12782
dne 12783
mp 12507 1325 12784
intro 12785
gen 12786
mp 131 1325 12787
intro 12788
dne 12789
intro 12790
intro 12791
gen 12792
gen 12793
gen 12794
gen 12795
mp 158 12501 12796
intro 12797
+ 3882 1
= 12799 133
imp 12800 89
all 12801
imp 12802 89
+ 512 127
+ 12804 1
= 12805 3882
imp 12806 89
all 12807
imp 12808 89
+ 3882 8
= 12810 133
spec 12807 8 1325
+ 12804 18
= 12813 1165
+ 6892 1
= 12813 12815
= 12813 1
+ 5 1820
+ 1 12818
+ 475 113
+ 6892 4256
= 1 12821
= 12821 1
+ 2336 1165
+ 12545 2643
= 12825 1
+ 1 1820
+ 5 12827
spec 32 1820 7377
+ 364 1165
+ 5 12830
+ 512 2643
+ 17 12832
= 12833 25
= 12832 1
+ 1 3882
+ 5 12804
= 12837 8
spec 7215 112 7216
refl 12836
law 12840
subst 12838 3882 1820 12839 12841
+ 512 8
+ 5 3608
= 12843 12844
+ 519 8
+ 5 1898
= 12846 12847
all 12848
spec 34 364 1325
spec 12849 1 12850
spec 12845 112 12851
subst 12835 12836 12827 12842 12852
refl 12831
law 12854
subst 12834 12830 12827 12853 12855
+ 12545 1
+ 17 3608
= 12857 12858
spec 7012 364 7013
spec 12859 1165 12860
subst 12826 12831 12828 12856 12861
subst 12826 12828 12819 12829 12862
+ 2336 113
+ 12545 4256
= 12865 12857
refl 12864
law 12867
subst 12866 113 1165 12111 12868
+ 1 4256
= 12821 12870
refl 12820
law 12872
subst 12871 475 2336 12653 12873
subst 12823 12864 12824 12869 12874
subst 12823 12824 12819 12863 12875
subst 12822 12820 12819 12876 12873
+ 1820 13
+ 1856 1047
= 12879 1
+ 1 2336
+ 112 12881
+ 5 12545
+ 127 12883
= 12884 1
+ 112 2336
+ 1 12886
+ 127 12545
+ 5 12888
= 12889 8
+ 127 25
= 12891 12453
spec 7520 5 7521
spec 12892 364 12893
refl 12887
law 12895
subst 12890 12886 12818 12894 12896
spec 7530 2336 7531
subst 12885 12887 12819 12897 12898
+ 364 13
+ 112 12900
+ 512 1047
+ 127 12902
= 12903 128
= 12902 1
+ 1 475
+ 5 6892
= 12907 8
refl 12906
law 12909
subst 12908 475 2336 12653 12910
spec 12845 5 12851
subst 12905 12906 12881 12911 12912
refl 12901
law 12914
subst 12904 12900 12881 12913 12915
+ 1856 1
+ 127 3608
= 12917 12918
+ 475 1
= 12920 7517
all 12921
spec 23 112 1325
spec 12922 364 12923
spec 12919 13 12924
subst 12880 12901 12882 12916 12925
subst 12880 12882 12819 12899 12926
+ 1820 8
+ 1856 18
= 12929 12917
refl 12928
law 12931
subst 12930 8 13 7320 12932
+ 1 18
= 12813 12934
refl 12810
law 12936
subst 12935 3882 1820 12839 12937
subst 12817 12928 12878 12933 12938
subst 12817 12878 12819 12927 12939
subst 12817 12819 12820 12877 12940
subst 12816 113 17 12535 12941
subst 12814 475 127 12525 12942
mp 12811 12812 12943
intro 12944
mp 12809 1325 12945
intro 12946
gen 12947
mp 116 1325 12948
intro 12949
dne 12950
mp 12803 1325 12951
intro 12952
gen 12953
mp 131 1325 12954
intro 12955
dne 12956
intro 12957
intro 12958
gen 12959
gen 12960
gen 12961
gen 12962
mp 145 12798 12963
intro 12964
= 7528 17
spec 11867 8 1325
+ 364 18
= 12968 1
= 12968 13
= 1 4511
subst 12971 4256 112 1325 4656
subst 1939 112 4256 12972 1941
+ 1 2643
+ 4511 5
= 1 12975
= 12975 1
+ 4848 5
= 12978 1
+ 5 1935
spec 32 127 7377
+ 17 475
= 12982 25
spec 7285 1 7286
refl 7529
law 12985
subst 12983 128 1935 12984 12986
+ 4848 1
+ 17 3482
= 12988 12989
spec 7012 127 7013
spec 12990 1 12991
subst 12979 7529 12980 12987 12992
subst 12979 12980 12974 12981 12993
= 12975 13
spec 7285 5 7286
refl 7837
law 12997
subst 12995 4256 2643 12996 12998
subst 12977 12475 12974 12994 12999
subst 12976 7837 12974 13000 12998
+ 127 13
+ 364 1047
= 13003 1
+ 5 4511
= 13005 8
refl 12870
law 13007
subst 13006 4256 2643 12996 13008
all 12845
spec 34 127 1325
spec 13010 1 13011
spec 7519 5 13012
subst 13004 12870 12974 13009 13013
= 12968 3482
refl 7528
law 13016
subst 13015 8 13 7320 13017
subst 12969 13002 12974 13014 13018
subst 12969 12974 7837 13001 13019
subst 12970 4256 112 12973 13020
subst 12969 113 17 12535 13021
mp 12966 12967 13022
intro 13023
mp 11869 1325 13024
intro 13025
gen 13026
mp 116 1325 13027
intro 13028
dne 13029
mp 6579 1325 13030
intro 13031
gen 13032
mp 116 1325 13033
intro 13034
dne 13035
intro 13036
intro 13037
gen 13038
gen 13039
gen 13040
mp 126 12965 13041
intro 13042
= 3190 1
spec 106 0 1325
= 9719 1
subst 13046 5 1 1325 9723
mp 13044 13045 13047
intro 13048
intro 13049
gen 13050
gen 13051
mp 111 13043 13052
intro 13053
= 9744 193
spec 100 51 1325
= 1 6
subst 13057 193 216 9762 12270
subst 9748 216 193 13058 9746
mp 13055 13056 13059
intro 13060
gen 13061
mp 103 13054 13062
intro 13063
spec 95 1 1325
spec 3 1 1325
mp 3 13065 13066
intro 13067
gen 13068
mp 98 13064 13069
intro 13070
= 3178 1
spec 90 0 1325
mp 13072 13073 9752
intro 13074
gen 13075
mp 93 13071 13076
intro 13077
* 69 193
* 5 193
* 17 13080
= 13079 13081
imp 84 13082
all 13083
* 59 0
* 1 0
* 5 13086
= 13085 13087
ind 84
* 69 0
= 13090 1
* 5 0
* 17 0
= 13093 70
= 1 13092
mul0 1
law 13096
refl 13086
law 13098
subst 13095 13086 0 13097 13099
refl 13092
law 13101
subst 13094 0 13086 13100 13102
= 1 13093
mul0 5
law 13105
subst 13104 13092 0 13106 13102
subst 11277 13092 13087 13103 13107
mul0 59
law 13109
subst 13091 0 13087 13108 13110
mp 13088 13089 13111
* 348 6
= 13113 1
+ 82 69
* 348 5
+ 13116 348
= 13117 1
+ 83 69
+ 10436 348
= 13120 1
+ 59 5
* 17 13122
+ 69 17
* 112 13124
= 13125 238
* 17 6
= 1 13127
mulS 5 1
law 13129
refl 13080
law 13131
subst 13128 13080 13122 13130 13132
refl 13123
law 13134
subst 13126 13122 13080 13133 13135
= 1 13125
+ 69 1
* 112 13138
+ 10436 238
= 13139 13140
spec 7973 59 7974
spec 13141 5 13142
subst 13137 13123 13119 13143 13135
subst 13121 13123 13081 13136 13144
= 13117 9503
refl 13115
law 13147
subst 13146 82 83 1325 13148
subst 13118 13119 13081 13145 13149
mulS 69 1
law 13151
subst 13114 13115 13081 13150 13152
intro 13153
gen 13154
mp 13084 13112 13155
gen 13156
gen 13157
mp 87 13078 13158
intro 13159
* 3841 5
= 13161 1
* 1 18
* 5 3841
= 13164 1
+ 9106 64
+ 7745 7769
= 13167 1
+ 70 64
+ 148 7769
+ 148 1
= 13170 13171
spec 66 1 1325
spec 65 5 13173
refl 13169
law 13175
subst 13172 64 59 13174 13176
+ 1 7769
= 13167 13178
spec 65 17 13173
refl 13166
law 13181
subst 13179 9106 70 13180 13182
subst 13168 13169 77 13177 13183
* 5 113
+ 7745 59
= 13185 13186
spec 73 17 7158
spec 13187 5 13188
subst 13165 13166 77 13184 13189
* 3841 1
* 1 3841
= 13191 13192
spec 66 18 1325
spec 13193 1 13194
subst 13162 13163 77 13190 13195
gen 13196
gen 13197
gen 13198
mp 81 13160 13199
intro 13200
* 17 12293
* 17 193
+ 69 13203
= 13202 13204
imp 72 13205
all 13206
* 5 3178
+ 59 13092
= 13208 13209
ind 72
* 17 3190
= 13212 1
= 69 1
+ 59 0
+ 69 0
= 13216 13138
refl 13215
law 13218
subst 13217 0 13092 13107 13219
= 1 13216
add0 59
law 13222
subst 13221 13215 59 13223 13219
subst 13214 13215 13209 13220 13224
= 13212 70
refl 13208
law 13227
subst 13226 3178 1 9752 13228
subst 13213 59 13209 13225 13229
mp 13210 13211 13230
* 112 12307
= 13232 1
* 17 9
* 112 765
= 13235 1
+ 68 17
* 112 18
+ 13238 112
= 13239 1
+ 71 17
+ 348 148
+ 13242 112
= 13243 1
+ 70 17
+ 69 13245
+ 148 112
+ 348 13247
+ 348 1
= 13248 13249
* 112 6
= 1 13251
mulS 17 1
law 13253
refl 13203
law 13255
subst 13252 13203 13245 13254 13256
refl 13246
law 13258
subst 13250 13245 13203 13257 13259
+ 13242 1
+ 348 13171
= 13261 13262
+ 7740 5
+ 13264 1
+ 7740 8
= 13265 13266
all 13267
spec 23 69 1325
spec 13268 70 13269
spec 13263 17 13270
subst 13244 13246 13204 13260 13271
= 13239 1165
refl 13237
law 13274
subst 13273 68 71 1325 13275
subst 13240 13241 13204 13272 13276
mulS 17 8
law 13278
subst 13236 13237 13204 13277 13279
= 13232 238
addS 5 1
law 13282
refl 13202
law 13284
subst 13281 12293 9 13283 13285
subst 13233 13234 13204 13280 13286
intro 13287
gen 13288
mp 13207 13231 13289
gen 13290
gen 13291
mp 75 13201 13292
intro 13293
= 13080 11302
imp 65 13295
all 13296
= 13086 48
ind 65
= 13092 1
* 0 5
= 1 13301
spec 49 1 1325
refl 48
law 13304
subst 13302 48 0 13303 13305
subst 13300 0 48 13306 13097
mp 13298 13299 13307
= 13127 1
= 13124 1
+ 64 5
* 6 17
= 1 13312
spec 62 1 1325
spec 61 5 13314
refl 11302
law 13316
subst 13313 11302 13311 13315 13317
= 13124 42
refl 13122
law 13320
subst 13319 59 64 1325 13321
subst 13310 13311 11302 13318 13322
subst 13309 13122 11302 13323 13130
intro 13324
gen 13325
mp 13297 13308 13326
gen 13327
mp 67 13294 13328
intro 13329
* 6 193
+ 13080 193
= 13331 13332
imp 61 13333
all 13334
+ 13086 0
= 11425 13336
ind 61
= 11429 1
+ 13092 0
= 1 13340
add0 13086
law 13342
refl 13336
law 13344
subst 13341 13336 13086 13343 13345
subst 11277 13086 13336 13346 13100
subst 13339 0 13336 13347 11433
mp 13337 13338 13348
* 168 6
= 13350 1
+ 9971 168
= 13352 1
+ 60 6
+ 69 5
+ 13355 168
= 13356 1
+ 60 5
s 13358
+ 13355 17
s 13360
= 13361 1
+ 13122 1
s 13363
+ 13124 5
s 13365
= 13366 1
+ 13122 193
+ 13124 6
= 13369 12295
refl 13368
law 13371
subst 13370 13122 13080 13133 13372
= 1 13369
addS 13122 1
law 13375
subst 13374 13368 13364 13376 13372
subst 13367 13368 13332 13373 13377
= 13361 193
+ 13355 1
+ 13138 5
= 13380 13381
+ 445 1
+ 13249 5
= 13383 13384
all 13385
spec 29 59 1325
spec 13386 1 13387
spec 13382 5 13388
refl 13359
law 13390
subst 13379 13358 13363 13389 13391
subst 13362 13364 13332 13378 13392
addS 60 5
law 13394
subst 13357 13359 13332 13393 13395
= 13352 12299
subst 13397 58 60 1325 11554
subst 13353 13354 13332 13396 13398
mulS 6 1
law 13400
subst 13351 11552 13332 13399 13401
intro 13402
gen 13403
mp 13335 13349 13404
gen 13405
mp 63 13330 13406
intro 13407
* 51 193
= 13409 193
imp 56 13410
all 13411
* 51 0
= 13413 0
ind 56
mul0 51
law 13416
mp 13414 13415 13417
* 51 6
= 13419 1
+ 55 51
+ 7578 51
= 13422 1
+ 55 0
s 13424
+ 7578 0
s 13426
= 13427 1
s 55
s 7578
= 13430 193
refl 13429
law 13432
subst 13431 55 1 1325 13433
= 13427 193
add0 55
law 13436
refl 13425
law 13438
subst 13435 13424 55 13437 13439
subst 13428 13429 193 13434 13440
addS 55 0
law 13442
subst 13423 13425 193 13441 13443
mulS 51 1
law 13445
subst 13420 13421 193 13444 13446
intro 13447
gen 13448
mp 13412 13418 13449
mp 57 13408 13450
intro 13451
= 7104 1
+ 13086 1
+ 13092 5
= 13455 1
= 13455 13
refl 13454
law 13458
subst 13457 13086 0 13097 13459
subst 13456 2 1 13066 13460
mulS 1 0
law 13462
subst 13453 13454 1 13461 13463
gen 13464
mp 54 13452 13465
intro 13466
* 0 193
= 13468 0
imp 49 13469
all 13470
* 0 0
= 13472 0
ind 49
mul0 0
law 13475
mp 13473 13474 13476
* 0 6
= 13478 1
+ 48 0
+ 13301 0
= 13481 1
add0 48
law 13483
subst 13482 48 0 1325 13484
mulS 0 1
law 13486
subst 13479 13480 0 13485 13487
intro 13488
gen 13489
mp 13471 13477 13490
mp 50 13467 13491
intro 13492
= 113 25
imp 13494 1919
= 128 8
= 127 5
imp 13496 13497
all 13498
spec 40 17 1325
spec 13499 5 13500
spec 13495 1 13501
= 135 1
= 1206 1
spec 14 5 9745
subst 13504 13 8 13505 1325
subst 13503 42 8 13506 12386
mp 36 13502 13507
intro 13508
gen 13509
gen 13510
gen 13511
mp 47 13493 13512
intro 13513
+ 17 193
= 13515 12293
imp 13516 37
imp 38 13517
all 13518
= 3190 3178
imp 13520 104
ind 38
subst 13046 3178 1 9752 1325
subst 1625 3190 1 13523 12312
intro 13524
mp 13521 13522 13525
= 12350 9
inj 25 8
law 13528
+ 112 6
= 13530 1
subst 13531 12293 9 13283 1325
= 1 13530
addS 17 1
law 13534
refl 13515
law 13536
subst 13533 13515 12350 13535 13537
subst 12352 13515 9 13532 13538
mp 13527 13529 13539
mp 36 1325 13540
intro 13541
intro 13542
gen 13543
mp 13519 13526 13544
gen 13545
gen 13546
mp 41 13514 13547
intro 13548
+ 112 18
= 13550 1
+ 3841 5
= 13552 1
+ 1047 1
+ 17 112
+ 13555 1
= 13556 7815
spec 7012 17 7013
spec 13557 1 13558
= 13552 13
spec 4851 5 4852
refl 19
law 13562
subst 13560 18 1047 13561 13563
subst 13553 13554 31 13559 13564
= 1 13552
+ 3841 1
= 13567 7814
spec 7839 5 7840
spec 13568 1 13569
subst 13566 19 20 13570 13563
subst 13551 19 31 13565 13571
gen 13572
gen 13573
gen 13574
mp 35 13549 13575
intro 13576
+ 17 13
+ 135 17
= 1 13579
spec 7839 1 7840
spec 7011 5 13581
refl 26
law 13583
subst 13580 26 13578 13582 13584
= 13550 113
refl 20
law 13587
subst 13586 8 13 7320 13588
subst 13551 13578 26 13585 13589
subst 13553 20 26 13590 13570
gen 13591
gen 13592
gen 13593
mp 30 13577 13594
intro 13595
+ 18 193
+ 17 12293
= 13597 13598
imp 21 13599
all 13600
+ 8 0
+ 5 3178
= 13602 13603
ind 21
+ 18 0
= 13606 1
= 18 25
= 1 3190
refl 3178
law 13610
subst 13609 3178 1 9752 13611
refl 8
law 13613
subst 13608 1 3178 13612 13614
add0 8
law 13616
subst 13607 8 13603 13615 13617
mp 13604 13605 13618
+ 3841 6
= 13620 1
s 19
s 13552
= 13623 1
s 20
s 13550
= 13626 1
+ 17 9
+ 112 765
= 13629 113
= 1 12307
subst 13631 12293 9 13283 12323
refl 13628
law 13633
subst 13630 9 12293 13632 13634
= 1 13629
addS 17 8
law 13637
subst 13636 13628 13625 13638 13634
subst 13627 13628 13598 13635 13639
= 13623 193
refl 13622
law 13642
subst 13641 19 20 1325 13643
subst 13624 13625 13598 13640 13644
addS 18 1
law 13646
subst 13621 13622 13598 13645 13647
intro 13648
gen 13649
mp 13601 13619 13650
gen 13651
gen 13652
mp 24 13596 13653
intro 13654
= 12293 9689
imp 14 13656
all 13657
= 3178 2
ind 14
+ 0 5
= 1 13661
refl 2
law 13663
subst 13662 2 1 13066 13664
subst 13044 1 2 13665 9752
mp 13659 13660 13666
= 765 1
s 13
= 1 9692
spec 11 1 1325
spec 10 5 13671
subst 13670 9689 13669 13672 9764
= 765 193
refl 9
law 13675
subst 13674 8 13 1325 13676
subst 13668 13669 9689 13673 13677
subst 12308 9 9689 13678 13283
intro 13679
gen 13680
mp 13658 13667 13681
gen 13682
mp 16 13655 13683
intro 13684
+ 6 193
s 12293
= 13686 13687
imp 10 13688
all 13689
+ 193 0
= 13691 9749
ind 10
+ 6 0
= 13694 1
subst 12245 1 3178 13612 12270
add0 193
law 13697
subst 13695 193 9749 13696 13698
mp 13692 13693 13699
+ 168 6
= 13701 1
s 7
s 9695
= 13704 1
s 9
s 765
= 13707 193
refl 13706
law 13709
subst 13708 9 12293 13632 13710
= 13704 193
refl 13703
law 13713
subst 13712 7 9 1325 13714
subst 13705 13706 13687 13711 13715
addS 6 1
law 13717
subst 13702 13703 13687 13716 13718
intro 13719
gen 13720
mp 13690 13700 13721
gen 13722
mp 12 13685 13723
intro 13724
+ 0 193
= 13726 193
imp 3 13727
all 13728
+ 0 0
= 13730 0
ind 3
mp 13731 13732 3186
+ 0 6
= 13734 1
s 2
s 13661
= 13737 193
refl 13736
law 13739
subst 13738 2 1 1325 13740
addS 0 1
law 13742
subst 13735 13736 193 13741 13743
intro 13744
gen 13745
mp 13729 13733 13746
mp 4 13725 13747"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n9) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + (n11 + n12))) → False)) → False) → False)) → False)))))))) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((Nat.succ n10) = n9) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False)))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n10) * n3))) + 0)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n9) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + (n11 + n12))) → False)) → False) → False)) → False)))))))) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((Nat.succ n10) = n9) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False)))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n10) * n7))) + 0)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n9) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → (n11 = n12))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)) → False)) → False) → False)) → False) → (n11 = n12))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n8 + n10) = n9)) → (((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n9)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + (n11 + n12)))))))))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((Nat.succ n10) = n9) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11))))))))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n10) * n3))) + 0))))))))) → (((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n9)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + (n11 + n12)))))))))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((Nat.succ n10) = n9) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n10) * n7))) + n11))))))))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n10) * n7))) + 0))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n9)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (n11 = n12))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n12)))) → (n11 = n12)))))))))))))))))))))) :=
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
