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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 4 39
imp 108 9
all 109
imp 110 9
= 24 49
imp 112 9
all 113
imp 114 9
v n8
* 5 116
s 117
+ 118 3
= 119 55
imp 120 9
all 121
imp 122 9
+ 60 117
= 39 124
imp 125 9
all 126
imp 127 9
imp 128 9
imp 123 129
imp 130 9
imp 48 131
imp 115 132
all 133
all 134
+ 75 3
v n5
s 137
* 138 5
s 139
= 136 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 39
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
imp 153 9
imp 135 154
imp 155 9
imp 156 9
imp 22 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
all 163
imp 164 9
= 74 140
imp 166 9
all 167
imp 168 9
+ 145 32
= 13 170
imp 171 9
all 172
imp 173 9
imp 174 9
imp 169 175
imp 176 9
imp 177 9
imp 135 178
imp 179 9
imp 180 9
imp 22 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
= 5 3
imp 189 190
imp 165 191
imp 111 192
all 193
all 194
all 195
all 196
imp 197 9
imp 107 198
imp 199 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
= 217 127
imp 1057 89
all 1058
imp 1059 89
imp 1060 1052
all 1061
all 1062
all 1063
all 1064
hyp
mp 893 1066 1066
mp 1065 1067 1066
intro 1068
intro 1069
= 169 747
imp 1071 89
all 1072
imp 1073 89
* 5 780
s 1075
+ 1076 1
= 1077 258
imp 1078 89
all 1079
imp 1080 89
+ 263 1075
= 127 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 251 1089
imp 1074 1090
all 1091
all 1092
+ 620 1
* 846 5
s 1095
= 1094 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 252
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1109 89
imp 1093 1110
imp 1111 89
imp 1112 89
imp 232 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
= 722 1096
imp 1122 89
all 1123
imp 1124 89
+ 1101 112
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1125 1131
imp 1132 89
imp 1133 89
imp 1093 1134
imp 1135 89
imp 1136 89
imp 232 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 17 1
imp 1145 1146
imp 1121 1147
= 169 780
imp 1149 89
all 1150
imp 1151 89
v n10
* 5 1153
s 1154
+ 1155 1
= 1156 258
imp 1157 89
all 1158
imp 1159 89
+ 263 1154
= 127 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1160 1166
imp 1167 89
imp 251 1168
imp 1152 1169
all 1170
all 1171
s 576
* 1173 5
s 1174
= 619 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1172 1189
imp 1190 89
imp 1191 89
imp 232 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
= 722 1175
imp 1201 89
all 1202
imp 1203 89
+ 1180 112
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 1212 89
imp 1172 1213
imp 1214 89
imp 1215 89
imp 232 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 104
imp 1200 1225
all 1226
v n11
* 5 1228
s 1229
+ 1230 1
= 1231 258
imp 1232 89
all 1233
imp 1234 89
+ 263 1229
= 127 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 251 1243
imp 968 1244
all 1245
all 1246
imp 1247 1039
imp 1248 89
imp 1249 89
imp 232 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1247 1003
imp 1259 89
imp 1260 89
imp 232 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 104
imp 1258 1270
all 1271
all 1272
spec 1055 112 1066
spec 1273 17 1274
spec 1227 5 1275
spec 1148 1 1276
mp 1050 1277 1066
mp 1014 1278 1066
intro 1279
intro 1280
intro 1281
gen 1282
gen 1283
gen 1284
gen 1285
mp 1065 1070 1286
intro 1287
= 169 1173
imp 1289 89
all 1290
imp 1291 89
imp 1292 984
all 1293
all 1294
s 620
* 1296 5
s 1297
= 619 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 232 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 722 1298
imp 1324 89
all 1325
imp 1326 89
+ 1303 112
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1295 1336
imp 1337 89
imp 1338 89
imp 232 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 104
imp 1323 1348
all 1349
all 1350
imp 1054 1351
all 1352
imp 236 830
all 1354
all 1355
= 619 219
imp 1357 89
all 1358
imp 1359 89
+ 224 127
= 17 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1360 1366
imp 1367 89
imp 1368 89
imp 1356 1369
imp 1370 89
imp 1371 89
imp 232 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1356 925
imp 1381 89
imp 1382 89
imp 232 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 104
imp 1380 1392
all 1393
all 1394
ind 1054
= 1 5
imp 236 984
all 1398
all 1399
imp 1400 925
imp 1401 89
imp 1402 89
imp 232 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 937
spec 939 17 1066
spec 1412 1 1413
mp 1391 1414 1066
refl 1
law 1416
subst 1397 1 51 1415 1417
spec 1412 5 1413
mp 1380 1419 1066
subst 1146 51 1 1418 1420
intro 1421
intro 1422
gen 1423
gen 1424
mp 1395 1396 1425
* 1 127
= 17 1427
imp 1428 89
imp 1145 1429
imp 1430 89
imp 1431 89
all 1432
s 747
= 169 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 1090
all 1439
all 1440
s 846
* 1442 5
s 1443
= 722 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 112
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1441 1458
imp 1459 89
imp 1460 89
imp 232 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
* 1 252
= 5 1470
imp 1471 89
imp 1224 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1469 1477
imp 850 1169
all 1479
all 1480
imp 1481 953
imp 1482 89
imp 1483 89
imp 232 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
* 1 569
= 5 1493
imp 1494 89
imp 1269 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1492 1500
all 1501
spec 1025 112 1066
spec 1502 17 1503
spec 1478 5 1504
mp 1323 1505 1066
= 17 1470
imp 1507 89
imp 1224 1508
imp 1509 89
imp 1510 89
all 1511
= 619 1444
imp 1513 89
all 1514
imp 1515 89
+ 1449 127
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 1524 89
imp 1441 1525
imp 1526 89
imp 1527 89
imp 232 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
s 780
= 169 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 1169
all 1542
all 1543
s 1173
* 1545 5
s 1546
= 722 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 112
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1544 1561
imp 1562 89
imp 1563 89
imp 232 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
= 169 1153
imp 1573 89
all 1574
imp 1575 89
imp 1576 1244
all 1577
all 1578
* 1434 5
s 1580
= 722 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 112
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1579 1595
imp 1596 89
imp 1597 89
imp 232 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 1495
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1572 1611
imp 850 1244
all 1613
all 1614
imp 1615 953
imp 1616 89
imp 1617 89
imp 232 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
v n12
* 5 1627
s 1628
+ 1629 1
= 1630 258
imp 1631 89
all 1632
imp 1633 89
+ 263 1628
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 251 1642
imp 968 1643
all 1644
all 1645
imp 1646 1003
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
* 1 576
= 5 1658
imp 1659 89
imp 1657 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1626 1665
all 1666
spec 1025 127 1066
spec 1667 112 1668
spec 1612 5 1669
mp 1536 1670 1066
= 112 17
= 127 1
* 17 569
= 1674 1
= 1 112
mp 1507 1066 1066
intro 1677
intro 1678
mp 1509 1066 1679
intro 1680
dne 1681
refl 17
law 1683
subst 1676 17 1470 1682 1684
= 1674 1493
= 1094 1581
imp 1687 89
all 1688
imp 1689 89
+ 1586 252
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1579 1699
imp 1700 89
imp 1701 89
imp 232 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1606 1146
imp 1710 1711
= 169 1228
imp 1713 89
all 1714
imp 1715 89
imp 1716 1643
all 1717
all 1718
* 1537 5
s 1720
= 619 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 127
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
imp 1734 89
imp 1719 1735
imp 1736 89
imp 1737 89
imp 232 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 722 1721
imp 1747 89
all 1748
imp 1749 89
+ 1726 112
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 1758 89
imp 1719 1759
imp 1760 89
imp 1761 89
imp 232 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 104
imp 1746 1771
all 1772
spec 1773 5 1066
spec 1712 1 1774
= 112 253
imp 1776 89
imp 1200 1777
mp 1200 1066 1066
intro 1779
intro 1780
mp 1778 1066 1781
intro 1782
dne 1783
mp 1200 1775 1784
mp 1224 1066 1066
intro 1786
intro 1787
mp 1509 1066 1788
intro 1789
dne 1790
mp 1224 1785 1791
refl 253
law 1793
subst 1686 5 1 1792 1794
subst 1675 1470 17 1685 1795
mp 1776 1066 1066
intro 1797
intro 1798
mp 1778 1066 1799
intro 1800
dne 1801
subst 1673 253 17 1796 1802
mp 1672 1066 1803
intro 1804
gen 1805
mp 1512 1671 1806
intro 1807
dne 1808
mp 37 1066 1809
intro 1810
gen 1811
mp 1433 1506 1812
intro 1813
dne 1814
intro 1815
intro 1816
gen 1817
gen 1818
intro 1819
gen 1820
mp 1353 1426 1821
gen 1822
mp 1056 1288 1823
intro 1824
imp 1433 89
= 112 1470
imp 1827 89
imp 1224 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
* 620 17
s 1834
= 7 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 5
= 112 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 89
all 1849
= 252 244
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 242 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
all 1860
spec 393 5 1066
spec 1861 1 1862
spec 391 112 1863
= 127 1493
imp 1865 89
imp 1606 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
spec 1869 1 1066
= 127 225
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 223 1877
imp 1878 89
= 569 244
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 242 1884
imp 1885 89
= 569 1082
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1081 1891
imp 1892 89
imp 1886 1893
imp 1074 1894
all 1895
all 1896
= 169 1096
imp 1898 89
all 1899
imp 1900 89
+ 1101 17
= 127 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
imp 1909 89
imp 1897 1910
imp 1911 89
imp 1912 89
imp 1879 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
spec 1222 17 1066
* 51 17
s 1920
= 217 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 51
= 112 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
* 256 127
s 1935
= 971 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 969
= 252 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 804 1949
imp 968 1950
all 1951
all 1952
imp 1953 1849
imp 1954 89
imp 1955 89
imp 1934 1956
imp 1957 89
spec 1916 5 1066
mp 1934 1066 1066
= 722 1434
imp 1961 89
all 1962
imp 1963 89
= 7 441
imp 1965 89
all 1966
imp 1967 89
* 1 441
+ 1969 5
= 569 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
s 356
* 1978 252
s 1979
= 1077 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 1075
= 569 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1977 1993
imp 1964 1994
* 256 569
s 1996
= 1156 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 1154
= 576 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 585 2010
imp 1541 2011
all 2012
spec 2013 5 1066
spec 1995 1 2014
+ 576 1
= 2016 1173
imp 2017 89
all 2018
imp 2019 89
= 722 747
imp 2021 89
all 2022
imp 2023 89
+ 747 1
= 2025 5
imp 2026 89
all 2027
imp 2028 89
= 722 5
imp 2030 89
all 2031
imp 2032 89
imp 2029 2033
imp 2024 2034
= 619 17
imp 2036 89
all 2037
imp 2038 89
= 619 5
imp 2040 89
all 2041
imp 2042 89
imp 108 2043
imp 2039 2044
all 2045
spec 125 6 1066
spec 2046 569 2047
spec 2035 846 2048
mp 968 2049 1066
spec 102 569 1066
mp 2020 2050 2051
mp 1292 2015 2052
mp 804 2053 1066
intro 2054
intro 2055
gen 2056
gen 2057
mp 1953 1066 2058
mp 1848 2059 1066
intro 2060
mp 1955 1960 2061
intro 2062
mp 1958 1959 2063
intro 2064
mp 1918 1919 2065
intro 2066
mp 1224 1066 2067
* 1296 17
s 2069
= 896 2070
imp 2071 89
all 2072
imp 2073 89
* 1 2070
+ 2075 894
= 112 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
= 619 2070
imp 2084 89
all 2085
imp 2086 89
+ 2075 127
= 112 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
* 1442 112
s 2096
= 1094 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 252
= 127 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
= 7 2097
imp 2111 89
all 2112
imp 2113 89
+ 2102 5
= 127 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 1673
imp 2110 2123
* 1545 127
s 2125
= 169 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 17
= 252 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
= 7 2126
imp 2140 89
all 2141
imp 2142 89
+ 2131 5
= 252 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2143 2149
imp 2150 89
imp 2151 104
imp 2139 2152
all 2153
= 169 441
imp 2155 89
all 2156
imp 2157 89
+ 1969 17
= 569 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 1977 104
imp 2166 2167
all 2168
all 2169
= 576 519
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 517 2175
imp 2176 89
= 576 674
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 673 2182
imp 2183 89
imp 2184 104
imp 2177 2185
all 2186
all 2187
all 2188
spec 687 17 1066
spec 2189 5 2190
spec 2170 618 2191
spec 2154 112 2192
spec 2124 1470 2193
mp 2095 2194 1066
= 1094 620
imp 2196 89
all 2197
imp 2198 89
+ 846 1
= 2200 846
imp 2201 89
all 2202
imp 2203 89
* 846 112
s 2205
= 7 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 5
= 127 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
= 817 2097
imp 2220 89
all 2221
imp 2222 89
+ 2102 815
= 127 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2223 2229
imp 2230 89
imp 2219 2231
imp 2204 2232
imp 1292 1950
all 2234
spec 2235 127 1066
spec 2233 1 2236
spec 92 618 1066
mp 2199 2237 2238
mp 1848 2239 1066
mp 2083 2195 2240
mp 1827 2068 2241
intro 2242
mp 1830 1872 2243
intro 2244
mp 1871 1066 2245
intro 2246
gen 2247
mp 1850 1864 2248
intro 2249
dne 2250
intro 2251
mp 952 1066 1066
intro 2253
intro 2254
mp 954 1066 2255
intro 2256
dne 2257
mp 952 2252 2258
intro 2259
mp 853 1066 1066
intro 2261
intro 2262
mp 954 1066 2263
intro 2264
dne 2265
mp 853 2260 2266
intro 2267
mp 955 1066 1066
intro 2269
intro 2270
mp 957 1066 2271
intro 2272
dne 2273
mp 955 2268 2274
intro 2275
mp 232 1066 1066
intro 2277
intro 2278
mp 957 1066 2279
intro 2280
dne 2281
mp 232 2276 2282
intro 2283
mp 958 2284 1066
mp 1833 1066 2285
intro 2286
gen 2287
mp 960 1066 2288
intro 2289
dne 2290
mp 1826 1066 2291
intro 2292
gen 2293
mp 963 1066 2294
intro 2295
dne 2296
intro 2297
gen 2298
gen 2299
gen 2300
mp 1026 1825 2301
intro 2302
= 5 51
= 17 51
= 619 1921
imp 2306 89
all 2307
imp 2308 89
+ 1926 127
= 112 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
= 7 1921
imp 2318 89
all 2319
imp 2320 89
+ 1926 5
= 112 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
= 112 1
imp 2329 2330
imp 2317 2331
* 51 112
s 2333
= 169 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 17
= 127 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
= 7 2334
imp 2348 89
all 2349
imp 2350 89
+ 2339 5
= 127 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 104
imp 2347 2360
all 2361
= 569 519
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 517 2367
imp 2368 89
= 569 674
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 673 2374
imp 2375 89
imp 2376 104
imp 2369 2377
all 2378
all 2379
all 2380
spec 687 5 1066
spec 2381 1 2382
spec 685 0 2383
spec 2362 17 2384
spec 2332 51 2385
mp 924 2386 1066
mp 232 2387 1066
intro 2388
mp 924 1066 1066
intro 2390
intro 2391
mp 926 1066 2392
intro 2393
dne 2394
mp 924 2389 2395
intro 2396
mp 912 1066 1066
intro 2398
intro 2399
mp 926 1066 2400
intro 2401
dne 2402
mp 912 2397 2403
intro 2404
mp 927 1066 1066
intro 2406
intro 2407
mp 929 1066 2408
intro 2409
dne 2410
mp 927 2405 2411
intro 2412
mp 929 1066 2279
intro 2414
dne 2415
mp 232 2413 2416
intro 2417
mp 930 2418 1066
mp 2305 1066 2419
intro 2420
gen 2421
mp 932 1066 2422
intro 2423
dne 2424
mp 2304 1066 2425
intro 2426
gen 2427
mp 935 1066 2428
intro 2429
dne 2430
intro 2431
gen 2432
gen 2433
mp 940 2303 2434
intro 2435
imp 964 89
all 2437
imp 2438 89
imp 891 2439
all 2440
imp 936 89
all 2442
imp 2443 89
ind 891
spec 2442 51 1066
spec 287 1 1066
mp 287 2446 2447
intro 2448
mp 2444 2445 2449
imp 1347 89
all 2451
imp 2452 89
* 1 17
spec 2451 2454 1066
* 112 569
s 2456
+ 2457 1
= 2458 1298
imp 2459 89
all 2460
imp 2461 89
+ 1303 2456
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 1295 2471
imp 2472 89
imp 2473 89
imp 232 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 1014 2482
imp 740 1090
all 2484
all 2485
imp 2486 834
imp 2487 89
imp 2488 89
imp 232 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 850 1090
all 2498
all 2499
* 112 576
s 2501
+ 2502 1
= 2503 859
imp 2504 89
all 2505
imp 2506 89
+ 864 2501
= 17 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 89
imp 2500 2516
imp 2517 89
imp 2518 89
imp 232 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2497 2527
all 2528
spec 887 17 1066
spec 2529 5 2530
spec 2483 1 2531
mp 845 2532 1066
mp 884 2455 2533
intro 2534
mp 2453 1066 2535
intro 2536
gen 2537
mp 890 1066 2538
intro 2539
dne 2540
intro 2541
gen 2542
mp 2441 2450 2543
gen 2544
mp 893 2436 2545
intro 2546
* 127 569
s 2548
+ 2549 1
= 2550 1298
imp 2551 89
all 2552
imp 2553 89
+ 1303 2548
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 1295 2563
imp 2564 89
imp 2565 89
imp 232 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
* 252 576
s 2575
+ 2576 1
= 2577 1444
imp 2578 89
all 2579
imp 2580 89
+ 1449 2575
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 1441 2590
imp 2591 89
imp 2592 89
imp 232 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 7 438
imp 2602 89
all 2603
imp 2604 89
* 1 438
+ 2606 5
= 569 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
imp 2614 251
imp 1438 2615
all 2616
all 2617
imp 2618 89
imp 2589 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 585 251
imp 1541 2627
all 2628
all 2629
imp 2630 89
imp 1560 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
* 17 127
= 780 749
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 746 2645
imp 2646 89
imp 2647 251
imp 740 2648
all 2649
all 2650
imp 2651 89
imp 736 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
all 2660
all 2661
spec 772 5 1066
spec 2662 1 2663
spec 770 356 2664
spec 2639 2640 2665
* 569 747
s 2667
+ 2668 1
= 2669 1547
imp 2670 89
all 2671
imp 2672 89
+ 1552 2667
= 17 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2673 2679
imp 2680 89
imp 2681 89
imp 1544 2682
imp 2683 89
imp 2684 89
imp 232 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
s 1153
= 169 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 1244
all 2699
all 2700
* 576 780
s 2702
+ 2703 1
s 1434
* 2705 5
s 2706
= 2704 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 2702
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
imp 2720 89
imp 2701 2721
imp 2722 89
imp 2723 89
imp 232 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
= 112 225
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 223 2737
imp 2738 89
= 252 1161
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 1160 2744
imp 2745 89
imp 1857 2746
imp 1541 2747
all 2748
all 2749
= 112 2674
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2673 2755
imp 2756 89
imp 2757 89
imp 2750 2758
imp 2759 89
imp 2760 89
imp 2739 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
spec 2730 5 1066
spec 2764 1 1066
= 217 2334
imp 2769 89
all 2770
imp 2771 89
+ 2339 51
= 127 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
= 289 846
imp 2781 89
all 2782
imp 2783 89
= 289 1173
imp 2785 89
all 2786
imp 2787 89
* 51 127
s 2789
= 7 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 5
= 252 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 2329
imp 2788 2804
spec 2617 0 1066
spec 2805 51 2806
spec 293 252 1066
mp 2784 2807 2808
mp 2780 2809 1066
mp 232 1066 2810
= 5 576
imp 2812 89
* 256 252
s 2814
= 1077 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 1075
= 569 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
+ 256 1
= 2829 1434
imp 2830 89
all 2831
imp 2832 89
+ 1978 1
= 2834 1537
imp 2835 89
all 2836
imp 2837 89
* 1978 569
s 2839
= 7 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 5
= 576 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
* 1978 127
s 2854
= 7 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 5
= 252 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
imp 2853 2868
imp 2838 2869
* 1 747
imp 756 2614
imp 2698 2872
all 2873
spec 2874 6 1066
spec 2870 2871 2875
= 2834 6
imp 2877 89
all 2878
imp 2879 89
imp 2033 2880
spec 175 6 1066
spec 2881 576 2882
mp 1074 2883 1066
mp 2833 2876 2884
= 722 780
imp 2886 89
all 2887
imp 2888 89
* 356 569
s 2890
= 7 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 5
= 576 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
= 1156 2840
imp 2905 89
all 2906
imp 2907 89
+ 2845 1154
= 576 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 2904 2916
imp 2889 2917
* 256 576
s 2919
= 1231 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 1229
= 747 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 756 2933
imp 1576 2934
all 2935
spec 2936 5 1066
spec 2918 1 2937
mp 1074 2938 1066
all 2874
s 1228
= 169 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 790
all 2946
all 2947
= 722 1537
imp 2949 89
all 2950
imp 2951 89
imp 681 2904
imp 2952 2953
imp 2948 2954
s 1627
= 169 2956
imp 2957 89
all 2958
imp 2959 89
* 168 780
s 2961
= 7 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 5
= 1153 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 756
imp 2960 2976
all 2977
all 2978
imp 2614 756
imp 2698 2980
imp 2979 2981
all 2982
* 168 1153
s 2984
= 7 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 5
= 1228 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 789
imp 568 2999
all 3000
all 3001
imp 585 789
imp 797 3003
imp 3002 3004
all 3005
all 3006
* 168 1228
s 3008
= 7 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 5
= 1627 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
= 1153 578
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 575 3027
imp 3028 89
imp 3022 3029
imp 568 3030
all 3031
all 3032
= 747 700
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 698 3038
imp 3039 89
imp 3040 2975
imp 797 3041
imp 3033 3042
all 3043
all 3044
all 3045
* 168 1627
s 3047
= 7 3048
imp 3049 89
all 3050
imp 3051 89
v n13
* 1 3048
+ 3054 5
= 3053 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3052 3060
imp 3061 89
imp 3062 585
imp 568 3063
all 3064
all 3065
imp 804 2998
imp 797 3067
imp 3066 3068
all 3069
all 3070
all 3071
all 3072
v n14
= 3074 782
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 779 3079
imp 3080 89
imp 3081 585
imp 568 3082
all 3083
all 3084
= 1627 578
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 575 3090
imp 3091 89
imp 804 3092
imp 797 3093
imp 3085 3094
all 3095
all 3096
all 3097
all 3098
all 3099
spec 813 252 1066
spec 3100 127 3101
spec 3073 112 3102
spec 3046 17 3103
spec 3007 1173 3104
spec 2983 5 3105
spec 2955 1 3106
mp 2940 3107 1066
mp 1438 3108 1066
mp 251 3109 1066
mp 2614 2939 3110
mp 2828 2885 3111
intro 3112
= 25 747
imp 3114 89
all 3115
imp 3116 89
imp 1146 89
imp 3118 2033
imp 121 3119
spec 210 5 1066
spec 3120 576 3121
= 722 6
imp 3123 89
all 3124
imp 3125 89
imp 3126 121
spec 325 5 1066
spec 3127 576 3128
mp 1438 3129 1066
mp 3117 3122 3130
mp 2813 3131 1066
mp 1074 3113 3132
mp 1089 1066 3133
intro 3134
* 17 1153
s 3136
+ 3137 1
s 6
* 3139 127
s 3140
= 3138 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 3136
= 252 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
= 1 17
refl 5
law 3156
subst 3155 5 576 1066 3157
s 1537
* 3159 127
s 3160
= 1156 3161
imp 3162 89
all 3163
imp 3164 89
* 1 3161
+ 3166 1154
= 252 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3165 3172
imp 3173 89
* 1434 112
s 3175
= 7 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 5
= 127 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
+ 1173 1
= 3190 3176
imp 3191 89
all 3192
imp 3193 89
+ 3181 576
= 127 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
+ 1434 1
* 1537 127
s 3204
= 3203 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 747
= 252 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
= 7 3205
imp 3219 89
all 3220
imp 3221 89
+ 3210 5
= 252 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
= 576 1
imp 3230 3231
imp 3218 3232
* 2694 252
s 3234
= 169 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 17
= 569 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
= 7 3235
imp 3249 89
all 3250
imp 3251 89
+ 3240 5
= 569 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
imp 3260 104
imp 3248 3261
all 3262
= 169 2891
imp 3264 89
all 3265
imp 3266 89
+ 2896 17
= 576 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
imp 2904 104
imp 3275 3276
all 3277
all 3278
= 747 519
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 517 3284
imp 3285 89
= 747 674
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 673 3291
imp 3292 89
imp 3293 104
imp 3286 3294
all 3295
all 3296
all 3297
spec 687 112 1066
spec 3298 17 3299
spec 3279 576 3300
spec 3263 569 3301
spec 3233 1 3302
* 1434 252
s 3304
= 3190 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 576
= 569 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
= 3203 1434
imp 3319 89
all 3320
imp 3321 89
+ 1537 1
= 3323 1537
imp 3324 89
all 3325
imp 3326 89
* 1537 569
s 3328
= 7 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 5
= 576 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 3230
imp 3327 3343
spec 2874 576 1066
spec 3344 569 3345
spec 92 1173 1066
mp 3322 3346 3347
mp 3318 3348 1066
mp 3202 3303 3349
= 169 482
imp 3351 89
all 3352
imp 3353 89
* 1 482
+ 3355 17
= 252 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
subst 3363 5 576 1066 1066
mp 3189 3350 3364
subst 3174 569 1 3365 1066
subst 3154 576 5 3158 3366
mp 1089 1066 3367
intro 3368
mp 2813 3135 3369
intro 3370
dne 3371
intro 3372
intro 3373
gen 3374
gen 3375
mp 1441 1066 3376
mp 2589 3377 1066
intro 3378
mp 2592 2811 3379
intro 3380
mp 2595 2768 3381
intro 3382
mp 2766 2767 3383
intro 3384
intro 3385
mp 2618 1066 1066
intro 3387
intro 3388
mp 2620 1066 3389
intro 3390
dne 3391
mp 2618 3386 3392
intro 3393
mp 2589 1066 1066
intro 3395
intro 3396
mp 2620 1066 3397
intro 3398
dne 3399
mp 2589 3394 3400
intro 3401
mp 2621 3402 1066
mp 2732 1066 3403
intro 3404
gen 3405
mp 2623 1066 3406
intro 3407
dne 3408
mp 2693 1066 3409
intro 3410
gen 3411
mp 2626 2666 3412
intro 3413
dne 3414
intro 3415
mp 736 1066 1066
intro 3417
intro 3418
mp 835 1066 3419
intro 3420
dne 3421
mp 736 3416 3422
intro 3423
mp 833 1066 1066
intro 3425
intro 3426
mp 835 1066 3427
intro 3428
dne 3429
mp 833 3424 3430
intro 3431
mp 836 1066 1066
intro 3433
intro 3434
mp 838 1066 3435
intro 3436
dne 3437
mp 836 3432 3438
intro 3439
mp 838 1066 2279
intro 3441
dne 3442
mp 232 3440 3443
intro 3444
mp 839 3445 1066
mp 2601 1066 3446
intro 3447
gen 3448
mp 841 1066 3449
intro 3450
dne 3451
mp 2574 1066 3452
intro 3453
gen 3454
mp 844 1066 3455
intro 3456
dne 3457
intro 3458
gen 3459
gen 3460
gen 3461
mp 888 2547 3462
intro 3463
* 356 576
s 3465
= 7 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 5
= 747 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
imp 3479 89
all 3480
imp 789 89
all 3482
imp 3483 89
= 1153 244
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 242 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
all 3494
spec 393 569 1066
spec 3495 252 3496
spec 3484 5 3497
= 169 3466
imp 3499 89
all 3500
imp 3501 89
+ 3471 17
= 747 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
* 618 747
s 3511
= 7 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 5
= 780 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
* 618 569
s 3526
= 169 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 17
= 576 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
= 7 3527
imp 3541 89
all 3542
imp 3543 89
+ 3532 5
= 576 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 104
imp 3540 3553
* 620 576
s 3555
= 169 3556
imp 3557 89
all 3558
imp 3559 89
* 1 3556
+ 3561 17
= 747 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3560 3567
imp 3568 89
= 7 3556
imp 3570 89
all 3571
imp 3572 89
+ 3561 5
= 747 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 3581 104
imp 3569 3582
all 3583
* 356 747
s 3585
= 169 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 17
= 780 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
= 7 3586
imp 3600 89
all 3601
imp 3602 89
+ 3591 5
= 780 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 104
imp 3599 3612
all 3613
all 3614
= 1153 519
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 517 3620
imp 3621 89
= 1153 674
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 673 3627
imp 3628 89
imp 3629 104
imp 3622 3630
all 3631
all 3632
all 3633
spec 687 252 1066
spec 3634 127 3635
spec 3615 17 3636
spec 3584 1 3637
spec 3554 5 3638
= 722 127
imp 3640 89
all 3641
imp 3642 89
= 619 252
imp 3644 89
all 3645
imp 3646 89
imp 3525 3552
imp 3647 3648
imp 740 2976
all 3650
spec 3651 17 1066
spec 3649 1 3652
mp 3643 3653 1066
mp 3479 3654 1066
mp 1977 3639 3655
mp 2166 3656 1066
subst 3525 1 5 3657 1066
mp 3510 1066 3658
intro 3659
gen 3660
mp 3481 3498 3661
intro 3662
dne 3663
intro 3664
intro 3665
intro 3666
gen 3667
gen 3668
gen 3669
gen 3670
gen 3671
gen 3672
gen 3673
mp 814 3464 3674
intro 3675
imp 421 341
imp 302 3677
all 3678
+ 252 17
+ 3680 1
= 3681 5
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 89
imp 302 3689
imp 3690 89
imp 3691 89
all 3692
+ 569 112
+ 3694 1
= 3695 5
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 344 3700
imp 3701 89
imp 3702 89
imp 302 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
spec 354 113 1066
spec 3708 5 3709
imp 789 251
imp 968 3711
all 3712
all 3713
imp 3714 89
imp 1038 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 756 707
imp 740 3724
all 3725
all 3726
imp 3727 89
all 3728
+ 252 1
= 3730 5
imp 3731 89
all 3732
imp 3733 89
= 8 252
imp 3735 89
all 3736
imp 3737 89
imp 3738 341
imp 302 3739
all 3740
+ 569 1
= 3742 5
imp 3743 89
all 3744
imp 3745 89
imp 789 707
imp 968 3747
all 3748
all 3749
imp 3750 89
all 3751
imp 3752 89
imp 3746 3753
imp 3741 3754
imp 302 3755
= 2016 5
imp 3757 89
all 3758
imp 3759 89
imp 2975 707
imp 568 3761
all 3762
all 3763
imp 3764 89
all 3765
imp 3766 89
imp 3760 3767
imp 344 3768
imp 302 3769
all 3770
= 1228 578
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 575 3776
imp 3777 89
imp 3778 707
imp 568 3779
all 3780
all 3781
imp 3782 89
all 3783
imp 3784 89
imp 2029 3785
imp 344 3786
imp 302 3787
all 3788
all 3789
spec 720 127 1066
spec 3790 112 3791
spec 3771 17 3792
spec 3756 1 3793
mp 302 3794 1066
mp 3679 3795 1066
= 3730 3680
imp 3797 89
all 3798
imp 3799 89
= 3742 3694
imp 3801 89
all 3802
imp 3803 89
imp 3699 3746
imp 3804 3805
= 2016 17
imp 3807 89
all 3808
imp 3809 89
imp 108 3760
imp 3810 3811
all 3812
+ 127 5
spec 125 127 1066
spec 3813 3814 3815
spec 3806 1 3816
= 3814 3814
spec 3798 5 1066
refl 3814
law 3820
mp 3818 3819 3821
intro 3822
mp 3800 3817 3823
mp 3685 3824 1066
mp 3734 3796 3825
imp 2975 251
imp 1074 3827
all 3828
all 3829
imp 3830 89
imp 1109 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
* 620 112
s 3840
= 619 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 127
= 5 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
= 127 2607
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 2605 3859
imp 3860 89
= 112 2607
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 2605 3866
imp 3867 89
imp 3861 3868
imp 968 3869
all 3870
all 3871
imp 3872 89
imp 3854 3873
imp 3874 89
imp 3875 89
all 3876
imp 3738 473
imp 302 3878
all 3879
= 8 569
imp 3881 89
all 3882
imp 3883 89
imp 3884 554
imp 302 3885
all 3886
* 846 127
s 3888
= 169 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 17
= 5 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
= 252 578
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 575 3907
imp 3908 89
imp 3909 592
imp 1074 3910
all 3911
all 3912
imp 3913 89
imp 3902 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 337 3919
imp 3887 3920
imp 550 3921
imp 337 425
imp 302 3923
all 3924
= 5 2159
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 2158 3930
imp 3931 89
= 569 749
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 746 3937
imp 3938 89
= 112 749
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 746 3944
imp 3945 89
imp 3939 3946
imp 568 3947
all 3948
all 3949
imp 3950 89
imp 3932 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 421 3956
imp 3925 3957
imp 417 3958
all 3959
spec 608 1 1066
spec 607 5 3961
spec 3960 112 3962
spec 3922 17 3963
mp 298 3964 1066
mp 3880 3965 1066
= 3695 17
imp 3967 89
all 3968
imp 3969 89
= 113 3694
imp 3971 89
all 3972
imp 3973 89
+ 576 127
= 128 3975
imp 3976 89
all 3977
imp 3978 89
+ 3975 1
= 3980 5
imp 3981 89
all 3982
imp 3983 89
imp 3984 692
imp 3979 3985
= 3730 17
imp 3987 89
all 3988
imp 3989 89
imp 108 3734
imp 3990 3991
all 3992
spec 125 17 1066
spec 3993 3680 3994
spec 3986 5 3995
+ 17 252
= 3997 3680
spec 3972 252 1066
+ 1 112
= 113 4000
spec 15 17 1066
spec 4001 252 4002
mp 3998 3999 4003
intro 4004
mp 3974 3996 4005
mp 3970 4006 1066
mp 117 3966 4007
= 2200 1175
imp 4009 89
all 4010
imp 4011 89
+ 1180 569
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 2998 251
imp 1152 4021
all 4022
all 4023
imp 4024 89
imp 4020 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
spec 4031 1 1066
imp 789 3868
imp 968 4035
all 4036
all 4037
imp 4038 89
imp 3854 4039
imp 4040 89
spec 3834 17 1066
mp 3854 1066 1066
= 252 2897
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 2895 4048
imp 4049 89
= 127 2897
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 2895 4055
imp 4056 89
imp 4050 4057
imp 2024 4058
= 252 749
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 746 4064
imp 4065 89
imp 3939 4066
imp 1152 4067
all 4068
spec 4069 5 1066
spec 4059 1 4070
mp 968 4071 1066
* 356 780
s 4073
= 7 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 5
= 1153 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
imp 4087 4050
imp 2024 4088
imp 2998 3939
imp 1152 4090
all 4091
spec 4092 5 1066
spec 4089 1 4093
mp 968 4094 1066
mp 789 4095 1066
mp 3861 4072 4096
intro 4097
intro 4098
gen 4099
gen 4100
mp 4038 4043 4101
intro 4102
mp 4041 4042 4103
intro 4104
mp 3836 4034 4105
intro 4106
intro 4107
mp 3872 1066 1066
intro 4109
intro 4110
mp 3874 1066 4111
intro 4112
dne 4113
mp 3872 4108 4114
intro 4115
intro 4043
intro 4117
mp 3874 1066 4118
intro 4119
dne 4120
mp 3854 4116 4121
intro 4122
mp 3875 4123 1066
mp 4033 1066 4124
intro 4125
gen 4126
mp 3877 4008 4127
intro 4128
dne 4129
mp 3839 1066 4130
intro 4131
gen 4132
mp 3729 3826 4133
intro 4134
dne 4135
intro 4136
mp 3685 1066 1066
intro 4138
intro 4139
mp 3687 1066 4140
intro 4141
dne 4142
mp 3685 4137 4143
intro 4144
mp 3679 1066 1066
intro 4146
intro 4147
mp 3687 1066 4148
intro 4149
dne 4150
mp 3679 4145 4151
intro 4152
mp 3688 1066 1066
intro 4154
intro 4155
mp 3690 1066 4156
intro 4157
dne 4158
mp 3688 4153 4159
intro 4160
mp 302 1066 1066
intro 4162
intro 4163
mp 3690 1066 4164
intro 4165
dne 4166
mp 302 4161 4167
intro 4168
mp 3691 4169 1066
mp 3723 1066 4170
intro 4171
gen 4172
mp 3693 3710 4173
intro 4174
dne 4175
gen 4176
gen 4177
gen 4178
gen 4179
mp 773 3676 4180
intro 4181
= 169 127
imp 4183 89
all 4184
imp 4185 89
imp 756 3868
imp 4186 4187
all 4188
all 4189
imp 4190 89
all 4191
imp 4192 89
imp 337 4193
all 4194
= 25 17
imp 4196 89
all 4197
imp 4198 89
spec 4194 5 1066
spec 92 5 1066
mp 4199 4200 4201
intro 4202
= 169 618
imp 4204 89
all 4205
imp 4206 89
imp 4207 4187
all 4208
all 4209
imp 4210 89
all 4211
imp 4212 89
imp 480 4213
imp 4194 4214
all 4215
= 2 17
imp 4217 89
all 4218
imp 4219 89
imp 236 708
all 4221
all 4222
imp 4223 89
all 4224
imp 4225 89
imp 4220 4226
ind 4194
= 0 244
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 242 4233
imp 4234 89
imp 2614 4235
imp 236 4236
all 4237
all 4238
spec 4224 0 1066
= 169 17
imp 4241 89
all 4242
imp 4243 89
spec 181 5 1066
= 722 0
imp 4246 89
all 4247
imp 4248 89
imp 97 2033
imp 4249 4250
spec 2046 0 2047
spec 4251 5 4252
mp 236 4253 1066
spec 97 5 1066
mp 4220 4254 4255
mp 4244 4245 4256
intro 4257
dne 4258
intro 4259
intro 4260
gen 4261
gen 4262
mp 4239 4240 4263
intro 4264
intro 4265
mp 4227 4228 4266
mp 337 1066 1066
= 169 620
imp 4269 89
all 4270
imp 4271 89
imp 789 592
imp 4272 4273
all 4274
all 4275
imp 4276 89
all 4277
imp 4278 89
imp 2904 89
all 4280
imp 756 89
all 4282
imp 4283 89
= 780 244
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 242 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
all 4294
spec 393 252 1066
spec 4295 127 4296
spec 4284 5 4297
imp 2975 3946
imp 850 4299
all 4300
all 4301
imp 4302 89
all 4303
imp 4304 89
* 618 252
s 4306
= 169 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 17
= 5 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
imp 4066 3946
imp 740 4321
all 4322
all 4323
imp 4324 89
imp 4320 4325
imp 4326 89
imp 4327 89
all 4328
= 289 252
imp 4330 89
all 4331
imp 4332 89
= 59 569
imp 4334 89
all 4335
imp 4336 89
imp 3738 4337
imp 302 4338
all 4339
* 620 569
s 4341
= 169 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 17
= 5 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
= 569 782
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 779 4360
imp 4361 89
= 112 782
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 779 4367
imp 4368 89
imp 4362 4369
imp 968 4370
all 4371
all 4372
imp 4373 89
imp 4355 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 3738 4379
imp 4340 4380
imp 4333 4381
= 289 569
imp 4383 89
all 4384
imp 4385 89
= 59 576
imp 4387 89
all 4388
imp 4389 89
imp 337 4390
imp 302 4391
all 4392
= 5 3503
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 3502 4398
imp 4399 89
= 576 2968
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 2966 4405
imp 4406 89
= 112 2968
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 2966 4412
imp 4413 89
imp 4407 4414
imp 568 4415
all 4416
all 4417
imp 4418 89
imp 4400 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 3884 4424
imp 4393 4425
imp 4386 4426
all 4427
= 747 578
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 575 4433
imp 4434 89
imp 4435 592
imp 568 4436
all 4437
all 4438
imp 4439 89
imp 564 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 337 4445
imp 557 4446
imp 550 4447
all 4448
all 4449
spec 608 5 1066
spec 4450 112 4451
spec 4428 17 4452
spec 4382 1 4453
mp 417 4454 1066
= 8 576
imp 4456 89
all 4457
imp 4458 89
imp 4459 4337
imp 302 4460
spec 4461 1 1066
mp 302 4462 1066
= 128 569
imp 4464 89
all 4465
imp 4466 89
= 25 252
imp 4468 89
all 4469
imp 4470 89
imp 3734 108
imp 4471 4472
spec 125 1 1066
spec 124 112 4474
spec 4473 252 4475
mp 421 4476 1066
mp 4467 4477 1066
mp 3884 4463 4478
intro 4479
intro 4480
gen 4481
mp 428 4455 4482
= 2016 127
imp 4484 89
all 4485
imp 4486 89
imp 2029 108
imp 3117 4488
spec 124 569 4474
spec 4489 112 4490
* 618 576
s 4492
= 7 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 5
= 747 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
= 8 747
imp 4507 89
all 4508
imp 4509 89
imp 4506 4510
= 8 780
imp 4512 89
all 4513
imp 4514 89
imp 789 4515
all 4516
= 8 1153
imp 4518 89
all 4519
imp 4520 89
imp 3491 4521
all 4522
all 4523
spec 613 569 1066
spec 4524 252 4525
spec 4517 17 4526
spec 4511 1 4527
mp 2904 4528 1066
mp 4459 4491 4529
mp 4487 4530 1066
mp 421 4483 4531
imp 2998 4369
imp 1292 4533
all 4534
all 4535
imp 4536 89
all 4537
imp 4538 89
spec 4537 1 1066
= 5 252
imp 4541 89
= 722 576
imp 4543 89
all 4544
imp 4545 89
= 569 3604
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 3603 4551
imp 4552 89
= 127 3604
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 3603 4558
imp 4559 89
imp 4553 4560
imp 4546 4561
= 252 2968
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 2966 4567
imp 4568 89
imp 4407 4569
imp 1074 4570
all 4571
spec 4572 5 1066
spec 4562 1 4573
mp 740 4574 1066
* 356 1153
s 4576
= 7 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 5
= 1228 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 4590 4553
imp 4546 4591
imp 3022 4407
imp 1074 4593
all 4594
spec 4595 5 1066
spec 4592 1 4596
mp 740 4597 1066
mp 2975 4598 1066
mp 4066 4575 4599
intro 4600
= 25 569
imp 4602 89
all 4603
imp 4604 89
spec 3120 252 3121
spec 3127 252 3128
mp 850 4607 1066
mp 4605 4606 4608
mp 4542 4609 1066
mp 740 4601 4610
mp 3946 1066 4611
intro 4612
* 6 747
s 4614
= 169 4615
imp 4616 89
all 4617
imp 4618 89
* 1 4615
+ 4620 17
= 127 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4619 4626
imp 4627 89
subst 3155 5 252 1066 3157
* 846 780
s 4630
= 7 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 5
= 1153 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
* 1173 747
s 4645
= 7 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 5
= 127 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
= 619 4631
imp 4660 89
all 4661
imp 4662 89
+ 4636 127
= 1153 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
* 1173 1153
s 4672
= 1094 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 252
= 1228 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
= 7 4673
imp 4687 89
all 4688
imp 4689 89
+ 4678 5
= 1228 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
imp 4698 1673
imp 4686 4699
* 1434 1228
s 4701
= 169 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 17
= 1627 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
= 7 4702
imp 4716 89
all 4717
imp 4718 89
+ 4707 5
= 1627 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 104
imp 4715 4728
all 4729
* 356 1627
s 4731
= 169 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 17
= 3053 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
= 7 4732
imp 4746 89
all 4747
imp 4748 89
+ 4737 5
= 3053 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 104
imp 4745 4758
all 4759
all 4760
= 3074 519
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 517 4766
imp 4767 89
= 3074 674
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 673 4773
imp 4774 89
imp 4775 104
imp 4768 4776
all 4777
all 4778
all 4779
spec 687 780 1066
spec 4780 747 4781
spec 4761 252 4782
spec 4730 112 4783
spec 4700 1 4784
mp 4671 4785 1066
mp 4644 4786 1066
subst 4659 112 1 4787 1066
intro 4788
* 6 1153
s 4790
= 169 4791
imp 4792 89
all 4793
imp 4794 89
* 1 4791
+ 4796 17
= 1228 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4795 4802
imp 4803 89
= 1 569
refl 252
law 4806
subst 4805 252 5 4629 4807
subst 4804 5 252 4808 1066
mp 4644 4789 4809
subst 4628 252 5 4629 4810
mp 3946 1066 4811
intro 4812
mp 4542 4613 4813
intro 4814
dne 4815
intro 4816
intro 4817
gen 4818
gen 4819
mp 4302 4540 4820
intro 4821
intro 4822
mp 4324 1066 1066
intro 4824
intro 4825
mp 4326 1066 4826
intro 4827
dne 4828
mp 4324 4823 4829
intro 4830
mp 4320 1066 1066
intro 4832
intro 4833
mp 4326 1066 4834
intro 4835
dne 4836
mp 4320 4831 4837
intro 4838
mp 4327 4839 1066
mp 4539 1066 4840
intro 4841
gen 4842
mp 4329 4532 4843
intro 4844
dne 4845
mp 4305 1066 4846
intro 4847
gen 4848
mp 4281 4298 4849
intro 4850
dne 4851
mp 4279 1066 4852
intro 4853
gen 4854
mp 4192 4268 4855
intro 4856
dne 4857
intro 4858
= 25 168
imp 4860 89
all 4861
imp 4862 89
imp 186 108
imp 4863 4864
spec 124 193 4474
spec 4865 17 4866
spec 102 1 1066
mp 102 4867 4868
mp 480 4869 1066
mp 337 4859 4870
intro 4871
intro 4872
gen 4873
mp 4216 4267 4874
mp 4195 4203 4875
intro 4876
intro 4877
intro 4878
gen 4879
gen 4880
gen 4881
gen 4882
mp 721 4182 4883
intro 4884
+ 527 5
= 4886 252
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 673 4891
imp 4892 89
+ 527 17
= 4894 252
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 517 4899
imp 4900 89
= 722 4307
imp 4902 89
all 4903
imp 4904 89
* 4307 1
+ 4906 112
= 4907 569
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
= 7 4307
imp 4915 89
all 4916
imp 4917 89
+ 4906 5
= 4919 569
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4918 4924
imp 4925 89
imp 4926 1146
imp 4914 4927
* 4342 1
+ 4929 17
= 4930 576
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4346 4935
imp 4936 89
= 7 4342
imp 4938 89
all 4939
imp 4940 89
+ 4929 5
= 4942 576
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 104
imp 4937 4950
all 4951
= 644 747
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 643 4957
imp 4958 89
= 362 747
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 360 4964
imp 4965 89
imp 4966 104
imp 4959 4967
all 4968
all 4969
spec 663 127 1066
spec 4970 237 4971
spec 4952 5 4972
spec 4928 1 4973
+ 4312 5
= 569 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4918 4980
imp 4981 89
imp 4982 4926
* 571 1
+ 4984 5
= 4985 576
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 575 4990
imp 4991 89
imp 585 4992
all 4993
= 747 244
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 242 4999
imp 5000 89
= 376 747
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 242 5006
imp 5007 89
imp 5001 5008
all 5009
all 5010
spec 668 127 1066
spec 5011 112 5012
spec 4994 17 5013
spec 4983 5 5014
mp 526 5015 1066
mp 4901 4974 5016
spec 4983 1 5014
mp 681 5018 1066
mp 4893 5017 5019
intro 5020
intro 5021
gen 5022
gen 5023
gen 5024
gen 5025
gen 5026
mp 688 4885 5027
intro 5028
mp 242 1066 1066
intro 5030
intro 5031
mp 250 1066 5032
intro 5033
dne 5034
mp 242 1066 5035
mp 248 1066 1066
intro 5037
intro 5038
mp 250 1066 5039
intro 5040
dne 5041
spec 4896 1 1066
* 485 5
+ 5044 17
= 5045 1
= 1 252
refl 127
law 5048
subst 5047 127 244 1066 5049
= 5045 42
= 527 518
spec 66 238 1066
spec 5052 1 5053
refl 376
law 5055
subst 5051 375 243 5054 5056
subst 5046 244 127 5050 5057
mp 377 5043 5058
intro 5059
mp 4898 1066 5060
intro 5061
gen 5062
mp 247 5042 5063
intro 5064
dne 5065
mp 380 5036 5066
intro 5067
intro 5068
gen 5069
gen 5070
gen 5071
gen 5072
mp 669 5029 5073
intro 5074
imp 630 89
all 5076
+ 625 17
= 626 5078
+ 1 127
= 5080 4000
= 127 112
imp 5081 5082
+ 1 252
= 5084 13
= 252 5
imp 5085 5086
all 5087
spec 46 112 1066
spec 5088 17 5089
spec 5083 625 5090
+ 1834 127
= 5092 1
= 569 1
* 620 1
+ 5095 112
+ 1834 112
= 5096 5097
imp 337 1146
imp 121 5099
spec 214 5 1066
spec 5100 1 5101
= 722 620
imp 5103 89
all 5104
imp 5105 89
= 619 846
imp 5107 89
all 5108
imp 5109 89
+ 988 112
= 5111 569
+ 5095 127
= 5113 569
imp 5114 204
imp 5112 5115
imp 5110 5116
= 1094 1173
imp 5118 89
all 5119
imp 5120 89
+ 1095 127
= 5122 576
* 846 1
+ 5124 252
= 5125 576
imp 5126 204
imp 5123 5127
imp 5121 5128
all 5129
= 2200 1434
imp 5131 89
all 5132
imp 5133 89
+ 1174 252
= 5135 747
* 1173 1
+ 5137 17
= 5138 747
imp 5139 204
imp 5136 5140
imp 5134 5141
all 5142
all 5143
= 619 1537
imp 5145 89
all 5146
imp 5147 89
+ 1580 112
= 5149 780
* 1434 1
+ 5151 17
= 5152 780
imp 5153 204
imp 5150 5154
imp 5148 5155
all 5156
all 5157
all 5158
= 626 1153
= 629 1153
imp 5161 204
imp 5160 5162
imp 624 5163
all 5164
all 5165
all 5166
all 5167
spec 638 252 1066
spec 5168 127 5169
spec 5159 17 5170
spec 5144 112 5171
spec 5130 1 5172
spec 5117 5 5173
mp 5106 5174 1066
mp 630 5175 1066
mp 627 5176 1066
mp 108 5102 5177
= 1094 846
imp 5179 89
all 5180
imp 5181 89
= 5092 569
= 5096 569
imp 5184 337
imp 5183 5185
imp 5182 5186
= 2200 1173
imp 5188 89
all 5189
imp 5190 89
+ 1095 252
= 5192 576
+ 5124 127
= 5194 576
imp 5195 204
imp 5193 5196
imp 5191 5197
all 5198
= 3190 1434
imp 5200 89
all 5201
imp 5202 89
+ 1174 569
= 5204 747
imp 5205 5140
imp 5203 5206
all 5207
all 5208
spec 5159 112 5170
spec 5209 17 5210
spec 5199 5 5211
spec 5187 1 5212
mp 624 5213 1066
mp 627 5214 1066
mp 630 5215 1066
mp 204 5178 5216
subst 3155 5 1 5217 3157
subst 1397 1 5 5218 1417
refl 5078
law 5220
subst 5098 5 1 5219 5221
= 1 5111
refl 629
law 5224
subst 5223 629 252 1066 5225
subst 5094 629 5078 5222 5226
subst 5093 252 5078 5227 1066
mp 5079 5091 5228
mp 1672 1066 5229
intro 5230
gen 5231
mp 5077 1066 5232
intro 5233
dne 5234
mp 37 1066 5235
intro 5236
gen 5237
mp 647 1066 5238
intro 5239
dne 5240
intro 5241
mp 655 1066 1066
intro 5243
intro 5244
mp 657 1066 5245
intro 5246
dne 5247
mp 655 5242 5248
intro 5249
mp 360 1066 1066
intro 5251
intro 5252
mp 657 1066 5253
intro 5254
dne 5255
mp 360 5250 5256
intro 5257
mp 658 5258 1066
intro 5259
mp 648 1066 1066
intro 5261
intro 5262
mp 650 1066 5263
intro 5264
dne 5265
mp 648 5260 5266
intro 5267
mp 643 1066 1066
intro 5269
intro 5270
mp 650 1066 5271
intro 5272
dne 5273
mp 643 5268 5274
intro 5275
mp 651 5276 1066
intro 5277
intro 5278
gen 5279
gen 5280
gen 5281
gen 5282
mp 664 5075 5283
intro 5284
s 5092
+ 5286 1
= 5287 5092
imp 5288 89
all 5289
imp 5290 89
spec 181 626 1066
+ 5111 1
= 5293 5092
imp 5294 89
all 5295
imp 5296 89
= 5287 5111
imp 5298 89
all 5299
imp 5300 89
+ 2205 252
s 5302
+ 5303 1
* 846 17
+ 5305 127
= 5304 5306
imp 5307 89
all 5308
imp 5309 89
+ 5306 1
= 5311 5
imp 5312 89
all 5313
imp 5314 89
= 5304 5
imp 5316 89
all 5317
imp 5318 89
imp 5315 5319
imp 5310 5320
* 1173 127
+ 5322 569
s 5323
+ 5324 1
= 5325 17
imp 5326 89
all 5327
imp 5328 89
= 5325 5
imp 5330 89
all 5331
imp 5332 89
imp 108 5333
imp 5329 5334
all 5335
s 626
spec 125 5337 1066
spec 5336 629 5338
spec 5321 626 5339
+ 1834 620
+ 5341 1
= 5342 5111
imp 5343 89
all 5344
imp 5345 89
= 5287 5341
imp 5347 89
all 5348
imp 5349 89
+ 2205 846
= 5304 5351
imp 5352 89
all 5353
imp 5354 89
+ 5351 1
= 5356 5
imp 5357 89
all 5358
imp 5359 89
imp 5360 5319
imp 5355 5361
+ 625 618
spec 5336 5363 5338
spec 5362 629 5364
+ 1834 618
+ 5366 1
= 5367 5341
imp 5368 89
all 5369
imp 5370 89
= 5287 5366
imp 5372 89
all 5373
imp 5374 89
+ 2205 620
= 5304 5376
imp 5377 89
all 5378
imp 5379 89
+ 5376 1
= 5381 5
imp 5382 89
all 5383
imp 5384 89
imp 5385 5319
imp 5380 5386
+ 625 356
spec 5336 5388 5338
spec 5387 5363 5389
= 5337 5388
= 5286 1
imp 5392 5319
spec 110 5337 1066
spec 5393 5388 5394
= 1 5366
addS 625 112
law 5397
refl 5388
law 5399
subst 5396 5388 5337 5398 5400
mp 5391 5395 5401
mp 5375 5390 5402
+ 1834 1
= 5404 1834
imp 5405 89
all 5406
imp 5407 89
+ 2205 1
= 5409 2205
imp 5410 89
all 5411
imp 5412 89
= 1094 5
imp 5414 89
all 5415
imp 5416 89
+ 2205 5
= 5381 5418
imp 5419 89
all 5420
imp 5421 89
imp 5417 5422
imp 5413 5423
+ 5322 1
= 5425 5322
imp 5426 89
all 5427
imp 5428 89
+ 5322 17
+ 5430 1
+ 5322 5
= 5431 5432
imp 5433 89
all 5434
imp 5435 89
imp 108 5436
imp 5429 5437
all 5438
+ 3304 1
= 5440 112
imp 5441 89
all 5442
imp 5443 89
+ 3304 17
+ 5445 1
= 5446 135
imp 5447 89
all 5448
imp 5449 89
imp 108 5450
imp 5444 5451
all 5452
all 5453
spec 144 625 1066
spec 5454 625 5455
spec 5439 356 5456
spec 5424 618 5457
spec 92 625 1066
mp 5408 5458 5459
mp 624 5460 1066
mp 5371 5403 5461
mp 5350 5365 5462
+ 988 1
= 5464 5111
imp 5465 89
all 5466
imp 5467 89
= 5342 988
imp 5469 89
all 5470
imp 5471 89
= 5356 5305
imp 5473 89
all 5474
imp 5475 89
+ 5305 1
= 5477 5
imp 5478 89
all 5479
imp 5480 89
imp 5481 5360
imp 5476 5482
+ 5322 1173
+ 5484 1
= 5485 17
imp 5486 89
all 5487
imp 5488 89
= 5485 5
imp 5490 89
all 5491
imp 5492 89
imp 108 5493
imp 5489 5494
all 5495
spec 125 5363 1066
spec 5496 628 5497
spec 5483 629 5498
* 620 168
+ 5500 1
= 5501 988
imp 5502 89
all 5503
imp 5504 89
= 5342 5500
imp 5506 89
all 5507
imp 5508 89
* 846 356
= 5356 5510
imp 5511 89
all 5512
imp 5513 89
+ 5510 1
= 5515 5
imp 5516 89
all 5517
imp 5518 89
imp 5519 5360
imp 5514 5520
* 618 6
spec 5496 5522 5497
spec 5521 628 5523
= 5363 5522
= 5341 1
imp 5526 5360
spec 110 5363 1066
spec 5527 5522 5528
= 1 5500
mulS 618 5
law 5531
refl 5522
law 5533
subst 5530 5522 5363 5532 5534
mp 5525 5529 5535
mp 5509 5524 5536
= 5515 1095
imp 5538 89
all 5539
imp 5540 89
imp 2033 5541
imp 2204 5542
= 3190 1173
imp 5544 89
all 5545
imp 5546 89
* 1173 17
+ 5548 1
= 5549 1174
imp 5550 89
all 5551
imp 5552 89
imp 108 5553
imp 5547 5554
all 5555
= 3203 112
imp 5557 89
all 5558
imp 5559 89
* 1434 17
+ 5561 1
= 5562 148
imp 5563 89
all 5564
imp 5565 89
imp 108 5566
imp 5560 5567
all 5568
all 5569
spec 157 618 1066
spec 5570 618 5571
spec 5556 6 5572
spec 5543 1 5573
mp 2199 5574 2238
mp 186 5575 1066
mp 5505 5537 5576
mp 5472 5499 5577
= 629 629
spec 5466 17 1066
mp 5579 5580 5225
intro 5581
mp 5468 5578 5582
mp 5346 5463 5583
mp 5301 5340 5584
= 629 626
= 5111 1
imp 5587 5315
spec 110 629 1066
spec 5588 626 5589
= 1 5092
refl 626
law 5592
subst 5591 626 252 1066 5593
subst 5587 252 626 5594 1066
mp 5586 5590 5595
mp 5297 5585 5596
mp 5291 5292 5597
intro 5598
imp 204 89
spec 616 1 1066
spec 615 5 5601
mp 5600 5602 1066
mp 186 5599 5603
intro 5604
dne 5605
intro 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
gen 5612
gen 5613
gen 5614
mp 639 5285 5615
intro 5616
imp 1397 89
spec 210 1 1066
spec 209 5 5619
imp 345 337
spec 206 5 1066
spec 5621 1 5622
mp 200 5623 1066
mp 204 5620 5624
imp 1146 121
spec 110 5 1066
spec 5626 1 5627
subst 1397 1 5 1066 1417
mp 104 5628 5629
mp 108 1066 5630
intro 5631
mp 5618 5625 5632
intro 5633
gen 5634
gen 5635
mp 617 5617 5636
intro 5637
+ 5 243
= 5639 127
spec 4469 243 1066
* 5 485
+ 17 5642
= 5643 1
= 25 42
spec 15 5 1066
spec 5645 243 5646
subst 5644 244 127 5050 5647
mp 5640 5641 5648
intro 5649
mp 4471 1066 5650
intro 5651
gen 5652
mp 247 5042 5653
intro 5654
dne 5655
intro 5656
gen 5657
gen 5658
gen 5659
gen 5660
mp 614 5638 5661
intro 5662
= 7 127
imp 5664 89
all 5665
imp 5666 89
* 6 252
s 5668
* 5669 1
* 4307 17
s 5671
= 5670 5672
imp 5673 89
all 5674
imp 5675 89
imp 5667 5676
all 5677
imp 5678 89
all 5679
imp 204 425
imp 302 5681
all 5682
* 6 569
s 5684
* 5685 1
* 2891 17
s 5687
= 5686 5688
imp 5689 89
all 5690
imp 5691 89
imp 480 5692
all 5693
imp 5694 89
all 5695
imp 5696 89
imp 5683 5697
imp 417 5698
spec 499 17 1066
spec 5699 5 5700
mp 550 5701 1066
mp 557 5702 1066
+ 4312 112
= 5 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 4905 5709
imp 5710 89
imp 756 3946
imp 740 5712
all 5713
all 5714
imp 5715 89
imp 5711 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
s 5044
* 484 252
+ 5723 17
* 5722 5724
+ 252 5725
= 5726 519
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 517 5731
imp 5732 89
* 4342 112
s 5734
* 4341 576
+ 5736 127
* 5735 5737
+ 576 5738
= 5739 578
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 575 5744
imp 5745 89
imp 585 5746
imp 568 5747
all 5748
all 5749
imp 5750 89
imp 5733 5751
imp 5752 89
s 375
* 237 127
+ 5755 5
* 5754 5756
+ 127 5757
spec 5719 5758 1066
= 25 484
imp 5760 89
all 5761
imp 5762 89
imp 121 3126
spec 175 5 1066
spec 5764 237 5765
= 128 484
imp 5767 89
all 5768
imp 5769 89
= 25 127
imp 5771 89
all 5772
imp 5773 89
= 113 252
imp 5775 89
all 5776
imp 5777 89
imp 3734 121
imp 5778 5779
= 128 17
imp 5781 89
all 5782
imp 5783 89
imp 108 692
imp 5784 5785
all 5786
spec 125 5 1066
spec 5787 112 5788
spec 5780 237 5789
mp 5774 5790 1066
+ 2789 1
= 5792 484
imp 5793 89
all 5794
imp 5795 89
= 128 2789
imp 5797 89
all 5798
imp 5799 89
* 51 252
= 3730 5801
imp 5802 89
all 5803
imp 5804 89
+ 5801 1
= 5806 5
imp 5807 89
all 5808
imp 5809 89
imp 5810 3734
imp 5805 5811
= 3742 17
imp 5813 89
all 5814
imp 5815 89
imp 108 3746
imp 5816 5817
all 5818
spec 125 112 1066
spec 5819 2333 5820
spec 5812 237 5821
= 112 2333
imp 1673 3734
spec 110 112 1066
spec 5824 2333 5825
= 1 2789
spec 56 112 1066
refl 2333
law 5829
subst 5827 2333 112 5828 5830
mp 5823 5826 5831
mp 5800 5822 5832
= 128 127
imp 5834 89
all 5835
imp 5836 89
= 289 356
imp 5838 89
all 5839
imp 5840 89
= 289 618
imp 5842 89
all 5843
imp 5844 89
= 5806 625
imp 5846 89
all 5847
imp 5848 89
imp 3734 5849
imp 5845 5850
= 289 620
imp 5852 89
all 5853
imp 5854 89
+ 1920 1
= 5856 988
imp 5857 89
all 5858
imp 5859 89
imp 108 5860
imp 5855 5861
all 5862
= 5856 148
imp 5864 89
all 5865
imp 5866 89
imp 108 5867
imp 550 5868
all 5869
all 5870
spec 157 51 1066
spec 5871 168 5872
spec 5863 112 5873
spec 5851 112 5874
spec 293 17 1066
mp 5841 5875 5876
spec 92 112 1066
mp 5837 5877 5878
mp 5796 5833 5879
mp 5770 5791 5880
mp 5763 5766 5881
mp 517 1066 5882
* 1 5756
+ 5884 127
* 5885 238
+ 5886 5
= 5758 5887
spec 5728 5885 1066
s 527
* 5890 5724
+ 252 5891
* 1 5724
+ 5893 252
* 5894 485
+ 5895 17
= 5892 5896
s 4906
* 4306 569
+ 5899 5
* 5898 5900
+ 569 5901
* 1 5900
+ 5903 569
* 5904 4307
+ 5905 5
= 5902 5906
all 5907
s 4929
* 4341 17
+ 5910 5
* 5909 5911
+ 17 5912
* 1 5911
+ 5914 17
* 5915 4342
+ 5916 5
= 5913 5917
all 5918
all 5919
spec 512 237 1066
spec 5920 127 5921
spec 5908 5 5922
spec 5897 1 5923
mp 5888 5889 5924
intro 5925
mp 5730 5883 5926
intro 5927
mp 5733 1066 5928
= 4984 5738
imp 5930 89
all 5931
imp 5932 89
* 3466 1
= 5934 5
imp 5935 89
all 5936
imp 5937 89
+ 747 5
= 5939 3503
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 3502 5944
imp 5945 89
imp 5938 5946
imp 3510 5947
+ 5899 112
* 5672 5949
= 169 3512
imp 5951 89
all 5952
imp 5953 89
+ 3517 17
= 780 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
* 3512 1
= 5963 5
imp 5964 89
all 5965
imp 5966 89
+ 780 5
= 5968 5955
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5954 5973
imp 5974 89
imp 5967 5975
imp 5962 5976
all 5977
= 169 4074
imp 5979 89
all 5980
imp 5981 89
+ 4079 17
= 1153 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
* 4074 1
= 5991 5
imp 5992 89
all 5993
imp 5994 89
+ 1153 5
= 5996 5983
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5982 6001
imp 6002 89
imp 5995 6003
imp 5990 6004
all 6005
all 6006
= 1228 519
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 517 6012
imp 6013 89
+ 1228 5
= 6015 519
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 517 6020
imp 6021 89
imp 531 6022
imp 6014 6023
all 6024
all 6025
all 6026
spec 545 569 1066
spec 6027 252 6028
spec 6007 5 6029
spec 5978 1 6030
spec 5948 5950 6031
mp 585 6032 1066
= 4984 5735
imp 6034 89
all 6035
imp 6036 89
* 846 576
s 6038
* 6039 127
s 6040
= 5934 6041
imp 6042 89
all 6043
imp 6044 89
* 6041 5
= 5934 6046
imp 6047 89
all 6048
imp 6049 89
imp 6045 6050
= 5963 17
imp 6052 89
all 6053
imp 6054 89
= 5963 69
imp 6056 89
all 6057
imp 6058 89
imp 6055 6059
all 6060
spec 322 5669 1066
spec 6061 5672 6062
spec 6051 5949 6063
= 7 569
imp 6065 89
all 6066
imp 6067 89
* 6 576
s 6069
* 6070 1
= 6071 6041
imp 6072 89
all 6073
imp 6074 89
imp 6068 6075
spec 6076 5 1066
mp 568 6077 1066
mp 6037 6064 6078
mp 5933 6033 6079
intro 6080
intro 6081
gen 6082
gen 6083
mp 5750 5929 6084
intro 6085
mp 5753 5759 6086
intro 6087
mp 5721 1066 6088
intro 6089
gen 6090
mp 5680 5703 6091
intro 6092
dne 6093
intro 6094
intro 6095
intro 6096
gen 6097
gen 6098
gen 6099
gen 6100
mp 609 5663 6101
intro 6102
mp 517 1066 1066
intro 6104
intro 6105
mp 525 1066 6106
intro 6107
dne 6108
mp 517 1066 6109
mp 523 1066 1066
intro 6111
intro 6112
mp 525 1066 6113
intro 6114
dne 6115
+ 569 17
= 6117 5704
imp 6118 89
all 6119
imp 6120 89
= 4906 17
imp 6122 89
all 6123
+ 576 112
+ 4347 127
= 6125 6126
imp 6127 89
all 6128
imp 6129 89
* 8 4307
+ 6131 112
= 6117 6132
spec 6128 8 1066
* 18 4342
+ 6135 127
= 4000 6136
* 5 4307
+ 6138 112
= 1 576
refl 569
law 6141
subst 6140 569 6139 1066 6142
* 17 4342
+ 6144 127
+ 6145 1
= 6146 6136
* 4342 5
= 1 6148
refl 4906
law 6150
subst 6149 4906 17 1066 6151
subst 1676 17 4906 6152 1684
+ 6145 6148
= 6154 1
* 127 252
* 1 6156
* 5 6156
+ 253 112
+ 6158 6159
+ 5 6160
+ 1470 6161
+ 6157 6162
+ 1 6163
= 1 6136
= 6136 1
+ 6158 253
+ 5 6167
+ 1470 6168
+ 6157 6169
+ 1 6170
+ 6171 112
* 252 569
* 5 6173
* 17 6173
+ 6175 1674
+ 17 6176
+ 894 6177
+ 6174 6178
+ 5 6179
+ 6180 127
= 6181 1
+ 6170 112
+ 1 6183
+ 6179 127
+ 5 6185
= 6186 8
= 6185 1
+ 6169 112
+ 6157 6189
+ 6178 127
+ 6174 6191
+ 6174 1
= 6192 6193
= 6191 1
+ 6168 112
+ 1470 6196
+ 6177 127
+ 894 6198
+ 894 1
= 6199 6200
= 6198 1
+ 6167 112
+ 5 6203
+ 6176 127
+ 17 6205
= 6206 25
+ 6176 1
+ 1674 1
+ 6175 6209
= 6208 6210
* 569 576
* 112 6212
+ 6213 5
+ 6214 1
+ 6213 8
= 6215 6216
all 6217
spec 23 6158 1066
spec 6218 253 6219
spec 6211 112 6220
refl 6204
law 6222
subst 6207 6203 6160 6221 6223
+ 6177 1
+ 17 6208
= 6225 6226
+ 112 8
= 159 6228
all 6229
spec 23 5 1066
spec 6230 6167 6231
spec 6227 112 6232
subst 6202 6204 6161 6224 6233
refl 6197
law 6235
subst 6201 6196 6161 6234 6236
+ 6178 1
+ 894 6225
= 6238 6239
* 17 576
+ 6241 5
+ 6242 1
+ 6241 8
= 6243 6244
all 6245
spec 23 1470 1066
spec 6246 6168 6247
spec 6240 112 6248
subst 6195 6197 6162 6237 6249
refl 6190
law 6251
subst 6194 6189 6162 6250 6252
+ 6179 1
+ 6174 6238
= 6254 6255
* 17 6212
+ 6257 5
+ 6258 1
+ 6257 8
= 6259 6260
all 6261
spec 23 6157 1066
spec 6262 6169 6263
spec 6256 112 6264
subst 6188 6190 6163 6253 6265
refl 6184
law 6267
subst 6187 6183 6163 6266 6268
+ 6180 1
+ 5 6254
= 6270 6271
spec 23 1 1066
spec 22 6170 6273
spec 6272 112 6274
subst 6182 6184 6164 6269 6275
= 6136 5080
= 6135 1
+ 6156 252
+ 51 6279
* 13 6280
+ 5 17
+ 6173 569
+ 51 6283
* 6282 6284
= 6285 1
+ 6157 1470
+ 1 6287
+ 6288 6168
+ 6174 894
+ 5 6290
+ 6291 6177
= 6292 1
+ 6287 6168
+ 1 6294
+ 6290 6177
+ 5 6296
= 6297 8
+ 6290 1
+ 6174 6200
= 6299 6300
spec 6262 1470 6263
spec 6301 6168 6302
refl 6295
law 6304
subst 6298 6294 6170 6303 6305
+ 6291 1
+ 5 6299
= 6307 6308
spec 22 6287 6273
spec 6309 6168 6310
subst 6293 6295 6171 6306 6311
* 1 6280
* 5 6280
+ 6313 6314
* 5 6284
* 17 6284
+ 6316 6317
= 6318 1
+ 6288 6314
+ 6291 6317
= 6321 6307
= 6317 1
* 5 51
* 5 6279
+ 6324 6325
* 17 51
* 17 6283
+ 6327 6328
= 6329 1
+ 5 6325
+ 17 6328
= 6332 25
+ 6173 1
* 17 6334
+ 6175 70
= 6335 6336
* 112 8
+ 148 311
= 6338 6339
all 6340
spec 74 5 1066
spec 6341 6156 6342
spec 6337 252 6343
refl 6331
law 6345
subst 6333 6325 6167 6344 6346
+ 1 6328
= 6329 6348
spec 53 5 1066
refl 6326
law 6351
subst 6349 6324 5 6350 6352
subst 6330 6331 6168 6347 6353
* 17 289
+ 6327 70
= 6355 6356
spec 6341 51 6342
spec 6357 6279 6358
subst 6323 6326 6168 6354 6359
refl 6320
law 6361
subst 6322 6314 6168 6360 6362
+ 1 6317
= 6318 6364
= 6316 1
* 1 6279
+ 52 6367
* 5 6283
+ 6324 6369
= 6370 1
+ 1 6367
+ 5 6369
= 6373 8
* 5 6334
+ 6174 59
= 6375 6376
spec 74 1 1066
spec 73 6156 6378
spec 6377 252 6379
refl 6372
law 6381
subst 6374 6367 6287 6380 6382
+ 1 6369
= 6370 6384
spec 53 1 1066
refl 6368
law 6387
subst 6385 52 1 6386 6388
subst 6371 6372 6288 6383 6389
* 5 289
+ 6324 59
= 6391 6392
spec 73 51 6378
spec 6393 6279 6394
subst 6366 6368 6288 6390 6395
refl 6315
law 6397
subst 6365 6313 6288 6396 6398
subst 6319 6320 6289 6363 6399
* 6282 1
+ 59 70
= 6401 6402
spec 80 1 1066
spec 79 5 6404
spec 6403 6280 6405
subst 6286 6315 6289 6400 6406
subst 6286 6289 6171 6312 6407
* 13 4307
* 6282 4342
= 6410 6401
= 4342 1
+ 6279 51
+ 6283 51
= 6414 1
+ 51 252
+ 6156 6416
+ 6173 289
+ 51 6334
= 6418 6419
+ 6212 8
+ 6212 1
+ 5 6422
= 6421 6423
all 6424
spec 34 6156 1066
spec 6425 51 6426
spec 6420 252 6427
+ 252 51
+ 6156 6429
+ 569 51
+ 6173 6431
= 6432 6334
+ 1 569
= 3742 6434
spec 15 252 1066
spec 6435 51 6436
refl 6430
law 6438
subst 6433 6429 6416 6437 6439
+ 6283 1
+ 6173 3742
= 6441 6442
+ 6212 5
+ 6444 1
= 6445 6421
all 6446
spec 23 6156 1066
spec 6447 252 6448
spec 6443 51 6449
subst 6415 6430 6417 6440 6450
subst 6415 6417 6280 6428 6451
s 6279
= 1 6414
+ 6279 0
s 6455
+ 6283 0
s 6457
= 6458 193
add0 6279
law 6460
refl 6456
law 6462
subst 6459 6455 6279 6461 6463
addS 6279 0
law 6465
subst 6415 6456 6453 6464 6466
refl 6413
law 6468
subst 6454 6413 6453 6467 6469
= 4342 193
= 4341 1
+ 51 127
* 6473 252
* 6416 569
= 6475 1
+ 252 6156
spec 6435 6156 6436
+ 5801 6156
* 51 569
+ 6480 6173
+ 1 6173
= 6481 6482
spec 56 252 1066
refl 6479
law 6485
subst 6483 5801 252 6484 6486
* 6416 1
* 252 1
+ 55 6489
= 6488 6490
+ 51 5
* 6492 1
+ 55 59
= 6493 6494
all 6495
spec 80 51 1066
spec 6496 127 6497
spec 6491 252 6498
subst 6476 6479 6477 6487 6499
subst 6476 6477 6279 6478 6500
= 4341 1493
= 620 1
+ 127 51
= 3730 5084
spec 15 127 1066
spec 6505 51 6506
= 1 6429
= 6429 1
+ 127 0
s 6510
+ 252 0
s 6512
= 6513 193
add0 127
law 6515
refl 6511
law 6517
subst 6514 6510 127 6516 6518
addS 127 0
law 6520
subst 6509 6511 618 6519 6521
refl 6504
law 6523
subst 6508 6504 618 6522 6524
subst 6503 6504 6473 6507 6525
refl 4306
law 6527
subst 6502 618 6473 6526 6528
subst 6472 6474 6279 6501 6529
refl 4307
law 6531
subst 6471 4306 6279 6530 6532
subst 6412 6453 6413 6470 6533
subst 6412 6413 6280 6452 6534
refl 6409
law 6536
subst 6411 4307 6280 6535 6537
= 6135 4347
spec 5645 1 5646
refl 6131
law 6541
subst 6539 8 13 6540 6542
subst 6278 6409 6281 6538 6543
subst 6278 6281 6171 6408 6544
refl 6132
law 6546
subst 6277 6131 6171 6545 6547
subst 6166 6172 6164 6276 6548
subst 6165 6132 6164 6549 6547
+ 6161 6288
+ 1674 127
+ 6175 6552
+ 17 6553
+ 6554 6291
= 6555 1
+ 1470 6160
+ 6157 6557
+ 1 6558
+ 5 6559
+ 894 6553
+ 6174 6561
+ 5 6562
+ 17 6563
= 6564 1
+ 5 6558
+ 1 6566
+ 17 6562
+ 5 6568
= 6569 8
= 6568 1
+ 5 6557
+ 6157 6572
+ 17 6561
+ 6174 6574
= 6575 6193
+ 17 6200
+ 894 25
= 6577 6578
+ 5 113
= 6228 6580
all 6581
spec 34 5 1066
spec 6582 1470 6583
spec 6579 6160 6584
refl 6573
law 6586
subst 6576 6572 6162 6585 6587
+ 17 6193
+ 6174 25
= 6589 6590
spec 6582 6157 6583
spec 6591 6557 6592
subst 6571 6573 6163 6588 6593
refl 6567
law 6595
subst 6570 6566 6163 6594 6596
spec 6582 1 6583
spec 32 6558 6598
subst 6565 6567 6164 6597 6599
+ 6160 6288
+ 5 6601
+ 6553 6291
+ 17 6603
= 6604 25
= 6603 1
+ 1470 6159
+ 6157 6607
+ 1 6608
+ 6158 6609
+ 894 6552
+ 6174 6611
+ 5 6612
+ 6175 6613
= 6614 1
+ 6158 6608
+ 1 6616
+ 6175 6612
+ 5 6618
= 6619 8
= 6618 1
+ 6158 6607
+ 6157 6622
+ 6175 6611
+ 6174 6624
= 6625 6193
+ 6175 6200
+ 6175 1
+ 894 6628
= 6627 6629
+ 6213 1
+ 5 6631
= 6216 6632
all 6633
spec 34 6158 1066
spec 6634 1470 6635
spec 6630 6159 6636
refl 6623
law 6638
subst 6626 6622 6557 6637 6639
+ 6175 6193
+ 6174 6628
= 6641 6642
spec 6634 6157 6635
spec 6643 6607 6644
subst 6621 6623 6558 6640 6645
refl 6617
law 6647
subst 6620 6616 6558 6646 6648
+ 6175 8
+ 5 6628
= 6650 6651
spec 6634 1 6635
spec 6652 6608 6653
subst 6615 6617 6559 6649 6654
+ 6159 6288
+ 6158 6656
+ 6552 6291
+ 6175 6658
= 6659 6628
= 6658 1
+ 1470 112
+ 6157 6662
+ 1 6663
+ 253 6664
+ 894 127
+ 6174 6666
+ 5 6667
+ 1674 6668
= 6669 1
+ 253 6663
+ 1 6671
+ 1674 6667
+ 5 6673
= 6674 8
= 6673 1
+ 253 6662
+ 6157 6677
+ 1674 6666
+ 6174 6679
= 6680 6193
+ 1674 6200
+ 894 6209
= 6682 6683
+ 2501 8
+ 2501 1
+ 5 6686
= 6685 6687
all 6688
spec 34 253 1066
spec 6689 1470 6690
spec 6684 112 6691
refl 6678
law 6693
subst 6681 6677 6607 6692 6694
+ 1674 6193
+ 6174 6209
= 6696 6697
spec 6689 6157 6690
spec 6698 6662 6699
subst 6676 6678 6608 6695 6700
refl 6672
law 6702
subst 6675 6671 6608 6701 6703
+ 1674 8
+ 5 6209
= 6705 6706
spec 6689 1 6690
spec 6707 6663 6708
subst 6670 6672 6609 6704 6709
+ 112 6288
+ 253 6711
+ 127 6291
+ 1674 6713
= 6714 6209
= 6713 1
+ 112 6287
+ 1 6717
+ 127 6290
+ 5 6719
= 6720 8
= 6719 1
+ 112 1470
+ 6157 6723
+ 127 894
+ 6174 6725
= 6726 6193
= 128 5080
spec 15 112 1066
spec 6728 1470 6729
refl 6724
law 6731
subst 6727 6723 6662 6730 6732
+ 127 6193
+ 6174 128
= 6734 6735
+ 252 8
+ 5 3730
= 6737 6738
all 6739
spec 34 112 1066
spec 6740 6157 6741
spec 6736 1470 6742
subst 6722 6724 6663 6733 6743
refl 6718
law 6745
subst 6721 6717 6663 6744 6746
+ 127 8
+ 5 128
= 6748 6749
spec 6740 1 6741
spec 6750 6287 6751
subst 6716 6718 6664 6747 6752
refl 6712
law 6754
subst 6715 6711 6664 6753 6755
+ 6552 1
+ 1674 128
= 6757 6758
+ 2501 5
+ 6760 1
= 6761 6685
all 6762
spec 23 253 1066
spec 6763 112 6764
spec 6759 6288 6765
subst 6661 6712 6665 6756 6766
subst 6661 6665 6609 6710 6767
refl 6657
law 6769
subst 6660 6656 6609 6768 6770
+ 6553 1
+ 6175 6757
= 6772 6773
spec 6218 6159 6219
spec 6774 6288 6775
subst 6606 6657 6610 6771 6776
subst 6606 6610 6559 6655 6777
refl 6602
law 6779
subst 6605 6601 6559 6778 6780
+ 6554 1
+ 17 6772
= 6782 6783
spec 6230 6160 6231
spec 6784 6288 6785
subst 6556 6602 6560 6781 6786
subst 6556 6560 6164 6600 6787
+ 6161 4906
+ 6554 6148
= 6790 6782
= 6148 1
* 6280 1
* 6284 5
= 6794 1
* 6279 1
+ 55 6796
* 6283 5
+ 218 6798
= 6799 1
+ 1 6796
+ 5 6798
= 6802 8
= 6798 1
* 6156 1
+ 6805 6489
* 6173 5
* 569 5
+ 6807 6808
= 6809 1
+ 6157 6489
+ 6174 6808
= 6812 6193
* 569 1
= 6814 1493
spec 66 252 1066
spec 6815 1 6816
refl 6811
law 6818
subst 6813 6489 1470 6817 6819
+ 1 6808
= 6809 6821
= 6807 1
* 127 1470
* 252 894
= 6825 1
* 1427 252
* 253 1
* 5 6489
= 6828 6829
spec 86 1 1066
spec 85 127 6831
spec 6830 252 6832
* 127 1
* 6834 252
* 252 5
* 6836 569
= 6837 1493
= 6489 1470
spec 66 127 1066
spec 6839 1 6840
refl 6835
law 6842
subst 6838 6834 1427 6841 6843
= 1 6837
* 6836 1
* 252 59
= 6846 6847
* 6808 1
* 569 59
= 6849 6850
all 6851
spec 86 127 1066
spec 6852 1 6853
spec 6848 252 6854
subst 6845 6835 6824 6855 6843
subst 6826 6835 6827 6844 6856
subst 6826 6827 6157 6833 6857
* 127 6489
* 252 6808
= 6860 6489
refl 6859
law 6862
subst 6861 6489 1470 6817 6863
* 6173 1
* 252 6814
= 6865 6866
spec 6852 252 6853
spec 6867 1 6868
subst 6823 6859 6824 6864 6869
subst 6823 6824 6157 6858 6870
refl 6806
law 6872
subst 6822 6805 6157 6871 6873
subst 6810 6811 6287 6820 6874
* 6283 1
+ 6865 6814
= 6876 6877
* 6444 1
* 6212 1
+ 6880 59
= 6879 6881
all 6882
spec 80 6156 1066
spec 6883 252 6884
spec 6878 1 6885
subst 6804 6806 6287 6875 6886
refl 6801
law 6888
subst 6803 6796 6287 6887 6889
+ 1 6798
= 6799 6891
spec 56 1 1066
refl 6797
law 6894
subst 6892 55 1 6893 6895
subst 6800 6801 6288 6890 6896
* 6284 1
+ 55 6876
= 6898 6899
spec 6496 6279 6497
spec 6900 1 6901
subst 6795 6797 6288 6897 6902
= 6148 64
subst 6904 4307 6280 6535 6151
subst 6792 6793 6288 6903 6905
refl 6789
law 6907
subst 6791 4906 6288 6906 6908
+ 1 6148
= 6154 6910
= 6145 1
= 6145 5080
= 6144 1
= 6144 70
refl 6138
law 6916
subst 6915 4307 6280 6535 6917
subst 6914 6314 6168 6360 6918
refl 6139
law 6920
subst 6913 6138 6168 6919 6921
subst 6912 6196 6161 6234 6922
+ 6139 4906
refl 6924
law 6925
subst 6911 6139 6161 6923 6926
subst 6155 6789 6551 6909 6927
subst 6155 6551 6164 6788 6928
subst 6155 6164 6132 6550 6929
subst 6147 4906 17 6153 6930
subst 6137 6139 569 6143 6931
mp 6133 6134 6932
intro 6933
mp 6130 1066 6934
intro 6935
gen 6936
mp 6124 1066 6937
intro 6938
dne 6939
mp 6121 1066 6940
intro 6941
gen 6942
mp 522 6116 6943
intro 6944
dne 6945
mp 536 6110 6946
intro 6947
intro 6948
intro 6949
gen 6950
gen 6951
gen 6952
gen 6953
gen 6954
mp 546 6103 6955
intro 6956
* 127 112
+ 6958 17
* 723 6959
+ 112 6960
= 6961 1
* 5 112
* 1 6963
* 17 112
* 1 6965
* 112 112
* 17 6967
* 1 6968
+ 17 6965
+ 5 6970
+ 6969 6971
+ 6966 6972
+ 6964 6973
+ 64 6974
* 5 6959
+ 6976 112
* 6977 618
+ 6978 17
= 1 6979
= 6979 1
+ 6969 6970
+ 6966 6982
+ 6964 6983
+ 64 6984
+ 6985 5
* 5 17
* 5 2640
* 112 127
* 5 6989
* 127 127
* 112 6991
* 5 6992
+ 112 6989
+ 6993 6994
+ 6990 6995
+ 6988 6996
+ 6987 6997
+ 6998 17
= 6999 1
+ 6984 5
+ 64 7001
+ 6997 17
+ 6987 7003
+ 6987 1
= 7004 7005
= 7003 1
+ 6983 5
+ 6964 7008
+ 6996 17
+ 6988 7010
+ 6988 1
= 7011 7012
= 7010 1
+ 6982 5
+ 6966 7015
+ 6995 17
+ 6990 7017
+ 6990 1
= 7018 7019
= 7017 1
+ 6970 5
+ 6969 7022
+ 6994 17
+ 6993 7024
+ 6993 1
= 7025 7026
= 7024 1
+ 5 6965
+ 17 7029
+ 112 25
+ 17 113
= 7031 7032
all 6750
spec 34 17 1066
spec 7034 5 7035
spec 7033 6965 7036
+ 6965 5
+ 17 7038
+ 6989 17
+ 112 7040
= 7041 113
+ 6989 1
+ 1 6989
= 7043 7044
spec 15 6965 1066
spec 7045 5 7046
refl 7039
law 7048
subst 7042 7038 7029 7047 7049
+ 6994 1
+ 112 7043
= 7051 7052
+ 3814 1
= 7054 6748
all 7055
spec 23 17 1066
spec 7056 6965 7057
spec 7053 5 7058
subst 7028 7039 7030 7050 7059
subst 7028 7030 6971 7037 7060
refl 7023
law 7062
subst 7027 7022 6971 7061 7063
+ 6995 1
+ 6993 7051
= 7065 7066
* 252 252
* 127 7068
* 17 7069
+ 7070 5
+ 7071 1
+ 7070 8
= 7072 7073
all 7074
spec 23 6969 1066
spec 7075 6970 7076
spec 7067 5 7077
subst 7021 7023 6972 7064 7078
refl 7016
law 7080
subst 7020 7015 6972 7079 7081
+ 6996 1
+ 6990 7065
= 7083 7084
* 17 6156
+ 7086 5
+ 7087 1
+ 7086 8
= 7088 7089
all 7090
spec 23 6966 1066
spec 7091 6982 7092
spec 7085 5 7093
subst 7014 7016 6973 7082 7094
refl 7009
law 7096
subst 7013 7008 6973 7095 7097
+ 6997 1
+ 6988 7083
= 7099 7100
* 17 854
+ 7102 5
+ 7103 1
+ 7102 8
= 7104 7105
all 7106
spec 23 6964 1066
spec 7107 6983 7108
spec 7101 5 7109
subst 7007 7009 6974 7098 7110
refl 7002
law 7112
subst 7006 7001 6974 7111 7113
+ 6998 1
+ 6987 7099
= 7115 7116
+ 7038 1
+ 6965 8
= 7118 7119
all 7120
spec 23 64 1066
spec 7121 6984 7122
spec 7117 5 7123
subst 7000 7002 6975 7114 7124
= 6979 42
= 6978 1
+ 6966 17
+ 64 7128
+ 51 112
* 7129 7130
+ 6990 112
+ 6987 7132
* 7133 6473
= 7134 1
+ 64 6964
+ 7136 6983
+ 6987 6988
+ 7138 1
+ 6987 7012
= 7139 7140
spec 7121 6964 7122
spec 7141 6983 7142
* 64 7130
* 7128 7130
+ 7144 7145
* 6987 6473
* 7132 6473
+ 7147 7148
= 7149 1
+ 7136 7145
+ 7138 7148
= 7152 7139
= 7148 1
+ 6966 6969
+ 7155 6970
+ 6990 6993
+ 7157 1
+ 6990 7026
= 7158 7159
spec 7091 6969 7092
spec 7160 6970 7161
* 6966 7130
* 17 7130
+ 7163 7164
* 6990 6473
* 112 6473
+ 7166 7167
= 7168 1
+ 7155 7164
+ 7157 7167
= 7171 7158
= 7167 1
+ 6327 6965
* 112 51
+ 7175 6989
= 7176 7044
spec 53 17 1066
refl 7174
law 7179
subst 7177 6327 17 7178 7180
* 112 289
+ 7175 311
= 7182 7183
* 127 8
* 127 5
+ 7186 6834
= 7185 7187
all 7188
spec 74 17 1066
spec 7189 51 7190
spec 7184 112 7191
subst 7173 7174 6970 7181 7192
refl 7170
law 7194
subst 7172 7164 6970 7193 7195
+ 1 7167
= 7168 7197
= 7166 1
* 6966 51
* 6966 112
+ 7200 7201
* 6990 51
* 6990 127
+ 7203 7204
= 7205 1
+ 6966 7201
+ 6990 7204
= 7208 7019
= 7204 1
* 6965 112
* 1 7211
* 6989 127
* 5 7213
= 7214 59
* 6989 1
* 112 6834
= 7216 7217
* 7186 1
* 127 59
= 7219 7220
all 7221
spec 86 17 1066
spec 7222 112 7223
spec 7218 112 7224
refl 7212
law 7226
subst 7215 7211 6968 7225 7227
* 6990 1
* 5 7216
= 7229 7230
spec 85 6965 6831
spec 7231 112 7232
subst 7210 7212 6969 7228 7233
refl 7207
law 7235
subst 7209 7201 6969 7234 7236
+ 1 7204
= 7205 7238
spec 53 6966 1066
refl 7202
law 7241
subst 7239 7200 6966 7240 7242
subst 7206 7207 7155 7237 7243
* 6990 289
+ 7203 7229
= 7245 7246
* 7086 8
* 7086 5
* 7086 1
+ 7249 7250
= 7248 7251
all 7252
spec 74 6966 1066
spec 7253 51 7254
spec 7247 112 7255
subst 7199 7202 7155 7244 7256
refl 7165
law 7258
subst 7198 7163 7155 7257 7259
subst 7169 7170 7156 7196 7260
* 7132 1
+ 7229 311
= 7262 7263
* 7087 1
+ 7250 59
= 7265 7266
all 7267
spec 80 6966 1066
spec 7268 17 7269
spec 7264 7130 7270
subst 7154 7165 7156 7261 7271
subst 7154 7156 6983 7162 7272
refl 7151
law 7274
subst 7153 7145 6983 7273 7275
+ 1 7148
= 7149 7277
= 7147 1
* 64 51
* 64 112
+ 7280 7281
* 6987 51
* 6987 127
+ 7283 7284
= 7285 1
+ 64 7281
+ 6987 7284
= 7288 7005
* 6987 1
* 5 70
= 7290 7291
spec 85 5 6831
spec 7292 112 7293
refl 7287
law 7295
subst 7289 7281 6964 7294 7296
+ 1 7284
= 7285 7298
spec 53 64 1066
refl 7282
law 7301
subst 7299 7280 64 7300 7302
subst 7286 7287 7136 7297 7303
* 6987 289
+ 7283 7290
= 7305 7306
* 6965 8
* 6965 5
* 6965 1
+ 7309 7310
= 7308 7311
all 7312
spec 74 64 1066
spec 7313 51 7314
spec 7307 112 7315
subst 7279 7282 7136 7304 7316
refl 7146
law 7318
subst 7278 7144 7136 7317 7319
subst 7150 7151 7137 7276 7320
* 7133 1
+ 7290 7262
= 7322 7323
* 7038 1
+ 7310 59
= 7325 7326
all 7327
spec 80 64 1066
spec 7328 7128 7329
spec 7324 7130 7330
subst 7135 7146 7137 7321 7331
subst 7135 7137 6985 7143 7332
* 7129 356
* 7133 618
= 7335 7322
= 618 1
+ 112 51
spec 6728 51 6729
= 1 6504
= 6504 1
+ 112 0
s 7342
= 6511 193
add0 112
law 7345
refl 7343
law 7347
subst 7344 7342 112 7346 7348
addS 112 0
law 7350
subst 7341 7343 356 7349 7351
refl 7338
law 7353
subst 7340 7338 356 7352 7354
subst 7337 7338 7130 7339 7355
refl 7334
law 7357
subst 7336 356 7130 7356 7358
* 1 618
= 6978 7360
= 6977 1
+ 64 6966
+ 7363 17
+ 6987 6990
+ 7365 1
+ 6987 7019
= 7366 7367
spec 7121 6966 7122
spec 7368 17 7369
= 6977 4000
= 6976 1
* 1 7029
* 5 25
+ 6987 59
= 7374 7375
spec 73 5 6378
spec 7376 6965 7377
= 6976 59
= 6959 1
= 6959 42
= 6834 1427
spec 66 112 1066
spec 7382 17 7383
refl 502
law 7385
subst 7381 406 6965 7384 7386
subst 7380 7038 7029 7047 7387
refl 505
law 7389
subst 7379 502 7029 7388 7390
subst 7372 7373 7363 7378 7391
refl 506
law 7393
subst 7371 505 7363 7392 7394
subst 7362 7364 7129 7370 7395
refl 507
law 7397
subst 7361 506 7129 7396 7398
subst 7127 7334 7131 7359 7399
subst 7127 7131 6985 7333 7400
refl 508
law 7402
subst 7126 507 6985 7401 7403
subst 6981 6986 6975 7125 7404
subst 6980 508 6975 7405 7403
+ 6969 7029
+ 6966 7407
+ 6964 7408
+ 64 7409
+ 17 7410
+ 17 6989
+ 6993 7412
+ 6990 7413
+ 6988 7414
+ 6987 7415
+ 112 7416
= 7417 1
+ 17 7409
+ 64 7419
+ 112 7415
+ 6987 7421
= 7422 7005
= 7421 1
+ 17 7408
+ 6964 7425
+ 112 7414
+ 6988 7427
= 7428 7012
= 7427 1
+ 17 7407
+ 6966 7431
+ 112 7413
+ 6990 7433
= 7434 7019
= 7433 1
+ 6969 7030
+ 112 7412
+ 6993 7438
= 7439 7026
refl 7437
law 7441
subst 7440 7030 6971 7037 7442
+ 112 7026
+ 6993 113
= 7444 7445
spec 7034 6969 7035
spec 7446 7029 7447
subst 7436 7437 6972 7443 7448
refl 7432
law 7450
subst 7435 7431 6972 7449 7451
+ 112 7019
+ 6990 113
= 7453 7454
spec 7034 6966 7035
spec 7455 7407 7456
subst 7430 7432 6973 7452 7457
refl 7426
law 7459
subst 7429 7425 6973 7458 7460
+ 112 7012
+ 6988 113
= 7462 7463
spec 7034 6964 7035
spec 7464 7408 7465
subst 7424 7426 6974 7461 7466
refl 7420
law 7468
subst 7423 7419 6974 7467 7469
+ 112 7005
+ 6987 113
= 7471 7472
spec 7034 64 7035
spec 7473 7409 7474
subst 7418 7420 6975 7470 7475
= 6961 113
= 6960 1
+ 1 1015
+ 51 7479
* 7480 7029
* 5 127
+ 5 7482
+ 51 7483
* 7484 7412
= 7485 1
+ 6964 7155
+ 64 7487
+ 7029 7488
+ 6988 7157
+ 6987 7490
+ 7412 7491
= 7492 1
+ 6969 6965
+ 6966 7494
+ 6964 7495
+ 64 7496
+ 5 7497
+ 6993 6989
+ 6990 7499
+ 6988 7500
+ 6987 7501
+ 17 7502
= 7503 1
+ 5 7496
+ 64 7505
+ 17 7501
+ 6987 7507
= 7508 7005
= 7507 1
+ 5 7495
+ 6964 7511
+ 17 7500
+ 6988 7513
= 7514 7012
= 7513 1
+ 5 7494
+ 6966 7517
+ 17 7499
+ 6990 7519
= 7520 7019
+ 17 7026
+ 6993 25
= 7522 7523
spec 6582 6969 6583
spec 7524 6965 7525
refl 7518
law 7527
subst 7521 7517 7407 7526 7528
+ 17 7019
+ 6990 25
= 7530 7531
spec 6582 6966 6583
spec 7532 7494 7533
subst 7516 7518 7408 7529 7534
refl 7512
law 7536
subst 7515 7511 7408 7535 7537
+ 17 7012
+ 6988 25
= 7539 7540
spec 6582 6964 6583
spec 7541 7495 7542
subst 7510 7512 7409 7538 7543
refl 7506
law 7545
subst 7509 7505 7409 7544 7546
+ 17 7005
+ 6987 25
= 7548 7549
spec 6582 64 6583
spec 7550 7496 7551
subst 7504 7506 7410 7547 7552
+ 6965 7488
+ 5 7554
+ 6989 7491
+ 17 7556
= 7557 25
= 7556 1
+ 6965 7487
+ 64 7560
+ 6989 7490
+ 6987 7562
= 7563 7005
= 7562 1
+ 6965 7155
+ 6964 7566
+ 6989 7157
+ 6988 7568
= 7569 7012
= 7568 1
+ 6965 6969
+ 6966 7572
+ 6989 6993
+ 6990 7574
= 7575 7019
spec 7045 6969 7046
refl 7573
law 7578
subst 7576 7572 7494 7577 7579
+ 6989 7019
+ 6990 7043
= 7581 7582
+ 6156 8
+ 6156 1
+ 5 7585
= 7584 7586
all 7587
spec 34 6965 1066
spec 7588 6966 7589
spec 7583 6969 7590
subst 7571 7573 7495 7580 7591
refl 7567
law 7593
subst 7570 7566 7495 7592 7594
+ 6989 7012
+ 6988 7043
= 7596 7597
spec 7588 6964 7589
spec 7598 7155 7599
subst 7565 7567 7496 7595 7600
refl 7561
law 7602
subst 7564 7560 7496 7601 7603
+ 6989 7005
+ 6987 7043
= 7605 7606
spec 7588 64 7589
spec 7607 7487 7608
subst 7559 7561 7497 7604 7609
refl 7555
law 7611
subst 7558 7554 7497 7610 7612
+ 7412 1
+ 17 7043
= 7614 7615
spec 6230 6965 6231
spec 7616 7488 7617
subst 7493 7555 7498 7613 7618
subst 7493 7498 7410 7553 7619
* 51 7029
* 7479 7029
+ 7621 7622
* 51 7412
* 7483 7412
+ 7624 7625
= 7626 1
+ 7029 7622
+ 7412 7625
= 7629 7614
= 7625 1
+ 6964 6969
+ 7363 7632
+ 6988 6993
+ 7365 7634
= 7635 1
+ 6966 7632
+ 64 7637
+ 6990 7634
+ 6987 7639
= 7640 7005
+ 6990 7012
+ 6988 7019
= 7642 7643
+ 7086 1
+ 5 7645
= 7089 7646
all 7647
spec 34 6966 1066
spec 7648 6964 7649
spec 7644 6969 7650
refl 7638
law 7652
subst 7641 7637 7487 7651 7653
spec 7368 7632 7369
subst 7636 7638 7488 7654 7655
* 1015 7029
+ 7373 7657
* 5 7412
* 7482 7412
+ 7659 7660
= 7661 1
+ 7363 7657
+ 7365 7660
= 7664 7366
= 7660 1
* 1015 5
* 1015 6965
+ 7667 7668
* 7482 17
* 7482 6989
+ 7670 7671
= 7672 1
+ 6964 7668
+ 6988 7671
= 7675 7012
= 7671 1
* 112 6965
* 1 7678
* 127 6989
* 5 7680
= 7681 59
= 7680 1
* 406 112
* 6958 127
= 7685 1427
refl 7684
law 7687
subst 7686 406 6965 7384 7688
= 1 7685
* 6958 1
* 127 311
= 7691 7692
all 6848
spec 86 112 1066
spec 7694 17 7695
spec 7693 112 7696
subst 7690 7684 7678 7697 7688
subst 7683 7684 7211 7689 7698
subst 7683 7211 6968 7225 7699
refl 7679
law 7701
subst 7682 7678 6968 7700 7702
* 7482 1
* 5 6834
= 7704 7705
spec 85 112 6831
spec 7706 6965 7707
subst 7677 7679 6969 7703 7708
refl 7674
law 7710
subst 7676 7668 6969 7709 7711
+ 1 7671
= 7672 7713
= 7670 1
* 1 148
* 5 146
= 7717 59
spec 7382 5 7383
refl 7716
law 7720
subst 7718 148 6963 7719 7721
spec 7706 5 7707
subst 7715 7716 6964 7722 7723
refl 7669
law 7725
subst 7714 7667 6964 7724 7726
subst 7673 7674 7632 7712 7727
* 7482 25
+ 7670 7704
= 7729 7730
* 17 252
* 7732 8
* 7732 5
* 7732 1
+ 7734 7735
= 7733 7736
all 7737
spec 74 1015 1066
spec 7738 5 7739
spec 7731 6965 7740
subst 7666 7669 7632 7728 7741
refl 7663
law 7743
subst 7665 7657 7632 7742 7744
+ 1 7660
= 7661 7746
refl 7658
law 7748
subst 7747 7373 7363 7378 7749
subst 7662 7663 7633 7745 7750
* 7483 1
+ 59 7704
= 7752 7753
spec 79 1015 6404
spec 7754 7029 7755
subst 7631 7658 7633 7751 7756
subst 7631 7633 7488 7656 7757
refl 7628
law 7759
subst 7630 7622 7488 7758 7760
+ 1 7625
= 7626 7762
= 7624 1
* 51 6965
+ 218 7765
* 51 6989
+ 1920 7767
= 7768 1
+ 5 7765
+ 17 7767
= 7771 25
spec 56 6965 1066
refl 7770
law 7774
subst 7772 7765 6965 7773 7775
+ 1 7767
= 7768 7777
spec 56 5 1066
refl 7766
law 7780
subst 7778 218 5 7779 7781
subst 7769 7770 7029 7776 7782
* 51 25
+ 1920 55
= 7784 7785
* 51 8
+ 218 55
= 7787 7788
all 7789
spec 74 51 1066
spec 7790 5 7791
spec 7786 6965 7792
subst 7764 7766 7029 7783 7793
refl 7623
law 7795
subst 7763 7621 7029 7794 7796
subst 7627 7628 7489 7761 7797
* 7484 1
+ 55 7752
= 7799 7800
spec 6496 7479 6497
spec 7801 7029 7802
subst 7486 7623 7489 7798 7803
subst 7486 7489 7410 7620 7804
* 7480 502
* 7484 6959
= 7807 7799
refl 7806
law 7809
subst 7808 502 7029 7388 7810
* 1 6959
= 6960 7812
= 723 1
+ 7479 51
+ 7483 51
= 7816 1
+ 51 1015
+ 1 7818
+ 5 289
+ 51 8
= 7820 7821
spec 34 1 1066
spec 33 51 7823
spec 7822 1015 7824
+ 1015 51
+ 1 7826
+ 7482 51
+ 5 7828
= 7829 8
+ 7482 1
+ 1 7482
= 7831 7832
spec 15 1015 1066
spec 7833 51 7834
refl 7827
law 7836
subst 7830 7826 7818 7835 7837
+ 7483 1
+ 5 7831
= 7839 7840
spec 22 1015 6273
spec 7841 51 7842
subst 7817 7827 7819 7838 7843
subst 7817 7819 7480 7825 7844
s 7479
= 1 7816
+ 7479 0
s 7848
+ 7483 0
s 7850
= 7851 193
add0 7479
law 7853
refl 7849
law 7855
subst 7852 7848 7479 7854 7856
addS 7479 0
law 7858
subst 7817 7849 7846 7857 7859
refl 7815
law 7861
subst 7847 7815 7846 7860 7862
= 723 193
= 625 1
* 7130 1
* 6473 5
= 7867 1
+ 55 311
+ 218 7186
= 7870 1
+ 1 311
+ 5 7186
= 7873 8
spec 7382 1 7383
refl 7872
law 7876
subst 7874 311 1015 7875 7877
+ 1 7186
= 7870 7879
refl 7869
law 7881
subst 7880 55 1 6893 7882
subst 7871 7872 7479 7878 7883
* 6473 1
+ 55 6834
= 7885 7886
spec 6496 112 6497
spec 7887 1 7888
subst 7868 7869 7479 7884 7889
= 625 64
refl 361
law 7892
subst 7891 356 7130 7356 7893
subst 7865 7866 7479 7890 7894
refl 501
law 7896
subst 7864 361 7479 7895 7897
subst 7814 7846 7815 7863 7898
subst 7814 7815 7480 7845 7899
refl 503
law 7901
subst 7813 501 7480 7900 7902
subst 7478 7806 7481 7811 7903
subst 7478 7481 7410 7805 7904
refl 504
law 7906
subst 7477 503 7410 7905 7907
subst 6962 7411 6975 7476 7908
subst 6962 6975 508 7406 7909
gen 7910
gen 7911
gen 7912
gen 7913
mp 513 6957 7914
intro 7915
imp 480 5676
all 7917
imp 7918 89
all 7919
imp 7920 89
imp 204 7921
all 7922
spec 7922 1 1066
spec 92 1 1066
mp 92 7924 7925
intro 7926
imp 360 5676
all 7928
imp 7929 89
all 7930
imp 7931 89
imp 436 7932
imp 7922 7933
all 7934
= 7 0
imp 7936 89
all 7937
imp 7938 89
imp 7939 491
all 7940
imp 7941 89
all 7942
imp 7943 89
imp 97 7944
ind 7922
* 6 112
s 7947
* 7948 1
* 238 0
s 7950
= 7949 7951
imp 7952 89
all 7953
imp 7954 89
imp 7939 7955
all 7956
spec 7942 0 1066
spec 181 1 1066
imp 97 186
imp 236 7960
= 722 17
imp 7962 89
all 7963
imp 7964 89
imp 108 2033
imp 7965 7966
all 7967
spec 125 193 1066
spec 7968 0 7969
spec 7961 1 7970
mp 7939 7971 1066
spec 97 1 1066
mp 97 7972 7973
mp 180 7959 7974
intro 7975
dne 7976
intro 7977
gen 7978
mp 7957 7958 7979
intro 7980
intro 7981
mp 7945 7946 7982
spec 4865 5 4866
mp 102 7984 4868
mp 436 7985 1066
mp 204 1066 7986
= 7 618
imp 7988 89
all 7989
imp 7990 89
* 4342 17
s 7992
= 5686 7993
imp 7994 89
all 7995
imp 7996 89
imp 7991 7997
all 7998
imp 7999 89
all 8000
imp 8001 89
* 441 5
= 8003 5898
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
= 113 112
imp 8010 89
all 8011
imp 8012 89
* 571 5
= 8014 5909
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 5667 8021
imp 5837 8022
imp 4340 8023
imp 4333 8024
imp 3884 4390
imp 302 8026
all 8027
* 742 5
s 5934
= 8029 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 436 8037
imp 4471 8038
imp 8028 8039
imp 4386 8040
all 8041
= 289 576
imp 8043 89
all 8044
imp 8045 89
= 59 747
imp 8047 89
all 8048
imp 8049 89
imp 421 8050
imp 302 8051
all 8052
* 775 5
* 3586 1
s 8055
= 8054 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 436 8063
imp 432 8064
imp 8053 8065
imp 8046 8066
all 8067
all 8068
spec 457 112 1066
spec 8069 17 8070
spec 8042 17 8071
spec 8025 5 8072
mp 417 8073 1066
mp 428 8074 1066
spec 92 17 1066
mp 8013 8075 8076
mp 797 8077 1066
= 7 620
imp 8079 89
all 8080
imp 8081 89
* 6039 17
s 8083
= 6071 8084
imp 8085 89
all 8086
imp 8087 89
imp 8082 8088
all 8089
imp 8090 89
all 8091
imp 8092 89
= 7 846
imp 8094 89
all 8095
imp 8096 89
* 4615 1
* 4646 17
s 8099
= 8098 8100
imp 8101 89
all 8102
imp 8103 89
imp 8097 8104
all 8105
imp 8106 89
all 8107
imp 8108 89
* 127 8084
+ 8110 17
* 6039 8111
s 8112
= 6071 8113
imp 8114 89
all 8115
imp 8116 89
imp 8082 8117
all 8118
* 17 5898
+ 8120 1
spec 8107 8121 1066
* 775 1
= 8123 5
imp 8124 89
all 8125
imp 8126 89
s 6148
* 5735 8128
* 112 8128
+ 8130 5
* 4342 8131
s 8132
= 1 8113
* 6039 1
s 8135
* 127 8136
+ 8137 1
* 6039 8138
s 8139
* 6041 8136
= 8140 8141
* 4646 1
s 8143
* 5 8144
+ 8145 1
* 4646 8146
s 8147
* 4646 5
s 8149
* 8150 8144
= 8148 8151
all 8152
spec 468 4342 1066
spec 8153 112 8154
spec 8142 5 8155
refl 8133
law 8157
subst 8134 8133 8129 8156 8158
= 1 127
imp 8160 89
* 6041 8084
= 6071 8162
imp 8163 89
all 8164
imp 8165 89
* 4646 252
s 8167
= 8123 8168
imp 8169 89
all 8170
imp 8171 89
* 8168 5
= 8123 8173
imp 8174 89
all 8175
imp 8176 89
imp 8172 8177
= 5991 17
imp 8179 89
all 8180
imp 8181 89
= 5991 69
imp 8183 89
all 8184
imp 8185 89
imp 8182 8186
all 8187
* 193 569
s 8189
spec 322 8190 1066
spec 8188 5735 8191
spec 8178 8128 8192
= 7 252
imp 8194 89
all 8195
imp 8196 89
= 8098 8168
imp 8198 89
all 8199
imp 8200 89
imp 6068 8201
spec 8202 1 1066
spec 209 127 5619
spec 325 1 1066
spec 324 127 8205
mp 8082 8206 1066
mp 3738 8204 8207
mp 8161 8208 1066
mp 8197 8203 8209
mp 6075 8193 8210
mp 8166 1066 8211
intro 8212
* 4646 112
s 8214
* 8168 8215
= 8098 8216
imp 8217 89
all 8218
imp 8219 89
subst 1397 1 127 1066 1417
* 846 747
s 8222
* 8223 1
= 8224 5
imp 8225 89
all 8226
imp 8227 89
* 8128 5735
= 1 8162
* 6041 1
* 1 6041
= 8231 8232
spec 66 5735 1066
spec 8233 8128 8234
refl 8129
law 8236
subst 8230 8129 8229 8235 8237
* 3556 1
= 8239 8084
imp 8240 89
all 8241
imp 8242 89
= 8224 8215
imp 8244 89
all 8245
imp 8246 89
* 8215 5
= 8224 8248
imp 8249 89
all 8250
imp 8251 89
imp 8247 8252
* 1173 780
s 8254
* 8255 1
= 8256 17
imp 8257 89
all 8258
imp 8259 89
= 8256 69
imp 8261 89
all 8262
imp 8263 89
imp 8260 8264
all 8265
spec 322 3527 1066
spec 8266 8128 8267
spec 8253 5735 8268
* 3527 17
= 8270 8128
spec 8241 17 1066
mp 8271 8272 1066
intro 8273
mp 8243 8269 8274
subst 8228 8229 8129 8238 8275
subst 8220 127 1 8221 8276
mp 8166 1066 8277
intro 8278
mp 8161 8213 8279
intro 8280
dne 8281
subst 8127 8129 8133 8159 8282
intro 8283
gen 8284
mp 8119 8122 8285
intro 8286
mp 8109 1066 8287
intro 8288
gen 8289
mp 8006 1066 8290
intro 8291
dne 8292
mp 8093 1066 8293
intro 8294
gen 8295
mp 8009 8078 8296
intro 8297
dne 8298
mp 8002 1066 8299
intro 8300
gen 8301
mp 7920 7987 8302
intro 8303
dne 8304
intro 8305
intro 8306
gen 8307
mp 7935 7983 8308
mp 7923 7927 8309
intro 8310
intro 8311
gen 8312
gen 8313
mp 500 7916 8314
intro 8315
s 148
* 17 8317
+ 8318 5
* 112 8319
s 8320
= 8321 1
* 17 17
* 5 8323
* 1 8324
+ 2454 6987
+ 8325 8326
+ 51 8327
s 406
* 8329 8317
= 1 8330
= 8330 1
+ 51 6987
+ 51 2454
* 8333 8334
+ 51 6965
+ 51 6963
* 8336 8337
= 8338 1
+ 8325 6987
+ 8334 8340
* 5 6968
+ 8342 6965
+ 8337 8343
= 8344 1
+ 2454 8340
+ 51 8346
+ 6963 8343
+ 51 8348
= 8349 289
+ 8342 1
+ 6963 8351
+ 6963 1
+ 8342 8353
= 8352 8354
+ 2640 8
+ 2640 1
+ 5 8357
= 8356 8358
all 8359
spec 34 2454 1066
spec 8360 8325 8361
spec 8355 6987 8362
refl 8347
law 8364
subst 8350 8346 8327 8363 8365
+ 8337 1
+ 51 8353
= 8367 8368
+ 6492 1
= 8370 7821
all 8371
spec 23 51 1066
spec 8372 2454 8373
spec 8369 8340 8374
subst 8345 8347 8328 8366 8375
* 51 8334
* 6987 8334
+ 8377 8378
* 51 8337
* 6965 8337
+ 8380 8381
= 8382 1
+ 8334 8378
+ 8337 8381
= 8385 8367
= 8381 1
+ 6987 8325
+ 6965 1
+ 1 6965
= 8389 8390
spec 15 6987 1066
spec 8391 8325 8392
* 6987 2454
+ 7283 8394
* 6965 51
* 6965 6963
+ 8396 8397
= 8398 1
+ 6987 8394
+ 6965 8397
= 8401 8389
= 8397 1
* 1 8323
* 5 8404
* 5 6967
* 17 8406
= 8407 1
* 64 8323
spec 7292 8323 7293
* 59 8323
* 69 6967
* 1 6967
= 8412 8413
= 70 2454
spec 66 5 1066
spec 8415 1 8416
refl 8411
law 8418
subst 8414 59 64 8417 8419
= 1 8412
* 148 1
* 112 59
= 8422 8423
all 8424
spec 86 5 1066
spec 8425 1 8426
spec 84 8323 8427
subst 8421 8411 8405 8428 8419
subst 8408 8411 8409 8420 8429
subst 8408 8409 8325 8410 8430
* 17 2454
* 5 8432
* 112 6963
* 17 8434
= 8435 70
= 8434 1
* 2454 17
* 6963 1
* 5 311
= 8439 8440
spec 85 17 6831
spec 8441 17 8442
* 70 17
* 148 112
= 8445 1015
= 311 1015
spec 66 17 1066
spec 8447 1 8448
refl 8444
law 8450
subst 8446 70 2454 8449 8451
= 1 8445
spec 7222 1 7223
spec 8424 17 8454
subst 8453 8444 8432 8455 8451
subst 8437 8444 8438 8452 8456
subst 8437 8438 8404 8443 8457
refl 8433
law 8459
subst 8436 8432 8404 8458 8460
* 17 311
= 7310 8462
spec 8425 17 8426
spec 8463 2454 8464
subst 8403 8433 8405 8461 8465
subst 8403 8405 8325 8431 8466
refl 8400
law 8468
subst 8402 8394 8325 8467 8469
+ 1 8397
= 8398 8471
spec 53 6987 1066
refl 8395
law 8474
subst 8472 7283 6987 8473 8475
subst 8399 8400 8388 8470 8476
* 6965 289
+ 8396 7310
= 8478 8479
* 6989 8
* 6989 5
+ 8482 7216
= 8481 8483
all 8484
spec 74 6987 1066
spec 8485 51 8486
spec 8480 2454 8487
subst 8387 8395 8388 8477 8488
subst 8387 8388 8340 8393 8489
refl 8384
law 8491
subst 8386 8378 8340 8490 8492
+ 1 8381
= 8382 8494
= 8380 1
* 51 51
* 51 2454
+ 8497 8498
* 51 6963
+ 8497 8500
= 8501 1
+ 51 8498
+ 51 8500
= 8504 289
spec 56 2454 1066
refl 8503
law 8507
subst 8505 8498 2454 8506 8508
+ 1 8500
= 8501 8510
spec 56 51 1066
refl 8499
law 8513
subst 8511 8497 51 8512 8514
subst 8502 8503 8334 8509 8515
* 51 289
+ 8497 55
= 8517 8518
spec 7790 51 7791
spec 8519 2454 8520
subst 8496 8499 8334 8516 8521
refl 8379
law 8523
subst 8495 8377 8334 8522 8524
subst 8383 8384 8341 8493 8525
* 8336 1
+ 55 7310
= 8527 8528
spec 6496 6987 6497
spec 8529 8334 8530
subst 8339 8379 8341 8526 8531
subst 8339 8341 8328 8376 8532
* 8333 459
* 8336 8317
= 8535 8527
= 8317 1
+ 2454 51
+ 1 6963
= 8353 8539
spec 15 2454 1066
spec 8540 51 8541
s 2454
+ 6963 51
= 1 8544
= 8544 1
+ 2454 0
s 8547
+ 6963 0
s 8549
= 8550 193
add0 2454
law 8552
refl 8548
law 8554
subst 8551 8547 2454 8553 8555
addS 2454 0
law 8557
subst 8546 8548 8543 8556 8558
refl 8538
law 8560
subst 8545 8538 8543 8559 8561
= 8317 193
refl 459
law 8564
subst 8563 70 2454 8449 8565
subst 8537 8543 8538 8562 8566
subst 8537 8538 8334 8542 8567
refl 8534
law 8569
subst 8536 459 8334 8568 8570
* 1 8317
= 8330 8572
= 8329 1
+ 6987 51
spec 8391 51 8392
s 6987
+ 6965 51
= 1 8578
= 8578 1
+ 6987 0
s 8581
+ 6965 0
s 8583
= 8584 193
add0 6987
law 8586
refl 8582
law 8588
subst 8585 8581 6987 8587 8589
addS 6987 0
law 8591
subst 8580 8582 8577 8590 8592
refl 8575
law 8594
subst 8579 8575 8577 8593 8595
= 8329 193
spec 8447 5 8448
refl 464
law 8599
subst 8597 69 6987 8598 8600
subst 8574 8577 8575 8596 8601
subst 8574 8575 8333 8576 8602
refl 465
law 8604
subst 8573 464 8333 8603 8605
subst 8332 8534 8335 8571 8606
subst 8332 8335 8328 8533 8607
subst 8331 465 8328 8608 8605
+ 8327 51
+ 6963 6965
+ 8342 8611
+ 8612 51
= 8613 1
+ 51 8326
+ 8325 8615
+ 8342 289
+ 51 8351
= 8617 8618
* 17 6992
+ 8620 8
+ 8620 1
+ 5 8622
= 8621 8623
all 8624
spec 34 8325 1066
spec 8625 51 8626
spec 8619 8326 8627
+ 8326 51
+ 8325 8629
+ 8611 51
+ 8342 8631
= 8632 8351
= 8631 1
+ 2454 8333
+ 6963 289
= 8636 8368
spec 8360 51 8361
spec 8637 6987 8638
+ 2454 8575
+ 6963 8578
= 8641 8353
refl 8640
law 8643
subst 8642 8575 8333 8576 8644
+ 8611 1
+ 6963 8389
= 8646 8647
+ 2640 5
+ 8649 1
= 8650 8356
all 8651
spec 23 2454 1066
spec 8652 6987 8653
spec 8648 51 8654
subst 8634 8640 8635 8645 8655
subst 8634 8635 8615 8639 8656
refl 8630
law 8658
subst 8633 8629 8615 8657 8659
+ 8612 1
+ 8342 8646
= 8661 8662
+ 8620 5
+ 8664 1
= 8665 8621
all 8666
spec 23 8325 1066
spec 8667 8326 8668
spec 8663 51 8669
subst 8614 8630 8616 8660 8670
subst 8614 8616 8328 8628 8671
s 8327
= 1 8613
+ 8327 0
s 8675
+ 8612 0
s 8677
= 8678 193
add0 8327
law 8680
refl 8676
law 8682
subst 8679 8675 8327 8681 8683
addS 8327 0
law 8685
subst 8614 8676 8673 8684 8686
refl 8610
law 8688
subst 8674 8610 8673 8687 8689
= 8321 193
= 8320 1
* 1 6987
+ 8693 5
+ 1 8694
* 17 8695
* 5 6965
+ 8697 17
+ 5 8698
* 112 8699
= 8700 1
* 17 8694
+ 70 8702
* 112 8698
+ 148 8704
= 8705 1
+ 2454 8702
+ 6963 8704
= 8708 8353
= 8704 1
* 17 8693
+ 8711 69
* 112 8697
+ 8713 406
= 8714 1
+ 8325 69
+ 8342 406
= 8717 8351
refl 8716
law 8719
subst 8718 69 6987 8598 8720
+ 1 406
= 8714 8722
= 8713 1
* 17 6987
* 1 8725
* 5 7678
= 8727 59
= 7678 1
* 6987 17
spec 8463 17 8464
* 69 17
= 7684 1015
refl 8732
law 8734
subst 8733 69 6987 8598 8735
= 1 7684
* 406 1
* 112 70
= 8738 8739
spec 7222 5 7223
spec 8740 17 8741
subst 8737 8732 8725 8742 8735
subst 8729 8732 8730 8736 8743
subst 8729 8730 8324 8731 8744
refl 8726
law 8746
subst 8728 8725 8324 8745 8747
* 2454 6987
spec 8441 6987 8442
* 70 6987
* 148 6965
= 8752 6966
refl 8751
law 8754
subst 8753 70 2454 8449 8755
= 1 8752
spec 8424 6987 8454
subst 8757 8751 8711 8758 8755
subst 8724 8751 8749 8756 8759
subst 8724 8749 8726 8750 8760
subst 8724 8726 8325 8748 8761
refl 8712
law 8763
subst 8723 8711 8325 8762 8764
subst 8715 8716 8340 8721 8765
+ 8697 1
* 112 8767
+ 8713 311
= 8768 8769
spec 7189 8693 7190
spec 8770 5 8771
subst 8710 8712 8340 8766 8772
refl 8707
law 8774
subst 8709 8702 8340 8773 8775
+ 1 8704
= 8705 8777
refl 8703
law 8779
subst 8778 70 2454 8449 8780
subst 8706 8707 8346 8776 8781
spec 7189 1 7190
spec 6340 8694 8783
subst 8701 8703 8346 8782 8784
subst 8701 8346 8327 8363 8785
= 8320 311
= 8319 1
+ 8694 1
+ 8698 5
= 8790 1
+ 8693 13
+ 8697 8
+ 5 8767
= 8793 8794
* 17 6989
+ 8796 8
+ 8796 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8693 1066
spec 8801 1 8802
spec 8795 5 8803
+ 8693 8
+ 8697 18
= 8806 8767
refl 8805
law 8808
subst 8807 8 13 6540 8809
+ 8698 1
+ 8697 25
= 8811 8812
+ 8796 5
+ 8814 1
= 8815 8797
all 8816
spec 23 8693 1066
spec 8817 5 8818
spec 8813 1 8819
subst 8791 8805 8792 8810 8820
subst 8791 8792 8695 8804 8821
= 8319 13
= 8318 1
* 5 8334
* 17 8337
= 8826 1
+ 5 8693
spec 5645 8693 5646
* 5 2454
+ 6324 8830
* 17 6963
+ 6327 8832
= 8833 1
+ 5 8830
+ 17 8832
= 8836 25
= 8832 1
* 64 17
spec 7292 17 7293
* 59 17
* 69 112
= 8842 1015
refl 8841
law 8844
subst 8843 59 64 8417 8845
= 1 8842
spec 84 17 8427
subst 8847 8841 8830 8848 8845
subst 8838 8841 8839 8846 8849
subst 8838 8839 8693 8840 8850
refl 8835
law 8852
subst 8837 8830 8693 8851 8853
+ 1 8832
= 8833 8855
refl 8831
law 8857
subst 8856 6324 5 6350 8858
subst 8834 8835 8828 8854 8859
spec 6357 2454 6358
subst 8827 8831 8828 8860 8861
subst 8827 8828 8694 8829 8862
= 8318 70
refl 460
law 8865
subst 8864 459 8334 8568 8866
subst 8824 8825 8694 8863 8867
refl 461
law 8869
subst 8823 460 8694 8868 8870
subst 8788 8789 8695 8822 8871
refl 462
law 8873
subst 8787 461 8695 8872 8874
subst 8692 8696 8327 8786 8875
refl 463
law 8877
subst 8691 462 8327 8876 8878
subst 8322 8673 8610 8690 8879
subst 8322 8610 8328 8672 8880
subst 8322 8328 465 8609 8881
gen 8882
gen 8883
gen 8884
mp 469 8316 8885
intro 8886
* 2891 5
* 3527 1
s 8889
= 8888 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 58 252
imp 8898 89
all 8899
spec 4339 193 1066
spec 293 1 1066
mp 293 8901 8902
= 113 127
imp 8904 89
all 8905
imp 8906 89
imp 692 186
imp 4186 8908
spec 7968 17 7969
spec 8909 112 8910
+ 193 5
= 8912 17
spec 478 5 1066
+ 6 17
= 8915 1
+ 51 13
+ 168 5
= 1 8918
= 8918 1
+ 51 17
+ 8921 5
= 8922 1
+ 51 18
= 8924 289
refl 7821
law 8926
subst 8925 8 13 6540 8927
+ 8921 1
+ 51 25
= 8929 8930
spec 8372 5 8373
spec 8931 1 8932
subst 8923 7821 8917 8928 8933
= 8918 13
= 168 1
+ 5 51
spec 5645 51 5646
+ 17 51
= 1 8939
= 8939 1
+ 5 0
s 8942
+ 17 0
s 8944
= 8945 193
add0 5
law 8947
refl 8943
law 8949
subst 8946 8942 5 8948 8950
addS 5 0
law 8952
subst 8941 8943 6 8951 8953
refl 8937
law 8955
subst 8940 8937 6 8954 8956
subst 8936 8937 6492 8938 8957
refl 7
law 8959
subst 8935 6 6492 8958 8960
subst 8920 8370 8917 8934 8961
subst 8919 7 8917 8962 8960
+ 289 5
spec 8372 1 8373
spec 8371 5 8965
= 8915 42
= 6 1
+ 1 51
spec 15 1 1066
spec 14 51 8970
= 1 8937
= 8937 1
+ 1 0
s 8974
= 8943 193
add0 1
law 8977
refl 8975
law 8979
subst 8976 8974 1 8978 8980
addS 1 0
law 8982
subst 8973 8975 193 8981 8983
refl 8969
law 8985
subst 8972 8969 193 8984 8986
subst 8968 8969 289 8971 8987
refl 8912
law 8989
subst 8967 193 289 8988 8990
subst 8916 8964 8917 8966 8991
subst 8916 8917 7 8963 8992
subst 8916 7 17 1066 8993
mp 8913 8914 8994
intro 8995
mp 480 8911 8996
mp 8907 8997 1066
mp 5667 8903 8998
* 4493 5
s 8239
= 9000 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
* 2891 1
* 2890 2890
* 2890 9010
s 9011
= 9009 9012
imp 9013 89
all 9014
= 289 2890
imp 9016 89
all 9017
imp 9018 89
spec 404 437 1066
= 289 625
imp 9021 89
all 9022
imp 9023 89
imp 302 9024
imp 5845 9025
spec 309 168 1066
spec 9026 252 9027
mp 5841 9028 5876
mp 4386 9029 1066
mp 9019 9020 9030
* 620 747
s 9032
* 9033 5
s 8224
= 9034 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
* 618 17
* 618 4492
* 9043 9044
+ 9045 5
* 4493 9046
= 9047 9001
imp 9048 89
all 9049
imp 9050 89
* 356 5
* 356 2890
* 9052 9053
+ 9054 1
spec 9040 9055 1066
* 2891 9055
* 3527 9054
s 9058
= 9057 9059
spec 9049 9054 1066
= 9047 1
* 2891 9054
+ 9063 9009
* 4493 9045
+ 9065 9000
= 9066 1
+ 9063 9012
* 4492 4492
* 4492 9069
s 9070
+ 9065 9071
= 9072 1
* 570 9054
s 9074
+ 9063 9075
* 3465 9045
s 9077
+ 9065 9078
= 9079 1
+ 2891 570
* 9081 9054
s 9082
+ 4493 3465
* 9084 9045
s 9085
* 1 9045
s 9087
= 9086 9088
= 1 3556
= 3556 1
+ 356 168
* 9092 569
s 9093
+ 618 356
* 9095 576
s 9096
= 9097 1
+ 2890 570
s 9099
= 1 9084
+ 4493 1
+ 4492 1
s 9103
= 9102 9104
spec 11 2890 1066
spec 9105 570 9106
refl 9081
law 9108
subst 9101 9081 9100 9107 9109
= 9097 193
* 9095 1
+ 628 361
= 9112 9113
+ 620 5
* 9115 1
+ 5095 59
= 9116 9117
all 9118
spec 80 356 1066
spec 9119 168 9120
spec 9114 569 9121
refl 9094
law 9123
subst 9111 9093 9099 9122 9124
subst 9098 9100 9081 9110 9125
s 1658
= 3556 9127
+ 356 17
s 9129
= 1 9095
addS 356 17
law 9132
refl 9092
law 9134
subst 9131 9092 9130 9133 9135
= 620 193
+ 618 112
= 1 9138
refl 9129
law 9140
subst 9139 9129 127 1066 9141
refl 618
law 9143
subst 9137 127 9129 9142 9144
subst 6503 9130 9092 9136 9145
refl 3527
law 9147
subst 9128 618 9092 9146 9148
subst 9091 9094 9081 9126 9149
subst 9090 3527 9081 9150 9148
refl 9083
law 9152
subst 9089 9081 3527 9151 9153
+ 9063 9074
s 9155
+ 9065 9077
s 9157
= 9158 193
= 1 9085
* 9084 1
* 4493 1
* 3465 1
+ 9162 9163
= 9161 9164
+ 9033 5
* 9166 1
* 9033 1
+ 9168 59
= 9167 9169
all 9170
spec 80 2891 1066
spec 9171 570 9172
spec 9165 9054 9173
refl 9082
law 9175
subst 9160 9082 9155 9174 9176
refl 9156
law 9178
subst 9159 9155 9082 9177 9179
addS 9063 9074
law 9181
subst 9080 9156 9083 9180 9182
subst 9080 9083 9059 9154 9183
+ 9065 193
= 9072 9185
= 1 9077
= 9077 1
* 168 9052
* 569 9053
* 9189 9190
* 576 9044
* 1 9192
= 9193 9070
* 356 9043
= 1 9195
= 9195 1
* 168 5
* 356 9198
* 356 17
* 618 9200
= 9201 628
refl 9199
law 9203
subst 9202 9198 569 1066 9204
+ 8697 6963
+ 6987 9206
+ 5 9207
= 1 9201
= 9201 1
+ 5 6987
* 7130 9211
* 6473 6970
= 9213 1
+ 9211 9206
+ 6970 1
+ 17 8389
= 9216 9217
spec 6230 6987 6231
spec 9218 9206 9219
* 51 9211
* 112 9211
+ 9221 9222
* 51 6970
* 127 6970
+ 9224 9225
= 9226 1
+ 9211 9222
+ 6970 9225
= 9229 9216
= 9225 1
+ 6963 8697
+ 1 2640
= 8357 9233
spec 15 6963 1066
spec 9234 8697 9235
* 112 6987
+ 148 9237
* 127 6965
+ 146 9239
= 9240 1
+ 6963 9237
+ 2640 9239
= 9243 8357
= 9239 1
* 5 406
* 17 6958
= 9247 70
refl 9246
law 9249
subst 9248 406 6965 7384 9250
* 6963 17
* 2640 1
* 17 6834
= 9253 9254
spec 8425 112 8426
spec 9255 17 9256
* 148 17
* 146 112
= 9259 1015
refl 9258
law 9261
subst 9260 148 6963 7719 9262
= 1 9259
* 146 1
* 127 70
= 9265 9266
spec 7694 5 7695
spec 9267 17 9268
subst 9264 9258 9237 9269 9262
subst 9245 9258 9252 9263 9270
subst 9245 9252 9246 9257 9271
subst 9245 9246 8697 9251 9272
refl 9242
law 9274
subst 9244 9237 8697 9273 9275
+ 1 9239
= 9240 9277
refl 9238
law 9279
subst 9278 148 6963 7719 9280
subst 9241 9242 9232 9276 9281
* 127 25
+ 146 6834
= 9283 9284
* 252 8
+ 6836 6489
= 9286 9287
all 9288
spec 74 112 1066
spec 9289 5 9290
spec 9285 6987 9291
subst 9231 9238 9232 9282 9292
subst 9231 9232 9206 9236 9293
refl 9228
law 9295
subst 9230 9222 9206 9294 9296
+ 1 9225
= 9226 9298
= 9224 1
* 51 6987
+ 218 9301
+ 1920 7765
= 9303 1
+ 5 9301
+ 17 7765
= 9306 25
spec 56 6987 1066
refl 9305
law 9309
subst 9307 9301 6987 9308 9310
+ 1 7765
= 9303 9312
refl 9302
law 9314
subst 9313 218 5 7779 9315
subst 9304 9305 9211 9311 9316
spec 7786 6987 7792
subst 9300 9302 9211 9317 9318
refl 9223
law 9320
subst 9299 9221 9211 9319 9321
subst 9227 9228 9215 9297 9322
spec 7887 9211 7888
subst 9214 9223 9215 9323 9324
subst 9214 9215 9208 9220 9325
* 7130 9198
* 6473 9200
= 9328 7885
= 9200 1
* 8921 5
* 7130 17
= 9332 1
+ 218 69
+ 1920 406
= 9335 1
+ 5 69
+ 17 406
= 9338 25
refl 9337
law 9340
subst 9339 69 6987 8598 9341
= 9335 8722
refl 9334
law 9344
subst 9343 218 5 7779 9345
subst 9336 9337 9211 9342 9346
= 7866 7869
spec 6496 17 6497
spec 9348 5 9349
subst 9333 9334 9211 9347 9350
= 9200 2454
= 356 1
spec 4001 51 4002
= 1 7338
= 7338 1
= 7343 193
add0 17
law 9358
refl 8945
law 9360
subst 9357 8944 17 9359 9361
addS 17 0
law 9363
subst 9356 8945 168 9362 9364
refl 8939
law 9366
subst 9355 8939 168 9365 9367
subst 9353 8939 8921 9354 9368
refl 9198
law 9370
subst 9352 168 8921 9369 9371
subst 9330 9331 9211 9351 9372
refl 9327
law 9374
subst 9329 9198 9211 9373 9375
* 1 9200
= 9201 9377
subst 9378 356 7130 7356 9204
subst 9210 9327 9212 9376 9379
subst 9210 9212 9208 9326 9380
subst 9209 9199 9208 9381 9204
+ 5 6963
* 8921 9383
+ 17 2640
* 7130 9385
= 9386 1
+ 6987 8697
+ 9383 9388
+ 6965 8796
+ 9385 9390
= 9391 1
+ 6963 9388
+ 5 9393
+ 2640 9390
+ 17 9395
= 9396 25
= 9395 1
+ 6987 9232
+ 2640 8796
+ 6965 9400
= 9401 8389
refl 9399
law 9403
subst 9402 9232 9206 9236 9404
+ 2640 8389
+ 6965 8357
= 9406 9407
+ 854 8
+ 854 1
+ 5 9410
= 9409 9411
all 9412
spec 34 6963 1066
spec 9413 6987 9414
spec 9408 8697 9415
subst 9398 9399 9207 9405 9416
refl 9394
law 9418
subst 9397 9393 9207 9417 9419
+ 9385 1
+ 17 8357
= 9421 9422
spec 6230 6963 6231
spec 9423 9388 9424
subst 9392 9394 9208 9420 9425
* 51 9383
* 17 9383
+ 9427 9428
* 51 9385
* 112 9385
+ 9430 9431
= 9432 1
+ 9383 9428
+ 9385 9431
= 9435 9421
= 9431 1
+ 69 8832
* 112 2640
+ 406 9439
= 9440 1
+ 6987 8832
+ 6965 9439
= 9443 8389
= 9439 1
* 6987 112
spec 8463 112 8464
* 406 127
= 9448 1427
refl 8842
law 9450
subst 9449 69 6987 8598 9451
= 1 9448
spec 8740 112 8741
subst 9453 8842 8832 9454 9451
subst 9445 8842 9446 9452 9455
subst 9445 9446 8697 9447 9456
refl 9442
law 9458
subst 9444 8832 8697 9457 9459
+ 1 9439
= 9440 9461
refl 9438
law 9463
subst 9462 69 6987 8598 9464
subst 9441 9442 9388 9460 9465
* 112 25
+ 406 311
= 9467 9468
spec 7189 5 7190
spec 9469 6963 9470
subst 9437 9438 9388 9466 9471
refl 9434
law 9473
subst 9436 9428 9388 9472 9474
+ 1 9431
= 9432 9476
= 9430 1
+ 218 8500
* 51 2640
+ 1920 9480
= 9481 1
+ 5 8500
+ 17 9480
= 9484 25
spec 56 6963 1066
refl 9483
law 9487
subst 9485 8500 6963 9486 9488
+ 1 9480
= 9481 9490
refl 9479
law 9492
subst 9491 218 5 7779 9493
subst 9482 9483 9383 9489 9494
spec 7786 6963 7792
subst 9478 9479 9383 9495 9496
refl 9429
law 9498
subst 9477 9427 9383 9497 9499
subst 9433 9434 9389 9475 9500
spec 9348 9383 9349
subst 9387 9429 9389 9501 9502
subst 9387 9389 9208 9426 9503
* 8921 9052
* 7130 9043
= 9506 7866
= 9043 1
* 7130 5
* 6473 17
= 9510 1
+ 218 148
+ 1920 146
= 9513 1
+ 5 148
+ 17 146
= 9516 25
refl 9515
law 9518
subst 9517 148 6963 7719 9519
+ 1 146
= 9513 9521
refl 9512
law 9523
subst 9522 218 5 7779 9524
subst 9514 9515 9383 9520 9525
spec 7887 5 7888
subst 9511 9512 9383 9526 9527
= 9043 2454
refl 9052
law 9530
subst 9529 356 7130 7356 9531
subst 9508 9509 9383 9528 9532
refl 9505
law 9534
subst 9507 9052 9383 9533 9535
* 1 9043
= 9195 9537
refl 9189
law 9539
subst 9538 168 8921 9369 9540
subst 9197 9505 9384 9536 9541
subst 9197 9384 9208 9504 9542
subst 9197 9208 9199 9382 9543
subst 9197 9199 2890 9205 9544
subst 9196 9189 2890 9545 9540
* 4492 1
= 9547 9070
= 1 9192
= 9192 1
* 569 356
* 9551 2890
* 576 618
* 9553 4492
* 1 4492
= 9554 9555
* 576 1
= 9557 1658
spec 66 569 1066
spec 9558 356 9559
refl 9552
law 9561
subst 9556 9551 2890 9560 9562
= 1 9554
* 9553 1
* 576 628
= 9565 9566
* 747 5
* 9568 1
* 747 59
= 9569 9570
all 9571
spec 86 569 1066
spec 9572 356 9573
spec 9567 2890 9574
subst 9564 9552 9190 9575 9562
subst 9550 9552 9010 9563 9576
refl 9190
law 9578
subst 9549 9190 9010 9577 9579
refl 9011
law 9581
subst 9548 9010 9190 9580 9582
subst 9194 2890 9189 9546 9583
* 9043 1
* 3465 9585
* 9195 9557
= 9586 9587
* 3511 59
* 747 1
* 625 9590
= 9589 9591
all 9592
* 1834 59
* 988 70
= 9594 9595
all 9596
all 9597
spec 412 168 1066
spec 9598 569 9599
spec 9593 9052 9600
spec 9588 9053 9601
subst 9188 9191 9011 9584 9602
refl 9074
law 9604
subst 9187 9074 9011 9603 9605
refl 9068
law 9607
subst 9186 9011 9074 9606 9608
subst 9073 9076 9059 9184 9609
+ 9065 1
= 9066 9611
refl 9064
law 9613
subst 9612 9009 9012 1066 9614
subst 9067 9068 9059 9610 9615
+ 9045 1
* 4493 9617
+ 9065 9162
= 9618 9619
* 9033 8
+ 9034 9168
= 9621 9622
all 9623
spec 74 2891 1066
spec 9624 9054 9625
spec 9620 1 9626
subst 9062 9064 9059 9616 9627
mp 9060 9061 9628
intro 9629
mp 9051 9056 9630
intro 9631
mp 9042 1066 9632
intro 9633
gen 9634
mp 9015 9031 9635
intro 9636
dne 9637
mp 9008 1066 9638
intro 9639
gen 9640
mp 8900 8999 9641
intro 9642
dne 9643
mp 8897 1066 9644
intro 9645
gen 9646
mp 435 1066 9647
intro 9648
dne 9649
intro 9650
intro 9651
intro 9652
intro 9653
gen 9654
gen 9655
gen 9656
gen 9657
mp 458 8887 9658
intro 9659
* 6958 69
= 9661 1
* 112 83
* 112 69
* 127 9664
= 9665 1
* 112 7291
* 146 148
= 1 9668
spec 9267 70 9268
refl 408
law 9671
subst 9669 408 9667 9670 9672
= 9665 6834
= 9664 1
* 17 148
= 1 9676
= 9676 1
= 9676 70
refl 7291
law 9680
subst 9679 70 2454 8449 9681
subst 9678 8830 8693 8851 9682
subst 9677 7291 8693 9683 9681
* 17 64
= 9237 1
* 1 69
= 9246 59
refl 9687
law 9689
subst 9688 69 6987 8598 9690
* 2454 5
spec 8441 5 8442
* 70 5
= 9258 2454
refl 9694
law 9696
subst 9695 70 2454 8449 9697
= 1 9258
spec 8424 5 8454
subst 9699 9694 9685 9700 9697
subst 9686 9694 9692 9698 9701
subst 9686 9692 9687 9693 9702
subst 9686 9687 8693 9691 9703
= 9664 311
refl 83
law 9706
subst 9705 59 64 8417 9707
subst 9675 9685 8693 9704 9708
subst 9675 8693 7291 9684 9709
refl 9663
law 9711
subst 9674 83 7291 9710 9712
subst 9666 9667 408 9673 9713
spec 7693 59 7696
subst 9662 9663 408 9714 9715
gen 9716
gen 9717
gen 9718
gen 9719
mp 413 9660 9720
intro 9721
spec 395 1 1066
mp 302 9723 1066
* 168 1
* 17 8323
s 9726
= 9725 9727
imp 9728 89
all 9729
imp 9730 89
s 59
* 6 9732
= 9733 399
spec 9729 9732 1066
s 64
* 193 9736
* 1 1
* 1 9738
s 9739
= 9737 9740
subst 3155 5 193 1066 3157
* 6 5
s 9743
* 3139 9744
= 9745 1
+ 9738 9739
+ 9738 9747
+ 9738 9748
+ 1 9749
+ 1 9750
+ 1 9751
+ 51 9752
+ 51 9753
* 193 193
* 193 9755
s 9756
* 6 6
* 6 9758
s 9759
= 1 9760
= 9760 1
+ 9753 51
+ 397 398
+ 397 9764
+ 397 9765
+ 5 9766
+ 5 9767
+ 5 9768
+ 51 9769
+ 9770 51
= 9771 1
+ 9752 51
+ 51 9773
+ 9769 51
+ 51 9775
= 9776 289
= 9775 1
+ 51 9751
+ 1 9779
spec 7822 9751 7824
+ 9751 51
+ 1 9782
+ 9768 51
+ 5 9784
= 9785 8
= 9784 1
+ 51 9750
+ 1 9788
spec 7822 9750 7824
+ 9750 51
+ 1 9791
+ 9767 51
+ 5 9793
= 9794 8
= 9793 1
+ 51 9749
+ 1 9797
spec 7822 9749 7824
+ 9749 51
+ 1 9800
+ 9766 51
+ 5 9802
= 9803 8
= 9802 1
+ 51 9748
+ 9738 9806
+ 397 289
+ 397 1
+ 51 9809
= 9808 9810
+ 8323 8
+ 8323 1
+ 5 9813
= 9812 9814
all 9815
spec 34 9738 1066
spec 9816 51 9817
spec 9811 9748 9818
+ 9748 51
+ 9738 9820
+ 9765 51
+ 397 9822
= 9823 9809
= 9822 1
+ 51 9747
+ 9738 9826
spec 9811 9747 9818
+ 9747 51
+ 9738 9829
+ 9764 51
+ 397 9831
= 9832 9809
= 9831 1
+ 51 9739
+ 9738 9835
spec 9811 9739 9818
+ 9739 51
+ 9738 9838
+ 398 51
+ 397 9840
= 9841 9809
+ 398 1
+ 1 398
= 9843 9844
spec 15 9739 1066
spec 9845 51 9846
refl 9839
law 9848
subst 9842 9838 9835 9847 9849
+ 9764 1
+ 397 9843
= 9851 9852
+ 8323 5
+ 9854 1
= 9855 9812
all 9856
spec 23 9738 1066
spec 9857 9739 9858
spec 9853 51 9859
subst 9834 9839 9836 9850 9860
subst 9834 9836 9826 9837 9861
refl 9830
law 9863
subst 9833 9829 9826 9862 9864
+ 9765 1
+ 397 9851
= 9866 9867
spec 9857 9747 9858
spec 9868 51 9869
subst 9825 9830 9827 9865 9870
subst 9825 9827 9806 9828 9871
refl 9821
law 9873
subst 9824 9820 9806 9872 9874
+ 9766 1
+ 397 9866
= 9876 9877
spec 9857 9748 9858
spec 9878 51 9879
subst 9805 9821 9807 9875 9880
subst 9805 9807 9797 9819 9881
refl 9801
law 9883
subst 9804 9800 9797 9882 9884
+ 9767 1
+ 5 9876
= 9886 9887
spec 22 9749 6273
spec 9888 51 9889
subst 9796 9801 9798 9885 9890
subst 9796 9798 9788 9799 9891
refl 9792
law 9893
subst 9795 9791 9788 9892 9894
+ 9768 1
+ 5 9886
= 9896 9897
spec 22 9750 6273
spec 9898 51 9899
subst 9787 9792 9789 9895 9900
subst 9787 9789 9779 9790 9901
refl 9783
law 9903
subst 9786 9782 9779 9902 9904
+ 9769 1
+ 5 9896
= 9906 9907
spec 22 9751 6273
spec 9908 51 9909
subst 9778 9783 9780 9905 9910
subst 9778 9780 9753 9781 9911
refl 9774
law 9913
subst 9777 9773 9753 9912 9914
+ 9770 1
+ 51 9906
= 9916 9917
spec 8372 9752 8373
spec 9918 51 9919
subst 9772 9774 9754 9915 9920
s 9753
= 1 9771
+ 9753 0
s 9924
+ 9770 0
s 9926
= 9927 193
add0 9753
law 9929
refl 9925
law 9931
subst 9928 9924 9753 9930 9932
addS 9753 0
law 9934
subst 9772 9925 9922 9933 9935
refl 9763
law 9937
subst 9923 9763 9922 9936 9938
= 9760 193
= 9759 1
+ 1 9738
+ 1 9942
+ 51 9943
* 289 9944
+ 5 397
+ 5 9946
+ 51 9947
* 6492 9948
= 9949 1
+ 1 9748
+ 9944 9951
+ 5 9765
+ 9948 9953
= 9954 1
+ 9943 9951
+ 51 9956
+ 9947 9953
+ 51 9958
= 9959 289
= 9958 1
+ 9942 9951
+ 1 9962
+ 9946 9953
+ 5 9964
= 9965 8
= 9964 1
+ 9738 9951
+ 1 9968
+ 397 9953
+ 5 9970
= 9971 8
+ 397 8
+ 5 9809
= 9973 9974
spec 9816 1 9817
spec 9975 9748 9976
refl 9969
law 9978
subst 9972 9968 9750 9977 9979
+ 9946 1
= 9981 9974
spec 22 9738 6273
spec 9982 9951 9983
subst 9967 9969 9751 9980 9984
refl 9963
law 9986
subst 9966 9962 9751 9985 9987
+ 9947 1
+ 5 9981
= 9989 9990
spec 22 9942 6273
spec 9991 9951 9992
subst 9961 9963 9752 9988 9993
refl 9957
law 9995
subst 9960 9956 9752 9994 9996
+ 9948 1
+ 51 9989
= 9998 9999
spec 8372 9943 8373
spec 10000 9951 10001
subst 9955 9957 9753 9997 10002
* 51 9944
* 1 9944
+ 10004 10005
* 51 9948
* 5 9948
+ 10007 10008
= 10009 1
+ 9944 10005
+ 9948 10008
= 10012 9998
= 10008 1
* 1 9943
+ 52 10015
* 5 9947
+ 6324 10017
= 10018 1
+ 1 10015
+ 5 10017
= 10021 8
= 10017 1
* 1 9942
+ 9738 10024
* 5 9946
+ 397 10026
= 10027 9809
* 5 8
+ 397 59
= 10029 10030
spec 73 1 6378
spec 10031 9738 10032
refl 10025
law 10034
subst 10028 10024 9747 10033 10035
spec 10031 9942 10032
subst 10023 10025 9748 10036 10037
refl 10020
law 10039
subst 10022 10015 9748 10038 10040
+ 1 10017
= 10018 10042
refl 10016
law 10044
subst 10043 52 1 6386 10045
subst 10019 10020 9951 10041 10046
spec 6393 9943 6394
subst 10014 10016 9951 10047 10048
refl 10011
law 10050
subst 10013 10005 9951 10049 10051
+ 1 10008
= 10009 10053
= 10007 1
* 51 9943
+ 8497 10056
* 51 9947
+ 8497 10058
= 10059 1
+ 51 10056
+ 51 10058
= 10062 289
= 10058 1
* 51 9942
+ 55 10065
* 51 9946
+ 218 10067
= 10068 1
+ 1 10065
+ 5 10067
= 10071 8
= 10067 1
* 51 9738
+ 55 10074
* 51 397
+ 218 10076
= 10077 1
+ 1 10074
+ 5 10076
= 10080 8
spec 56 9738 1066
refl 10079
law 10083
subst 10081 10074 9738 10082 10084
+ 1 10076
= 10077 10086
refl 10075
law 10088
subst 10087 55 1 6893 10089
subst 10078 10079 9942 10085 10090
spec 7790 1 7791
spec 7789 9738 10092
subst 10073 10075 9942 10091 10093
refl 10070
law 10095
subst 10072 10065 9942 10094 10096
+ 1 10067
= 10068 10098
refl 10066
law 10100
subst 10099 55 1 6893 10101
subst 10069 10070 9943 10097 10102
spec 7789 9942 10092
subst 10064 10066 9943 10103 10104
refl 10061
law 10106
subst 10063 10056 9943 10105 10107
+ 1 10058
= 10059 10109
refl 10057
law 10111
subst 10110 8497 51 8512 10112
subst 10060 10061 9944 10108 10113
spec 8519 9943 8520
subst 10055 10057 9944 10114 10115
refl 10006
law 10117
subst 10054 10004 9944 10116 10118
subst 10010 10011 9952 10052 10119
spec 6496 1 6497
spec 6495 9944 10121
subst 9950 10006 9952 10120 10122
subst 9950 9952 9753 10003 10123
* 289 9755
* 6492 9758
= 10126 6493
= 9758 1
* 289 289
* 6492 6492
= 10130 1
+ 289 9942
spec 8371 9942 8965
* 1 289
+ 8517 10134
* 51 6492
* 5 6492
+ 10136 10137
= 10138 1
+ 289 10134
+ 6492 10137
= 10141 8370
= 10137 1
+ 52 9738
+ 6324 397
+ 1 397
= 10145 10146
refl 10144
law 10148
subst 10147 52 1 6386 10149
spec 6393 1 6394
subst 10143 10144 9942 10150 10151
refl 10140
law 10153
subst 10142 10134 9942 10152 10154
+ 1 10137
= 10138 10156
= 10136 1
+ 8497 218
= 10159 1
+ 51 55
+ 51 218
= 10162 289
refl 10161
law 10164
subst 10163 55 1 6893 10165
+ 1 218
= 10159 10167
refl 8518
law 10169
subst 10168 8497 51 8512 10170
subst 10160 10161 289 10166 10171
spec 8519 1 8520
subst 10158 8518 289 10172 10173
refl 10135
law 10175
subst 10157 8517 289 10174 10176
subst 10139 10140 10132 10155 10177
spec 6495 289 10121
subst 10131 10135 10132 10178 10179
subst 10131 10132 9944 10133 10180
* 289 193
* 6492 6
= 10183 6493
refl 10182
law 10185
subst 10184 193 289 8988 10186
* 1 6
= 9758 10188
refl 9755
law 10190
subst 10189 193 289 8988 10191
subst 10128 10182 10129 10187 10192
subst 10128 10129 9944 10181 10193
refl 10125
law 10195
subst 10127 9755 9944 10194 10196
* 1 9758
= 9759 10198
refl 9756
law 10200
subst 10199 193 289 8988 10201
subst 9941 10125 9945 10197 10202
subst 9941 9945 9753 10124 10203
refl 9757
law 10205
subst 9940 9756 9753 10204 10206
subst 9762 9922 9763 9939 10207
subst 9762 9763 9754 9921 10208
subst 9761 9757 9754 10209 10206
+ 51 289
+ 51 9942
* 10211 10212
+ 51 6492
+ 51 9946
* 10214 10215
= 10216 1
+ 1 9951
+ 51 10218
+ 10212 10219
+ 5 9953
+ 51 10221
+ 10215 10222
= 10223 1
+ 9942 10219
+ 51 10225
+ 9946 10222
+ 51 10227
= 10228 289
= 10227 1
+ 9738 10219
+ 1 10231
+ 397 10222
+ 5 10233
= 10234 8
= 10233 1
+ 9738 10218
+ 51 10237
+ 397 10221
+ 51 10239
= 10240 289
= 10239 1
spec 9975 9951 9976
subst 10242 9969 9751 9980 10243
refl 10238
law 10245
subst 10241 10237 9751 10244 10246
spec 9811 10218 9818
subst 10236 10238 9779 10247 10248
refl 10232
law 10250
subst 10235 10231 9779 10249 10251
spec 9982 10219 9983
subst 10230 10232 9780 10252 10253
subst 10230 9780 9753 9781 10254
refl 10226
law 10256
subst 10229 10225 9753 10255 10257
+ 10215 1
+ 51 9981
= 10259 10260
spec 8372 9942 8373
spec 10261 10219 10262
subst 10224 10226 9754 10258 10263
* 51 10212
* 289 10212
+ 10265 10266
* 51 10215
* 6492 10215
+ 10268 10269
= 10270 1
+ 10212 10266
+ 10215 10269
= 10273 10259
= 10269 1
+ 1 9747
+ 10212 10276
+ 5 9764
+ 10215 10278
= 10279 1
+ 9942 10276
+ 51 10281
+ 9946 10278
+ 51 10283
= 10284 289
= 10283 1
+ 9738 10276
+ 1 10287
+ 397 10278
+ 5 10289
= 10290 8
spec 9975 9747 9976
refl 10288
law 10293
subst 10291 10287 9951 10292 10294
spec 9982 10276 9983
subst 10286 10288 10218 10295 10296
refl 10282
law 10298
subst 10285 10281 10218 10297 10299
spec 10261 10276 10262
subst 10280 10282 10219 10300 10301
* 1 10212
+ 10265 10303
* 5 10215
+ 10268 10305
= 10306 1
+ 10212 10303
+ 10215 10305
= 10309 10259
= 10305 1
+ 52 10024
+ 6324 10026
= 10313 1
+ 1 10024
+ 5 10026
= 10316 8
refl 10315
law 10318
subst 10317 10024 9747 10033 10319
+ 1 10026
= 10313 10321
refl 10312
law 10323
subst 10322 52 1 6386 10324
subst 10314 10315 10276 10320 10325
spec 6393 9942 6394
subst 10311 10312 10276 10326 10327
refl 10308
law 10329
subst 10310 10303 10276 10328 10330
+ 1 10305
= 10306 10332
= 10268 1
+ 8497 10065
+ 8497 10067
= 10336 1
+ 51 10065
+ 51 10067
= 10339 289
refl 10338
law 10341
subst 10340 10065 9942 10094 10342
= 10336 10098
refl 10335
law 10345
subst 10344 8497 51 8512 10346
subst 10337 10338 10212 10343 10347
spec 8519 9942 8520
subst 10334 10335 10212 10348 10349
refl 10304
law 10351
subst 10333 10265 10212 10350 10352
subst 10307 10308 10277 10331 10353
spec 6495 10212 10121
subst 10275 10304 10277 10354 10355
subst 10275 10277 10219 10302 10356
refl 10272
law 10358
subst 10274 10266 10219 10357 10359
+ 1 10269
= 10270 10361
refl 10267
law 10363
subst 10362 10265 10212 10350 10364
subst 10271 10272 10220 10360 10365
* 10214 1
+ 55 6493
= 10367 10368
spec 6496 289 6497
spec 10369 10212 10370
subst 10217 10267 10220 10366 10371
subst 10217 10220 9754 10264 10372
* 193 1
s 10374
* 10211 10375
* 10214 9744
= 10377 10367
= 9744 1
+ 9942 51
+ 9946 51
= 10381 1
+ 51 9738
+ 1 10383
spec 7822 9738 7824
+ 9738 51
+ 1 10386
+ 397 51
+ 5 10388
= 10389 8
= 9809 10146
spec 15 9738 1066
spec 10391 51 10392
refl 10387
law 10394
subst 10390 10386 10383 10393 10395
spec 9982 51 9983
subst 10382 10387 10384 10396 10397
subst 10382 10384 10212 10385 10398
s 9942
= 1 10381
+ 9942 0
s 10402
+ 9946 0
s 10404
= 10405 193
add0 9942
law 10407
refl 10403
law 10409
subst 10406 10402 9942 10408 10410
addS 9942 0
law 10412
subst 10382 10403 10400 10411 10413
refl 10380
law 10415
subst 10401 10380 10400 10414 10416
= 9744 193
= 9743 1
* 289 1
* 6492 5
= 10421 1
+ 55 9738
+ 218 397
= 10424 10146
refl 10423
law 10426
subst 10425 55 1 6893 10427
spec 6495 1 10121
subst 10422 10423 9942 10428 10429
= 9743 64
refl 10374
law 10432
subst 10431 193 289 8988 10433
subst 10419 10420 9942 10430 10434
refl 10375
law 10436
subst 10418 10374 9942 10435 10437
subst 10379 10400 10380 10417 10438
subst 10379 10380 10212 10399 10439
refl 10376
law 10441
subst 10378 10375 10212 10440 10442
* 1 9744
= 9745 10444
s 193
= 3139 1
+ 289 51
+ 6492 51
= 10449 1
+ 51 8969
+ 51 8937
= 10452 289
refl 10451
law 10454
subst 10453 8969 289 8971 10455
spec 8371 51 8965
subst 10450 10451 10211 10456 10457
s 289
= 1 10449
+ 289 0
s 10461
+ 6492 0
s 10463
= 10464 193
add0 289
law 10466
refl 10462
law 10468
subst 10465 10461 289 10467 10469
addS 289 0
law 10471
subst 10450 10462 10459 10470 10472
refl 10448
law 10474
subst 10460 10448 10459 10473 10475
= 3139 193
refl 10446
law 10478
subst 10477 193 289 8988 10479
subst 10447 10459 10448 10476 10480
subst 10447 10448 10211 10458 10481
* 10446 10375
refl 10483
law 10484
subst 10445 10446 10211 10482 10485
subst 9746 10376 10213 10443 10486
subst 9746 10213 9754 10373 10487
subst 9746 9754 9757 10210 10488
subst 9741 193 5 9742 10489
mp 9734 9735 10490
intro 10491
mp 9731 1066 10492
intro 10493
gen 10494
mp 196 9724 10495
intro 10496
dne 10497
intro 10498
gen 10499
mp 405 9722 10500
intro 10501
spec 198 1 1066
= 0 1
imp 10504 89
imp 302 10505
spec 189 0 1066
spec 10506 1 10507
mp 302 10508 1066
subst 1397 1 0 1066 1417
mp 10504 10509 10510
intro 10511
mp 192 10503 10512
intro 10513
gen 10514
mp 396 10502 10515
intro 10516
imp 383 89
all 10518
= 4886 17
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 673 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
* 193 5
spec 373 10530 1066
spec 10529 17 10531
imp 681 89
all 10533
imp 10534 89
spec 10533 1 1066
imp 4893 681
* 438 1
+ 10538 5
= 10539 569
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 2605 10544
imp 10545 89
imp 10546 2614
all 10547
= 376 576
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 242 10553
imp 10554 89
= 576 244
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 242 10560
imp 10561 89
imp 10555 10562
all 10563
all 10564
spec 387 112 1066
spec 10565 17 10566
spec 10548 5 10567
spec 10537 1 10568
mp 383 10569 1066
mp 251 10536 10570
intro 10571
mp 10535 1066 10572
intro 10573
gen 10574
mp 10519 10532 10575
intro 10576
dne 10577
gen 10578
gen 10579
gen 10580
mp 394 10517 10581
intro 10582
mp 382 1066 5032
intro 10584
dne 10585
mp 242 1066 10586
mp 380 1066 1066
intro 10588
intro 10589
mp 382 1066 10590
intro 10591
dne 10592
spec 521 1 1066
= 252 1
= 1 5045
subst 10596 376 127 1066 5056
subst 10595 376 244 5057 10597
mp 245 10594 10598
intro 10599
mp 523 1066 10600
intro 10601
gen 10602
mp 379 10593 10603
intro 10604
dne 10605
mp 248 10587 10606
intro 10607
intro 10608
gen 10609
gen 10610
gen 10611
gen 10612
mp 388 10583 10613
intro 10614
= 362 168
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 360 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 372 10625
all 10626
= 7 168
imp 10628 89
all 10629
imp 10630 89
+ 9725 5
= 10632 0
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
ind 372
+ 58 0
= 10644 0
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 293 10649
imp 10650 89
spec 10640 0 1066
mp 293 1066 8902
* 193 0
+ 10654 0
= 10655 0
spec 10646 0 1066
* 6 0
+ 10658 0
= 10659 1
mul0 193
law 10661
add0 10654
law 10663
subst 10660 10654 0 10662 10664
mp 10656 10657 10665
intro 10666
mp 10648 10653 10667
intro 10668
mp 10651 10652 10669
intro 10670
mp 10642 10643 10671
+ 628 5
= 10673 356
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 7991 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
mp 366 1066 1066
intro 10684
intro 10685
mp 368 1066 10686
intro 10687
dne 10688
+ 5095 5
= 10690 618
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 8082 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
= 6 356
imp 10701 89
= 2829 618
imp 10703 89
all 10704
imp 10705 89
+ 628 168
= 10707 356
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
spec 10698 6 1066
imp 8936 89
= 2834 5
imp 10717 89
all 10718
imp 10719 89
imp 10716 10720
imp 2033 10721
spec 210 6 1066
spec 10722 356 10723
mp 4207 10724 1066
mp 10702 10725 1066
mp 10706 1066 10726
+ 361 6
= 10728 168
spec 10709 1 1066
+ 625 168
= 10731 1
s 362
s 5078
= 10734 193
refl 10733
law 10736
subst 10735 362 17 1066 10737
addS 361 5
law 10739
subst 10732 10733 168 10738 10740
mp 10729 10730 10741
intro 10742
mp 10711 10727 10743
intro 10744
mp 10714 10715 10745
intro 10746
mp 10700 1066 10747
intro 10748
+ 628 0
= 10750 356
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 5845 10755
imp 10756 89
spec 10698 0 1066
spec 293 112 1066
mp 5845 1066 10759
* 356 193
+ 10761 0
= 10762 168
spec 10752 193 1066
+ 5522 0
= 10765 1
+ 361 356
= 5363 1
+ 64 1
+ 64 168
= 10769 10770
= 1 618
= 1 168
refl 6
law 10774
subst 10773 6 356 1066 10775
refl 356
law 10777
subst 10772 356 6 10776 10778
+ 58 6
refl 10780
law 10781
subst 10771 6 356 10779 10782
subst 10768 10728 168 10741 10783
mulS 356 1
law 10785
add0 10761
law 10787
subst 10766 10761 10767 10786 10788
subst 10766 10767 168 10784 10789
mp 10763 10764 10790
intro 10791
mp 10754 10760 10792
intro 10793
mp 10757 10758 10794
intro 10795
mp 10700 1066 10796
intro 10797
mp 10702 10749 10798
intro 10799
dne 10800
mp 10700 1066 10801
intro 10802
gen 10803
mp 365 10689 10804
intro 10805
dne 10806
intro 10807
mp 368 1066 5253
intro 10809
dne 10810
mp 360 10808 10811
mp 10683 1066 10812
intro 10813
gen 10814
mp 371 1066 10815
intro 10816
dne 10817
intro 10818
gen 10819
mp 10627 10672 10820
gen 10821
mp 374 10615 10822
intro 10823
= 8 356
imp 10825 89
all 10826
imp 10827 89
imp 10828 341
imp 302 10829
all 10830
imp 10831 345
imp 10832 89
imp 10833 89
imp 302 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 353 10839
all 10840
= 8 0
imp 10842 89
all 10843
imp 10844 89
imp 10845 341
imp 302 10846
all 10847
imp 10848 200
imp 10849 89
imp 10850 89
imp 302 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
ind 353
= 59 168
imp 10858 89
all 10859
imp 10860 89
imp 10845 10861
imp 302 10862
all 10863
imp 102 89
imp 10864 10865
imp 10866 89
imp 10867 89
imp 293 10868
imp 10869 89
spec 10854 193 1066
= 289 0
imp 10872 89
all 10873
imp 10874 89
spec 181 0 1066
imp 108 302
imp 298 10877
all 10878
spec 125 51 1066
spec 10879 1 10880
spec 10878 0 10881
mp 302 10882 1066
mp 10845 10883 1066
mp 10875 10876 10884
intro 10885
dne 10886
intro 10887
intro 10888
gen 10889
mp 10864 1066 10890
mp 102 10891 4868
intro 10892
mp 10867 10653 10893
intro 10894
mp 10870 10871 10895
intro 10896
mp 10856 10857 10897
= 8 618
imp 10899 89
all 10900
imp 10901 89
imp 10902 341
imp 302 10903
all 10904
imp 692 89
imp 10905 10906
imp 10907 89
imp 10908 89
imp 302 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
* 5 168
= 289 10915
imp 10916 89
all 10917
imp 10918 89
* 17 356
= 59 10920
imp 10921 89
all 10922
imp 10923 89
imp 10828 10924
imp 302 10925
all 10926
= 113 10915
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10927 10932
imp 10933 89
imp 10934 89
imp 10919 10935
imp 10936 89
spec 10912 10188 1066
= 289 168
imp 10939 89
all 10940
imp 10941 89
spec 309 1 1066
spec 308 6 10943
mp 302 10944 1066
spec 293 5 1066
mp 10942 10945 10946
mp 10919 1066 10947
imp 10773 89
= 70 112
imp 10950 89
all 10951
imp 10952 89
= 70 148
imp 10954 89
all 10955
imp 10956 89
imp 10953 10957
spec 322 1 1066
spec 321 5 10959
spec 10958 168 10960
imp 421 473
imp 302 10962
spec 10963 1 1066
mp 302 10964 1066
spec 324 17 8205
spec 209 168 5619
mp 10828 10967 1066
mp 10949 10968 1066
mp 360 10966 10969
mp 337 10965 10970
mp 341 10961 10971
mp 10924 1066 10972
intro 10973
= 64 10915
spec 10922 5 1066
= 2454 10920
subst 1397 1 168 1066 1417
* 1 356
= 361 10979
spec 66 168 1066
spec 10980 5 10981
subst 10977 168 1 10978 10982
mp 10975 10976 10983
intro 10984
mp 10924 1066 10985
intro 10986
mp 10949 10974 10987
intro 10988
dne 10989
intro 10990
intro 10991
gen 10992
mp 10927 1066 10993
= 8 10915
imp 10995 89
all 10996
imp 10997 89
spec 3993 1 3994
spec 5786 10188 10999
mp 121 11000 1066
spec 332 1 1066
spec 331 6 11002
mp 10942 11003 10946
mp 10998 11001 11004
mp 10931 10994 11005
intro 11006
mp 10934 10948 11007
intro 11008
mp 10937 10938 11009
intro 11010
intro 11011
mp 121 1066 1066
intro 11013
intro 11014
mp 346 1066 11015
intro 11016
dne 11017
mp 121 11012 11018
intro 11019
mp 344 1066 1066
intro 11021
intro 11022
mp 346 1066 11023
intro 11024
dne 11025
mp 344 11020 11026
intro 11027
mp 347 1066 1066
intro 11029
intro 11030
mp 349 1066 11031
intro 11032
dne 11033
mp 347 11028 11034
intro 11035
mp 349 1066 4164
intro 11037
dne 11038
mp 302 11036 11039
intro 11040
mp 350 11041 1066
mp 10914 1066 11042
intro 11043
gen 11044
mp 352 1066 11045
intro 11046
dne 11047
intro 11048
gen 11049
mp 10841 10898 11050
gen 11051
mp 355 10824 11052
intro 11053
+ 6327 1
= 11055 69
imp 11056 89
all 11057
imp 11058 89
= 25 6327
imp 11060 89
all 11061
imp 11062 89
= 113 7175
imp 11064 89
all 11065
imp 11066 89
+ 7175 1
= 11068 5
imp 11069 89
all 11070
imp 11071 89
imp 11072 121
imp 11067 11073
spec 5787 6324 5788
spec 11074 59 11075
= 5 6324
spec 5626 6324 5627
= 1 6327
refl 6324
law 11080
subst 11079 6324 5 6350 11081
mp 11077 11078 11082
mp 11063 11076 11083
= 11068 148
imp 11085 89
all 11086
imp 11087 89
imp 302 11088
imp 8013 11089
= 147 7186
imp 11091 89
all 11092
imp 11093 89
imp 108 11094
imp 5837 11095
all 11096
= 3730 112
imp 11098 89
all 11099
imp 11100 89
* 252 17
+ 11102 1
= 11103 148
imp 11104 89
all 11105
imp 11106 89
imp 108 11107
imp 11101 11108
all 11109
all 11110
spec 157 5 1066
spec 11111 5 11112
spec 11097 51 11113
spec 11090 1 11114
mp 4199 11115 4201
mp 302 11116 1066
mp 11059 11084 11117
intro 11118
gen 11119
gen 11120
mp 333 11054 11121
intro 11122
+ 8939 1
= 11124 8937
imp 11125 89
all 11126
imp 11127 89
= 7054 18
imp 11129 89
all 11130
imp 11131 89
imp 11132 5784
all 11133
spec 166 5 1066
spec 11134 1 11135
spec 164 51 11136
= 169 8937
imp 11138 89
all 11139
imp 11140 89
= 11124 168
imp 11142 89
all 11143
imp 11144 89
+ 7338 1
= 11146 356
imp 11147 89
all 11148
imp 11149 89
= 11146 5
imp 11151 89
all 11152
imp 11153 89
imp 2033 11154
imp 11150 11155
+ 6504 1
= 11157 17
imp 11158 89
all 11159
imp 11160 89
= 11157 5
imp 11162 89
all 11163
imp 11164 89
imp 108 11165
imp 11161 11166
all 11167
spec 125 8937 1066
spec 11168 6 11169
spec 11156 8969 11170
= 8937 6
imp 8941 11154
spec 110 8937 1066
spec 11173 6 11174
subst 10773 6 6492 8958 10775
subst 8941 6492 6 11176 8938
mp 11172 11175 11177
mp 11145 11171 11178
= 7 8937
imp 11180 89
all 11181
imp 11182 89
= 722 168
imp 11184 89
all 11185
imp 11186 89
imp 186 2033
imp 11187 11188
spec 2046 193 2047
spec 11189 8969 11190
mp 173 11191 1066
= 193 8969
imp 8968 186
spec 110 193 1066
spec 11194 8969 11195
subst 8972 8969 289 8971 8986
subst 8968 289 8969 11197 8988
mp 11193 11196 11198
mp 11183 11192 11199
mp 11141 11179 11200
mp 11128 11137 11201
intro 11202
gen 11203
gen 11204
mp 326 11123 11205
intro 11206
= 6834 406
imp 11208 89
all 11209
imp 11210 89
* 112 64
= 11212 69
spec 11209 64 1066
* 127 6987
= 11215 1
* 311 5
* 7186 17
= 11218 2454
refl 11217
law 11220
subst 11219 311 17 1066 11221
= 1 11218
spec 7694 1 7695
spec 7221 5 11224
subst 11223 11217 11212 11225 11221
subst 11216 11217 69 11222 11226
mp 11213 11214 11227
intro 11228
mp 11211 1066 11229
intro 11230
gen 11231
mp 314 1066 11232
intro 11233
dne 11234
intro 11235
gen 11236
gen 11237
gen 11238
mp 323 11207 11239
intro 11240
+ 8497 1
= 11242 69
imp 11243 89
all 11244
imp 11245 89
= 289 8497
imp 11247 89
all 11248
imp 11249 89
= 11242 5
imp 11251 89
all 11252
imp 11253 89
imp 11254 302
imp 11250 11255
spec 10879 8497 10880
spec 11256 59 11257
= 51 8497
= 51 1
imp 11260 302
spec 110 51 1066
spec 11261 8497 11262
= 1 8497
refl 8497
law 11265
subst 11264 8497 51 8512 11266
mp 11259 11263 11267
mp 11250 11258 11268
= 11242 148
imp 11270 89
all 11271
imp 11272 89
imp 302 11273
imp 550 11274
= 5856 7186
imp 11276 89
all 11277
imp 11278 89
imp 108 11279
imp 417 11280
all 11281
spec 5871 5 5872
spec 11282 51 11283
spec 11275 1 11284
mp 298 11285 1066
mp 302 11286 1066
mp 11246 11269 11287
intro 11288
intro 11289
gen 11290
gen 11291
mp 310 11241 11292
intro 11293
imp 97 293
spec 175 0 1066
spec 11295 1 11296
mp 97 11297 7973
gen 11298
mp 294 11294 11299
intro 11300
= 51 225
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 223 11306
imp 11307 89
= 51 244
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 242 11313
imp 11314 89
s 7482
+ 11316 1
= 11317 258
imp 11318 89
all 11319
imp 11320 89
+ 263 7482
= 51 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11321 11327
imp 11328 89
imp 11315 11329
imp 236 11330
all 11331
all 11332
imp 11308 89
imp 11333 11334
imp 11335 89
imp 11336 89
imp 11308 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
spec 285 51 1066
s 8497
= 217 11344
imp 11345 89
all 11346
imp 11347 89
* 1 11344
+ 11349 51
= 51 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11348 11355
imp 11356 89
* 168 51
s 11358
= 7 11359
imp 11360 89
all 11361
imp 11362 89
* 1 11359
+ 11364 5
= 51 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11363 11370
imp 11371 89
s 6963
+ 11373 1
* 256 51
s 11375
= 11374 11376
imp 11377 89
all 11378
imp 11379 89
* 1 11376
+ 11381 6963
= 51 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11380 11387
imp 11388 89
imp 11372 11389
imp 236 11390
all 11391
all 11392
imp 11357 89
imp 11393 11394
imp 11395 89
imp 11396 89
imp 11357 11397
imp 11398 89
spec 11340 51 1066
+ 216 0
= 11401 11344
spec 11346 0 1066
= 11401 1
+ 51 51
= 1 11344
= 11344 1
= 1 11405
= 11405 1
+ 51 0
s 11410
= 11411 193
add0 51
law 11413
refl 11411
law 11415
subst 11412 11410 51 11414 11416
addS 51 0
law 11418
subst 11409 11411 216 11417 11419
refl 11405
law 11421
subst 11408 11405 216 11420 11422
= 11344 193
refl 11344
law 11425
subst 11424 8497 51 8512 11426
subst 11407 216 11405 11423 11427
subst 11406 11344 11405 11428 11426
+ 11405 0
add0 11405
law 11431
= 11401 8974
refl 11401
law 11434
subst 11433 216 11405 11423 11435
subst 11404 11430 11405 11432 11436
subst 11404 11405 11344 11429 11437
mp 11402 11403 11438
intro 11439
mp 11348 1066 11440
* 0 11344
+ 11442 51
= 51 11443
spec 11352 0 1066
= 1 11443
= 11443 1
+ 0 51
spec 3 51 1066
= 11443 8969
= 11442 1
* 0 11405
spec 49 11405 1066
= 11442 48
refl 11442
law 11455
subst 11454 11344 11405 11428 11456
subst 11451 11452 0 11453 11457
refl 11443
law 11459
subst 11450 11442 0 11458 11460
subst 11447 11448 51 11449 11461
subst 11446 11443 51 11462 11460
mp 11444 11445 11463
intro 11464
mp 11354 11441 11465
intro 11466
mp 11357 1066 11467
mp 11393 1066 4263
mp 11357 11469 11467
intro 11470
mp 11396 11468 11471
intro 11472
mp 11399 11400 11473
intro 11474
mp 11342 11343 11475
intro 11476
gen 11477
mp 288 11301 11478
intro 11479
spec 2046 1 2047
spec 7967 5 11481
spec 3120 1 3121
mp 108 11483 1066
mp 187 11484 1066
mp 186 11482 11485
mp 204 11486 1066
mp 4244 4245 11487
intro 11488
dne 11489
intro 11490
intro 11491
gen 11492
gen 11493
mp 215 11480 11494
intro 11495
mp 192 10503 1066
= 619 112
imp 11498 89
all 11499
imp 11500 89
spec 11499 1 1066
+ 618 5
= 11503 1
= 1 133
refl 135
law 11506
subst 11505 135 17 1066 11507
subst 1676 17 135 11508 1684
= 11503 128
+ 51 4000
+ 112 193
+ 127 6
= 1 11513
= 11513 1
+ 112 289
+ 127 6492
= 11517 1
+ 51 113
+ 51 3814
= 11520 289
spec 6728 1 6729
refl 11519
law 11523
subst 11521 113 4000 11522 11524
+ 127 289
+ 51 128
= 11526 11527
spec 6740 51 6741
spec 11528 1 11529
subst 11518 11519 11511 11525 11530
= 11513 128
refl 11512
law 11533
subst 11532 193 289 8988 11534
subst 11515 11516 11511 11531 11535
subst 11514 11512 11511 11536 11534
+ 7130 1
+ 6473 5
= 11539 1
+ 6473 1
= 11541 11527
spec 8372 112 8373
spec 11542 1 11543
subst 11540 11519 11511 11525 11544
= 11503 13
refl 722
law 11547
subst 11546 356 7130 7356 11548
subst 11504 11538 11511 11545 11549
subst 11504 11511 11512 11537 11550
subst 11510 193 5 9742 11551
subst 11504 135 17 11509 11552
mp 7962 11502 11553
intro 11554
mp 11501 1066 11555
intro 11556
gen 11557
mp 196 11497 11558
intro 11559
dne 11560
mp 7965 1066 11561
intro 11562
= 112 113
= 1 7342
refl 8944
law 11566
subst 11565 8944 17 9359 11567
subst 11564 0 1 10510 11568
subst 2330 25 5 1066 11569
mp 37 1066 11570
intro 11571
dne 11572
mp 7965 1066 11573
intro 11574
mp 192 11563 11575
intro 11576
dne 11577
mp 7965 1066 11578
intro 11579
gen 11580
mp 107 1066 11581
intro 11582
dne 11583
intro 11584
intro 11585
gen 11586
gen 11587
mp 211 11496 11588
intro 11589
imp 186 89
= 8 168
imp 11592 89
all 11593
imp 11594 89
imp 11591 11595
all 11596
imp 206 11597
all 11598
imp 97 89
imp 11600 10845
all 11601
ind 206
mp 97 1066 7973
intro 11604
dne 11605
intro 11606
gen 11607
mp 11602 11603 11608
= 25 356
imp 11610 89
all 11611
imp 11612 89
spec 175 1 1066
spec 174 17 11614
imp 10906 421
spec 11616 1 1066
= 619 6
imp 11618 89
all 11619
imp 11620 89
imp 692 11621
spec 175 17 1066
spec 11622 1 11623
mp 121 11624 1066
subst 2043 193 5 9742 11625
mp 7965 1066 11626
intro 11627
mp 345 11617 11628
mp 337 11615 11629
subst 10902 193 5 9742 11630
mp 11613 1066 11631
intro 11632
gen 11633
mp 196 11497 11634
intro 11635
dne 11636
mp 11595 1066 11637
intro 11638
spec 97 6 1066
subst 10828 0 1 10510 11640
mp 11595 1066 11641
intro 11642
mp 192 11639 11643
intro 11644
dne 11645
intro 11646
gen 11647
intro 11648
gen 11649
mp 11599 11609 11650
mp 207 11590 11651
intro 11652
= 193 0
imp 11654 89
= 6 193
imp 11656 89
all 11657
imp 11658 89
imp 11655 11659
imp 198 11660
all 11661
= 0 0
imp 11663 89
= 0 193
imp 11665 89
all 11666
imp 11667 89
imp 11664 11668
ind 198
refl 0
law 11671
mp 11663 1066 11672
intro 11673
dne 11674
intro 11675
mp 11669 11670 11676
= 193 193
spec 11657 1 1066
refl 193
law 11680
mp 11678 11679 11681
intro 11682
intro 11683
intro 11684
gen 11685
mp 11662 11677 11686
mp 199 11653 11687
intro 11688
mp 186 11482 1066
spec 110 1 1066
spec 109 5 11691
subst 3155 5 1 1066 3157
mp 1397 11692 11693
mp 204 11690 11694
mp 4244 4245 11695
intro 11696
intro 11697
gen 11698
gen 11699
mp 190 11689 11700
intro 11701
nz 1
law 11703
+ 5 193
= 11705 8942
+ 1 6
= 11707 8974
= 6 0
imp 11708 11709
+ 1 168
= 11711 13
= 168 5
imp 11712 11713
all 11714
spec 46 193 1066
spec 11715 0 11716
spec 11710 5 11717
+ 17 6
= 11719 1
= 1 8944
refl 8942
law 11722
subst 11721 8942 5 8948 11723
subst 8920 5 8942 11724 1066
+ 17 6492
= 11726 1
+ 17 289
= 11728 8930
spec 6582 51 6583
spec 11729 1 11730
subst 11727 7821 8917 8928 11731
= 11719 25
refl 11705
law 11734
subst 11733 193 289 8988 11735
subst 11720 7820 8917 11732 11736
subst 11720 8917 7 8963 11737
subst 11720 7 8942 11725 11738
mp 11706 11718 11739
mp 11654 11704 11740
mp 89 1066 11741
intro 11742
gen 11743
mp 179 1066 11744
intro 11745
dne 11746
intro 11747
gen 11748
mp 182 11702 11749
intro 11750
spec 11185 1 1066
+ 356 5
= 11753 193
= 1 135
refl 25
law 11756
subst 11755 25 5 1066 11757
subst 3155 5 25 11758 3157
= 11753 1
+ 51 42
s 25
s 135
= 1 11763
= 11763 1
+ 42 51
+ 5 112
+ 11767 51
= 11768 1
+ 1 8921
spec 7822 17 7824
+ 1 8939
+ 5 7338
= 11773 8
refl 11772
law 11775
subst 11774 8939 8921 9354 11776
+ 11767 1
= 11778 6580
spec 22 17 6273
spec 11779 51 11780
subst 11769 11772 11770 11777 11781
subst 11769 11770 11761 11771 11782
s 42
= 1 11768
+ 42 0
s 11786
+ 11767 0
s 11788
= 11789 193
add0 42
law 11791
refl 11787
law 11793
subst 11790 11786 42 11792 11794
addS 42 0
law 11796
subst 11769 11787 11784 11795 11797
refl 11766
law 11799
subst 11785 11766 11784 11798 11800
= 11763 193
spec 4001 1 4002
refl 11762
law 11804
subst 11802 25 42 11803 11805
subst 11765 11784 11766 11801 11806
subst 11765 11766 11761 11783 11807
subst 11764 11762 11761 11808 11805
+ 7130 5
= 11810 1
+ 51 135
= 11812 289
refl 8930
law 11814
subst 11813 25 42 11803 11815
= 11538 11519
spec 8372 17 8373
spec 11817 1 11818
subst 11811 8930 11761 11816 11819
= 11753 13
refl 169
law 11822
subst 11821 168 8921 9369 11823
subst 11760 8929 11761 11820 11824
subst 11760 11761 11762 11809 11825
subst 11754 25 5 11759 11826
mp 170 11752 11827
intro 11828
mp 11187 1066 11829
intro 11830
gen 11831
mp 107 1066 11832
intro 11833
dne 11834
intro 11835
gen 11836
gen 11837
mp 176 11751 11838
intro 11839
spec 130 1 1066
+ 113 5
= 11842 18
= 7054 113
= 3814 112
imp 11844 11845
= 3681 8
= 3680 5
imp 11847 11848
all 11849
spec 40 113 1066
spec 11850 17 11851
spec 11846 5 11852
+ 3814 17
= 11854 1
+ 1 11767
+ 133 5
= 1 11857
= 11857 1
+ 17 127
+ 11860 5
= 11861 1
+ 5 4000
spec 32 112 6598
+ 17 3814
= 11865 25
refl 6580
law 11867
subst 11866 113 4000 11522 11868
+ 11860 1
+ 17 128
= 11870 11871
spec 6230 112 6231
spec 11872 1 11873
subst 11862 6580 11863 11869 11874
subst 11862 11863 11856 11864 11875
= 11857 13
spec 6728 5 6729
refl 159
law 11879
subst 11877 135 11767 11878 11880
subst 11859 11778 11856 11876 11881
subst 11858 159 11856 11882 11880
+ 4000 5
+ 5 127
+ 11885 17
= 11886 1
+ 1 135
+ 5 133
= 11889 8
refl 11888
law 11891
subst 11890 135 11767 11878 11892
+ 11885 1
= 11894 6749
spec 22 112 6273
spec 11895 5 11896
subst 11887 11888 11856 11893 11897
= 11854 42
refl 11842
law 11900
subst 11899 113 4000 11522 11901
subst 11855 11884 11856 11898 11902
subst 11855 11856 159 11883 11903
subst 11855 159 18 1066 11904
mp 11843 11853 11905
mp 114 11841 11906
intro 11907
mp 132 1066 11908
intro 11909
gen 11910
mp 162 1066 11911
intro 11912
dne 11913
intro 11914
gen 11915
gen 11916
gen 11917
mp 167 11840 11918
intro 11919
* 252 112
+ 11921 1
= 11922 146
imp 11923 89
all 11924
imp 11925 89
* 569 127
+ 11927 1
= 11928 11921
imp 11929 89
all 11930
imp 11931 89
+ 6963 6834
+ 11921 11933
= 11934 146
spec 11930 11933 1066
+ 2640 64
+ 11927 11937
= 11938 1015
= 1 6117
refl 532
law 11941
subst 11940 532 127 1066 11942
subst 5047 127 532 11943 5049
* 6117 5
+ 2640 11945
+ 11927 11946
* 6117 1
= 11947 11948
= 1 3814
refl 113
law 11951
subst 11950 113 17 1066 11952
subst 1676 17 113 11953 1684
= 11947 1
+ 6963 854
+ 1470 11956
+ 64 11957
* 532 113
* 6117 3814
= 1 11960
= 11960 1
+ 5 252
* 11963 4000
+ 17 569
* 11965 11885
= 11966 1
+ 64 6963
+ 1470 854
+ 11968 11969
+ 6987 2640
+ 894 2548
+ 11971 11972
= 11973 1
+ 6963 11969
+ 64 11975
+ 2640 11972
+ 6987 11977
= 11978 7005
+ 2640 6200
+ 894 8357
= 11980 11981
spec 9413 1470 9414
spec 11982 854 11983
refl 11976
law 11985
subst 11979 11975 11957 11984 11986
+ 11971 1
+ 6987 8357
= 11988 11989
spec 7121 6963 7122
spec 11990 11969 11991
subst 11974 11976 11958 11987 11992
* 5 4000
* 252 4000
+ 11994 11995
* 17 11885
* 569 11885
+ 11997 11998
= 11999 1
+ 11968 11995
+ 11971 11998
= 12002 11988
= 11998 1
+ 6489 11921
+ 6808 11927
= 12006 1
+ 1470 11921
+ 894 11927
= 12009 6200
spec 6815 112 6816
refl 12008
law 12012
subst 12010 11921 854 12011 12013
+ 1 11927
= 12006 12015
refl 12005
law 12017
subst 12016 6489 1470 6817 12018
subst 12007 12008 11969 12014 12019
* 569 8
+ 6808 6814
= 12021 12022
* 576 8
* 576 5
+ 12025 9557
= 12024 12026
all 12027
spec 74 252 1066
spec 12028 1 12029
spec 12023 112 12030
subst 12004 12005 11969 12020 12031
refl 12001
law 12033
subst 12003 11995 11969 12032 12034
+ 1 11998
= 11999 12036
= 11997 1
+ 59 6963
+ 69 2640
= 12040 9233
refl 12039
law 12042
subst 12041 59 64 8417 12043
spec 6341 1 6342
spec 72 112 12045
subst 12038 12039 11968 12044 12046
refl 11996
law 12048
subst 12037 11994 11968 12047 12049
subst 12000 12001 11970 12035 12050
* 11965 1
+ 70 6814
= 12052 12053
* 135 1
+ 311 59
= 12055 12056
all 12057
spec 80 5 1066
spec 12058 252 12059
spec 12054 4000 12060
subst 11967 11996 11970 12051 12061
subst 11967 11970 11958 11993 12062
* 11963 113
* 11965 3814
= 12065 12052
refl 12064
law 12067
subst 12066 113 4000 11522 12068
* 1 3814
= 11960 12070
spec 6435 5 6436
refl 11959
law 12073
subst 12071 532 11963 12072 12074
subst 11962 12064 11964 12069 12075
subst 11962 11964 11958 12063 12076
subst 11961 11959 11958 12077 12074
+ 1470 6963
+ 64 12079
+ 854 12080
+ 894 2640
+ 6987 12082
+ 2548 12083
= 12084 1
+ 854 12079
+ 64 12086
+ 2548 12082
+ 6987 12088
= 12089 7005
= 12088 1
+ 854 6963
+ 1470 12092
+ 2548 2640
+ 894 12094
= 12095 6200
+ 2548 1
+ 1 2548
= 12097 12098
spec 15 854 1066
spec 12099 6963 12100
refl 12093
law 12102
subst 12096 12092 11956 12101 12103
+ 2548 6200
+ 894 12097
= 12105 12106
+ 2575 8
+ 2575 1
+ 5 12109
= 12108 12110
all 12111
spec 34 854 1066
spec 12112 1470 12113
spec 12107 6963 12114
subst 12091 12093 11957 12104 12115
refl 12087
law 12117
subst 12090 12086 11957 12116 12118
+ 2548 7005
+ 6987 12097
= 12120 12121
spec 12112 64 12113
spec 12122 12079 12123
subst 12085 12087 11958 12119 12124
* 532 1
+ 6963 12126
+ 854 12127
+ 2548 11946
= 12129 12097
= 11946 1
+ 64 1470
+ 6963 12132
+ 6987 894
+ 2640 12134
= 12135 1
+ 6963 1470
+ 64 12137
+ 2640 894
+ 6987 12139
= 12140 7005
spec 9234 1470 9235
refl 12138
law 12143
subst 12141 12137 12079 12142 12144
+ 2640 7005
= 12146 11989
spec 9413 64 9414
spec 12147 1470 12148
subst 12136 12138 12080 12145 12149
= 11946 8357
= 11945 1
* 11963 1
* 11965 5
= 12154 1
+ 59 6489
+ 69 6808
= 12157 1
+ 64 6489
+ 6987 6808
= 12160 7005
refl 12159
law 12162
subst 12161 6489 1470 6817 12163
= 12157 6821
refl 12156
law 12166
subst 12165 59 64 8417 12167
subst 12158 12159 12132 12164 12168
spec 12054 1 12060
subst 12155 12156 12132 12169 12170
= 11945 64
refl 12126
law 12173
subst 12172 532 11963 12072 12174
subst 12152 12153 12132 12171 12175
refl 12127
law 12177
subst 12151 12126 12132 12176 12178
subst 12131 12133 12080 12150 12179
refl 12128
law 12181
subst 12130 12127 12080 12180 12182
+ 1 11946
= 11947 12184
+ 11921 12127
refl 12186
law 12187
subst 12185 11921 854 12011 12188
subst 11955 12128 12081 12183 12189
subst 11955 12081 11958 12125 12190
subst 11955 11958 11959 12078 12191
subst 11949 113 17 11954 12192
subst 11939 532 127 11944 12193
mp 11935 11936 12194
intro 12195
mp 11932 1066 12196
intro 12197
gen 12198
mp 116 1066 12199
intro 12200
dne 12201
mp 11926 1066 12202
intro 12203
gen 12204
mp 131 1066 12205
intro 12206
dne 12207
intro 12208
intro 12209
gen 12210
gen 12211
gen 12212
gen 12213
mp 158 11920 12214
intro 12215
+ 252 112
+ 12217 1
= 12218 133
imp 12219 89
all 12220
imp 12221 89
+ 569 127
+ 12223 1
= 12224 12217
imp 12225 89
all 12226
imp 12227 89
+ 12217 8
= 12229 133
spec 12226 8 1066
+ 12223 18
= 12232 4000
+ 6117 1
= 12232 12234
= 12232 1
+ 112 252
+ 5 12237
+ 1 12238
+ 532 113
+ 6117 3814
= 1 12241
= 12241 1
+ 11963 4000
+ 11965 11885
= 12245 1
+ 1 12237
+ 5 12247
spec 32 12237 6598
+ 252 4000
+ 5 12250
+ 569 11885
+ 17 12252
= 12253 25
= 12252 1
+ 1 12217
+ 5 12223
= 12257 8
spec 6435 112 6436
refl 12256
law 12260
subst 12258 12217 12237 12259 12261
+ 569 8
+ 5 3742
= 12263 12264
+ 576 8
+ 5 2016
= 12266 12267
all 12268
spec 34 252 1066
spec 12269 1 12270
spec 12265 112 12271
subst 12255 12256 12247 12262 12272
refl 12251
law 12274
subst 12254 12250 12247 12273 12275
+ 11965 1
+ 17 3742
= 12277 12278
spec 6230 252 6231
spec 12279 4000 12280
subst 12246 12251 12248 12276 12281
subst 12246 12248 12239 12249 12282
+ 11963 113
+ 11965 3814
= 12285 12277
refl 12284
law 12287
subst 12286 113 4000 11522 12288
+ 1 3814
= 12241 12290
refl 12240
law 12292
subst 12291 532 11963 12072 12293
subst 12243 12284 12244 12289 12294
subst 12243 12244 12239 12283 12295
subst 12242 12240 12239 12296 12293
+ 12237 13
+ 127 569
+ 12299 6282
= 12300 1
+ 1 11963
+ 112 12302
+ 5 11965
+ 127 12304
= 12305 1
+ 112 11963
+ 1 12307
+ 127 11965
+ 5 12309
= 12310 8
+ 127 25
= 12312 11871
spec 6740 5 6741
spec 12313 252 12314
refl 12308
law 12316
subst 12311 12307 12238 12315 12317
spec 6750 11963 6751
subst 12306 12308 12239 12318 12319
+ 252 13
+ 112 12321
+ 569 6282
+ 127 12323
= 12324 128
= 12323 1
+ 1 532
+ 5 6117
= 12328 8
refl 12327
law 12330
subst 12329 532 11963 12072 12331
spec 12265 5 12271
subst 12326 12327 12302 12332 12333
refl 12322
law 12335
subst 12325 12321 12302 12334 12336
+ 12299 1
+ 127 3742
= 12338 12339
+ 532 1
= 12341 6737
all 12342
spec 23 112 1066
spec 12343 252 12344
spec 12340 13 12345
subst 12301 12322 12303 12337 12346
subst 12301 12303 12239 12320 12347
+ 12237 8
+ 12299 18
= 12350 12338
refl 12349
law 12352
subst 12351 8 13 6540 12353
+ 1 18
= 12232 12355
refl 12229
law 12357
subst 12356 12217 12237 12259 12358
subst 12236 12349 12298 12354 12359
subst 12236 12298 12239 12348 12360
subst 12236 12239 12240 12297 12361
subst 12235 113 17 11954 12362
subst 12233 532 127 11944 12363
mp 12230 12231 12364
intro 12365
mp 12228 1066 12366
intro 12367
gen 12368
mp 116 1066 12369
intro 12370
dne 12371
mp 12222 1066 12372
intro 12373
gen 12374
mp 131 1066 12375
intro 12376
dne 12377
intro 12378
intro 12379
gen 12380
gen 12381
gen 12382
gen 12383
mp 145 12216 12384
intro 12385
= 6748 17
spec 11099 8 1066
+ 252 18
= 12389 1
= 12389 13
= 1 3680
subst 12392 3814 112 1066 3821
refl 112
law 12394
subst 8160 112 3814 12393 12395
+ 1 11885
+ 3680 5
= 1 12398
= 12398 1
+ 3997 5
= 12401 1
+ 5 5080
spec 32 127 6598
+ 17 532
= 12405 25
spec 6505 1 6506
refl 6749
law 12408
subst 12406 128 5080 12407 12409
+ 3997 1
+ 17 3730
= 12411 12412
spec 6230 127 6231
spec 12413 1 12414
subst 12402 6749 12403 12410 12415
subst 12402 12403 12397 12404 12416
= 12398 13
spec 6505 5 6506
refl 7054
law 12420
subst 12418 3814 11885 12419 12421
subst 12400 11894 12397 12417 12422
subst 12399 7054 12397 12423 12421
+ 127 13
+ 252 6282
= 12426 1
+ 5 3680
= 12428 8
refl 12290
law 12430
subst 12429 3814 11885 12419 12431
all 12265
spec 34 127 1066
spec 12433 1 12434
spec 6739 5 12435
subst 12427 12290 12397 12432 12436
= 12389 3730
refl 6748
law 12439
subst 12438 8 13 6540 12440
subst 12390 12425 12397 12437 12441
subst 12390 12397 7054 12424 12442
subst 12391 3814 112 12396 12443
subst 12390 113 17 11954 12444
mp 12387 12388 12445
intro 12446
mp 11101 1066 12447
intro 12448
gen 12449
mp 116 1066 12450
intro 12451
dne 12452
mp 5784 1066 12453
intro 12454
gen 12455
mp 116 1066 12456
intro 12457
dne 12458
intro 12459
intro 12460
gen 12461
gen 12462
gen 12463
mp 126 12386 12464
intro 12465
= 8942 1
spec 106 0 1066
= 8944 1
subst 12469 5 1 1066 8948
mp 12467 12468 12470
intro 12471
intro 12472
gen 12473
gen 12474
mp 111 12466 12475
intro 12476
= 8969 193
spec 100 51 1066
= 1 6
subst 12480 193 289 8988 11681
subst 8973 289 193 12481 8971
mp 12478 12479 12482
intro 12483
gen 12484
mp 103 12477 12485
intro 12486
spec 95 1 1066
spec 3 1 1066
mp 3 12488 12489
intro 12490
gen 12491
mp 98 12487 12492
intro 12493
= 8974 1
spec 90 0 1066
mp 12495 12496 8978
intro 12497
gen 12498
mp 93 12494 12499
intro 12500
* 69 193
* 5 193
* 17 12503
= 12502 12504
imp 84 12505
all 12506
* 59 0
* 1 0
* 5 12509
= 12508 12510
ind 84
* 69 0
= 12513 1
* 5 0
* 17 0
= 12516 70
= 1 12515
mul0 1
law 12519
refl 12509
law 12521
subst 12518 12509 0 12520 12522
refl 12515
law 12524
subst 12517 0 12509 12523 12525
= 1 12516
mul0 5
law 12528
subst 12527 12515 0 12529 12525
subst 10504 12515 12510 12526 12530
mul0 59
law 12532
subst 12514 0 12510 12531 12533
mp 12511 12512 12534
* 406 6
= 12536 1
+ 82 69
* 406 5
+ 12539 406
= 12540 1
+ 83 69
+ 9664 406
= 12543 1
+ 59 5
* 17 12545
+ 69 17
* 112 12547
= 12548 311
* 17 6
= 1 12550
mulS 5 1
law 12552
refl 12503
law 12554
subst 12551 12503 12545 12553 12555
refl 12546
law 12557
subst 12549 12545 12503 12556 12558
= 1 12548
+ 69 1
* 112 12561
+ 9664 311
= 12562 12563
spec 7189 59 7190
spec 12564 5 12565
subst 12560 12546 12542 12566 12558
subst 12544 12546 12504 12559 12567
= 12540 8722
refl 12538
law 12570
subst 12569 82 83 1066 12571
subst 12541 12542 12504 12568 12572
mulS 69 1
law 12574
subst 12537 12538 12504 12573 12575
intro 12576
gen 12577
mp 12507 12535 12578
gen 12579
gen 12580
mp 87 12501 12581
intro 12582
+ 112 17
* 12584 5
= 12585 1
* 1 18
* 5 12584
= 12588 1
+ 2454 64
+ 6963 6987
= 12591 1
+ 70 64
+ 148 6987
+ 148 1
= 12594 12595
spec 66 1 1066
spec 65 5 12597
refl 12593
law 12599
subst 12596 64 59 12598 12600
+ 1 6987
= 12591 12602
spec 65 17 12597
refl 12590
law 12605
subst 12603 2454 70 12604 12606
subst 12592 12593 77 12601 12607
* 5 113
+ 6963 59
= 12609 12610
spec 73 17 6378
spec 12611 5 12612
subst 12589 12590 77 12608 12613
* 12584 1
* 1 12584
= 12615 12616
spec 66 18 1066
spec 12617 1 12618
subst 12586 12587 77 12614 12619
gen 12620
gen 12621
gen 12622
mp 81 12583 12623
intro 12624
* 17 11705
* 17 193
+ 69 12627
= 12626 12628
imp 72 12629
all 12630
* 5 8974
+ 59 12515
= 12632 12633
ind 72
* 17 8942
= 12636 1
= 69 1
+ 59 0
+ 69 0
= 12640 12561
refl 12639
law 12642
subst 12641 0 12515 12530 12643
= 1 12640
add0 59
law 12646
subst 12645 12639 59 12647 12643
subst 12638 12639 12633 12644 12648
= 12636 70
refl 12632
law 12651
subst 12650 8974 1 8978 12652
subst 12637 59 12633 12649 12653
mp 12634 12635 12654
* 112 11719
= 12656 1
* 17 9
s 18
* 112 12659
= 12660 1
+ 68 17
* 112 18
+ 12663 112
= 12664 1
+ 71 17
+ 406 148
+ 12667 112
= 12668 1
+ 70 17
+ 69 12670
+ 148 112
+ 406 12672
+ 406 1
= 12673 12674
* 112 6
= 1 12676
mulS 17 1
law 12678
refl 12627
law 12680
subst 12677 12627 12670 12679 12681
refl 12671
law 12683
subst 12675 12670 12627 12682 12684
+ 12667 1
+ 406 12595
= 12686 12687
+ 6958 5
+ 12689 1
+ 6958 8
= 12690 12691
all 12692
spec 23 69 1066
spec 12693 70 12694
spec 12688 17 12695
subst 12669 12671 12628 12685 12696
= 12664 4000
refl 12662
law 12699
subst 12698 68 71 1066 12700
subst 12665 12666 12628 12697 12701
mulS 17 8
law 12703
subst 12661 12662 12628 12702 12704
= 12656 311
addS 5 1
law 12707
refl 12626
law 12709
subst 12706 11705 9 12708 12710
subst 12657 12658 12628 12705 12711
intro 12712
gen 12713
mp 12631 12655 12714
gen 12715
gen 12716
mp 75 12625 12717
intro 12718
= 12503 10530
imp 65 12720
all 12721
= 12509 48
ind 65
= 12515 1
* 0 5
= 1 12726
spec 49 1 1066
refl 48
law 12729
subst 12727 48 0 12728 12730
subst 12725 0 48 12731 12520
mp 12723 12724 12732
= 12550 1
= 12547 1
+ 64 5
* 6 17
= 1 12737
spec 62 1 1066
spec 61 5 12739
refl 10530
law 12741
subst 12738 10530 12736 12740 12742
= 12547 42
refl 12545
law 12745
subst 12744 59 64 1066 12746
subst 12735 12736 10530 12743 12747
subst 12734 12545 10530 12748 12553
intro 12749
gen 12750
mp 12722 12733 12751
gen 12752
mp 67 12719 12753
intro 12754
* 6 193
+ 12503 193
= 12756 12757
imp 61 12758
all 12759
+ 12509 0
= 10654 12761
ind 61
= 10658 1
+ 12515 0
= 1 12765
add0 12509
law 12767
refl 12761
law 12769
subst 12766 12761 12509 12768 12770
subst 10504 12509 12761 12771 12523
subst 12764 0 12761 12772 10662
mp 12762 12763 12773
* 168 6
= 12775 1
+ 9198 168
= 12777 1
+ 60 6
+ 69 5
+ 12780 168
= 12781 1
+ 60 5
s 12783
+ 12780 17
s 12785
= 12786 1
+ 12545 1
s 12788
+ 12547 5
s 12790
= 12791 1
+ 12545 193
+ 12547 6
= 12794 11707
refl 12793
law 12796
subst 12795 12545 12503 12556 12797
= 1 12794
addS 12545 1
law 12800
subst 12799 12793 12789 12801 12797
subst 12792 12793 12757 12798 12802
= 12786 193
+ 12780 1
+ 12561 5
= 12805 12806
+ 502 1
+ 12674 5
= 12808 12809
all 12810
spec 29 59 1066
spec 12811 1 12812
spec 12807 5 12813
refl 12784
law 12815
subst 12804 12783 12788 12814 12816
subst 12787 12789 12757 12803 12817
addS 60 5
law 12819
subst 12782 12784 12757 12818 12820
= 12777 11711
subst 12822 58 60 1066 10782
subst 12778 12779 12757 12821 12823
mulS 6 1
law 12825
subst 12776 10780 12757 12824 12826
intro 12827
gen 12828
mp 12760 12774 12829
gen 12830
mp 63 12755 12831
intro 12832
* 51 193
= 12834 193
imp 56 12835
all 12836
* 51 0
= 12838 0
ind 56
mul0 51
law 12841
mp 12839 12840 12842
* 51 6
= 12844 1
+ 55 51
+ 218 51
= 12847 1
+ 55 0
s 12849
+ 218 0
s 12851
= 12852 1
s 55
= 219 193
refl 12854
law 12856
subst 12855 55 1 1066 12857
= 12852 193
add0 55
law 12860
refl 12850
law 12862
subst 12859 12849 55 12861 12863
subst 12853 12854 193 12858 12864
addS 55 0
law 12866
subst 12848 12850 193 12865 12867
mulS 51 1
law 12869
subst 12845 12846 193 12868 12870
intro 12871
gen 12872
mp 12837 12843 12873
mp 57 12833 12874
intro 12875
= 6324 1
+ 12509 1
+ 12515 5
= 12879 1
= 12879 13
refl 12878
law 12882
subst 12881 12509 0 12520 12883
subst 12880 2 1 12489 12884
mulS 1 0
law 12886
subst 12877 12878 1 12885 12887
gen 12888
mp 54 12876 12889
intro 12890
* 0 193
= 12892 0
imp 49 12893
all 12894
* 0 0
= 12896 0
ind 49
mul0 0
law 12899
mp 12897 12898 12900
* 0 6
= 12902 1
+ 48 0
+ 12726 0
= 12905 1
add0 48
law 12907
subst 12906 48 0 1066 12908
mulS 0 1
law 12910
subst 12903 12904 0 12909 12911
intro 12912
gen 12913
mp 12895 12901 12914
mp 50 12891 12915
intro 12916
= 113 25
imp 12918 1672
= 128 8
= 127 5
imp 12920 12921
all 12922
spec 40 17 1066
spec 12923 5 12924
spec 12919 1 12925
= 135 1
= 11767 1
spec 14 5 8970
subst 12928 13 8 12929 1066
subst 12927 42 8 12930 11803
mp 36 12926 12931
intro 12932
gen 12933
gen 12934
gen 12935
mp 47 12917 12936
intro 12937
+ 17 193
= 12939 11705
imp 12940 37
imp 38 12941
all 12942
= 8942 8974
imp 12944 104
ind 38
subst 12469 8974 1 8978 1066
subst 1146 8942 1 12947 11724
intro 12948
mp 12945 12946 12949
= 11762 9
inj 25 8
law 12952
+ 112 6
= 12954 1
subst 12955 11705 9 12708 1066
= 1 12954
addS 17 1
law 12958
refl 12939
law 12960
subst 12957 12939 11762 12959 12961
subst 11765 12939 9 12956 12962
mp 12951 12953 12963
mp 36 1066 12964
intro 12965
intro 12966
gen 12967
mp 12943 12950 12968
gen 12969
gen 12970
mp 41 12938 12971
intro 12972
+ 112 18
= 12974 1
+ 12584 5
= 12976 1
+ 6282 1
+ 17 112
+ 12979 1
= 12980 7032
spec 6230 17 6231
spec 12981 1 12982
= 12976 13
spec 4001 5 4002
refl 19
law 12986
subst 12984 18 6282 12985 12987
subst 12977 12978 31 12983 12988
= 1 12976
+ 12584 1
= 12991 7031
spec 7056 5 7057
spec 12992 1 12993
subst 12990 19 20 12994 12987
subst 12975 19 31 12989 12995
gen 12996
gen 12997
gen 12998
mp 35 12973 12999
intro 13000
+ 17 13
+ 135 17
= 1 13003
spec 7056 1 7057
spec 6229 5 13005
refl 26
law 13007
subst 13004 26 13002 13006 13008
= 12974 113
refl 20
law 13011
subst 13010 8 13 6540 13012
subst 12975 13002 26 13009 13013
subst 12977 20 26 13014 12994
gen 13015
gen 13016
gen 13017
mp 30 13001 13018
intro 13019
+ 18 193
+ 17 11705
= 13021 13022
imp 21 13023
all 13024
+ 8 0
+ 5 8974
= 13026 13027
ind 21
+ 18 0
= 13030 1
= 18 25
= 1 8942
refl 8974
law 13034
subst 13033 8974 1 8978 13035
refl 8
law 13037
subst 13032 1 8974 13036 13038
add0 8
law 13040
subst 13031 8 13027 13039 13041
mp 13028 13029 13042
+ 12584 6
= 13044 1
s 19
s 12976
= 13047 1
s 20
s 12974
= 13050 1
+ 17 9
+ 112 12659
= 13053 113
= 1 11719
subst 13055 11705 9 12708 11735
refl 13052
law 13057
subst 13054 9 11705 13056 13058
= 1 13053
addS 17 8
law 13061
subst 13060 13052 13049 13062 13058
subst 13051 13052 13022 13059 13063
= 13047 193
refl 13046
law 13066
subst 13065 19 20 1066 13067
subst 13048 13049 13022 13064 13068
addS 18 1
law 13070
subst 13045 13046 13022 13069 13071
intro 13072
gen 13073
mp 13025 13043 13074
gen 13075
gen 13076
mp 24 13020 13077
intro 13078
= 11705 8912
imp 14 13080
all 13081
= 8974 2
ind 14
+ 0 5
= 1 13085
refl 2
law 13087
subst 13086 2 1 12489 13088
subst 12467 1 2 13089 8978
mp 13083 13084 13090
= 12659 1
s 13
= 1 8915
spec 11 1 1066
spec 10 5 13095
subst 13094 8912 13093 13096 8990
= 12659 193
refl 9
law 13099
subst 13098 8 13 1066 13100
subst 13092 13093 8912 13097 13101
subst 11720 9 8912 13102 12708
intro 13103
gen 13104
mp 13082 13091 13105
gen 13106
mp 16 13079 13107
intro 13108
+ 6 193
s 11705
= 13110 13111
imp 10 13112
all 13113
+ 193 0
= 13115 8975
ind 10
+ 6 0
= 13118 1
subst 11656 1 8974 13036 11681
add0 193
law 13121
subst 13119 193 8975 13120 13122
mp 13116 13117 13123
+ 168 6
= 13125 1
s 7
s 8918
= 13128 1
s 9
s 12659
= 13131 193
refl 13130
law 13133
subst 13132 9 11705 13056 13134
= 13128 193
refl 13127
law 13137
subst 13136 7 9 1066 13138
subst 13129 13130 13111 13135 13139
addS 6 1
law 13141
subst 13126 13127 13111 13140 13142
intro 13143
gen 13144
mp 13114 13124 13145
gen 13146
mp 12 13109 13147
intro 13148
+ 0 193
= 13150 193
imp 3 13151
all 13152
+ 0 0
= 13154 0
ind 3
add0 0
law 13157
mp 13155 13156 13158
+ 0 6
= 13160 1
s 2
s 13085
= 13163 193
refl 13162
law 13165
subst 13164 2 1 1066 13166
addS 0 1
law 13168
subst 13161 13162 193 13167 13169
intro 13170
gen 13171
mp 13153 13159 13172
mp 4 13149 13173"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))))))) :=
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
