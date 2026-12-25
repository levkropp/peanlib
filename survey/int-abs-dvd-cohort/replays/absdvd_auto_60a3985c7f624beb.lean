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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
* 0 1
s 2
v n0
+ 3 4
= 5 0
bot
imp 6 7
all 8
imp 9 7
* 1 4
z
= 11 12
imp 10 13
+ 2 0
s 15
+ 16 4
= 17 12
imp 18 7
all 19
imp 20 7
imp 21 13
imp 22 7
imp 14 23
imp 24 7
all 25
all 26"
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
= 2 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 8 6
imp 79 74
all 80
imp 81 74
all 82
= 5 1
= 25 5
imp 85 74
all 86
imp 87 74
imp 84 88
all 89
all 90
v n3
+ 92 1
= 93 17
imp 94 74
all 95
imp 96 74
= 93 5
imp 98 74
all 99
imp 100 74
imp 88 101
imp 97 102
all 103
all 104
all 105
= 7 5
imp 107 74
all 108
imp 109 74
imp 110 74
all 111
s 17
+ 113 1
= 114 5
imp 115 74
all 116
imp 117 74
imp 84 74
imp 118 119
all 120
all 121
= 1 0
imp 123 74
s 1
= 5 125
imp 126 74
all 127
imp 128 74
imp 124 129
all 130
imp 119 118
imp 88 132
all 133
all 134
= 8 17
imp 136 74
all 137
imp 138 74
imp 139 84
imp 88 140
all 141
all 142
+ 66 17
s 144
+ 145 1
= 146 0
imp 147 74
all 148
imp 149 74
= 56 0
imp 150 151
s 66
+ 153 1
= 154 17
imp 155 74
all 156
imp 157 74
imp 158 151
hyp
spec 130 1 160
mp 124 161 160
= 66 0
* 92 17
= 93 164
imp 165 74
all 166
imp 167 74
+ 164 1
= 169 92
imp 170 74
all 171
imp 172 74
= 66 17
s 164
+ 175 1
= 176 92
imp 177 74
all 178
imp 179 74
v n4
* 181 92
s 182
+ 183 1
= 184 5
imp 185 74
all 186
imp 187 74
= 164 1
imp 189 74
imp 188 190
spec 121 66 160
spec 191 17 192
mp 180 193 160
+ 182 1
= 195 5
imp 196 74
all 197
imp 198 74
= 8 182
imp 200 74
all 201
imp 202 74
imp 203 189
imp 199 204
spec 142 66 160
spec 205 17 206
mp 173 207 160
mp 168 208 160
mp 174 194 209
intro 210
= 169 175
imp 212 74
all 213
imp 214 74
= 195 183
imp 216 74
all 217
imp 218 74
imp 188 199
imp 219 220
v n5
* 222 181
+ 223 1
= 224 17
imp 225 74
all 226
imp 227 74
= 224 5
imp 229 74
all 230
imp 231 74
imp 88 232
imp 228 233
all 234
spec 105 66 160
spec 235 153 236
spec 221 17 237
spec 82 66 160
mp 215 238 239
mp 180 240 160
mp 173 211 241
intro 242
dne 243
intro 244
+ 17 67
= 246 66
spec 166 67 160
* 92 5
+ 92 249
* 92 1
= 250 251
= 1 17
refl 5
law 254
subst 253 5 125 160 255
= 250 1
* 1 17
+ 258 17
* 17 125
* 92 6
= 1 261
= 261 1
+ 51 1
* 17 264
+ 51 5
* 92 266
= 267 1
+ 17 258
+ 1 92
= 93 270
spec 15 17 160
spec 271 258 272
* 17 51
+ 274 67
* 92 51
+ 276 249
= 277 1
= 250 93
* 1 92
= 251 280
spec 63 17 160
spec 281 1 282
refl 246
law 284
subst 279 67 258 283 285
+ 1 249
= 277 287
spec 53 17 160
refl 275
law 290
subst 288 274 17 289 291
subst 278 246 269 286 292
* 92 264
+ 276 251
= 294 295
* 181 8
* 181 5
* 181 1
+ 298 299
= 297 300
all 301
spec 71 17 160
spec 302 51 303
spec 296 1 304
subst 268 275 269 293 305
subst 268 269 259 273 306
= 261 251
= 6 1
+ 1 51
spec 15 1 160
spec 14 51 311
+ 5 51
= 1 313
= 313 1
+ 1 0
s 316
+ 5 0
s 318
= 319 125
add0 1
law 321
refl 317
law 323
subst 320 316 1 322 324
addS 1 0
law 326
subst 315 317 125 325 327
refl 310
law 329
subst 314 310 125 328 330
subst 309 310 264 312 331
refl 260
law 333
subst 308 125 264 332 334
subst 263 265 259 307 335
subst 262 260 259 336 334
subst 257 269 259 273 286
subst 257 259 260 337 338
subst 252 125 5 256 339
mp 247 248 340
intro 341
mp 168 245 342
mp 163 160 343
intro 344
gen 345
mp 128 162 346
intro 347
dne 348
mp 151 160 349
intro 350
= 67 0
= 1 5
refl 1
law 354
subst 353 1 0 160 355
mul0 5
law 357
subst 352 0 1 356 358
mp 151 160 359
intro 360
mp 124 351 361
intro 362
dne 363
intro 364
mp 159 160 365
= 2 144
imp 367 74
all 368
imp 369 74
+ 144 1
= 371 0
imp 372 74
all 373
imp 374 74
+ 56 5
= 376 0
+ 164 92
s 378
+ 379 1
= 380 5
imp 381 74
all 382
imp 383 74
= 144 1
imp 385 74
imp 384 386
spec 121 376 160
spec 387 0 388
mp 150 389 160
+ 378 1
= 391 5
imp 392 74
all 393
imp 394 74
= 8 378
imp 396 74
all 397
imp 398 74
imp 399 385
imp 395 400
spec 142 376 160
spec 401 0 402
mp 375 403 160
mp 370 404 160
mp 377 390 405
intro 406
= 371 145
imp 408 74
all 409
imp 410 74
= 391 379
imp 412 74
all 413
imp 414 74
imp 384 395
imp 415 416
+ 182 181
+ 418 1
= 419 17
imp 420 74
all 421
imp 422 74
= 419 5
imp 424 74
all 425
imp 426 74
imp 88 427
imp 423 428
all 429
s 376
spec 105 376 160
spec 430 431 432
spec 417 0 433
spec 82 376 160
mp 411 434 435
mp 150 436 160
mp 375 407 437
intro 438
dne 439
intro 440
spec 77 376 160
mp 370 441 442
intro 443
mp 152 366 444
intro 445
gen 446
gen 447
intro 448
= 114 17
imp 450 74
all 451
imp 452 74
spec 111 5 160
s 92
+ 455 1
= 456 17
imp 457 74
all 458
imp 459 74
= 456 5
imp 461 74
all 462
imp 463 74
imp 88 464
imp 460 465
s 181
+ 467 1
= 468 17
imp 469 74
all 470
imp 471 74
= 468 5
imp 473 74
all 474
imp 475 74
imp 88 476
imp 472 477
all 478
spec 105 6 160
spec 479 1 480
spec 466 5 481
= 17 1
imp 483 74
imp 484 464
imp 101 485
spec 134 5 160
spec 486 1 487
mp 88 488 160
mp 119 489 160
mp 118 482 490
mp 139 491 160
mp 453 454 492
intro 493
dne 494
intro 495
intro 496
gen 497
gen 498
mp 143 449 499
intro 500
= 468 92
imp 502 74
all 503
imp 504 74
spec 503 1 160
+ 467 5
= 507 1
+ 92 5
= 1 92
+ 181 17
= 1 511
refl 509
law 513
subst 512 509 17 160 514
refl 17
law 516
subst 510 17 509 515 517
+ 181 1
= 507 519
+ 51 270
+ 92 125
+ 181 6
= 1 523
= 523 1
+ 92 264
+ 181 266
= 527 1
+ 51 93
+ 181 5
+ 51 530
= 531 264
+ 1 181
= 519 533
spec 15 92 160
spec 534 1 535
refl 529
law 537
subst 532 93 270 536 538
+ 181 264
+ 51 519
= 540 541
+ 222 8
+ 222 1
+ 5 544
= 543 545
all 546
spec 34 92 160
spec 547 51 548
spec 542 1 549
subst 528 529 521 539 550
= 523 519
refl 522
law 553
subst 552 125 264 332 554
subst 525 526 521 551 555
subst 524 522 521 556 554
+ 51 92
+ 558 1
+ 51 181
+ 560 5
= 561 1
+ 560 1
= 563 541
+ 266 1
+ 51 8
= 565 566
all 567
spec 23 51 160
spec 568 92 569
spec 564 1 570
subst 562 529 521 539 571
= 507 13
= 467 1
+ 92 51
spec 534 51 535
+ 181 51
= 1 577
= 577 1
+ 92 0
s 580
+ 181 0
s 582
= 583 125
add0 92
law 585
refl 581
law 587
subst 584 580 92 586 588
addS 92 0
law 590
subst 579 581 455 589 591
refl 575
law 593
subst 578 575 455 592 594
subst 574 575 558 576 595
refl 456
law 597
subst 573 455 558 596 598
subst 508 559 521 572 599
subst 508 521 522 557 600
subst 520 125 5 256 601
subst 508 509 17 518 602
mp 457 506 603
intro 604
mp 505 160 605
intro 606
gen 607
mp 128 162 608
intro 609
dne 610
mp 460 160 611
intro 612
= 92 1
= 92 93
= 1 580
+ 17 0
add0 17
law 618
refl 617
law 620
subst 616 617 17 619 621
subst 615 0 1 356 622
subst 614 25 5 160 623
mp 37 160 624
intro 625
dne 626
mp 460 160 627
intro 628
mp 124 613 629
intro 630
dne 631
mp 460 160 632
intro 633
gen 634
mp 87 160 635
intro 636
dne 637
intro 638
intro 639
gen 640
gen 641
mp 135 501 642
intro 643
= 125 0
imp 645 74
= 6 125
imp 647 74
all 648
imp 649 74
imp 646 650
imp 130 651
all 652
= 0 0
imp 654 74
= 0 125
imp 656 74
all 657
imp 658 74
imp 655 659
ind 130
refl 0
law 662
mp 654 160 663
intro 664
dne 665
intro 666
mp 660 661 667
= 125 125
spec 648 1 160
refl 125
law 671
mp 669 670 672
intro 673
intro 674
intro 675
gen 676
mp 653 668 677
mp 131 644 678
intro 679
mp 118 482 160
spec 90 1 160
spec 89 5 682
subst 253 5 1 160 255
mp 353 683 684
mp 139 681 685
mp 453 454 686
intro 687
intro 688
gen 689
gen 690
mp 122 680 691
intro 692
nz 1
law 694
+ 5 125
= 696 318
+ 1 6
= 698 316
= 6 0
imp 699 700
+ 1 113
= 702 13
= 113 5
imp 703 704
all 705
spec 46 125 160
spec 706 0 707
spec 701 5 708
+ 17 6
= 710 1
+ 113 5
= 712 1
= 1 617
add0 5
law 715
refl 318
law 717
subst 714 318 5 716 718
subst 713 5 318 719 160
+ 51 13
= 1 712
+ 51 17
+ 723 5
= 724 1
+ 51 18
= 726 264
= 25 42
spec 15 5 160
spec 728 1 729
refl 566
law 731
subst 727 8 13 730 732
+ 723 1
+ 51 25
= 734 735
spec 568 5 569
spec 736 1 737
subst 725 566 721 733 738
= 712 13
= 113 1
spec 728 51 729
+ 17 51
= 1 743
= 743 1
s 617
= 746 125
refl 319
law 748
subst 747 318 5 716 749
addS 5 0
law 751
subst 745 319 6 750 752
refl 313
law 754
subst 744 313 6 753 755
subst 741 313 266 742 756
refl 7
law 758
subst 740 6 266 757 759
subst 713 565 721 739 760
subst 722 7 721 761 759
+ 5 264
+ 17 266
= 764 1
+ 17 264
= 766 735
+ 92 8
+ 5 93
= 768 769
all 770
spec 34 5 160
spec 771 51 772
spec 767 1 773
subst 765 566 721 733 774
= 710 25
refl 696
law 777
subst 776 125 264 332 778
subst 711 763 721 775 779
subst 711 721 7 762 780
subst 711 7 318 720 781
mp 697 709 782
mp 645 695 783
mp 74 160 784
intro 785
gen 786
mp 109 160 787
intro 788
dne 789
intro 790
gen 791
mp 112 693 792
intro 793
= 519 17
imp 795 74
all 796
imp 797 74
= 544 92
imp 799 74
all 800
imp 801 74
+ 181 8
= 803 17
spec 800 8 160
+ 222 18
= 806 1
= 1 530
refl 93
law 809
subst 808 93 17 160 810
subst 510 17 93 811 517
= 806 13
= 1 181
+ 222 17
= 1 815
refl 530
law 817
subst 816 530 92 160 818
refl 92
law 820
subst 814 92 530 819 821
+ 5 181
+ 1 823
+ 530 1
+ 815 5
= 1 826
= 826 1
+ 823 1
+ 17 222
+ 830 5
= 831 1
+ 5 533
spec 771 1 772
spec 32 181 834
+ 5 519
+ 222 5
+ 17 837
= 838 25
+ 1 222
= 544 840
spec 15 181 160
spec 841 1 842
refl 836
law 844
subst 839 519 533 843 845
+ 830 1
+ 17 544
= 847 848
+ 509 1
= 850 768
all 851
spec 23 5 160
spec 852 181 853
spec 849 1 854
subst 832 836 833 846 855
subst 832 833 824 835 856
= 826 13
spec 841 5 842
refl 825
law 860
subst 858 530 823 859 861
subst 828 829 824 857 862
subst 827 825 824 863 861
+ 181 13
+ 5 17
+ 222 866
= 867 1
+ 1 530
+ 5 815
= 870 8
refl 869
law 872
subst 871 530 823 859 873
v n6
+ 875 8
+ 875 1
+ 5 877
= 876 878
all 879
spec 34 181 160
spec 880 1 881
spec 546 5 882
subst 868 869 824 874 883
= 806 544
refl 803
law 886
subst 885 8 13 730 887
subst 807 865 824 884 888
subst 807 824 825 864 889
subst 813 530 92 822 890
subst 807 93 17 812 891
mp 804 805 892
intro 893
mp 802 160 894
intro 895
gen 896
mp 96 160 897
intro 898
dne 899
mp 798 160 900
intro 901
gen 902
mp 96 160 903
intro 904
dne 905
intro 906
intro 907
gen 908
gen 909
gen 910
mp 106 794 911
intro 912
= 318 1
spec 86 0 160
= 617 1
subst 916 5 1 160 716
mp 914 915 917
intro 918
intro 919
gen 920
gen 921
mp 91 913 922
intro 923
= 310 125
spec 80 51 160
= 1 6
subst 927 125 264 332 672
subst 315 264 125 928 312
mp 925 926 929
intro 930
gen 931
mp 83 924 932
intro 933
spec 75 1 160
spec 3 1 160
mp 3 935 936
intro 937
gen 938
mp 78 934 939
intro 940
* 17 696
+ 66 260
= 942 943
imp 69 944
all 945
* 5 316
* 5 0
+ 56 948
= 947 949
ind 69
* 17 318
= 952 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 956 957
* 17 0
= 1 959
refl 948
law 961
subst 960 948 0 358 962
refl 955
law 964
subst 958 0 948 963 965
= 1 956
add0 56
law 968
subst 967 955 56 969 965
subst 954 955 949 966 970
= 952 67
refl 947
law 973
subst 972 316 1 322 974
subst 953 56 949 971 975
mp 950 951 976
* 92 710
= 978 1
* 17 9
s 18
* 92 981
= 982 1
+ 65 17
* 92 18
+ 985 92
= 986 1
+ 68 17
+ 164 249
+ 989 92
= 990 1
+ 67 17
+ 66 992
+ 249 92
+ 164 994
= 995 169
mulS 17 1
law 997
subst 262 260 992 998 334
refl 993
law 1000
subst 996 992 260 999 1001
+ 989 1
+ 249 1
+ 164 1004
= 1003 1005
+ 182 5
+ 1007 1
+ 182 8
= 1008 1009
all 1010
spec 23 66 160
spec 1011 67 1012
spec 1006 17 1013
subst 991 993 943 1002 1014
= 986 270
refl 984
law 1017
subst 1016 65 68 160 1018
subst 987 988 943 1015 1019
mulS 17 8
law 1021
subst 983 984 943 1020 1022
= 978 251
addS 5 1
law 1025
refl 942
law 1027
subst 1024 696 9 1026 1028
subst 979 980 943 1023 1029
intro 1030
gen 1031
mp 946 977 1032
gen 1033
gen 1034
mp 72 941 1035
intro 1036
* 5 125
* 125 5
= 1038 1039
imp 62 1040
all 1041
* 1 0
= 1043 48
ind 62
= 948 1
* 0 5
= 1 1047
spec 49 1 160
refl 48
law 1050
subst 1048 48 0 1049 1051
mul0 1
law 1053
subst 1046 0 48 1052 1054
mp 1044 1045 1055
* 17 6
= 1057 1
+ 61 5
* 6 17
= 1 1060
spec 59 1 160
spec 58 5 1062
refl 1039
law 1064
subst 1061 1039 1059 1063 1065
= 144 42
refl 376
law 1068
subst 1067 56 61 160 1069
subst 385 1059 1039 1066 1070
mulS 5 1
law 1072
subst 1058 376 1039 1071 1073
intro 1074
gen 1075
mp 1042 1056 1076
gen 1077
mp 64 1037 1078
intro 1079
* 6 125
+ 1038 125
= 1081 1082
imp 58 1083
all 1084
* 125 0
+ 1043 0
= 1086 1087
ind 58
* 6 0
= 1090 1
= 0 1
+ 948 0
= 1 1093
add0 1043
law 1095
refl 1087
law 1097
subst 1094 1087 1043 1096 1098
= 1 948
refl 1043
law 1101
subst 1100 1043 0 1054 1102
subst 1092 1043 1087 1099 1103
mul0 125
law 1105
subst 1091 0 1087 1104 1106
mp 1088 1089 1107
* 113 6
= 1109 1
+ 55 6
* 113 5
+ 1112 113
= 1113 1
+ 57 6
+ 66 5
+ 1116 113
= 1117 1
+ 57 5
s 1119
+ 1116 17
s 1121
= 1122 1
+ 376 1
s 1124
+ 144 5
s 1126
= 1127 1
+ 376 125
+ 144 6
= 1130 698
= 1 1057
refl 1038
law 1133
subst 1132 1038 376 1073 1134
refl 1129
law 1136
subst 1131 376 1038 1135 1137
= 1 1130
addS 376 1
law 1140
subst 1139 1129 1125 1141 1137
subst 1128 1129 1082 1138 1142
= 1122 125
+ 1116 1
+ 957 5
= 1145 1146
+ 164 5
+ 1148 1
+ 169 5
= 1149 1150
all 1151
spec 29 56 160
spec 1152 1 1153
spec 1147 5 1154
refl 1120
law 1156
subst 1144 1119 1124 1155 1157
subst 1123 1125 1082 1143 1158
addS 57 5
law 1160
subst 1118 1120 1082 1159 1161
= 1113 702
refl 1111
law 1164
subst 1163 55 57 160 1165
subst 1114 1115 1082 1162 1166
mulS 6 1
law 1168
subst 1110 1111 1082 1167 1169
intro 1170
gen 1171
mp 1085 1108 1172
gen 1173
mp 60 1080 1174
intro 1175
* 5 51
= 1177 1
+ 1043 1
+ 948 5
= 1180 1
= 1180 13
refl 1179
law 1183
subst 1182 1043 0 1054 1184
subst 1181 2 1 936 1185
mulS 1 0
law 1187
subst 1178 1179 1 1186 1188
gen 1189
mp 54 1176 1190
intro 1191
* 0 125
= 1193 0
imp 49 1194
all 1195
* 0 0
= 1197 0
ind 49
mul0 0
law 1200
mp 1198 1199 1201
* 0 6
= 1203 1
+ 48 0
+ 1047 0
= 1206 1
add0 48
law 1208
subst 1207 48 0 160 1209
mulS 0 1
law 1211
subst 1204 1205 0 1210 1212
intro 1213
gen 1214
mp 1196 1202 1215
mp 50 1192 1216
intro 1217
= 93 25
= 92 17
imp 1219 1220
= 519 8
= 181 5
imp 1222 1223
all 1224
spec 40 17 160
spec 1225 5 1226
spec 1221 1 1227
= 509 1
+ 5 92
= 1230 1
spec 14 5 311
subst 1231 13 8 1232 160
spec 271 1 272
subst 1229 42 8 1233 1234
mp 36 1228 1235
intro 1236
gen 1237
gen 1238
gen 1239
mp 47 1218 1240
intro 1241
+ 17 125
= 1243 696
imp 1244 37
imp 38 1245
all 1246
= 318 316
imp 1248 84
ind 38
subst 916 316 1 322 160
subst 483 318 1 1251 719
intro 1252
mp 1249 1250 1253
s 25
= 1255 9
inj 25 8
law 1257
s 509
= 1259 1
+ 92 6
= 1261 1
subst 1262 696 9 1026 160
= 1 1261
addS 17 1
law 1265
refl 1243
law 1267
subst 1264 1243 1255 1266 1268
subst 1260 1243 9 1263 1269
mp 1256 1258 1270
mp 36 160 1271
intro 1272
intro 1273
gen 1274
mp 1247 1254 1275
gen 1276
gen 1277
mp 41 1242 1278
intro 1279
+ 92 18
= 1281 1
+ 92 17
+ 1283 5
= 1284 1
+ 866 1
+ 17 92
+ 1287 1
+ 17 93
= 1288 1289
spec 852 17 853
spec 1290 1 1291
= 1284 13
spec 271 5 272
refl 19
law 1295
subst 1293 18 866 1294 1296
subst 1285 1286 31 1292 1297
= 1 1284
+ 1283 1
+ 92 25
= 1300 1301
= 825 803
all 1303
spec 23 17 160
spec 1304 5 1305
spec 1302 1 1306
subst 1299 19 20 1307 1296
subst 1282 19 31 1298 1308
gen 1309
gen 1310
gen 1311
mp 35 1280 1312
intro 1313
+ 17 13
+ 509 17
= 1 1316
spec 1304 1 1305
spec 851 5 1318
refl 26
law 1320
subst 1317 26 1315 1319 1321
= 1281 93
refl 20
law 1324
subst 1323 8 13 730 1325
subst 1282 1315 26 1322 1326
subst 1285 20 26 1327 1307
gen 1328
gen 1329
gen 1330
mp 30 1314 1331
intro 1332
+ 18 125
+ 17 696
= 1334 1335
imp 21 1336
all 1337
+ 8 0
+ 5 316
= 1339 1340
ind 21
+ 18 0
= 1343 1
= 18 25
= 1 318
refl 316
law 1347
subst 1346 316 1 322 1348
refl 8
law 1350
subst 1345 1 316 1349 1351
add0 8
law 1353
subst 1344 8 1340 1352 1354
mp 1341 1342 1355
+ 1283 6
= 1357 1
s 19
s 1284
= 1360 1
s 20
s 1281
= 1363 1
+ 17 9
+ 92 981
= 1366 93
= 1 710
subst 1368 696 9 1026 778
refl 1365
law 1370
subst 1367 9 696 1369 1371
= 1 1366
addS 17 8
law 1374
subst 1373 1365 1362 1375 1371
subst 1364 1365 1335 1372 1376
= 1360 125
refl 1359
law 1379
subst 1378 19 20 160 1380
subst 1361 1362 1335 1377 1381
addS 18 1
law 1383
subst 1358 1359 1335 1382 1384
intro 1385
gen 1386
mp 1338 1356 1387
gen 1388
gen 1389
mp 24 1333 1390
intro 1391
+ 125 5
= 696 1393
imp 14 1394
all 1395
= 316 2
ind 14
+ 0 5
= 1 1399
refl 2
law 1401
subst 1400 2 1 936 1402
subst 914 1 2 1403 322
mp 1397 1398 1404
= 981 1
s 13
+ 6 17
= 1 1408
spec 11 1 160
spec 10 5 1410
refl 1393
law 1412
subst 1409 1393 1407 1411 1413
= 981 125
refl 9
law 1416
subst 1415 8 13 160 1417
subst 1406 1407 1393 1414 1418
subst 711 9 1393 1419 1026
intro 1420
gen 1421
mp 1396 1405 1422
gen 1423
mp 16 1392 1424
intro 1425
+ 6 125
s 696
= 1427 1428
imp 10 1429
all 1430
+ 125 0
= 1432 317
ind 10
+ 6 0
= 1435 1
subst 647 1 316 1349 672
add0 125
law 1438
subst 1436 125 317 1437 1439
mp 1433 1434 1440
+ 113 6
= 1442 1
s 7
s 712
= 1445 1
s 9
s 981
= 1448 125
refl 1447
law 1450
subst 1449 9 696 1369 1451
= 1445 125
refl 1444
law 1454
subst 1453 7 9 160 1455
subst 1446 1447 1428 1452 1456
addS 6 1
law 1458
subst 1443 1444 1428 1457 1459
intro 1460
gen 1461
mp 1431 1441 1462
gen 1463
mp 12 1426 1464
intro 1465
+ 0 125
= 1467 125
imp 3 1468
all 1469
+ 0 0
= 1471 0
ind 3
add0 0
law 1474
mp 1472 1473 1475
+ 0 6
= 1477 1
s 2
s 1399
= 1480 125
refl 1479
law 1482
subst 1481 2 1 160 1483
addS 0 1
law 1485
subst 1478 1479 125 1484 1486
intro 1487
gen 1488
mp 1470 1476 1489
mp 4 1466 1490"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (n0 * n1)) + n2) = n0) → False)) → False) → ((n0 * n1) = 0)) → ((((∀ n2 : Nat, ((((Nat.succ ((n0 * n1) + n0)) + n2) = 0) → False)) → False) → ((n0 * n1) = 0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (n0 * n1)) + n2) = n0)) → ((n0 * n1) = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ ((n0 * n1) + n0)) + n2) = 0)) → ((n0 * n1) = 0))))) :=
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
