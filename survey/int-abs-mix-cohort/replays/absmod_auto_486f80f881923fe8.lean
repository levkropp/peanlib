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
  peanis_table% "v n5
v n2
z
v n1
* 2 3
v n6
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
imp 25 25
imp 26 19
imp 26 27
imp 28 19
+ 1 15
+ 0 30
+ 12 8
+ 11 32
= 31 33
imp 34 19
all 35
imp 36 19
imp 37 19
all 38
imp 39 19
imp 25 40
imp 40 25
imp 42 19
imp 41 43
imp 44 19
imp 45 19
imp 29 46
imp 47 19
all 48
all 49
all 50
all 51
all 52"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
v n5
* 0 5
v n6
* 75 1
+ 74 76
+ 17 77
+ 73 78
v n4
v n3
* 75 5
+ 82 42
+ 81 83
+ 80 84
= 79 85
bot
imp 86 87
all 88
imp 89 87
imp 90 87
all 91
imp 92 87
+ 17 83
+ 73 94
+ 81 77
+ 80 96
= 95 97
imp 98 87
all 99
imp 100 87
imp 101 87
all 102
imp 103 87
imp 93 104
imp 104 93
imp 106 87
imp 105 107
imp 108 87
imp 93 93
imp 110 87
imp 110 111
imp 112 87
hyp
intro 114
mp 110 114 115
mp 110 116 115
intro 117
mp 113 114 118
v n7
* 120 5
+ 121 42
+ 81 122
+ 75 123
* 120 1
+ 74 125
+ 80 126
+ 73 127
= 124 128
imp 129 87
all 130
imp 131 87
imp 132 87
all 133
imp 134 87
v n8
* 136 5
+ 137 42
+ 80 138
+ 120 139
* 136 1
+ 74 141
+ 73 142
+ 75 143
= 140 144
imp 145 87
all 146
imp 147 87
imp 148 87
all 149
imp 150 87
spec 149 1 114
+ 76 74
+ 17 153
+ 73 154
+ 42 82
+ 81 156
+ 80 157
= 155 158
spec 130 5 114
* 79 45
* 85 0
+ 161 162
* 85 45
* 79 0
+ 164 165
= 163 166
+ 155 166
+ 158 166
= 168 169
* 0 17
+ 121 171
+ 81 172
+ 75 173
+ 174 1
* 120 17
+ 74 176
+ 80 177
+ 73 178
+ 179 1
= 175 180
= 174 179
imp 181 182
* 136 17
* 0 81
+ 184 185
+ 80 186
+ 120 187
+ 188 1
= 189 8
= 188 5
imp 190 191
all 192
spec 40 155 114
spec 193 158 194
spec 183 166 195
mp 170 196 114
intro 197
+ 176 74
+ 80 199
+ 73 200
* 201 45
+ 171 121
+ 81 203
+ 75 204
* 205 0
+ 202 206
+ 174 207
= 208 1
+ 158 163
+ 179 207
= 180 211
* 205 45
* 201 0
+ 213 214
= 1 215
refl 163
law 217
subst 216 163 166 114 218
refl 169
law 220
subst 212 166 163 219 221
* 1 75
* 5 75
+ 80 73
+ 81 225
+ 17 226
+ 224 227
+ 223 228
+ 179 215
= 1 230
= 230 1
+ 81 80
+ 224 233
+ 17 73
+ 223 235
+ 234 236
* 17 120
+ 238 225
* 5 120
+ 81 75
+ 240 241
+ 239 242
= 243 1
+ 223 227
+ 224 245
+ 240 1
+ 238 247
+ 238 1
+ 240 249
= 248 250
* 81 136
+ 252 8
+ 252 1
+ 5 254
= 253 255
all 256
spec 34 224 114
spec 257 223 258
spec 251 227 259
+ 233 236
+ 224 261
+ 225 242
+ 238 263
= 264 249
= 263 1
+ 17 225
+ 223 267
+ 81 268
+ 73 75
+ 81 270
+ 240 271
+ 80 272
= 273 1
+ 81 267
+ 223 275
+ 80 271
+ 240 277
= 278 247
+ 81 1
+ 80 280
+ 80 1
+ 81 282
= 281 283
+ 73 8
+ 73 1
+ 5 286
= 285 287
all 288
spec 34 81 114
spec 289 17 290
spec 284 225 291
refl 276
law 293
subst 279 275 227 292 294
+ 80 247
+ 240 282
= 296 297
spec 289 223 290
spec 298 267 299
subst 274 276 245 295 300
+ 80 236
+ 81 302
+ 73 242
+ 80 304
= 305 282
= 304 1
+ 80 235
+ 223 308
+ 73 241
+ 240 310
= 311 247
+ 73 280
+ 81 286
= 313 314
+ 75 8
+ 75 1
+ 5 317
= 316 318
all 319
spec 34 80 114
spec 320 17 321
spec 315 73 322
refl 309
law 324
subst 312 308 267 323 325
+ 73 247
+ 240 286
= 327 328
spec 320 223 321
spec 329 235 330
subst 307 309 268 326 331
refl 303
law 333
subst 306 302 268 332 334
+ 225 1
+ 80 286
= 336 337
+ 73 5
+ 339 1
= 340 285
all 341
spec 23 81 114
spec 342 80 343
spec 338 236 344
subst 266 303 269 335 345
subst 266 269 245 301 346
refl 262
law 348
subst 265 261 245 347 349
+ 239 1
+ 238 336
= 351 352
+ 252 5
+ 354 1
= 355 253
all 356
spec 23 224 114
spec 357 233 358
spec 353 236 359
subst 244 262 246 350 360
subst 244 246 229 260 361
+ 234 163
+ 239 215
= 364 351
= 215 1
+ 236 0
add0 236
law 368
+ 236 162
+ 242 214
+ 242 1
= 371 372
= 214 1
* 234 0
mul0 234
law 376
* 1 0
= 214 378
= 201 1
+ 224 81
+ 80 381
+ 238 80
+ 73 383
= 384 1
+ 80 81
+ 224 386
+ 73 80
+ 238 388
= 389 249
+ 1 73
= 286 391
spec 15 80 114
spec 392 81 393
refl 387
law 395
subst 390 386 233 394 396
+ 73 249
+ 238 286
= 398 399
spec 320 224 321
spec 400 81 401
subst 385 387 234 397 402
= 201 286
= 200 1
+ 81 224
+ 1 80
= 282 407
spec 15 81 114
spec 408 224 409
= 200 282
= 199 1
+ 224 0
add0 224
law 414
+ 224 42
+ 238 74
= 417 249
spec 43 1 114
refl 416
law 420
subst 418 42 0 419 421
+ 1 74
= 199 423
* 1 120
= 125 425
spec 57 75 114
spec 426 5 427
refl 83
law 429
subst 424 82 224 428 430
subst 412 416 413 422 431
subst 412 413 224 415 432
refl 84
law 434
subst 411 83 224 433 435
subst 405 406 381 410 436
refl 85
law 438
subst 404 84 381 437 439
subst 380 382 234 403 440
refl 162
law 442
subst 379 85 234 441 443
subst 374 375 0 377 444
refl 370
law 446
subst 373 162 0 445 447
+ 1 214
= 215 449
= 213 1
* 236 45
* 242 45
= 453 1
* 223 45
* 235 45
+ 455 456
* 240 45
* 241 45
+ 458 459
= 460 1
+ 223 456
+ 240 459
= 463 247
= 459 1
* 17 45
* 73 45
+ 466 467
* 81 45
* 75 45
+ 469 470
= 471 1
+ 17 467
+ 81 470
= 474 280
spec 47 73 114
refl 473
law 477
subst 475 467 73 476 478
+ 1 470
= 471 480
spec 47 17 114
refl 468
law 483
subst 481 466 17 482 484
subst 472 473 235 479 485
* 241 1
* 81 1
+ 488 76
= 487 489
+ 80 5
* 491 1
* 80 1
+ 493 50
= 492 494
all 495
spec 71 17 114
spec 496 73 497
spec 490 45 498
subst 465 468 235 486 499
refl 462
law 501
subst 464 456 235 500 502
+ 1 459
= 460 504
spec 47 223 114
refl 457
law 507
subst 505 455 223 506 508
subst 461 462 236 503 509
* 242 1
* 240 1
+ 512 487
= 511 513
* 17 136
+ 515 5
* 516 1
* 515 1
+ 518 50
= 517 519
all 520
spec 71 223 114
spec 521 235 522
spec 514 45 523
subst 454 457 236 510 524
= 213 46
= 205 1
+ 223 17
+ 73 528
+ 240 81
+ 75 530
= 531 1
+ 73 17
+ 223 533
+ 75 81
+ 240 535
= 536 247
+ 1 75
= 317 538
spec 15 73 114
spec 539 17 540
refl 534
law 542
subst 537 533 235 541 543
+ 75 247
+ 240 317
= 545 546
+ 120 8
+ 120 1
+ 5 549
= 548 550
all 551
spec 34 73 114
spec 552 223 553
spec 547 17 554
subst 532 534 236 544 555
= 205 317
= 204 1
+ 17 223
+ 1 81
= 280 560
spec 15 17 114
spec 561 223 562
= 204 280
= 203 1
+ 0 223
spec 3 223 114
+ 0 76
+ 0 121
= 569 2
spec 426 1 427
refl 568
law 572
subst 570 76 223 571 573
+ 1 121
= 203 575
spec 43 5 114
refl 77
law 578
subst 576 74 0 577 579
subst 565 568 566 574 580
subst 565 566 223 567 581
refl 78
law 583
subst 564 77 223 582 584
subst 558 559 528 563 585
refl 79
law 587
subst 557 78 528 586 588
subst 527 529 236 556 589
refl 161
law 591
subst 526 79 236 590 592
subst 451 452 236 525 593
subst 450 161 236 594 218
subst 366 370 367 448 595
subst 366 367 236 369 596
refl 363
law 598
subst 365 163 236 597 599
+ 1 215
= 230 601
= 179 1
= 179 286
= 178 1
= 178 282
= 177 1
+ 0 224
spec 3 224 114
+ 0 82
+ 0 176
= 611 2
refl 610
law 613
subst 612 82 224 428 614
+ 1 176
= 177 616
refl 156
law 618
subst 617 42 0 419 619
subst 607 610 608 615 620
subst 607 608 224 609 621
refl 157
law 623
subst 606 156 224 622 624
subst 605 406 381 410 625
refl 158
law 627
subst 604 157 381 626 628
subst 603 382 234 403 629
refl 210
law 631
subst 602 158 234 630 632
subst 232 363 237 600 633
subst 232 237 229 362 634
subst 231 210 229 635 632
+ 236 234
+ 242 239
= 638 1
+ 235 234
+ 223 640
+ 241 239
+ 240 642
= 643 247
= 642 1
+ 224 226
+ 17 646
+ 81 249
+ 238 280
= 648 649
+ 80 8
+ 5 282
= 651 652
all 653
spec 34 17 114
spec 654 224 655
spec 650 226 656
+ 73 234
+ 17 658
+ 75 239
+ 81 660
= 661 280
= 660 1
+ 73 233
+ 224 664
+ 75 225
+ 238 666
= 667 249
= 666 1
+ 81 388
+ 75 73
+ 80 671
= 672 282
spec 539 80 540
refl 670
law 675
subst 673 388 225 674 676
+ 75 282
+ 80 317
= 678 679
spec 552 81 553
spec 680 80 681
subst 669 670 226 677 682
refl 665
law 684
subst 668 664 226 683 685
+ 75 249
+ 238 317
= 687 688
spec 552 224 553
spec 689 233 690
subst 663 665 646 686 691
refl 659
law 693
subst 662 658 646 692 694
+ 241 1
+ 81 317
= 696 697
+ 491 1
= 699 651
all 700
spec 23 17 114
spec 701 73 702
spec 698 234 703
subst 645 659 647 695 704
subst 645 647 228 657 705
refl 641
law 707
subst 644 640 228 706 708
+ 240 696
= 372 710
+ 516 1
+ 515 8
= 712 713
all 714
spec 23 223 114
spec 715 235 716
spec 711 234 717
subst 639 641 229 709 718
+ 236 166
+ 242 207
= 721 372
= 207 1
+ 234 0
add0 234
law 725
+ 234 165
+ 239 206
= 728 351
= 206 1
* 236 0
mul0 236
law 732
= 206 378
refl 165
law 735
subst 734 79 236 590 736
subst 730 731 0 733 737
refl 727
law 739
subst 729 165 0 738 740
+ 1 206
= 207 742
= 202 1
* 234 45
* 239 45
= 746 1
* 224 45
* 233 45
+ 748 749
* 238 45
* 225 45
+ 751 752
= 753 1
+ 224 749
+ 238 752
= 756 249
= 752 1
* 80 45
+ 469 759
+ 759 467
= 761 1
+ 81 759
+ 80 467
= 764 282
spec 47 80 114
refl 763
law 767
subst 765 759 80 766 768
+ 1 467
= 761 770
spec 47 81 114
refl 760
law 773
subst 771 469 81 772 774
subst 762 763 233 769 775
* 225 1
* 73 1
+ 493 778
= 777 779
* 339 1
+ 778 50
= 781 782
all 783
spec 71 81 114
spec 784 80 785
spec 780 45 786
subst 758 760 233 776 787
refl 755
law 789
subst 757 749 233 788 790
+ 1 752
= 753 792
spec 47 224 114
refl 750
law 795
subst 793 748 224 794 796
subst 754 755 234 791 797
* 239 1
* 238 1
+ 800 777
= 799 801
* 354 1
* 252 1
+ 804 50
= 803 805
all 806
spec 71 224 114
spec 807 233 808
spec 802 45 809
subst 747 750 234 798 810
= 202 46
refl 164
law 813
subst 812 85 234 441 814
subst 744 745 234 811 815
refl 166
law 817
subst 743 164 234 816 818
subst 723 727 724 741 819
subst 723 724 234 726 820
refl 720
law 822
subst 722 166 234 821 823
+ 1 207
= 208 825
= 174 1
= 174 317
= 173 1
= 173 280
= 172 1
+ 223 0
add0 223
law 833
+ 223 74
+ 240 171
= 836 247
refl 835
law 838
subst 837 74 0 577 839
+ 1 171
= 172 841
refl 153
law 843
subst 842 76 223 571 844
subst 831 835 832 840 845
subst 831 832 223 834 846
refl 154
law 848
subst 830 153 223 847 849
subst 829 559 528 563 850
refl 155
law 852
subst 828 154 528 851 853
subst 827 529 236 556 854
refl 168
law 856
subst 826 155 236 855 857
subst 209 720 637 824 858
subst 209 637 229 719 859
subst 209 229 210 636 860
subst 209 210 169 222 861
mp 170 198 862
intro 863
+ 46 214
+ 202 378
= 865 866
= 1 205
subst 868 79 85 114 588
+ 164 162
refl 870
law 871
subst 867 85 79 869 872
mp 167 864 873
mp 159 160 874
intro 875
mp 132 152 876
intro 877
mp 151 114 878
intro 879
gen 880
mp 89 114 881
intro 882
dne 883
mp 135 114 884
intro 885
gen 886
mp 92 114 887
intro 888
dne 889
intro 890
mp 105 114 891
+ 81 126
+ 75 893
+ 80 122
+ 73 895
= 894 896
imp 897 87
all 898
imp 899 87
imp 900 87
all 901
imp 902 87
+ 80 142
+ 120 904
+ 73 138
+ 75 906
= 905 907
imp 908 87
all 909
imp 910 87
imp 911 87
all 912
imp 913 87
spec 912 1 114
+ 17 156
+ 73 916
+ 81 153
+ 80 918
= 917 919
spec 898 5 114
* 95 45
* 97 0
+ 922 923
* 97 45
* 95 0
+ 925 926
= 924 927
+ 917 927
+ 919 927
= 929 930
+ 81 177
+ 75 932
+ 933 1
+ 80 172
+ 73 935
+ 936 1
= 934 937
= 933 936
imp 938 939
* 136 81
+ 171 941
+ 80 942
+ 120 943
+ 944 1
= 945 8
= 944 5
imp 946 947
all 948
spec 40 917 114
spec 949 919 950
spec 940 927 951
mp 931 952 114
intro 953
+ 80 203
+ 73 955
* 956 45
+ 81 199
+ 75 958
* 959 0
+ 957 960
+ 933 961
= 962 1
+ 919 924
+ 936 961
= 937 965
* 959 45
* 956 0
+ 967 968
= 1 969
refl 924
law 971
subst 970 924 927 114 972
refl 930
law 974
subst 966 927 924 973 975
+ 936 969
= 1 977
= 977 1
+ 223 233
+ 224 235
+ 980 981
+ 240 225
+ 238 241
+ 983 984
= 985 1
+ 233 981
+ 223 987
+ 225 984
+ 240 989
= 990 247
= 989 1
+ 224 267
+ 81 993
+ 238 271
+ 80 995
= 996 1
+ 224 275
+ 238 277
= 999 249
refl 998
law 1001
subst 1000 275 227 292 1002
+ 80 249
+ 238 282
= 1004 1005
spec 289 224 290
spec 1006 267 1007
subst 997 998 228 1003 1008
+ 80 981
+ 81 1010
+ 73 984
+ 80 1012
= 1013 282
= 1012 1
+ 224 308
+ 238 310
= 1017 249
refl 1016
law 1019
subst 1018 308 267 323 1020
spec 400 235 401
subst 1015 1016 993 1021 1022
refl 1011
law 1024
subst 1014 1010 993 1023 1025
spec 338 981 344
subst 992 1011 994 1026 1027
subst 992 994 228 1009 1028
refl 988
law 1030
subst 991 987 228 1029 1031
+ 983 1
+ 240 336
= 1033 1034
spec 715 233 716
spec 1035 981 1036
subst 986 988 229 1032 1037
+ 980 924
+ 983 969
= 1040 1033
= 969 1
+ 981 0
add0 981
law 1044
+ 981 923
+ 984 968
+ 984 1
= 1047 1048
= 968 1
* 980 0
mul0 980
law 1052
= 968 378
= 956 1
+ 223 81
+ 80 1056
+ 240 80
+ 73 1058
= 1059 1
+ 223 386
+ 240 388
= 1062 247
refl 1061
law 1064
subst 1063 386 233 394 1065
spec 329 81 330
subst 1060 1061 980 1066 1067
= 956 286
= 955 1
+ 81 223
spec 408 223 409
= 955 282
refl 96
law 1074
subst 1073 77 223 582 1075
subst 1070 1071 1056 1072 1076
refl 97
law 1078
subst 1069 96 1056 1077 1079
subst 1055 1057 980 1068 1080
refl 923
law 1082
subst 1054 97 980 1081 1083
subst 1050 1051 0 1053 1084
refl 1046
law 1086
subst 1049 923 0 1085 1087
+ 1 968
= 969 1089
= 967 1
* 981 45
* 984 45
= 1093 1
+ 748 456
+ 751 459
= 1096 1
+ 224 456
+ 238 459
= 1099 249
refl 1098
law 1101
subst 1100 456 235 500 1102
= 1096 504
refl 1095
law 1105
subst 1104 748 224 794 1106
subst 1097 1098 981 1103 1107
* 984 1
+ 800 487
= 1109 1110
spec 807 235 808
spec 1111 45 1112
subst 1094 1095 981 1108 1113
= 967 46
= 959 1
+ 224 17
+ 73 1117
+ 238 81
+ 75 1119
= 1120 1
+ 224 533
+ 238 535
= 1123 249
refl 1122
law 1125
subst 1124 533 235 541 1126
spec 689 17 690
subst 1121 1122 981 1127 1128
= 959 317
= 958 1
+ 17 224
spec 561 224 562
= 958 280
refl 94
law 1135
subst 1134 83 224 433 1136
subst 1131 1132 1117 1133 1137
refl 95
law 1139
subst 1130 94 1117 1138 1140
subst 1116 1118 981 1129 1141
refl 922
law 1143
subst 1115 95 981 1142 1144
subst 1091 1092 981 1114 1145
subst 1090 922 981 1146 972
subst 1042 1046 1043 1088 1147
subst 1042 1043 981 1045 1148
refl 1039
law 1150
subst 1041 924 981 1149 1151
+ 1 969
= 977 1153
= 936 1
= 936 286
= 935 1
= 935 282
refl 918
law 1159
subst 1158 153 223 847 1160
subst 1157 1071 1056 1072 1161
refl 919
law 1163
subst 1156 918 1056 1162 1164
subst 1155 1057 980 1068 1165
refl 964
law 1167
subst 1154 919 980 1166 1168
subst 979 1039 982 1152 1169
subst 979 982 229 1038 1170
subst 978 964 229 1171 1168
+ 981 980
+ 984 983
= 1174 1
+ 235 980
+ 224 1176
+ 241 983
+ 238 1178
= 1179 249
= 1178 1
+ 223 226
+ 17 1182
+ 81 247
+ 240 280
= 1184 1185
spec 654 223 655
spec 1186 226 1187
+ 73 980
+ 17 1189
+ 75 983
+ 81 1191
= 1192 280
= 1191 1
+ 223 664
+ 240 666
= 1196 247
refl 1195
law 1198
subst 1197 664 226 683 1199
spec 547 233 554
subst 1194 1195 1182 1200 1201
refl 1190
law 1203
subst 1193 1189 1182 1202 1204
spec 698 980 703
subst 1181 1190 1183 1205 1206
subst 1181 1183 245 1188 1207
refl 1177
law 1209
subst 1180 1176 245 1208 1210
+ 238 696
= 1048 1212
spec 357 235 358
spec 1213 980 1214
subst 1175 1177 246 1211 1215
subst 1175 246 229 260 1216
+ 981 927
+ 984 961
= 1219 1048
= 961 1
+ 980 0
add0 980
law 1223
+ 980 926
+ 983 960
= 1226 1033
= 960 1
* 981 0
mul0 981
law 1230
= 960 378
refl 926
law 1233
subst 1232 95 981 1142 1234
subst 1228 1229 0 1231 1235
refl 1225
law 1237
subst 1227 926 0 1236 1238
+ 1 960
= 961 1240
= 957 1
* 980 45
* 983 45
= 1244 1
+ 455 749
+ 458 752
= 1247 1
+ 223 749
+ 240 752
= 1250 247
refl 1249
law 1252
subst 1251 749 233 788 1253
= 1247 792
refl 1246
law 1256
subst 1255 455 223 506 1257
subst 1248 1249 980 1254 1258
* 983 1
+ 512 777
= 1260 1261
spec 521 233 522
spec 1262 45 1263
subst 1245 1246 980 1259 1264
= 957 46
refl 925
law 1267
subst 1266 97 980 1081 1268
subst 1242 1243 980 1265 1269
refl 927
law 1271
subst 1241 925 980 1270 1272
subst 1221 1225 1222 1239 1273
subst 1221 1222 980 1224 1274
refl 1218
law 1276
subst 1220 927 980 1275 1277
+ 1 961
= 962 1279
= 933 1
= 933 317
= 932 1
= 932 280
refl 916
law 1285
subst 1284 156 224 622 1286
subst 1283 1132 1117 1133 1287
refl 917
law 1289
subst 1282 916 1117 1288 1290
subst 1281 1118 981 1129 1291
refl 929
law 1293
subst 1280 917 981 1292 1294
subst 963 1218 1173 1278 1295
subst 963 1173 229 1217 1296
subst 963 229 964 1172 1297
subst 963 964 930 976 1298
mp 931 954 1299
intro 1300
+ 46 968
+ 957 378
= 1302 1303
= 1 959
subst 1305 95 97 114 1140
+ 925 923
refl 1307
law 1308
subst 1304 97 95 1306 1309
mp 928 1301 1310
mp 920 921 1311
intro 1312
mp 900 915 1313
intro 1314
mp 914 114 1315
intro 1316
gen 1317
mp 100 114 1318
intro 1319
dne 1320
mp 903 114 1321
intro 1322
gen 1323
mp 103 114 1324
intro 1325
dne 1326
intro 1327
mp 106 892 1328
intro 1329
mp 109 119 1330
intro 1331
gen 1332
gen 1333
gen 1334
gen 1335
gen 1336
intro 1337
+ 81 17
* 1339 5
= 1340 1
* 1 18
* 5 1339
= 1343 1
* 1 17
+ 1345 55
* 5 81
* 5 17
+ 1347 1348
= 1349 1
+ 61 55
* 81 5
+ 1352 1348
+ 1352 1
= 1353 1354
spec 57 1 114
spec 56 5 1356
refl 1351
law 1358
subst 1355 55 50 1357 1359
+ 1 1348
= 1349 1361
spec 56 17 1356
refl 1346
law 1364
subst 1362 1345 61 1363 1365
subst 1350 1351 68 1360 1366
* 5 280
+ 1347 50
= 1368 1369
spec 65 1 114
spec 64 17 1371
spec 1370 5 1372
subst 1344 1346 68 1367 1373
* 1339 1
* 1 1339
= 1375 1376
spec 57 18 114
spec 1377 1 1378
subst 1341 1342 68 1374 1379
gen 1380
gen 1381
gen 1382
mp 72 1338 1383
intro 1384
s 1
+ 5 1386
* 17 1387
* 17 1386
+ 60 1389
= 1388 1390
imp 63 1391
all 1392
+ 1 0
* 5 1394
* 5 0
+ 50 1396
= 1395 1397
ind 63
+ 5 0
* 17 1400
= 1401 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1405 1406
* 17 0
= 1 1408
mul0 5
law 1410
refl 1396
law 1412
subst 1409 1396 0 1411 1413
refl 1404
law 1415
subst 1407 0 1396 1414 1416
= 1 1405
add0 50
law 1419
subst 1418 1404 50 1420 1416
subst 1403 1404 1397 1417 1421
= 1401 61
add0 1
law 1424
refl 1395
law 1426
subst 1423 1394 1 1425 1427
subst 1402 50 1397 1422 1428
mp 1398 1399 1429
+ 17 6
* 81 1431
= 1432 1
* 17 9
s 18
* 81 1435
= 1436 1
+ 59 17
* 81 18
+ 1439 81
= 1440 1
+ 62 17
* 81 17
+ 1443 1352
+ 1444 81
= 1445 1
+ 61 17
+ 60 1447
+ 1352 81
+ 1443 1449
+ 1443 1
= 1450 1451
* 81 6
= 1 1453
mulS 17 1
law 1455
refl 1389
law 1457
subst 1454 1389 1447 1456 1458
refl 1448
law 1460
subst 1452 1447 1389 1459 1461
+ 1444 1
+ 1443 1354
= 1463 1464
* 80 81
+ 1466 5
+ 1467 1
+ 1466 8
= 1468 1469
all 1470
spec 23 60 114
spec 1471 61 1472
spec 1465 17 1473
subst 1446 1448 1390 1462 1474
= 1440 560
refl 1438
law 1477
subst 1476 59 62 114 1478
subst 1441 1442 1390 1475 1479
mulS 17 8
law 1481
subst 1437 1438 1390 1480 1482
= 1432 488
addS 5 1
law 1485
refl 1388
law 1487
subst 1484 1387 9 1486 1488
subst 1433 1434 1390 1483 1489
intro 1490
gen 1491
mp 1393 1430 1492
gen 1493
gen 1494
mp 66 1385 1495
intro 1496
* 5 1386
* 1386 5
= 1498 1499
imp 56 1500
all 1501
= 378 42
ind 56
= 1396 1
= 1 74
refl 42
law 1507
subst 1506 42 0 419 1508
mul0 1
law 1510
subst 1505 0 42 1509 1511
mp 1503 1504 1512
* 17 6
= 1514 1
+ 50 5
+ 60 17
= 1517 1
+ 55 5
* 6 17
= 1 1520
spec 53 1 114
spec 52 5 1522
refl 1499
law 1524
subst 1521 1499 1519 1523 1525
+ 1 17
= 1517 1527
refl 1516
law 1529
subst 1528 50 55 114 1530
subst 1518 1519 1499 1526 1531
mulS 5 1
law 1533
subst 1515 1516 1499 1532 1534
intro 1535
gen 1536
mp 1502 1513 1537
gen 1538
mp 58 1497 1539
intro 1540
* 6 1386
+ 1498 1386
= 1542 1543
imp 52 1544
all 1545
* 1386 0
+ 378 0
= 1547 1548
ind 52
* 6 0
= 1551 1
= 0 1
+ 1396 0
= 1 1554
add0 378
law 1556
refl 1548
law 1558
subst 1555 1548 378 1557 1559
= 1 1396
refl 378
law 1562
subst 1561 378 0 1511 1563
subst 1553 378 1548 1560 1564
mul0 1386
law 1566
subst 1552 0 1548 1565 1567
mp 1549 1550 1568
s 17
* 1570 6
= 1571 1
+ 49 6
* 1570 5
+ 1574 1570
= 1575 1
+ 51 6
+ 60 5
+ 1578 1570
= 1579 1
+ 51 5
s 1581
+ 1578 17
s 1583
= 1584 1
+ 1516 1
s 1586
+ 1517 5
s 1588
= 1589 1
+ 1516 1386
+ 1517 6
+ 1 6
= 1592 1593
= 1 1514
refl 1498
law 1596
subst 1595 1498 1516 1534 1597
refl 1591
law 1599
subst 1594 1516 1498 1598 1600
= 1 1592
addS 1516 1
law 1603
subst 1602 1591 1587 1604 1600
subst 1590 1591 1543 1601 1605
= 1584 1386
+ 1578 1
+ 1406 5
= 1608 1609
+ 1443 5
+ 1611 1
+ 1451 5
= 1612 1613
all 1614
spec 29 50 114
spec 1615 1 1616
spec 1610 5 1617
refl 1582
law 1619
subst 1607 1581 1586 1618 1620
subst 1585 1587 1543 1606 1621
addS 51 5
law 1623
subst 1580 1582 1543 1622 1624
+ 1 1570
= 1575 1626
refl 1573
law 1628
subst 1627 49 51 114 1629
subst 1576 1577 1543 1625 1630
mulS 6 1
law 1632
subst 1572 1573 1543 1631 1633
intro 1634
gen 1635
mp 1546 1569 1636
gen 1637
mp 54 1541 1638
intro 1639
* 5 45
= 1641 1
+ 378 1
+ 1396 5
= 1644 1
spec 3 1 114
= 1644 13
refl 1643
law 1648
subst 1647 378 0 1511 1649
subst 1645 2 1 1646 1650
mulS 1 0
law 1652
subst 1642 1643 1 1651 1653
gen 1654
mp 48 1640 1655
intro 1656
* 0 1386
= 1658 0
imp 43 1659
all 1660
* 0 0
= 1662 0
ind 43
mul0 0
law 1665
mp 1663 1664 1666
* 0 6
= 1668 1
+ 42 0
+ 74 0
= 1671 1
add0 42
law 1673
subst 1672 42 0 114 1674
mulS 0 1
law 1676
subst 1669 1670 0 1675 1677
intro 1678
gen 1679
mp 1661 1667 1680
mp 44 1657 1681
intro 1682
+ 17 1386
= 1684 1387
imp 1685 37
imp 38 1686
all 1687
= 1400 1394
= 5 1
imp 1689 1690
ind 38
= 17 1
+ 17 0
= 1694 1
subst 1695 1394 1 1425 114
= 1 1694
add0 5
law 1698
refl 1400
law 1700
subst 1697 1400 5 1699 1701
subst 1693 1400 1 1696 1702
intro 1703
mp 1691 1692 1704
s 25
= 1706 9
inj 25 8
law 1708
+ 81 5
s 1710
= 1711 1
+ 81 6
= 1713 1
subst 1714 1387 9 1486 114
= 1 1713
addS 17 1
law 1717
refl 1684
law 1719
subst 1716 1684 1706 1718 1720
subst 1712 1684 9 1715 1721
mp 1707 1709 1722
mp 36 114 1723
intro 1724
intro 1725
gen 1726
mp 1688 1705 1727
gen 1728
gen 1729
mp 41 1683 1730
intro 1731
+ 81 18
= 1733 1
+ 1339 5
= 1735 1
+ 5 17
+ 1737 1
+ 17 81
+ 1739 1
+ 17 280
= 1740 1741
+ 1710 1
+ 81 8
= 1743 1744
all 1745
spec 23 5 114
spec 1746 17 1747
spec 1742 1 1748
= 1735 13
spec 561 5 562
refl 19
law 1752
subst 1750 18 1737 1751 1753
subst 1736 1738 31 1749 1754
= 1 1735
+ 1339 1
+ 81 25
= 1757 1758
spec 701 5 702
spec 1759 1 1760
subst 1756 19 20 1761 1753
subst 1734 19 31 1755 1762
gen 1763
gen 1764
gen 1765
mp 35 1732 1766
intro 1767
+ 17 13
+ 1710 17
= 1 1770
spec 701 1 702
spec 1745 5 1772
refl 26
law 1774
subst 1771 26 1769 1773 1775
= 1733 280
= 25 1527
spec 15 5 114
spec 1778 1 1779
refl 20
law 1781
subst 1777 8 13 1780 1782
subst 1734 1769 26 1776 1783
subst 1736 20 26 1784 1761
gen 1785
gen 1786
gen 1787
mp 30 1768 1788
intro 1789
+ 18 1386
+ 17 1387
= 1791 1792
imp 21 1793
all 1794
+ 8 0
+ 5 1394
= 1796 1797
ind 21
+ 18 0
= 1800 1
= 18 25
= 1 1400
refl 1394
law 1804
subst 1803 1394 1 1425 1805
refl 8
law 1807
subst 1802 1 1394 1806 1808
add0 8
law 1810
subst 1801 8 1797 1809 1811
mp 1798 1799 1812
+ 1339 6
= 1814 1
s 19
s 1735
= 1817 1
s 20
s 1733
= 1820 1
+ 17 9
+ 81 1435
= 1823 280
= 1 1431
refl 1387
law 1826
subst 1825 1387 9 1486 1827
refl 1822
law 1829
subst 1824 9 1387 1828 1830
= 1 1823
addS 17 8
law 1833
subst 1832 1822 1819 1834 1830
subst 1821 1822 1792 1831 1835
= 1817 1386
refl 1816
law 1838
subst 1837 19 20 114 1839
subst 1818 1819 1792 1836 1840
addS 18 1
law 1842
subst 1815 1816 1792 1841 1843
intro 1844
gen 1845
mp 1795 1813 1846
gen 1847
gen 1848
mp 24 1790 1849
intro 1850
+ 1386 5
= 1387 1852
imp 14 1853
all 1854
= 1394 2
ind 14
= 1400 1
+ 0 5
= 1 1859
refl 2
law 1861
subst 1860 2 1 1646 1862
subst 1858 1 2 1863 1425
mp 1856 1857 1864
= 1431 1
= 1435 1
s 13
+ 6 17
= 1 1869
spec 11 1 114
spec 10 5 1871
refl 1852
law 1873
subst 1870 1852 1868 1872 1874
= 1435 1386
refl 9
law 1877
subst 1876 8 13 114 1878
subst 1867 1868 1852 1875 1879
subst 1866 9 1852 1880 1486
intro 1881
gen 1882
mp 1855 1865 1883
gen 1884
mp 16 1851 1885
intro 1886
+ 6 1386
s 1387
= 1888 1889
imp 10 1890
all 1891
+ 1386 0
s 1394
= 1893 1894
ind 10
+ 6 0
= 1897 1
= 6 1386
refl 1386
law 1900
subst 1899 1 1394 1806 1901
add0 1386
law 1903
subst 1898 1386 1894 1902 1904
mp 1895 1896 1905
+ 1570 6
= 1907 1
s 7
+ 1570 5
s 1910
= 1911 1
s 9
s 1435
= 1914 1386
refl 1913
law 1916
subst 1915 9 1387 1828 1917
= 1911 1386
refl 1909
law 1920
subst 1919 7 9 114 1921
subst 1912 1913 1889 1918 1922
addS 6 1
law 1924
subst 1908 1909 1889 1923 1925
intro 1926
gen 1927
mp 1892 1906 1928
gen 1929
mp 12 1887 1930
intro 1931
+ 0 1386
= 1933 1386
imp 3 1934
all 1935
+ 0 0
= 1937 0
ind 3
add0 0
law 1940
mp 1938 1939 1941
+ 0 6
= 1943 1
s 2
s 1859
= 1946 1386
refl 1945
law 1948
subst 1947 2 1 114 1949
addS 0 1
law 1951
subst 1944 1945 1386 1950 1952
intro 1953
gen 1954
mp 1936 1942 1955
mp 4 1932 1956"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((n0 * n5) + (0 * n6)))) = (n2 + (n3 + ((0 * n5) + (n0 * n6))))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((n0 * n5) + (0 * n6)))) = (n2 + (n3 + ((0 * n5) + (n0 * n6))))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))))))) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((n0 * n5) + (0 * n6)))) = (n2 + (n3 + ((0 * n5) + (n0 * n6)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((n0 * n5) + (0 * n6)))) = (n2 + (n3 + ((0 * n5) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 + ((0 * n5) + (n0 * n6)))) = (n2 + (n3 + ((n0 * n5) + (0 * n6))))))))))))))) :=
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
