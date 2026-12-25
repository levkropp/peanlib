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
* 0 1
z
= 2 3
v n3
+ 5 1
v n2
+ 7 0
= 6 8
+ 0 1
= 10 3
bot
imp 11 12
= 5 7
imp 14 12
imp 13 15
imp 15 13
imp 17 12
imp 16 18
imp 19 12
s 3
+ 21 1
= 22 8
imp 23 12
all 24
imp 25 12
imp 26 15
imp 15 26
imp 28 12
imp 27 29
imp 30 12
imp 31 12
imp 20 32
imp 33 12
imp 9 34
imp 4 35
all 36
all 37
all 38
all 39"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 7 5
imp 117 80
all 118
imp 119 80
imp 120 80
all 121
= 109 5
imp 123 80
all 124
imp 125 80
imp 85 80
imp 126 127
all 128
all 129
= 1 0
imp 131 80
s 1
= 5 133
imp 134 80
all 135
imp 136 80
imp 132 137
all 138
imp 89 80
= 8 17
imp 141 80
all 142
imp 143 80
imp 140 144
all 145
all 146
= 8 0
imp 148 131
all 149
all 150
* 17 133
* 5 133
= 152 153
imp 154 37
imp 98 155
all 156
all 157
all 158
all 155
all 160
all 161
= 56 0
= 5 0
imp 132 164
imp 163 165
all 166
all 167
imp 148 80
= 93 17
imp 170 80
imp 169 171
imp 171 169
imp 173 80
imp 172 174
imp 175 80
+ 51 1
= 177 18
imp 178 80
all 179
imp 180 80
imp 181 171
imp 171 181
imp 183 80
imp 182 184
imp 185 80
hyp
mp 176 187 187
mp 172 187 187
intro 189
intro 190
mp 175 187 191
intro 192
dne 193
= 0 8
= 177 5
imp 196 80
all 197
imp 198 80
= 0 1
imp 200 80
imp 199 201
spec 129 0 187
spec 202 8 203
mp 181 204 187
= 1 18
refl 8
law 207
subst 206 8 0 187 208
mp 195 205 209
intro 210
mp 169 194 211
intro 212
mp 182 187 213
= 18 133
imp 215 80
all 216
spec 138 8 187
mp 173 187 187
intro 219
intro 220
mp 175 187 221
intro 222
dne 223
mp 171 224 187
mp 169 218 225
+ 93 17
= 177 227
imp 228 80
all 229
imp 230 80
spec 229 1 187
+ 51 5
= 233 1
= 1 227
refl 18
law 236
subst 235 18 133 187 237
= 1 6
= 6 1
+ 1 51
spec 15 1 187
spec 14 51 242
+ 5 51
= 1 244
= 244 1
+ 1 0
s 247
+ 5 0
s 249
= 250 133
add0 1
law 252
refl 248
law 254
subst 251 247 1 253 255
addS 1 0
law 257
subst 246 248 133 256 258
refl 241
law 260
subst 245 241 133 259 261
subst 240 241 177 243 262
refl 133
law 264
subst 239 133 177 263 265
subst 234 133 18 238 266
mp 178 232 267
intro 268
mp 231 187 269
intro 270
gen 271
mp 217 226 272
intro 273
dne 274
intro 275
mp 183 214 276
intro 277
mp 186 188 278
intro 279
intro 280
= 25 18
= 1 5
= 13 0
= 1 17
refl 5
law 286
subst 285 5 0 187 287
= 2 0
refl 1
law 290
subst 283 1 0 187 291
add0 0
law 293
subst 289 0 1 292 294
subst 284 0 5 288 295
mp 148 187 296
intro 297
subst 85 5 0 187 187
mp 131 298 299
intro 300
= 67 0
= 17 0
imp 132 303
imp 302 304
spec 167 5 187
spec 305 1 306
mp 163 307 187
mp 132 308 187
mp 164 187 309
intro 310
= 17 1
subst 283 1 5 187 291
subst 312 1 0 187 313
mp 164 187 314
intro 315
mp 132 311 316
intro 317
dne 318
mp 164 301 319
intro 320
= 13 42
= 5 17
imp 322 323
spec 46 1 187
spec 45 5 325
spec 324 17 326
mp 282 327 187
mp 283 321 328
intro 329
+ 93 5
= 331 1
v n4
+ 333 5
= 13 334
= 1 93
= 1 333
refl 93
law 338
subst 337 93 17 187 339
refl 17
law 341
subst 336 17 93 340 342
refl 94
law 344
subst 335 93 17 343 345
subst 332 94 18 187 346
mp 282 330 347
intro 348
intro 349
mp 172 187 350
= 333 1
= 334 1
= 94 93
add0 17
law 355
subst 354 0 5 288 356
subst 353 18 17 357 187
+ 333 1
= 333 359
+ 333 0
= 1 361
+ 93 0
add0 93
law 364
refl 363
law 366
subst 362 363 93 365 367
subst 360 0 1 292 368
subst 352 94 17 358 369
mp 170 187 370
intro 371
spec 150 1 187
spec 149 5 373
+ 5 17
= 375 1
= 25 42
spec 15 5 187
spec 377 1 378
subst 206 8 13 379 208
subst 376 8 0 187 380
mp 284 374 381
mp 164 372 382
intro 383
= 25 0
imp 385 131
spec 150 5 187
spec 386 1 387
mp 148 388 187
mp 131 384 389
intro 390
intro 391
mp 173 351 392
intro 393
mp 176 281 394
intro 395
intro 396
gen 397
gen 398
gen 399
gen 400
intro 401
spec 138 1 187
mp 132 403 187
* 0 133
= 152 405
* 93 133
= 407 405
= 93 0
imp 408 409
* 333 133
= 411 153
= 333 5
imp 412 413
all 414
spec 161 17 187
spec 415 0 416
spec 410 1 417
mp 406 418 187
intro 419
* 93 6
= 421 1
* 93 17
= 423 1
* 0 6
= 1 425
spec 49 133 187
refl 405
law 428
subst 426 405 0 427 429
subst 424 0 405 430 187
* 93 1
= 421 432
subst 285 5 133 187 287
refl 152
law 435
subst 433 133 5 434 436
subst 422 66 405 431 437
mp 406 420 438
mp 303 187 439
intro 440
gen 441
mp 136 404 442
intro 443
dne 444
intro 445
intro 446
gen 447
gen 448
mp 168 402 449
intro 450
imp 98 80
= 153 152
= 25 93
imp 454 80
all 455
imp 456 80
= 94 333
imp 458 80
all 459
imp 460 80
= 152 407
= 17 93
imp 462 463
imp 461 464
= 359 17
imp 466 80
all 467
imp 468 80
= 407 153
= 93 5
imp 470 471
imp 469 472
all 473
spec 158 5 187
spec 474 17 475
spec 465 1 476
= 359 5
imp 478 80
all 479
imp 480 80
imp 481 80
= 8 333
imp 483 80
all 484
imp 485 80
imp 482 486
spec 146 17 187
spec 487 5 488
mp 452 489 187
mp 457 477 490
= 1 421
subst 492 152 153 187 436
mp 453 491 493
subst 285 5 17 494 287
mp 37 187 495
intro 496
= 359 93
imp 498 80
all 499
imp 500 80
= 407 152
imp 502 170
imp 501 503
v n5
+ 505 1
= 506 17
imp 507 80
all 508
imp 509 80
imp 510 414
all 511
spec 158 17 187
spec 512 5 513
spec 504 1 514
mp 98 515 187
mp 154 516 187
mp 37 187 517
intro 518
mp 452 497 519
intro 520
dne 521
intro 522
gen 523
gen 524
gen 525
mp 162 451 526
intro 527
* 1 6
= 529 0
subst 352 94 17 187 369
intro 531
+ 61 1
= 533 0
* 5 17
+ 535 1
= 536 0
imp 537 131
spec 150 61 187
spec 538 1 539
+ 535 5
= 541 1
* 5 108
= 1 543
mulS 1 5
law 545
refl 529
law 547
subst 544 529 533 546 548
subst 542 529 0 187 549
mp 534 540 550
mp 131 532 551
intro 552
+ 421 529
+ 421 0
= 554 555
+ 1 543
= 557 247
= 543 0
imp 558 559
s 93
* 17 561
+ 1 562
= 563 13
= 562 5
imp 564 565
all 566
spec 46 529 187
spec 567 0 568
spec 560 421 569
* 333 108
+ 571 543
= 572 1
* 94 6
* 334 108
= 575 1
* 17 6
* 93 108
= 578 1
+ 571 0
= 1 580
add0 421
law 582
refl 555
law 584
subst 581 555 421 583 585
= 1 571
refl 421
law 588
subst 587 421 577 187 589
subst 579 421 555 586 590
* 1 108
= 575 592
refl 574
law 594
subst 593 94 17 187 595
subst 576 577 555 591 596
* 5 93
+ 598 93
+ 61 599
+ 1 600
= 1 575
+ 1 93
* 603 233
+ 5 333
+ 51 17
* 605 606
= 607 1
+ 1 61
+ 609 599
+ 5 535
+ 611 1
+ 5 536
= 612 613
spec 23 1 187
spec 22 61 615
spec 614 599 616
* 1 233
* 93 233
+ 618 619
* 5 606
* 333 606
+ 621 622
= 623 1
+ 609 619
+ 611 622
= 626 612
= 622 1
+ 93 598
+ 1 333
= 359 630
spec 15 93 187
spec 631 598 632
* 93 51
* 93 5
+ 634 635
* 333 51
* 333 17
+ 637 638
= 639 1
+ 93 635
+ 333 638
= 642 359
* 333 1
* 1 333
= 644 645
spec 63 93 187
spec 646 5 647
refl 641
law 649
subst 643 635 598 648 650
+ 1 638
= 639 652
spec 53 93 187
refl 636
law 655
subst 653 634 93 654 656
subst 640 641 629 651 657
* 333 177
+ 637 644
= 659 660
* 505 8
* 505 5
* 505 1
+ 663 664
= 662 665
all 666
spec 71 93 187
spec 667 51 668
spec 661 5 669
subst 628 636 629 658 670
subst 628 629 599 633 671
refl 625
law 673
subst 627 619 599 672 674
+ 1 622
= 623 676
= 621 1
+ 52 61
* 5 51
+ 680 535
+ 1 535
= 681 682
spec 53 1 187
refl 679
law 685
subst 683 52 1 684 686
* 5 177
+ 680 56
= 688 689
spec 71 1 187
spec 70 51 691
spec 690 5 692
subst 678 679 609 687 693
refl 620
law 695
subst 677 618 609 694 696
subst 624 625 610 675 697
* 605 1
+ 56 644
= 699 700
spec 77 1 187
spec 76 93 702
spec 701 233 703
subst 608 620 610 698 704
subst 608 610 601 617 705
* 603 6
* 605 108
= 708 699
= 108 1
spec 377 51 378
+ 17 51
= 1 712
= 712 1
+ 17 0
s 715
= 716 133
add0 5
law 718
refl 250
law 720
subst 717 249 5 719 721
addS 5 0
law 723
subst 714 250 6 722 724
refl 244
law 726
subst 713 244 6 725 727
subst 710 244 233 711 728
refl 707
law 730
subst 709 6 233 729 731
spec 631 1 632
subst 593 94 603 733 595
subst 576 707 604 732 734
subst 576 604 601 706 735
subst 602 574 601 736 595
+ 599 609
* 17 333
+ 739 333
+ 740 611
= 741 1
+ 61 93
+ 1 743
+ 598 744
+ 535 333
+ 5 746
+ 739 747
= 748 1
+ 598 743
+ 1 750
+ 739 746
+ 5 752
= 753 8
+ 739 536
+ 739 1
+ 535 756
= 755 757
* 93 505
+ 759 8
+ 759 1
+ 5 761
= 760 762
all 763
spec 34 598 187
spec 764 61 765
spec 758 93 766
refl 751
law 768
subst 754 750 600 767 769
+ 739 8
+ 5 756
= 771 772
spec 764 1 765
spec 773 743 774
subst 749 751 601 770 775
+ 93 609
+ 598 777
+ 333 611
+ 739 779
= 780 756
= 779 1
+ 93 61
+ 1 783
+ 333 535
+ 5 785
= 786 8
spec 631 61 632
refl 784
law 789
subst 787 783 743 788 790
+ 333 8
+ 5 359
= 792 793
+ 505 8
+ 5 506
= 795 796
all 797
spec 34 93 187
spec 798 1 799
spec 794 61 800
subst 782 784 744 791 801
refl 778
law 803
subst 781 777 744 802 804
+ 740 1
+ 739 359
= 806 807
+ 759 5
+ 809 1
= 810 760
all 811
spec 23 598 187
spec 812 93 813
spec 808 609 814
subst 742 778 745 805 815
subst 742 745 601 776 816
+ 599 529
+ 740 543
= 819 806
= 543 1
= 543 56
subst 822 6 233 729 548
subst 821 618 609 694 823
refl 818
law 825
subst 820 529 609 824 826
= 572 557
= 571 1
= 571 644
subst 830 6 233 729 589
subst 829 619 599 672 831
refl 554
law 833
subst 828 421 599 832 834
subst 573 818 738 827 835
subst 573 738 601 817 836
subst 573 601 574 737 837
subst 573 574 555 597 838
mp 556 570 839
mp 530 553 840
mp 170 187 841
intro 842
gen 843
mp 97 187 844
intro 845
dne 846
intro 847
intro 848
gen 849
gen 850
gen 851
mp 159 528 852
intro 853
+ 5 133
= 855 0
= 133 0
imp 856 857
imp 149 858
all 859
= 247 0
= 0 0
imp 861 862
ind 149
refl 0
law 865
intro 866
mp 863 864 867
= 9 0
nz 8
law 870
s 18
= 872 1
+ 17 6
= 1 874
addS 5 1
law 876
refl 855
law 878
subst 875 855 9 877 879
subst 873 855 0 187 880
mp 869 871 881
intro 882
dne 883
intro 884
intro 885
gen 886
mp 860 868 887
gen 888
mp 151 854 889
intro 890
imp 126 80
= 8 108
imp 893 80
all 894
imp 895 80
imp 892 896
all 897
imp 146 898
all 899
imp 83 80
all 169
imp 902 80
imp 901 903
all 904
ind 146
spec 83 1 187
mp 83 187 907
intro 908
dne 909
intro 910
gen 911
mp 905 906 912
= 25 561
imp 914 80
all 915
imp 916 80
s 333
= 8 918
imp 919 80
all 920
imp 921 80
= 8 93
imp 923 80
all 924
imp 925 80
spec 115 1 187
spec 114 17 927
imp 102 80
spec 487 1 187
+ 561 1
= 931 17
imp 932 80
all 933
imp 934 80
+ 918 1
= 936 5
imp 937 80
all 938
imp 939 80
= 936 6
imp 941 80
all 942
imp 943 80
imp 481 944
spec 115 17 187
spec 945 1 946
mp 102 947 187
subst 940 133 5 434 948
mp 935 187 949
intro 950
mp 929 930 951
mp 926 928 952
subst 922 133 5 434 953
mp 917 187 954
intro 955
gen 956
mp 136 404 957
intro 958
dne 959
mp 896 187 960
intro 961
= 8 561
imp 963 80
all 964
imp 965 80
spec 83 6 187
subst 966 0 1 292 967
mp 896 187 968
intro 969
mp 132 962 970
intro 971
dne 972
intro 973
gen 974
intro 975
gen 976
mp 900 913 977
mp 147 891 978
intro 979
imp 857 80
= 6 133
imp 982 80
all 983
imp 984 80
imp 981 985
imp 138 986
all 987
imp 862 80
= 0 133
imp 990 80
all 991
imp 992 80
imp 989 993
ind 138
mp 862 187 866
intro 996
dne 997
intro 998
mp 994 995 999
= 133 133
spec 983 1 187
mp 1001 1002 265
intro 1003
intro 1004
intro 1005
gen 1006
mp 988 1000 1007
mp 139 980 1008
intro 1009
= 109 17
imp 1011 80
all 1012
imp 1013 80
spec 121 5 187
= 931 5
imp 1016 80
all 1017
imp 1018 80
imp 89 1019
imp 935 1020
= 936 17
imp 1022 80
all 1023
imp 1024 80
imp 89 940
imp 1025 1026
all 1027
spec 106 6 187
spec 1028 1 1029
spec 1021 5 1030
mp 126 1031 187
spec 91 1 187
spec 90 5 1033
subst 285 5 1 187 287
mp 283 1034 1035
mp 144 1032 1036
mp 1014 1015 1037
intro 1038
intro 1039
gen 1040
gen 1041
mp 130 1010 1042
intro 1043
nz 1
law 1045
= 855 249
+ 1 6
= 1048 247
= 6 0
imp 1049 1050
+ 1 108
= 1052 13
= 108 5
imp 1053 1054
all 1055
spec 46 133 187
spec 1056 0 1057
spec 1051 5 1058
= 874 1
+ 108 5
= 1061 1
= 1 715
refl 249
law 1064
subst 1063 249 5 719 1065
subst 1062 5 249 1066 187
+ 51 13
= 1 1061
+ 233 1
+ 606 5
= 1071 1
+ 51 8
+ 51 18
= 1074 177
refl 1073
law 1076
subst 1075 8 13 379 1077
+ 606 1
+ 51 25
= 1079 1080
= 1070 1073
all 1082
spec 23 51 187
spec 1083 5 1084
spec 1081 1 1085
subst 1072 1073 1068 1078 1086
= 1061 13
refl 7
law 1089
subst 1088 6 233 729 1090
subst 1062 1070 1068 1087 1091
subst 1069 7 1068 1092 1090
+ 5 177
+ 17 233
= 1095 1
+ 17 177
= 1097 1080
+ 93 8
+ 5 94
= 1099 1100
all 1101
spec 34 5 187
spec 1102 51 1103
spec 1098 1 1104
subst 1096 1073 1068 1078 1105
= 874 25
subst 1107 133 177 263 879
subst 1060 1094 1068 1106 1108
subst 1060 1068 7 1093 1109
subst 1060 7 249 1067 1110
mp 1047 1059 1111
mp 857 1046 1112
mp 80 187 1113
intro 1114
gen 1115
mp 119 187 1116
intro 1117
dne 1118
intro 1119
gen 1120
mp 122 1044 1121
intro 1122
= 931 108
imp 1124 80
all 1125
imp 1126 80
spec 1125 1 187
+ 561 5
= 1129 133
= 1 331
refl 25
law 1132
subst 1131 25 5 187 1133
subst 285 5 25 1134 287
= 1129 1
+ 51 42
s 25
s 331
= 1 1139
= 1139 1
+ 42 51
+ 5 93
+ 1143 51
= 1144 1
+ 1 606
= 1094 1073
spec 34 1 187
spec 33 51 1148
spec 1147 17 1149
+ 1 712
+ 93 51
+ 5 1152
= 1153 8
= 94 603
spec 15 17 187
spec 1155 51 1156
refl 1151
law 1158
subst 1154 712 606 1157 1159
+ 1143 1
= 1161 1100
spec 22 17 615
spec 1162 51 1163
subst 1145 1151 1146 1160 1164
subst 1145 1146 1137 1150 1165
s 42
= 1 1144
+ 42 0
s 1169
+ 1143 0
s 1171
= 1172 133
add0 42
law 1174
refl 1170
law 1176
subst 1173 1169 42 1175 1177
addS 42 0
law 1179
subst 1145 1170 1167 1178 1180
refl 1142
law 1182
subst 1168 1142 1167 1181 1183
= 1139 133
spec 1155 1 1156
refl 1138
law 1187
subst 1185 25 42 1186 1188
subst 1141 1167 1142 1184 1189
subst 1141 1142 1137 1166 1190
subst 1140 1138 1137 1191 1188
+ 51 93
+ 1193 5
= 1194 1
+ 51 331
= 1196 177
refl 1080
law 1198
subst 1197 25 42 1186 1199
+ 1193 1
+ 51 94
= 1201 1202
spec 1083 17 1084
spec 1203 1 1204
subst 1195 1080 1137 1200 1205
= 1129 13
= 561 1
= 1 1152
= 1152 1
s 363
= 1211 133
refl 716
law 1213
subst 1212 715 17 356 1214
addS 17 0
law 1216
subst 1210 716 108 1215 1217
refl 712
law 1219
subst 1209 712 108 1218 1220
subst 1208 712 606 1157 1221
refl 109
law 1223
subst 1207 108 606 1222 1224
subst 1136 1079 1137 1206 1225
subst 1136 1137 1138 1192 1226
subst 1130 25 5 1135 1227
mp 110 1128 1228
intro 1229
mp 1127 187 1230
intro 1231
gen 1232
mp 88 187 1233
intro 1234
dne 1235
intro 1236
gen 1237
gen 1238
mp 116 1123 1239
intro 1240
= 506 93
imp 1242 80
all 1243
imp 1244 80
= 792 17
spec 1243 8 187
+ 505 18
= 1248 1
= 1 334
subst 1250 94 17 187 345
subst 336 17 94 1251 342
= 1248 13
+ 505 17
= 1 1254
refl 334
law 1256
subst 1255 334 93 187 1257
subst 337 93 334 1258 339
+ 1 605
+ 334 1
+ 1254 5
= 1 1262
= 1262 1
+ 605 1
+ 17 505
+ 1266 5
= 1267 1
+ 5 630
spec 1102 1 1103
spec 32 333 1270
+ 505 5
+ 17 1272
= 1273 25
+ 1 505
= 506 1275
spec 15 333 187
spec 1276 1 1277
refl 793
law 1279
subst 1274 359 630 1278 1280
+ 1266 1
+ 17 506
= 1282 1283
+ 331 1
= 1285 1099
all 1286
spec 23 5 187
spec 1287 333 1288
spec 1284 1 1289
subst 1268 793 1269 1281 1290
subst 1268 1269 1260 1271 1291
= 1262 13
spec 1276 5 1277
refl 1261
law 1295
subst 1293 334 605 1294 1296
subst 1264 1265 1260 1292 1297
subst 1263 1261 1260 1298 1296
+ 333 13
+ 505 375
= 1301 1
+ 1 334
+ 5 1254
= 1304 8
refl 1303
law 1306
subst 1305 334 605 1294 1307
v n6
+ 1309 8
+ 1309 1
+ 5 1311
= 1310 1312
all 1313
spec 34 333 187
spec 1314 1 1315
spec 797 5 1316
subst 1302 1303 1260 1308 1317
= 1248 506
refl 792
law 1320
subst 1319 8 13 379 1321
subst 1249 1300 1260 1318 1322
subst 1249 1260 1261 1299 1323
subst 1253 334 93 1259 1324
subst 1249 94 17 1252 1325
mp 1246 1247 1326
intro 1327
mp 1245 187 1328
intro 1329
gen 1330
mp 97 187 1331
intro 1332
dne 1333
mp 469 187 1334
intro 1335
gen 1336
mp 97 187 1337
intro 1338
dne 1339
intro 1340
intro 1341
gen 1342
gen 1343
gen 1344
mp 107 1241 1345
intro 1346
= 249 1
spec 87 0 187
= 715 1
subst 1350 5 1 187 719
mp 1348 1349 1351
intro 1352
intro 1353
gen 1354
gen 1355
mp 92 1347 1356
intro 1357
spec 81 1 187
spec 3 1 187
mp 3 1359 1360
intro 1361
gen 1362
mp 84 1358 1363
intro 1364
* 227 5
= 1366 1
* 1 18
* 5 227
= 1369 1
* 1 17
+ 1371 61
+ 598 535
= 1373 1
+ 67 61
+ 635 535
+ 635 1
= 1376 1377
spec 63 1 187
spec 62 5 1379
refl 1375
law 1381
subst 1378 61 56 1380 1382
= 1373 682
spec 62 17 1379
refl 1372
law 1386
subst 1384 1371 67 1385 1387
subst 1374 1375 74 1383 1388
* 5 94
+ 598 56
= 1390 1391
spec 70 17 691
spec 1392 5 1393
subst 1370 1372 74 1389 1394
* 227 1
* 1 227
= 1396 1397
spec 63 18 187
spec 1398 1 1399
subst 1367 1368 74 1395 1400
gen 1401
gen 1402
gen 1403
mp 78 1365 1404
intro 1405
* 17 855
+ 66 152
= 1407 1408
imp 69 1409
all 1410
* 5 247
* 5 0
+ 56 1413
= 1412 1414
ind 69
* 17 249
= 1417 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1421 1422
* 17 0
= 1 1424
mul0 5
law 1426
refl 1413
law 1428
subst 1425 1413 0 1427 1429
refl 1420
law 1431
subst 1423 0 1413 1430 1432
= 1 1421
add0 56
law 1435
subst 1434 1420 56 1436 1432
subst 1419 1420 1414 1433 1437
= 1417 67
refl 1412
law 1440
subst 1439 247 1 253 1441
subst 1418 56 1414 1438 1442
mp 1415 1416 1443
* 93 874
= 1445 1
* 17 9
* 93 872
= 1448 1
+ 65 17
* 93 18
+ 1451 93
= 1452 1
+ 68 17
+ 423 635
+ 1455 93
= 1456 1
+ 67 17
+ 66 1458
+ 635 93
+ 423 1460
+ 423 1
= 1461 1462
mulS 17 1
law 1464
subst 492 152 1458 1465 436
refl 1459
law 1467
subst 1463 1458 152 1466 1468
+ 1455 1
+ 423 1377
= 1470 1471
* 333 93
+ 1473 5
+ 1474 1
+ 1473 8
= 1475 1476
all 1477
spec 23 66 187
spec 1478 67 1479
spec 1472 17 1480
subst 1457 1459 1408 1469 1481
= 1452 603
refl 1450
law 1484
subst 1483 65 68 187 1485
subst 1453 1454 1408 1482 1486
mulS 17 8
law 1488
subst 1449 1450 1408 1487 1489
= 1445 432
refl 1407
law 1492
subst 1491 855 9 877 1493
subst 1446 1447 1408 1490 1494
intro 1495
gen 1496
mp 1411 1444 1497
gen 1498
gen 1499
mp 72 1406 1500
intro 1501
* 133 5
= 153 1503
imp 62 1504
all 1505
* 1 0
= 1507 48
ind 62
= 1413 1
* 0 5
= 1 1511
spec 49 1 187
refl 48
law 1514
subst 1512 48 0 1513 1515
mul0 1
law 1517
subst 1510 0 48 1516 1518
mp 1508 1509 1519
= 577 1
+ 56 5
+ 66 17
= 1523 1
+ 61 5
* 6 17
= 1 1526
spec 59 1 187
spec 58 5 1528
refl 1503
law 1530
subst 1527 1503 1525 1529 1531
= 1523 42
refl 1522
law 1534
subst 1533 56 61 187 1535
subst 1524 1525 1503 1532 1536
mulS 5 1
law 1538
subst 1521 1522 1503 1537 1539
intro 1540
gen 1541
mp 1506 1520 1542
gen 1543
mp 64 1502 1544
intro 1545
* 6 133
+ 153 133
= 1547 1548
imp 58 1549
all 1550
* 133 0
+ 1507 0
= 1552 1553
ind 58
* 6 0
= 1556 1
+ 1413 0
= 1 1558
add0 1507
law 1560
refl 1553
law 1562
subst 1559 1553 1507 1561 1563
= 1 1413
refl 1507
law 1566
subst 1565 1507 0 1518 1567
subst 200 1507 1553 1564 1568
mul0 133
law 1570
subst 1557 0 1553 1569 1571
mp 1554 1555 1572
* 108 6
= 1574 1
+ 55 6
* 108 5
+ 1577 108
= 1578 1
+ 57 6
+ 66 5
+ 1581 108
= 1582 1
+ 57 5
s 1584
+ 1581 17
s 1586
= 1587 1
+ 1522 1
s 1589
+ 1523 5
s 1591
= 1592 1
+ 1522 133
+ 1523 6
= 1595 1048
= 1 577
refl 153
law 1598
subst 1597 153 1522 1539 1599
refl 1594
law 1601
subst 1596 1522 153 1600 1602
= 1 1595
addS 1522 1
law 1605
subst 1604 1594 1590 1606 1602
subst 1593 1594 1548 1603 1607
= 1587 133
+ 1581 1
+ 1422 5
= 1610 1611
+ 423 5
+ 1613 1
+ 1462 5
= 1614 1615
all 1616
spec 29 56 187
spec 1617 1 1618
spec 1612 5 1619
refl 1585
law 1621
subst 1609 1584 1589 1620 1622
subst 1588 1590 1548 1608 1623
addS 57 5
law 1625
subst 1583 1585 1548 1624 1626
= 1578 1052
refl 1576
law 1629
subst 1628 55 57 187 1630
subst 1579 1580 1548 1627 1631
mulS 6 1
law 1633
subst 1575 1576 1548 1632 1634
intro 1635
gen 1636
mp 1551 1573 1637
gen 1638
mp 60 1546 1639
intro 1640
= 680 1
+ 1507 1
+ 1413 5
= 1644 1
= 1644 13
refl 1643
law 1647
subst 1646 1507 0 1518 1648
subst 1645 2 1 1360 1649
mulS 1 0
law 1651
subst 1642 1643 1 1650 1652
gen 1653
mp 54 1641 1654
intro 1655
= 405 0
imp 49 1657
all 1658
* 0 0
= 1660 0
ind 49
mul0 0
law 1663
mp 1661 1662 1664
= 425 1
+ 48 0
+ 1511 0
= 1668 1
add0 48
law 1670
subst 1669 48 0 187 1671
mulS 0 1
law 1673
subst 1666 1667 0 1672 1674
intro 1675
gen 1676
mp 1659 1665 1677
mp 50 1656 1678
intro 1679
= 94 25
imp 1681 170
= 359 8
imp 1683 413
all 1684
spec 40 17 187
spec 1685 5 1686
spec 1682 1 1687
= 1143 1
spec 14 5 242
subst 1689 13 8 1690 187
subst 332 42 8 1691 1186
mp 36 1688 1692
intro 1693
gen 1694
gen 1695
gen 1696
mp 47 1680 1697
intro 1698
+ 17 133
= 1700 855
imp 1701 37
imp 38 1702
all 1703
= 249 247
imp 1705 85
ind 38
subst 1350 247 1 253 187
subst 312 249 1 1708 1066
intro 1709
mp 1706 1707 1710
= 1138 9
inj 25 8
law 1713
+ 93 6
= 1715 1
subst 1716 855 9 877 187
= 1 1715
addS 17 1
law 1719
refl 1700
law 1721
subst 1718 1700 1138 1720 1722
subst 1141 1700 9 1717 1723
mp 1712 1714 1724
mp 36 187 1725
intro 1726
intro 1727
gen 1728
mp 1704 1711 1729
gen 1730
gen 1731
mp 41 1699 1732
intro 1733
+ 93 18
= 1735 1
+ 227 5
= 1737 1
+ 375 1
+ 17 93
+ 1740 1
+ 17 94
= 1741 1742
spec 1287 17 1288
spec 1743 1 1744
= 1737 13
spec 1155 5 1156
refl 19
law 1748
subst 1746 18 375 1747 1749
subst 1738 1739 31 1745 1750
= 1 1737
+ 227 1
+ 93 25
= 1753 1754
= 1261 792
all 1756
spec 23 17 187
spec 1757 5 1758
spec 1755 1 1759
subst 1752 19 20 1760 1749
subst 1736 19 31 1751 1761
gen 1762
gen 1763
gen 1764
mp 35 1734 1765
intro 1766
+ 17 13
+ 331 17
= 1 1769
spec 1757 1 1758
spec 1286 5 1771
refl 26
law 1773
subst 1770 26 1768 1772 1774
= 1735 94
refl 20
law 1777
subst 1776 8 13 379 1778
subst 1736 1768 26 1775 1779
subst 1738 20 26 1780 1760
gen 1781
gen 1782
gen 1783
mp 30 1767 1784
intro 1785
+ 18 133
+ 17 855
= 1787 1788
imp 21 1789
all 1790
+ 8 0
+ 5 247
= 1792 1793
ind 21
+ 18 0
= 1796 1
= 18 25
= 1 249
refl 247
law 1800
subst 1799 247 1 253 1801
subst 1798 1 247 1802 208
add0 8
law 1804
subst 1797 8 1793 1803 1805
mp 1794 1795 1806
+ 227 6
= 1808 1
s 19
s 1737
= 1811 1
s 20
s 1735
= 1814 1
+ 17 9
+ 93 872
= 1817 94
refl 1816
law 1819
subst 1818 9 855 880 1820
= 1 1817
addS 17 8
law 1823
subst 1822 1816 1813 1824 1820
subst 1815 1816 1788 1821 1825
= 1811 133
refl 1810
law 1828
subst 1827 19 20 187 1829
subst 1812 1813 1788 1826 1830
addS 18 1
law 1832
subst 1809 1810 1788 1831 1833
intro 1834
gen 1835
mp 1791 1807 1836
gen 1837
gen 1838
mp 24 1786 1839
intro 1840
+ 133 5
= 855 1842
imp 14 1843
all 1844
= 247 2
ind 14
+ 0 5
= 1 1848
refl 2
law 1850
subst 1849 2 1 1360 1851
subst 1348 1 2 1852 253
mp 1846 1847 1853
s 13
+ 6 17
= 1 1856
spec 11 1 187
spec 10 5 1858
refl 1842
law 1860
subst 1857 1842 1855 1859 1861
= 872 133
refl 9
law 1864
subst 1863 8 13 187 1865
subst 873 1855 1842 1862 1866
subst 1060 9 1842 1867 877
intro 1868
gen 1869
mp 1845 1854 1870
gen 1871
mp 16 1841 1872
intro 1873
+ 6 133
s 855
= 1875 1876
imp 10 1877
all 1878
+ 133 0
= 1880 248
ind 10
+ 6 0
= 1883 1
subst 982 1 247 1802 265
add0 133
law 1886
subst 1884 133 248 1885 1887
mp 1881 1882 1888
+ 108 6
= 1890 1
s 7
s 1061
= 1893 1
s 9
s 872
= 1896 133
refl 1895
law 1898
subst 1897 9 855 880 1899
= 1893 133
refl 1892
law 1902
subst 1901 7 9 187 1903
subst 1894 1895 1876 1900 1904
addS 6 1
law 1906
subst 1891 1892 1876 1905 1907
intro 1908
gen 1909
mp 1879 1889 1910
gen 1911
mp 12 1874 1912
intro 1913
+ 0 133
= 1915 133
imp 3 1916
all 1917
+ 0 0
= 1919 0
ind 3
mp 1920 1921 294
+ 0 6
= 1923 1
s 2
s 1848
= 1926 133
refl 1925
law 1928
subst 1927 2 1 187 1929
addS 0 1
law 1931
subst 1924 1925 133 1930 1932
intro 1933
gen 1934
mp 1918 1922 1935
mp 4 1914 1936"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → (((n0 + n3) = (n1 + n2)) → ((((((((n2 + n3) = 0) → False) → ((n0 = n1) → False)) → ((((n0 = n1) → False) → (((n2 + n3) = 0) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n2 + n3)) → False)) → False) → ((n0 = n1) → False)) → ((((n0 = n1) → False) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n2 + n3)) → False)) → False)) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → (((n0 + n3) = (n1 + n2)) → (((((((n2 + n3) = 0) → False) → ((n0 = n1) → False)) → (((n0 = n1) → False) ∧ ((n2 + n3) = 0))) → False) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n2 + n3))) → ((n0 = n1) → False)) ∧ (((n0 = n1) → False) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = (n2 + n3)))))))))))) :=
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
