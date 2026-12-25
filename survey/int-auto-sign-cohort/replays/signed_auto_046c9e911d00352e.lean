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
  peanis_table% "z
* 0 0
+ 1 1
+ 2 0
s 0
+ 2 4
= 3 5
+ 0 0
+ 0 4
= 7 8
bot
imp 9 10
imp 9 11
imp 12 10
imp 13 10
= 8 7
imp 15 10
imp 15 16
imp 17 10
imp 14 18
imp 6 19
* 0 4
+ 21 1
+ 22 0
+ 22 4
= 23 24
+ 4 0
= 26 8
imp 27 10
imp 9 28
imp 29 10
imp 30 10
+ 4 4
= 32 7
imp 33 10
imp 15 34
imp 35 10
imp 31 36
imp 25 37
+ 1 21
+ 39 0
+ 39 4
= 40 41
= 7 32
imp 43 10
imp 9 44
imp 45 10
imp 46 10
= 8 26
imp 48 10
imp 15 49
imp 50 10
imp 47 51
imp 42 52
v n0
s 54
s 55
* 0 56
+ 57 1
+ 58 0
+ 58 4
= 59 60
+ 56 0
= 62 8
imp 63 10
imp 9 64
imp 65 10
imp 66 10
+ 56 4
= 68 7
imp 69 10
imp 15 70
imp 71 10
imp 67 72
imp 61 73
+ 1 57
+ 75 0
+ 75 4
= 76 77
= 7 68
imp 79 10
imp 9 80
imp 81 10
imp 82 10
= 8 62
imp 84 10
imp 15 85
imp 86 10
imp 83 87
imp 78 88
* 4 0
+ 90 1
+ 91 0
+ 1 90
+ 93 4
= 92 94
imp 27 11
imp 96 10
imp 97 10
imp 33 16
imp 99 10
imp 98 100
imp 95 101
* 4 4
+ 103 1
+ 104 0
+ 21 90
+ 106 4
= 105 107
imp 27 28
imp 109 10
imp 110 10
imp 33 34
imp 112 10
imp 111 113
imp 108 114
+ 90 21
+ 116 0
+ 1 103
+ 118 4
= 117 119
imp 27 44
imp 121 10
imp 122 10
imp 33 49
imp 124 10
imp 123 125
imp 120 126
* 4 56
+ 128 1
+ 129 0
+ 57 90
+ 131 4
= 130 132
imp 27 64
imp 134 10
imp 135 10
imp 33 70
imp 137 10
imp 136 138
imp 133 139
+ 90 57
+ 141 0
+ 1 128
+ 143 4
= 142 144
imp 27 80
imp 146 10
imp 147 10
imp 33 85
imp 149 10
imp 148 150
imp 145 151
+ 93 0
+ 91 4
= 153 154
imp 43 11
imp 156 10
imp 157 10
imp 48 16
imp 159 10
imp 158 160
imp 155 161
+ 106 0
+ 104 4
= 163 164
imp 43 28
imp 166 10
imp 167 10
imp 48 34
imp 169 10
imp 168 170
imp 165 171
+ 118 0
+ 116 4
= 173 174
imp 43 44
imp 176 10
imp 177 10
imp 48 49
imp 179 10
imp 178 180
imp 175 181
+ 131 0
+ 129 4
= 183 184
imp 43 64
imp 186 10
imp 187 10
imp 48 70
imp 189 10
imp 188 190
imp 185 191
+ 143 0
+ 141 4
= 193 194
imp 43 80
imp 196 10
imp 197 10
imp 48 85
imp 199 10
imp 198 200
imp 195 201
v n1
s 203
s 204
* 205 0
+ 206 1
+ 207 0
+ 1 206
+ 209 4
= 208 210
+ 205 0
= 212 8
imp 213 11
imp 214 10
imp 215 10
+ 205 4
= 217 7
imp 218 16
imp 219 10
imp 216 220
imp 211 221
* 205 4
+ 223 1
+ 224 0
+ 21 206
+ 226 4
= 225 227
imp 213 28
imp 229 10
imp 230 10
imp 218 34
imp 232 10
imp 231 233
imp 228 234
+ 206 21
+ 236 0
+ 1 223
+ 238 4
= 237 239
imp 213 44
imp 241 10
imp 242 10
imp 218 49
imp 244 10
imp 243 245
imp 240 246
* 205 56
+ 248 1
+ 249 0
+ 57 206
+ 251 4
= 250 252
imp 213 64
imp 254 10
imp 255 10
imp 218 70
imp 257 10
imp 256 258
imp 253 259
+ 206 57
+ 261 0
+ 1 248
+ 263 4
= 262 264
imp 213 80
imp 266 10
imp 267 10
imp 218 85
imp 269 10
imp 268 270
imp 265 271
+ 209 0
+ 207 4
= 273 274
= 7 217
imp 276 11
imp 277 10
imp 278 10
= 8 212
imp 280 16
imp 281 10
imp 279 282
imp 275 283
+ 226 0
+ 224 4
= 285 286
imp 276 28
imp 288 10
imp 289 10
imp 280 34
imp 291 10
imp 290 292
imp 287 293
+ 238 0
+ 236 4
= 295 296
imp 276 44
imp 298 10
imp 299 10
imp 280 49
imp 301 10
imp 300 302
imp 297 303
+ 251 0
+ 249 4
= 305 306
imp 276 64
imp 308 10
imp 309 10
imp 280 70
imp 311 10
imp 310 312
imp 307 313
+ 263 0
+ 261 4
= 315 316
imp 276 80
imp 318 10
imp 319 10
imp 280 85
imp 321 10
imp 320 322
imp 317 323
imp 324 10
imp 314 325
imp 326 10
imp 327 10
imp 304 328
imp 329 10
imp 330 10
imp 294 331
imp 332 10
imp 333 10
imp 284 334
imp 335 10
imp 336 10
imp 272 337
imp 338 10
imp 339 10
imp 260 340
imp 341 10
imp 342 10
imp 247 343
imp 344 10
imp 345 10
imp 235 346
imp 347 10
imp 348 10
imp 222 349
imp 350 10
imp 351 10
imp 202 352
imp 353 10
imp 354 10
imp 192 355
imp 356 10
imp 357 10
imp 182 358
imp 359 10
imp 360 10
imp 172 361
imp 362 10
imp 363 10
imp 162 364
imp 365 10
imp 366 10
imp 152 367
imp 368 10
imp 369 10
imp 140 370
imp 371 10
imp 372 10
imp 127 373
imp 374 10
imp 375 10
imp 115 376
imp 377 10
imp 378 10
imp 102 379
imp 380 10
imp 381 10
imp 89 382
imp 383 10
imp 384 10
imp 74 385
imp 386 10
imp 387 10
imp 53 388
imp 389 10
imp 390 10
imp 38 391
imp 392 10
imp 393 10
imp 20 394
imp 395 10
all 396
all 397"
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
= 5 1
= 25 5
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 1
= 92 17
imp 93 84
all 94
imp 95 84
= 92 5
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
= 7 5
imp 106 84
all 107
imp 108 84
imp 109 84
all 110
s 17
+ 112 1
= 113 5
imp 114 84
all 115
imp 116 84
imp 82 84
imp 117 118
all 119
all 120
* 0 51
* 0 0
+ 122 123
+ 124 0
+ 124 51
= 125 126
+ 0 0
+ 0 51
= 128 129
+ 51 0
= 131 129
imp 132 84
imp 130 133
imp 134 84
imp 135 84
= 129 128
+ 51 51
= 138 128
imp 139 84
imp 137 140
imp 141 84
imp 136 142
imp 127 143
+ 123 122
+ 145 0
+ 145 51
= 146 147
= 128 138
imp 149 84
imp 130 150
imp 151 84
imp 152 84
= 129 131
imp 154 84
imp 137 155
imp 156 84
imp 153 157
imp 148 158
s 1
s 160
* 0 161
+ 162 123
+ 163 0
+ 163 51
= 164 165
+ 161 0
= 167 129
imp 168 84
imp 130 169
imp 170 84
imp 171 84
+ 161 51
= 173 128
imp 174 84
imp 137 175
imp 176 84
imp 172 177
imp 166 178
+ 123 162
+ 180 0
+ 180 51
= 181 182
= 128 173
imp 184 84
imp 130 185
imp 186 84
imp 187 84
= 129 167
imp 189 84
imp 137 190
imp 191 84
imp 188 192
imp 183 193
* 51 0
+ 195 123
+ 196 0
+ 123 195
+ 198 51
= 197 199
imp 130 84
imp 132 201
imp 202 84
imp 203 84
imp 137 84
imp 139 205
imp 206 84
imp 204 207
imp 200 208
* 51 51
+ 210 123
+ 211 0
+ 122 195
+ 213 51
= 212 214
imp 132 133
imp 216 84
imp 217 84
imp 139 140
imp 219 84
imp 218 220
imp 215 221
+ 195 122
+ 223 0
+ 123 210
+ 225 51
= 224 226
imp 132 150
imp 228 84
imp 229 84
imp 139 155
imp 231 84
imp 230 232
imp 227 233
* 51 161
+ 235 123
+ 236 0
+ 162 195
+ 238 51
= 237 239
imp 132 169
imp 241 84
imp 242 84
imp 139 175
imp 244 84
imp 243 245
imp 240 246
+ 195 162
+ 248 0
+ 123 235
+ 250 51
= 249 251
imp 132 185
imp 253 84
imp 254 84
imp 139 190
imp 256 84
imp 255 257
imp 252 258
+ 198 0
+ 196 51
= 260 261
imp 149 201
imp 263 84
imp 264 84
imp 154 205
imp 266 84
imp 265 267
imp 262 268
+ 213 0
+ 211 51
= 270 271
imp 149 133
imp 273 84
imp 274 84
imp 154 140
imp 276 84
imp 275 277
imp 272 278
+ 225 0
+ 223 51
= 280 281
imp 149 150
imp 283 84
imp 284 84
imp 154 155
imp 286 84
imp 285 287
imp 282 288
+ 238 0
+ 236 51
= 290 291
imp 149 169
imp 293 84
imp 294 84
imp 154 175
imp 296 84
imp 295 297
imp 292 298
+ 250 0
+ 248 51
= 300 301
imp 149 185
imp 303 84
imp 304 84
imp 154 190
imp 306 84
imp 305 307
imp 302 308
s 6
* 310 0
+ 311 123
+ 312 0
+ 123 311
+ 314 51
= 313 315
+ 310 0
= 317 129
imp 318 201
imp 319 84
imp 320 84
+ 310 51
= 322 128
imp 323 205
imp 324 84
imp 321 325
imp 316 326
* 310 51
+ 328 123
+ 329 0
+ 122 311
+ 331 51
= 330 332
imp 318 133
imp 334 84
imp 335 84
imp 323 140
imp 337 84
imp 336 338
imp 333 339
+ 311 122
+ 341 0
+ 123 328
+ 343 51
= 342 344
imp 318 150
imp 346 84
imp 347 84
imp 323 155
imp 349 84
imp 348 350
imp 345 351
* 310 161
+ 353 123
+ 354 0
+ 162 311
+ 356 51
= 355 357
imp 318 169
imp 359 84
imp 360 84
imp 323 175
imp 362 84
imp 361 363
imp 358 364
+ 311 162
+ 366 0
+ 123 353
+ 368 51
= 367 369
imp 318 185
imp 371 84
imp 372 84
imp 323 190
imp 374 84
imp 373 375
imp 370 376
+ 314 0
+ 312 51
= 378 379
= 128 322
imp 381 201
imp 382 84
imp 383 84
= 129 317
imp 385 205
imp 386 84
imp 384 387
imp 380 388
+ 331 0
+ 329 51
= 390 391
imp 381 133
imp 393 84
imp 394 84
imp 385 140
imp 396 84
imp 395 397
imp 392 398
+ 343 0
+ 341 51
= 400 401
imp 381 150
imp 403 84
imp 404 84
imp 385 155
imp 406 84
imp 405 407
imp 402 408
+ 356 0
+ 354 51
= 410 411
imp 381 169
imp 413 84
imp 414 84
imp 385 175
imp 416 84
imp 415 417
imp 412 418
+ 368 0
+ 366 51
= 420 421
imp 381 185
imp 423 84
imp 424 84
imp 385 190
imp 426 84
imp 425 427
imp 422 428
imp 429 84
imp 419 430
imp 431 84
imp 432 84
imp 409 433
imp 434 84
imp 435 84
imp 399 436
imp 437 84
imp 438 84
imp 389 439
imp 440 84
imp 441 84
imp 377 442
imp 443 84
imp 444 84
imp 365 445
imp 446 84
imp 447 84
imp 352 448
imp 449 84
imp 450 84
imp 340 451
imp 452 84
imp 453 84
imp 327 454
imp 455 84
imp 456 84
imp 309 457
imp 458 84
imp 459 84
imp 299 460
imp 461 84
imp 462 84
imp 289 463
imp 464 84
imp 465 84
imp 279 466
imp 467 84
imp 468 84
imp 269 469
imp 470 84
imp 471 84
imp 259 472
imp 473 84
imp 474 84
imp 247 475
imp 476 84
imp 477 84
imp 234 478
imp 479 84
imp 480 84
imp 222 481
imp 482 84
imp 483 84
imp 209 484
imp 485 84
imp 486 84
imp 194 487
imp 488 84
imp 489 84
imp 179 490
imp 491 84
imp 492 84
imp 159 493
imp 494 84
imp 495 84
imp 144 496
imp 497 84
+ 123 123
+ 499 0
+ 499 51
= 500 501
imp 130 201
imp 503 84
imp 504 84
imp 137 205
imp 506 84
imp 505 507
imp 502 508
hyp
s 500
+ 511 1
= 512 501
imp 513 84
all 514
imp 515 84
= 512 5
imp 517 84
all 518
imp 519 84
= 500 1
imp 521 84
imp 520 522
spec 120 500 510
spec 523 501 524
+ 511 0
= 526 501
spec 514 0 510
= 526 1
= 1 501
= 501 1
spec 3 51 510
+ 1 51
= 501 533
= 499 1
add0 0
law 536
+ 0 123
= 538 2
mul0 0
law 540
refl 538
law 542
subst 539 123 0 541 543
+ 1 123
= 499 545
refl 499
law 547
subst 546 123 0 541 548
subst 535 538 128 544 549
subst 535 128 0 537 550
refl 501
law 552
subst 534 499 0 551 553
subst 531 129 51 532 554
subst 530 501 51 555 553
add0 51
law 557
+ 1 0
= 526 559
= 511 160
= 500 559
refl 500
law 563
subst 562 499 0 551 564
subst 521 128 0 537 565
refl 511
law 567
subst 561 500 0 566 568
refl 526
law 570
subst 560 511 51 569 571
subst 529 131 51 558 572
subst 529 51 501 556 573
mp 527 528 574
intro 575
mp 516 525 576
mp 502 577 510
intro 578
dne 579
intro 580
mp 509 510 581
s 125
+ 583 1
= 584 126
imp 585 84
all 586
imp 587 84
= 584 5
imp 589 84
all 590
imp 591 84
= 125 1
imp 593 84
imp 592 594
spec 120 125 510
spec 595 126 596
+ 583 0
= 598 126
spec 586 0 510
= 598 1
= 1 126
= 126 1
= 126 533
= 124 1
= 124 545
spec 49 51 510
refl 124
law 608
subst 606 122 0 607 609
subst 605 538 128 544 610
subst 605 128 0 537 611
refl 126
law 613
subst 604 124 0 612 614
subst 603 129 51 532 615
subst 602 126 51 616 614
= 598 559
= 583 160
= 125 559
refl 125
law 621
subst 620 124 0 612 622
subst 593 128 0 537 623
refl 583
law 625
subst 619 125 0 624 626
refl 598
law 628
subst 618 583 51 627 629
subst 601 131 51 558 630
subst 601 51 126 617 631
mp 599 600 632
intro 633
mp 588 597 634
mp 127 635 510
intro 636
dne 637
intro 638
mp 144 510 639
s 146
+ 641 1
= 642 147
imp 643 84
all 644
imp 645 84
= 642 5
imp 647 84
all 648
imp 649 84
= 146 1
imp 651 84
imp 650 652
spec 120 146 510
spec 653 147 654
+ 641 0
= 656 147
spec 644 0 510
= 656 1
= 1 147
= 147 1
= 147 533
= 145 1
+ 0 122
= 664 2
refl 664
law 666
subst 665 122 0 607 667
+ 1 122
= 145 669
refl 145
law 671
subst 670 123 0 541 672
subst 663 664 128 668 673
subst 663 128 0 537 674
refl 147
law 676
subst 662 145 0 675 677
subst 661 129 51 532 678
subst 660 147 51 679 677
= 656 559
= 641 160
= 146 559
refl 146
law 684
subst 683 145 0 675 685
subst 651 128 0 537 686
refl 641
law 688
subst 682 146 0 687 689
refl 656
law 691
subst 681 641 51 690 692
subst 659 131 51 558 693
subst 659 51 147 680 694
mp 657 658 695
intro 696
mp 646 655 697
mp 148 698 510
intro 699
dne 700
intro 701
mp 159 510 702
* 0 310
+ 704 123
+ 705 0
s 706
+ 707 1
+ 705 51
= 708 709
imp 710 84
all 711
imp 712 84
s 112
* 0 714
+ 715 123
+ 716 0
s 717
+ 718 1
= 719 5
imp 720 84
all 721
imp 722 84
= 706 1
imp 724 84
imp 723 725
spec 120 164 510
spec 726 165 727
s 164
+ 729 0
= 730 165
spec 711 0 510
+ 707 0
= 733 1
= 1 709
= 709 1
= 709 533
= 705 1
= 705 545
= 704 1
+ 51 1
+ 51 741
* 0 742
spec 49 742 510
= 704 48
= 310 1
+ 741 51
+ 51 5
+ 748 51
= 749 1
+ 51 533
+ 5 51
+ 51 752
= 753 741
spec 15 1 510
spec 14 51 755
refl 751
law 757
subst 754 533 741 756 758
+ 748 1
+ 51 8
= 760 761
all 762
spec 23 51 510
spec 763 1 764
spec 762 51 765
subst 750 751 742 759 766
s 741
= 1 749
+ 741 0
s 770
+ 748 0
s 772
= 773 160
add0 741
law 775
refl 771
law 777
subst 774 770 741 776 778
addS 741 0
law 780
subst 750 771 768 779 781
refl 747
law 783
subst 769 747 768 782 784
= 310 160
= 6 1
= 1 752
= 752 1
s 559
+ 5 0
s 791
= 792 160
add0 1
law 794
refl 790
law 796
subst 793 559 1 795 797
addS 1 0
law 799
subst 789 790 160 798 800
refl 533
law 802
subst 788 533 160 801 803
subst 787 533 741 756 804
refl 161
law 806
subst 786 160 741 805 807
subst 746 768 747 785 808
subst 746 747 742 767 809
refl 162
law 811
subst 745 161 742 810 812
subst 740 743 0 744 813
refl 163
law 815
subst 739 162 0 814 816
subst 738 538 128 544 817
subst 738 128 0 537 818
refl 165
law 820
subst 737 163 0 819 821
subst 736 129 51 532 822
subst 735 165 51 823 821
= 733 559
= 707 160
= 706 559
refl 164
law 828
subst 827 163 0 819 829
subst 724 128 0 537 830
refl 729
law 832
subst 826 164 0 831 833
refl 730
law 835
subst 825 729 51 834 836
subst 734 131 51 558 837
subst 734 51 165 824 838
mp 731 732 839
intro 840
mp 713 728 841
mp 166 842 510
intro 843
dne 844
intro 845
mp 179 510 846
+ 123 704
+ 848 0
s 849
+ 850 1
+ 848 51
= 851 852
imp 853 84
all 854
imp 855 84
+ 123 715
+ 857 0
s 858
+ 859 1
= 860 5
imp 861 84
all 862
imp 863 84
= 849 1
imp 865 84
imp 864 866
spec 120 181 510
spec 867 182 868
s 181
+ 870 0
= 871 182
spec 854 0 510
+ 850 0
= 874 1
= 1 852
= 852 1
= 852 533
= 848 1
+ 0 162
+ 0 704
= 881 2
refl 880
law 883
subst 882 162 0 814 884
+ 1 704
= 848 886
refl 180
law 888
subst 887 123 0 541 889
subst 879 880 128 885 890
subst 879 128 0 537 891
refl 182
law 893
subst 878 180 0 892 894
subst 877 129 51 532 895
subst 876 182 51 896 894
= 874 559
= 850 160
= 849 559
refl 181
law 901
subst 900 180 0 892 902
subst 865 128 0 537 903
refl 870
law 905
subst 899 181 0 904 906
refl 871
law 908
subst 898 870 51 907 909
subst 875 131 51 558 910
subst 875 51 182 897 911
mp 872 873 912
intro 913
mp 856 869 914
mp 183 915 510
intro 916
dne 917
intro 918
mp 194 510 919
s 197
+ 921 1
= 922 199
imp 923 84
all 924
imp 925 84
= 922 5
imp 927 84
all 928
imp 929 84
= 197 1
imp 931 84
imp 930 932
spec 120 197 510
spec 933 199 934
+ 921 0
= 936 199
spec 924 0 510
= 936 1
= 1 199
= 199 1
= 199 533
= 198 1
+ 0 195
= 944 2
mul0 51
law 946
refl 944
law 948
subst 945 195 0 947 949
+ 1 195
= 198 951
refl 198
law 953
subst 952 123 0 541 954
subst 943 944 128 950 955
subst 943 128 0 537 956
refl 199
law 958
subst 942 198 0 957 959
subst 941 129 51 532 960
subst 940 199 51 961 959
= 936 559
= 921 160
= 197 559
= 196 1
= 196 545
refl 196
law 968
subst 967 195 0 947 969
subst 966 538 128 544 970
subst 966 128 0 537 971
refl 197
law 973
subst 965 196 0 972 974
subst 931 128 0 537 975
refl 921
law 977
subst 964 197 0 976 978
refl 936
law 980
subst 963 921 51 979 981
subst 939 131 51 558 982
subst 939 51 199 962 983
mp 937 938 984
intro 985
mp 926 935 986
mp 200 987 510
intro 988
dne 989
intro 990
mp 209 510 991
intro 510
= 131 1
= 1 129
refl 129
law 996
subst 995 129 51 532 997
subst 994 51 129 998 558
mp 132 510 999
mp 132 1000 999
intro 1001
mp 217 510 1002
mp 84 993 1003
intro 1004
mp 218 1005 510
intro 1006
dne 1007
intro 1008
intro 1009
mp 222 510 1010
s 224
+ 1012 1
= 1013 226
imp 1014 84
all 1015
imp 1016 84
= 1013 5
imp 1018 84
all 1019
imp 1020 84
= 224 1
imp 1022 84
imp 1021 1023
spec 120 224 510
spec 1024 226 1025
+ 1012 51
= 1027 226
spec 1015 51 510
= 1027 1
= 1 226
= 226 533
= 225 1
+ 0 210
= 1034 2
spec 56 51 510
refl 1034
law 1037
subst 1035 210 51 1036 1038
+ 1 210
= 225 1040
refl 225
law 1042
subst 1041 123 0 541 1043
subst 1033 1034 129 1039 1044
subst 1033 129 51 532 1045
refl 226
law 1047
subst 1032 225 51 1046 1048
subst 1031 226 138 1049 1048
= 1027 533
= 1012 160
= 224 559
= 223 1
= 223 669
refl 223
law 1056
subst 1055 195 0 947 1057
subst 1054 664 128 668 1058
subst 1054 128 0 537 1059
refl 224
law 1061
subst 1053 223 0 1060 1062
subst 1022 128 0 537 1063
refl 1012
law 1065
subst 1052 224 0 1064 1066
refl 1027
law 1068
subst 1051 1012 51 1067 1069
subst 1030 138 226 1050 1070
mp 1028 1029 1071
intro 1072
mp 1017 1026 1073
mp 227 1074 510
intro 1075
dne 1076
intro 1077
mp 234 510 1078
= 239 237
+ 704 195
+ 1081 51
s 1082
+ 1083 1
* 51 310
+ 1085 123
+ 1086 0
= 1084 1087
imp 1088 84
all 1089
imp 1090 84
+ 715 195
+ 1092 51
s 1093
+ 1094 1
= 1095 5
imp 1096 84
all 1097
imp 1098 84
= 1082 1
imp 1100 84
imp 1099 1101
spec 120 239 510
spec 1102 237 1103
s 239
+ 1105 1
= 1106 237
spec 1089 1 510
+ 1083 5
= 1109 1
= 1 1087
= 1087 1
+ 742 0
add0 742
law 1114
= 1087 559
= 1086 1
+ 742 123
+ 51 748
+ 1119 123
+ 1119 1
= 1120 1121
refl 1118
law 1123
subst 1122 123 0 541 1124
= 1086 545
= 1085 1
* 51 742
* 51 1119
= 1129 1
* 51 741
+ 210 1131
* 51 748
+ 210 1133
= 1134 1
+ 51 1131
+ 51 1133
= 1137 741
= 1133 1
+ 210 55
* 51 5
+ 210 1141
= 1142 1
+ 51 55
+ 51 1141
= 1145 741
spec 56 1 510
refl 1144
law 1148
subst 1146 55 1 1147 1149
+ 1 1141
= 1142 1151
refl 1140
law 1153
subst 1152 210 51 1036 1154
subst 1143 1144 741 1150 1155
= 1131 1140
* 51 8
+ 1141 55
= 1158 1159
all 1160
spec 74 51 510
spec 1161 51 1162
spec 1157 1 1163
subst 1139 1140 741 1156 1164
refl 1136
law 1166
subst 1138 1131 741 1165 1167
+ 1 1133
= 1134 1169
refl 1132
law 1171
subst 1170 210 51 1036 1172
subst 1135 1136 742 1168 1173
spec 1157 741 1163
subst 1130 1132 742 1174 1175
= 1085 55
refl 235
law 1178
subst 1177 161 742 810 1179
subst 1127 1128 742 1176 1180
refl 236
law 1182
subst 1126 235 742 1181 1183
subst 1117 1118 1113 1125 1184
subst 1117 1113 742 1115 1185
refl 237
law 1187
subst 1116 236 742 1186 1188
subst 1112 1113 742 1115 1189
subst 1111 237 742 1190 1188
+ 138 1
= 1192 742
spec 763 51 764
spec 1193 1 1194
= 1109 13
= 1083 1
s 51
= 1 138
= 138 1
s 131
= 1201 160
refl 1201
law 1203
subst 1202 131 51 558 1204
addS 51 0
law 1206
subst 1200 1201 1198 1205 1207
refl 138
law 1209
subst 1199 138 1198 1208 1210
= 1083 160
= 1082 533
= 1081 1
= 1081 951
refl 238
law 1216
subst 1215 162 0 814 1217
subst 1214 944 128 950 1218
subst 1214 128 0 537 1219
refl 239
law 1221
subst 1213 238 0 1220 1222
subst 1100 129 51 532 1223
refl 1105
law 1225
subst 1212 239 51 1224 1226
subst 1197 1198 138 1211 1227
refl 1106
law 1229
subst 1196 1105 138 1228 1230
subst 1110 1192 742 1195 1231
subst 1110 742 237 1191 1232
mp 1107 1108 1233
intro 1234
mp 1091 1104 1235
subst 1111 237 239 510 1188
mp 1080 1236 1237
intro 1238
mp 240 1239 510
intro 1240
dne 1241
intro 1242
mp 247 510 1243
+ 195 704
+ 1245 0
s 1246
+ 1247 1
+ 123 1085
+ 1249 51
= 1248 1250
imp 1251 84
all 1252
imp 1253 84
+ 195 715
+ 1255 0
s 1256
+ 1257 1
= 1258 5
imp 1259 84
all 1260
imp 1261 84
= 1246 1
imp 1263 84
imp 1262 1264
spec 120 249 510
spec 1265 251 1266
s 249
+ 1198 1
+ 1268 1269
= 1270 251
spec 1252 1269 510
+ 1198 5
+ 1247 1273
= 1274 1
+ 51 742
= 1 1250
= 1250 1
+ 742 51
+ 1119 51
= 1280 1
+ 51 747
+ 51 749
= 1283 741
refl 1282
law 1285
subst 1284 747 742 767 1286
+ 51 760
= 1121 1288
spec 763 741 764
spec 1289 51 1290
subst 1281 1282 1276 1287 1291
= 1250 533
= 1249 1
+ 0 742
spec 3 742 510
+ 0 235
+ 0 1085
= 1298 2
refl 1297
law 1300
subst 1299 235 742 1181 1301
+ 1 1085
= 1249 1303
refl 250
law 1305
subst 1304 123 0 541 1306
subst 1294 1297 1295 1302 1307
subst 1294 1295 742 1296 1308
refl 251
law 1310
subst 1293 250 742 1309 1311
subst 1278 1279 1276 1292 1312
subst 1277 251 1276 1313 1311
+ 51 1269
+ 51 1273
= 1316 741
= 1273 1
= 1273 13
refl 1269
law 1320
subst 1319 1198 138 1211 1321
subst 1318 1192 742 1195 1322
refl 1315
law 1324
subst 1317 1269 742 1323 1325
+ 1 1273
= 1274 1327
= 1247 160
= 1246 559
= 1245 1
= 1245 886
refl 248
law 1333
subst 1332 195 0 947 1334
subst 1331 880 128 885 1335
subst 1331 128 0 537 1336
refl 249
law 1338
subst 1330 248 0 1337 1339
subst 1263 128 0 537 1340
refl 1268
law 1342
subst 1329 249 0 1341 1343
refl 1270
law 1345
subst 1328 1268 51 1344 1346
subst 1275 1315 1276 1326 1347
subst 1275 1276 251 1314 1348
mp 1271 1272 1349
intro 1350
mp 1254 1267 1351
mp 252 1352 510
intro 1353
dne 1354
intro 1355
mp 259 510 1356
s 260
+ 1358 1
= 1359 261
imp 1360 84
all 1361
imp 1362 84
= 1359 5
imp 1364 84
all 1365
imp 1366 84
= 260 1
imp 1368 84
imp 1367 1369
spec 120 260 510
spec 1370 261 1371
+ 1358 0
= 1373 261
spec 1361 0 510
= 1373 1
= 1 261
= 261 1
= 261 533
refl 261
law 1380
subst 1379 196 0 972 1381
subst 1378 129 51 532 1382
subst 1377 261 51 1383 1381
= 1373 559
= 1358 160
= 260 559
refl 260
law 1388
subst 1387 198 0 957 1389
subst 1368 128 0 537 1390
refl 1358
law 1392
subst 1386 260 0 1391 1393
refl 1373
law 1395
subst 1385 1358 51 1394 1396
subst 1376 131 51 558 1397
subst 1376 51 261 1384 1398
mp 1374 1375 1399
intro 1400
mp 1363 1372 1401
mp 262 1402 510
intro 1403
dne 1404
intro 1405
mp 269 510 1406
s 270
+ 1408 1
= 1409 271
imp 1410 84
all 1411
imp 1412 84
= 1409 5
imp 1414 84
all 1415
imp 1416 84
= 270 1
imp 1418 84
imp 1417 1419
spec 120 270 510
spec 1420 271 1421
+ 1408 51
= 1423 271
spec 1411 51 510
= 1423 1
= 1 271
= 271 533
= 211 1
+ 51 123
= 1430 741
refl 1430
law 1432
subst 1431 123 0 541 1433
= 211 545
refl 211
law 1436
subst 1435 210 51 1036 1437
subst 1429 1430 131 1434 1438
subst 1429 131 51 558 1439
refl 271
law 1441
subst 1428 211 51 1440 1442
subst 1427 271 138 1443 1442
= 1423 533
= 1408 160
= 270 559
= 213 1
= 213 951
refl 213
law 1450
subst 1449 122 0 607 1451
subst 1448 944 128 950 1452
subst 1448 128 0 537 1453
refl 270
law 1455
subst 1447 213 0 1454 1456
subst 1418 128 0 537 1457
refl 1408
law 1459
subst 1446 270 0 1458 1460
refl 1423
law 1462
subst 1445 1408 51 1461 1463
subst 1426 138 271 1444 1464
mp 1424 1425 1465
intro 1466
mp 1413 1422 1467
mp 272 1468 510
intro 1469
dne 1470
intro 1471
mp 279 510 1472
= 129 1
= 1 131
refl 131
law 1476
subst 1475 131 51 558 1477
subst 1474 51 131 1478 532
mp 154 510 1479
mp 154 1480 1479
intro 1481
intro 1482
intro 1483
mp 289 510 1484
+ 1081 0
s 1486
+ 1487 1
+ 1086 51
= 1488 1489
imp 1490 84
all 1491
imp 1492 84
+ 1092 0
s 1494
+ 1495 1
= 1496 5
imp 1497 84
all 1498
imp 1499 84
= 1486 1
imp 1501 84
imp 1500 1502
spec 120 290 510
spec 1503 291 1504
s 290
+ 1506 1269
= 1507 291
spec 1491 1269 510
+ 1487 1273
= 1510 1
= 1 1489
= 1489 1
= 1489 533
refl 291
law 1515
subst 1514 236 742 1186 1516
subst 1513 1279 1276 1292 1517
subst 1512 291 1276 1518 1516
= 1510 1327
= 1487 160
= 1486 559
refl 290
law 1523
subst 1522 238 0 1220 1524
subst 1501 128 0 537 1525
refl 1506
law 1527
subst 1521 290 0 1526 1528
refl 1507
law 1530
subst 1520 1506 51 1529 1531
subst 1511 1315 1276 1326 1532
subst 1511 1276 291 1519 1533
mp 1508 1509 1534
intro 1535
mp 1493 1505 1536
mp 292 1537 510
intro 1538
dne 1539
intro 1540
mp 299 510 1541
= 301 300
+ 1245 51
s 1544
+ 1545 1
+ 1249 0
= 1546 1547
imp 1548 84
all 1549
imp 1550 84
+ 1255 51
s 1552
+ 1553 1
= 1554 5
imp 1555 84
all 1556
imp 1557 84
= 1544 1
imp 1559 84
imp 1558 1560
spec 120 301 510
spec 1561 300 1562
s 301
+ 1564 1
= 1565 300
spec 1549 1 510
+ 1545 5
= 1568 1
= 1 1547
= 1547 1
= 1547 559
refl 300
law 1573
subst 1572 250 742 1309 1574
subst 1571 1113 742 1115 1575
subst 1570 300 742 1576 1574
= 1568 13
= 1545 1
= 1545 160
= 1544 533
refl 301
law 1582
subst 1581 248 0 1337 1583
subst 1559 129 51 532 1584
refl 1564
law 1586
subst 1580 301 51 1585 1587
subst 1579 1198 138 1211 1588
refl 1565
law 1590
subst 1578 1564 138 1589 1591
subst 1569 1192 742 1195 1592
subst 1569 742 300 1577 1593
mp 1566 1567 1594
intro 1595
mp 1551 1563 1596
subst 1570 300 301 510 1574
mp 1543 1597 1598
intro 1599
mp 302 1600 510
intro 1601
dne 1602
intro 1603
mp 309 510 1604
* 714 0
+ 1606 123
+ 1607 0
s 1608
+ 1609 1
+ 123 1606
+ 1611 51
= 1610 1612
imp 1613 84
all 1614
imp 1615 84
s 91
s 1617
* 1618 0
+ 1619 123
+ 1620 0
s 1621
+ 1622 1
= 1623 5
imp 1624 84
all 1625
imp 1626 84
= 1608 1
imp 1628 84
imp 1627 1629
spec 120 313 510
spec 1630 315 1631
s 313
+ 1633 0
= 1634 315
spec 1614 0 510
+ 1609 0
= 1637 1
= 1 1612
= 1612 1
= 1612 533
= 1611 1
+ 0 311
+ 0 1606
= 1644 2
= 1606 1
* 1119 0
mul0 1119
law 1648
* 1 0
= 1606 1650
= 714 1
+ 51 17
+ 1653 51
= 1654 1
+ 17 51
+ 51 1656
= 1657 741
= 25 42
spec 15 5 510
spec 1659 51 1660
refl 753
law 1662
subst 1658 752 748 1661 1663
+ 1653 1
+ 51 25
= 1665 1666
spec 763 5 764
spec 1667 51 1668
subst 1655 753 1119 1664 1669
s 748
= 1 1654
+ 1653 0
s 1673
= 1674 160
add0 748
law 1676
refl 773
law 1678
subst 1675 772 748 1677 1679
addS 748 0
law 1681
subst 1655 773 1671 1680 1682
refl 749
law 1684
subst 1672 749 1671 1683 1685
= 714 160
= 112 1
= 1 1656
= 1656 1
+ 17 0
s 1691
= 1692 160
add0 5
law 1694
refl 792
law 1696
subst 1693 791 5 1695 1697
addS 5 0
law 1699
subst 1690 792 6 1698 1700
refl 752
law 1702
subst 1689 752 6 1701 1703
subst 1688 752 748 1661 1704
refl 310
law 1706
subst 1687 6 748 1705 1707
subst 1652 1671 749 1686 1708
subst 1652 749 1119 1670 1709
refl 311
law 1711
subst 1651 310 1119 1710 1712
subst 1646 1647 0 1649 1713
refl 1643
law 1715
subst 1645 311 0 1714 1716
+ 1 1606
= 1611 1718
refl 314
law 1720
subst 1719 123 0 541 1721
subst 1642 1643 128 1717 1722
subst 1642 128 0 537 1723
refl 315
law 1725
subst 1641 314 0 1724 1726
subst 1640 129 51 532 1727
subst 1639 315 51 1728 1726
= 1637 559
= 1609 160
= 1608 559
= 1607 1
= 1607 545
refl 312
law 1735
subst 1734 311 0 1714 1736
subst 1733 538 128 544 1737
subst 1733 128 0 537 1738
refl 313
law 1740
subst 1732 312 0 1739 1741
subst 1628 128 0 537 1742
refl 1633
law 1744
subst 1731 313 0 1743 1745
refl 1634
law 1747
subst 1730 1633 51 1746 1748
subst 1638 131 51 558 1749
subst 1638 51 315 1729 1750
mp 1635 1636 1751
intro 1752
mp 1616 1632 1753
mp 316 1754 510
intro 1755
dne 1756
intro 1757
mp 327 510 1758
= 332 330
+ 122 1606
+ 1761 51
s 1762
+ 1763 1
* 714 51
+ 1765 123
+ 1766 0
= 1764 1767
imp 1768 84
all 1769
imp 1770 84
+ 122 1619
+ 1772 51
s 1773
+ 1774 1
= 1775 5
imp 1776 84
all 1777
imp 1778 84
= 1762 1
imp 1780 84
imp 1779 1781
spec 120 332 510
spec 1782 330 1783
s 332
+ 1785 5
= 1786 330
spec 1769 5 510
+ 1763 17
= 1789 1
= 1 1767
= 1767 1
+ 1119 0
add0 1119
law 1794
= 1767 559
= 1766 1
+ 51 1653
+ 1798 123
+ 1798 1
= 1799 1800
refl 1120
law 1802
subst 1801 123 0 541 1803
= 1766 545
= 1765 1
* 1119 51
* 1798 51
= 1808 1
* 748 51
+ 210 1810
* 1653 51
+ 210 1812
= 1813 1
+ 51 1810
+ 51 1812
= 1816 741
= 1812 1
* 5 51
+ 210 1819
* 17 51
+ 210 1821
= 1822 1
+ 51 1819
+ 51 1821
= 1825 741
spec 53 5 510
refl 1824
law 1828
subst 1826 1819 5 1827 1829
+ 1 1821
= 1822 1831
refl 1820
law 1833
subst 1832 210 51 1036 1834
subst 1823 1824 748 1830 1835
* 1653 1
+ 55 70
= 1837 1838
* 748 1
+ 55 59
= 1840 1841
all 1842
spec 80 51 510
spec 1843 5 1844
spec 1839 51 1845
subst 1818 1820 748 1836 1846
refl 1815
law 1848
subst 1817 1810 748 1847 1849
+ 1 1812
= 1813 1851
refl 1811
law 1853
subst 1852 210 51 1036 1854
subst 1814 1815 1119 1850 1855
* 1798 1
+ 55 1837
= 1857 1858
spec 1843 748 1844
spec 1859 51 1860
subst 1809 1811 1119 1856 1861
= 1765 52
refl 328
law 1864
subst 1863 310 1119 1710 1865
subst 1806 1807 1119 1862 1866
refl 329
law 1868
subst 1805 328 1119 1867 1869
subst 1797 1120 1793 1804 1870
subst 1797 1793 1119 1795 1871
refl 330
law 1873
subst 1796 329 1119 1872 1874
subst 1792 1793 1119 1795 1875
subst 1791 330 1119 1876 1874
+ 138 5
spec 1193 5 1194
= 1789 42
= 1763 1
= 1763 160
= 1762 533
= 1761 1
= 1761 1718
refl 331
law 1886
subst 1885 122 0 607 1887
subst 1884 1643 128 1717 1888
subst 1884 128 0 537 1889
refl 332
law 1891
subst 1883 331 0 1890 1892
subst 1780 129 51 532 1893
refl 1785
law 1895
subst 1882 332 51 1894 1896
subst 1881 1198 138 1211 1897
refl 1786
law 1899
subst 1880 1785 138 1898 1900
subst 1790 1878 1119 1879 1901
subst 1790 1119 330 1877 1902
mp 1787 1788 1903
intro 1904
mp 1771 1784 1905
subst 1791 330 332 510 1874
mp 1760 1906 1907
intro 1908
mp 333 1909 510
intro 1910
dne 1911
intro 1912
mp 340 510 1913
+ 1606 122
+ 1915 0
s 1916
+ 1917 1
+ 123 1765
+ 1919 51
= 1918 1920
imp 1921 84
all 1922
imp 1923 84
+ 1619 122
+ 1925 0
s 1926
+ 1927 1
= 1928 5
imp 1929 84
all 1930
imp 1931 84
= 1916 1
imp 1933 84
imp 1932 1934
spec 120 342 510
spec 1935 344 1936
s 342
+ 1938 1273
= 1939 344
spec 1922 1273 510
+ 1198 17
+ 1917 1942
= 1943 1
+ 51 1119
= 1 1920
= 1920 1
+ 1798 51
= 1948 1
+ 51 1654
= 1950 741
refl 1283
law 1952
subst 1951 749 1119 1670 1953
+ 51 1665
= 1800 1955
spec 763 748 764
spec 1956 51 1957
subst 1949 1283 1945 1954 1958
= 1920 533
= 1919 1
+ 0 1119
spec 3 1119 510
+ 0 328
+ 0 1765
= 1965 2
refl 1964
law 1967
subst 1966 328 1119 1867 1968
+ 1 1765
= 1919 1970
refl 343
law 1972
subst 1971 123 0 541 1973
subst 1961 1964 1962 1969 1974
subst 1961 1962 1119 1963 1975
refl 344
law 1977
subst 1960 343 1119 1976 1978
subst 1947 1280 1945 1959 1979
subst 1946 344 1945 1980 1978
+ 51 1942
= 1982 741
= 1942 1
= 1942 42
refl 1273
law 1986
subst 1985 1198 138 1211 1987
subst 1984 1878 1119 1879 1988
refl 1316
law 1990
subst 1983 1273 1119 1989 1991
+ 1 1942
= 1943 1993
= 1917 160
= 1916 559
= 1915 1
= 1915 669
refl 341
law 1999
subst 1998 311 0 1714 2000
subst 1997 664 128 668 2001
subst 1997 128 0 537 2002
refl 342
law 2004
subst 1996 341 0 2003 2005
subst 1933 128 0 537 2006
refl 1938
law 2008
subst 1995 342 0 2007 2009
refl 1939
law 2011
subst 1994 1938 51 2010 2012
subst 1944 1316 1945 1992 2013
subst 1944 1945 344 1981 2014
mp 1940 1941 2015
intro 2016
mp 1924 1937 2017
mp 345 2018 510
intro 2019
dne 2020
intro 2021
mp 352 510 2022
= 357 355
+ 704 1606
+ 2025 51
s 2026
+ 2027 1
* 714 310
+ 2029 123
+ 2030 0
= 2028 2031
imp 2032 84
all 2033
imp 2034 84
+ 715 1619
+ 2036 51
s 2037
+ 2038 1
= 2039 5
imp 2040 84
all 2041
imp 2042 84
= 2026 1
imp 2044 84
imp 2043 2045
spec 120 357 510
spec 2046 355 2047
s 357
* 1198 5
+ 1198 2050
+ 2051 59
* 1198 1
+ 2052 2053
+ 2049 2054
= 2055 355
spec 2033 2054 510
* 1198 17
+ 1198 2058
+ 2059 69
+ 2060 2050
+ 2027 2061
= 2062 1
+ 5 5
+ 64 2064
+ 1 2065
+ 1 2066
+ 51 2067
+ 51 2068
+ 51 2069
+ 51 2070
= 1 2031
= 2031 1
+ 2071 0
add0 2071
law 2075
= 2031 559
= 2030 1
+ 2071 123
* 5 17
+ 17 17
+ 2080 2081
+ 5 2082
+ 5 2083
+ 51 2084
+ 51 2085
+ 51 2086
+ 51 2087
+ 2088 123
+ 2088 1
= 2089 2090
refl 2079
law 2092
subst 2091 123 0 541 2093
= 2030 545
= 2029 1
* 1119 742
* 1798 1119
= 2098 1
+ 51 2066
+ 51 2100
+ 742 2101
+ 51 2083
+ 51 2103
+ 1119 2104
= 2105 1
+ 741 2101
+ 51 2107
+ 748 2104
+ 51 2109
= 2110 741
= 2109 1
+ 1 2101
+ 51 2113
+ 5 2104
+ 51 2115
= 2116 741
= 2115 1
+ 1 2100
+ 51 2119
+ 5 2103
+ 51 2121
= 2122 741
+ 5 741
= 2124 761
spec 34 1 510
spec 33 51 2126
spec 2125 2066 2127
refl 2120
law 2129
subst 2123 2119 2068 2128 2130
spec 2125 2100 2127
subst 2118 2120 2069 2131 2132
refl 2114
law 2134
subst 2117 2113 2069 2133 2135
spec 762 2101 765
subst 2112 2114 2070 2136 2137
refl 2108
law 2139
subst 2111 2107 2070 2138 2140
spec 1289 2101 1290
subst 2106 2108 2071 2141 2142
* 748 742
+ 1128 2144
* 1653 1119
+ 1129 2146
= 2147 1
+ 742 2144
+ 1119 2146
= 2150 1121
= 2146 1
+ 742 2065
+ 1119 2082
= 2154 1
+ 741 2065
+ 51 2156
+ 748 2082
+ 51 2158
= 2159 741
spec 762 2065 765
refl 2157
law 2162
subst 2160 2156 2100 2161 2163
spec 1289 2065 1290
subst 2155 2157 2101 2164 2165
* 5 742
+ 1128 2167
* 17 1119
+ 1129 2169
= 2170 1
+ 742 2167
+ 1119 2169
= 2173 1121
= 2169 1
+ 64 5
+ 5 2176
+ 2080 1
+ 17 2178
+ 2080 25
= 2179 2180
+ 91 8
+ 5 92
= 2182 2183
all 2184
spec 34 5 510
spec 2185 64 2186
spec 2181 5 2187
* 5 741
+ 1819 2189
* 17 748
+ 1821 2191
= 2192 1
+ 5 2189
+ 17 2191
= 2195 25
= 2191 1
+ 5 64
spec 1659 64 1660
+ 1819 59
+ 1821 69
= 2201 1
+ 5 59
+ 17 69
= 2204 25
* 1 17
= 70 2206
spec 66 5 510
spec 2207 1 2208
refl 2203
law 2210
subst 2205 59 64 2209 2211
+ 1 69
= 2201 2213
refl 2200
law 2215
subst 2214 1819 5 1827 2216
subst 2202 2203 2198 2212 2217
* 17 741
+ 1821 70
= 2219 2220
* 91 8
* 91 5
* 91 1
+ 2223 2224
= 2222 2225
all 2226
spec 74 5 510
spec 2227 51 2228
spec 2221 1 2229
subst 2197 2200 2198 2218 2230
subst 2197 2198 2176 2199 2231
refl 2194
law 2233
subst 2196 2189 2176 2232 2234
+ 1 2191
= 2192 2236
refl 2190
law 2238
subst 2237 1819 5 1827 2239
subst 2193 2194 2177 2235 2240
spec 2221 741 2229
subst 2175 2190 2177 2241 2242
subst 2175 2177 2065 2188 2243
refl 2172
law 2245
subst 2174 2167 2065 2244 2246
+ 1 2169
= 2170 2248
refl 2168
law 2250
subst 2249 1128 742 1176 2251
subst 2171 2172 2153 2247 2252
spec 1839 742 1845
subst 2152 2168 2153 2253 2254
subst 2152 2153 2101 2166 2255
refl 2149
law 2257
subst 2151 2144 2101 2256 2258
+ 1 2146
= 2147 2260
refl 2145
law 2262
subst 2261 1128 742 1176 2263
subst 2148 2149 2102 2259 2264
spec 1859 742 1860
subst 2099 2145 2102 2265 2266
subst 2099 2102 2071 2143 2267
* 1119 161
* 1798 310
= 2270 1857
refl 2269
law 2272
subst 2271 161 742 810 2273
* 1 310
= 2029 2275
refl 353
law 2277
subst 2276 310 1119 1710 2278
subst 2096 2269 2097 2274 2279
subst 2096 2097 2071 2268 2280
refl 354
law 2282
subst 2095 353 2071 2281 2283
subst 2078 2079 2074 2094 2284
subst 2078 2074 2071 2076 2285
refl 355
law 2287
subst 2077 354 2071 2286 2288
subst 2073 2074 2071 2076 2289
subst 2072 355 2071 2290 2288
+ 138 2069
spec 1193 2069 1194
+ 138 2054
+ 138 2061
= 2295 1192
= 2061 1
+ 51 2065
+ 51 2298
+ 1 1
+ 2299 2300
+ 51 2082
+ 51 2302
+ 2303 2064
= 2304 1
+ 2298 2300
+ 51 2306
+ 2302 2064
+ 51 2308
= 2309 741
= 2308 1
+ 2065 2300
+ 51 2312
+ 2082 2064
+ 51 2314
= 2315 741
= 2314 1
+ 1 2064
+ 1 2318
+ 64 2319
+ 5 2081
+ 5 2321
+ 2080 2322
= 2323 1
+ 64 2318
+ 1 2325
+ 2080 2321
+ 5 2327
= 2328 8
+ 2080 8
+ 5 2178
= 2330 2331
* 17 91
+ 2333 8
+ 2333 1
+ 5 2335
= 2334 2336
all 2337
spec 34 64 510
spec 2338 1 2339
spec 2332 2064 2340
refl 2326
law 2342
subst 2329 2325 2066 2341 2343
spec 2332 2318 2340
subst 2324 2326 2067 2344 2345
+ 2064 2300
+ 64 2347
+ 2081 2064
+ 2080 2349
= 2350 2178
= 2349 1
+ 1 13
+ 5 2353
+ 5 17
+ 5 2355
+ 17 2356
= 2357 1
+ 5 13
+ 1 2359
+ 17 2355
+ 5 2361
= 2362 8
spec 2185 1 2186
spec 32 5 2364
refl 2360
law 2366
subst 2363 2359 2318 2365 2367
spec 32 13 2364
subst 2358 2360 2319 2368 2369
+ 5 2300
+ 5 2371
+ 17 2064
+ 17 2373
= 2374 25
= 2373 1
+ 1 8
+ 5 18
= 2378 8
spec 1659 1 1660
refl 2377
law 2381
subst 2379 8 13 2380 2382
spec 32 1 2364
subst 2376 2377 2353 2383 2384
refl 2372
law 2386
subst 2375 2371 2353 2385 2387
+ 2081 1
+ 17 25
= 2389 2390
+ 91 5
+ 2392 1
= 2393 2182
all 2394
spec 23 5 510
spec 2395 5 2396
spec 2391 2300 2397
subst 2352 2372 2354 2388 2398
subst 2352 2354 2319 2370 2399
refl 2348
law 2401
subst 2351 2347 2319 2400 2402
+ 2082 1
+ 2080 2389
= 2404 2405
+ 2333 5
+ 2407 1
= 2408 2334
all 2409
spec 23 64 510
spec 2410 2064 2411
spec 2406 2300 2412
subst 2317 2348 2320 2403 2413
subst 2317 2320 2067 2346 2414
refl 2313
law 2416
subst 2316 2312 2067 2415 2417
+ 2302 1
+ 51 2404
= 2419 2420
spec 763 2065 764
spec 2421 2300 2422
subst 2311 2313 2068 2418 2423
refl 2307
law 2425
subst 2310 2306 2068 2424 2426
+ 2303 1
+ 51 2419
= 2428 2429
spec 763 2298 764
spec 2430 2300 2431
subst 2305 2307 2069 2427 2432
+ 2299 2053
+ 2303 2050
= 2435 2428
= 2050 1
* 138 1
* 138 5
= 2439 1
+ 55 55
+ 1141 1141
= 2442 1
+ 1 55
+ 5 1141
= 2445 8
refl 2444
law 2447
subst 2446 55 1 1147 2448
= 2442 1151
refl 2441
law 2451
subst 2450 55 1 1147 2452
subst 2443 2444 2300 2449 2453
= 2438 2441
spec 1843 51 1844
spec 2455 1 2456
subst 2440 2441 2300 2454 2457
= 2050 64
refl 2053
law 2460
subst 2459 1198 138 1211 2461
subst 2437 2438 2300 2458 2462
refl 2434
law 2464
subst 2436 2053 2300 2463 2465
+ 1 2050
= 2061 2467
= 2060 1
+ 51 2064
+ 51 2470
+ 2471 64
+ 51 2081
+ 51 2473
+ 2474 2080
= 2475 1
+ 2470 64
+ 51 2477
+ 2473 2080
+ 51 2479
= 2480 741
= 2479 1
+ 2064 64
+ 51 2483
+ 2081 2080
+ 51 2485
= 2486 741
= 2485 1
+ 5 2198
+ 17 2080
+ 17 2490
= 2491 25
refl 2489
law 2493
subst 2492 2198 2176 2199 2494
spec 2391 64 2397
subst 2488 2489 2177 2495 2496
subst 2488 2177 2065 2188 2497
refl 2484
law 2499
subst 2487 2483 2065 2498 2500
+ 2473 1
+ 51 2389
= 2502 2503
spec 763 2064 764
spec 2504 64 2505
subst 2482 2484 2298 2501 2506
refl 2478
law 2508
subst 2481 2477 2298 2507 2509
+ 2474 1
+ 51 2502
= 2511 2512
spec 763 2470 764
spec 2513 64 2514
subst 2476 2478 2299 2510 2515
+ 2471 59
+ 2474 69
= 2518 2511
refl 2517
law 2520
subst 2519 59 64 2209 2521
= 2060 2213
= 2059 1
+ 138 2064
spec 1193 2064 1194
+ 138 2050
+ 138 2058
= 2528 1192
= 2058 1
* 138 17
= 2531 1
* 51 17
+ 2533 2533
= 2534 1
+ 17 2533
= 2536 25
spec 56 5 510
refl 2445
law 2539
subst 2537 1141 5 2538 2540
+ 1 2533
= 2534 2542
refl 2442
law 2544
subst 2543 1141 5 2538 2545
subst 2535 2445 2064 2541 2546
spec 2455 5 2456
subst 2532 2442 2064 2547 2548
= 2058 2206
refl 2050
law 2551
subst 2550 1198 138 1211 2552
subst 2530 2439 2064 2549 2553
refl 2527
law 2555
subst 2529 2050 2064 2554 2556
+ 1 2058
= 2059 2558
refl 2051
law 2560
subst 2559 1198 138 1211 2561
subst 2524 2527 2525 2557 2562
subst 2524 2525 2471 2526 2563
refl 2052
law 2565
subst 2523 2051 2471 2564 2566
subst 2469 2517 2472 2522 2567
subst 2469 2472 2299 2516 2568
refl 2054
law 2570
subst 2468 2052 2299 2569 2571
subst 2297 2434 2301 2466 2572
subst 2297 2301 2069 2433 2573
refl 2294
law 2575
subst 2296 2054 2069 2574 2576
+ 1 2061
= 2062 2578
= 2027 1
= 2027 160
= 2026 533
= 2025 1
= 2025 1718
refl 356
law 2585
subst 2584 162 0 814 2586
subst 2583 1643 128 1717 2587
subst 2583 128 0 537 2588
refl 357
law 2590
subst 2582 356 0 2589 2591
subst 2044 129 51 532 2592
refl 2049
law 2594
subst 2581 357 51 2593 2595
subst 2580 1198 138 1211 2596
refl 2055
law 2598
subst 2579 2049 138 2597 2599
subst 2063 2294 2292 2577 2600
subst 2063 2292 2071 2293 2601
subst 2063 2071 355 2291 2602
mp 2056 2057 2603
intro 2604
mp 2035 2048 2605
subst 2072 355 357 510 2288
mp 2024 2606 2607
intro 2608
mp 358 2609 510
intro 2610
dne 2611
intro 2612
mp 365 510 2613
+ 1606 704
+ 2615 0
s 2616
+ 2617 1
+ 123 2029
+ 2619 51
= 2618 2620
imp 2621 84
all 2622
imp 2623 84
+ 1619 715
+ 2625 0
s 2626
+ 2627 1
= 2628 5
imp 2629 84
all 2630
imp 2631 84
= 2616 1
imp 2633 84
imp 2632 2634
spec 120 367 510
spec 2635 369 2636
s 367
s 1198
s 2639
+ 2640 2050
+ 2641 59
+ 2642 2053
+ 2638 2643
= 2644 369
spec 2622 2643 510
+ 2640 2058
+ 2647 69
+ 2648 2050
+ 2617 2649
= 2650 1
+ 51 2071
= 1 2620
= 2620 1
+ 2071 51
+ 2088 51
= 2656 1
+ 2070 51
+ 51 2658
+ 2087 51
+ 51 2660
= 2661 741
= 2660 1
+ 2069 51
+ 51 2664
+ 2086 51
+ 51 2666
= 2667 741
= 2666 1
+ 2068 51
+ 51 2670
+ 2085 51
+ 51 2672
= 2673 741
= 2672 1
+ 2067 51
+ 51 2676
+ 2084 51
+ 51 2678
= 2679 741
= 2678 1
+ 2066 51
+ 1 2682
+ 2083 51
+ 5 2684
= 2685 8
= 2684 1
+ 1 2298
spec 2125 2065 2127
+ 2065 51
+ 1 2690
+ 2082 51
+ 5 2692
= 2693 8
= 2692 1
+ 64 2470
+ 2080 741
+ 51 2178
= 2697 2698
spec 2338 51 2339
spec 2699 2064 2700
+ 2064 51
+ 64 2702
+ 2081 51
+ 2080 2704
= 2705 2178
= 2704 1
+ 5 748
+ 17 741
= 2709 1666
spec 2185 51 2186
spec 2710 5 2711
+ 5 752
+ 17 1656
= 2714 25
refl 2713
law 2716
subst 2715 752 748 1661 2717
spec 2391 51 2397
subst 2707 2713 2708 2718 2719
subst 2707 2708 2470 2712 2720
refl 2703
law 2722
subst 2706 2702 2470 2721 2723
spec 2406 51 2412
subst 2695 2703 2696 2724 2725
subst 2695 2696 2298 2701 2726
refl 2691
law 2728
subst 2694 2690 2298 2727 2729
+ 2083 1
+ 5 2404
= 2731 2732
spec 23 1 510
spec 22 2065 2734
spec 2733 51 2735
subst 2687 2691 2688 2730 2736
subst 2687 2688 2100 2689 2737
refl 2683
law 2739
subst 2686 2682 2100 2738 2740
+ 2084 1
+ 5 2731
= 2742 2743
spec 22 2066 2734
spec 2744 51 2745
subst 2681 2683 2119 2741 2746
subst 2681 2119 2068 2128 2747
refl 2677
law 2749
subst 2680 2676 2068 2748 2750
+ 2085 1
+ 51 2742
= 2752 2753
spec 763 2067 764
spec 2754 51 2755
subst 2675 2677 2069 2751 2756
refl 2671
law 2758
subst 2674 2670 2069 2757 2759
+ 2086 1
+ 51 2752
= 2761 2762
spec 763 2068 764
spec 2763 51 2764
subst 2669 2671 2070 2760 2765
refl 2665
law 2767
subst 2668 2664 2070 2766 2768
+ 2087 1
+ 51 2761
= 2770 2771
spec 763 2069 764
spec 2772 51 2773
subst 2663 2665 2071 2769 2774
refl 2659
law 2776
subst 2662 2658 2071 2775 2777
+ 51 2770
= 2090 2779
spec 763 2070 764
spec 2780 51 2781
subst 2657 2659 2652 2778 2782
= 2620 533
= 2619 1
+ 0 2071
spec 3 2071 510
+ 0 353
+ 0 2029
= 2789 2
refl 2788
law 2791
subst 2790 353 2071 2281 2792
+ 1 2029
= 2619 2794
refl 368
law 2796
subst 2795 123 0 541 2797
subst 2785 2788 2786 2793 2798
subst 2785 2786 2071 2787 2799
refl 369
law 2801
subst 2784 368 2071 2800 2802
subst 2654 2655 2652 2783 2803
subst 2653 369 2652 2804 2802
+ 51 2643
+ 51 2649
= 2807 741
= 2649 1
+ 51 2299
+ 51 2810
+ 2811 2300
+ 51 2303
+ 51 2813
+ 2814 2064
= 2815 1
+ 2810 2300
+ 51 2817
+ 2813 2064
+ 51 2819
= 2820 741
= 2819 1
+ 51 2301
+ 51 2304
= 2824 741
refl 2823
law 2826
subst 2825 2301 2069 2433 2827
+ 2813 1
+ 51 2428
= 2829 2830
spec 763 2299 764
spec 2831 2300 2832
subst 2822 2823 2070 2828 2833
refl 2818
law 2835
subst 2821 2817 2070 2834 2836
+ 2814 1
+ 51 2829
= 2838 2839
spec 763 2810 764
spec 2840 2300 2841
subst 2816 2818 2071 2837 2842
+ 2811 2053
+ 2814 2050
= 2845 2838
refl 2844
law 2847
subst 2846 2053 2300 2463 2848
= 2649 2467
= 2648 1
+ 51 2471
+ 51 2852
+ 2853 64
+ 51 2474
+ 51 2855
+ 2856 2080
= 2857 1
+ 2852 64
+ 51 2859
+ 2855 2080
+ 51 2861
= 2862 741
= 2861 1
+ 51 2472
+ 51 2475
= 2866 741
refl 2865
law 2868
subst 2867 2472 2299 2516 2869
+ 2855 1
+ 51 2511
= 2871 2872
spec 763 2471 764
spec 2873 64 2874
subst 2864 2865 2810 2870 2875
refl 2860
law 2877
subst 2863 2859 2810 2876 2878
+ 2856 1
+ 51 2871
= 2880 2881
spec 763 2852 764
spec 2882 64 2883
subst 2858 2860 2811 2879 2884
+ 2853 59
+ 2856 69
= 2887 2880
refl 2886
law 2889
subst 2888 59 64 2209 2890
= 2648 2213
= 2647 1
+ 51 138
+ 51 2894
+ 2895 2064
+ 2895 2081
= 2897 1
+ 2894 2064
+ 51 2899
+ 2894 2081
+ 51 2901
= 2902 741
= 2901 1
+ 51 2525
+ 138 2081
+ 51 2906
= 2907 741
refl 2905
law 2909
subst 2908 2525 2471 2526 2910
+ 2894 1
+ 51 1192
= 2912 2913
spec 763 138 764
spec 2914 2064 2915
subst 2904 2905 2852 2911 2916
refl 2900
law 2918
subst 2903 2899 2852 2917 2919
+ 2895 1
+ 51 2912
= 2921 2922
spec 763 2894 764
spec 2923 2064 2924
subst 2898 2900 2853 2920 2925
+ 2895 2050
+ 2895 2058
= 2928 2921
refl 2927
law 2930
subst 2929 2050 2064 2554 2931
= 2647 2558
= 2640 1
+ 2894 51
= 2935 1
+ 138 51
+ 51 2937
= 2938 741
spec 1193 51 1194
refl 2938
law 2941
subst 2939 2937 2894 2940 2942
spec 2914 51 2915
subst 2936 2938 2895 2943 2944
s 2894
= 1 2935
+ 2894 0
s 2948
= 2949 160
add0 2894
law 2951
refl 2949
law 2953
subst 2950 2948 2894 2952 2954
addS 2894 0
law 2956
subst 2936 2949 2946 2955 2957
refl 2935
law 2959
subst 2947 2935 2946 2958 2960
= 2640 160
= 2639 1
s 138
= 1 2937
= 2937 1
+ 138 0
s 2967
= 2968 160
add0 138
law 2970
refl 2968
law 2972
subst 2969 2967 138 2971 2973
addS 138 0
law 2975
subst 2966 2968 2964 2974 2976
refl 2937
law 2978
subst 2965 2937 2964 2977 2979
= 2639 160
refl 2639
law 2982
subst 2981 1198 138 1211 2983
subst 2963 2964 2937 2980 2984
subst 2963 2937 2894 2940 2985
refl 2640
law 2987
subst 2962 2639 2894 2986 2988
subst 2934 2946 2935 2961 2989
subst 2934 2935 2895 2945 2990
refl 2641
law 2992
subst 2933 2640 2895 2991 2993
subst 2893 2927 2896 2932 2994
subst 2893 2896 2853 2926 2995
refl 2642
law 2997
subst 2892 2641 2853 2996 2998
subst 2851 2886 2854 2891 2999
subst 2851 2854 2811 2885 3000
refl 2643
law 3002
subst 2850 2642 2811 3001 3003
subst 2809 2844 2812 2849 3004
subst 2809 2812 2071 2843 3005
refl 2806
law 3007
subst 2808 2643 2071 3006 3008
+ 1 2649
= 2650 3010
= 2617 160
= 2616 559
= 2615 1
= 2615 886
refl 366
law 3016
subst 3015 311 0 1714 3017
subst 3014 880 128 885 3018
subst 3014 128 0 537 3019
refl 367
law 3021
subst 3013 366 0 3020 3022
subst 2633 128 0 537 3023
refl 2638
law 3025
subst 3012 367 0 3024 3026
refl 2644
law 3028
subst 3011 2638 51 3027 3029
subst 2651 2806 2652 3009 3030
subst 2651 2652 369 2805 3031
mp 2645 2646 3032
intro 3033
mp 2624 2637 3034
mp 370 3035 510
intro 3036
dne 3037
intro 3038
mp 377 510 3039
+ 1611 0
s 3041
+ 3042 1
+ 1607 51
= 3043 3044
imp 3045 84
all 3046
imp 3047 84
+ 123 1619
+ 3049 0
s 3050
+ 3051 1
= 3052 5
imp 3053 84
all 3054
imp 3055 84
= 3041 1
imp 3057 84
imp 3056 3058
spec 120 378 510
spec 3059 379 3060
s 378
+ 3062 0
= 3063 379
spec 3046 0 510
+ 3042 0
= 3066 1
= 1 3044
= 3044 1
= 3044 533
refl 379
law 3071
subst 3070 312 0 1739 3072
subst 3069 129 51 532 3073
subst 3068 379 51 3074 3072
= 3066 559
= 3042 160
= 3041 559
refl 378
law 3079
subst 3078 314 0 1724 3080
subst 3057 128 0 537 3081
refl 3062
law 3083
subst 3077 378 0 3082 3084
refl 3063
law 3086
subst 3076 3062 51 3085 3087
subst 3067 131 51 558 3088
subst 3067 51 379 3075 3089
mp 3064 3065 3090
intro 3091
mp 3048 3061 3092
mp 380 3093 510
intro 3094
dne 3095
intro 3096
mp 389 510 3097
+ 1761 0
s 3099
+ 3100 1
+ 1766 51
= 3101 3102
imp 3103 84
all 3104
imp 3105 84
+ 1772 0
s 3107
+ 3108 1
= 3109 5
imp 3110 84
all 3111
imp 3112 84
= 3099 1
imp 3114 84
imp 3113 3115
spec 120 390 510
spec 3116 391 3117
s 390
+ 3119 1273
= 3120 391
spec 3104 1273 510
+ 3100 1942
= 3123 1
= 1 3102
= 3102 1
= 3102 533
refl 391
law 3128
subst 3127 329 1119 1872 3129
subst 3126 1280 1945 1959 3130
subst 3125 391 1945 3131 3129
= 3123 1993
= 3100 160
= 3099 559
refl 390
law 3136
subst 3135 331 0 1890 3137
subst 3114 128 0 537 3138
refl 3119
law 3140
subst 3134 390 0 3139 3141
refl 3120
law 3143
subst 3133 3119 51 3142 3144
subst 3124 1316 1945 1992 3145
subst 3124 1945 391 3132 3146
mp 3121 3122 3147
intro 3148
mp 3106 3118 3149
mp 392 3150 510
intro 3151
dne 3152
intro 3153
mp 399 510 3154
= 401 400
+ 1915 51
s 3157
+ 3158 1
+ 1919 0
= 3159 3160
imp 3161 84
all 3162
imp 3163 84
+ 1925 51
s 3165
+ 3166 1
= 3167 5
imp 3168 84
all 3169
imp 3170 84
= 3157 1
imp 3172 84
imp 3171 3173
spec 120 401 510
spec 3174 400 3175
s 401
+ 3177 5
= 3178 400
spec 3162 5 510
+ 3158 17
= 3181 1
= 1 3160
= 3160 1
= 3160 559
refl 400
law 3186
subst 3185 343 1119 1976 3187
subst 3184 1793 1119 1795 3188
subst 3183 400 1119 3189 3187
= 3181 42
= 3158 1
= 3158 160
= 3157 533
refl 401
law 3195
subst 3194 341 0 2003 3196
subst 3172 129 51 532 3197
refl 3177
law 3199
subst 3193 401 51 3198 3200
subst 3192 1198 138 1211 3201
refl 3178
law 3203
subst 3191 3177 138 3202 3204
subst 3182 1878 1119 1879 3205
subst 3182 1119 400 3190 3206
mp 3179 3180 3207
intro 3208
mp 3164 3176 3209
subst 3183 400 401 510 3187
mp 3156 3210 3211
intro 3212
mp 402 3213 510
intro 3214
dne 3215
intro 3216
mp 409 510 3217
+ 2025 0
s 3219
+ 3220 1
+ 2030 51
= 3221 3222
imp 3223 84
all 3224
imp 3225 84
+ 2036 0
s 3227
+ 3228 1
= 3229 5
imp 3230 84
all 3231
imp 3232 84
= 3219 1
imp 3234 84
imp 3233 3235
spec 120 410 510
spec 3236 411 3237
s 410
+ 3239 2643
= 3240 411
spec 3224 2643 510
+ 3220 2649
= 3243 1
= 1 3222
= 3222 1
= 3222 533
refl 411
law 3248
subst 3247 354 2071 2286 3249
subst 3246 2655 2652 2783 3250
subst 3245 411 2652 3251 3249
= 3243 3010
= 3220 160
= 3219 559
refl 410
law 3256
subst 3255 356 0 2589 3257
subst 3234 128 0 537 3258
refl 3239
law 3260
subst 3254 410 0 3259 3261
refl 3240
law 3263
subst 3253 3239 51 3262 3264
subst 3244 2806 2652 3009 3265
subst 3244 2652 411 3252 3266
mp 3241 3242 3267
intro 3268
mp 3226 3238 3269
mp 412 3270 510
intro 3271
dne 3272
intro 3273
mp 419 510 3274
= 421 420
+ 2615 51
s 3277
+ 3278 1
+ 2619 0
= 3279 3280
imp 3281 84
all 3282
imp 3283 84
+ 2625 51
s 3285
+ 3286 1
= 3287 5
imp 3288 84
all 3289
imp 3290 84
= 3277 1
imp 3292 84
imp 3291 3293
spec 120 421 510
spec 3294 420 3295
s 421
+ 3297 2054
= 3298 420
spec 3282 2054 510
+ 3278 2061
= 3301 1
= 1 3280
= 3280 1
= 3280 559
refl 420
law 3306
subst 3305 368 2071 2800 3307
subst 3304 2074 2071 2076 3308
subst 3303 420 2071 3309 3307
= 3301 2578
= 3278 1
= 3278 160
= 3277 533
refl 421
law 3315
subst 3314 366 0 3020 3316
subst 3292 129 51 532 3317
refl 3297
law 3319
subst 3313 421 51 3318 3320
subst 3312 1198 138 1211 3321
refl 3298
law 3323
subst 3311 3297 138 3322 3324
subst 3302 2294 2292 2577 3325
subst 3302 2292 2071 2293 3326
subst 3302 2071 420 3310 3327
mp 3299 3300 3328
intro 3329
mp 3284 3296 3330
subst 3303 420 421 510 3307
mp 3276 3331 3332
intro 3333
mp 422 3334 510
intro 3335
dne 3336
intro 3337
mp 429 3275 3338
intro 3339
mp 432 3218 3340
intro 3341
mp 435 3155 3342
intro 3343
mp 438 3098 3344
intro 3345
mp 441 3040 3346
intro 3347
mp 444 2614 3348
intro 3349
mp 447 2023 3350
intro 3351
mp 450 1914 3352
intro 3353
mp 453 1759 3354
intro 3355
mp 456 1605 3356
intro 3357
mp 459 1542 3358
intro 3359
mp 462 1485 3360
intro 3361
mp 465 1473 3362
intro 3363
mp 468 1407 3364
intro 3365
mp 471 1357 3366
intro 3367
mp 474 1244 3368
intro 3369
mp 477 1079 3370
intro 3371
mp 480 1011 3372
intro 3373
mp 483 992 3374
intro 3375
mp 486 920 3376
intro 3377
mp 489 847 3378
intro 3379
mp 492 703 3380
intro 3381
mp 495 640 3382
intro 3383
mp 498 582 3384
intro 3385
gen 3386
gen 3387
intro 3388
= 113 17
imp 3390 84
all 3391
imp 3392 84
spec 110 5 510
= 8 17
imp 3395 84
all 3396
imp 3397 84
+ 1617 1
= 3399 17
imp 3400 84
all 3401
imp 3402 84
= 3399 5
imp 3404 84
all 3405
imp 3406 84
imp 87 3407
imp 3403 3408
v n4
s 3410
+ 3411 1
= 3412 17
imp 3413 84
all 3414
imp 3415 84
= 3412 5
imp 3417 84
all 3418
imp 3419 84
imp 87 3420
imp 3416 3421
all 3422
spec 104 6 510
spec 3423 1 3424
spec 3409 5 3425
mp 117 3426 510
= 1 5
spec 89 1 510
spec 88 5 3429
= 1 17
refl 5
law 3432
subst 3431 5 1 510 3433
mp 3428 3430 3434
mp 3398 3427 3435
mp 3393 3394 3436
intro 3437
intro 3438
gen 3439
gen 3440
mp 121 3389 3441
intro 3442
= 160 0
nz 1
law 3445
+ 5 160
= 3447 791
+ 1 6
= 3449 559
= 6 0
imp 3450 3451
+ 1 112
= 3453 13
= 112 5
imp 3454 3455
all 3456
spec 46 160 510
spec 3457 0 3458
spec 3452 5 3459
+ 17 6
= 3461 1
+ 112 5
= 3463 1
= 1 1691
refl 791
law 3466
subst 3465 791 5 1695 3467
subst 3464 5 791 3468 510
+ 51 13
= 1 3463
+ 1653 5
= 3472 1
+ 51 18
= 3474 741
refl 761
law 3476
subst 3475 8 13 2380 3477
spec 1667 1 1668
subst 3473 761 3470 3478 3479
= 3463 13
refl 7
law 3482
subst 3481 6 748 1705 3483
subst 3464 760 3470 3480 3484
subst 3471 7 3470 3485 3483
+ 17 748
= 3487 1
spec 2710 1 2711
subst 3488 761 3470 3478 3489
= 3461 25
refl 3447
law 3492
subst 3491 160 741 805 3493
subst 3462 2124 3470 3490 3494
subst 3462 3470 7 3486 3495
subst 3462 7 791 3469 3496
mp 3448 3460 3497
mp 3444 3446 3498
mp 84 510 3499
intro 3500
gen 3501
mp 108 510 3502
intro 3503
dne 3504
intro 3505
gen 3506
mp 111 3443 3507
intro 3508
+ 3410 1
= 3510 17
imp 3511 84
all 3512
imp 3513 84
v n5
+ 3515 1
= 3516 91
imp 3517 84
all 3518
imp 3519 84
+ 3410 8
= 3521 17
spec 3518 8 510
+ 3515 18
= 3524 1
= 1 91
+ 3410 5
= 1 3527
refl 92
law 3529
subst 3528 92 17 510 3530
refl 17
law 3532
subst 3526 17 92 3531 3533
= 3524 13
= 1 3410
+ 3515 17
= 1 3537
refl 3527
law 3539
subst 3538 3527 91 510 3540
refl 91
law 3542
subst 3536 91 3527 3541 3543
+ 5 3410
+ 1 3545
+ 3527 1
+ 3537 5
= 1 3548
= 3548 1
+ 3545 1
+ 17 3515
+ 3552 5
= 3553 1
+ 1 3410
+ 5 3555
spec 32 3410 2364
+ 5 3510
+ 3515 5
+ 17 3559
= 3560 25
+ 1 3515
= 3516 3562
spec 15 3410 510
spec 3563 1 3564
refl 3558
law 3566
subst 3561 3510 3555 3565 3567
+ 3552 1
+ 17 3516
= 3569 3570
spec 2395 3410 2396
spec 3571 1 3572
subst 3554 3558 3556 3568 3573
subst 3554 3556 3546 3557 3574
= 3548 13
spec 3563 5 3564
refl 3547
law 3578
subst 3576 3527 3545 3577 3579
subst 3550 3551 3546 3575 3580
subst 3549 3547 3546 3581 3579
+ 3410 13
+ 3515 2355
= 3584 1
+ 1 3527
+ 5 3537
= 3587 8
refl 3586
law 3589
subst 3588 3527 3545 3577 3590
+ 3515 8
+ 5 3516
= 3592 3593
v n6
+ 3595 8
+ 3595 1
+ 5 3597
= 3596 3598
all 3599
spec 34 3410 510
spec 3600 1 3601
spec 3594 5 3602
subst 3585 3586 3546 3591 3603
= 3524 3516
refl 3521
law 3606
subst 3605 8 13 2380 3607
subst 3525 3583 3546 3604 3608
subst 3525 3546 3547 3582 3609
subst 3535 3527 91 3544 3610
subst 3525 92 17 3534 3611
mp 3522 3523 3612
intro 3613
mp 3520 510 3614
intro 3615
gen 3616
mp 95 510 3617
intro 3618
dne 3619
mp 3514 510 3620
intro 3621
gen 3622
mp 95 510 3623
intro 3624
dne 3625
intro 3626
intro 3627
gen 3628
gen 3629
gen 3630
mp 105 3509 3631
intro 3632
= 791 1
spec 85 0 510
= 1691 1
subst 3636 5 1 510 1695
mp 3634 3635 3637
intro 3638
intro 3639
gen 3640
gen 3641
mp 90 3633 3642
intro 3643
+ 91 17
* 3645 5
= 3646 1
* 1 18
* 5 3645
= 3649 1
+ 2206 64
* 5 91
+ 3652 2080
= 3653 1
+ 70 64
+ 2223 2080
+ 2223 1
= 3656 3657
spec 66 1 510
spec 65 5 3659
refl 3655
law 3661
subst 3658 64 59 3660 3662
+ 1 2080
= 3653 3664
spec 65 17 3659
refl 3651
law 3667
subst 3665 2206 70 3666 3668
subst 3654 3655 77 3663 3669
* 5 92
+ 3652 59
= 3671 3672
spec 74 1 510
spec 73 17 3674
spec 3673 5 3675
subst 3650 3651 77 3670 3676
* 3645 1
* 1 3645
= 3678 3679
spec 66 18 510
spec 3680 1 3681
subst 3647 3648 77 3677 3682
gen 3683
gen 3684
gen 3685
mp 81 3644 3686
intro 3687
* 17 3447
* 17 160
+ 69 3690
= 3689 3691
imp 72 3692
all 3693
* 5 559
* 5 0
+ 59 3696
= 3695 3697
ind 72
* 17 791
= 3700 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3704 3705
* 17 0
= 1 3707
mul0 5
law 3709
refl 3696
law 3711
subst 3708 3696 0 3710 3712
refl 3703
law 3714
subst 3706 0 3696 3713 3715
= 1 3704
add0 59
law 3718
subst 3717 3703 59 3719 3715
subst 3702 3703 3697 3716 3720
= 3700 70
refl 3695
law 3723
subst 3722 559 1 795 3724
subst 3701 59 3697 3721 3725
mp 3698 3699 3726
* 91 3461
= 3728 1
* 17 9
s 18
* 91 3731
= 3732 1
+ 68 17
* 91 18
+ 3735 91
= 3736 1
+ 71 17
* 91 17
+ 3739 2223
+ 3740 91
= 3741 1
+ 70 17
+ 69 3743
+ 2223 91
+ 3739 3745
+ 3739 1
= 3746 3747
* 91 6
= 1 3749
mulS 17 1
law 3751
refl 3690
law 3753
subst 3750 3690 3743 3752 3754
refl 3744
law 3756
subst 3748 3743 3690 3755 3757
+ 3740 1
+ 3739 3657
= 3759 3760
* 3410 91
+ 3762 5
+ 3763 1
+ 3762 8
= 3764 3765
all 3766
spec 23 69 510
spec 3767 70 3768
spec 3761 17 3769
subst 3742 3744 3691 3758 3770
+ 1 91
= 3736 3772
refl 3734
law 3774
subst 3773 68 71 510 3775
subst 3737 3738 3691 3771 3776
mulS 17 8
law 3778
subst 3733 3734 3691 3777 3779
= 3728 2224
addS 5 1
law 3782
refl 3689
law 3784
subst 3781 3447 9 3783 3785
subst 3729 3730 3691 3780 3786
intro 3787
gen 3788
mp 3694 3727 3789
gen 3790
gen 3791
mp 75 3688 3792
intro 3793
* 5 160
* 160 5
= 3795 3796
imp 65 3797
all 3798
= 1650 48
ind 65
= 3696 1
* 0 5
= 1 3803
spec 49 1 510
refl 48
law 3806
subst 3804 48 0 3805 3807
mul0 1
law 3809
subst 3802 0 48 3808 3810
mp 3800 3801 3811
* 17 6
= 3813 1
+ 59 5
+ 69 17
= 3816 1
* 6 17
= 1 3818
spec 62 1 510
spec 61 5 3820
refl 3796
law 3822
subst 3819 3796 2176 3821 3823
= 3816 42
refl 3815
law 3826
subst 3825 59 64 510 3827
subst 3817 2176 3796 3824 3828
mulS 5 1
law 3830
subst 3814 3815 3796 3829 3831
intro 3832
gen 3833
mp 3799 3812 3834
gen 3835
mp 67 3794 3836
intro 3837
* 6 160
+ 3795 160
= 3839 3840
imp 61 3841
all 3842
* 160 0
+ 1650 0
= 3844 3845
ind 61
* 6 0
= 3848 1
= 0 1
+ 3696 0
= 1 3851
add0 1650
law 3853
refl 3845
law 3855
subst 3852 3845 1650 3854 3856
= 1 3696
refl 1650
law 3859
subst 3858 1650 0 3810 3860
subst 3850 1650 3845 3857 3861
mul0 160
law 3863
subst 3849 0 3845 3862 3864
mp 3846 3847 3865
* 112 6
= 3867 1
+ 58 6
* 112 5
+ 3870 112
= 3871 1
+ 60 6
+ 69 5
+ 3874 112
= 3875 1
+ 60 5
s 3877
+ 3874 17
s 3879
= 3880 1
+ 3815 1
s 3882
+ 3816 5
s 3884
= 3885 1
+ 3815 160
+ 3816 6
= 3888 3449
= 1 3813
refl 3795
law 3891
subst 3890 3795 3815 3831 3892
refl 3887
law 3894
subst 3889 3815 3795 3893 3895
= 1 3888
addS 3815 1
law 3898
subst 3897 3887 3883 3899 3895
subst 3886 3887 3840 3896 3900
= 3880 160
+ 3874 1
+ 3705 5
= 3903 3904
+ 3739 5
+ 3906 1
+ 3747 5
= 3907 3908
all 3909
spec 29 59 510
spec 3910 1 3911
spec 3905 5 3912
refl 3878
law 3914
subst 3902 3877 3882 3913 3915
subst 3881 3883 3840 3901 3916
addS 60 5
law 3918
subst 3876 3878 3840 3917 3919
= 3871 3453
refl 3869
law 3922
subst 3921 58 60 510 3923
subst 3872 3873 3840 3920 3924
mulS 6 1
law 3926
subst 3868 3869 3840 3925 3927
intro 3928
gen 3929
mp 3843 3866 3930
gen 3931
mp 63 3838 3932
intro 3933
* 51 160
= 3935 160
imp 56 3936
all 3937
= 195 0
ind 56
mp 3939 3940 947
* 51 6
= 3942 1
+ 55 51
+ 1141 51
= 3945 1
+ 55 0
s 3947
+ 1141 0
s 3949
= 3950 1
s 55
s 1141
= 3953 160
refl 3952
law 3955
subst 3954 55 1 510 3956
= 3950 160
add0 55
law 3959
refl 3948
law 3961
subst 3958 3947 55 3960 3962
subst 3951 3952 160 3957 3963
addS 55 0
law 3965
subst 3946 3948 160 3964 3966
mulS 51 1
law 3968
subst 3943 3944 160 3967 3969
intro 3970
gen 3971
mp 3938 3941 3972
mp 57 3934 3973
intro 3974
= 1819 1
+ 1650 1
+ 3696 5
= 3978 1
spec 3 1 510
= 3978 13
refl 3977
law 3982
subst 3981 1650 0 3810 3983
subst 3979 2 1 3980 3984
mulS 1 0
law 3986
subst 3976 3977 1 3985 3987
gen 3988
mp 54 3975 3989
intro 3990
* 0 160
= 3992 0
imp 49 3993
all 3994
= 123 0
ind 49
mp 3996 3997 541
* 0 6
= 3999 1
+ 48 0
+ 3803 0
= 4002 1
add0 48
law 4004
subst 4003 48 0 510 4005
mulS 0 1
law 4007
subst 4000 4001 0 4006 4008
intro 4009
gen 4010
mp 3995 3998 4011
mp 50 3991 4012
intro 4013
= 92 25
= 91 17
imp 4015 4016
= 3510 8
= 3410 5
imp 4018 4019
all 4020
spec 40 17 510
spec 4021 5 4022
spec 4017 1 4023
= 2392 1
+ 5 91
= 4026 1
spec 14 5 755
subst 4027 13 8 4028 510
= 92 3772
spec 15 17 510
spec 4030 1 4031
subst 4025 42 8 4029 4032
mp 36 4024 4033
intro 4034
gen 4035
gen 4036
gen 4037
mp 47 4014 4038
intro 4039
+ 17 160
= 4041 3447
imp 4042 37
imp 38 4043
all 4044
= 791 559
imp 4046 82
ind 38
= 17 1
subst 3636 559 1 795 510
subst 4049 791 1 4050 3468
intro 4051
mp 4047 4048 4052
s 25
= 4054 9
inj 25 8
law 4056
s 2392
= 4058 1
+ 91 6
= 4060 1
subst 4061 3447 9 3783 510
= 1 4060
addS 17 1
law 4064
refl 4041
law 4066
subst 4063 4041 4054 4065 4067
subst 4059 4041 9 4062 4068
mp 4055 4057 4069
mp 36 510 4070
intro 4071
intro 4072
gen 4073
mp 4045 4053 4074
gen 4075
gen 4076
mp 41 4040 4077
intro 4078
+ 91 18
= 4080 1
+ 3645 5
= 4082 1
+ 2355 1
+ 17 91
+ 4085 1
+ 17 92
= 4086 4087
spec 2395 17 2396
spec 4088 1 4089
= 4082 13
spec 4030 5 4031
refl 19
law 4093
subst 4091 18 2355 4092 4094
subst 4083 4084 31 4090 4095
= 1 4082
+ 3645 1
+ 91 25
= 4098 4099
= 3547 3521
all 4101
spec 23 17 510
spec 4102 5 4103
spec 4100 1 4104
subst 4097 19 20 4105 4094
subst 4081 19 31 4096 4106
gen 4107
gen 4108
gen 4109
mp 35 4079 4110
intro 4111
+ 17 13
+ 2392 17
= 1 4114
spec 4102 1 4103
spec 2394 5 4116
refl 26
law 4118
subst 4115 26 4113 4117 4119
= 4080 92
refl 20
law 4122
subst 4121 8 13 2380 4123
subst 4081 4113 26 4120 4124
subst 4083 20 26 4125 4105
gen 4126
gen 4127
gen 4128
mp 30 4112 4129
intro 4130
+ 18 160
+ 17 3447
= 4132 4133
imp 21 4134
all 4135
+ 8 0
+ 5 559
= 4137 4138
ind 21
+ 18 0
= 4141 1
= 18 25
= 1 791
refl 559
law 4145
subst 4144 559 1 795 4146
refl 8
law 4148
subst 4143 1 559 4147 4149
add0 8
law 4151
subst 4142 8 4138 4150 4152
mp 4139 4140 4153
+ 3645 6
= 4155 1
s 19
s 4082
= 4158 1
s 20
s 4080
= 4161 1
+ 17 9
+ 91 3731
= 4164 92
= 1 3461
subst 4166 3447 9 3783 3493
refl 4163
law 4168
subst 4165 9 3447 4167 4169
= 1 4164
addS 17 8
law 4172
subst 4171 4163 4160 4173 4169
subst 4162 4163 4133 4170 4174
= 4158 160
refl 4157
law 4177
subst 4176 19 20 510 4178
subst 4159 4160 4133 4175 4179
addS 18 1
law 4181
subst 4156 4157 4133 4180 4182
intro 4183
gen 4184
mp 4136 4154 4185
gen 4186
gen 4187
mp 24 4131 4188
intro 4189
+ 160 5
= 3447 4191
imp 14 4192
all 4193
= 559 2
ind 14
+ 0 5
= 1 4197
refl 2
law 4199
subst 4198 2 1 3980 4200
subst 3634 1 2 4201 795
mp 4195 4196 4202
= 3731 1
s 13
+ 6 17
= 1 4206
spec 11 1 510
spec 10 5 4208
refl 4191
law 4210
subst 4207 4191 4205 4209 4211
= 3731 160
refl 9
law 4214
subst 4213 8 13 510 4215
subst 4204 4205 4191 4212 4216
subst 3462 9 4191 4217 3783
intro 4218
gen 4219
mp 4194 4203 4220
gen 4221
mp 16 4190 4222
intro 4223
+ 6 160
s 3447
= 4225 4226
imp 10 4227
all 4228
+ 160 0
= 4230 790
ind 10
+ 6 0
= 4233 1
= 6 160
refl 160
law 4236
subst 4235 1 559 4147 4237
add0 160
law 4239
subst 4234 160 790 4238 4240
mp 4231 4232 4241
+ 112 6
= 4243 1
s 7
s 3463
= 4246 1
s 9
s 3731
= 4249 160
refl 4248
law 4251
subst 4250 9 3447 4167 4252
= 4246 160
refl 4245
law 4255
subst 4254 7 9 510 4256
subst 4247 4248 4226 4253 4257
addS 6 1
law 4259
subst 4244 4245 4226 4258 4260
intro 4261
gen 4262
mp 4229 4242 4263
gen 4264
mp 12 4224 4265
intro 4266
+ 0 160
= 4268 160
imp 3 4269
all 4270
= 128 0
ind 3
mp 4272 4273 537
+ 0 6
= 4275 1
s 2
s 4197
= 4278 160
refl 4277
law 4280
subst 4279 2 1 510 4281
addS 0 1
law 4283
subst 4276 4277 160 4282 4284
intro 4285
gen 4286
mp 4271 4274 4287
mp 4 4267 4288"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → (((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ (((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))))))))))))))))))))))))))))) :=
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
