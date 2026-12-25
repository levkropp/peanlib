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
+ 0 2
s 3
v n0
+ 4 5
= 6 3
bot
imp 7 8
all 9
imp 10 8
+ 0 0
s 12
+ 13 5
= 14 12
imp 15 8
all 16
imp 17 8
imp 18 8
imp 18 19
imp 20 8
imp 21 8
imp 22 21
imp 11 23
imp 23 11
imp 25 8
imp 24 26
imp 27 8
s 0
* 0 29
+ 30 1
+ 0 31
s 32
+ 33 5
= 34 32
imp 35 8
all 36
imp 37 8
+ 0 29
= 14 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 18 44
imp 45 8
imp 46 8
+ 29 0
s 48
+ 49 5
= 50 12
imp 51 8
all 52
imp 53 8
imp 54 8
imp 18 55
imp 56 8
imp 47 57
imp 38 58
imp 58 38
imp 60 8
imp 59 61
imp 62 8
+ 1 30
+ 0 64
s 65
+ 66 5
= 67 65
imp 68 8
all 69
imp 70 8
s 39
+ 72 5
= 73 12
imp 74 8
all 75
imp 76 8
imp 77 8
imp 18 78
imp 79 8
imp 80 8
= 14 48
imp 82 8
all 83
imp 84 8
imp 85 8
imp 18 86
imp 87 8
imp 81 88
imp 71 89
imp 89 71
imp 91 8
imp 90 92
imp 93 8
v n1
s 95
s 96
* 0 97
+ 98 1
+ 0 99
s 100
+ 101 5
= 102 100
imp 103 8
all 104
imp 105 8
+ 0 97
= 14 107
imp 108 8
all 109
imp 110 8
imp 111 8
imp 18 112
imp 113 8
imp 114 8
+ 97 0
s 116
+ 117 5
= 118 12
imp 119 8
all 120
imp 121 8
imp 122 8
imp 18 123
imp 124 8
imp 115 125
imp 106 126
imp 126 106
imp 128 8
imp 127 129
imp 130 8
+ 1 98
+ 0 132
s 133
+ 134 5
= 135 133
imp 136 8
all 137
imp 138 8
s 107
+ 140 5
= 141 12
imp 142 8
all 143
imp 144 8
imp 145 8
imp 18 146
imp 147 8
imp 148 8
= 14 116
imp 150 8
all 151
imp 152 8
imp 153 8
imp 18 154
imp 155 8
imp 149 156
imp 139 157
imp 157 139
imp 159 8
imp 158 160
imp 161 8
* 29 0
+ 1 163
+ 0 164
s 165
+ 166 5
+ 163 1
+ 0 168
= 167 169
imp 170 8
all 171
imp 172 8
imp 43 19
imp 174 8
imp 175 8
imp 54 19
imp 177 8
imp 176 178
imp 173 179
imp 179 173
imp 181 8
imp 180 182
imp 183 8
+ 30 163
+ 0 185
s 186
+ 187 5
* 29 29
+ 189 1
+ 0 190
= 188 191
imp 192 8
all 193
imp 194 8
imp 43 44
imp 196 8
imp 197 8
imp 54 55
imp 199 8
imp 198 200
imp 195 201
imp 201 195
imp 203 8
imp 202 204
imp 205 8
+ 1 189
+ 0 207
s 208
+ 209 5
+ 163 30
+ 0 211
= 210 212
imp 213 8
all 214
imp 215 8
imp 43 78
imp 217 8
imp 218 8
imp 54 86
imp 220 8
imp 219 221
imp 216 222
imp 222 216
imp 224 8
imp 223 225
imp 226 8
+ 98 163
+ 0 228
s 229
+ 230 5
* 29 97
+ 232 1
+ 0 233
= 231 234
imp 235 8
all 236
imp 237 8
imp 43 112
imp 239 8
imp 240 8
imp 54 123
imp 242 8
imp 241 243
imp 238 244
imp 244 238
imp 246 8
imp 245 247
imp 248 8
+ 1 232
+ 0 250
s 251
+ 252 5
+ 163 98
+ 0 254
= 253 255
imp 256 8
all 257
imp 258 8
imp 43 146
imp 260 8
imp 261 8
imp 54 154
imp 263 8
imp 262 264
imp 259 265
imp 265 259
imp 267 8
imp 266 268
imp 269 8
s 169
+ 271 5
= 272 165
imp 273 8
all 274
imp 275 8
imp 77 19
imp 277 8
imp 278 8
imp 85 19
imp 280 8
imp 279 281
imp 276 282
imp 282 276
imp 284 8
imp 283 285
imp 286 8
s 191
+ 288 5
= 289 186
imp 290 8
all 291
imp 292 8
imp 77 44
imp 294 8
imp 295 8
imp 85 55
imp 297 8
imp 296 298
imp 293 299
imp 299 293
imp 301 8
imp 300 302
imp 303 8
s 212
+ 305 5
= 306 208
imp 307 8
all 308
imp 309 8
imp 77 78
imp 311 8
imp 312 8
imp 85 86
imp 314 8
imp 313 315
imp 310 316
imp 316 310
imp 318 8
imp 317 319
imp 320 8
s 234
+ 322 5
= 323 229
imp 324 8
all 325
imp 326 8
imp 77 112
imp 328 8
imp 329 8
imp 85 123
imp 331 8
imp 330 332
imp 327 333
imp 333 327
imp 335 8
imp 334 336
imp 337 8
s 255
+ 339 5
= 340 251
imp 341 8
all 342
imp 343 8
imp 77 146
imp 345 8
imp 346 8
imp 85 154
imp 348 8
imp 347 349
imp 344 350
imp 350 344
imp 352 8
imp 351 353
imp 354 8
v n2
s 356
s 357
* 358 0
+ 1 359
+ 0 360
s 361
+ 362 5
+ 359 1
+ 0 364
= 363 365
imp 366 8
all 367
imp 368 8
+ 0 358
= 14 370
imp 371 8
all 372
imp 373 8
imp 374 19
imp 375 8
imp 376 8
+ 358 0
s 378
+ 379 5
= 380 12
imp 381 8
all 382
imp 383 8
imp 384 19
imp 385 8
imp 377 386
imp 369 387
imp 387 369
imp 389 8
imp 388 390
imp 391 8
+ 30 359
+ 0 393
s 394
+ 395 5
* 358 29
+ 397 1
+ 0 398
= 396 399
imp 400 8
all 401
imp 402 8
imp 374 44
imp 404 8
imp 405 8
imp 384 55
imp 407 8
imp 406 408
imp 403 409
imp 409 403
imp 411 8
imp 410 412
imp 413 8
+ 1 397
+ 0 415
s 416
+ 417 5
+ 359 30
+ 0 419
= 418 420
imp 421 8
all 422
imp 423 8
imp 374 78
imp 425 8
imp 426 8
imp 384 86
imp 428 8
imp 427 429
imp 424 430
imp 430 424
imp 432 8
imp 431 433
imp 434 8
+ 98 359
+ 0 436
s 437
+ 438 5
* 358 97
+ 440 1
+ 0 441
= 439 442
imp 443 8
all 444
imp 445 8
imp 374 112
imp 447 8
imp 448 8
imp 384 123
imp 450 8
imp 449 451
imp 446 452
imp 452 446
imp 454 8
imp 453 455
imp 456 8
+ 1 440
+ 0 458
s 459
+ 460 5
+ 359 98
+ 0 462
= 461 463
imp 464 8
all 465
imp 466 8
imp 374 146
imp 468 8
imp 469 8
imp 384 154
imp 471 8
imp 470 472
imp 467 473
imp 473 467
imp 475 8
imp 474 476
imp 477 8
s 365
+ 479 5
= 480 361
imp 481 8
all 482
imp 483 8
s 370
+ 485 5
= 486 12
imp 487 8
all 488
imp 489 8
imp 490 19
imp 491 8
imp 492 8
= 14 378
imp 494 8
all 495
imp 496 8
imp 497 19
imp 498 8
imp 493 499
imp 484 500
imp 500 484
imp 502 8
imp 501 503
imp 504 8
s 399
+ 506 5
= 507 394
imp 508 8
all 509
imp 510 8
imp 490 44
imp 512 8
imp 513 8
imp 497 55
imp 515 8
imp 514 516
imp 511 517
imp 517 511
imp 519 8
imp 518 520
imp 521 8
s 420
+ 523 5
= 524 416
imp 525 8
all 526
imp 527 8
imp 490 78
imp 529 8
imp 530 8
imp 497 86
imp 532 8
imp 531 533
imp 528 534
imp 534 528
imp 536 8
imp 535 537
imp 538 8
s 442
+ 540 5
= 541 437
imp 542 8
all 543
imp 544 8
imp 490 112
imp 546 8
imp 547 8
imp 497 123
imp 549 8
imp 548 550
imp 545 551
imp 551 545
imp 553 8
imp 552 554
imp 555 8
s 463
+ 557 5
= 558 459
imp 559 8
all 560
imp 561 8
imp 490 146
imp 563 8
imp 564 8
imp 497 154
imp 566 8
imp 565 567
imp 562 568
imp 568 562
imp 570 8
imp 569 571
imp 572 8
imp 573 8
imp 556 574
imp 575 8
imp 576 8
imp 539 577
imp 578 8
imp 579 8
imp 522 580
imp 581 8
imp 582 8
imp 505 583
imp 584 8
imp 585 8
imp 478 586
imp 587 8
imp 588 8
imp 457 589
imp 590 8
imp 591 8
imp 435 592
imp 593 8
imp 594 8
imp 414 595
imp 596 8
imp 597 8
imp 392 598
imp 599 8
imp 600 8
imp 355 601
imp 602 8
imp 603 8
imp 338 604
imp 605 8
imp 606 8
imp 321 607
imp 608 8
imp 609 8
imp 304 610
imp 611 8
imp 612 8
imp 287 613
imp 614 8
imp 615 8
imp 270 616
imp 617 8
imp 618 8
imp 249 619
imp 620 8
imp 621 8
imp 227 622
imp 623 8
imp 624 8
imp 206 625
imp 626 8
imp 627 8
imp 184 628
imp 629 8
imp 630 8
imp 162 631
imp 632 8
imp 633 8
imp 131 634
imp 635 8
imp 636 8
imp 94 637
imp 638 8
imp 639 8
imp 63 640
imp 641 8
imp 642 8
imp 28 643
imp 644 8
all 645
all 646"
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
= 8 6
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
= 7 5
imp 111 83
all 112
imp 113 83
imp 114 83
all 115
s 17
+ 117 1
= 118 5
imp 119 83
all 120
imp 121 83
imp 88 83
imp 122 123
all 124
all 125
= 1 0
imp 127 83
s 1
= 5 129
imp 130 83
all 131
imp 132 83
imp 128 133
all 134
imp 123 122
imp 92 136
all 137
all 138
= 8 17
imp 140 83
all 141
imp 142 83
imp 143 88
imp 92 144
all 145
all 146
* 0 51
* 0 0
+ 148 149
+ 0 150
s 151
+ 152 1
= 153 151
imp 154 83
all 155
imp 156 83
+ 0 0
s 158
+ 159 1
= 160 158
imp 161 83
all 162
imp 163 83
+ 0 51
= 160 165
imp 166 83
all 167
imp 168 83
imp 169 83
imp 164 170
imp 171 83
imp 172 83
+ 51 0
s 174
+ 175 1
= 176 158
imp 177 83
all 178
imp 179 83
imp 180 83
imp 164 181
imp 182 83
imp 173 183
imp 157 184
imp 184 157
imp 186 83
imp 185 187
imp 188 83
+ 149 148
+ 0 190
s 191
+ 192 1
= 193 191
imp 194 83
all 195
imp 196 83
s 165
+ 198 1
= 199 158
imp 200 83
all 201
imp 202 83
imp 203 83
imp 164 204
imp 205 83
imp 206 83
= 160 174
imp 208 83
all 209
imp 210 83
imp 211 83
imp 164 212
imp 213 83
imp 207 214
imp 197 215
imp 215 197
imp 217 83
imp 216 218
imp 219 83
s 6
* 0 221
+ 222 149
+ 0 223
s 224
+ 225 1
= 226 224
imp 227 83
all 228
imp 229 83
+ 0 221
= 160 231
imp 232 83
all 233
imp 234 83
imp 235 83
imp 164 236
imp 237 83
imp 238 83
+ 221 0
s 240
+ 241 1
= 242 158
imp 243 83
all 244
imp 245 83
imp 246 83
imp 164 247
imp 248 83
imp 239 249
imp 230 250
imp 250 230
imp 252 83
imp 251 253
imp 254 83
+ 149 222
+ 0 256
s 257
+ 258 1
= 259 257
imp 260 83
all 261
imp 262 83
s 231
+ 264 1
= 265 158
imp 266 83
all 267
imp 268 83
imp 269 83
imp 164 270
imp 271 83
imp 272 83
= 160 240
imp 274 83
all 275
imp 276 83
imp 277 83
imp 164 278
imp 279 83
imp 273 280
imp 263 281
imp 281 263
imp 283 83
imp 282 284
imp 285 83
* 51 0
+ 149 287
+ 0 288
s 289
+ 290 1
+ 287 149
+ 0 292
= 291 293
imp 294 83
all 295
imp 296 83
imp 164 83
imp 169 298
imp 299 83
imp 300 83
imp 180 298
imp 302 83
imp 301 303
imp 297 304
imp 304 297
imp 306 83
imp 305 307
imp 308 83
+ 148 287
+ 0 310
s 311
+ 312 1
* 51 51
+ 314 149
+ 0 315
= 313 316
imp 317 83
all 318
imp 319 83
imp 169 170
imp 321 83
imp 322 83
imp 180 181
imp 324 83
imp 323 325
imp 320 326
imp 326 320
imp 328 83
imp 327 329
imp 330 83
+ 149 314
+ 0 332
s 333
+ 334 1
+ 287 148
+ 0 336
= 335 337
imp 338 83
all 339
imp 340 83
imp 169 204
imp 342 83
imp 343 83
imp 180 212
imp 345 83
imp 344 346
imp 341 347
imp 347 341
imp 349 83
imp 348 350
imp 351 83
+ 222 287
+ 0 353
s 354
+ 355 1
* 51 221
+ 357 149
+ 0 358
= 356 359
imp 360 83
all 361
imp 362 83
imp 169 236
imp 364 83
imp 365 83
imp 180 247
imp 367 83
imp 366 368
imp 363 369
imp 369 363
imp 371 83
imp 370 372
imp 373 83
+ 149 357
+ 0 375
s 376
+ 377 1
+ 287 222
+ 0 379
= 378 380
imp 381 83
all 382
imp 383 83
imp 169 270
imp 385 83
imp 386 83
imp 180 278
imp 388 83
imp 387 389
imp 384 390
imp 390 384
imp 392 83
imp 391 393
imp 394 83
s 293
+ 396 1
= 397 289
imp 398 83
all 399
imp 400 83
imp 203 298
imp 402 83
imp 403 83
imp 211 298
imp 405 83
imp 404 406
imp 401 407
imp 407 401
imp 409 83
imp 408 410
imp 411 83
s 316
+ 413 1
= 414 311
imp 415 83
all 416
imp 417 83
imp 203 170
imp 419 83
imp 420 83
imp 211 181
imp 422 83
imp 421 423
imp 418 424
imp 424 418
imp 426 83
imp 425 427
imp 428 83
s 337
+ 430 1
= 431 333
imp 432 83
all 433
imp 434 83
imp 203 204
imp 436 83
imp 437 83
imp 211 212
imp 439 83
imp 438 440
imp 435 441
imp 441 435
imp 443 83
imp 442 444
imp 445 83
s 359
+ 447 1
= 448 354
imp 449 83
all 450
imp 451 83
imp 203 236
imp 453 83
imp 454 83
imp 211 247
imp 456 83
imp 455 457
imp 452 458
imp 458 452
imp 460 83
imp 459 461
imp 462 83
s 380
+ 464 1
= 465 376
imp 466 83
all 467
imp 468 83
imp 203 270
imp 470 83
imp 471 83
imp 211 278
imp 473 83
imp 472 474
imp 469 475
imp 475 469
imp 477 83
imp 476 478
imp 479 83
s 117
* 481 0
+ 149 482
+ 0 483
s 484
+ 485 1
+ 482 149
+ 0 487
= 486 488
imp 489 83
all 490
imp 491 83
+ 0 481
= 160 493
imp 494 83
all 495
imp 496 83
imp 497 298
imp 498 83
imp 499 83
+ 481 0
s 501
+ 502 1
= 503 158
imp 504 83
all 505
imp 506 83
imp 507 298
imp 508 83
imp 500 509
imp 492 510
imp 510 492
imp 512 83
imp 511 513
imp 514 83
+ 148 482
+ 0 516
s 517
+ 518 1
* 481 51
+ 520 149
+ 0 521
= 519 522
imp 523 83
all 524
imp 525 83
imp 497 170
imp 527 83
imp 528 83
imp 507 181
imp 530 83
imp 529 531
imp 526 532
imp 532 526
imp 534 83
imp 533 535
imp 536 83
+ 149 520
+ 0 538
s 539
+ 540 1
+ 482 148
+ 0 542
= 541 543
imp 544 83
all 545
imp 546 83
imp 497 204
imp 548 83
imp 549 83
imp 507 212
imp 551 83
imp 550 552
imp 547 553
imp 553 547
imp 555 83
imp 554 556
imp 557 83
+ 222 482
+ 0 559
s 560
+ 561 1
* 481 221
+ 563 149
+ 0 564
= 562 565
imp 566 83
all 567
imp 568 83
imp 497 236
imp 570 83
imp 571 83
imp 507 247
imp 573 83
imp 572 574
imp 569 575
imp 575 569
imp 577 83
imp 576 578
imp 579 83
+ 149 563
+ 0 581
s 582
+ 583 1
+ 482 222
+ 0 585
= 584 586
imp 587 83
all 588
imp 589 83
imp 497 270
imp 591 83
imp 592 83
imp 507 278
imp 594 83
imp 593 595
imp 590 596
imp 596 590
imp 598 83
imp 597 599
imp 600 83
s 488
+ 602 1
= 603 484
imp 604 83
all 605
imp 606 83
s 493
+ 608 1
= 609 158
imp 610 83
all 611
imp 612 83
imp 613 298
imp 614 83
imp 615 83
= 160 501
imp 617 83
all 618
imp 619 83
imp 620 298
imp 621 83
imp 616 622
imp 607 623
imp 623 607
imp 625 83
imp 624 626
imp 627 83
s 522
+ 629 1
= 630 517
imp 631 83
all 632
imp 633 83
imp 613 170
imp 635 83
imp 636 83
imp 620 181
imp 638 83
imp 637 639
imp 634 640
imp 640 634
imp 642 83
imp 641 643
imp 644 83
s 543
+ 646 1
= 647 539
imp 648 83
all 649
imp 650 83
imp 613 204
imp 652 83
imp 653 83
imp 620 212
imp 655 83
imp 654 656
imp 651 657
imp 657 651
imp 659 83
imp 658 660
imp 661 83
s 565
+ 663 1
= 664 560
imp 665 83
all 666
imp 667 83
imp 613 236
imp 669 83
imp 670 83
imp 620 247
imp 672 83
imp 671 673
imp 668 674
imp 674 668
imp 676 83
imp 675 677
imp 678 83
s 586
+ 680 1
= 681 582
imp 682 83
all 683
imp 684 83
imp 613 270
imp 686 83
imp 687 83
imp 620 278
imp 689 83
imp 688 690
imp 685 691
imp 691 685
imp 693 83
imp 692 694
imp 695 83
imp 696 83
imp 679 697
imp 698 83
imp 699 83
imp 662 700
imp 701 83
imp 702 83
imp 645 703
imp 704 83
imp 705 83
imp 628 706
imp 707 83
imp 708 83
imp 601 709
imp 710 83
imp 711 83
imp 580 712
imp 713 83
imp 714 83
imp 558 715
imp 716 83
imp 717 83
imp 537 718
imp 719 83
imp 720 83
imp 515 721
imp 722 83
imp 723 83
imp 480 724
imp 725 83
imp 726 83
imp 463 727
imp 728 83
imp 729 83
imp 446 730
imp 731 83
imp 732 83
imp 429 733
imp 734 83
imp 735 83
imp 412 736
imp 737 83
imp 738 83
imp 395 739
imp 740 83
imp 741 83
imp 374 742
imp 743 83
imp 744 83
imp 352 745
imp 746 83
imp 747 83
imp 331 748
imp 749 83
imp 750 83
imp 309 751
imp 752 83
imp 753 83
imp 286 754
imp 755 83
imp 756 83
imp 255 757
imp 758 83
imp 759 83
imp 220 760
imp 761 83
imp 762 83
imp 189 763
imp 764 83
+ 149 149
+ 0 766
s 767
+ 768 1
= 769 767
imp 770 83
all 771
imp 772 83
imp 164 298
imp 774 83
imp 775 83
imp 776 775
imp 773 777
imp 777 773
imp 779 83
imp 778 780
imp 781 83
hyp
= 767 767
= 769 5
imp 785 83
all 786
imp 787 83
= 767 1
imp 789 83
imp 788 790
spec 125 767 783
spec 791 767 792
mp 773 793 783
+ 767 1
= 795 767
imp 796 83
all 797
imp 798 83
= 795 5
imp 800 83
all 801
imp 802 83
= 8 767
imp 804 83
all 805
imp 806 83
imp 807 789
imp 803 808
spec 146 767 783
spec 809 767 810
= 795 768
imp 812 83
all 813
imp 814 83
imp 788 803
imp 815 816
= 795 17
imp 818 83
all 819
imp 820 83
imp 92 803
imp 821 822
all 823
spec 109 767 783
spec 824 768 825
spec 817 767 826
spec 86 767 783
mp 815 827 828
mp 773 829 783
mp 799 811 830
+ 767 0
= 832 767
spec 797 0 783
= 832 1
= 1 767
add0 0
law 837
= 767 2
= 766 1
+ 0 149
= 841 2
mul0 0
law 843
refl 841
law 845
subst 842 149 0 844 846
+ 1 149
= 766 848
refl 766
law 850
subst 849 149 0 844 851
subst 840 841 158 847 852
subst 840 158 0 838 853
refl 767
law 855
subst 839 766 0 854 856
subst 789 158 0 838 857
subst 836 767 0 858 856
+ 1 0
= 832 860
refl 832
law 862
subst 861 767 0 858 863
subst 835 158 0 838 864
subst 835 0 767 859 865
mp 833 834 866
intro 867
mp 799 831 868
mp 784 794 869
intro 870
mp 773 871 783
intro 872
dne 873
intro 874
mp 778 783 875
= 158 158
= 160 5
imp 878 83
all 879
imp 880 83
= 158 1
imp 882 83
imp 881 883
spec 125 158 783
spec 884 158 885
mp 164 886 783
+ 158 1
= 888 158
imp 889 83
all 890
imp 891 83
= 888 5
imp 893 83
all 894
imp 895 83
= 8 158
imp 897 83
all 898
imp 899 83
imp 900 882
imp 896 901
spec 146 158 783
spec 902 158 903
= 888 159
imp 905 83
all 906
imp 907 83
imp 881 896
imp 908 909
= 888 17
imp 911 83
all 912
imp 913 83
imp 92 896
imp 914 915
all 916
spec 109 158 783
spec 917 159 918
spec 910 158 919
spec 86 158 783
mp 908 920 921
mp 164 922 783
mp 892 904 923
+ 158 0
= 925 158
spec 890 0 783
= 925 1
= 1 158
refl 158
law 930
subst 929 158 0 838 931
= 925 860
refl 925
law 934
subst 933 158 0 838 935
subst 928 158 0 838 936
subst 928 0 158 932 937
mp 926 927 938
intro 939
mp 892 924 940
mp 877 887 941
intro 942
mp 164 783 783
intro 944
intro 945
mp 774 783 946
intro 947
dne 948
mp 164 943 949
intro 950
mp 775 951 783
intro 952
dne 953
intro 954
mp 776 783 955
mp 775 951 956
intro 957
mp 777 958 783
intro 959
dne 960
intro 961
mp 779 876 962
intro 963
mp 782 783 964
= 151 151
= 153 5
imp 967 83
all 968
imp 969 83
= 151 1
imp 971 83
imp 970 972
spec 125 151 783
spec 973 151 974
mp 157 975 783
+ 151 1
= 977 151
imp 978 83
all 979
imp 980 83
= 977 5
imp 982 83
all 983
imp 984 83
= 8 151
imp 986 83
all 987
imp 988 83
imp 989 971
imp 985 990
spec 146 151 783
spec 991 151 992
= 977 152
imp 994 83
all 995
imp 996 83
imp 970 985
imp 997 998
= 977 17
imp 1000 83
all 1001
imp 1002 83
imp 92 985
imp 1003 1004
all 1005
spec 109 151 783
spec 1006 152 1007
spec 999 151 1008
spec 86 151 783
mp 997 1009 1010
mp 157 1011 783
mp 981 993 1012
+ 151 0
= 1014 151
spec 979 0 783
= 1014 1
= 1 151
= 151 2
= 150 1
= 150 848
spec 49 51 783
refl 150
law 1023
subst 1021 148 0 1022 1024
subst 1020 841 158 847 1025
subst 1020 158 0 838 1026
refl 151
law 1028
subst 1019 150 0 1027 1029
subst 971 158 0 838 1030
subst 1018 151 0 1031 1029
= 1014 860
refl 1014
law 1034
subst 1033 151 0 1031 1035
subst 1017 158 0 838 1036
subst 1017 0 151 1032 1037
mp 1015 1016 1038
intro 1039
mp 981 1013 1040
mp 966 976 1041
intro 1042
mp 157 1043 783
intro 1044
dne 1045
intro 1046
mp 185 783 1047
mp 182 783 946
intro 1049
dne 1050
mp 164 943 1051
intro 1052
mp 171 783 946
intro 1054
dne 1055
mp 164 943 1056
intro 1057
mp 172 1058 783
intro 1059
dne 1060
intro 1061
mp 173 783 1062
mp 183 1053 1063
intro 1064
mp 184 1065 783
intro 1066
dne 1067
intro 1068
mp 186 1048 1069
intro 1070
mp 189 783 1071
= 191 191
= 193 5
imp 1074 83
all 1075
imp 1076 83
= 191 1
imp 1078 83
imp 1077 1079
spec 125 191 783
spec 1080 191 1081
mp 197 1082 783
+ 191 1
= 1084 191
imp 1085 83
all 1086
imp 1087 83
= 1084 5
imp 1089 83
all 1090
imp 1091 83
= 8 191
imp 1093 83
all 1094
imp 1095 83
imp 1096 1078
imp 1092 1097
spec 146 191 783
spec 1098 191 1099
= 1084 192
imp 1101 83
all 1102
imp 1103 83
imp 1077 1092
imp 1104 1105
= 1084 17
imp 1107 83
all 1108
imp 1109 83
imp 92 1092
imp 1110 1111
all 1112
spec 109 191 783
spec 1113 192 1114
spec 1106 191 1115
spec 86 191 783
mp 1104 1116 1117
mp 197 1118 783
mp 1088 1100 1119
+ 191 0
= 1121 191
spec 1086 0 783
= 1121 1
= 1 191
= 191 2
= 190 1
+ 0 148
= 1128 2
refl 1128
law 1130
subst 1129 148 0 1022 1131
+ 1 148
= 190 1133
refl 190
law 1135
subst 1134 149 0 844 1136
subst 1127 1128 158 1132 1137
subst 1127 158 0 838 1138
refl 191
law 1140
subst 1126 190 0 1139 1141
subst 1078 158 0 838 1142
subst 1125 191 0 1143 1141
= 1121 860
refl 1121
law 1146
subst 1145 191 0 1143 1147
subst 1124 158 0 838 1148
subst 1124 0 191 1144 1149
mp 1122 1123 1150
intro 1151
mp 1088 1120 1152
mp 1073 1083 1153
intro 1154
mp 197 1155 783
intro 1156
dne 1157
intro 1158
mp 216 783 1159
mp 213 783 946
intro 1161
dne 1162
mp 164 943 1163
intro 1164
mp 205 783 946
intro 1166
dne 1167
mp 164 943 1168
intro 1169
mp 206 1170 783
intro 1171
dne 1172
intro 1173
mp 207 783 1174
mp 214 1165 1175
intro 1176
mp 215 1177 783
intro 1178
dne 1179
intro 1180
mp 217 1160 1181
intro 1182
mp 220 783 1183
s 129
* 0 1185
+ 1186 149
+ 0 1187
= 1188 1188
* 0 481
+ 1190 149
+ 0 1191
s 1192
+ 1193 1
= 1194 5
imp 1195 83
all 1196
imp 1197 83
= 224 1
imp 1199 83
imp 1198 1200
spec 125 1188 783
spec 1201 1188 1202
mp 230 1203 783
+ 224 1
= 1205 224
imp 1206 83
all 1207
imp 1208 83
+ 1192 1
= 1210 5
imp 1211 83
all 1212
imp 1213 83
= 8 1192
imp 1215 83
all 1216
imp 1217 83
imp 1218 1199
imp 1214 1219
spec 146 1188 783
spec 1220 1188 1221
= 1205 225
imp 1223 83
all 1224
imp 1225 83
= 1210 1193
imp 1227 83
all 1228
imp 1229 83
imp 1198 1214
imp 1230 1231
s 96
s 1233
* 0 1234
+ 1235 149
+ 0 1236
+ 1237 1
= 1238 17
imp 1239 83
all 1240
imp 1241 83
= 1238 5
imp 1243 83
all 1244
imp 1245 83
imp 92 1246
imp 1242 1247
all 1248
s 1188
spec 109 1188 783
spec 1249 1250 1251
spec 1232 1188 1252
spec 86 1188 783
mp 1226 1253 1254
mp 230 1255 783
mp 1209 1222 1256
+ 1188 0
= 1258 1188
spec 1207 0 783
+ 224 0
= 1261 1
= 1 224
= 224 2
= 223 1
= 223 848
= 222 1
+ 51 1
+ 51 1268
* 0 1269
spec 49 1269 783
= 222 48
= 221 1
+ 1268 51
+ 51 5
+ 1275 51
= 1276 1
+ 1 51
+ 51 1278
+ 5 51
+ 51 1280
= 1281 1268
spec 15 1 783
spec 14 51 1283
refl 1279
law 1285
subst 1282 1278 1268 1284 1286
+ 1275 1
+ 51 8
= 1288 1289
all 1290
spec 23 51 783
spec 1291 1 1292
spec 1290 51 1293
subst 1277 1279 1269 1287 1294
s 1268
= 1 1276
+ 1268 0
s 1298
+ 1275 0
s 1300
= 1301 129
add0 1268
law 1303
refl 1299
law 1305
subst 1302 1298 1268 1304 1306
addS 1268 0
law 1308
subst 1277 1299 1296 1307 1309
refl 1274
law 1311
subst 1297 1274 1296 1310 1312
= 221 129
= 6 1
= 1 1280
= 1280 1
s 860
+ 5 0
s 1319
= 1320 129
add0 1
law 1322
refl 1318
law 1324
subst 1321 860 1 1323 1325
addS 1 0
law 1327
subst 1317 1318 129 1326 1328
refl 1278
law 1330
subst 1316 1278 129 1329 1331
subst 1315 1278 1268 1284 1332
refl 1185
law 1334
subst 1314 129 1268 1333 1335
subst 1273 1296 1274 1313 1336
subst 1273 1274 1269 1295 1337
refl 1186
law 1339
subst 1272 1185 1269 1338 1340
subst 1267 1270 0 1271 1341
refl 1187
law 1343
subst 1266 1186 0 1342 1344
subst 1265 841 158 847 1345
subst 1265 158 0 838 1346
refl 1188
law 1348
subst 1264 1187 0 1347 1349
subst 1199 158 0 838 1350
subst 1263 1188 0 1351 1349
= 1261 860
refl 1258
law 1354
subst 1353 1188 0 1351 1355
subst 1262 158 0 838 1356
subst 1262 0 1188 1352 1357
mp 1259 1260 1358
intro 1359
mp 1209 1257 1360
mp 1189 1204 1361
intro 1362
mp 230 1363 783
intro 1364
dne 1365
intro 1366
mp 251 783 1367
mp 248 783 946
intro 1369
dne 1370
mp 164 943 1371
intro 1372
mp 237 783 946
intro 1374
dne 1375
mp 164 943 1376
intro 1377
mp 238 1378 783
intro 1379
dne 1380
intro 1381
mp 239 783 1382
mp 249 1373 1383
intro 1384
mp 250 1385 783
intro 1386
dne 1387
intro 1388
mp 252 1368 1389
intro 1390
mp 255 783 1391
+ 149 1186
+ 0 1393
= 1394 1394
+ 149 1190
+ 0 1396
s 1397
+ 1398 1
= 1399 5
imp 1400 83
all 1401
imp 1402 83
= 257 1
imp 1404 83
imp 1403 1405
spec 125 1394 783
spec 1406 1394 1407
mp 263 1408 783
+ 257 1
= 1410 257
imp 1411 83
all 1412
imp 1413 83
+ 1397 1
= 1415 5
imp 1416 83
all 1417
imp 1418 83
= 8 1397
imp 1420 83
all 1421
imp 1422 83
imp 1423 1404
imp 1419 1424
spec 146 1394 783
spec 1425 1394 1426
= 1410 258
imp 1428 83
all 1429
imp 1430 83
= 1415 1398
imp 1432 83
all 1433
imp 1434 83
imp 1403 1419
imp 1435 1436
+ 149 1235
+ 0 1438
+ 1439 1
= 1440 17
imp 1441 83
all 1442
imp 1443 83
= 1440 5
imp 1445 83
all 1446
imp 1447 83
imp 92 1448
imp 1444 1449
all 1450
s 1394
spec 109 1394 783
spec 1451 1452 1453
spec 1437 1394 1454
spec 86 1394 783
mp 1431 1455 1456
mp 263 1457 783
mp 1414 1427 1458
+ 1394 0
= 1460 1394
spec 1412 0 783
+ 257 0
= 1463 1
= 1 257
= 257 2
= 256 1
+ 0 1186
+ 0 222
= 1469 2
refl 1468
law 1471
subst 1470 1186 0 1342 1472
+ 1 222
= 256 1474
refl 1393
law 1476
subst 1475 149 0 844 1477
subst 1467 1468 158 1473 1478
subst 1467 158 0 838 1479
refl 1394
law 1481
subst 1466 1393 0 1480 1482
subst 1404 158 0 838 1483
subst 1465 1394 0 1484 1482
= 1463 860
refl 1460
law 1487
subst 1486 1394 0 1484 1488
subst 1464 158 0 838 1489
subst 1464 0 1394 1485 1490
mp 1461 1462 1491
intro 1492
mp 1414 1459 1493
mp 1395 1409 1494
intro 1495
mp 263 1496 783
intro 1497
dne 1498
intro 1499
mp 282 783 1500
mp 279 783 946
intro 1502
dne 1503
mp 164 943 1504
intro 1505
mp 271 783 946
intro 1507
dne 1508
mp 164 943 1509
intro 1510
mp 272 1511 783
intro 1512
dne 1513
intro 1514
mp 273 783 1515
mp 280 1506 1516
intro 1517
mp 281 1518 783
intro 1519
dne 1520
intro 1521
mp 283 1501 1522
intro 1523
mp 286 783 1524
= 289 293
= 291 5
imp 1527 83
all 1528
imp 1529 83
= 289 1
imp 1531 83
imp 1530 1532
spec 125 289 783
spec 1533 293 1534
mp 297 1535 783
+ 293 1
= 1537 289
imp 1538 83
all 1539
imp 1540 83
+ 289 1
= 1542 293
imp 1543 83
all 1544
imp 1545 83
= 1542 5
imp 1547 83
all 1548
imp 1549 83
= 8 289
imp 1551 83
all 1552
imp 1553 83
imp 1554 1531
imp 1550 1555
spec 146 289 783
spec 1556 293 1557
= 1542 290
imp 1559 83
all 1560
imp 1561 83
imp 1530 1550
imp 1562 1563
= 1542 17
imp 1565 83
all 1566
imp 1567 83
imp 92 1550
imp 1568 1569
all 1570
spec 109 289 783
spec 1571 290 1572
spec 1564 293 1573
spec 86 289 783
mp 1562 1574 1575
mp 297 1576 783
mp 1546 1558 1577
+ 293 0
= 1579 289
spec 1539 0 783
= 1579 1
= 1 289
= 289 2
= 288 1
+ 0 287
= 1586 2
mul0 51
law 1588
refl 1586
law 1590
subst 1587 287 0 1589 1591
+ 1 287
= 288 1593
refl 288
law 1595
subst 1594 149 0 844 1596
subst 1585 1586 158 1592 1597
subst 1585 158 0 838 1598
refl 289
law 1600
subst 1584 288 0 1599 1601
subst 1531 158 0 838 1602
subst 1583 289 0 1603 1601
= 1579 860
= 293 1
= 293 2
= 292 1
= 292 848
refl 292
law 1610
subst 1609 287 0 1589 1611
subst 1608 841 158 847 1612
subst 1608 158 0 838 1613
refl 293
law 1615
subst 1607 292 0 1614 1616
subst 1606 158 0 838 1617
refl 1579
law 1619
subst 1605 293 0 1618 1620
subst 1582 158 0 838 1621
subst 1582 0 289 1604 1622
mp 1580 1581 1623
intro 1624
mp 1541 1578 1625
mp 1526 1536 1626
intro 1627
mp 297 1628 783
intro 1629
dne 1630
intro 1631
mp 305 783 1632
= 174 158
= 176 5
imp 1635 83
all 1636
imp 1637 83
= 174 1
imp 1639 83
imp 1638 1640
spec 125 174 783
spec 1641 158 1642
mp 180 1643 783
= 888 174
imp 1645 83
all 1646
imp 1647 83
+ 174 1
= 1649 158
imp 1650 83
all 1651
imp 1652 83
= 1649 5
imp 1654 83
all 1655
imp 1656 83
= 8 174
imp 1658 83
all 1659
imp 1660 83
imp 1661 1639
imp 1657 1662
spec 146 174 783
spec 1663 158 1664
= 1649 175
imp 1666 83
all 1667
imp 1668 83
imp 1638 1657
imp 1669 1670
= 1649 17
imp 1672 83
all 1673
imp 1674 83
imp 92 1657
imp 1675 1676
all 1677
spec 109 174 783
spec 1678 175 1679
spec 1671 158 1680
spec 86 174 783
mp 1669 1681 1682
mp 180 1683 783
mp 1653 1665 1684
+ 158 51
= 1686 174
spec 1646 51 783
= 1686 1
= 1 174
add0 51
law 1691
refl 174
law 1693
subst 1690 174 51 1692 1694
spec 3 51 783
= 1686 1278
refl 1686
law 1698
subst 1697 158 0 838 1699
subst 1689 165 51 1696 1700
subst 1689 51 174 1695 1701
mp 1687 1688 1702
intro 1703
mp 1648 1685 1704
mp 1634 1644 1705
intro 1706
mp 180 783 783
intro 1708
intro 1709
mp 302 783 1710
intro 1711
dne 1712
mp 180 1707 1713
intro 1714
mp 299 783 946
intro 1716
dne 1717
mp 164 943 1718
intro 1719
mp 300 1720 783
intro 1721
dne 1722
intro 1723
mp 301 783 1724
mp 303 1715 1725
intro 1726
mp 304 1727 783
intro 1728
dne 1729
intro 1730
mp 306 1633 1731
intro 1732
mp 309 783 1733
intro 783
+ 159 0
= 1736 165
spec 167 0 783
= 1736 1
= 1 165
refl 165
law 1741
subst 1740 165 51 1696 1742
= 1736 860
= 159 129
refl 159
law 1746
subst 1745 158 0 838 1747
refl 1736
law 1749
subst 1744 159 51 1748 1750
subst 1739 174 51 1692 1751
subst 1739 51 165 1743 1752
mp 1737 1738 1753
intro 1754
mp 169 783 1755
mp 169 1756 1755
intro 1757
mp 322 783 1758
mp 83 1735 1759
intro 1760
mp 323 1761 783
intro 1762
dne 1763
intro 1764
intro 1765
mp 327 783 1766
+ 312 0
= 1768 316
spec 318 0 783
= 1768 1
= 1 316
= 316 1
= 316 2
= 315 1
+ 51 149
= 1776 1268
refl 1776
law 1778
subst 1777 149 0 844 1779
= 315 848
spec 56 51 783
refl 315
law 1783
subst 1781 314 51 1782 1784
subst 1775 1776 174 1780 1785
subst 1775 174 51 1692 1786
refl 316
law 1788
subst 1774 315 51 1787 1789
subst 1773 165 51 1696 1790
subst 1772 316 51 1791 1789
= 1768 860
= 312 129
= 311 1
= 311 2
= 310 1
= 310 1593
refl 310
law 1799
subst 1798 148 0 1022 1800
subst 1797 1586 158 1592 1801
subst 1797 158 0 838 1802
refl 311
law 1804
subst 1796 310 0 1803 1805
subst 1795 158 0 838 1806
refl 312
law 1808
subst 1794 311 0 1807 1809
refl 1768
law 1811
subst 1793 312 51 1810 1812
subst 1771 174 51 1692 1813
subst 1771 51 316 1792 1814
mp 1769 1770 1815
intro 1816
intro 1817
mp 328 1767 1818
intro 1819
mp 331 783 1820
= 333 337
= 335 5
imp 1823 83
all 1824
imp 1825 83
= 333 1
imp 1827 83
imp 1826 1828
spec 125 333 783
spec 1829 337 1830
mp 341 1831 783
+ 337 1
= 1833 333
imp 1834 83
all 1835
imp 1836 83
+ 333 1
= 1838 337
imp 1839 83
all 1840
imp 1841 83
= 1838 5
imp 1843 83
all 1844
imp 1845 83
= 8 333
imp 1847 83
all 1848
imp 1849 83
imp 1850 1827
imp 1846 1851
spec 146 333 783
spec 1852 337 1853
= 1838 334
imp 1855 83
all 1856
imp 1857 83
imp 1826 1846
imp 1858 1859
= 1838 17
imp 1861 83
all 1862
imp 1863 83
imp 92 1846
imp 1864 1865
all 1866
spec 109 333 783
spec 1867 334 1868
spec 1860 337 1869
spec 86 333 783
mp 1858 1870 1871
mp 341 1872 783
mp 1842 1854 1873
+ 337 51
= 1875 333
spec 1835 51 783
= 1875 1
= 1 333
= 333 2
= 332 1
+ 0 314
= 1882 2
refl 1882
law 1884
subst 1883 314 51 1782 1885
+ 1 314
= 332 1887
refl 332
law 1889
subst 1888 149 0 844 1890
subst 1881 1882 165 1886 1891
subst 1881 165 51 1696 1892
refl 333
law 1894
subst 1880 332 51 1893 1895
subst 1827 165 51 1696 1896
subst 1879 333 51 1897 1895
= 1875 1278
= 337 1
= 337 2
= 336 1
= 336 1133
refl 336
law 1904
subst 1903 287 0 1589 1905
subst 1902 1128 158 1132 1906
subst 1902 158 0 838 1907
refl 337
law 1909
subst 1901 336 0 1908 1910
subst 1900 158 0 838 1911
refl 1875
law 1913
subst 1899 337 0 1912 1914
subst 1878 165 51 1696 1915
subst 1878 51 333 1898 1916
mp 1876 1877 1917
intro 1918
mp 1837 1874 1919
mp 1822 1832 1920
intro 1921
mp 341 1922 783
intro 1923
dne 1924
intro 1925
mp 348 783 1926
mp 345 783 1710
intro 1928
dne 1929
mp 180 1707 1930
intro 1931
= 165 158
= 199 5
imp 1934 83
all 1935
imp 1936 83
= 165 1
imp 1938 83
imp 1937 1939
spec 125 165 783
spec 1940 158 1941
mp 203 1942 783
= 888 165
imp 1944 83
all 1945
imp 1946 83
+ 165 1
= 1948 158
imp 1949 83
all 1950
imp 1951 83
= 1948 5
imp 1953 83
all 1954
imp 1955 83
= 8 165
imp 1957 83
all 1958
imp 1959 83
imp 1960 1938
imp 1956 1961
spec 146 165 783
spec 1962 158 1963
= 1948 198
imp 1965 83
all 1966
imp 1967 83
imp 1937 1956
imp 1968 1969
= 1948 17
imp 1971 83
all 1972
imp 1973 83
imp 92 1956
imp 1974 1975
all 1976
spec 109 165 783
spec 1977 198 1978
spec 1970 158 1979
spec 86 165 783
mp 1968 1980 1981
mp 203 1982 783
mp 1952 1964 1983
= 1686 165
spec 1945 51 783
subst 1689 51 165 1743 1701
mp 1985 1986 1987
intro 1988
mp 1947 1984 1989
mp 1933 1943 1990
intro 1991
mp 203 783 783
intro 1993
intro 1994
mp 342 783 1995
intro 1996
dne 1997
mp 203 1992 1998
intro 1999
mp 343 2000 783
intro 2001
dne 2002
intro 2003
mp 344 783 2004
mp 346 1932 2005
intro 2006
mp 347 2007 783
intro 2008
dne 2009
intro 2010
mp 349 1927 2011
intro 2012
mp 352 783 2013
+ 159 1268
+ 0 1185
= 2015 2016
spec 233 1268 783
+ 159 1275
= 2019 1
= 1 231
= 231 1
+ 0 1269
spec 3 1269 783
= 231 2
refl 2016
law 2026
subst 2025 1185 1269 1338 2027
subst 2022 2023 1269 2024 2028
subst 2021 2016 1269 2029 2027
+ 1 1275
= 2019 2031
refl 2015
law 2033
subst 2032 159 51 1748 2034
subst 2020 1269 2016 2030 2035
mp 2017 2018 2036
intro 2037
mp 235 1756 2038
intro 2039
mp 365 783 2040
mp 83 1735 2041
intro 2042
mp 366 2043 783
intro 2044
dne 2045
intro 2046
intro 2047
mp 370 783 2048
+ 1186 287
+ 0 2050
s 2051
+ 2052 1268
* 51 1185
+ 2054 149
+ 0 2055
= 2053 2056
spec 361 1268 783
+ 355 1275
= 2059 1
= 1 359
= 359 1
= 359 2
= 358 1
+ 1269 0
add0 1269
law 2066
+ 1269 149
+ 51 1275
+ 2069 149
+ 2069 1
= 2070 2071
refl 2068
law 2073
subst 2072 149 0 844 2074
= 358 848
= 357 1
* 51 1269
* 51 2069
= 2079 1
* 51 1268
+ 314 2081
* 51 1275
+ 314 2083
= 2084 1
+ 51 2081
+ 51 2083
= 2087 1268
= 2083 1
+ 314 55
* 51 5
+ 314 2091
= 2092 1
+ 51 55
+ 51 2091
= 2095 1268
spec 56 1 783
refl 2094
law 2098
subst 2096 55 1 2097 2099
+ 1 2091
= 2092 2101
refl 2090
law 2103
subst 2102 314 51 1782 2104
subst 2093 2094 1268 2100 2105
= 2081 2090
* 51 8
+ 2091 55
= 2108 2109
all 2110
spec 74 51 783
spec 2111 51 2112
spec 2107 1 2113
subst 2089 2090 1268 2106 2114
refl 2086
law 2116
subst 2088 2081 1268 2115 2117
+ 1 2083
= 2084 2119
refl 2082
law 2121
subst 2120 314 51 1782 2122
subst 2085 2086 1269 2118 2123
spec 2107 1268 2113
subst 2080 2082 1269 2124 2125
= 357 55
refl 2054
law 2128
subst 2127 1185 1269 1338 2129
subst 2077 2078 1269 2126 2130
refl 2055
law 2132
subst 2076 2054 1269 2131 2133
subst 2064 2068 2065 2075 2134
subst 2064 2065 1269 2067 2135
refl 2056
law 2137
subst 2063 2055 1269 2136 2138
subst 2062 2023 1269 2024 2139
subst 2061 2056 1269 2140 2138
= 2059 2031
= 355 129
= 354 1
= 354 2
= 353 1
= 353 1593
refl 2050
law 2148
subst 2147 1186 0 1342 2149
subst 2146 1586 158 1592 2150
subst 2146 158 0 838 2151
refl 2051
law 2153
subst 2145 2050 0 2152 2154
subst 2144 158 0 838 2155
refl 2052
law 2157
subst 2143 2051 0 2156 2158
refl 2053
law 2160
subst 2142 2052 51 2159 2161
subst 2060 1269 2056 2141 2162
mp 2057 2058 2163
intro 2164
intro 2165
mp 371 2049 2166
intro 2167
mp 374 783 2168
+ 149 2054
+ 0 2170
+ 287 1186
+ 0 2172
= 2171 2173
* 51 481
+ 149 2175
+ 0 2176
s 2177
+ 2178 1
= 2179 5
imp 2180 83
all 2181
imp 2182 83
= 376 1
imp 2184 83
imp 2183 2185
spec 125 2171 783
spec 2186 2173 2187
mp 384 2188 783
+ 380 1
= 2190 376
imp 2191 83
all 2192
imp 2193 83
+ 376 1
= 2195 380
imp 2196 83
all 2197
imp 2198 83
+ 2177 1
= 2200 5
imp 2201 83
all 2202
imp 2203 83
= 8 2177
imp 2205 83
all 2206
imp 2207 83
imp 2208 2184
imp 2204 2209
spec 146 2171 783
spec 2210 2173 2211
= 2195 377
imp 2213 83
all 2214
imp 2215 83
= 2200 2178
imp 2217 83
all 2218
imp 2219 83
imp 2183 2204
imp 2220 2221
* 51 1234
+ 149 2223
+ 0 2224
+ 2225 1
= 2226 17
imp 2227 83
all 2228
imp 2229 83
= 2226 5
imp 2231 83
all 2232
imp 2233 83
imp 92 2234
imp 2230 2235
all 2236
s 2171
spec 109 2171 783
spec 2237 2238 2239
spec 2222 2173 2240
spec 86 2171 783
mp 2216 2241 2242
mp 384 2243 783
mp 2199 2212 2244
s 51
+ 2246 1
+ 2173 2247
= 2248 2171
spec 2192 2247 783
+ 2246 5
+ 380 2251
= 2252 1
= 1 376
= 376 2
= 375 1
+ 0 2054
+ 0 357
= 2258 2
refl 2257
law 2260
subst 2259 2054 1269 2131 2261
+ 1 357
= 375 2263
refl 2170
law 2265
subst 2264 149 0 844 2266
subst 2256 2257 2023 2262 2267
subst 2256 2023 1269 2024 2268
refl 2171
law 2270
subst 2255 2170 1269 2269 2271
subst 2184 2023 1269 2024 2272
subst 2254 2171 1269 2273 2271
+ 0 2247
+ 0 2251
= 2276 2
= 2251 1
+ 51 51
+ 2279 1
= 2280 1269
spec 1291 51 1292
spec 2281 1 2282
= 2251 13
= 1 2279
= 2279 1
= 175 129
refl 175
law 2288
subst 2287 174 51 1692 2289
addS 51 0
law 2291
subst 2286 175 2246 2290 2292
refl 2279
law 2294
subst 2285 2279 2246 2293 2295
refl 2247
law 2297
subst 2284 2246 2279 2296 2298
subst 2278 2280 1269 2283 2299
refl 2275
law 2301
subst 2277 2247 1269 2300 2302
+ 1 2251
= 2252 2304
= 380 1
= 380 2
= 379 1
= 379 1474
refl 2172
law 2310
subst 2309 287 0 1589 2311
subst 2308 1468 158 1473 2312
subst 2308 158 0 838 2313
refl 2173
law 2315
subst 2307 2172 0 2314 2316
subst 2306 158 0 838 2317
refl 2248
law 2319
subst 2305 2173 0 2318 2320
subst 2253 2275 2023 2303 2321
subst 2253 2023 1269 2024 2322
subst 2253 1269 2171 2274 2323
mp 2249 2250 2324
intro 2325
mp 2194 2245 2326
mp 2174 2189 2327
intro 2328
mp 384 2329 783
intro 2330
dne 2331
intro 2332
mp 391 783 2333
mp 388 783 1710
intro 2335
dne 2336
mp 180 1707 2337
intro 2338
= 2016 158
= 609 5
imp 2341 83
all 2342
imp 2343 83
imp 2022 83
imp 2344 2345
spec 125 2016 783
spec 2346 158 2347
mp 269 2348 783
= 888 231
imp 2350 83
all 2351
imp 2352 83
+ 231 1
= 2354 158
imp 2355 83
all 2356
imp 2357 83
+ 493 1
= 2359 5
imp 2360 83
all 2361
imp 2362 83
= 8 493
imp 2364 83
all 2365
imp 2366 83
imp 2367 2022
imp 2363 2368
spec 146 2016 783
spec 2369 158 2370
= 2354 264
imp 2372 83
all 2373
imp 2374 83
= 2359 608
imp 2376 83
all 2377
imp 2378 83
imp 2344 2363
imp 2379 2380
+ 0 1234
+ 2382 1
= 2383 17
imp 2384 83
all 2385
imp 2386 83
= 2383 5
imp 2388 83
all 2389
imp 2390 83
imp 92 2391
imp 2387 2392
all 2393
s 2016
spec 109 2016 783
spec 2394 2395 2396
spec 2381 158 2397
spec 86 2016 783
mp 2375 2398 2399
mp 269 2400 783
mp 2358 2371 2401
+ 158 2247
= 2403 2016
spec 2351 2247 783
+ 158 2251
= 2406 1
= 2406 2304
refl 2403
law 2409
subst 2408 158 0 838 2410
subst 2407 2275 2023 2303 2411
subst 2407 2023 1269 2024 2412
subst 2407 1269 2016 2030 2413
mp 2404 2405 2414
intro 2415
mp 2353 2402 2416
mp 2340 2349 2417
intro 2418
mp 269 783 783
intro 2420
intro 2421
mp 385 783 2422
intro 2423
dne 2424
mp 269 2419 2425
intro 2426
mp 386 2427 783
intro 2428
dne 2429
intro 2430
mp 387 783 2431
mp 389 2339 2432
intro 2433
mp 390 2434 783
intro 2435
dne 2436
intro 2437
mp 392 2334 2438
intro 2439
mp 395 783 2440
= 293 289
= 397 5
imp 2443 83
all 2444
imp 2445 83
imp 1606 83
imp 2446 2447
spec 125 293 783
spec 2448 289 2449
mp 401 2450 783
= 1537 5
imp 2452 83
all 2453
imp 2454 83
= 8 293
imp 2456 83
all 2457
imp 2458 83
imp 2459 1606
imp 2455 2460
spec 146 293 783
spec 2461 289 2462
= 1537 396
imp 2464 83
all 2465
imp 2466 83
imp 2446 2455
imp 2467 2468
= 1537 17
imp 2470 83
all 2471
imp 2472 83
imp 92 2455
imp 2473 2474
all 2475
spec 109 293 783
spec 2476 396 2477
spec 2469 289 2478
spec 86 293 783
mp 2467 2479 2480
mp 401 2481 783
mp 1541 2463 2482
+ 289 0
= 2484 293
spec 1544 0 783
= 2484 1
= 1 293
subst 2488 293 0 1618 1616
= 2484 860
refl 2484
law 2491
subst 2490 289 0 1603 2492
subst 2487 158 0 838 2493
subst 2487 0 293 2489 2494
mp 2485 2486 2495
intro 2496
mp 1546 2483 2497
mp 2442 2451 2498
intro 2499
mp 401 2500 783
intro 2501
dne 2502
intro 2503
mp 408 783 2504
mp 405 783 946
intro 2506
dne 2507
mp 164 943 2508
intro 2509
mp 402 783 1995
intro 2511
dne 2512
mp 203 1992 2513
intro 2514
mp 403 2515 783
intro 2516
dne 2517
intro 2518
mp 404 783 2519
mp 406 2510 2520
intro 2521
mp 407 2522 783
intro 2523
dne 2524
intro 2525
mp 409 2505 2526
intro 2527
mp 412 783 2528
= 316 311
= 414 5
imp 2531 83
all 2532
imp 2533 83
imp 1773 83
imp 2534 2535
spec 125 316 783
spec 2536 311 2537
mp 418 2538 783
+ 311 1
= 2540 316
imp 2541 83
all 2542
imp 2543 83
+ 316 1
= 2545 311
imp 2546 83
all 2547
imp 2548 83
= 2545 5
imp 2550 83
all 2551
imp 2552 83
= 8 316
imp 2554 83
all 2555
imp 2556 83
imp 2557 1773
imp 2553 2558
spec 146 316 783
spec 2559 311 2560
= 2545 413
imp 2562 83
all 2563
imp 2564 83
imp 2534 2553
imp 2565 2566
= 2545 17
imp 2568 83
all 2569
imp 2570 83
imp 92 2553
imp 2571 2572
all 2573
spec 109 316 783
spec 2574 413 2575
spec 2567 311 2576
spec 86 316 783
mp 2565 2577 2578
mp 418 2579 783
mp 2549 2561 2580
+ 311 51
= 2582 316
spec 2542 51 783
= 2582 1
= 2582 1278
refl 2582
law 2587
subst 2586 311 0 1807 2588
subst 2585 165 51 1696 2589
subst 2585 51 316 1792 2590
mp 2583 2584 2591
intro 2592
mp 2544 2581 2593
mp 2530 2539 2594
intro 2595
mp 418 2596 783
intro 2597
dne 2598
intro 2599
mp 425 783 2600
mp 422 783 1710
intro 2602
dne 2603
mp 180 1707 2604
intro 2605
mp 419 783 1995
intro 2607
dne 2608
mp 203 1992 2609
intro 2610
mp 420 2611 783
intro 2612
dne 2613
intro 2614
mp 421 783 2615
mp 423 2606 2616
intro 2617
mp 424 2618 783
intro 2619
dne 2620
intro 2621
mp 426 2601 2622
intro 2623
mp 429 783 2624
= 1736 174
spec 209 0 783
subst 1739 51 174 1695 1752
mp 2626 2627 2628
intro 2629
mp 211 783 2630
mp 211 2631 2630
intro 2632
intro 2633
intro 2634
mp 442 783 2635
+ 430 0
= 2637 333
spec 433 0 783
= 2637 1
= 2637 860
= 430 129
refl 430
law 2643
subst 2642 337 0 1912 2644
refl 2637
law 2646
subst 2641 430 51 2645 2647
subst 2640 174 51 1692 2648
subst 2640 51 333 1898 2649
mp 2638 2639 2650
intro 2651
intro 2652
mp 443 2636 2653
intro 2654
mp 446 783 2655
= 2056 2051
+ 2175 149
+ 0 2658
s 2659
+ 2660 1
= 2661 5
imp 2662 83
all 2663
imp 2664 83
imp 2062 83
imp 2665 2666
spec 125 2056 783
spec 2667 2051 2668
mp 452 2669 783
+ 354 1
= 2671 359
imp 2672 83
all 2673
imp 2674 83
+ 359 1
= 2676 354
imp 2677 83
all 2678
imp 2679 83
+ 2659 1
= 2681 5
imp 2682 83
all 2683
imp 2684 83
= 8 2659
imp 2686 83
all 2687
imp 2688 83
imp 2689 2062
imp 2685 2690
spec 146 2056 783
spec 2691 2051 2692
= 2676 447
imp 2694 83
all 2695
imp 2696 83
= 2681 2660
imp 2698 83
all 2699
imp 2700 83
imp 2665 2685
imp 2701 2702
+ 2223 149
+ 0 2704
+ 2705 1
= 2706 17
imp 2707 83
all 2708
imp 2709 83
= 2706 5
imp 2711 83
all 2712
imp 2713 83
imp 92 2714
imp 2710 2715
all 2716
s 2056
spec 109 2056 783
spec 2717 2718 2719
spec 2703 2051 2720
spec 86 2056 783
mp 2697 2721 2722
mp 452 2723 783
mp 2680 2693 2724
+ 2051 2247
= 2726 2056
spec 2673 2247 783
+ 354 2251
= 2729 1
= 2729 2304
refl 2726
law 2732
subst 2731 2051 0 2156 2733
subst 2730 2275 2023 2303 2734
subst 2730 2023 1269 2024 2735
subst 2730 1269 2056 2141 2736
mp 2727 2728 2737
intro 2738
mp 2675 2725 2739
mp 2657 2670 2740
intro 2741
mp 452 2742 783
intro 2743
dne 2744
intro 2745
mp 459 783 2746
+ 1185 0
= 2748 158
= 503 5
imp 2750 83
all 2751
imp 2752 83
= 240 1
imp 2754 83
imp 2753 2755
spec 125 2748 783
spec 2756 158 2757
mp 246 2758 783
= 888 240
imp 2760 83
all 2761
imp 2762 83
+ 240 1
= 2764 158
imp 2765 83
all 2766
imp 2767 83
+ 501 1
= 2769 5
imp 2770 83
all 2771
imp 2772 83
= 8 501
imp 2774 83
all 2775
imp 2776 83
imp 2777 2754
imp 2773 2778
spec 146 2748 783
spec 2779 158 2780
= 2764 241
imp 2782 83
all 2783
imp 2784 83
= 2769 502
imp 2786 83
all 2787
imp 2788 83
imp 2753 2773
imp 2789 2790
+ 1234 0
+ 2792 1
= 2793 17
imp 2794 83
all 2795
imp 2796 83
= 2793 5
imp 2798 83
all 2799
imp 2800 83
imp 92 2801
imp 2797 2802
all 2803
s 2748
spec 109 2748 783
spec 2804 2805 2806
spec 2791 158 2807
spec 86 2748 783
mp 2785 2808 2809
mp 246 2810 783
mp 2768 2781 2811
= 2403 2748
spec 2761 2247 783
= 1 240
= 240 860
refl 2748
law 2817
subst 2816 1185 1269 1338 2818
subst 2754 2065 1269 2067 2819
subst 2815 2748 1269 2820 2818
subst 2407 1269 2748 2821 2413
mp 2813 2814 2822
intro 2823
mp 2763 2812 2824
mp 2749 2759 2825
intro 2826
mp 246 783 783
intro 2828
intro 2829
mp 456 783 2830
intro 2831
dne 2832
mp 246 2827 2833
intro 2834
mp 453 783 1995
intro 2836
dne 2837
mp 203 1992 2838
intro 2839
mp 454 2840 783
intro 2841
dne 2842
intro 2843
mp 455 783 2844
mp 457 2835 2845
intro 2846
mp 458 2847 783
intro 2848
dne 2849
intro 2850
mp 460 2747 2851
intro 2852
mp 463 783 2853
= 2015 2748
spec 275 1268 783
subst 2020 1269 2748 2821 2035
mp 2855 2856 2857
intro 2858
mp 277 2631 2859
intro 2860
intro 2861
intro 2862
mp 476 783 2863
s 2173
+ 2865 1268
= 2866 2171
spec 467 1268 783
+ 464 1275
= 2869 1
= 2869 2031
= 464 129
refl 2865
law 2873
subst 2872 2173 0 2318 2874
refl 2866
law 2876
subst 2871 2865 51 2875 2877
subst 2870 1269 2171 2274 2878
mp 2867 2868 2879
intro 2880
intro 2881
mp 477 2864 2882
intro 2883
mp 480 783 2884
* 221 0
+ 149 2886
+ 0 2887
+ 2886 149
+ 0 2889
= 2888 2890
* 1234 0
+ 149 2892
+ 0 2893
s 2894
+ 2895 1
= 2896 5
imp 2897 83
all 2898
imp 2899 83
= 484 1
imp 2901 83
imp 2900 2902
spec 125 2888 783
spec 2903 2890 2904
mp 492 2905 783
+ 488 1
= 2907 484
imp 2908 83
all 2909
imp 2910 83
+ 484 1
= 2912 488
imp 2913 83
all 2914
imp 2915 83
+ 2894 1
= 2917 5
imp 2918 83
all 2919
imp 2920 83
= 8 2894
imp 2922 83
all 2923
imp 2924 83
imp 2925 2901
imp 2921 2926
spec 146 2888 783
spec 2927 2890 2928
= 2912 485
imp 2930 83
all 2931
imp 2932 83
= 2917 2895
imp 2934 83
all 2935
imp 2936 83
imp 2900 2921
imp 2937 2938
v n4
s 2940
s 2941
* 2942 0
+ 149 2943
+ 0 2944
+ 2945 1
= 2946 17
imp 2947 83
all 2948
imp 2949 83
= 2946 5
imp 2951 83
all 2952
imp 2953 83
imp 92 2954
imp 2950 2955
all 2956
s 2888
spec 109 2888 783
spec 2957 2958 2959
spec 2939 2890 2960
spec 86 2888 783
mp 2933 2961 2962
mp 492 2963 783
mp 2916 2929 2964
+ 2890 0
= 2966 2888
spec 2909 0 783
+ 488 0
= 2969 1
= 1 484
= 484 2
= 483 1
+ 0 2886
+ 0 482
= 2975 2
= 482 1
* 2069 0
mul0 2069
law 2979
* 1 0
= 482 2981
= 481 1
+ 51 17
+ 2984 51
= 2985 1
+ 17 51
+ 51 2987
= 2988 1268
= 25 42
spec 15 5 783
spec 2990 51 2991
refl 1281
law 2993
subst 2989 1280 1275 2992 2994
+ 2984 1
+ 51 25
= 2996 2997
spec 1291 5 1292
spec 2998 51 2999
subst 2986 1281 2069 2995 3000
s 1275
= 1 2985
+ 2984 0
s 3004
= 3005 129
add0 1275
law 3007
refl 1301
law 3009
subst 3006 1300 1275 3008 3010
addS 1275 0
law 3012
subst 2986 1301 3002 3011 3013
refl 1276
law 3015
subst 3003 1276 3002 3014 3016
= 481 129
= 117 1
= 1 2987
= 2987 1
+ 17 0
s 3022
= 3023 129
add0 5
law 3025
refl 1320
law 3027
subst 3024 1319 5 3026 3028
addS 5 0
law 3030
subst 3021 1320 6 3029 3031
refl 1280
law 3033
subst 3020 1280 6 3032 3034
subst 3019 1280 1275 2992 3035
refl 221
law 3037
subst 3018 6 1275 3036 3038
subst 2983 3002 1276 3017 3039
subst 2983 1276 2069 3001 3040
refl 2886
law 3042
subst 2982 221 2069 3041 3043
subst 2977 2978 0 2980 3044
refl 2974
law 3046
subst 2976 2886 0 3045 3047
+ 1 482
= 483 3049
refl 2887
law 3051
subst 3050 149 0 844 3052
subst 2973 2974 158 3048 3053
subst 2973 158 0 838 3054
refl 2888
law 3056
subst 2972 2887 0 3055 3057
subst 2901 158 0 838 3058
subst 2971 2888 0 3059 3057
= 2969 860
= 488 1
= 488 2
= 487 1
= 487 848
refl 2889
law 3066
subst 3065 2886 0 3045 3067
subst 3064 841 158 847 3068
subst 3064 158 0 838 3069
refl 2890
law 3071
subst 3063 2889 0 3070 3072
subst 3062 158 0 838 3073
refl 2966
law 3075
subst 3061 2890 0 3074 3076
subst 2970 158 0 838 3077
subst 2970 0 2888 3060 3078
mp 2967 2968 3079
intro 3080
mp 2911 2965 3081
mp 2891 2906 3082
intro 3083
mp 492 3084 783
intro 3085
dne 3086
intro 3087
mp 511 783 3088
= 240 158
s 2792
+ 3091 1
= 3092 5
imp 3093 83
all 3094
imp 3095 83
= 501 1
imp 3097 83
imp 3096 3098
spec 125 240 783
spec 3099 158 3100
mp 507 3101 783
= 888 501
imp 3103 83
all 3104
imp 3105 83
= 2769 158
imp 3107 83
all 3108
imp 3109 83
= 8 2792
imp 3111 83
all 3112
imp 3113 83
imp 3114 3097
imp 2801 3115
spec 146 240 783
spec 3116 158 3117
= 2793 3091
imp 3119 83
all 3120
imp 3121 83
imp 3096 2801
imp 3122 3123
+ 2942 0
+ 3125 1
= 3126 17
imp 3127 83
all 3128
imp 3129 83
= 3126 5
imp 3131 83
all 3132
imp 3133 83
imp 92 3134
imp 3130 3135
all 3136
spec 109 240 783
spec 3137 241 3138
spec 3124 158 3139
spec 86 240 783
mp 2789 3140 3141
mp 507 3142 783
mp 3110 3118 3143
= 2406 240
spec 3104 2251 783
+ 2246 17
+ 158 3147
= 3148 1
= 1 501
+ 2069 0
add0 2069
law 3152
= 501 860
refl 240
law 3155
subst 3154 221 2069 3041 3156
subst 3097 3151 2069 3153 3157
subst 3150 240 2069 3158 3156
+ 0 2069
spec 3 2069 783
+ 0 3147
= 3162 2
= 3147 1
+ 2279 5
spec 2281 5 2282
= 3147 42
refl 2251
law 3168
subst 3167 2246 2279 2296 3169
subst 3164 3165 2069 3166 3170
refl 2276
law 3172
subst 3163 2251 2069 3171 3173
+ 1 3147
= 3148 3175
refl 2406
law 3177
subst 3176 158 0 838 3178
subst 3149 2276 3160 3174 3179
subst 3149 3160 2069 3161 3180
subst 3149 2069 240 3159 3181
mp 3145 3146 3182
intro 3183
mp 3106 3144 3184
mp 3090 3102 3185
intro 3186
mp 507 783 783
intro 3188
intro 3189
mp 508 783 3190
intro 3191
dne 3192
mp 507 3187 3193
intro 3194
mp 498 783 946
intro 3196
dne 3197
mp 164 943 3198
intro 3199
mp 499 3200 783
intro 3201
dne 3202
intro 3203
mp 500 783 3204
mp 509 3195 3205
intro 3206
mp 510 3207 783
intro 3208
dne 3209
intro 3210
mp 512 3089 3211
intro 3212
mp 515 783 3213
= 2019 231
spec 495 1275 783
+ 159 2984
= 3217 1
= 1 493
= 493 1
= 493 2
refl 231
law 3222
subst 3221 221 2069 3041 3223
subst 3220 3160 2069 3161 3224
subst 3219 231 2069 3225 3223
+ 1 2984
= 3217 3227
refl 2019
law 3229
subst 3228 159 51 1748 3230
subst 3218 2069 231 3226 3231
mp 3215 3216 3232
intro 3233
mp 497 783 3234
mp 169 3235 1755
intro 3236
mp 528 783 3237
mp 83 1735 3238
intro 3239
mp 529 3240 783
intro 3241
dne 3242
intro 3243
intro 3244
mp 533 783 3245
+ 148 2886
+ 0 3247
s 3248
+ 3249 1275
* 221 51
+ 3251 149
+ 0 3252
= 3250 3253
spec 524 1275 783
+ 518 2984
= 3256 1
= 1 522
= 522 1
= 522 2
= 521 1
+ 51 2984
+ 3262 149
+ 3262 1
= 3263 3264
refl 2070
law 3266
subst 3265 149 0 844 3267
= 521 848
= 520 1
* 2069 51
* 3262 51
= 3272 1
* 1275 51
+ 314 3274
* 2984 51
+ 314 3276
= 3277 1
+ 51 3274
+ 51 3276
= 3280 1268
= 3276 1
* 5 51
+ 314 3283
* 17 51
+ 314 3285
= 3286 1
+ 51 3283
+ 51 3285
= 3289 1268
spec 53 5 783
refl 3288
law 3292
subst 3290 3283 5 3291 3293
+ 1 3285
= 3286 3295
refl 3284
law 3297
subst 3296 314 51 1782 3298
subst 3287 3288 1275 3294 3299
* 2984 1
+ 55 70
= 3301 3302
* 1275 1
+ 55 59
= 3304 3305
all 3306
spec 80 51 783
spec 3307 5 3308
spec 3303 51 3309
subst 3282 3284 1275 3300 3310
refl 3279
law 3312
subst 3281 3274 1275 3311 3313
+ 1 3276
= 3277 3315
refl 3275
law 3317
subst 3316 314 51 1782 3318
subst 3278 3279 2069 3314 3319
* 3262 1
+ 55 3301
= 3321 3322
spec 3307 1275 3308
spec 3323 51 3324
subst 3273 3275 2069 3320 3325
= 520 52
refl 3251
law 3328
subst 3327 221 2069 3041 3329
subst 3270 3271 2069 3326 3330
refl 3252
law 3332
subst 3269 3251 2069 3331 3333
subst 3261 2070 3151 3268 3334
subst 3261 3151 2069 3153 3335
refl 3253
law 3337
subst 3260 3252 2069 3336 3338
subst 3259 3160 2069 3161 3339
subst 3258 3253 2069 3340 3338
= 3256 3227
= 518 129
= 517 1
= 517 2
= 516 1
= 516 3049
refl 3247
law 3348
subst 3347 148 0 1022 3349
subst 3346 2974 158 3048 3350
subst 3346 158 0 838 3351
refl 3248
law 3353
subst 3345 3247 0 3352 3354
subst 3344 158 0 838 3355
refl 3249
law 3357
subst 3343 3248 0 3356 3358
refl 3250
law 3360
subst 3342 3249 51 3359 3361
subst 3257 2069 3253 3341 3362
mp 3254 3255 3363
intro 3364
intro 3365
mp 534 3246 3366
intro 3367
mp 537 783 3368
+ 149 3251
+ 0 3370
+ 2886 148
+ 0 3372
= 3371 3373
* 1234 51
+ 149 3375
+ 0 3376
s 3377
+ 3378 1
= 3379 5
imp 3380 83
all 3381
imp 3382 83
= 539 1
imp 3384 83
imp 3383 3385
spec 125 3371 783
spec 3386 3373 3387
mp 547 3388 783
+ 543 1
= 3390 539
imp 3391 83
all 3392
imp 3393 83
+ 539 1
= 3395 543
imp 3396 83
all 3397
imp 3398 83
+ 3377 1
= 3400 5
imp 3401 83
all 3402
imp 3403 83
= 8 3377
imp 3405 83
all 3406
imp 3407 83
imp 3408 3384
imp 3404 3409
spec 146 3371 783
spec 3410 3373 3411
= 3395 540
imp 3413 83
all 3414
imp 3415 83
= 3400 3378
imp 3417 83
all 3418
imp 3419 83
imp 3383 3404
imp 3420 3421
* 2942 51
+ 149 3423
+ 0 3424
+ 3425 1
= 3426 17
imp 3427 83
all 3428
imp 3429 83
= 3426 5
imp 3431 83
all 3432
imp 3433 83
imp 92 3434
imp 3430 3435
all 3436
s 3371
spec 109 3371 783
spec 3437 3438 3439
spec 3422 3373 3440
spec 86 3371 783
mp 3416 3441 3442
mp 547 3443 783
mp 3399 3412 3444
+ 3373 2251
= 3446 3371
spec 3392 2251 783
+ 543 3147
= 3449 1
= 1 539
= 539 2
= 538 1
+ 0 3251
+ 0 520
= 3455 2
refl 3454
law 3457
subst 3456 3251 2069 3331 3458
+ 1 520
= 538 3460
refl 3370
law 3462
subst 3461 149 0 844 3463
subst 3453 3454 3160 3459 3464
subst 3453 3160 2069 3161 3465
refl 3371
law 3467
subst 3452 3370 2069 3466 3468
subst 3384 3160 2069 3161 3469
subst 3451 3371 2069 3470 3468
= 3449 3175
= 543 1
= 543 2
= 542 1
= 542 1133
refl 3372
law 3477
subst 3476 2886 0 3045 3478
subst 3475 1128 158 1132 3479
subst 3475 158 0 838 3480
refl 3373
law 3482
subst 3474 3372 0 3481 3483
subst 3473 158 0 838 3484
refl 3446
law 3486
subst 3472 3373 0 3485 3487
subst 3450 2276 3160 3174 3488
subst 3450 3160 2069 3161 3489
subst 3450 2069 3371 3471 3490
mp 3447 3448 3491
intro 3492
mp 3394 3445 3493
mp 3374 3389 3494
intro 3495
mp 547 3496 783
intro 3497
dne 3498
intro 3499
mp 554 783 3500
mp 551 783 3190
intro 3502
dne 3503
mp 507 3187 3504
intro 3505
mp 548 783 1995
intro 3507
dne 3508
mp 203 1992 3509
intro 3510
mp 549 3511 783
intro 3512
dne 3513
intro 3514
mp 550 783 3515
mp 552 3506 3516
intro 3517
mp 553 3518 783
intro 3519
dne 3520
intro 3521
mp 555 3501 3522
intro 3523
mp 558 783 3524
mp 235 3235 2038
intro 3526
mp 571 783 3527
mp 83 1735 3528
intro 3529
mp 572 3530 783
intro 3531
dne 3532
intro 3533
intro 3534
mp 576 783 3535
+ 1186 2886
+ 0 3537
s 3538
s 2246
* 2246 5
+ 3540 3541
+ 3542 59
* 2246 1
+ 3543 3544
+ 3539 3545
* 221 1185
+ 3547 149
+ 0 3548
= 3546 3549
spec 567 3545 783
* 2246 17
+ 3540 3552
+ 3553 69
+ 3554 3541
+ 561 3555
= 3556 1
+ 5 5
+ 64 3558
+ 1 3559
+ 1 3560
+ 51 3561
+ 51 3562
+ 51 3563
+ 51 3564
= 1 565
= 565 1
+ 0 3565
spec 3 3565 783
= 565 2
= 564 1
+ 3565 0
add0 3565
law 3573
+ 3565 149
* 5 17
+ 17 17
+ 3576 3577
+ 5 3578
+ 5 3579
+ 51 3580
+ 51 3581
+ 51 3582
+ 51 3583
+ 3584 149
+ 3584 1
= 3585 3586
refl 3575
law 3588
subst 3587 149 0 844 3589
= 564 848
= 563 1
* 2069 1269
* 3262 2069
= 3594 1
+ 51 3560
+ 51 3596
+ 1269 3597
+ 51 3579
+ 51 3599
+ 2069 3600
= 3601 1
+ 1268 3597
+ 51 3603
+ 1275 3600
+ 51 3605
= 3606 1268
= 3605 1
+ 1 3597
+ 51 3609
+ 5 3600
+ 51 3611
= 3612 1268
= 3611 1
+ 1 3596
+ 51 3615
+ 5 3599
+ 51 3617
= 3618 1268
+ 5 1268
= 3620 1289
spec 34 1 783
spec 33 51 3622
spec 3621 3560 3623
refl 3616
law 3625
subst 3619 3615 3562 3624 3626
spec 3621 3596 3623
subst 3614 3616 3563 3627 3628
refl 3610
law 3630
subst 3613 3609 3563 3629 3631
spec 1290 3597 1293
subst 3608 3610 3564 3632 3633
refl 3604
law 3635
subst 3607 3603 3564 3634 3636
+ 51 1288
= 2071 3638
spec 1291 1268 1292
spec 3639 3597 3640
subst 3602 3604 3565 3637 3641
* 1275 1269
+ 2078 3643
* 2984 2069
+ 2079 3645
= 3646 1
+ 1269 3643
+ 2069 3645
= 3649 2071
= 3645 1
+ 1269 3559
+ 2069 3578
= 3653 1
+ 1268 3559
+ 51 3655
+ 1275 3578
+ 51 3657
= 3658 1268
spec 1290 3559 1293
refl 3656
law 3661
subst 3659 3655 3596 3660 3662
spec 3639 3559 3640
subst 3654 3656 3597 3663 3664
* 5 1269
+ 2078 3666
* 17 2069
+ 2079 3668
= 3669 1
+ 1269 3666
+ 2069 3668
= 3672 2071
= 3668 1
+ 64 5
+ 5 3675
+ 3576 1
+ 17 3677
+ 3576 25
= 3678 3679
+ 96 8
+ 5 97
= 3681 3682
all 3683
spec 34 5 783
spec 3684 64 3685
spec 3680 5 3686
* 5 1268
+ 3283 3688
* 17 1275
+ 3285 3690
= 3691 1
+ 5 3688
+ 17 3690
= 3694 25
= 3690 1
+ 5 64
spec 2990 64 2991
+ 3283 59
+ 3285 69
= 3700 1
+ 5 59
+ 17 69
= 3703 25
* 1 17
= 70 3705
spec 66 5 783
spec 3706 1 3707
refl 3702
law 3709
subst 3704 59 64 3708 3710
+ 1 69
= 3700 3712
refl 3699
law 3714
subst 3713 3283 5 3291 3715
subst 3701 3702 3697 3711 3716
* 17 1268
+ 3285 70
= 3718 3719
* 96 8
* 96 5
* 96 1
+ 3722 3723
= 3721 3724
all 3725
spec 74 5 783
spec 3726 51 3727
spec 3720 1 3728
subst 3696 3699 3697 3717 3729
subst 3696 3697 3675 3698 3730
refl 3693
law 3732
subst 3695 3688 3675 3731 3733
+ 1 3690
= 3691 3735
refl 3689
law 3737
subst 3736 3283 5 3291 3738
subst 3692 3693 3676 3734 3739
spec 3720 1268 3728
subst 3674 3689 3676 3740 3741
subst 3674 3676 3559 3687 3742
refl 3671
law 3744
subst 3673 3666 3559 3743 3745
+ 1 3668
= 3669 3747
refl 3667
law 3749
subst 3748 2078 1269 2126 3750
subst 3670 3671 3652 3746 3751
spec 3303 1269 3309
subst 3651 3667 3652 3752 3753
subst 3651 3652 3597 3665 3754
refl 3648
law 3756
subst 3650 3643 3597 3755 3757
+ 1 3645
= 3646 3759
refl 3644
law 3761
subst 3760 2078 1269 2126 3762
subst 3647 3648 3598 3758 3763
spec 3323 1269 3324
subst 3595 3644 3598 3764 3765
subst 3595 3598 3565 3642 3766
* 2069 1185
* 3262 221
= 3769 3321
refl 3768
law 3771
subst 3770 1185 1269 1338 3772
* 1 221
= 563 3774
refl 3547
law 3776
subst 3775 221 2069 3041 3777
subst 3592 3768 3593 3773 3778
subst 3592 3593 3565 3767 3779
refl 3548
law 3781
subst 3591 3547 3565 3780 3782
subst 3571 3575 3572 3590 3783
subst 3571 3572 3565 3574 3784
refl 3549
law 3786
subst 3570 3548 3565 3785 3787
subst 3567 3568 3565 3569 3788
subst 3566 3549 3565 3789 3787
+ 51 3545
+ 51 3555
= 3792 1268
= 3555 1
+ 51 3559
+ 51 3795
+ 51 3796
+ 1 1
+ 3797 3798
+ 51 3578
+ 51 3800
+ 51 3801
+ 3802 3558
= 3803 1
+ 3796 3798
+ 51 3805
+ 3801 3558
+ 51 3807
= 3808 1268
= 3807 1
+ 3795 3798
+ 51 3811
+ 3800 3558
+ 51 3813
= 3814 1268
= 3813 1
+ 3559 3798
+ 51 3817
+ 3578 3558
+ 51 3819
= 3820 1268
= 3819 1
+ 1 3558
+ 1 3823
+ 64 3824
+ 5 3577
+ 5 3826
+ 3576 3827
= 3828 1
+ 64 3823
+ 1 3830
+ 3576 3826
+ 5 3832
= 3833 8
+ 3576 8
+ 5 3677
= 3835 3836
* 17 96
+ 3838 8
+ 3838 1
+ 5 3840
= 3839 3841
all 3842
spec 34 64 783
spec 3843 1 3844
spec 3837 3558 3845
refl 3831
law 3847
subst 3834 3830 3560 3846 3848
spec 3837 3823 3845
subst 3829 3831 3561 3849 3850
+ 3558 3798
+ 64 3852
+ 3577 3558
+ 3576 3854
= 3855 3677
= 3854 1
+ 1 13
+ 5 3858
+ 5 17
+ 5 3860
+ 17 3861
= 3862 1
+ 5 13
+ 1 3864
+ 17 3860
+ 5 3866
= 3867 8
spec 3684 1 3685
spec 32 5 3869
refl 3865
law 3871
subst 3868 3864 3823 3870 3872
spec 32 13 3869
subst 3863 3865 3824 3873 3874
+ 5 3798
+ 5 3876
+ 17 3558
+ 17 3878
= 3879 25
= 3878 1
+ 1 8
+ 5 18
= 3883 8
spec 2990 1 2991
refl 3882
law 3886
subst 3884 8 13 3885 3887
spec 32 1 3869
subst 3881 3882 3858 3888 3889
refl 3877
law 3891
subst 3880 3876 3858 3890 3892
+ 3577 1
+ 17 25
= 3894 3895
+ 96 5
+ 3897 1
= 3898 3681
all 3899
spec 23 5 783
spec 3900 5 3901
spec 3896 3798 3902
subst 3857 3877 3859 3893 3903
subst 3857 3859 3824 3875 3904
refl 3853
law 3906
subst 3856 3852 3824 3905 3907
+ 3578 1
+ 3576 3894
= 3909 3910
+ 3838 5
+ 3912 1
= 3913 3839
all 3914
spec 23 64 783
spec 3915 3558 3916
spec 3911 3798 3917
subst 3822 3853 3825 3908 3918
subst 3822 3825 3561 3851 3919
refl 3818
law 3921
subst 3821 3817 3561 3920 3922
+ 3800 1
+ 51 3909
= 3924 3925
spec 1291 3559 1292
spec 3926 3798 3927
subst 3816 3818 3562 3923 3928
refl 3812
law 3930
subst 3815 3811 3562 3929 3931
+ 3801 1
+ 51 3924
= 3933 3934
spec 1291 3795 1292
spec 3935 3798 3936
subst 3810 3812 3563 3932 3937
refl 3806
law 3939
subst 3809 3805 3563 3938 3940
+ 3802 1
+ 51 3933
= 3942 3943
spec 1291 3796 1292
spec 3944 3798 3945
subst 3804 3806 3564 3941 3946
+ 3797 3544
+ 3802 3541
= 3949 3942
= 3541 1
* 2279 1
* 2279 5
= 3953 1
+ 55 55
+ 2091 2091
= 3956 1
+ 1 55
+ 5 2091
= 3959 8
refl 3958
law 3961
subst 3960 55 1 2097 3962
= 3956 2101
refl 3955
law 3965
subst 3964 55 1 2097 3966
subst 3957 3958 3798 3963 3967
= 3952 3955
spec 3307 51 3308
spec 3969 1 3970
subst 3954 3955 3798 3968 3971
= 3541 64
refl 3544
law 3974
subst 3973 2246 2279 2296 3975
subst 3951 3952 3798 3972 3976
refl 3948
law 3978
subst 3950 3544 3798 3977 3979
+ 1 3541
= 3555 3981
= 3554 1
+ 51 3558
+ 51 3984
+ 51 3985
+ 3986 64
+ 51 3577
+ 51 3988
+ 51 3989
+ 3990 3576
= 3991 1
+ 3985 64
+ 51 3993
+ 3989 3576
+ 51 3995
= 3996 1268
= 3995 1
+ 3984 64
+ 51 3999
+ 3988 3576
+ 51 4001
= 4002 1268
= 4001 1
+ 3558 64
+ 51 4005
+ 3577 3576
+ 51 4007
= 4008 1268
= 4007 1
+ 5 3697
+ 17 3576
+ 17 4012
= 4013 25
refl 4011
law 4015
subst 4014 3697 3675 3698 4016
spec 3896 64 3902
subst 4010 4011 3676 4017 4018
subst 4010 3676 3559 3687 4019
refl 4006
law 4021
subst 4009 4005 3559 4020 4022
+ 3988 1
+ 51 3894
= 4024 4025
spec 1291 3558 1292
spec 4026 64 4027
subst 4004 4006 3795 4023 4028
refl 4000
law 4030
subst 4003 3999 3795 4029 4031
+ 3989 1
+ 51 4024
= 4033 4034
spec 1291 3984 1292
spec 4035 64 4036
subst 3998 4000 3796 4032 4037
refl 3994
law 4039
subst 3997 3993 3796 4038 4040
+ 3990 1
+ 51 4033
= 4042 4043
spec 1291 3985 1292
spec 4044 64 4045
subst 3992 3994 3797 4041 4046
+ 3986 59
+ 3990 69
= 4049 4042
refl 4048
law 4051
subst 4050 59 64 3708 4052
= 3554 3712
= 3553 1
+ 51 2279
+ 4056 3558
+ 4056 3577
= 4058 1
+ 2279 3558
+ 51 4060
+ 2279 3577
+ 51 4062
= 4063 1268
spec 2281 3558 2282
refl 4061
law 4066
subst 4064 4060 3985 4065 4067
+ 4056 1
+ 51 2280
= 4069 4070
spec 1291 2279 1292
spec 4071 3558 4072
subst 4059 4061 3986 4068 4073
+ 4056 3541
+ 4056 3552
= 4076 4069
= 3552 1
* 2279 17
= 4079 1
* 51 17
+ 4081 4081
= 4082 1
+ 17 4081
= 4084 25
spec 56 5 783
refl 3959
law 4087
subst 4085 2091 5 4086 4088
+ 1 4081
= 4082 4090
refl 3956
law 4092
subst 4091 2091 5 4086 4093
subst 4083 3959 3558 4089 4094
spec 3969 5 3970
subst 4080 3956 3558 4095 4096
= 3552 3705
refl 3541
law 4099
subst 4098 2246 2279 2296 4100
subst 4078 3953 3558 4097 4101
refl 4075
law 4103
subst 4077 3541 3558 4102 4104
+ 1 3552
= 3553 4106
= 3540 1
+ 2279 51
spec 2281 51 2282
s 2279
= 1 4109
= 4109 1
+ 2279 0
s 4114
= 4115 129
add0 2279
law 4117
refl 4115
law 4119
subst 4116 4114 2279 4118 4120
addS 2279 0
law 4122
subst 4113 4115 4111 4121 4123
refl 4109
law 4125
subst 4112 4109 4111 4124 4126
= 3540 129
refl 3540
law 4129
subst 4128 2246 2279 2296 4130
subst 4108 4111 4109 4127 4131
subst 4108 4109 4056 4110 4132
refl 3542
law 4134
subst 4107 3540 4056 4133 4135
subst 4055 4075 4057 4105 4136
subst 4055 4057 3986 4074 4137
refl 3543
law 4139
subst 4054 3542 3986 4138 4140
subst 3983 4048 3987 4053 4141
subst 3983 3987 3797 4047 4142
refl 3545
law 4144
subst 3982 3543 3797 4143 4145
subst 3794 3948 3799 3980 4146
subst 3794 3799 3564 3947 4147
refl 3791
law 4149
subst 3793 3545 3564 4148 4150
+ 1 3555
= 3556 4152
= 561 129
= 560 1
= 560 2
= 559 1
= 559 3049
refl 3537
law 4159
subst 4158 1186 0 1342 4160
subst 4157 2974 158 3048 4161
subst 4157 158 0 838 4162
refl 3538
law 4164
subst 4156 3537 0 4163 4165
subst 4155 158 0 838 4166
refl 3539
law 4168
subst 4154 3538 0 4167 4169
refl 3546
law 4171
subst 4153 3539 51 4170 4172
subst 3557 3791 3565 4151 4173
subst 3557 3565 3549 3790 4174
mp 3550 3551 4175
intro 4176
intro 4177
mp 577 3536 4178
intro 4179
mp 580 783 4180
+ 149 3547
+ 0 4182
+ 2886 1186
+ 0 4184
= 4183 4185
* 1234 481
+ 149 4187
+ 0 4188
s 4189
+ 4190 1
= 4191 5
imp 4192 83
all 4193
imp 4194 83
= 582 1
imp 4196 83
imp 4195 4197
spec 125 4183 783
spec 4198 4185 4199
mp 590 4200 783
+ 586 1
= 4202 582
imp 4203 83
all 4204
imp 4205 83
+ 582 1
= 4207 586
imp 4208 83
all 4209
imp 4210 83
+ 4189 1
= 4212 5
imp 4213 83
all 4214
imp 4215 83
= 8 4189
imp 4217 83
all 4218
imp 4219 83
imp 4220 4196
imp 4216 4221
spec 146 4183 783
spec 4222 4185 4223
= 4207 583
imp 4225 83
all 4226
imp 4227 83
= 4212 4190
imp 4229 83
all 4230
imp 4231 83
imp 4195 4216
imp 4232 4233
* 2942 1234
+ 149 4235
+ 0 4236
+ 4237 1
= 4238 17
imp 4239 83
all 4240
imp 4241 83
= 4238 5
imp 4243 83
all 4244
imp 4245 83
imp 92 4246
imp 4242 4247
all 4248
s 4183
spec 109 4183 783
spec 4249 4250 4251
spec 4234 4185 4252
spec 86 4183 783
mp 4228 4253 4254
mp 590 4255 783
mp 4211 4224 4256
s 3540
+ 4258 3541
+ 4259 59
+ 4260 3544
+ 4185 4261
= 4262 4183
spec 4204 4261 783
+ 4258 3552
+ 4265 69
+ 4266 3541
+ 586 4267
= 4268 1
= 1 582
= 582 2
= 581 1
+ 0 3547
+ 0 563
= 4274 2
refl 4273
law 4276
subst 4275 3547 3565 3780 4277
+ 1 563
= 581 4279
refl 4182
law 4281
subst 4280 149 0 844 4282
subst 4272 4273 3568 4278 4283
subst 4272 3568 3565 3569 4284
refl 4183
law 4286
subst 4271 4182 3565 4285 4287
subst 4196 3568 3565 3569 4288
subst 4270 4183 3565 4289 4287
+ 0 4261
+ 0 4267
= 4292 2
= 4267 1
+ 51 3797
+ 4295 3798
+ 51 3802
+ 4297 3558
= 4298 1
+ 51 3799
+ 51 3803
= 4301 1268
refl 4300
law 4303
subst 4302 3799 3564 3947 4304
+ 4297 1
+ 51 3942
= 4306 4307
spec 1291 3797 1292
spec 4308 3798 4309
subst 4299 4300 3565 4305 4310
+ 4295 3544
+ 4297 3541
= 4313 4306
refl 4312
law 4315
subst 4314 3544 3798 3977 4316
= 4267 3981
= 4266 1
+ 51 3986
+ 4320 64
+ 51 3990
+ 4322 3576
= 4323 1
+ 51 3987
+ 51 3991
= 4326 1268
refl 4325
law 4328
subst 4327 3987 3797 4047 4329
+ 4322 1
+ 51 4042
= 4331 4332
spec 1291 3986 1292
spec 4333 64 4334
subst 4324 4325 4295 4330 4335
+ 4320 59
+ 4322 69
= 4338 4331
refl 4337
law 4340
subst 4339 59 64 3708 4341
= 4266 3712
= 4265 1
+ 51 4056
+ 4345 3558
+ 4345 3577
= 4347 1
+ 51 4057
+ 51 4058
= 4350 1268
refl 4349
law 4352
subst 4351 4057 3986 4074 4353
+ 4345 1
+ 51 4069
= 4355 4356
spec 1291 4056 1292
spec 4357 3558 4358
subst 4348 4349 4320 4354 4359
+ 4345 3541
+ 4345 3552
= 4362 4355
refl 4361
law 4364
subst 4363 3541 3558 4102 4365
= 4265 4106
= 4258 1
+ 4056 51
= 4369 1
+ 51 4109
= 4371 1268
refl 4371
law 4373
subst 4372 4109 4056 4110 4374
spec 4071 51 4072
subst 4370 4371 4345 4375 4376
s 4056
= 1 4369
+ 4056 0
s 4380
= 4381 129
add0 4056
law 4383
refl 4381
law 4385
subst 4382 4380 4056 4384 4386
addS 4056 0
law 4388
subst 4370 4381 4378 4387 4389
refl 4369
law 4391
subst 4379 4369 4378 4390 4392
= 4258 129
refl 4258
law 4395
subst 4394 3540 4056 4133 4396
subst 4368 4378 4369 4393 4397
subst 4368 4369 4345 4377 4398
refl 4259
law 4400
subst 4367 4258 4345 4399 4401
subst 4344 4361 4346 4366 4402
subst 4344 4346 4320 4360 4403
refl 4260
law 4405
subst 4343 4259 4320 4404 4406
subst 4319 4337 4321 4342 4407
subst 4319 4321 4295 4336 4408
refl 4261
law 4410
subst 4318 4260 4295 4409 4411
subst 4294 4312 4296 4317 4412
subst 4294 4296 3565 4311 4413
refl 4291
law 4415
subst 4293 4261 3565 4414 4416
+ 1 4267
= 4268 4418
= 586 1
= 586 2
= 585 1
= 585 1474
refl 4184
law 4424
subst 4423 2886 0 3045 4425
subst 4422 1468 158 1473 4426
subst 4422 158 0 838 4427
refl 4185
law 4429
subst 4421 4184 0 4428 4430
subst 4420 158 0 838 4431
refl 4262
law 4433
subst 4419 4185 0 4432 4434
subst 4269 4291 3568 4417 4435
subst 4269 3568 3565 3569 4436
subst 4269 3565 4183 4290 4437
mp 4263 4264 4438
intro 4439
mp 4206 4257 4440
mp 4186 4201 4441
intro 4442
mp 590 4443 783
intro 4444
dne 4445
intro 4446
mp 597 783 4447
mp 594 783 3190
intro 4449
dne 4450
mp 507 3187 4451
intro 4452
mp 591 783 2422
intro 4454
dne 4455
mp 269 2419 4456
intro 4457
mp 592 4458 783
intro 4459
dne 4460
intro 4461
mp 593 783 4462
mp 595 4453 4463
intro 4464
mp 596 4465 783
intro 4466
dne 4467
intro 4468
mp 598 4448 4469
intro 4470
mp 601 783 4471
= 2890 2888
+ 2892 149
+ 0 4474
s 4475
+ 4476 1
= 4477 5
imp 4478 83
all 4479
imp 4480 83
imp 3062 83
imp 4481 4482
spec 125 2890 783
spec 4483 2888 4484
mp 607 4485 783
+ 4475 1
= 4487 5
imp 4488 83
all 4489
imp 4490 83
= 8 4475
imp 4492 83
all 4493
imp 4494 83
imp 4495 3062
imp 4491 4496
spec 146 2890 783
spec 4497 2888 4498
= 2907 602
imp 4500 83
all 4501
imp 4502 83
= 4487 4476
imp 4504 83
all 4505
imp 4506 83
imp 4481 4491
imp 4507 4508
+ 2943 149
+ 0 4510
+ 4511 1
= 4512 17
imp 4513 83
all 4514
imp 4515 83
= 4512 5
imp 4517 83
all 4518
imp 4519 83
imp 92 4520
imp 4516 4521
all 4522
s 2890
spec 109 2890 783
spec 4523 4524 4525
spec 4509 2888 4526
spec 86 2890 783
mp 4503 4527 4528
mp 607 4529 783
mp 2911 4499 4530
+ 2888 0
= 4532 2890
spec 2914 0 783
+ 484 0
= 4535 1
= 1 488
subst 4537 2890 0 3074 3072
= 4535 860
refl 4532
law 4540
subst 4539 2888 0 3059 4541
subst 4536 158 0 838 4542
subst 4536 0 2890 4538 4543
mp 4533 4534 4544
intro 4545
mp 2916 4531 4546
mp 4473 4486 4547
intro 4548
mp 607 4549 783
intro 4550
dne 4551
intro 4552
mp 624 783 4553
mp 621 783 946
intro 4555
dne 4556
mp 164 943 4557
intro 4558
= 231 158
s 2382
+ 4561 1
= 4562 5
imp 4563 83
all 4564
imp 4565 83
imp 3220 83
imp 4566 4567
spec 125 231 783
spec 4568 158 4569
mp 613 4570 783
= 888 493
imp 4572 83
all 4573
imp 4574 83
= 2359 158
imp 4576 83
all 4577
imp 4578 83
= 8 2382
imp 4580 83
all 4581
imp 4582 83
imp 4583 3220
imp 2391 4584
spec 146 231 783
spec 4585 158 4586
= 2383 4561
imp 4588 83
all 4589
imp 4590 83
imp 4566 2391
imp 4591 4592
+ 0 2942
+ 4594 1
= 4595 17
imp 4596 83
all 4597
imp 4598 83
= 4595 5
imp 4600 83
all 4601
imp 4602 83
imp 92 4603
imp 4599 4604
all 4605
spec 109 231 783
spec 4606 264 4607
spec 4593 158 4608
spec 86 231 783
mp 2379 4609 4610
mp 613 4611 783
mp 4579 4587 4612
= 2406 231
spec 4573 2251 783
subst 3149 2069 231 3226 3181
mp 4614 4615 4616
intro 4617
mp 4575 4613 4618
mp 4560 4571 4619
intro 4620
mp 613 783 783
intro 4622
intro 4623
mp 614 783 4624
intro 4625
dne 4626
mp 613 4621 4627
intro 4628
mp 615 4629 783
intro 4630
dne 4631
intro 4632
mp 616 783 4633
mp 622 4559 4634
intro 4635
mp 623 4636 783
intro 4637
dne 4638
intro 4639
mp 625 4554 4640
intro 4641
mp 628 783 4642
= 3253 3248
+ 3375 149
+ 0 4645
s 4646
+ 4647 1
= 4648 5
imp 4649 83
all 4650
imp 4651 83
imp 3259 83
imp 4652 4653
spec 125 3253 783
spec 4654 3248 4655
mp 634 4656 783
+ 517 1
= 4658 522
imp 4659 83
all 4660
imp 4661 83
+ 522 1
= 4663 517
imp 4664 83
all 4665
imp 4666 83
+ 4646 1
= 4668 5
imp 4669 83
all 4670
imp 4671 83
= 8 4646
imp 4673 83
all 4674
imp 4675 83
imp 4676 3259
imp 4672 4677
spec 146 3253 783
spec 4678 3248 4679
= 4663 629
imp 4681 83
all 4682
imp 4683 83
= 4668 4647
imp 4685 83
all 4686
imp 4687 83
imp 4652 4672
imp 4688 4689
+ 3423 149
+ 0 4691
+ 4692 1
= 4693 17
imp 4694 83
all 4695
imp 4696 83
= 4693 5
imp 4698 83
all 4699
imp 4700 83
imp 92 4701
imp 4697 4702
all 4703
s 3253
spec 109 3253 783
spec 4704 4705 4706
spec 4690 3248 4707
spec 86 3253 783
mp 4684 4708 4709
mp 634 4710 783
mp 4667 4680 4711
+ 3248 2251
= 4713 3253
spec 4660 2251 783
+ 517 3147
= 4716 1
= 4716 3175
refl 4713
law 4719
subst 4718 3248 0 3356 4720
subst 4717 2276 3160 3174 4721
subst 4717 3160 2069 3161 4722
subst 4717 2069 3253 3341 4723
mp 4714 4715 4724
intro 4725
mp 4662 4712 4726
mp 4644 4657 4727
intro 4728
mp 634 4729 783
intro 4730
dne 4731
intro 4732
mp 641 783 4733
mp 638 783 1710
intro 4735
dne 4736
mp 180 1707 4737
intro 4738
mp 635 783 4624
intro 4740
dne 4741
mp 613 4621 4742
intro 4743
mp 636 4744 783
intro 4745
dne 4746
intro 4747
mp 637 783 4748
mp 639 4739 4749
intro 4750
mp 640 4751 783
intro 4752
dne 4753
intro 4754
mp 642 4734 4755
intro 4756
mp 645 783 4757
= 2019 240
spec 618 1275 783
subst 3218 2069 240 3159 3231
mp 4759 4760 4761
intro 4762
mp 620 783 4763
mp 211 4764 2630
intro 4765
intro 4766
intro 4767
mp 658 783 4768
s 3373
+ 4770 1275
= 4771 3371
spec 649 1275 783
+ 646 2984
= 4774 1
= 4774 3227
= 646 129
refl 4770
law 4778
subst 4777 3373 0 3485 4779
refl 4771
law 4781
subst 4776 4770 51 4780 4782
subst 4775 2069 3371 3471 4783
mp 4772 4773 4784
intro 4785
intro 4786
mp 659 4769 4787
intro 4788
mp 662 783 4789
= 3549 3538
+ 4187 149
+ 0 4792
s 4793
+ 4794 1
= 4795 5
imp 4796 83
all 4797
imp 4798 83
imp 3567 83
imp 4799 4800
spec 125 3549 783
spec 4801 3538 4802
mp 668 4803 783
+ 560 1
= 4805 565
imp 4806 83
all 4807
imp 4808 83
+ 565 1
= 4810 560
imp 4811 83
all 4812
imp 4813 83
+ 4793 1
= 4815 5
imp 4816 83
all 4817
imp 4818 83
= 8 4793
imp 4820 83
all 4821
imp 4822 83
imp 4823 3567
imp 4819 4824
spec 146 3549 783
spec 4825 3538 4826
= 4810 663
imp 4828 83
all 4829
imp 4830 83
= 4815 4794
imp 4832 83
all 4833
imp 4834 83
imp 4799 4819
imp 4835 4836
+ 4235 149
+ 0 4838
+ 4839 1
= 4840 17
imp 4841 83
all 4842
imp 4843 83
= 4840 5
imp 4845 83
all 4846
imp 4847 83
imp 92 4848
imp 4844 4849
all 4850
s 3549
spec 109 3549 783
spec 4851 4852 4853
spec 4837 3538 4854
spec 86 3549 783
mp 4831 4855 4856
mp 668 4857 783
mp 4814 4827 4858
+ 3538 4261
= 4860 3549
spec 4807 4261 783
+ 560 4267
= 4863 1
= 4863 4418
refl 4860
law 4866
subst 4865 3538 0 4167 4867
subst 4864 4291 3568 4417 4868
subst 4864 3568 3565 3569 4869
subst 4864 3565 3549 3790 4870
mp 4861 4862 4871
intro 4872
mp 4809 4859 4873
mp 4791 4804 4874
intro 4875
mp 668 4876 783
intro 4877
dne 4878
intro 4879
mp 675 783 4880
mp 672 783 2830
intro 4882
dne 4883
mp 246 2827 4884
intro 4885
mp 669 783 4624
intro 4887
dne 4888
mp 613 4621 4889
intro 4890
mp 670 4891 783
intro 4892
dne 4893
intro 4894
mp 671 783 4895
mp 673 4886 4896
intro 4897
mp 674 4898 783
intro 4899
dne 4900
intro 4901
mp 676 4881 4902
intro 4903
mp 679 783 4904
mp 277 4764 2859
intro 4906
intro 4907
intro 4908
mp 692 783 4909
s 4185
+ 4911 3545
= 4912 4183
spec 683 3545 783
+ 680 3555
= 4915 1
= 4915 4152
= 680 129
refl 4911
law 4919
subst 4918 4185 0 4432 4920
refl 4912
law 4922
subst 4917 4911 51 4921 4923
subst 4916 3791 3565 4151 4924
subst 4916 3565 4183 4290 4925
mp 4913 4914 4926
intro 4927
intro 4928
mp 693 4910 4929
intro 4930
mp 696 4905 4931
intro 4932
mp 699 4790 4933
intro 4934
mp 702 4758 4935
intro 4936
mp 705 4643 4937
intro 4938
mp 708 4472 4939
intro 4940
mp 711 4181 4941
intro 4942
mp 714 3525 4943
intro 4944
mp 717 3369 4945
intro 4946
mp 720 3214 4947
intro 4948
mp 723 2885 4949
intro 4950
mp 726 2854 4951
intro 4952
mp 729 2656 4953
intro 4954
mp 732 2625 4955
intro 4956
mp 735 2529 4957
intro 4958
mp 738 2441 4959
intro 4960
mp 741 2169 4961
intro 4962
mp 744 2014 4963
intro 4964
mp 747 1821 4965
intro 4966
mp 750 1734 4967
intro 4968
mp 753 1525 4969
intro 4970
mp 756 1392 4971
intro 4972
mp 759 1184 4973
intro 4974
mp 762 1072 4975
intro 4976
mp 765 965 4977
intro 4978
gen 4979
gen 4980
intro 4981
= 118 17
imp 4983 83
all 4984
imp 4985 83
spec 115 5 783
+ 1233 1
= 4988 17
imp 4989 83
all 4990
imp 4991 83
= 4988 5
imp 4993 83
all 4994
imp 4995 83
imp 92 4996
imp 4992 4997
+ 2941 1
= 4999 17
imp 5000 83
all 5001
imp 5002 83
= 4999 5
imp 5004 83
all 5005
imp 5006 83
imp 92 5007
imp 5003 5008
all 5009
spec 109 6 783
spec 5010 1 5011
spec 4998 5 5012
= 17 1
imp 5014 83
imp 5015 4996
imp 105 5016
spec 138 5 783
spec 5017 1 5018
mp 92 5019 783
mp 123 5020 783
mp 122 5013 5021
mp 143 5022 783
mp 4986 4987 5023
intro 5024
dne 5025
intro 5026
intro 5027
gen 5028
gen 5029
mp 147 4982 5030
intro 5031
spec 134 1 783
mp 128 5033 783
= 4999 96
imp 5035 83
all 5036
imp 5037 83
spec 5036 1 783
+ 2941 5
= 5040 1
= 1 96
+ 2940 17
= 1 5043
refl 3897
law 5045
subst 5044 3897 17 783 5046
refl 17
law 5048
subst 5042 17 3897 5047 5049
+ 2940 1
= 5040 5051
= 1 17
refl 5
law 5054
subst 5053 5 129 783 5055
+ 1 96
+ 51 5057
+ 96 129
+ 2940 6
= 1 5060
= 5060 1
+ 96 1268
+ 2940 1275
= 5064 1
+ 51 97
+ 2940 5
+ 51 5067
= 5068 1268
+ 1 2940
= 5051 5070
spec 15 96 783
spec 5071 1 5072
refl 5066
law 5074
subst 5069 97 5057 5073 5075
+ 2940 1268
+ 51 5051
= 5077 5078
v n5
+ 5080 8
+ 5080 1
+ 5 5082
= 5081 5083
all 5084
spec 34 96 783
spec 5085 51 5086
spec 5079 1 5087
subst 5065 5066 5058 5076 5088
= 5060 5051
refl 5059
law 5091
subst 5090 129 1268 1333 5092
subst 5062 5063 5058 5089 5093
subst 5061 5059 5058 5094 5092
+ 51 96
+ 5096 1
+ 51 2940
+ 5098 5
= 5099 1
+ 5098 1
= 5101 5078
spec 1291 96 1292
spec 5102 1 5103
subst 5100 5066 5058 5076 5104
= 5040 13
= 2941 1
+ 96 51
spec 5071 51 5072
+ 2940 51
= 1 5110
= 5110 1
+ 96 0
s 5113
+ 2940 0
s 5115
= 5116 129
add0 96
law 5118
refl 5114
law 5120
subst 5117 5113 96 5119 5121
addS 96 0
law 5123
subst 5112 5114 1233 5122 5124
refl 5108
law 5126
subst 5111 5108 1233 5125 5127
subst 5107 5108 5096 5109 5128
refl 4988
law 5130
subst 5106 1233 5096 5129 5131
subst 5041 5097 5058 5105 5132
subst 5041 5058 5059 5095 5133
subst 5052 129 5 5056 5134
subst 5041 3897 17 5050 5135
mp 4989 5039 5136
intro 5137
mp 5038 783 5138
intro 5139
gen 5140
mp 132 5034 5141
intro 5142
dne 5143
mp 4992 783 5144
intro 5145
= 96 1
= 96 97
= 1 5
refl 1
law 5150
subst 5149 1 0 783 5151
= 1 5113
add0 17
law 5154
refl 3022
law 5156
subst 5153 3022 17 5155 5157
subst 5148 0 1 5152 5158
subst 5147 25 5 783 5159
mp 37 783 5160
intro 5161
dne 5162
mp 4992 783 5163
intro 5164
mp 128 5146 5165
intro 5166
dne 5167
mp 4992 783 5168
intro 5169
gen 5170
mp 91 783 5171
intro 5172
dne 5173
intro 5174
intro 5175
gen 5176
gen 5177
mp 139 5032 5178
intro 5179
= 129 0
imp 5181 83
= 6 129
imp 5183 83
all 5184
imp 5185 83
imp 5182 5186
imp 134 5187
all 5188
= 0 0
imp 5190 83
= 0 129
imp 5192 83
all 5193
imp 5194 83
imp 5191 5195
ind 134
refl 0
law 5198
mp 5190 783 5199
intro 5200
dne 5201
intro 5202
mp 5196 5197 5203
= 129 129
spec 5184 1 783
refl 129
law 5207
mp 5205 5206 5208
intro 5209
intro 5210
intro 5211
gen 5212
mp 5189 5204 5213
mp 135 5180 5214
intro 5215
mp 122 5013 783
spec 94 1 783
spec 93 5 5218
subst 5053 5 1 783 5055
mp 5149 5219 5220
mp 143 5217 5221
mp 4986 4987 5222
intro 5223
intro 5224
gen 5225
gen 5226
mp 126 5216 5227
intro 5228
nz 1
law 5230
+ 5 129
= 5232 1319
+ 1 6
= 5234 860
= 6 0
imp 5235 5236
+ 1 117
= 5238 13
= 117 5
imp 5239 5240
all 5241
spec 46 129 783
spec 5242 0 5243
spec 5237 5 5244
+ 17 6
= 5246 1
+ 117 5
= 5248 1
= 1 3022
refl 1319
law 5251
subst 5250 1319 5 3026 5252
subst 5249 5 1319 5253 783
+ 51 13
= 1 5248
+ 2984 5
= 5257 1
+ 51 18
= 5259 1268
refl 1289
law 5261
subst 5260 8 13 3885 5262
spec 2998 1 2999
subst 5258 1289 5255 5263 5264
= 5248 13
refl 7
law 5267
subst 5266 6 1275 3036 5268
subst 5249 1288 5255 5265 5269
subst 5256 7 5255 5270 5268
+ 17 1275
= 5272 1
+ 17 1268
= 5274 2997
spec 3684 51 3685
spec 5275 1 5276
subst 5273 1289 5255 5263 5277
= 5246 25
refl 5232
law 5280
subst 5279 129 1268 1333 5281
subst 5247 3620 5255 5278 5282
subst 5247 5255 7 5271 5283
subst 5247 7 1319 5254 5284
mp 5233 5245 5285
mp 5181 5231 5286
mp 83 783 5287
intro 5288
gen 5289
mp 113 783 5290
intro 5291
dne 5292
intro 5293
gen 5294
mp 116 5229 5295
intro 5296
= 5051 17
imp 5298 83
all 5299
imp 5300 83
= 5082 96
imp 5302 83
all 5303
imp 5304 83
+ 2940 8
= 5306 17
spec 5303 8 783
+ 5080 18
= 5309 1
= 1 5067
refl 97
law 5312
subst 5311 97 17 783 5313
subst 5042 17 97 5314 5049
= 5309 13
= 1 2940
+ 5080 17
= 1 5318
refl 5067
law 5320
subst 5319 5067 96 783 5321
refl 96
law 5323
subst 5317 96 5067 5322 5324
+ 5 2940
+ 1 5326
+ 5067 1
+ 5318 5
= 1 5329
= 5329 1
+ 5326 1
+ 17 5080
+ 5333 5
= 5334 1
+ 5 5070
spec 32 2940 3869
+ 5 5051
+ 5080 5
+ 17 5339
= 5340 25
+ 1 5080
= 5082 5342
spec 15 2940 783
spec 5343 1 5344
refl 5338
law 5346
subst 5341 5051 5070 5345 5347
+ 5333 1
+ 17 5082
= 5349 5350
spec 3900 2940 3901
spec 5351 1 5352
subst 5335 5338 5336 5348 5353
subst 5335 5336 5327 5337 5354
= 5329 13
spec 5343 5 5344
refl 5328
law 5358
subst 5356 5067 5326 5357 5359
subst 5331 5332 5327 5355 5360
subst 5330 5328 5327 5361 5359
+ 2940 13
+ 5080 3860
= 5364 1
+ 1 5067
+ 5 5318
= 5367 8
refl 5366
law 5369
subst 5368 5067 5326 5357 5370
v n6
+ 5372 8
+ 5372 1
+ 5 5374
= 5373 5375
all 5376
spec 34 2940 783
spec 5377 1 5378
spec 5084 5 5379
subst 5365 5366 5327 5371 5380
= 5309 5082
refl 5306
law 5383
subst 5382 8 13 3885 5384
subst 5310 5363 5327 5381 5385
subst 5310 5327 5328 5362 5386
subst 5316 5067 96 5325 5387
subst 5310 97 17 5315 5388
mp 5307 5308 5389
intro 5390
mp 5305 783 5391
intro 5392
gen 5393
mp 100 783 5394
intro 5395
dne 5396
mp 5301 783 5397
intro 5398
gen 5399
mp 100 783 5400
intro 5401
dne 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
mp 110 5297 5408
intro 5409
= 1319 1
spec 90 0 783
= 3022 1
subst 5413 5 1 783 3026
mp 5411 5412 5414
intro 5415
intro 5416
gen 5417
gen 5418
mp 95 5410 5419
intro 5420
= 1278 129
spec 84 51 783
= 1 6
subst 5424 129 1268 1333 5208
subst 1317 1268 129 5425 1284
mp 5422 5423 5426
intro 5427
gen 5428
mp 87 5421 5429
intro 5430
+ 96 17
* 5432 5
= 5433 1
* 1 18
* 5 5432
= 5436 1
+ 3705 64
* 5 96
+ 5439 3576
= 5440 1
+ 70 64
+ 3722 3576
+ 3722 1
= 5443 5444
spec 66 1 783
spec 65 5 5446
refl 5442
law 5448
subst 5445 64 59 5447 5449
+ 1 3576
= 5440 5451
spec 65 17 5446
refl 5438
law 5454
subst 5452 3705 70 5453 5455
subst 5441 5442 77 5450 5456
* 5 97
+ 5439 59
= 5458 5459
spec 74 1 783
spec 73 17 5461
spec 5460 5 5462
subst 5437 5438 77 5457 5463
* 5432 1
* 1 5432
= 5465 5466
spec 66 18 783
spec 5467 1 5468
subst 5434 5435 77 5464 5469
gen 5470
gen 5471
gen 5472
mp 81 5431 5473
intro 5474
* 17 5232
* 17 129
+ 69 5477
= 5476 5478
imp 72 5479
all 5480
* 5 860
* 5 0
+ 59 5483
= 5482 5484
ind 72
* 17 1319
= 5487 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5491 5492
* 17 0
= 1 5494
mul0 5
law 5496
refl 5483
law 5498
subst 5495 5483 0 5497 5499
refl 5490
law 5501
subst 5493 0 5483 5500 5502
= 1 5491
add0 59
law 5505
subst 5504 5490 59 5506 5502
subst 5489 5490 5484 5503 5507
= 5487 70
refl 5482
law 5510
subst 5509 860 1 1323 5511
subst 5488 59 5484 5508 5512
mp 5485 5486 5513
* 96 5246
= 5515 1
* 17 9
s 18
* 96 5518
= 5519 1
+ 68 17
* 96 18
+ 5522 96
= 5523 1
+ 71 17
* 96 17
+ 5526 3722
+ 5527 96
= 5528 1
+ 70 17
+ 69 5530
+ 3722 96
+ 5526 5532
+ 5526 1
= 5533 5534
* 96 6
= 1 5536
mulS 17 1
law 5538
refl 5477
law 5540
subst 5537 5477 5530 5539 5541
refl 5531
law 5543
subst 5535 5530 5477 5542 5544
+ 5527 1
+ 5526 5444
= 5546 5547
* 2940 96
+ 5549 5
+ 5550 1
+ 5549 8
= 5551 5552
all 5553
spec 23 69 783
spec 5554 70 5555
spec 5548 17 5556
subst 5529 5531 5478 5545 5557
= 5523 5057
refl 5521
law 5560
subst 5559 68 71 783 5561
subst 5524 5525 5478 5558 5562
mulS 17 8
law 5564
subst 5520 5521 5478 5563 5565
= 5515 3723
addS 5 1
law 5568
refl 5476
law 5570
subst 5567 5232 9 5569 5571
subst 5516 5517 5478 5566 5572
intro 5573
gen 5574
mp 5481 5514 5575
gen 5576
gen 5577
mp 75 5475 5578
intro 5579
* 5 129
* 129 5
= 5581 5582
imp 65 5583
all 5584
= 2981 48
ind 65
= 5483 1
* 0 5
= 1 5589
spec 49 1 783
refl 48
law 5592
subst 5590 48 0 5591 5593
mul0 1
law 5595
subst 5588 0 48 5594 5596
mp 5586 5587 5597
* 17 6
= 5599 1
+ 59 5
+ 69 17
= 5602 1
* 6 17
= 1 5604
spec 62 1 783
spec 61 5 5606
refl 5582
law 5608
subst 5605 5582 3675 5607 5609
= 5602 42
refl 5601
law 5612
subst 5611 59 64 783 5613
subst 5603 3675 5582 5610 5614
mulS 5 1
law 5616
subst 5600 5601 5582 5615 5617
intro 5618
gen 5619
mp 5585 5598 5620
gen 5621
mp 67 5580 5622
intro 5623
* 6 129
+ 5581 129
= 5625 5626
imp 61 5627
all 5628
* 129 0
+ 2981 0
= 5630 5631
ind 61
* 6 0
= 5634 1
= 0 1
+ 5483 0
= 1 5637
add0 2981
law 5639
refl 5631
law 5641
subst 5638 5631 2981 5640 5642
= 1 5483
refl 2981
law 5645
subst 5644 2981 0 5596 5646
subst 5636 2981 5631 5643 5647
mul0 129
law 5649
subst 5635 0 5631 5648 5650
mp 5632 5633 5651
* 117 6
= 5653 1
+ 58 6
* 117 5
+ 5656 117
= 5657 1
+ 60 6
+ 69 5
+ 5660 117
= 5661 1
+ 60 5
s 5663
+ 5660 17
s 5665
= 5666 1
+ 5601 1
s 5668
+ 5602 5
s 5670
= 5671 1
+ 5601 129
+ 5602 6
= 5674 5234
= 1 5599
refl 5581
law 5677
subst 5676 5581 5601 5617 5678
refl 5673
law 5680
subst 5675 5601 5581 5679 5681
= 1 5674
addS 5601 1
law 5684
subst 5683 5673 5669 5685 5681
subst 5672 5673 5626 5682 5686
= 5666 129
+ 5660 1
+ 5492 5
= 5689 5690
+ 5526 5
+ 5692 1
+ 5534 5
= 5693 5694
all 5695
spec 29 59 783
spec 5696 1 5697
spec 5691 5 5698
refl 5664
law 5700
subst 5688 5663 5668 5699 5701
subst 5667 5669 5626 5687 5702
addS 60 5
law 5704
subst 5662 5664 5626 5703 5705
= 5657 5238
refl 5655
law 5708
subst 5707 58 60 783 5709
subst 5658 5659 5626 5706 5710
mulS 6 1
law 5712
subst 5654 5655 5626 5711 5713
intro 5714
gen 5715
mp 5629 5652 5716
gen 5717
mp 63 5624 5718
intro 5719
* 51 129
= 5721 129
imp 56 5722
all 5723
= 287 0
ind 56
mp 5725 5726 1589
* 51 6
= 5728 1
+ 55 51
+ 2091 51
= 5731 1
+ 55 0
s 5733
+ 2091 0
s 5735
= 5736 1
s 55
s 2091
= 5739 129
refl 5738
law 5741
subst 5740 55 1 783 5742
= 5736 129
add0 55
law 5745
refl 5734
law 5747
subst 5744 5733 55 5746 5748
subst 5737 5738 129 5743 5749
addS 55 0
law 5751
subst 5732 5734 129 5750 5752
mulS 51 1
law 5754
subst 5729 5730 129 5753 5755
intro 5756
gen 5757
mp 5724 5727 5758
mp 57 5720 5759
intro 5760
= 3283 1
+ 2981 1
+ 5483 5
= 5764 1
spec 3 1 783
= 5764 13
refl 5763
law 5768
subst 5767 2981 0 5596 5769
subst 5765 2 1 5766 5770
mulS 1 0
law 5772
subst 5762 5763 1 5771 5773
gen 5774
mp 54 5761 5775
intro 5776
* 0 129
= 5778 0
imp 49 5779
all 5780
= 149 0
ind 49
mp 5782 5783 844
* 0 6
= 5785 1
+ 48 0
+ 5589 0
= 5788 1
add0 48
law 5790
subst 5789 48 0 783 5791
mulS 0 1
law 5793
subst 5786 5787 0 5792 5794
intro 5795
gen 5796
mp 5781 5784 5797
mp 50 5777 5798
intro 5799
= 97 25
= 96 17
imp 5801 5802
= 5051 8
= 2940 5
imp 5804 5805
all 5806
spec 40 17 783
spec 5807 5 5808
spec 5803 1 5809
= 3897 1
+ 5 96
= 5812 1
spec 14 5 1283
subst 5813 13 8 5814 783
= 97 5057
spec 15 17 783
spec 5816 1 5817
subst 5811 42 8 5815 5818
mp 36 5810 5819
intro 5820
gen 5821
gen 5822
gen 5823
mp 47 5800 5824
intro 5825
+ 17 129
= 5827 5232
imp 5828 37
imp 38 5829
all 5830
= 1319 860
imp 5832 88
ind 38
subst 5413 860 1 1323 783
subst 5014 1319 1 5835 5253
intro 5836
mp 5833 5834 5837
s 25
= 5839 9
inj 25 8
law 5841
s 3897
= 5843 1
+ 96 6
= 5845 1
subst 5846 5232 9 5569 783
= 1 5845
addS 17 1
law 5849
refl 5827
law 5851
subst 5848 5827 5839 5850 5852
subst 5844 5827 9 5847 5853
mp 5840 5842 5854
mp 36 783 5855
intro 5856
intro 5857
gen 5858
mp 5831 5838 5859
gen 5860
gen 5861
mp 41 5826 5862
intro 5863
+ 96 18
= 5865 1
+ 5432 5
= 5867 1
+ 3860 1
+ 17 96
+ 5870 1
+ 17 97
= 5871 5872
spec 3900 17 3901
spec 5873 1 5874
= 5867 13
spec 5816 5 5817
refl 19
law 5878
subst 5876 18 3860 5877 5879
subst 5868 5869 31 5875 5880
= 1 5867
+ 5432 1
+ 96 25
= 5883 5884
= 5328 5306
all 5886
spec 23 17 783
spec 5887 5 5888
spec 5885 1 5889
subst 5882 19 20 5890 5879
subst 5866 19 31 5881 5891
gen 5892
gen 5893
gen 5894
mp 35 5864 5895
intro 5896
+ 17 13
+ 3897 17
= 1 5899
spec 5887 1 5888
spec 3899 5 5901
refl 26
law 5903
subst 5900 26 5898 5902 5904
= 5865 97
refl 20
law 5907
subst 5906 8 13 3885 5908
subst 5866 5898 26 5905 5909
subst 5868 20 26 5910 5890
gen 5911
gen 5912
gen 5913
mp 30 5897 5914
intro 5915
+ 18 129
+ 17 5232
= 5917 5918
imp 21 5919
all 5920
+ 8 0
+ 5 860
= 5922 5923
ind 21
+ 18 0
= 5926 1
= 18 25
= 1 1319
refl 860
law 5930
subst 5929 860 1 1323 5931
refl 8
law 5933
subst 5928 1 860 5932 5934
add0 8
law 5936
subst 5927 8 5923 5935 5937
mp 5924 5925 5938
+ 5432 6
= 5940 1
s 19
s 5867
= 5943 1
s 20
s 5865
= 5946 1
+ 17 9
+ 96 5518
= 5949 97
= 1 5246
subst 5951 5232 9 5569 5281
refl 5948
law 5953
subst 5950 9 5232 5952 5954
= 1 5949
addS 17 8
law 5957
subst 5956 5948 5945 5958 5954
subst 5947 5948 5918 5955 5959
= 5943 129
refl 5942
law 5962
subst 5961 19 20 783 5963
subst 5944 5945 5918 5960 5964
addS 18 1
law 5966
subst 5941 5942 5918 5965 5967
intro 5968
gen 5969
mp 5921 5939 5970
gen 5971
gen 5972
mp 24 5916 5973
intro 5974
+ 129 5
= 5232 5976
imp 14 5977
all 5978
= 860 2
ind 14
+ 0 5
= 1 5982
refl 2
law 5984
subst 5983 2 1 5766 5985
subst 5411 1 2 5986 1323
mp 5980 5981 5987
= 5518 1
s 13
+ 6 17
= 1 5991
spec 11 1 783
spec 10 5 5993
refl 5976
law 5995
subst 5992 5976 5990 5994 5996
= 5518 129
refl 9
law 5999
subst 5998 8 13 783 6000
subst 5989 5990 5976 5997 6001
subst 5247 9 5976 6002 5569
intro 6003
gen 6004
mp 5979 5988 6005
gen 6006
mp 16 5975 6007
intro 6008
+ 6 129
s 5232
= 6010 6011
imp 10 6012
all 6013
+ 129 0
= 6015 1318
ind 10
+ 6 0
= 6018 1
subst 5183 1 860 5932 5208
add0 129
law 6021
subst 6019 129 1318 6020 6022
mp 6016 6017 6023
+ 117 6
= 6025 1
s 7
s 5248
= 6028 1
s 9
s 5518
= 6031 129
refl 6030
law 6033
subst 6032 9 5232 5952 6034
= 6028 129
refl 6027
law 6037
subst 6036 7 9 783 6038
subst 6029 6030 6011 6035 6039
addS 6 1
law 6041
subst 6026 6027 6011 6040 6042
intro 6043
gen 6044
mp 6014 6024 6045
gen 6046
mp 12 6009 6047
intro 6048
+ 0 129
= 6050 129
imp 3 6051
all 6052
= 158 0
ind 3
mp 6054 6055 838
+ 0 6
= 6057 1
s 2
s 5982
= 6060 129
refl 6059
law 6062
subst 6061 2 1 783 6063
addS 0 1
law 6065
subst 6058 6059 129 6064 6066
intro 6067
gen 6068
mp 6053 6056 6069
mp 4 6049 6070"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ (((∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((Nat.succ (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))))))))))))))))))))))))))))))))) :=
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
