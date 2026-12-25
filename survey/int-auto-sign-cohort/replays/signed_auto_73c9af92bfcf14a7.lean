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
imp 19 6
imp 21 10
imp 20 22
imp 23 10
* 0 4
+ 25 1
+ 26 0
+ 26 4
= 27 28
+ 4 0
= 30 8
imp 31 10
imp 9 32
imp 33 10
imp 34 10
+ 4 4
= 36 7
imp 37 10
imp 15 38
imp 39 10
imp 35 40
imp 29 41
imp 41 29
imp 43 10
imp 42 44
imp 45 10
+ 1 25
+ 47 0
+ 47 4
= 48 49
= 7 36
imp 51 10
imp 9 52
imp 53 10
imp 54 10
= 8 30
imp 56 10
imp 15 57
imp 58 10
imp 55 59
imp 50 60
imp 60 50
imp 62 10
imp 61 63
imp 64 10
v n0
s 66
s 67
* 0 68
+ 69 1
+ 70 0
+ 70 4
= 71 72
+ 68 0
= 74 8
imp 75 10
imp 9 76
imp 77 10
imp 78 10
+ 68 4
= 80 7
imp 81 10
imp 15 82
imp 83 10
imp 79 84
imp 73 85
imp 85 73
imp 87 10
imp 86 88
imp 89 10
+ 1 69
+ 91 0
+ 91 4
= 92 93
= 7 80
imp 95 10
imp 9 96
imp 97 10
imp 98 10
= 8 74
imp 100 10
imp 15 101
imp 102 10
imp 99 103
imp 94 104
imp 104 94
imp 106 10
imp 105 107
imp 108 10
* 4 0
+ 110 1
+ 111 0
+ 1 110
+ 113 4
= 112 114
imp 31 11
imp 116 10
imp 117 10
imp 37 16
imp 119 10
imp 118 120
imp 115 121
imp 121 115
imp 123 10
imp 122 124
imp 125 10
* 4 4
+ 127 1
+ 128 0
+ 25 110
+ 130 4
= 129 131
imp 31 32
imp 133 10
imp 134 10
imp 37 38
imp 136 10
imp 135 137
imp 132 138
imp 138 132
imp 140 10
imp 139 141
imp 142 10
+ 110 25
+ 144 0
+ 1 127
+ 146 4
= 145 147
imp 31 52
imp 149 10
imp 150 10
imp 37 57
imp 152 10
imp 151 153
imp 148 154
imp 154 148
imp 156 10
imp 155 157
imp 158 10
* 4 68
+ 160 1
+ 161 0
+ 69 110
+ 163 4
= 162 164
imp 31 76
imp 166 10
imp 167 10
imp 37 82
imp 169 10
imp 168 170
imp 165 171
imp 171 165
imp 173 10
imp 172 174
imp 175 10
+ 110 69
+ 177 0
+ 1 160
+ 179 4
= 178 180
imp 31 96
imp 182 10
imp 183 10
imp 37 101
imp 185 10
imp 184 186
imp 181 187
imp 187 181
imp 189 10
imp 188 190
imp 191 10
+ 113 0
+ 111 4
= 193 194
imp 51 11
imp 196 10
imp 197 10
imp 56 16
imp 199 10
imp 198 200
imp 195 201
imp 201 195
imp 203 10
imp 202 204
imp 205 10
+ 130 0
+ 128 4
= 207 208
imp 51 32
imp 210 10
imp 211 10
imp 56 38
imp 213 10
imp 212 214
imp 209 215
imp 215 209
imp 217 10
imp 216 218
imp 219 10
+ 146 0
+ 144 4
= 221 222
imp 51 52
imp 224 10
imp 225 10
imp 56 57
imp 227 10
imp 226 228
imp 223 229
imp 229 223
imp 231 10
imp 230 232
imp 233 10
+ 163 0
+ 161 4
= 235 236
imp 51 76
imp 238 10
imp 239 10
imp 56 82
imp 241 10
imp 240 242
imp 237 243
imp 243 237
imp 245 10
imp 244 246
imp 247 10
+ 179 0
+ 177 4
= 249 250
imp 51 96
imp 252 10
imp 253 10
imp 56 101
imp 255 10
imp 254 256
imp 251 257
imp 257 251
imp 259 10
imp 258 260
imp 261 10
v n1
s 263
s 264
* 265 0
+ 266 1
+ 267 0
+ 1 266
+ 269 4
= 268 270
+ 265 0
= 272 8
imp 273 11
imp 274 10
imp 275 10
+ 265 4
= 277 7
imp 278 16
imp 279 10
imp 276 280
imp 271 281
imp 281 271
imp 283 10
imp 282 284
imp 285 10
* 265 4
+ 287 1
+ 288 0
+ 25 266
+ 290 4
= 289 291
imp 273 32
imp 293 10
imp 294 10
imp 278 38
imp 296 10
imp 295 297
imp 292 298
imp 298 292
imp 300 10
imp 299 301
imp 302 10
+ 266 25
+ 304 0
+ 1 287
+ 306 4
= 305 307
imp 273 52
imp 309 10
imp 310 10
imp 278 57
imp 312 10
imp 311 313
imp 308 314
imp 314 308
imp 316 10
imp 315 317
imp 318 10
* 265 68
+ 320 1
+ 321 0
+ 69 266
+ 323 4
= 322 324
imp 273 76
imp 326 10
imp 327 10
imp 278 82
imp 329 10
imp 328 330
imp 325 331
imp 331 325
imp 333 10
imp 332 334
imp 335 10
+ 266 69
+ 337 0
+ 1 320
+ 339 4
= 338 340
imp 273 96
imp 342 10
imp 343 10
imp 278 101
imp 345 10
imp 344 346
imp 341 347
imp 347 341
imp 349 10
imp 348 350
imp 351 10
+ 269 0
+ 267 4
= 353 354
= 7 277
imp 356 11
imp 357 10
imp 358 10
= 8 272
imp 360 16
imp 361 10
imp 359 362
imp 355 363
imp 363 355
imp 365 10
imp 364 366
imp 367 10
+ 290 0
+ 288 4
= 369 370
imp 356 32
imp 372 10
imp 373 10
imp 360 38
imp 375 10
imp 374 376
imp 371 377
imp 377 371
imp 379 10
imp 378 380
imp 381 10
+ 306 0
+ 304 4
= 383 384
imp 356 52
imp 386 10
imp 387 10
imp 360 57
imp 389 10
imp 388 390
imp 385 391
imp 391 385
imp 393 10
imp 392 394
imp 395 10
+ 323 0
+ 321 4
= 397 398
imp 356 76
imp 400 10
imp 401 10
imp 360 82
imp 403 10
imp 402 404
imp 399 405
imp 405 399
imp 407 10
imp 406 408
imp 409 10
+ 339 0
+ 337 4
= 411 412
imp 356 96
imp 414 10
imp 415 10
imp 360 101
imp 417 10
imp 416 418
imp 413 419
imp 419 413
imp 421 10
imp 420 422
imp 423 10
imp 424 10
imp 410 425
imp 426 10
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 382 431
imp 432 10
imp 433 10
imp 368 434
imp 435 10
imp 436 10
imp 352 437
imp 438 10
imp 439 10
imp 336 440
imp 441 10
imp 442 10
imp 319 443
imp 444 10
imp 445 10
imp 303 446
imp 447 10
imp 448 10
imp 286 449
imp 450 10
imp 451 10
imp 262 452
imp 453 10
imp 454 10
imp 248 455
imp 456 10
imp 457 10
imp 234 458
imp 459 10
imp 460 10
imp 220 461
imp 462 10
imp 463 10
imp 206 464
imp 465 10
imp 466 10
imp 192 467
imp 468 10
imp 469 10
imp 176 470
imp 471 10
imp 472 10
imp 159 473
imp 474 10
imp 475 10
imp 143 476
imp 477 10
imp 478 10
imp 126 479
imp 480 10
imp 481 10
imp 109 482
imp 483 10
imp 484 10
imp 90 485
imp 486 10
imp 487 10
imp 65 488
imp 489 10
imp 490 10
imp 46 491
imp 492 10
imp 493 10
imp 24 494
imp 495 10
all 496
all 497"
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
imp 143 127
imp 145 84
imp 144 146
imp 147 84
+ 123 122
+ 149 0
+ 149 51
= 150 151
= 128 138
imp 153 84
imp 130 154
imp 155 84
imp 156 84
= 129 131
imp 158 84
imp 137 159
imp 160 84
imp 157 161
imp 152 162
imp 162 152
imp 164 84
imp 163 165
imp 166 84
s 1
s 168
* 0 169
+ 170 123
+ 171 0
+ 171 51
= 172 173
+ 169 0
= 175 129
imp 176 84
imp 130 177
imp 178 84
imp 179 84
+ 169 51
= 181 128
imp 182 84
imp 137 183
imp 184 84
imp 180 185
imp 174 186
imp 186 174
imp 188 84
imp 187 189
imp 190 84
+ 123 170
+ 192 0
+ 192 51
= 193 194
= 128 181
imp 196 84
imp 130 197
imp 198 84
imp 199 84
= 129 175
imp 201 84
imp 137 202
imp 203 84
imp 200 204
imp 195 205
imp 205 195
imp 207 84
imp 206 208
imp 209 84
* 51 0
+ 211 123
+ 212 0
+ 123 211
+ 214 51
= 213 215
imp 130 84
imp 132 217
imp 218 84
imp 219 84
imp 137 84
imp 139 221
imp 222 84
imp 220 223
imp 216 224
imp 224 216
imp 226 84
imp 225 227
imp 228 84
* 51 51
+ 230 123
+ 231 0
+ 122 211
+ 233 51
= 232 234
imp 132 133
imp 236 84
imp 237 84
imp 139 140
imp 239 84
imp 238 240
imp 235 241
imp 241 235
imp 243 84
imp 242 244
imp 245 84
+ 211 122
+ 247 0
+ 123 230
+ 249 51
= 248 250
imp 132 154
imp 252 84
imp 253 84
imp 139 159
imp 255 84
imp 254 256
imp 251 257
imp 257 251
imp 259 84
imp 258 260
imp 261 84
* 51 169
+ 263 123
+ 264 0
+ 170 211
+ 266 51
= 265 267
imp 132 177
imp 269 84
imp 270 84
imp 139 183
imp 272 84
imp 271 273
imp 268 274
imp 274 268
imp 276 84
imp 275 277
imp 278 84
+ 211 170
+ 280 0
+ 123 263
+ 282 51
= 281 283
imp 132 197
imp 285 84
imp 286 84
imp 139 202
imp 288 84
imp 287 289
imp 284 290
imp 290 284
imp 292 84
imp 291 293
imp 294 84
+ 214 0
+ 212 51
= 296 297
imp 153 217
imp 299 84
imp 300 84
imp 158 221
imp 302 84
imp 301 303
imp 298 304
imp 304 298
imp 306 84
imp 305 307
imp 308 84
+ 233 0
+ 231 51
= 310 311
imp 153 133
imp 313 84
imp 314 84
imp 158 140
imp 316 84
imp 315 317
imp 312 318
imp 318 312
imp 320 84
imp 319 321
imp 322 84
+ 249 0
+ 247 51
= 324 325
imp 153 154
imp 327 84
imp 328 84
imp 158 159
imp 330 84
imp 329 331
imp 326 332
imp 332 326
imp 334 84
imp 333 335
imp 336 84
+ 266 0
+ 264 51
= 338 339
imp 153 177
imp 341 84
imp 342 84
imp 158 183
imp 344 84
imp 343 345
imp 340 346
imp 346 340
imp 348 84
imp 347 349
imp 350 84
+ 282 0
+ 280 51
= 352 353
imp 153 197
imp 355 84
imp 356 84
imp 158 202
imp 358 84
imp 357 359
imp 354 360
imp 360 354
imp 362 84
imp 361 363
imp 364 84
s 6
* 366 0
+ 367 123
+ 368 0
+ 123 367
+ 370 51
= 369 371
+ 366 0
= 373 129
imp 374 217
imp 375 84
imp 376 84
+ 366 51
= 378 128
imp 379 221
imp 380 84
imp 377 381
imp 372 382
imp 382 372
imp 384 84
imp 383 385
imp 386 84
* 366 51
+ 388 123
+ 389 0
+ 122 367
+ 391 51
= 390 392
imp 374 133
imp 394 84
imp 395 84
imp 379 140
imp 397 84
imp 396 398
imp 393 399
imp 399 393
imp 401 84
imp 400 402
imp 403 84
+ 367 122
+ 405 0
+ 123 388
+ 407 51
= 406 408
imp 374 154
imp 410 84
imp 411 84
imp 379 159
imp 413 84
imp 412 414
imp 409 415
imp 415 409
imp 417 84
imp 416 418
imp 419 84
* 366 169
+ 421 123
+ 422 0
+ 170 367
+ 424 51
= 423 425
imp 374 177
imp 427 84
imp 428 84
imp 379 183
imp 430 84
imp 429 431
imp 426 432
imp 432 426
imp 434 84
imp 433 435
imp 436 84
+ 367 170
+ 438 0
+ 123 421
+ 440 51
= 439 441
imp 374 197
imp 443 84
imp 444 84
imp 379 202
imp 446 84
imp 445 447
imp 442 448
imp 448 442
imp 450 84
imp 449 451
imp 452 84
+ 370 0
+ 368 51
= 454 455
= 128 378
imp 457 217
imp 458 84
imp 459 84
= 129 373
imp 461 221
imp 462 84
imp 460 463
imp 456 464
imp 464 456
imp 466 84
imp 465 467
imp 468 84
+ 391 0
+ 389 51
= 470 471
imp 457 133
imp 473 84
imp 474 84
imp 461 140
imp 476 84
imp 475 477
imp 472 478
imp 478 472
imp 480 84
imp 479 481
imp 482 84
+ 407 0
+ 405 51
= 484 485
imp 457 154
imp 487 84
imp 488 84
imp 461 159
imp 490 84
imp 489 491
imp 486 492
imp 492 486
imp 494 84
imp 493 495
imp 496 84
+ 424 0
+ 422 51
= 498 499
imp 457 177
imp 501 84
imp 502 84
imp 461 183
imp 504 84
imp 503 505
imp 500 506
imp 506 500
imp 508 84
imp 507 509
imp 510 84
+ 440 0
+ 438 51
= 512 513
imp 457 197
imp 515 84
imp 516 84
imp 461 202
imp 518 84
imp 517 519
imp 514 520
imp 520 514
imp 522 84
imp 521 523
imp 524 84
imp 525 84
imp 511 526
imp 527 84
imp 528 84
imp 497 529
imp 530 84
imp 531 84
imp 483 532
imp 533 84
imp 534 84
imp 469 535
imp 536 84
imp 537 84
imp 453 538
imp 539 84
imp 540 84
imp 437 541
imp 542 84
imp 543 84
imp 420 544
imp 545 84
imp 546 84
imp 404 547
imp 548 84
imp 549 84
imp 387 550
imp 551 84
imp 552 84
imp 365 553
imp 554 84
imp 555 84
imp 351 556
imp 557 84
imp 558 84
imp 337 559
imp 560 84
imp 561 84
imp 323 562
imp 563 84
imp 564 84
imp 309 565
imp 566 84
imp 567 84
imp 295 568
imp 569 84
imp 570 84
imp 279 571
imp 572 84
imp 573 84
imp 262 574
imp 575 84
imp 576 84
imp 246 577
imp 578 84
imp 579 84
imp 229 580
imp 581 84
imp 582 84
imp 210 583
imp 584 84
imp 585 84
imp 191 586
imp 587 84
imp 588 84
imp 167 589
imp 590 84
imp 591 84
imp 148 592
imp 593 84
+ 123 123
+ 595 0
+ 595 51
= 596 597
imp 130 217
imp 599 84
imp 600 84
imp 137 221
imp 602 84
imp 601 603
imp 598 604
imp 604 598
imp 606 84
imp 605 607
imp 608 84
hyp
s 596
+ 611 1
= 612 597
imp 613 84
all 614
imp 615 84
= 612 5
imp 617 84
all 618
imp 619 84
= 596 1
imp 621 84
imp 620 622
spec 120 596 610
spec 623 597 624
+ 611 0
= 626 597
spec 614 0 610
= 626 1
= 1 597
= 597 1
spec 3 51 610
+ 1 51
= 597 633
= 595 1
add0 0
law 636
+ 0 123
= 638 2
mul0 0
law 640
refl 638
law 642
subst 639 123 0 641 643
+ 1 123
= 595 645
refl 595
law 647
subst 646 123 0 641 648
subst 635 638 128 644 649
subst 635 128 0 637 650
refl 597
law 652
subst 634 595 0 651 653
subst 631 129 51 632 654
subst 630 597 51 655 653
add0 51
law 657
+ 1 0
= 626 659
= 611 168
= 596 659
refl 596
law 663
subst 662 595 0 651 664
subst 621 128 0 637 665
refl 611
law 667
subst 661 596 0 666 668
refl 626
law 670
subst 660 611 51 669 671
subst 629 131 51 658 672
subst 629 51 597 656 673
mp 627 628 674
intro 675
mp 616 625 676
mp 598 677 610
intro 678
dne 679
intro 680
mp 605 610 681
s 128
+ 683 1
= 684 129
imp 685 84
all 686
imp 687 84
= 684 5
imp 689 84
all 690
imp 691 84
= 128 1
imp 693 84
imp 692 694
spec 120 128 610
spec 695 129 696
+ 683 0
= 698 129
spec 686 0 610
= 698 1
= 1 129
refl 129
law 703
subst 702 129 51 632 704
= 698 659
= 683 168
refl 683
law 708
subst 707 128 0 637 709
refl 698
law 711
subst 706 683 51 710 712
subst 701 131 51 658 713
subst 701 51 129 705 714
mp 699 700 715
intro 716
mp 688 697 717
subst 702 129 128 610 704
mp 130 718 719
intro 720
mp 137 610 610
intro 722
intro 723
mp 602 610 724
intro 725
dne 726
mp 137 721 727
intro 728
mp 130 610 610
intro 730
intro 731
mp 599 610 732
intro 733
dne 734
mp 130 718 735
intro 736
mp 600 737 610
intro 738
dne 739
intro 740
mp 601 610 741
mp 603 729 742
intro 743
mp 604 744 610
intro 745
dne 746
intro 747
mp 606 682 748
intro 749
mp 609 610 750
s 125
+ 752 1
= 753 126
imp 754 84
all 755
imp 756 84
= 753 5
imp 758 84
all 759
imp 760 84
= 125 1
imp 762 84
imp 761 763
spec 120 125 610
spec 764 126 765
+ 752 0
= 767 126
spec 755 0 610
= 767 1
= 1 126
= 126 1
= 126 633
= 124 1
= 124 645
spec 49 51 610
refl 124
law 777
subst 775 122 0 776 778
subst 774 638 128 644 779
subst 774 128 0 637 780
refl 126
law 782
subst 773 124 0 781 783
subst 772 129 51 632 784
subst 771 126 51 785 783
= 767 659
= 752 168
= 125 659
refl 125
law 790
subst 789 124 0 781 791
subst 762 128 0 637 792
refl 752
law 794
subst 788 125 0 793 795
refl 767
law 797
subst 787 752 51 796 798
subst 770 131 51 658 799
subst 770 51 126 786 800
mp 768 769 801
intro 802
mp 757 766 803
mp 127 804 610
intro 805
dne 806
intro 807
mp 144 610 808
mp 141 610 724
intro 810
dne 811
mp 137 721 812
intro 813
mp 134 610 732
intro 815
dne 816
mp 130 718 817
intro 818
mp 135 819 610
intro 820
dne 821
intro 822
mp 136 610 823
mp 142 814 824
intro 825
mp 143 826 610
intro 827
dne 828
intro 829
mp 145 809 830
intro 831
mp 148 610 832
s 150
+ 834 1
= 835 151
imp 836 84
all 837
imp 838 84
= 835 5
imp 840 84
all 841
imp 842 84
= 150 1
imp 844 84
imp 843 845
spec 120 150 610
spec 846 151 847
+ 834 0
= 849 151
spec 837 0 610
= 849 1
= 1 151
= 151 1
= 151 633
= 149 1
+ 0 122
= 857 2
refl 857
law 859
subst 858 122 0 776 860
+ 1 122
= 149 862
refl 149
law 864
subst 863 123 0 641 865
subst 856 857 128 861 866
subst 856 128 0 637 867
refl 151
law 869
subst 855 149 0 868 870
subst 854 129 51 632 871
subst 853 151 51 872 870
= 849 659
= 834 168
= 150 659
refl 150
law 877
subst 876 149 0 868 878
subst 844 128 0 637 879
refl 834
law 881
subst 875 150 0 880 882
refl 849
law 884
subst 874 834 51 883 885
subst 852 131 51 658 886
subst 852 51 151 873 887
mp 850 851 888
intro 889
mp 839 848 890
mp 152 891 610
intro 892
dne 893
intro 894
mp 163 610 895
mp 160 610 724
intro 897
dne 898
mp 137 721 899
intro 900
mp 155 610 732
intro 902
dne 903
mp 130 718 904
intro 905
mp 156 906 610
intro 907
dne 908
intro 909
mp 157 610 910
mp 161 901 911
intro 912
mp 162 913 610
intro 914
dne 915
intro 916
mp 164 896 917
intro 918
mp 167 610 919
* 0 366
+ 921 123
+ 922 0
s 923
+ 924 1
+ 922 51
= 925 926
imp 927 84
all 928
imp 929 84
s 112
* 0 931
+ 932 123
+ 933 0
s 934
+ 935 1
= 936 5
imp 937 84
all 938
imp 939 84
= 923 1
imp 941 84
imp 940 942
spec 120 172 610
spec 943 173 944
s 172
+ 946 0
= 947 173
spec 928 0 610
+ 924 0
= 950 1
= 1 926
= 926 1
= 926 633
= 922 1
= 922 645
= 921 1
+ 51 1
+ 51 958
* 0 959
spec 49 959 610
= 921 48
= 366 1
+ 958 51
+ 51 5
+ 965 51
= 966 1
+ 51 633
+ 5 51
+ 51 969
= 970 958
spec 15 1 610
spec 14 51 972
refl 968
law 974
subst 971 633 958 973 975
+ 965 1
+ 51 8
= 977 978
all 979
spec 23 51 610
spec 980 1 981
spec 979 51 982
subst 967 968 959 976 983
s 958
= 1 966
+ 958 0
s 987
+ 965 0
s 989
= 990 168
add0 958
law 992
refl 988
law 994
subst 991 987 958 993 995
addS 958 0
law 997
subst 967 988 985 996 998
refl 964
law 1000
subst 986 964 985 999 1001
= 366 168
= 6 1
= 1 969
= 969 1
s 659
+ 5 0
s 1008
= 1009 168
add0 1
law 1011
refl 1007
law 1013
subst 1010 659 1 1012 1014
addS 1 0
law 1016
subst 1006 1007 168 1015 1017
refl 633
law 1019
subst 1005 633 168 1018 1020
subst 1004 633 958 973 1021
refl 169
law 1023
subst 1003 168 958 1022 1024
subst 963 985 964 1002 1025
subst 963 964 959 984 1026
refl 170
law 1028
subst 962 169 959 1027 1029
subst 957 960 0 961 1030
refl 171
law 1032
subst 956 170 0 1031 1033
subst 955 638 128 644 1034
subst 955 128 0 637 1035
refl 173
law 1037
subst 954 171 0 1036 1038
subst 953 129 51 632 1039
subst 952 173 51 1040 1038
= 950 659
= 924 168
= 923 659
refl 172
law 1045
subst 1044 171 0 1036 1046
subst 941 128 0 637 1047
refl 946
law 1049
subst 1043 172 0 1048 1050
refl 947
law 1052
subst 1042 946 51 1051 1053
subst 951 131 51 658 1054
subst 951 51 173 1041 1055
mp 948 949 1056
intro 1057
mp 930 945 1058
mp 174 1059 610
intro 1060
dne 1061
intro 1062
mp 187 610 1063
mp 184 610 724
intro 1065
dne 1066
mp 137 721 1067
intro 1068
mp 178 610 732
intro 1070
dne 1071
mp 130 718 1072
intro 1073
mp 179 1074 610
intro 1075
dne 1076
intro 1077
mp 180 610 1078
mp 185 1069 1079
intro 1080
mp 186 1081 610
intro 1082
dne 1083
intro 1084
mp 188 1064 1085
intro 1086
mp 191 610 1087
+ 123 921
+ 1089 0
s 1090
+ 1091 1
+ 1089 51
= 1092 1093
imp 1094 84
all 1095
imp 1096 84
+ 123 932
+ 1098 0
s 1099
+ 1100 1
= 1101 5
imp 1102 84
all 1103
imp 1104 84
= 1090 1
imp 1106 84
imp 1105 1107
spec 120 193 610
spec 1108 194 1109
s 193
+ 1111 0
= 1112 194
spec 1095 0 610
+ 1091 0
= 1115 1
= 1 1093
= 1093 1
= 1093 633
= 1089 1
+ 0 170
+ 0 921
= 1122 2
refl 1121
law 1124
subst 1123 170 0 1031 1125
+ 1 921
= 1089 1127
refl 192
law 1129
subst 1128 123 0 641 1130
subst 1120 1121 128 1126 1131
subst 1120 128 0 637 1132
refl 194
law 1134
subst 1119 192 0 1133 1135
subst 1118 129 51 632 1136
subst 1117 194 51 1137 1135
= 1115 659
= 1091 168
= 1090 659
refl 193
law 1142
subst 1141 192 0 1133 1143
subst 1106 128 0 637 1144
refl 1111
law 1146
subst 1140 193 0 1145 1147
refl 1112
law 1149
subst 1139 1111 51 1148 1150
subst 1116 131 51 658 1151
subst 1116 51 194 1138 1152
mp 1113 1114 1153
intro 1154
mp 1097 1110 1155
mp 195 1156 610
intro 1157
dne 1158
intro 1159
mp 206 610 1160
mp 203 610 724
intro 1162
dne 1163
mp 137 721 1164
intro 1165
mp 198 610 732
intro 1167
dne 1168
mp 130 718 1169
intro 1170
mp 199 1171 610
intro 1172
dne 1173
intro 1174
mp 200 610 1175
mp 204 1166 1176
intro 1177
mp 205 1178 610
intro 1179
dne 1180
intro 1181
mp 207 1161 1182
intro 1183
mp 210 610 1184
s 213
+ 1186 1
= 1187 215
imp 1188 84
all 1189
imp 1190 84
= 1187 5
imp 1192 84
all 1193
imp 1194 84
= 213 1
imp 1196 84
imp 1195 1197
spec 120 213 610
spec 1198 215 1199
+ 1186 0
= 1201 215
spec 1189 0 610
= 1201 1
= 1 215
= 215 1
= 215 633
= 214 1
+ 0 211
= 1209 2
mul0 51
law 1211
refl 1209
law 1213
subst 1210 211 0 1212 1214
+ 1 211
= 214 1216
refl 214
law 1218
subst 1217 123 0 641 1219
subst 1208 1209 128 1215 1220
subst 1208 128 0 637 1221
refl 215
law 1223
subst 1207 214 0 1222 1224
subst 1206 129 51 632 1225
subst 1205 215 51 1226 1224
= 1201 659
= 1186 168
= 213 659
= 212 1
= 212 645
refl 212
law 1233
subst 1232 211 0 1212 1234
subst 1231 638 128 644 1235
subst 1231 128 0 637 1236
refl 213
law 1238
subst 1230 212 0 1237 1239
subst 1196 128 0 637 1240
refl 1186
law 1242
subst 1229 213 0 1241 1243
refl 1201
law 1245
subst 1228 1186 51 1244 1246
subst 1204 131 51 658 1247
subst 1204 51 215 1227 1248
mp 1202 1203 1249
intro 1250
mp 1191 1200 1251
mp 216 1252 610
intro 1253
dne 1254
intro 1255
mp 225 610 1256
= 684 138
imp 1258 84
all 1259
imp 1260 84
spec 695 138 696
+ 683 51
= 1263 138
spec 1259 51 610
= 1263 633
refl 1263
law 1267
subst 1266 683 51 710 1268
mp 1264 1265 1269
intro 1270
mp 1261 1262 1271
= 1 138
refl 138
law 1274
subst 1273 138 128 610 1275
mp 153 1272 1276
intro 1277
mp 139 610 610
intro 1279
intro 1280
mp 222 610 1281
intro 1282
dne 1283
mp 139 1278 1284
intro 1285
mp 218 610 732
intro 1287
dne 1288
mp 130 718 1289
intro 1290
mp 219 1291 610
intro 1292
dne 1293
intro 1294
mp 220 610 1295
mp 223 1286 1296
intro 1297
mp 224 1298 610
intro 1299
dne 1300
intro 1301
mp 226 1257 1302
intro 1303
mp 229 610 1304
intro 610
= 131 1
subst 1307 51 129 705 658
mp 132 610 1308
mp 132 1309 1308
intro 1310
mp 237 610 1311
mp 84 1306 1312
intro 1313
mp 238 1314 610
intro 1315
dne 1316
intro 1317
intro 1318
mp 242 610 1319
= 232 1
= 1 234
= 234 1
= 234 633
= 233 1
= 233 1216
refl 233
law 1327
subst 1326 122 0 776 1328
subst 1325 1209 128 1215 1329
subst 1325 128 0 637 1330
refl 234
law 1332
subst 1324 233 0 1331 1333
subst 1323 129 51 632 1334
subst 1322 234 51 1335 1333
= 232 659
= 231 1
+ 51 123
= 1339 958
refl 1339
law 1341
subst 1340 123 0 641 1342
= 231 645
spec 56 51 610
refl 231
law 1346
subst 1344 230 51 1345 1347
subst 1338 1339 131 1343 1348
subst 1338 131 51 658 1349
refl 232
law 1351
subst 1337 231 51 1350 1352
subst 1321 131 51 658 1353
subst 1321 51 234 1336 1354
intro 1355
mp 243 1320 1356
intro 1357
mp 246 610 1358
s 248
+ 1360 1
= 1361 250
imp 1362 84
all 1363
imp 1364 84
= 1361 5
imp 1366 84
all 1367
imp 1368 84
= 248 1
imp 1370 84
imp 1369 1371
spec 120 248 610
spec 1372 250 1373
+ 1360 51
= 1375 250
spec 1363 51 610
= 1375 1
= 1 250
= 250 633
= 249 1
+ 0 230
= 1382 2
refl 1382
law 1384
subst 1383 230 51 1345 1385
+ 1 230
= 249 1387
refl 249
law 1389
subst 1388 123 0 641 1390
subst 1381 1382 129 1386 1391
subst 1381 129 51 632 1392
refl 250
law 1394
subst 1380 249 51 1393 1395
subst 1379 250 138 1396 1395
= 1375 633
= 1360 168
= 248 659
= 247 1
= 247 862
refl 247
law 1403
subst 1402 211 0 1212 1404
subst 1401 857 128 861 1405
subst 1401 128 0 637 1406
refl 248
law 1408
subst 1400 247 0 1407 1409
subst 1370 128 0 637 1410
refl 1360
law 1412
subst 1399 248 0 1411 1413
refl 1375
law 1415
subst 1398 1360 51 1414 1416
subst 1378 138 250 1397 1417
mp 1376 1377 1418
intro 1419
mp 1365 1374 1420
mp 251 1421 610
intro 1422
dne 1423
intro 1424
mp 258 610 1425
mp 255 610 1281
intro 1427
dne 1428
mp 139 1278 1429
intro 1430
mp 153 610 610
intro 1432
intro 1433
mp 252 610 1434
intro 1435
dne 1436
mp 153 1272 1437
intro 1438
mp 253 1439 610
intro 1440
dne 1441
intro 1442
mp 254 610 1443
mp 256 1431 1444
intro 1445
mp 257 1446 610
intro 1447
dne 1448
intro 1449
mp 259 1426 1450
intro 1451
mp 262 610 1452
= 267 265
+ 921 211
+ 1455 51
s 1456
+ 1457 1
* 51 366
+ 1459 123
+ 1460 0
= 1458 1461
imp 1462 84
all 1463
imp 1464 84
+ 932 211
+ 1466 51
s 1467
+ 1468 1
= 1469 5
imp 1470 84
all 1471
imp 1472 84
= 1456 1
imp 1474 84
imp 1473 1475
spec 120 267 610
spec 1476 265 1477
s 267
+ 1479 1
= 1480 265
spec 1463 1 610
+ 1457 5
= 1483 1
= 1 1461
= 1461 1
+ 959 0
add0 959
law 1488
= 1461 659
= 1460 1
+ 959 123
+ 51 965
+ 1493 123
+ 1493 1
= 1494 1495
refl 1492
law 1497
subst 1496 123 0 641 1498
= 1460 645
= 1459 1
* 51 959
* 51 1493
= 1503 1
* 51 958
+ 230 1505
* 51 965
+ 230 1507
= 1508 1
+ 51 1505
+ 51 1507
= 1511 958
= 1507 1
+ 230 55
* 51 5
+ 230 1515
= 1516 1
+ 51 55
+ 51 1515
= 1519 958
spec 56 1 610
refl 1518
law 1522
subst 1520 55 1 1521 1523
+ 1 1515
= 1516 1525
refl 1514
law 1527
subst 1526 230 51 1345 1528
subst 1517 1518 958 1524 1529
= 1505 1514
* 51 8
+ 1515 55
= 1532 1533
all 1534
spec 74 51 610
spec 1535 51 1536
spec 1531 1 1537
subst 1513 1514 958 1530 1538
refl 1510
law 1540
subst 1512 1505 958 1539 1541
+ 1 1507
= 1508 1543
refl 1506
law 1545
subst 1544 230 51 1345 1546
subst 1509 1510 959 1542 1547
spec 1531 958 1537
subst 1504 1506 959 1548 1549
= 1459 55
refl 263
law 1552
subst 1551 169 959 1027 1553
subst 1501 1502 959 1550 1554
refl 264
law 1556
subst 1500 263 959 1555 1557
subst 1491 1492 1487 1499 1558
subst 1491 1487 959 1489 1559
refl 265
law 1561
subst 1490 264 959 1560 1562
subst 1486 1487 959 1489 1563
subst 1485 265 959 1564 1562
+ 138 1
= 1566 959
spec 980 51 981
spec 1567 1 1568
= 1483 13
= 1457 1
s 51
= 138 1
s 131
= 1574 168
refl 1574
law 1576
subst 1575 131 51 658 1577
addS 51 0
law 1579
subst 1573 1574 1572 1578 1580
subst 1273 138 1572 1581 1275
= 1457 168
= 1456 633
= 1455 1
= 1455 1216
refl 266
law 1587
subst 1586 170 0 1031 1588
subst 1585 1209 128 1215 1589
subst 1585 128 0 637 1590
refl 267
law 1592
subst 1584 266 0 1591 1593
subst 1474 129 51 632 1594
refl 1479
law 1596
subst 1583 267 51 1595 1597
subst 1571 1572 138 1582 1598
refl 1480
law 1600
subst 1570 1479 138 1599 1601
subst 1484 1566 959 1569 1602
subst 1484 959 265 1565 1603
mp 1481 1482 1604
intro 1605
mp 1465 1478 1606
subst 1485 265 267 610 1562
mp 1454 1607 1608
intro 1609
mp 268 1610 610
intro 1611
dne 1612
intro 1613
mp 275 610 1614
mp 272 610 1281
intro 1616
dne 1617
mp 139 1278 1618
intro 1619
s 129
+ 1621 1
= 1622 373
imp 1623 84
all 1624
imp 1625 84
= 1622 5
imp 1627 84
all 1628
imp 1629 84
= 129 1
imp 1631 84
imp 1630 1632
spec 120 129 610
spec 1633 175 1634
= 1622 175
spec 1624 1 610
+ 1621 5
= 1638 1
= 1 373
= 373 1
= 373 659
refl 175
law 1643
subst 1642 169 959 1027 1644
subst 1641 1487 959 1489 1645
subst 1640 175 959 1646 1644
= 1638 13
= 1621 1
= 1621 168
refl 1621
law 1651
subst 1650 129 51 632 1652
subst 1649 1572 138 1582 1653
refl 1622
law 1655
subst 1648 1621 138 1654 1656
subst 1639 1566 959 1569 1657
subst 1639 959 175 1647 1658
mp 1636 1637 1659
intro 1660
mp 1626 1635 1661
subst 1640 175 129 610 1644
mp 201 1662 1663
intro 1664
mp 176 610 610
intro 1666
intro 1667
mp 269 610 1668
intro 1669
dne 1670
mp 176 1665 1671
intro 1672
mp 270 1673 610
intro 1674
dne 1675
intro 1676
mp 271 610 1677
mp 273 1620 1678
intro 1679
mp 274 1680 610
intro 1681
dne 1682
intro 1683
mp 276 1615 1684
intro 1685
mp 279 610 1686
+ 211 921
+ 1688 0
s 1689
+ 1690 1
+ 123 1459
+ 1692 51
= 1691 1693
imp 1694 84
all 1695
imp 1696 84
+ 211 932
+ 1698 0
s 1699
+ 1700 1
= 1701 5
imp 1702 84
all 1703
imp 1704 84
= 1689 1
imp 1706 84
imp 1705 1707
spec 120 281 610
spec 1708 283 1709
s 281
+ 1572 1
+ 1711 1712
= 1713 283
spec 1695 1712 610
+ 1572 5
+ 1690 1716
= 1717 1
+ 51 959
= 1 1693
= 1693 1
+ 959 51
+ 1493 51
= 1723 1
+ 51 964
+ 51 966
= 1726 958
refl 1725
law 1728
subst 1727 964 959 984 1729
+ 51 977
= 1495 1731
spec 980 958 981
spec 1732 51 1733
subst 1724 1725 1719 1730 1734
= 1693 633
= 1692 1
+ 0 959
spec 3 959 610
+ 0 263
+ 0 1459
= 1741 2
refl 1740
law 1743
subst 1742 263 959 1555 1744
+ 1 1459
= 1692 1746
refl 282
law 1748
subst 1747 123 0 641 1749
subst 1737 1740 1738 1745 1750
subst 1737 1738 959 1739 1751
refl 283
law 1753
subst 1736 282 959 1752 1754
subst 1721 1722 1719 1735 1755
subst 1720 283 1719 1756 1754
+ 51 1712
+ 51 1716
= 1759 958
= 1716 1
= 1716 13
refl 1712
law 1763
subst 1762 1572 138 1582 1764
subst 1761 1566 959 1569 1765
refl 1758
law 1767
subst 1760 1712 959 1766 1768
+ 1 1716
= 1717 1770
= 1690 168
= 1689 659
= 1688 1
= 1688 1127
refl 280
law 1776
subst 1775 211 0 1212 1777
subst 1774 1121 128 1126 1778
subst 1774 128 0 637 1779
refl 281
law 1781
subst 1773 280 0 1780 1782
subst 1706 128 0 637 1783
refl 1711
law 1785
subst 1772 281 0 1784 1786
refl 1713
law 1788
subst 1771 1711 51 1787 1789
subst 1718 1758 1719 1769 1790
subst 1718 1719 283 1757 1791
mp 1714 1715 1792
intro 1793
mp 1697 1710 1794
mp 284 1795 610
intro 1796
dne 1797
intro 1798
mp 291 610 1799
mp 288 610 1281
intro 1801
dne 1802
mp 139 1278 1803
intro 1804
= 684 378
imp 1806 84
all 1807
imp 1808 84
spec 695 181 696
+ 683 1712
= 1811 181
spec 1807 1712 610
+ 683 1716
= 1814 1
= 1 378
= 378 1
= 378 633
refl 181
law 1819
subst 1818 169 959 1027 1820
subst 1817 1722 1719 1735 1821
subst 1816 181 1719 1822 1820
= 1814 1770
refl 1811
law 1825
subst 1824 683 51 710 1826
subst 1815 1758 1719 1769 1827
subst 1815 1719 181 1823 1828
mp 1812 1813 1829
intro 1830
mp 1809 1810 1831
mp 196 610 610
intro 1833
intro 1834
mp 285 610 1835
intro 1836
dne 1837
mp 196 1832 1838
intro 1839
mp 286 1840 610
intro 1841
dne 1842
intro 1843
mp 287 610 1844
mp 289 1805 1845
intro 1846
mp 290 1847 610
intro 1848
dne 1849
intro 1850
mp 292 1800 1851
intro 1852
mp 295 610 1853
s 296
+ 1855 1
= 1856 297
imp 1857 84
all 1858
imp 1859 84
= 1856 5
imp 1861 84
all 1862
imp 1863 84
= 296 1
imp 1865 84
imp 1864 1866
spec 120 296 610
spec 1867 297 1868
+ 1855 0
= 1870 297
spec 1858 0 610
= 1870 1
= 1 297
= 297 1
= 297 633
refl 297
law 1877
subst 1876 212 0 1237 1878
subst 1875 129 51 632 1879
subst 1874 297 51 1880 1878
= 1870 659
= 1855 168
= 296 659
refl 296
law 1885
subst 1884 214 0 1222 1886
subst 1865 128 0 637 1887
refl 1855
law 1889
subst 1883 296 0 1888 1890
refl 1870
law 1892
subst 1882 1855 51 1891 1893
subst 1873 131 51 658 1894
subst 1873 51 297 1881 1895
mp 1871 1872 1896
intro 1897
mp 1860 1869 1898
mp 298 1899 610
intro 1900
dne 1901
intro 1902
mp 305 610 1903
mp 302 610 724
intro 1905
dne 1906
mp 137 721 1907
intro 1908
mp 299 610 1434
intro 1910
dne 1911
mp 153 1272 1912
intro 1913
mp 300 1914 610
intro 1915
dne 1916
intro 1917
mp 301 610 1918
mp 303 1909 1919
intro 1920
mp 304 1921 610
intro 1922
dne 1923
intro 1924
mp 306 1904 1925
intro 1926
mp 309 610 1927
s 310
+ 1929 1
= 1930 311
imp 1931 84
all 1932
imp 1933 84
= 1930 5
imp 1935 84
all 1936
imp 1937 84
= 310 1
imp 1939 84
imp 1938 1940
spec 120 310 610
spec 1941 311 1942
+ 1929 51
= 1944 311
spec 1932 51 610
= 1944 1
= 1 311
= 311 633
refl 311
law 1950
subst 1949 231 51 1350 1951
subst 1948 311 138 1952 1951
= 1944 633
= 1929 168
= 310 659
refl 310
law 1957
subst 1956 233 0 1331 1958
subst 1939 128 0 637 1959
refl 1929
law 1961
subst 1955 310 0 1960 1962
refl 1944
law 1964
subst 1954 1929 51 1963 1965
subst 1947 138 311 1953 1966
mp 1945 1946 1967
intro 1968
mp 1934 1943 1969
mp 312 1970 610
intro 1971
dne 1972
intro 1973
mp 319 610 1974
mp 316 610 1281
intro 1976
dne 1977
mp 139 1278 1978
intro 1979
mp 313 610 1434
intro 1981
dne 1982
mp 153 1272 1983
intro 1984
mp 314 1985 610
intro 1986
dne 1987
intro 1988
mp 315 610 1989
mp 317 1980 1990
intro 1991
mp 318 1992 610
intro 1993
dne 1994
intro 1995
mp 320 1975 1996
intro 1997
mp 323 610 1998
= 1 131
refl 131
law 2001
subst 2000 131 51 658 2002
subst 1631 51 131 2003 632
mp 158 610 2004
mp 158 2005 2004
intro 2006
intro 2007
intro 2008
mp 333 610 2009
= 324 1
= 1 325
= 325 1
= 325 633
refl 325
law 2015
subst 2014 247 0 1407 2016
subst 2013 129 51 632 2017
subst 2012 325 51 2018 2016
= 324 659
refl 324
law 2021
subst 2020 249 51 1393 2022
subst 2011 131 51 658 2023
subst 2011 51 325 2019 2024
intro 2025
mp 334 2010 2026
intro 2027
mp 337 610 2028
+ 1455 0
s 2030
+ 2031 1
+ 1460 51
= 2032 2033
imp 2034 84
all 2035
imp 2036 84
+ 1466 0
s 2038
+ 2039 1
= 2040 5
imp 2041 84
all 2042
imp 2043 84
= 2030 1
imp 2045 84
imp 2044 2046
spec 120 338 610
spec 2047 339 2048
s 338
+ 2050 1712
= 2051 339
spec 2035 1712 610
+ 2031 1716
= 2054 1
= 1 2033
= 2033 1
= 2033 633
refl 339
law 2059
subst 2058 264 959 1560 2060
subst 2057 1722 1719 1735 2061
subst 2056 339 1719 2062 2060
= 2054 1770
= 2031 168
= 2030 659
refl 338
law 2067
subst 2066 266 0 1591 2068
subst 2045 128 0 637 2069
refl 2050
law 2071
subst 2065 338 0 2070 2072
refl 2051
law 2074
subst 2064 2050 51 2073 2075
subst 2055 1758 1719 1769 2076
subst 2055 1719 339 2063 2077
mp 2052 2053 2078
intro 2079
mp 2037 2049 2080
mp 340 2081 610
intro 2082
dne 2083
intro 2084
mp 347 610 2085
subst 1816 181 128 610 1820
mp 196 1832 2087
intro 2088
mp 182 610 610
intro 2090
intro 2091
mp 344 610 2092
intro 2093
dne 2094
mp 182 2089 2095
intro 2096
mp 341 610 1434
intro 2098
dne 2099
mp 153 1272 2100
intro 2101
mp 342 2102 610
intro 2103
dne 2104
intro 2105
mp 343 610 2106
mp 345 2097 2107
intro 2108
mp 346 2109 610
intro 2110
dne 2111
intro 2112
mp 348 2086 2113
intro 2114
mp 351 610 2115
= 353 352
+ 1688 51
s 2118
+ 2119 1
+ 1692 0
= 2120 2121
imp 2122 84
all 2123
imp 2124 84
+ 1698 51
s 2126
+ 2127 1
= 2128 5
imp 2129 84
all 2130
imp 2131 84
= 2118 1
imp 2133 84
imp 2132 2134
spec 120 353 610
spec 2135 352 2136
s 353
+ 2138 1
= 2139 352
spec 2123 1 610
+ 2119 5
= 2142 1
= 1 2121
= 2121 1
= 2121 659
refl 352
law 2147
subst 2146 282 959 1752 2148
subst 2145 1487 959 1489 2149
subst 2144 352 959 2150 2148
= 2142 13
= 2119 1
= 2119 168
= 2118 633
refl 353
law 2156
subst 2155 280 0 1780 2157
subst 2133 129 51 632 2158
refl 2138
law 2160
subst 2154 353 51 2159 2161
subst 2153 1572 138 1582 2162
refl 2139
law 2164
subst 2152 2138 138 2163 2165
subst 2143 1566 959 1569 2166
subst 2143 959 352 2151 2167
mp 2140 2141 2168
intro 2169
mp 2125 2137 2170
subst 2144 352 353 610 2148
mp 2117 2171 2172
intro 2173
mp 354 2174 610
intro 2175
dne 2176
intro 2177
mp 361 610 2178
mp 201 610 610
intro 2180
intro 2181
mp 358 610 2182
intro 2183
dne 2184
mp 201 1662 2185
intro 2186
mp 355 610 1434
intro 2188
dne 2189
mp 153 1272 2190
intro 2191
mp 356 2192 610
intro 2193
dne 2194
intro 2195
mp 357 610 2196
mp 359 2187 2197
intro 2198
mp 360 2199 610
intro 2200
dne 2201
intro 2202
mp 362 2179 2203
intro 2204
mp 365 610 2205
* 931 0
+ 2207 123
+ 2208 0
s 2209
+ 2210 1
+ 123 2207
+ 2212 51
= 2211 2213
imp 2214 84
all 2215
imp 2216 84
s 91
s 2218
* 2219 0
+ 2220 123
+ 2221 0
s 2222
+ 2223 1
= 2224 5
imp 2225 84
all 2226
imp 2227 84
= 2209 1
imp 2229 84
imp 2228 2230
spec 120 369 610
spec 2231 371 2232
s 369
+ 2234 0
= 2235 371
spec 2215 0 610
+ 2210 0
= 2238 1
= 1 2213
= 2213 1
= 2213 633
= 2212 1
+ 0 367
+ 0 2207
= 2245 2
= 2207 1
* 1493 0
mul0 1493
law 2249
* 1 0
= 2207 2251
= 931 1
+ 51 17
+ 2254 51
= 2255 1
+ 17 51
+ 51 2257
= 2258 958
= 25 42
spec 15 5 610
spec 2260 51 2261
refl 970
law 2263
subst 2259 969 965 2262 2264
+ 2254 1
+ 51 25
= 2266 2267
spec 980 5 981
spec 2268 51 2269
subst 2256 970 1493 2265 2270
s 965
= 1 2255
+ 2254 0
s 2274
= 2275 168
add0 965
law 2277
refl 990
law 2279
subst 2276 989 965 2278 2280
addS 965 0
law 2282
subst 2256 990 2272 2281 2283
refl 966
law 2285
subst 2273 966 2272 2284 2286
= 931 168
= 112 1
= 1 2257
= 2257 1
+ 17 0
s 2292
= 2293 168
add0 5
law 2295
refl 1009
law 2297
subst 2294 1008 5 2296 2298
addS 5 0
law 2300
subst 2291 1009 6 2299 2301
refl 969
law 2303
subst 2290 969 6 2302 2304
subst 2289 969 965 2262 2305
refl 366
law 2307
subst 2288 6 965 2306 2308
subst 2253 2272 966 2287 2309
subst 2253 966 1493 2271 2310
refl 367
law 2312
subst 2252 366 1493 2311 2313
subst 2247 2248 0 2250 2314
refl 2244
law 2316
subst 2246 367 0 2315 2317
+ 1 2207
= 2212 2319
refl 370
law 2321
subst 2320 123 0 641 2322
subst 2243 2244 128 2318 2323
subst 2243 128 0 637 2324
refl 371
law 2326
subst 2242 370 0 2325 2327
subst 2241 129 51 632 2328
subst 2240 371 51 2329 2327
= 2238 659
= 2210 168
= 2209 659
= 2208 1
= 2208 645
refl 368
law 2336
subst 2335 367 0 2315 2337
subst 2334 638 128 644 2338
subst 2334 128 0 637 2339
refl 369
law 2341
subst 2333 368 0 2340 2342
subst 2229 128 0 637 2343
refl 2234
law 2345
subst 2332 369 0 2344 2346
refl 2235
law 2348
subst 2331 2234 51 2347 2349
subst 2239 131 51 658 2350
subst 2239 51 371 2330 2351
mp 2236 2237 2352
intro 2353
mp 2217 2233 2354
mp 372 2355 610
intro 2356
dne 2357
intro 2358
mp 383 610 2359
+ 931 51
= 684 2361
imp 2362 84
all 2363
imp 2364 84
spec 695 378 696
= 1814 378
spec 2363 1716 610
+ 1572 17
+ 683 2369
= 2370 1
+ 51 1493
= 1 2361
= 2361 1
+ 51 2254
+ 2375 51
= 2376 1
+ 51 2255
= 2378 958
refl 1726
law 2380
subst 2379 966 1493 2271 2381
+ 2375 1
+ 51 2266
= 2383 2384
spec 980 965 981
spec 2385 51 2386
subst 2377 1726 2372 2382 2387
= 2361 633
refl 378
law 2390
subst 2389 366 1493 2311 2391
subst 2374 1723 2372 2388 2392
subst 2373 378 2372 2393 2391
+ 51 2369
= 2395 958
= 2369 1
+ 138 5
spec 1567 5 1568
= 2369 42
refl 1716
law 2401
subst 2400 1572 138 1582 2402
subst 2397 2398 1493 2399 2403
refl 1759
law 2405
subst 2396 1716 1493 2404 2406
+ 1 2369
= 2370 2408
refl 1814
law 2410
subst 2409 683 51 710 2411
subst 2371 1759 2372 2407 2412
subst 2371 2372 378 2394 2413
mp 2367 2368 2414
intro 2415
mp 2365 2366 2416
subst 2373 378 128 610 2391
mp 457 2417 2418
intro 2419
mp 379 610 610
intro 2421
intro 2422
mp 380 610 2423
intro 2424
dne 2425
mp 379 2420 2426
intro 2427
+ 931 0
= 1622 2429
imp 2430 84
all 2431
imp 2432 84
spec 1633 373 1634
= 1638 373
spec 2431 5 610
+ 1621 17
= 2437 1
= 1 2429
= 2429 1
+ 1493 0
add0 1493
law 2442
= 2429 659
refl 373
law 2445
subst 2444 366 1493 2311 2446
subst 2440 2441 1493 2443 2447
subst 2439 373 1493 2448 2446
= 2437 42
refl 1638
law 2451
subst 2450 1621 138 1654 2452
subst 2438 2398 1493 2399 2453
subst 2438 1493 373 2449 2454
mp 2435 2436 2455
intro 2456
mp 2433 2434 2457
subst 2439 373 129 610 2446
mp 461 2458 2459
intro 2460
mp 374 610 610
intro 2462
intro 2463
mp 375 610 2464
intro 2465
dne 2466
mp 374 2461 2467
intro 2468
mp 376 2469 610
intro 2470
dne 2471
intro 2472
mp 377 610 2473
mp 381 2428 2474
intro 2475
mp 382 2476 610
intro 2477
dne 2478
intro 2479
mp 384 2360 2480
intro 2481
mp 387 610 2482
= 392 390
+ 122 2207
+ 2485 51
s 2486
+ 2487 1
* 931 51
+ 2489 123
+ 2490 0
= 2488 2491
imp 2492 84
all 2493
imp 2494 84
+ 122 2220
+ 2496 51
s 2497
+ 2498 1
= 2499 5
imp 2500 84
all 2501
imp 2502 84
= 2486 1
imp 2504 84
imp 2503 2505
spec 120 392 610
spec 2506 390 2507
s 392
+ 2509 5
= 2510 390
spec 2493 5 610
+ 2487 17
= 2513 1
= 1 2491
= 2491 1
= 2491 659
= 2490 1
+ 2375 123
= 2519 2383
refl 1494
law 2521
subst 2520 123 0 641 2522
= 2490 645
= 2489 1
* 1493 51
* 2375 51
= 2527 1
* 965 51
+ 230 2529
* 2254 51
+ 230 2531
= 2532 1
+ 51 2529
+ 51 2531
= 2535 958
= 2531 1
* 5 51
+ 230 2538
* 17 51
+ 230 2540
= 2541 1
+ 51 2538
+ 51 2540
= 2544 958
spec 53 5 610
refl 2543
law 2547
subst 2545 2538 5 2546 2548
+ 1 2540
= 2541 2550
refl 2539
law 2552
subst 2551 230 51 1345 2553
subst 2542 2543 965 2549 2554
* 2254 1
+ 55 70
= 2556 2557
* 965 1
+ 55 59
= 2559 2560
all 2561
spec 80 51 610
spec 2562 5 2563
spec 2558 51 2564
subst 2537 2539 965 2555 2565
refl 2534
law 2567
subst 2536 2529 965 2566 2568
+ 1 2531
= 2532 2570
refl 2530
law 2572
subst 2571 230 51 1345 2573
subst 2533 2534 1493 2569 2574
* 2375 1
+ 55 2556
= 2576 2577
spec 2562 965 2563
spec 2578 51 2579
subst 2528 2530 1493 2575 2580
= 2489 52
refl 388
law 2583
subst 2582 366 1493 2311 2584
subst 2525 2526 1493 2581 2585
refl 389
law 2587
subst 2524 388 1493 2586 2588
subst 2518 1494 2441 2523 2589
subst 2518 2441 1493 2443 2590
refl 390
law 2592
subst 2517 389 1493 2591 2593
subst 2516 2441 1493 2443 2594
subst 2515 390 1493 2595 2593
= 2513 42
= 2487 1
= 2487 168
= 2486 633
= 2485 1
= 2485 2319
refl 391
law 2603
subst 2602 122 0 776 2604
subst 2601 2244 128 2318 2605
subst 2601 128 0 637 2606
refl 392
law 2608
subst 2600 391 0 2607 2609
subst 2504 129 51 632 2610
refl 2509
law 2612
subst 2599 392 51 2611 2613
subst 2598 1572 138 1582 2614
refl 2510
law 2616
subst 2597 2509 138 2615 2617
subst 2514 2398 1493 2399 2618
subst 2514 1493 390 2596 2619
mp 2511 2512 2620
intro 2621
mp 2495 2508 2622
subst 2515 390 392 610 2593
mp 2484 2623 2624
intro 2625
mp 393 2626 610
intro 2627
dne 2628
intro 2629
mp 400 610 2630
mp 397 610 2423
intro 2632
dne 2633
mp 379 2420 2634
intro 2635
mp 394 610 2464
intro 2637
dne 2638
mp 374 2461 2639
intro 2640
mp 395 2641 610
intro 2642
dne 2643
intro 2644
mp 396 610 2645
mp 398 2636 2646
intro 2647
mp 399 2648 610
intro 2649
dne 2650
intro 2651
mp 401 2631 2652
intro 2653
mp 404 610 2654
+ 2207 122
+ 2656 0
s 2657
+ 2658 1
+ 123 2489
+ 2660 51
= 2659 2661
imp 2662 84
all 2663
imp 2664 84
+ 2220 122
+ 2666 0
s 2667
+ 2668 1
= 2669 5
imp 2670 84
all 2671
imp 2672 84
= 2657 1
imp 2674 84
imp 2673 2675
spec 120 406 610
spec 2676 408 2677
s 406
+ 2679 1716
= 2680 408
spec 2663 1716 610
+ 2658 2369
= 2683 1
= 1 2661
= 2661 1
= 2661 633
= 2660 1
+ 0 1493
spec 3 1493 610
+ 0 388
+ 0 2489
= 2692 2
refl 2691
law 2694
subst 2693 388 1493 2586 2695
+ 1 2489
= 2660 2697
refl 407
law 2699
subst 2698 123 0 641 2700
subst 2688 2691 2689 2696 2701
subst 2688 2689 1493 2690 2702
refl 408
law 2704
subst 2687 407 1493 2703 2705
subst 2686 1723 2372 2388 2706
subst 2685 408 2372 2707 2705
= 2683 2408
= 2658 168
= 2657 659
= 2656 1
= 2656 862
refl 405
law 2714
subst 2713 367 0 2315 2715
subst 2712 857 128 861 2716
subst 2712 128 0 637 2717
refl 406
law 2719
subst 2711 405 0 2718 2720
subst 2674 128 0 637 2721
refl 2679
law 2723
subst 2710 406 0 2722 2724
refl 2680
law 2726
subst 2709 2679 51 2725 2727
subst 2684 1759 2372 2407 2728
subst 2684 2372 408 2708 2729
mp 2681 2682 2730
intro 2731
mp 2665 2678 2732
mp 409 2733 610
intro 2734
dne 2735
intro 2736
mp 416 610 2737
mp 413 610 2423
intro 2739
dne 2740
mp 379 2420 2741
intro 2742
mp 410 610 2464
intro 2744
dne 2745
mp 374 2461 2746
intro 2747
mp 411 2748 610
intro 2749
dne 2750
intro 2751
mp 412 610 2752
mp 414 2743 2753
intro 2754
mp 415 2755 610
intro 2756
dne 2757
intro 2758
mp 417 2738 2759
intro 2760
mp 420 610 2761
= 425 423
+ 921 2207
+ 2764 51
s 2765
+ 2766 1
* 931 366
+ 2768 123
+ 2769 0
= 2767 2770
imp 2771 84
all 2772
imp 2773 84
+ 932 2220
+ 2775 51
s 2776
+ 2777 1
= 2778 5
imp 2779 84
all 2780
imp 2781 84
= 2765 1
imp 2783 84
imp 2782 2784
spec 120 425 610
spec 2785 423 2786
s 425
* 1572 5
+ 1572 2789
+ 2790 59
* 1572 1
+ 2791 2792
+ 2788 2793
= 2794 423
spec 2772 2793 610
* 1572 17
+ 1572 2797
+ 2798 69
+ 2799 2789
+ 2766 2800
= 2801 1
+ 5 5
+ 64 2803
+ 1 2804
+ 1 2805
+ 51 2806
+ 51 2807
+ 51 2808
+ 51 2809
= 1 2770
= 2770 1
+ 2810 0
add0 2810
law 2814
= 2770 659
= 2769 1
+ 2810 123
* 5 17
+ 17 17
+ 2819 2820
+ 5 2821
+ 5 2822
+ 51 2823
+ 51 2824
+ 51 2825
+ 51 2826
+ 2827 123
+ 2827 1
= 2828 2829
refl 2818
law 2831
subst 2830 123 0 641 2832
= 2769 645
= 2768 1
* 1493 959
* 2375 1493
= 2837 1
+ 51 2805
+ 51 2839
+ 959 2840
+ 51 2822
+ 51 2842
+ 1493 2843
= 2844 1
+ 958 2840
+ 51 2846
+ 965 2843
+ 51 2848
= 2849 958
= 2848 1
+ 1 2840
+ 51 2852
+ 5 2843
+ 51 2854
= 2855 958
= 2854 1
+ 1 2839
+ 51 2858
+ 5 2842
+ 51 2860
= 2861 958
+ 5 958
= 2863 978
spec 34 1 610
spec 33 51 2865
spec 2864 2805 2866
refl 2859
law 2868
subst 2862 2858 2807 2867 2869
spec 2864 2839 2866
subst 2857 2859 2808 2870 2871
refl 2853
law 2873
subst 2856 2852 2808 2872 2874
spec 979 2840 982
subst 2851 2853 2809 2875 2876
refl 2847
law 2878
subst 2850 2846 2809 2877 2879
spec 1732 2840 1733
subst 2845 2847 2810 2880 2881
* 965 959
+ 1502 2883
* 2254 1493
+ 1503 2885
= 2886 1
+ 959 2883
+ 1493 2885
= 2889 1495
= 2885 1
+ 959 2804
+ 1493 2821
= 2893 1
+ 958 2804
+ 51 2895
+ 965 2821
+ 51 2897
= 2898 958
spec 979 2804 982
refl 2896
law 2901
subst 2899 2895 2839 2900 2902
spec 1732 2804 1733
subst 2894 2896 2840 2903 2904
* 5 959
+ 1502 2906
* 17 1493
+ 1503 2908
= 2909 1
+ 959 2906
+ 1493 2908
= 2912 1495
= 2908 1
+ 64 5
+ 5 2915
+ 2819 1
+ 17 2917
+ 2819 25
= 2918 2919
+ 91 8
+ 5 92
= 2921 2922
all 2923
spec 34 5 610
spec 2924 64 2925
spec 2920 5 2926
* 5 958
+ 2538 2928
* 17 965
+ 2540 2930
= 2931 1
+ 5 2928
+ 17 2930
= 2934 25
= 2930 1
+ 5 64
spec 2260 64 2261
+ 2538 59
+ 2540 69
= 2940 1
+ 5 59
+ 17 69
= 2943 25
* 1 17
= 70 2945
spec 66 5 610
spec 2946 1 2947
refl 2942
law 2949
subst 2944 59 64 2948 2950
+ 1 69
= 2940 2952
refl 2939
law 2954
subst 2953 2538 5 2546 2955
subst 2941 2942 2937 2951 2956
* 17 958
+ 2540 70
= 2958 2959
* 91 8
* 91 5
* 91 1
+ 2962 2963
= 2961 2964
all 2965
spec 74 5 610
spec 2966 51 2967
spec 2960 1 2968
subst 2936 2939 2937 2957 2969
subst 2936 2937 2915 2938 2970
refl 2933
law 2972
subst 2935 2928 2915 2971 2973
+ 1 2930
= 2931 2975
refl 2929
law 2977
subst 2976 2538 5 2546 2978
subst 2932 2933 2916 2974 2979
spec 2960 958 2968
subst 2914 2929 2916 2980 2981
subst 2914 2916 2804 2927 2982
refl 2911
law 2984
subst 2913 2906 2804 2983 2985
+ 1 2908
= 2909 2987
refl 2907
law 2989
subst 2988 1502 959 1550 2990
subst 2910 2911 2892 2986 2991
spec 2558 959 2564
subst 2891 2907 2892 2992 2993
subst 2891 2892 2840 2905 2994
refl 2888
law 2996
subst 2890 2883 2840 2995 2997
+ 1 2885
= 2886 2999
refl 2884
law 3001
subst 3000 1502 959 1550 3002
subst 2887 2888 2841 2998 3003
spec 2578 959 2579
subst 2838 2884 2841 3004 3005
subst 2838 2841 2810 2882 3006
* 1493 169
* 2375 366
= 3009 2576
refl 3008
law 3011
subst 3010 169 959 1027 3012
* 1 366
= 2768 3014
refl 421
law 3016
subst 3015 366 1493 2311 3017
subst 2835 3008 2836 3013 3018
subst 2835 2836 2810 3007 3019
refl 422
law 3021
subst 2834 421 2810 3020 3022
subst 2817 2818 2813 2833 3023
subst 2817 2813 2810 2815 3024
refl 423
law 3026
subst 2816 422 2810 3025 3027
subst 2812 2813 2810 2815 3028
subst 2811 423 2810 3029 3027
+ 138 2808
spec 1567 2808 1568
+ 138 2793
+ 138 2800
= 3034 1566
= 2800 1
+ 51 2804
+ 51 3037
+ 1 1
+ 3038 3039
+ 51 2821
+ 51 3041
+ 3042 2803
= 3043 1
+ 3037 3039
+ 51 3045
+ 3041 2803
+ 51 3047
= 3048 958
= 3047 1
+ 2804 3039
+ 51 3051
+ 2821 2803
+ 51 3053
= 3054 958
= 3053 1
+ 1 2803
+ 1 3057
+ 64 3058
+ 5 2820
+ 5 3060
+ 2819 3061
= 3062 1
+ 64 3057
+ 1 3064
+ 2819 3060
+ 5 3066
= 3067 8
+ 2819 8
+ 5 2917
= 3069 3070
* 17 91
+ 3072 8
+ 3072 1
+ 5 3074
= 3073 3075
all 3076
spec 34 64 610
spec 3077 1 3078
spec 3071 2803 3079
refl 3065
law 3081
subst 3068 3064 2805 3080 3082
spec 3071 3057 3079
subst 3063 3065 2806 3083 3084
+ 2803 3039
+ 64 3086
+ 2820 2803
+ 2819 3088
= 3089 2917
= 3088 1
+ 1 13
+ 5 3092
+ 5 17
+ 5 3094
+ 17 3095
= 3096 1
+ 5 13
+ 1 3098
+ 17 3094
+ 5 3100
= 3101 8
spec 2924 1 2925
spec 32 5 3103
refl 3099
law 3105
subst 3102 3098 3057 3104 3106
spec 32 13 3103
subst 3097 3099 3058 3107 3108
+ 5 3039
+ 5 3110
+ 17 2803
+ 17 3112
= 3113 25
= 3112 1
+ 1 8
+ 5 18
= 3117 8
spec 2260 1 2261
refl 3116
law 3120
subst 3118 8 13 3119 3121
spec 32 1 3103
subst 3115 3116 3092 3122 3123
refl 3111
law 3125
subst 3114 3110 3092 3124 3126
+ 2820 1
+ 17 25
= 3128 3129
+ 91 5
+ 3131 1
= 3132 2921
all 3133
spec 23 5 610
spec 3134 5 3135
spec 3130 3039 3136
subst 3091 3111 3093 3127 3137
subst 3091 3093 3058 3109 3138
refl 3087
law 3140
subst 3090 3086 3058 3139 3141
+ 2821 1
+ 2819 3128
= 3143 3144
+ 3072 5
+ 3146 1
= 3147 3073
all 3148
spec 23 64 610
spec 3149 2803 3150
spec 3145 3039 3151
subst 3056 3087 3059 3142 3152
subst 3056 3059 2806 3085 3153
refl 3052
law 3155
subst 3055 3051 2806 3154 3156
+ 3041 1
+ 51 3143
= 3158 3159
spec 980 2804 981
spec 3160 3039 3161
subst 3050 3052 2807 3157 3162
refl 3046
law 3164
subst 3049 3045 2807 3163 3165
+ 3042 1
+ 51 3158
= 3167 3168
spec 980 3037 981
spec 3169 3039 3170
subst 3044 3046 2808 3166 3171
+ 3038 2792
+ 3042 2789
= 3174 3167
= 2789 1
* 138 1
* 138 5
= 3178 1
+ 55 55
+ 1515 1515
= 3181 1
+ 1 55
+ 5 1515
= 3184 8
refl 3183
law 3186
subst 3185 55 1 1521 3187
= 3181 1525
refl 3180
law 3190
subst 3189 55 1 1521 3191
subst 3182 3183 3039 3188 3192
= 3177 3180
spec 2562 51 2563
spec 3194 1 3195
subst 3179 3180 3039 3193 3196
= 2789 64
refl 2792
law 3199
subst 3198 1572 138 1582 3200
subst 3176 3177 3039 3197 3201
refl 3173
law 3203
subst 3175 2792 3039 3202 3204
+ 1 2789
= 2800 3206
= 2799 1
+ 51 2803
+ 51 3209
+ 3210 64
+ 51 2820
+ 51 3212
+ 3213 2819
= 3214 1
+ 3209 64
+ 51 3216
+ 3212 2819
+ 51 3218
= 3219 958
= 3218 1
+ 2803 64
+ 51 3222
+ 2820 2819
+ 51 3224
= 3225 958
= 3224 1
+ 5 2937
+ 17 2819
+ 17 3229
= 3230 25
refl 3228
law 3232
subst 3231 2937 2915 2938 3233
spec 3130 64 3136
subst 3227 3228 2916 3234 3235
subst 3227 2916 2804 2927 3236
refl 3223
law 3238
subst 3226 3222 2804 3237 3239
+ 3212 1
+ 51 3128
= 3241 3242
spec 980 2803 981
spec 3243 64 3244
subst 3221 3223 3037 3240 3245
refl 3217
law 3247
subst 3220 3216 3037 3246 3248
+ 3213 1
+ 51 3241
= 3250 3251
spec 980 3209 981
spec 3252 64 3253
subst 3215 3217 3038 3249 3254
+ 3210 59
+ 3213 69
= 3257 3250
refl 3256
law 3259
subst 3258 59 64 2948 3260
= 2799 2952
= 2798 1
+ 138 2803
spec 1567 2803 1568
+ 138 2789
+ 138 2797
= 3267 1566
= 2797 1
* 138 17
= 3270 1
* 51 17
+ 3272 3272
= 3273 1
+ 17 3272
= 3275 25
spec 56 5 610
refl 3184
law 3278
subst 3276 1515 5 3277 3279
+ 1 3272
= 3273 3281
refl 3181
law 3283
subst 3282 1515 5 3277 3284
subst 3274 3184 2803 3280 3285
spec 3194 5 3195
subst 3271 3181 2803 3286 3287
= 2797 2945
refl 2789
law 3290
subst 3289 1572 138 1582 3291
subst 3269 3178 2803 3288 3292
refl 3266
law 3294
subst 3268 2789 2803 3293 3295
+ 1 2797
= 2798 3297
refl 2790
law 3299
subst 3298 1572 138 1582 3300
subst 3263 3266 3264 3296 3301
subst 3263 3264 3210 3265 3302
refl 2791
law 3304
subst 3262 2790 3210 3303 3305
subst 3208 3256 3211 3261 3306
subst 3208 3211 3038 3255 3307
refl 2793
law 3309
subst 3207 2791 3038 3308 3310
subst 3036 3173 3040 3205 3311
subst 3036 3040 2808 3172 3312
refl 3033
law 3314
subst 3035 2793 2808 3313 3315
+ 1 2800
= 2801 3317
= 2766 1
= 2766 168
= 2765 633
= 2764 1
= 2764 2319
refl 424
law 3324
subst 3323 170 0 1031 3325
subst 3322 2244 128 2318 3326
subst 3322 128 0 637 3327
refl 425
law 3329
subst 3321 424 0 3328 3330
subst 2783 129 51 632 3331
refl 2788
law 3333
subst 3320 425 51 3332 3334
subst 3319 1572 138 1582 3335
refl 2794
law 3337
subst 3318 2788 138 3336 3338
subst 2802 3033 3031 3316 3339
subst 2802 3031 2810 3032 3340
subst 2802 2810 423 3030 3341
mp 2795 2796 3342
intro 3343
mp 2774 2787 3344
subst 2811 423 425 610 3027
mp 2763 3345 3346
intro 3347
mp 426 3348 610
intro 3349
dne 3350
intro 3351
mp 433 610 3352
mp 430 610 2423
intro 3354
dne 3355
mp 379 2420 3356
intro 3357
mp 427 610 2464
intro 3359
dne 3360
mp 374 2461 3361
intro 3362
mp 428 3363 610
intro 3364
dne 3365
intro 3366
mp 429 610 3367
mp 431 3358 3368
intro 3369
mp 432 3370 610
intro 3371
dne 3372
intro 3373
mp 434 3353 3374
intro 3375
mp 437 610 3376
+ 2207 921
+ 3378 0
s 3379
+ 3380 1
+ 123 2768
+ 3382 51
= 3381 3383
imp 3384 84
all 3385
imp 3386 84
+ 2220 932
+ 3388 0
s 3389
+ 3390 1
= 3391 5
imp 3392 84
all 3393
imp 3394 84
= 3379 1
imp 3396 84
imp 3395 3397
spec 120 439 610
spec 3398 441 3399
s 439
s 1572
s 3402
+ 3403 2789
+ 3404 59
+ 3405 2792
+ 3401 3406
= 3407 441
spec 3385 3406 610
+ 3403 2797
+ 3410 69
+ 3411 2789
+ 3380 3412
= 3413 1
+ 51 2810
= 1 3383
= 3383 1
+ 2810 51
+ 2827 51
= 3419 1
+ 2809 51
+ 51 3421
+ 2826 51
+ 51 3423
= 3424 958
= 3423 1
+ 2808 51
+ 51 3427
+ 2825 51
+ 51 3429
= 3430 958
= 3429 1
+ 2807 51
+ 51 3433
+ 2824 51
+ 51 3435
= 3436 958
= 3435 1
+ 2806 51
+ 51 3439
+ 2823 51
+ 51 3441
= 3442 958
= 3441 1
+ 2805 51
+ 1 3445
+ 2822 51
+ 5 3447
= 3448 8
= 3447 1
+ 1 3037
spec 2864 2804 2866
+ 2804 51
+ 1 3453
+ 2821 51
+ 5 3455
= 3456 8
= 3455 1
+ 64 3209
+ 2819 958
+ 51 2917
= 3460 3461
spec 3077 51 3078
spec 3462 2803 3463
+ 2803 51
+ 64 3465
+ 2820 51
+ 2819 3467
= 3468 2917
= 3467 1
+ 5 965
+ 17 958
= 3472 2267
spec 2924 51 2925
spec 3473 5 3474
+ 5 969
+ 17 2257
= 3477 25
refl 3476
law 3479
subst 3478 969 965 2262 3480
spec 3130 51 3136
subst 3470 3476 3471 3481 3482
subst 3470 3471 3209 3475 3483
refl 3466
law 3485
subst 3469 3465 3209 3484 3486
spec 3145 51 3151
subst 3458 3466 3459 3487 3488
subst 3458 3459 3037 3464 3489
refl 3454
law 3491
subst 3457 3453 3037 3490 3492
+ 2822 1
+ 5 3143
= 3494 3495
spec 23 1 610
spec 22 2804 3497
spec 3496 51 3498
subst 3450 3454 3451 3493 3499
subst 3450 3451 2839 3452 3500
refl 3446
law 3502
subst 3449 3445 2839 3501 3503
+ 2823 1
+ 5 3494
= 3505 3506
spec 22 2805 3497
spec 3507 51 3508
subst 3444 3446 2858 3504 3509
subst 3444 2858 2807 2867 3510
refl 3440
law 3512
subst 3443 3439 2807 3511 3513
+ 2824 1
+ 51 3505
= 3515 3516
spec 980 2806 981
spec 3517 51 3518
subst 3438 3440 2808 3514 3519
refl 3434
law 3521
subst 3437 3433 2808 3520 3522
+ 2825 1
+ 51 3515
= 3524 3525
spec 980 2807 981
spec 3526 51 3527
subst 3432 3434 2809 3523 3528
refl 3428
law 3530
subst 3431 3427 2809 3529 3531
+ 2826 1
+ 51 3524
= 3533 3534
spec 980 2808 981
spec 3535 51 3536
subst 3426 3428 2810 3532 3537
refl 3422
law 3539
subst 3425 3421 2810 3538 3540
+ 51 3533
= 2829 3542
spec 980 2809 981
spec 3543 51 3544
subst 3420 3422 3415 3541 3545
= 3383 633
= 3382 1
+ 0 2810
spec 3 2810 610
+ 0 421
+ 0 2768
= 3552 2
refl 3551
law 3554
subst 3553 421 2810 3020 3555
+ 1 2768
= 3382 3557
refl 440
law 3559
subst 3558 123 0 641 3560
subst 3548 3551 3549 3556 3561
subst 3548 3549 2810 3550 3562
refl 441
law 3564
subst 3547 440 2810 3563 3565
subst 3417 3418 3415 3546 3566
subst 3416 441 3415 3567 3565
+ 51 3406
+ 51 3412
= 3570 958
= 3412 1
+ 51 3038
+ 51 3573
+ 3574 3039
+ 51 3042
+ 51 3576
+ 3577 2803
= 3578 1
+ 3573 3039
+ 51 3580
+ 3576 2803
+ 51 3582
= 3583 958
= 3582 1
+ 51 3040
+ 51 3043
= 3587 958
refl 3586
law 3589
subst 3588 3040 2808 3172 3590
+ 3576 1
+ 51 3167
= 3592 3593
spec 980 3038 981
spec 3594 3039 3595
subst 3585 3586 2809 3591 3596
refl 3581
law 3598
subst 3584 3580 2809 3597 3599
+ 3577 1
+ 51 3592
= 3601 3602
spec 980 3573 981
spec 3603 3039 3604
subst 3579 3581 2810 3600 3605
+ 3574 2792
+ 3577 2789
= 3608 3601
refl 3607
law 3610
subst 3609 2792 3039 3202 3611
= 3412 3206
= 3411 1
+ 51 3210
+ 51 3615
+ 3616 64
+ 51 3213
+ 51 3618
+ 3619 2819
= 3620 1
+ 3615 64
+ 51 3622
+ 3618 2819
+ 51 3624
= 3625 958
= 3624 1
+ 51 3211
+ 51 3214
= 3629 958
refl 3628
law 3631
subst 3630 3211 3038 3255 3632
+ 3618 1
+ 51 3250
= 3634 3635
spec 980 3210 981
spec 3636 64 3637
subst 3627 3628 3573 3633 3638
refl 3623
law 3640
subst 3626 3622 3573 3639 3641
+ 3619 1
+ 51 3634
= 3643 3644
spec 980 3615 981
spec 3645 64 3646
subst 3621 3623 3574 3642 3647
+ 3616 59
+ 3619 69
= 3650 3643
refl 3649
law 3652
subst 3651 59 64 2948 3653
= 3411 2952
= 3410 1
+ 51 138
+ 51 3657
+ 3658 2803
+ 3658 2820
= 3660 1
+ 3657 2803
+ 51 3662
+ 3657 2820
+ 51 3664
= 3665 958
= 3664 1
+ 51 3264
+ 138 2820
+ 51 3669
= 3670 958
refl 3668
law 3672
subst 3671 3264 3210 3265 3673
+ 3657 1
+ 51 1566
= 3675 3676
spec 980 138 981
spec 3677 2803 3678
subst 3667 3668 3615 3674 3679
refl 3663
law 3681
subst 3666 3662 3615 3680 3682
+ 3658 1
+ 51 3675
= 3684 3685
spec 980 3657 981
spec 3686 2803 3687
subst 3661 3663 3616 3683 3688
+ 3658 2789
+ 3658 2797
= 3691 3684
refl 3690
law 3693
subst 3692 2789 2803 3293 3694
= 3410 3297
= 3403 1
+ 3657 51
= 3698 1
+ 138 51
+ 51 3700
= 3701 958
spec 1567 51 1568
refl 3701
law 3704
subst 3702 3700 3657 3703 3705
spec 3677 51 3678
subst 3699 3701 3658 3706 3707
s 3657
= 1 3698
+ 3657 0
s 3711
= 3712 168
add0 3657
law 3714
refl 3712
law 3716
subst 3713 3711 3657 3715 3717
addS 3657 0
law 3719
subst 3699 3712 3709 3718 3720
refl 3698
law 3722
subst 3710 3698 3709 3721 3723
= 3403 168
= 3402 1
s 138
= 1 3700
= 3700 1
+ 138 0
s 3730
= 3731 168
add0 138
law 3733
refl 3731
law 3735
subst 3732 3730 138 3734 3736
addS 138 0
law 3738
subst 3729 3731 3727 3737 3739
refl 3700
law 3741
subst 3728 3700 3727 3740 3742
= 3402 168
refl 3402
law 3745
subst 3744 1572 138 1582 3746
subst 3726 3727 3700 3743 3747
subst 3726 3700 3657 3703 3748
refl 3403
law 3750
subst 3725 3402 3657 3749 3751
subst 3697 3709 3698 3724 3752
subst 3697 3698 3658 3708 3753
refl 3404
law 3755
subst 3696 3403 3658 3754 3756
subst 3656 3690 3659 3695 3757
subst 3656 3659 3616 3689 3758
refl 3405
law 3760
subst 3655 3404 3616 3759 3761
subst 3614 3649 3617 3654 3762
subst 3614 3617 3574 3648 3763
refl 3406
law 3765
subst 3613 3405 3574 3764 3766
subst 3572 3607 3575 3612 3767
subst 3572 3575 2810 3606 3768
refl 3569
law 3770
subst 3571 3406 2810 3769 3771
+ 1 3412
= 3413 3773
= 3380 168
= 3379 659
= 3378 1
= 3378 1127
refl 438
law 3779
subst 3778 367 0 2315 3780
subst 3777 1121 128 1126 3781
subst 3777 128 0 637 3782
refl 439
law 3784
subst 3776 438 0 3783 3785
subst 3396 128 0 637 3786
refl 3401
law 3788
subst 3775 439 0 3787 3789
refl 3407
law 3791
subst 3774 3401 51 3790 3792
subst 3414 3569 3415 3772 3793
subst 3414 3415 441 3568 3794
mp 3408 3409 3795
intro 3796
mp 3387 3400 3797
mp 442 3798 610
intro 3799
dne 3800
intro 3801
mp 449 610 3802
mp 446 610 2423
intro 3804
dne 3805
mp 379 2420 3806
intro 3807
mp 443 610 2464
intro 3809
dne 3810
mp 374 2461 3811
intro 3812
mp 444 3813 610
intro 3814
dne 3815
intro 3816
mp 445 610 3817
mp 447 3808 3818
intro 3819
mp 448 3820 610
intro 3821
dne 3822
intro 3823
mp 450 3803 3824
intro 3825
mp 453 610 3826
+ 2212 0
s 3828
+ 3829 1
+ 2208 51
= 3830 3831
imp 3832 84
all 3833
imp 3834 84
+ 123 2220
+ 3836 0
s 3837
+ 3838 1
= 3839 5
imp 3840 84
all 3841
imp 3842 84
= 3828 1
imp 3844 84
imp 3843 3845
spec 120 454 610
spec 3846 455 3847
s 454
+ 3849 0
= 3850 455
spec 3833 0 610
+ 3829 0
= 3853 1
= 1 3831
= 3831 1
= 3831 633
refl 455
law 3858
subst 3857 368 0 2340 3859
subst 3856 129 51 632 3860
subst 3855 455 51 3861 3859
= 3853 659
= 3829 168
= 3828 659
refl 454
law 3866
subst 3865 370 0 2325 3867
subst 3844 128 0 637 3868
refl 3849
law 3870
subst 3864 454 0 3869 3871
refl 3850
law 3873
subst 3863 3849 51 3872 3874
subst 3854 131 51 658 3875
subst 3854 51 455 3862 3876
mp 3851 3852 3877
intro 3878
mp 3835 3848 3879
mp 456 3880 610
intro 3881
dne 3882
intro 3883
mp 465 610 3884
mp 461 610 610
intro 3886
intro 3887
mp 462 610 3888
intro 3889
dne 3890
mp 461 2458 3891
intro 3892
mp 457 610 610
intro 3894
intro 3895
mp 458 610 3896
intro 3897
dne 3898
mp 457 2417 3899
intro 3900
mp 459 3901 610
intro 3902
dne 3903
intro 3904
mp 460 610 3905
mp 463 3893 3906
intro 3907
mp 464 3908 610
intro 3909
dne 3910
intro 3911
mp 466 3885 3912
intro 3913
mp 469 610 3914
+ 2485 0
s 3916
+ 3917 1
+ 2490 51
= 3918 3919
imp 3920 84
all 3921
imp 3922 84
+ 2496 0
s 3924
+ 3925 1
= 3926 5
imp 3927 84
all 3928
imp 3929 84
= 3916 1
imp 3931 84
imp 3930 3932
spec 120 470 610
spec 3933 471 3934
s 470
+ 3936 1716
= 3937 471
spec 3921 1716 610
+ 3917 2369
= 3940 1
= 1 3919
= 3919 1
= 3919 633
refl 471
law 3945
subst 3944 389 1493 2591 3946
subst 3943 1723 2372 2388 3947
subst 3942 471 2372 3948 3946
= 3940 2408
= 3917 168
= 3916 659
refl 470
law 3953
subst 3952 391 0 2607 3954
subst 3931 128 0 637 3955
refl 3936
law 3957
subst 3951 470 0 3956 3958
refl 3937
law 3960
subst 3950 3936 51 3959 3961
subst 3941 1759 2372 2407 3962
subst 3941 2372 471 3949 3963
mp 3938 3939 3964
intro 3965
mp 3923 3935 3966
mp 472 3967 610
intro 3968
dne 3969
intro 3970
mp 479 610 3971
mp 476 610 3888
intro 3973
dne 3974
mp 461 2458 3975
intro 3976
mp 473 610 3896
intro 3978
dne 3979
mp 457 2417 3980
intro 3981
mp 474 3982 610
intro 3983
dne 3984
intro 3985
mp 475 610 3986
mp 477 3977 3987
intro 3988
mp 478 3989 610
intro 3990
dne 3991
intro 3992
mp 480 3972 3993
intro 3994
mp 483 610 3995
= 485 484
+ 2656 51
s 3998
+ 3999 1
+ 2660 0
= 4000 4001
imp 4002 84
all 4003
imp 4004 84
+ 2666 51
s 4006
+ 4007 1
= 4008 5
imp 4009 84
all 4010
imp 4011 84
= 3998 1
imp 4013 84
imp 4012 4014
spec 120 485 610
spec 4015 484 4016
s 485
+ 4018 5
= 4019 484
spec 4003 5 610
+ 3999 17
= 4022 1
= 1 4001
= 4001 1
= 4001 659
refl 484
law 4027
subst 4026 407 1493 2703 4028
subst 4025 2441 1493 2443 4029
subst 4024 484 1493 4030 4028
= 4022 42
= 3999 1
= 3999 168
= 3998 633
refl 485
law 4036
subst 4035 405 0 2718 4037
subst 4013 129 51 632 4038
refl 4018
law 4040
subst 4034 485 51 4039 4041
subst 4033 1572 138 1582 4042
refl 4019
law 4044
subst 4032 4018 138 4043 4045
subst 4023 2398 1493 2399 4046
subst 4023 1493 484 4031 4047
mp 4020 4021 4048
intro 4049
mp 4005 4017 4050
subst 4024 484 485 610 4028
mp 3997 4051 4052
intro 4053
mp 486 4054 610
intro 4055
dne 4056
intro 4057
mp 493 610 4058
mp 490 610 3888
intro 4060
dne 4061
mp 461 2458 4062
intro 4063
mp 487 610 3896
intro 4065
dne 4066
mp 457 2417 4067
intro 4068
mp 488 4069 610
intro 4070
dne 4071
intro 4072
mp 489 610 4073
mp 491 4064 4074
intro 4075
mp 492 4076 610
intro 4077
dne 4078
intro 4079
mp 494 4059 4080
intro 4081
mp 497 610 4082
+ 2764 0
s 4084
+ 4085 1
+ 2769 51
= 4086 4087
imp 4088 84
all 4089
imp 4090 84
+ 2775 0
s 4092
+ 4093 1
= 4094 5
imp 4095 84
all 4096
imp 4097 84
= 4084 1
imp 4099 84
imp 4098 4100
spec 120 498 610
spec 4101 499 4102
s 498
+ 4104 3406
= 4105 499
spec 4089 3406 610
+ 4085 3412
= 4108 1
= 1 4087
= 4087 1
= 4087 633
refl 499
law 4113
subst 4112 422 2810 3025 4114
subst 4111 3418 3415 3546 4115
subst 4110 499 3415 4116 4114
= 4108 3773
= 4085 168
= 4084 659
refl 498
law 4121
subst 4120 424 0 3328 4122
subst 4099 128 0 637 4123
refl 4104
law 4125
subst 4119 498 0 4124 4126
refl 4105
law 4128
subst 4118 4104 51 4127 4129
subst 4109 3569 3415 3772 4130
subst 4109 3415 499 4117 4131
mp 4106 4107 4132
intro 4133
mp 4091 4103 4134
mp 500 4135 610
intro 4136
dne 4137
intro 4138
mp 507 610 4139
mp 504 610 3888
intro 4141
dne 4142
mp 461 2458 4143
intro 4144
mp 501 610 3896
intro 4146
dne 4147
mp 457 2417 4148
intro 4149
mp 502 4150 610
intro 4151
dne 4152
intro 4153
mp 503 610 4154
mp 505 4145 4155
intro 4156
mp 506 4157 610
intro 4158
dne 4159
intro 4160
mp 508 4140 4161
intro 4162
mp 511 610 4163
= 513 512
+ 3378 51
s 4166
+ 4167 1
+ 3382 0
= 4168 4169
imp 4170 84
all 4171
imp 4172 84
+ 3388 51
s 4174
+ 4175 1
= 4176 5
imp 4177 84
all 4178
imp 4179 84
= 4166 1
imp 4181 84
imp 4180 4182
spec 120 513 610
spec 4183 512 4184
s 513
+ 4186 2793
= 4187 512
spec 4171 2793 610
+ 4167 2800
= 4190 1
= 1 4169
= 4169 1
= 4169 659
refl 512
law 4195
subst 4194 440 2810 3563 4196
subst 4193 2813 2810 2815 4197
subst 4192 512 2810 4198 4196
= 4190 3317
= 4167 1
= 4167 168
= 4166 633
refl 513
law 4204
subst 4203 438 0 3783 4205
subst 4181 129 51 632 4206
refl 4186
law 4208
subst 4202 513 51 4207 4209
subst 4201 1572 138 1582 4210
refl 4187
law 4212
subst 4200 4186 138 4211 4213
subst 4191 3033 3031 3316 4214
subst 4191 3031 2810 3032 4215
subst 4191 2810 512 4199 4216
mp 4188 4189 4217
intro 4218
mp 4173 4185 4219
subst 4192 512 513 610 4196
mp 4165 4220 4221
intro 4222
mp 514 4223 610
intro 4224
dne 4225
intro 4226
mp 521 610 4227
mp 518 610 3888
intro 4229
dne 4230
mp 461 2458 4231
intro 4232
mp 515 610 3896
intro 4234
dne 4235
mp 457 2417 4236
intro 4237
mp 516 4238 610
intro 4239
dne 4240
intro 4241
mp 517 610 4242
mp 519 4233 4243
intro 4244
mp 520 4245 610
intro 4246
dne 4247
intro 4248
mp 522 4228 4249
intro 4250
mp 525 4164 4251
intro 4252
mp 528 4083 4253
intro 4254
mp 531 3996 4255
intro 4256
mp 534 3915 4257
intro 4258
mp 537 3827 4259
intro 4260
mp 540 3377 4261
intro 4262
mp 543 2762 4263
intro 4264
mp 546 2655 4265
intro 4266
mp 549 2483 4267
intro 4268
mp 552 2206 4269
intro 4270
mp 555 2116 4271
intro 4272
mp 558 2029 4273
intro 4274
mp 561 1999 4275
intro 4276
mp 564 1928 4277
intro 4278
mp 567 1854 4279
intro 4280
mp 570 1687 4281
intro 4282
mp 573 1453 4283
intro 4284
mp 576 1359 4285
intro 4286
mp 579 1305 4287
intro 4288
mp 582 1185 4289
intro 4290
mp 585 1088 4291
intro 4292
mp 588 920 4293
intro 4294
mp 591 833 4295
intro 4296
mp 594 751 4297
intro 4298
gen 4299
gen 4300
intro 4301
= 113 17
imp 4303 84
all 4304
imp 4305 84
spec 110 5 610
= 8 17
imp 4308 84
all 4309
imp 4310 84
+ 2218 1
= 4312 17
imp 4313 84
all 4314
imp 4315 84
= 4312 5
imp 4317 84
all 4318
imp 4319 84
imp 87 4320
imp 4316 4321
v n4
s 4323
+ 4324 1
= 4325 17
imp 4326 84
all 4327
imp 4328 84
= 4325 5
imp 4330 84
all 4331
imp 4332 84
imp 87 4333
imp 4329 4334
all 4335
spec 104 6 610
spec 4336 1 4337
spec 4322 5 4338
mp 117 4339 610
= 1 5
spec 89 1 610
spec 88 5 4342
= 1 17
refl 5
law 4345
subst 4344 5 1 610 4346
mp 4341 4343 4347
mp 4311 4340 4348
mp 4306 4307 4349
intro 4350
intro 4351
gen 4352
gen 4353
mp 121 4302 4354
intro 4355
= 168 0
nz 1
law 4358
+ 5 168
= 4360 1008
+ 1 6
= 4362 659
= 6 0
imp 4363 4364
+ 1 112
= 4366 13
= 112 5
imp 4367 4368
all 4369
spec 46 168 610
spec 4370 0 4371
spec 4365 5 4372
+ 17 6
= 4374 1
+ 112 5
= 4376 1
= 1 2292
refl 1008
law 4379
subst 4378 1008 5 2296 4380
subst 4377 5 1008 4381 610
+ 51 13
= 1 4376
+ 2254 5
= 4385 1
+ 51 18
= 4387 958
refl 978
law 4389
subst 4388 8 13 3119 4390
spec 2268 1 2269
subst 4386 978 4383 4391 4392
= 4376 13
refl 7
law 4395
subst 4394 6 965 2306 4396
subst 4377 977 4383 4393 4397
subst 4384 7 4383 4398 4396
+ 17 965
= 4400 1
spec 3473 1 3474
subst 4401 978 4383 4391 4402
= 4374 25
refl 4360
law 4405
subst 4404 168 958 1022 4406
subst 4375 2863 4383 4403 4407
subst 4375 4383 7 4399 4408
subst 4375 7 1008 4382 4409
mp 4361 4373 4410
mp 4357 4359 4411
mp 84 610 4412
intro 4413
gen 4414
mp 108 610 4415
intro 4416
dne 4417
intro 4418
gen 4419
mp 111 4356 4420
intro 4421
+ 4323 1
= 4423 17
imp 4424 84
all 4425
imp 4426 84
v n5
+ 4428 1
= 4429 91
imp 4430 84
all 4431
imp 4432 84
+ 4323 8
= 4434 17
spec 4431 8 610
+ 4428 18
= 4437 1
= 1 91
+ 4323 5
= 1 4440
refl 92
law 4442
subst 4441 92 17 610 4443
refl 17
law 4445
subst 4439 17 92 4444 4446
= 4437 13
= 1 4323
+ 4428 17
= 1 4450
refl 4440
law 4452
subst 4451 4440 91 610 4453
refl 91
law 4455
subst 4449 91 4440 4454 4456
+ 5 4323
+ 1 4458
+ 4440 1
+ 4450 5
= 1 4461
= 4461 1
+ 4458 1
+ 17 4428
+ 4465 5
= 4466 1
+ 1 4323
+ 5 4468
spec 32 4323 3103
+ 5 4423
+ 4428 5
+ 17 4472
= 4473 25
+ 1 4428
= 4429 4475
spec 15 4323 610
spec 4476 1 4477
refl 4471
law 4479
subst 4474 4423 4468 4478 4480
+ 4465 1
+ 17 4429
= 4482 4483
spec 3134 4323 3135
spec 4484 1 4485
subst 4467 4471 4469 4481 4486
subst 4467 4469 4459 4470 4487
= 4461 13
spec 4476 5 4477
refl 4460
law 4491
subst 4489 4440 4458 4490 4492
subst 4463 4464 4459 4488 4493
subst 4462 4460 4459 4494 4492
+ 4323 13
+ 4428 3094
= 4497 1
+ 1 4440
+ 5 4450
= 4500 8
refl 4499
law 4502
subst 4501 4440 4458 4490 4503
+ 4428 8
+ 5 4429
= 4505 4506
v n6
+ 4508 8
+ 4508 1
+ 5 4510
= 4509 4511
all 4512
spec 34 4323 610
spec 4513 1 4514
spec 4507 5 4515
subst 4498 4499 4459 4504 4516
= 4437 4429
refl 4434
law 4519
subst 4518 8 13 3119 4520
subst 4438 4496 4459 4517 4521
subst 4438 4459 4460 4495 4522
subst 4448 4440 91 4457 4523
subst 4438 92 17 4447 4524
mp 4435 4436 4525
intro 4526
mp 4433 610 4527
intro 4528
gen 4529
mp 95 610 4530
intro 4531
dne 4532
mp 4427 610 4533
intro 4534
gen 4535
mp 95 610 4536
intro 4537
dne 4538
intro 4539
intro 4540
gen 4541
gen 4542
gen 4543
mp 105 4422 4544
intro 4545
= 1008 1
spec 85 0 610
= 2292 1
subst 4549 5 1 610 2296
mp 4547 4548 4550
intro 4551
intro 4552
gen 4553
gen 4554
mp 90 4546 4555
intro 4556
+ 91 17
* 4558 5
= 4559 1
* 1 18
* 5 4558
= 4562 1
+ 2945 64
* 5 91
+ 4565 2819
= 4566 1
+ 70 64
+ 2962 2819
+ 2962 1
= 4569 4570
spec 66 1 610
spec 65 5 4572
refl 4568
law 4574
subst 4571 64 59 4573 4575
+ 1 2819
= 4566 4577
spec 65 17 4572
refl 4564
law 4580
subst 4578 2945 70 4579 4581
subst 4567 4568 77 4576 4582
* 5 92
+ 4565 59
= 4584 4585
spec 74 1 610
spec 73 17 4587
spec 4586 5 4588
subst 4563 4564 77 4583 4589
* 4558 1
* 1 4558
= 4591 4592
spec 66 18 610
spec 4593 1 4594
subst 4560 4561 77 4590 4595
gen 4596
gen 4597
gen 4598
mp 81 4557 4599
intro 4600
* 17 4360
* 17 168
+ 69 4603
= 4602 4604
imp 72 4605
all 4606
* 5 659
* 5 0
+ 59 4609
= 4608 4610
ind 72
* 17 1008
= 4613 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4617 4618
* 17 0
= 1 4620
mul0 5
law 4622
refl 4609
law 4624
subst 4621 4609 0 4623 4625
refl 4616
law 4627
subst 4619 0 4609 4626 4628
= 1 4617
add0 59
law 4631
subst 4630 4616 59 4632 4628
subst 4615 4616 4610 4629 4633
= 4613 70
refl 4608
law 4636
subst 4635 659 1 1012 4637
subst 4614 59 4610 4634 4638
mp 4611 4612 4639
* 91 4374
= 4641 1
* 17 9
s 18
* 91 4644
= 4645 1
+ 68 17
* 91 18
+ 4648 91
= 4649 1
+ 71 17
* 91 17
+ 4652 2962
+ 4653 91
= 4654 1
+ 70 17
+ 69 4656
+ 2962 91
+ 4652 4658
+ 4652 1
= 4659 4660
* 91 6
= 1 4662
mulS 17 1
law 4664
refl 4603
law 4666
subst 4663 4603 4656 4665 4667
refl 4657
law 4669
subst 4661 4656 4603 4668 4670
+ 4653 1
+ 4652 4570
= 4672 4673
* 4323 91
+ 4675 5
+ 4676 1
+ 4675 8
= 4677 4678
all 4679
spec 23 69 610
spec 4680 70 4681
spec 4674 17 4682
subst 4655 4657 4604 4671 4683
+ 1 91
= 4649 4685
refl 4647
law 4687
subst 4686 68 71 610 4688
subst 4650 4651 4604 4684 4689
mulS 17 8
law 4691
subst 4646 4647 4604 4690 4692
= 4641 2963
addS 5 1
law 4695
refl 4602
law 4697
subst 4694 4360 9 4696 4698
subst 4642 4643 4604 4693 4699
intro 4700
gen 4701
mp 4607 4640 4702
gen 4703
gen 4704
mp 75 4601 4705
intro 4706
* 5 168
* 168 5
= 4708 4709
imp 65 4710
all 4711
= 2251 48
ind 65
= 4609 1
* 0 5
= 1 4716
spec 49 1 610
refl 48
law 4719
subst 4717 48 0 4718 4720
mul0 1
law 4722
subst 4715 0 48 4721 4723
mp 4713 4714 4724
* 17 6
= 4726 1
+ 59 5
+ 69 17
= 4729 1
* 6 17
= 1 4731
spec 62 1 610
spec 61 5 4733
refl 4709
law 4735
subst 4732 4709 2915 4734 4736
= 4729 42
refl 4728
law 4739
subst 4738 59 64 610 4740
subst 4730 2915 4709 4737 4741
mulS 5 1
law 4743
subst 4727 4728 4709 4742 4744
intro 4745
gen 4746
mp 4712 4725 4747
gen 4748
mp 67 4707 4749
intro 4750
* 6 168
+ 4708 168
= 4752 4753
imp 61 4754
all 4755
* 168 0
+ 2251 0
= 4757 4758
ind 61
* 6 0
= 4761 1
= 0 1
+ 4609 0
= 1 4764
add0 2251
law 4766
refl 4758
law 4768
subst 4765 4758 2251 4767 4769
= 1 4609
refl 2251
law 4772
subst 4771 2251 0 4723 4773
subst 4763 2251 4758 4770 4774
mul0 168
law 4776
subst 4762 0 4758 4775 4777
mp 4759 4760 4778
* 112 6
= 4780 1
+ 58 6
* 112 5
+ 4783 112
= 4784 1
+ 60 6
+ 69 5
+ 4787 112
= 4788 1
+ 60 5
s 4790
+ 4787 17
s 4792
= 4793 1
+ 4728 1
s 4795
+ 4729 5
s 4797
= 4798 1
+ 4728 168
+ 4729 6
= 4801 4362
= 1 4726
refl 4708
law 4804
subst 4803 4708 4728 4744 4805
refl 4800
law 4807
subst 4802 4728 4708 4806 4808
= 1 4801
addS 4728 1
law 4811
subst 4810 4800 4796 4812 4808
subst 4799 4800 4753 4809 4813
= 4793 168
+ 4787 1
+ 4618 5
= 4816 4817
+ 4652 5
+ 4819 1
+ 4660 5
= 4820 4821
all 4822
spec 29 59 610
spec 4823 1 4824
spec 4818 5 4825
refl 4791
law 4827
subst 4815 4790 4795 4826 4828
subst 4794 4796 4753 4814 4829
addS 60 5
law 4831
subst 4789 4791 4753 4830 4832
= 4784 4366
refl 4782
law 4835
subst 4834 58 60 610 4836
subst 4785 4786 4753 4833 4837
mulS 6 1
law 4839
subst 4781 4782 4753 4838 4840
intro 4841
gen 4842
mp 4756 4779 4843
gen 4844
mp 63 4751 4845
intro 4846
* 51 168
= 4848 168
imp 56 4849
all 4850
= 211 0
ind 56
mp 4852 4853 1212
* 51 6
= 4855 1
+ 55 51
+ 1515 51
= 4858 1
+ 55 0
s 4860
+ 1515 0
s 4862
= 4863 1
s 55
s 1515
= 4866 168
refl 4865
law 4868
subst 4867 55 1 610 4869
= 4863 168
add0 55
law 4872
refl 4861
law 4874
subst 4871 4860 55 4873 4875
subst 4864 4865 168 4870 4876
addS 55 0
law 4878
subst 4859 4861 168 4877 4879
mulS 51 1
law 4881
subst 4856 4857 168 4880 4882
intro 4883
gen 4884
mp 4851 4854 4885
mp 57 4847 4886
intro 4887
= 2538 1
+ 2251 1
+ 4609 5
= 4891 1
spec 3 1 610
= 4891 13
refl 4890
law 4895
subst 4894 2251 0 4723 4896
subst 4892 2 1 4893 4897
mulS 1 0
law 4899
subst 4889 4890 1 4898 4900
gen 4901
mp 54 4888 4902
intro 4903
* 0 168
= 4905 0
imp 49 4906
all 4907
= 123 0
ind 49
mp 4909 4910 641
* 0 6
= 4912 1
+ 48 0
+ 4716 0
= 4915 1
add0 48
law 4917
subst 4916 48 0 610 4918
mulS 0 1
law 4920
subst 4913 4914 0 4919 4921
intro 4922
gen 4923
mp 4908 4911 4924
mp 50 4904 4925
intro 4926
= 92 25
= 91 17
imp 4928 4929
= 4423 8
= 4323 5
imp 4931 4932
all 4933
spec 40 17 610
spec 4934 5 4935
spec 4930 1 4936
= 3131 1
+ 5 91
= 4939 1
spec 14 5 972
subst 4940 13 8 4941 610
= 92 4685
spec 15 17 610
spec 4943 1 4944
subst 4938 42 8 4942 4945
mp 36 4937 4946
intro 4947
gen 4948
gen 4949
gen 4950
mp 47 4927 4951
intro 4952
+ 17 168
= 4954 4360
imp 4955 37
imp 38 4956
all 4957
= 1008 659
imp 4959 82
ind 38
= 17 1
subst 4549 659 1 1012 610
subst 4962 1008 1 4963 4381
intro 4964
mp 4960 4961 4965
s 25
= 4967 9
inj 25 8
law 4969
s 3131
= 4971 1
+ 91 6
= 4973 1
subst 4974 4360 9 4696 610
= 1 4973
addS 17 1
law 4977
refl 4954
law 4979
subst 4976 4954 4967 4978 4980
subst 4972 4954 9 4975 4981
mp 4968 4970 4982
mp 36 610 4983
intro 4984
intro 4985
gen 4986
mp 4958 4966 4987
gen 4988
gen 4989
mp 41 4953 4990
intro 4991
+ 91 18
= 4993 1
+ 4558 5
= 4995 1
+ 3094 1
+ 17 91
+ 4998 1
+ 17 92
= 4999 5000
spec 3134 17 3135
spec 5001 1 5002
= 4995 13
spec 4943 5 4944
refl 19
law 5006
subst 5004 18 3094 5005 5007
subst 4996 4997 31 5003 5008
= 1 4995
+ 4558 1
+ 91 25
= 5011 5012
= 4460 4434
all 5014
spec 23 17 610
spec 5015 5 5016
spec 5013 1 5017
subst 5010 19 20 5018 5007
subst 4994 19 31 5009 5019
gen 5020
gen 5021
gen 5022
mp 35 4992 5023
intro 5024
+ 17 13
+ 3131 17
= 1 5027
spec 5015 1 5016
spec 3133 5 5029
refl 26
law 5031
subst 5028 26 5026 5030 5032
= 4993 92
refl 20
law 5035
subst 5034 8 13 3119 5036
subst 4994 5026 26 5033 5037
subst 4996 20 26 5038 5018
gen 5039
gen 5040
gen 5041
mp 30 5025 5042
intro 5043
+ 18 168
+ 17 4360
= 5045 5046
imp 21 5047
all 5048
+ 8 0
+ 5 659
= 5050 5051
ind 21
+ 18 0
= 5054 1
= 18 25
= 1 1008
refl 659
law 5058
subst 5057 659 1 1012 5059
refl 8
law 5061
subst 5056 1 659 5060 5062
add0 8
law 5064
subst 5055 8 5051 5063 5065
mp 5052 5053 5066
+ 4558 6
= 5068 1
s 19
s 4995
= 5071 1
s 20
s 4993
= 5074 1
+ 17 9
+ 91 4644
= 5077 92
= 1 4374
subst 5079 4360 9 4696 4406
refl 5076
law 5081
subst 5078 9 4360 5080 5082
= 1 5077
addS 17 8
law 5085
subst 5084 5076 5073 5086 5082
subst 5075 5076 5046 5083 5087
= 5071 168
refl 5070
law 5090
subst 5089 19 20 610 5091
subst 5072 5073 5046 5088 5092
addS 18 1
law 5094
subst 5069 5070 5046 5093 5095
intro 5096
gen 5097
mp 5049 5067 5098
gen 5099
gen 5100
mp 24 5044 5101
intro 5102
+ 168 5
= 4360 5104
imp 14 5105
all 5106
= 659 2
ind 14
+ 0 5
= 1 5110
refl 2
law 5112
subst 5111 2 1 4893 5113
subst 4547 1 2 5114 1012
mp 5108 5109 5115
= 4644 1
s 13
+ 6 17
= 1 5119
spec 11 1 610
spec 10 5 5121
refl 5104
law 5123
subst 5120 5104 5118 5122 5124
= 4644 168
refl 9
law 5127
subst 5126 8 13 610 5128
subst 5117 5118 5104 5125 5129
subst 4375 9 5104 5130 4696
intro 5131
gen 5132
mp 5107 5116 5133
gen 5134
mp 16 5103 5135
intro 5136
+ 6 168
s 4360
= 5138 5139
imp 10 5140
all 5141
+ 168 0
= 5143 1007
ind 10
+ 6 0
= 5146 1
= 6 168
refl 168
law 5149
subst 5148 1 659 5060 5150
add0 168
law 5152
subst 5147 168 1007 5151 5153
mp 5144 5145 5154
+ 112 6
= 5156 1
s 7
s 4376
= 5159 1
s 9
s 4644
= 5162 168
refl 5161
law 5164
subst 5163 9 4360 5080 5165
= 5159 168
refl 5158
law 5168
subst 5167 7 9 610 5169
subst 5160 5161 5139 5166 5170
addS 6 1
law 5172
subst 5157 5158 5139 5171 5173
intro 5174
gen 5175
mp 5142 5155 5176
gen 5177
mp 12 5137 5178
intro 5179
+ 0 168
= 5181 168
imp 3 5182
all 5183
= 128 0
ind 3
mp 5185 5186 637
+ 0 6
= 5188 1
s 2
s 5110
= 5191 168
refl 5190
law 5193
subst 5192 2 1 610 5194
addS 0 1
law 5196
subst 5189 5190 168 5195 5197
intro 5198
gen 5199
mp 5184 5187 5200
mp 4 5180 5201"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False)) → ((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False)) → ((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)))) → False)) → False) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)))) → ((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))))) ∧ ((((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))))) ∧ ((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)))) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))))) ∧ (((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)))) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))))) ∧ ((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)))) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))))) ∧ (((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))))) ∧ (((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)))) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))))))))))))))))))))))))))))))) :=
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
