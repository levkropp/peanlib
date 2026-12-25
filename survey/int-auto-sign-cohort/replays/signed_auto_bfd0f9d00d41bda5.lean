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
s 0
+ 2 3
+ 2 0
= 4 5
+ 0 0
+ 0 3
= 7 8
bot
imp 9 10
= 8 7
imp 11 12
imp 6 13
* 0 3
+ 15 1
+ 16 3
+ 16 0
= 17 18
imp 19 13
+ 1 15
+ 21 3
+ 21 0
= 22 23
imp 24 13
v n0
s 26
s 27
* 0 28
+ 29 1
+ 30 3
+ 30 0
= 31 32
imp 33 13
+ 1 29
+ 35 3
+ 35 0
= 36 37
imp 38 13
* 3 0
+ 40 1
+ 41 3
+ 1 40
+ 43 0
= 42 44
+ 3 0
= 46 8
imp 47 10
+ 3 3
= 49 7
imp 48 50
imp 45 51
* 3 3
+ 53 1
+ 54 3
+ 15 40
+ 56 0
= 55 57
imp 58 51
+ 40 15
+ 60 3
+ 1 53
+ 62 0
= 61 63
imp 64 51
* 3 28
+ 66 1
+ 67 3
+ 29 40
+ 69 0
= 68 70
imp 71 51
+ 40 29
+ 73 3
+ 1 66
+ 75 0
= 74 76
imp 77 51
+ 43 3
+ 41 0
= 79 80
= 7 49
imp 82 10
= 8 46
imp 83 84
imp 81 85
+ 56 3
+ 54 0
= 87 88
imp 89 85
+ 62 3
+ 60 0
= 91 92
imp 93 85
+ 69 3
+ 67 0
= 95 96
imp 97 85
+ 75 3
+ 73 0
= 99 100
imp 101 85
v n1
s 103
s 104
* 105 0
+ 106 1
+ 107 3
+ 1 106
+ 109 0
= 108 110
+ 105 0
= 112 8
imp 113 10
+ 105 3
= 115 7
imp 114 116
imp 111 117
* 105 3
+ 119 1
+ 120 3
+ 15 106
+ 122 0
= 121 123
imp 124 117
+ 106 15
+ 126 3
+ 1 119
+ 128 0
= 127 129
imp 130 117
* 105 28
+ 132 1
+ 133 3
+ 29 106
+ 135 0
= 134 136
imp 137 117
+ 106 29
+ 139 3
+ 1 132
+ 141 0
= 140 142
imp 143 117
+ 109 3
+ 107 0
= 145 146
= 7 115
imp 148 10
= 8 112
imp 149 150
imp 147 151
+ 122 3
+ 120 0
= 153 154
imp 155 151
+ 128 3
+ 126 0
= 157 158
imp 159 151
+ 135 3
+ 133 0
= 161 162
imp 163 151
+ 141 3
+ 139 0
= 165 166
imp 167 151
imp 168 10
imp 164 169
imp 170 10
imp 171 10
imp 160 172
imp 173 10
imp 174 10
imp 156 175
imp 176 10
imp 177 10
imp 152 178
imp 179 10
imp 180 10
imp 144 181
imp 182 10
imp 183 10
imp 138 184
imp 185 10
imp 186 10
imp 131 187
imp 188 10
imp 189 10
imp 125 190
imp 191 10
imp 192 10
imp 118 193
imp 194 10
imp 195 10
imp 102 196
imp 197 10
imp 198 10
imp 98 199
imp 200 10
imp 201 10
imp 94 202
imp 203 10
imp 204 10
imp 90 205
imp 206 10
imp 207 10
imp 86 208
imp 209 10
imp 210 10
imp 78 211
imp 212 10
imp 213 10
imp 72 214
imp 215 10
imp 216 10
imp 65 217
imp 218 10
imp 219 10
imp 59 220
imp 221 10
imp 222 10
imp 52 223
imp 224 10
imp 225 10
imp 39 226
imp 227 10
imp 228 10
imp 34 229
imp 230 10
imp 231 10
imp 25 232
imp 233 10
imp 234 10
imp 20 235
imp 236 10
imp 237 10
imp 14 238
imp 239 10
all 240
all 241"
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
+ 124 51
+ 124 0
= 125 126
+ 0 0
+ 0 51
= 128 129
imp 130 84
= 129 128
imp 131 132
imp 127 133
+ 123 122
+ 135 51
+ 135 0
= 136 137
imp 138 133
s 1
s 140
* 0 141
+ 142 123
+ 143 51
+ 143 0
= 144 145
imp 146 133
+ 123 142
+ 148 51
+ 148 0
= 149 150
imp 151 133
* 51 0
+ 153 123
+ 154 51
+ 123 153
+ 156 0
= 155 157
+ 51 0
= 159 129
imp 160 84
+ 51 51
= 162 128
imp 161 163
imp 158 164
* 51 51
+ 166 123
+ 167 51
+ 122 153
+ 169 0
= 168 170
imp 171 164
+ 153 122
+ 173 51
+ 123 166
+ 175 0
= 174 176
imp 177 164
* 51 141
+ 179 123
+ 180 51
+ 142 153
+ 182 0
= 181 183
imp 184 164
+ 153 142
+ 186 51
+ 123 179
+ 188 0
= 187 189
imp 190 164
+ 156 51
+ 154 0
= 192 193
= 128 162
imp 195 84
= 129 159
imp 196 197
imp 194 198
+ 169 51
+ 167 0
= 200 201
imp 202 198
+ 175 51
+ 173 0
= 204 205
imp 206 198
+ 182 51
+ 180 0
= 208 209
imp 210 198
+ 188 51
+ 186 0
= 212 213
imp 214 198
s 6
* 216 0
+ 217 123
+ 218 51
+ 123 217
+ 220 0
= 219 221
+ 216 0
= 223 129
imp 224 84
+ 216 51
= 226 128
imp 225 227
imp 222 228
* 216 51
+ 230 123
+ 231 51
+ 122 217
+ 233 0
= 232 234
imp 235 228
+ 217 122
+ 237 51
+ 123 230
+ 239 0
= 238 240
imp 241 228
* 216 141
+ 243 123
+ 244 51
+ 142 217
+ 246 0
= 245 247
imp 248 228
+ 217 142
+ 250 51
+ 123 243
+ 252 0
= 251 253
imp 254 228
+ 220 51
+ 218 0
= 256 257
= 128 226
imp 259 84
= 129 223
imp 260 261
imp 258 262
+ 233 51
+ 231 0
= 264 265
imp 266 262
+ 239 51
+ 237 0
= 268 269
imp 270 262
+ 246 51
+ 244 0
= 272 273
imp 274 262
+ 252 51
+ 250 0
= 276 277
imp 278 262
imp 279 84
imp 275 280
imp 281 84
imp 282 84
imp 271 283
imp 284 84
imp 285 84
imp 267 286
imp 287 84
imp 288 84
imp 263 289
imp 290 84
imp 291 84
imp 255 292
imp 293 84
imp 294 84
imp 249 295
imp 296 84
imp 297 84
imp 242 298
imp 299 84
imp 300 84
imp 236 301
imp 302 84
imp 303 84
imp 229 304
imp 305 84
imp 306 84
imp 215 307
imp 308 84
imp 309 84
imp 211 310
imp 311 84
imp 312 84
imp 207 313
imp 314 84
imp 315 84
imp 203 316
imp 317 84
imp 318 84
imp 199 319
imp 320 84
imp 321 84
imp 191 322
imp 323 84
imp 324 84
imp 185 325
imp 326 84
imp 327 84
imp 178 328
imp 329 84
imp 330 84
imp 172 331
imp 332 84
imp 333 84
imp 165 334
imp 335 84
imp 336 84
imp 152 337
imp 338 84
imp 339 84
imp 147 340
imp 341 84
imp 342 84
imp 139 343
imp 344 84
imp 345 84
imp 134 346
imp 347 84
+ 123 123
+ 349 51
+ 349 0
= 350 351
imp 352 133
hyp
= 351 350
s 351
+ 356 1
= 357 350
imp 358 84
all 359
imp 360 84
= 357 5
imp 362 84
all 363
imp 364 84
= 351 1
imp 366 84
imp 365 367
spec 120 351 354
spec 368 350 369
+ 356 0
= 371 350
spec 359 0 354
= 371 1
= 1 350
= 350 1
spec 3 51 354
+ 1 51
= 350 378
= 349 1
add0 0
law 381
+ 0 123
= 383 2
mul0 0
law 385
refl 383
law 387
subst 384 123 0 386 388
+ 1 123
= 349 390
refl 349
law 392
subst 391 123 0 386 393
subst 380 383 128 389 394
subst 380 128 0 382 395
refl 350
law 397
subst 379 349 0 396 398
subst 376 129 51 377 399
subst 375 350 51 400 398
add0 51
law 402
+ 1 0
= 371 404
= 356 140
= 351 404
refl 351
law 408
subst 407 349 0 396 409
subst 366 128 0 382 410
refl 356
law 412
subst 406 351 0 411 413
refl 371
law 415
subst 405 356 51 414 416
subst 374 159 51 403 417
subst 374 51 350 401 418
mp 372 373 419
intro 420
mp 361 370 421
subst 375 350 351 354 398
mp 355 422 423
intro 424
mp 352 425 354
intro 426
dne 427
intro 428
mp 353 354 429
= 126 125
s 126
+ 432 1
= 433 125
imp 434 84
all 435
imp 436 84
= 433 5
imp 438 84
all 439
imp 440 84
= 126 1
imp 442 84
imp 441 443
spec 120 126 354
spec 444 125 445
+ 432 0
= 447 125
spec 435 0 354
= 447 1
= 1 125
= 125 1
= 125 378
= 124 1
= 124 390
spec 49 51 354
refl 124
law 457
subst 455 122 0 456 458
subst 454 383 128 389 459
subst 454 128 0 382 460
refl 125
law 462
subst 453 124 0 461 463
subst 452 129 51 377 464
subst 451 125 51 465 463
= 447 404
= 432 140
= 126 404
refl 126
law 470
subst 469 124 0 461 471
subst 442 128 0 382 472
refl 432
law 474
subst 468 126 0 473 475
refl 447
law 477
subst 467 432 51 476 478
subst 450 159 51 403 479
subst 450 51 125 466 480
mp 448 449 481
intro 482
mp 437 446 483
subst 451 125 126 354 463
mp 431 484 485
intro 486
mp 127 487 354
intro 488
dne 489
intro 490
mp 134 354 491
= 137 136
s 137
+ 494 1
= 495 136
imp 496 84
all 497
imp 498 84
= 495 5
imp 500 84
all 501
imp 502 84
= 137 1
imp 504 84
imp 503 505
spec 120 137 354
spec 506 136 507
+ 494 0
= 509 136
spec 497 0 354
= 509 1
= 1 136
= 136 1
= 136 378
= 135 1
+ 0 122
= 517 2
refl 517
law 519
subst 518 122 0 456 520
+ 1 122
= 135 522
refl 135
law 524
subst 523 123 0 386 525
subst 516 517 128 521 526
subst 516 128 0 382 527
refl 136
law 529
subst 515 135 0 528 530
subst 514 129 51 377 531
subst 513 136 51 532 530
= 509 404
= 494 140
= 137 404
refl 137
law 537
subst 536 135 0 528 538
subst 504 128 0 382 539
refl 494
law 541
subst 535 137 0 540 542
refl 509
law 544
subst 534 494 51 543 545
subst 512 159 51 403 546
subst 512 51 136 533 547
mp 510 511 548
intro 549
mp 499 508 550
subst 513 136 137 354 530
mp 493 551 552
intro 553
mp 138 554 354
intro 555
dne 556
intro 557
mp 139 354 558
= 145 144
* 0 216
+ 561 123
+ 562 0
s 563
+ 564 1
+ 562 51
= 565 566
imp 567 84
all 568
imp 569 84
s 112
* 0 571
+ 572 123
+ 573 0
s 574
+ 575 1
= 576 5
imp 577 84
all 578
imp 579 84
= 563 1
imp 581 84
imp 580 582
spec 120 145 354
spec 583 144 584
s 145
+ 586 0
= 587 144
spec 568 0 354
+ 564 0
= 590 1
= 1 566
= 566 1
= 566 378
= 562 1
= 562 390
= 561 1
+ 51 1
+ 51 598
* 0 599
spec 49 599 354
= 561 48
= 216 1
+ 598 51
+ 51 5
+ 605 51
= 606 1
+ 51 378
+ 5 51
+ 51 609
= 610 598
spec 15 1 354
spec 14 51 612
refl 608
law 614
subst 611 378 598 613 615
+ 605 1
+ 51 8
= 617 618
all 619
spec 23 51 354
spec 620 1 621
spec 619 51 622
subst 607 608 599 616 623
s 598
= 1 606
+ 598 0
s 627
+ 605 0
s 629
= 630 140
add0 598
law 632
refl 628
law 634
subst 631 627 598 633 635
addS 598 0
law 637
subst 607 628 625 636 638
refl 604
law 640
subst 626 604 625 639 641
= 216 140
= 6 1
= 1 609
= 609 1
s 404
+ 5 0
s 648
= 649 140
add0 1
law 651
refl 647
law 653
subst 650 404 1 652 654
addS 1 0
law 656
subst 646 647 140 655 657
refl 378
law 659
subst 645 378 140 658 660
subst 644 378 598 613 661
refl 141
law 663
subst 643 140 598 662 664
subst 603 625 604 642 665
subst 603 604 599 624 666
refl 142
law 668
subst 602 141 599 667 669
subst 597 600 0 601 670
refl 143
law 672
subst 596 142 0 671 673
subst 595 383 128 389 674
subst 595 128 0 382 675
refl 144
law 677
subst 594 143 0 676 678
subst 593 129 51 377 679
subst 592 144 51 680 678
= 590 404
= 564 140
= 563 404
refl 145
law 685
subst 684 143 0 676 686
subst 581 128 0 382 687
refl 586
law 689
subst 683 145 0 688 690
refl 587
law 692
subst 682 586 51 691 693
subst 591 159 51 403 694
subst 591 51 144 681 695
mp 588 589 696
intro 697
mp 570 585 698
subst 592 144 145 354 678
mp 560 699 700
intro 701
mp 146 702 354
intro 703
dne 704
intro 705
mp 147 354 706
= 150 149
+ 123 561
+ 709 0
s 710
+ 711 1
+ 709 51
= 712 713
imp 714 84
all 715
imp 716 84
+ 123 572
+ 718 0
s 719
+ 720 1
= 721 5
imp 722 84
all 723
imp 724 84
= 710 1
imp 726 84
imp 725 727
spec 120 150 354
spec 728 149 729
s 150
+ 731 0
= 732 149
spec 715 0 354
+ 711 0
= 735 1
= 1 713
= 713 1
= 713 378
= 709 1
+ 0 142
+ 0 561
= 742 2
refl 741
law 744
subst 743 142 0 671 745
+ 1 561
= 709 747
refl 148
law 749
subst 748 123 0 386 750
subst 740 741 128 746 751
subst 740 128 0 382 752
refl 149
law 754
subst 739 148 0 753 755
subst 738 129 51 377 756
subst 737 149 51 757 755
= 735 404
= 711 140
= 710 404
refl 150
law 762
subst 761 148 0 753 763
subst 726 128 0 382 764
refl 731
law 766
subst 760 150 0 765 767
refl 732
law 769
subst 759 731 51 768 770
subst 736 159 51 403 771
subst 736 51 149 758 772
mp 733 734 773
intro 774
mp 717 730 775
subst 737 149 150 354 755
mp 708 776 777
intro 778
mp 151 779 354
intro 780
dne 781
intro 782
mp 152 354 783
intro 354
= 159 1
= 1 129
refl 129
law 788
subst 787 129 51 377 789
subst 786 51 129 790 403
mp 160 354 791
mp 84 785 792
intro 793
mp 161 794 354
intro 795
dne 796
intro 797
intro 798
mp 165 354 799
mp 172 354 799
mp 178 354 799
mp 185 354 799
mp 191 354 799
= 129 1
= 1 159
refl 159
law 807
subst 806 159 51 403 808
subst 805 51 159 809 377
intro 810
intro 811
mp 199 354 812
mp 203 354 812
mp 207 354 812
mp 211 354 812
mp 215 354 812
= 221 219
* 571 0
+ 123 819
+ 820 0
s 821
+ 822 1
+ 819 123
+ 824 51
= 823 825
imp 826 84
all 827
imp 828 84
s 91
s 830
* 831 0
+ 123 832
+ 833 0
s 834
+ 835 1
= 836 5
imp 837 84
all 838
imp 839 84
= 821 1
imp 841 84
imp 840 842
spec 120 221 354
spec 843 219 844
s 221
+ 846 0
= 847 219
spec 827 0 354
+ 822 0
= 850 1
= 1 825
= 825 1
= 825 378
= 824 1
= 824 390
= 819 1
+ 51 605
* 858 0
mul0 858
law 860
* 1 0
= 819 862
= 571 1
+ 51 17
+ 865 51
= 866 1
+ 17 51
+ 51 868
= 869 598
= 25 42
spec 15 5 354
spec 871 51 872
refl 610
law 874
subst 870 609 605 873 875
+ 865 1
+ 51 25
= 877 878
spec 620 5 621
spec 879 51 880
subst 867 610 858 876 881
s 605
= 1 866
+ 865 0
s 885
= 886 140
add0 605
law 888
refl 630
law 890
subst 887 629 605 889 891
addS 605 0
law 893
subst 867 630 883 892 894
refl 606
law 896
subst 884 606 883 895 897
= 571 140
= 112 1
= 1 868
= 868 1
+ 17 0
s 903
= 904 140
add0 5
law 906
refl 649
law 908
subst 905 648 5 907 909
addS 5 0
law 911
subst 902 649 6 910 912
refl 609
law 914
subst 901 609 6 913 915
subst 900 609 605 873 916
refl 216
law 918
subst 899 6 605 917 919
subst 864 883 606 898 920
subst 864 606 858 882 921
refl 217
law 923
subst 863 216 858 922 924
subst 857 859 0 861 925
refl 218
law 927
subst 856 217 0 926 928
subst 855 383 128 389 929
subst 855 128 0 382 930
refl 219
law 932
subst 854 218 0 931 933
subst 853 129 51 377 934
subst 852 219 51 935 933
= 850 404
= 822 140
= 821 404
= 820 1
+ 0 217
+ 0 819
= 942 2
refl 941
law 944
subst 943 217 0 926 945
+ 1 819
= 820 947
refl 220
law 949
subst 948 123 0 386 950
subst 940 941 128 946 951
subst 940 128 0 382 952
refl 221
law 954
subst 939 220 0 953 955
subst 841 128 0 382 956
refl 846
law 958
subst 938 221 0 957 959
refl 847
law 961
subst 937 846 51 960 962
subst 851 159 51 403 963
subst 851 51 219 936 964
mp 848 849 965
intro 966
mp 829 845 967
subst 852 219 221 354 933
mp 818 968 969
intro 970
mp 222 971 354
intro 972
dne 973
intro 974
mp 229 354 975
= 234 232
+ 122 819
+ 978 0
s 979
+ 980 1
* 571 51
+ 982 123
+ 983 51
= 981 984
imp 985 84
all 986
imp 987 84
+ 122 832
+ 989 0
s 990
+ 991 1
= 992 5
imp 993 84
all 994
imp 995 84
= 979 1
imp 997 84
imp 996 998
spec 120 234 354
spec 999 232 1000
s 234
s 51
+ 1003 5
+ 1002 1004
= 1005 232
spec 986 1004 354
+ 1003 17
+ 980 1008
= 1009 1
+ 51 858
= 1 984
= 984 1
+ 858 51
+ 51 865
+ 1015 51
= 1016 1
+ 51 606
+ 51 866
= 1019 598
refl 1018
law 1021
subst 1020 606 858 882 1022
+ 1015 1
+ 51 877
= 1024 1025
spec 620 605 621
spec 1026 51 1027
subst 1017 1018 1011 1023 1028
= 984 378
= 983 1
+ 858 0
add0 858
law 1033
+ 858 123
+ 1015 123
= 1036 1024
refl 1035
law 1038
subst 1037 123 0 386 1039
= 983 390
= 982 1
* 858 51
* 1015 51
= 1044 1
* 605 51
+ 166 1046
* 865 51
+ 166 1048
= 1049 1
+ 51 1046
+ 51 1048
= 1052 598
= 1048 1
* 5 51
+ 166 1055
* 17 51
+ 166 1057
= 1058 1
+ 51 1055
+ 51 1057
= 1061 598
spec 53 5 354
refl 1060
law 1064
subst 1062 1055 5 1063 1065
+ 1 1057
= 1058 1067
spec 56 51 354
refl 1056
law 1070
subst 1068 166 51 1069 1071
subst 1059 1060 605 1066 1072
* 865 1
+ 55 70
= 1074 1075
* 605 1
+ 55 59
= 1077 1078
all 1079
spec 80 51 354
spec 1080 5 1081
spec 1076 51 1082
subst 1054 1056 605 1073 1083
refl 1051
law 1085
subst 1053 1046 605 1084 1086
+ 1 1048
= 1049 1088
refl 1047
law 1090
subst 1089 166 51 1069 1091
subst 1050 1051 858 1087 1092
* 1015 1
+ 55 1074
= 1094 1095
spec 1080 605 1081
spec 1096 51 1097
subst 1045 1047 858 1093 1098
= 982 52
refl 230
law 1101
subst 1100 216 858 922 1102
subst 1042 1043 858 1099 1103
refl 231
law 1105
subst 1041 230 858 1104 1106
subst 1031 1035 1032 1040 1107
subst 1031 1032 858 1034 1108
refl 232
law 1110
subst 1030 231 858 1109 1111
subst 1013 1014 1011 1029 1112
subst 1012 232 1011 1113 1111
+ 51 1004
+ 51 1008
= 1116 598
= 1008 1
+ 162 5
+ 162 1
= 1120 599
spec 620 51 621
spec 1121 5 1122
= 1008 42
= 1 162
= 162 1
s 159
= 1127 140
refl 1127
law 1129
subst 1128 159 51 403 1130
addS 51 0
law 1132
subst 1126 1127 1003 1131 1133
refl 162
law 1135
subst 1125 162 1003 1134 1136
refl 1004
law 1138
subst 1124 1003 162 1137 1139
subst 1118 1119 858 1123 1140
refl 1115
law 1142
subst 1117 1004 858 1141 1143
+ 1 1008
= 1009 1145
= 980 140
= 979 404
= 978 1
= 978 947
refl 233
law 1151
subst 1150 122 0 456 1152
subst 1149 941 128 946 1153
subst 1149 128 0 382 1154
refl 234
law 1156
subst 1148 233 0 1155 1157
subst 997 128 0 382 1158
refl 1002
law 1160
subst 1147 234 0 1159 1161
refl 1005
law 1163
subst 1146 1002 51 1162 1164
subst 1010 1115 1011 1144 1165
subst 1010 1011 232 1114 1166
mp 1006 1007 1167
intro 1168
mp 988 1001 1169
subst 1012 232 234 354 1111
mp 977 1170 1171
intro 1172
mp 235 1173 354
intro 1174
dne 1175
intro 1176
mp 236 354 1177
+ 819 122
+ 1179 51
s 1180
+ 1181 1
+ 123 982
+ 1183 0
= 1182 1184
imp 1185 84
all 1186
imp 1187 84
+ 832 122
+ 1189 51
s 1190
+ 1191 1
= 1192 5
imp 1193 84
all 1194
imp 1195 84
= 1180 1
imp 1197 84
imp 1196 1198
spec 120 238 354
spec 1199 240 1200
s 238
+ 1202 5
= 1203 240
spec 1186 5 354
+ 1181 17
= 1206 1
= 1 1184
= 1184 1
= 1184 404
= 1183 1
+ 0 858
spec 3 858 354
+ 0 230
+ 0 982
= 1215 2
refl 1214
law 1217
subst 1216 230 858 1104 1218
+ 1 982
= 1183 1220
refl 239
law 1222
subst 1221 123 0 386 1223
subst 1211 1214 1212 1219 1224
subst 1211 1212 858 1213 1225
refl 240
law 1227
subst 1210 239 858 1226 1228
subst 1209 1032 858 1034 1229
subst 1208 240 858 1230 1228
= 1206 42
= 1181 1
= 1181 140
= 1180 378
= 1179 1
= 1179 522
refl 237
law 1238
subst 1237 217 0 926 1239
subst 1236 517 128 521 1240
subst 1236 128 0 382 1241
refl 238
law 1243
subst 1235 237 0 1242 1244
subst 1197 129 51 377 1245
refl 1202
law 1247
subst 1234 238 51 1246 1248
subst 1233 1003 162 1137 1249
refl 1203
law 1251
subst 1232 1202 162 1250 1252
subst 1207 1119 858 1123 1253
subst 1207 858 240 1231 1254
mp 1204 1205 1255
intro 1256
mp 1188 1201 1257
mp 241 1258 354
intro 1259
dne 1260
intro 1261
mp 242 354 1262
= 247 245
+ 561 819
+ 1265 0
s 1266
+ 1267 1
* 571 216
+ 1269 123
+ 1270 51
= 1268 1271
imp 1272 84
all 1273
imp 1274 84
+ 572 832
+ 1276 0
s 1277
+ 1278 1
= 1279 5
imp 1280 84
all 1281
imp 1282 84
= 1266 1
imp 1284 84
imp 1283 1285
spec 120 247 354
spec 1286 245 1287
s 247
s 1003
s 1290
* 1003 5
+ 1291 1292
+ 1293 59
* 1003 1
+ 1294 1295
+ 1289 1296
= 1297 245
spec 1273 1296 354
* 1003 17
+ 1291 1300
+ 1301 69
+ 1302 1292
+ 1267 1303
= 1304 1
+ 5 5
+ 64 1306
+ 1 1307
+ 1 1308
+ 51 1309
+ 51 1310
+ 51 1311
+ 51 1312
+ 51 1313
= 1 1271
= 1271 1
+ 1313 51
* 5 17
+ 17 17
+ 1318 1319
+ 5 1320
+ 5 1321
+ 51 1322
+ 51 1323
+ 51 1324
+ 51 1325
+ 1326 51
= 1327 1
+ 1312 51
+ 51 1329
+ 1325 51
+ 51 1331
= 1332 598
= 1331 1
+ 1311 51
+ 51 1335
+ 1324 51
+ 51 1337
= 1338 598
= 1337 1
+ 1310 51
+ 51 1341
+ 1323 51
+ 51 1343
= 1344 598
= 1343 1
+ 1309 51
+ 51 1347
+ 1322 51
+ 51 1349
= 1350 598
= 1349 1
+ 51 1308
+ 1 1353
+ 5 598
= 1355 618
spec 34 1 354
spec 33 51 1357
spec 1356 1308 1358
+ 1308 51
+ 1 1360
+ 1321 51
+ 5 1362
= 1363 8
= 1362 1
+ 51 1307
+ 1 1366
spec 1356 1307 1358
+ 1307 51
+ 1 1369
+ 1320 51
+ 5 1371
= 1372 8
= 1371 1
+ 51 1306
+ 64 1375
+ 1318 598
+ 1318 1
+ 51 1378
= 1377 1379
* 17 91
+ 1381 8
+ 1381 1
+ 5 1383
= 1382 1384
all 1385
spec 34 64 354
spec 1386 51 1387
spec 1380 1306 1388
+ 1306 51
+ 64 1390
+ 1319 51
+ 1318 1392
= 1393 1378
= 1392 1
+ 5 605
+ 17 598
= 1397 878
+ 91 8
+ 5 92
= 1399 1400
all 1401
spec 34 5 354
spec 1402 51 1403
spec 1398 5 1404
+ 5 609
+ 17 868
= 1407 25
refl 1406
law 1409
subst 1408 609 605 873 1410
+ 1319 1
+ 17 25
= 1412 1413
+ 91 5
+ 1415 1
= 1416 1399
all 1417
spec 23 5 354
spec 1418 5 1419
spec 1414 51 1420
subst 1395 1406 1396 1411 1421
subst 1395 1396 1375 1405 1422
refl 1391
law 1424
subst 1394 1390 1375 1423 1425
+ 1320 1
+ 1318 1412
= 1427 1428
+ 1381 5
+ 1430 1
= 1431 1382
all 1432
spec 23 64 354
spec 1433 1306 1434
spec 1429 51 1435
subst 1374 1391 1376 1426 1436
subst 1374 1376 1366 1389 1437
refl 1370
law 1439
subst 1373 1369 1366 1438 1440
+ 1321 1
+ 5 1427
= 1442 1443
spec 23 1 354
spec 22 1307 1445
spec 1444 51 1446
subst 1365 1370 1367 1441 1447
subst 1365 1367 1353 1368 1448
refl 1361
law 1450
subst 1364 1360 1353 1449 1451
+ 1322 1
+ 5 1442
= 1453 1454
spec 22 1308 1445
spec 1455 51 1456
subst 1352 1361 1354 1452 1457
subst 1352 1354 1310 1359 1458
refl 1348
law 1460
subst 1351 1347 1310 1459 1461
+ 1323 1
+ 51 1453
= 1463 1464
spec 620 1309 621
spec 1465 51 1466
subst 1346 1348 1311 1462 1467
refl 1342
law 1469
subst 1345 1341 1311 1468 1470
+ 1324 1
+ 51 1463
= 1472 1473
spec 620 1310 621
spec 1474 51 1475
subst 1340 1342 1312 1471 1476
refl 1336
law 1478
subst 1339 1335 1312 1477 1479
+ 1325 1
+ 51 1472
= 1481 1482
spec 620 1311 621
spec 1483 51 1484
subst 1334 1336 1313 1480 1485
refl 1330
law 1487
subst 1333 1329 1313 1486 1488
+ 1326 1
+ 51 1481
= 1490 1491
spec 620 1312 621
spec 1492 51 1493
subst 1328 1330 1314 1489 1494
= 1271 378
= 1270 1
+ 1313 0
add0 1313
law 1499
+ 1313 123
+ 1326 123
= 1502 1490
refl 1501
law 1504
subst 1503 123 0 386 1505
= 1270 390
= 1269 1
* 858 599
* 1015 858
= 1510 1
+ 51 1353
+ 599 1512
+ 51 1321
+ 51 1514
+ 858 1515
= 1516 1
+ 598 1512
+ 51 1518
+ 605 1515
+ 51 1520
= 1521 598
= 1520 1
+ 1 1512
+ 51 1524
+ 5 1515
+ 51 1526
= 1527 598
= 1526 1
+ 51 1354
+ 5 1514
+ 51 1531
= 1532 598
refl 1530
law 1534
subst 1533 1354 1310 1359 1535
spec 1356 1353 1358
subst 1529 1530 1311 1536 1537
refl 1525
law 1539
subst 1528 1524 1311 1538 1540
spec 619 1512 622
subst 1523 1525 1312 1541 1542
refl 1519
law 1544
subst 1522 1518 1312 1543 1545
+ 858 1
+ 51 617
= 1547 1548
spec 620 598 621
spec 1549 1512 1550
subst 1517 1519 1313 1546 1551
* 51 599
* 605 599
+ 1553 1554
* 51 858
* 865 858
+ 1556 1557
= 1558 1
+ 599 1554
+ 858 1557
= 1561 1547
= 1557 1
+ 599 1307
+ 858 1320
= 1565 1
+ 598 1307
+ 51 1567
+ 605 1320
+ 51 1569
= 1570 598
spec 619 1307 622
refl 1568
law 1573
subst 1571 1567 1353 1572 1574
spec 1549 1307 1550
subst 1566 1568 1512 1575 1576
* 5 599
+ 1553 1578
* 17 858
+ 1556 1580
= 1581 1
+ 599 1578
+ 858 1580
= 1584 1547
= 1580 1
+ 64 5
+ 5 1587
+ 17 1378
+ 1318 25
= 1589 1590
spec 1402 64 1403
spec 1591 5 1592
* 5 598
+ 1055 1594
* 17 605
+ 1057 1596
= 1597 1
+ 5 1594
+ 17 1596
= 1600 25
= 1596 1
+ 5 64
spec 871 64 872
+ 1055 59
+ 1057 69
= 1606 1
+ 5 59
+ 17 69
= 1609 25
* 1 17
= 70 1611
spec 66 5 354
spec 1612 1 1613
refl 1608
law 1615
subst 1610 59 64 1614 1616
+ 1 69
= 1606 1618
refl 1605
law 1620
subst 1619 1055 5 1063 1621
subst 1607 1608 1603 1617 1622
* 17 598
+ 1057 70
= 1624 1625
* 91 8
* 91 5
* 91 1
+ 1628 1629
= 1627 1630
all 1631
spec 74 5 354
spec 1632 51 1633
spec 1626 1 1634
subst 1602 1605 1603 1623 1635
subst 1602 1603 1587 1604 1636
refl 1599
law 1638
subst 1601 1594 1587 1637 1639
+ 1 1596
= 1597 1641
refl 1595
law 1643
subst 1642 1055 5 1063 1644
subst 1598 1599 1588 1640 1645
spec 1626 598 1634
subst 1586 1595 1588 1646 1647
subst 1586 1588 1307 1593 1648
refl 1583
law 1650
subst 1585 1578 1307 1649 1651
+ 1 1580
= 1581 1653
= 1556 1
* 51 598
+ 166 1656
* 51 605
+ 166 1658
= 1659 1
+ 51 1656
+ 51 1658
= 1662 598
= 1658 1
+ 166 55
* 51 5
+ 166 1666
= 1667 1
+ 51 55
+ 51 1666
= 1670 598
spec 56 1 354
refl 1669
law 1673
subst 1671 55 1 1672 1674
+ 1 1666
= 1667 1676
refl 1665
law 1678
subst 1677 166 51 1069 1679
subst 1668 1669 598 1675 1680
= 1656 1665
* 51 8
+ 1666 55
= 1683 1684
all 1685
spec 74 51 354
spec 1686 51 1687
spec 1682 1 1688
subst 1664 1665 598 1681 1689
refl 1661
law 1691
subst 1663 1656 598 1690 1692
+ 1 1658
= 1659 1694
refl 1657
law 1696
subst 1695 166 51 1069 1697
subst 1660 1661 599 1693 1698
spec 1682 598 1688
subst 1655 1657 599 1699 1700
refl 1579
law 1702
subst 1654 1553 599 1701 1703
subst 1582 1583 1564 1652 1704
spec 1076 599 1082
subst 1563 1579 1564 1705 1706
subst 1563 1564 1512 1577 1707
refl 1560
law 1709
subst 1562 1554 1512 1708 1710
+ 1 1557
= 1558 1712
refl 1555
law 1714
subst 1713 1553 599 1701 1715
subst 1559 1560 1513 1711 1716
spec 1096 599 1097
subst 1511 1555 1513 1717 1718
subst 1511 1513 1313 1552 1719
* 858 141
* 1015 216
= 1722 1094
refl 1721
law 1724
subst 1723 141 599 667 1725
* 1 216
= 1269 1727
refl 243
law 1729
subst 1728 216 858 922 1730
subst 1508 1721 1509 1726 1731
subst 1508 1509 1313 1720 1732
refl 244
law 1734
subst 1507 243 1313 1733 1735
subst 1497 1501 1498 1506 1736
subst 1497 1498 1313 1500 1737
refl 245
law 1739
subst 1496 244 1313 1738 1740
subst 1316 1317 1314 1495 1741
subst 1315 245 1314 1742 1740
+ 51 1296
+ 51 1303
= 1745 598
= 1303 1
+ 51 1366
+ 51 1748
+ 51 1749
+ 1 1
+ 1750 1751
+ 51 1320
+ 51 1753
+ 51 1754
+ 51 1755
+ 1756 1306
= 1757 1
+ 1749 1751
+ 51 1759
+ 1755 1306
+ 51 1761
= 1762 598
= 1761 1
+ 1748 1751
+ 51 1765
+ 1754 1306
+ 51 1767
= 1768 598
= 1767 1
+ 1366 1751
+ 51 1771
+ 1753 1306
+ 51 1773
= 1774 598
= 1773 1
+ 1307 1751
+ 51 1777
+ 1320 1306
+ 51 1779
= 1780 598
= 1779 1
+ 1 1306
+ 1 1783
+ 64 1784
+ 5 1319
+ 5 1786
+ 1318 1787
= 1788 1
+ 64 1783
+ 1 1790
+ 1318 1786
+ 5 1792
= 1793 8
+ 1318 8
+ 5 1378
= 1795 1796
spec 1386 1 1387
spec 1797 1306 1798
refl 1791
law 1800
subst 1794 1790 1308 1799 1801
spec 1797 1783 1798
subst 1789 1791 1309 1802 1803
+ 1306 1751
+ 64 1805
+ 1319 1306
+ 1318 1807
= 1808 1378
= 1807 1
+ 1 13
+ 5 1811
+ 5 17
+ 5 1813
+ 17 1814
= 1815 1
+ 5 13
+ 1 1817
+ 17 1813
+ 5 1819
= 1820 8
spec 1402 1 1403
spec 32 5 1822
refl 1818
law 1824
subst 1821 1817 1783 1823 1825
spec 32 13 1822
subst 1816 1818 1784 1826 1827
+ 5 1751
+ 5 1829
+ 17 1306
+ 17 1831
= 1832 25
= 1831 1
+ 1 8
+ 5 18
= 1836 8
spec 871 1 872
refl 1835
law 1839
subst 1837 8 13 1838 1840
spec 32 1 1822
subst 1834 1835 1811 1841 1842
refl 1830
law 1844
subst 1833 1829 1811 1843 1845
spec 1414 1751 1420
subst 1810 1830 1812 1846 1847
subst 1810 1812 1784 1828 1848
refl 1806
law 1850
subst 1809 1805 1784 1849 1851
spec 1429 1751 1435
subst 1782 1806 1785 1852 1853
subst 1782 1785 1309 1804 1854
refl 1778
law 1856
subst 1781 1777 1309 1855 1857
+ 1753 1
+ 51 1427
= 1859 1860
spec 620 1307 621
spec 1861 1751 1862
subst 1776 1778 1310 1858 1863
refl 1772
law 1865
subst 1775 1771 1310 1864 1866
+ 1754 1
+ 51 1859
= 1868 1869
spec 620 1366 621
spec 1870 1751 1871
subst 1770 1772 1311 1867 1872
refl 1766
law 1874
subst 1769 1765 1311 1873 1875
+ 1755 1
+ 51 1868
= 1877 1878
spec 620 1748 621
spec 1879 1751 1880
subst 1764 1766 1312 1876 1881
refl 1760
law 1883
subst 1763 1759 1312 1882 1884
+ 1756 1
+ 51 1877
= 1886 1887
spec 620 1749 621
spec 1888 1751 1889
subst 1758 1760 1313 1885 1890
+ 1750 1295
+ 1756 1292
= 1893 1886
= 1292 1
* 162 1
* 162 5
= 1897 1
+ 55 55
+ 1666 1666
= 1900 1
+ 1 55
+ 5 1666
= 1903 8
refl 1902
law 1905
subst 1904 55 1 1672 1906
= 1900 1676
refl 1899
law 1909
subst 1908 55 1 1672 1910
subst 1901 1902 1751 1907 1911
= 1896 1899
spec 1080 51 1081
spec 1913 1 1914
subst 1898 1899 1751 1912 1915
= 1292 64
refl 1295
law 1918
subst 1917 1003 162 1137 1919
subst 1895 1896 1751 1916 1920
refl 1892
law 1922
subst 1894 1295 1751 1921 1923
+ 1 1292
= 1303 1925
= 1302 1
+ 51 1375
+ 51 1928
+ 51 1929
+ 1930 64
+ 51 1319
+ 51 1932
+ 51 1933
+ 51 1934
+ 1935 1318
= 1936 1
+ 1929 64
+ 51 1938
+ 1934 1318
+ 51 1940
= 1941 598
= 1940 1
+ 1928 64
+ 51 1944
+ 1933 1318
+ 51 1946
= 1947 598
= 1946 1
+ 1375 64
+ 51 1950
+ 1932 1318
+ 51 1952
= 1953 598
= 1952 1
+ 1306 64
+ 51 1956
+ 1319 1318
+ 51 1958
= 1959 598
= 1958 1
+ 5 1603
+ 17 1318
+ 17 1963
= 1964 25
refl 1962
law 1966
subst 1965 1603 1587 1604 1967
spec 1414 64 1420
subst 1961 1962 1588 1968 1969
subst 1961 1588 1307 1593 1970
refl 1957
law 1972
subst 1960 1956 1307 1971 1973
+ 1932 1
+ 51 1412
= 1975 1976
spec 620 1306 621
spec 1977 64 1978
subst 1955 1957 1366 1974 1979
refl 1951
law 1981
subst 1954 1950 1366 1980 1982
+ 1933 1
+ 51 1975
= 1984 1985
spec 620 1375 621
spec 1986 64 1987
subst 1949 1951 1748 1983 1988
refl 1945
law 1990
subst 1948 1944 1748 1989 1991
+ 1934 1
+ 51 1984
= 1993 1994
spec 620 1928 621
spec 1995 64 1996
subst 1943 1945 1749 1992 1997
refl 1939
law 1999
subst 1942 1938 1749 1998 2000
+ 1935 1
+ 51 1993
= 2002 2003
spec 620 1929 621
spec 2004 64 2005
subst 1937 1939 1750 2001 2006
+ 1930 59
+ 1935 69
= 2009 2002
refl 2008
law 2011
subst 2010 59 64 1614 2012
= 1302 1618
= 1301 1
+ 51 162
+ 51 2016
+ 2017 1306
+ 2017 1319
= 2019 1
+ 2016 1306
+ 51 2021
+ 2016 1319
+ 51 2023
= 2024 598
= 2023 1
+ 162 1306
+ 51 2027
+ 162 1319
+ 51 2029
= 2030 598
spec 1121 1306 1122
refl 2028
law 2033
subst 2031 2027 1928 2032 2034
+ 2016 1
+ 51 1120
= 2036 2037
spec 620 162 621
spec 2038 1306 2039
subst 2026 2028 1929 2035 2040
refl 2022
law 2042
subst 2025 2021 1929 2041 2043
+ 2017 1
+ 51 2036
= 2045 2046
spec 620 2016 621
spec 2047 1306 2048
subst 2020 2022 1930 2044 2049
+ 2017 1292
+ 2017 1300
= 2052 2045
= 1300 1
* 162 17
= 2055 1
* 51 17
+ 2057 2057
= 2058 1
+ 17 2057
= 2060 25
spec 56 5 354
refl 1903
law 2063
subst 2061 1666 5 2062 2064
+ 1 2057
= 2058 2066
refl 1900
law 2068
subst 2067 1666 5 2062 2069
subst 2059 1903 1306 2065 2070
spec 1913 5 1914
subst 2056 1900 1306 2071 2072
= 1300 1611
refl 1292
law 2075
subst 2074 1003 162 1137 2076
subst 2054 1897 1306 2073 2077
refl 2051
law 2079
subst 2053 1292 1306 2078 2080
+ 1 1300
= 1301 2082
= 1291 1
+ 2016 51
= 2085 1
+ 162 51
+ 51 2087
= 2088 598
spec 1121 51 1122
refl 2088
law 2091
subst 2089 2087 2016 2090 2092
spec 2038 51 2039
subst 2086 2088 2017 2093 2094
s 2016
= 1 2085
+ 2016 0
s 2098
= 2099 140
add0 2016
law 2101
refl 2099
law 2103
subst 2100 2098 2016 2102 2104
addS 2016 0
law 2106
subst 2086 2099 2096 2105 2107
refl 2085
law 2109
subst 2097 2085 2096 2108 2110
= 1291 140
= 1290 1
s 162
= 1 2087
= 2087 1
+ 162 0
s 2117
= 2118 140
add0 162
law 2120
refl 2118
law 2122
subst 2119 2117 162 2121 2123
addS 162 0
law 2125
subst 2116 2118 2114 2124 2126
refl 2087
law 2128
subst 2115 2087 2114 2127 2129
= 1290 140
refl 1290
law 2132
subst 2131 1003 162 1137 2133
subst 2113 2114 2087 2130 2134
subst 2113 2087 2016 2090 2135
refl 1291
law 2137
subst 2112 1290 2016 2136 2138
subst 2084 2096 2085 2111 2139
subst 2084 2085 2017 2095 2140
refl 1293
law 2142
subst 2083 1291 2017 2141 2143
subst 2015 2051 2018 2081 2144
subst 2015 2018 1930 2050 2145
refl 1294
law 2147
subst 2014 1293 1930 2146 2148
subst 1927 2008 1931 2013 2149
subst 1927 1931 1750 2007 2150
refl 1296
law 2152
subst 1926 1294 1750 2151 2153
subst 1747 1892 1752 1924 2154
subst 1747 1752 1313 1891 2155
refl 1744
law 2157
subst 1746 1296 1313 2156 2158
+ 1 1303
= 1304 2160
= 1267 140
= 1266 404
= 1265 1
= 1265 947
refl 246
law 2166
subst 2165 142 0 671 2167
subst 2164 941 128 946 2168
subst 2164 128 0 382 2169
refl 247
law 2171
subst 2163 246 0 2170 2172
subst 1284 128 0 382 2173
refl 1289
law 2175
subst 2162 247 0 2174 2176
refl 1297
law 2178
subst 2161 1289 51 2177 2179
subst 1305 1744 1314 2159 2180
subst 1305 1314 245 1743 2181
mp 1298 1299 2182
intro 2183
mp 1275 1288 2184
subst 1315 245 247 354 1740
mp 1264 2185 2186
intro 2187
mp 248 2188 354
intro 2189
dne 2190
intro 2191
mp 249 354 2192
+ 819 561
+ 2194 51
s 2195
+ 2196 1
+ 123 1269
+ 2198 0
= 2197 2199
imp 2200 84
all 2201
imp 2202 84
+ 832 572
+ 2204 51
s 2205
+ 2206 1
= 2207 5
imp 2208 84
all 2209
imp 2210 84
= 2195 1
imp 2212 84
imp 2211 2213
spec 120 251 354
spec 2214 253 2215
s 251
+ 1003 1292
+ 2218 59
+ 2219 1295
+ 2217 2220
= 2221 253
spec 2201 2220 354
+ 1003 1300
+ 2224 69
+ 2225 1292
+ 2196 2226
= 2227 1
= 1 2199
= 2199 1
= 2199 404
= 2198 1
+ 0 1313
spec 3 1313 354
+ 0 243
+ 0 1269
= 2236 2
refl 2235
law 2238
subst 2237 243 1313 1733 2239
+ 1 1269
= 2198 2241
refl 252
law 2243
subst 2242 123 0 386 2244
subst 2232 2235 2233 2240 2245
subst 2232 2233 1313 2234 2246
refl 253
law 2248
subst 2231 252 1313 2247 2249
subst 2230 1498 1313 1500 2250
subst 2229 253 1313 2251 2249
+ 162 1311
spec 1121 1311 1122
+ 162 2220
+ 162 2226
= 2256 1120
= 2226 1
+ 1748 1295
+ 1754 1292
= 2260 1868
refl 2259
law 2262
subst 2261 1295 1751 1921 2263
= 2226 1925
= 2225 1
+ 1928 59
+ 1933 69
= 2268 1984
refl 2267
law 2270
subst 2269 59 64 1614 2271
= 2225 1618
= 2224 1
+ 162 1292
+ 162 1300
= 2276 1120
refl 2275
law 2278
subst 2277 1292 1306 2078 2279
= 2224 2082
refl 2218
law 2282
subst 2281 1003 162 1137 2283
subst 2274 2275 2027 2280 2284
subst 2274 2027 1928 2032 2285
refl 2219
law 2287
subst 2273 2218 1928 2286 2288
subst 2266 2267 1944 2272 2289
subst 2266 1944 1748 1989 2290
refl 2220
law 2292
subst 2265 2219 1748 2291 2293
subst 2258 2259 1765 2264 2294
subst 2258 1765 1311 1873 2295
refl 2255
law 2297
subst 2257 2220 1311 2296 2298
+ 1 2226
= 2227 2300
= 2196 1
= 2196 140
= 2195 378
= 2194 1
= 2194 747
refl 250
law 2307
subst 2306 217 0 926 2308
subst 2305 741 128 746 2309
subst 2305 128 0 382 2310
refl 251
law 2312
subst 2304 250 0 2311 2313
subst 2212 129 51 377 2314
refl 2217
law 2316
subst 2303 251 51 2315 2317
subst 2302 1003 162 1137 2318
refl 2221
law 2320
subst 2301 2217 162 2319 2321
subst 2228 2255 2253 2299 2322
subst 2228 2253 1313 2254 2323
subst 2228 1313 253 2252 2324
mp 2222 2223 2325
intro 2326
mp 2203 2216 2327
mp 254 2328 354
intro 2329
dne 2330
intro 2331
mp 255 354 2332
= 257 256
+ 824 0
s 2335
+ 2336 1
+ 820 51
= 2337 2338
imp 2339 84
all 2340
imp 2341 84
+ 832 123
+ 2343 0
s 2344
+ 2345 1
= 2346 5
imp 2347 84
all 2348
imp 2349 84
= 2335 1
imp 2351 84
imp 2350 2352
spec 120 257 354
spec 2353 256 2354
s 257
+ 2356 0
= 2357 256
spec 2340 0 354
+ 2336 0
= 2360 1
= 1 2338
= 2338 1
= 2338 378
refl 256
law 2365
subst 2364 220 0 953 2366
subst 2363 129 51 377 2367
subst 2362 256 51 2368 2366
= 2360 404
= 2336 140
= 2335 404
refl 257
law 2373
subst 2372 218 0 931 2374
subst 2351 128 0 382 2375
refl 2356
law 2377
subst 2371 257 0 2376 2378
refl 2357
law 2380
subst 2370 2356 51 2379 2381
subst 2361 159 51 403 2382
subst 2361 51 256 2369 2383
mp 2358 2359 2384
intro 2385
mp 2342 2355 2386
subst 2362 256 257 354 2366
mp 2334 2387 2388
intro 2389
mp 258 2390 354
intro 2391
dne 2392
intro 2393
mp 263 354 2394
+ 978 51
s 2396
+ 2397 1
+ 983 0
= 2398 2399
imp 2400 84
all 2401
imp 2402 84
+ 989 51
s 2404
+ 2405 1
= 2406 5
imp 2407 84
all 2408
imp 2409 84
= 2396 1
imp 2411 84
imp 2410 2412
spec 120 264 354
spec 2413 265 2414
s 264
+ 2416 5
= 2417 265
spec 2401 5 354
+ 2397 17
= 2420 1
= 1 2399
= 2399 1
= 2399 404
refl 265
law 2425
subst 2424 231 858 1109 2426
subst 2423 1032 858 1034 2427
subst 2422 265 858 2428 2426
= 2420 42
= 2397 1
= 2397 140
= 2396 378
refl 264
law 2434
subst 2433 233 0 1155 2435
subst 2411 129 51 377 2436
refl 2416
law 2438
subst 2432 264 51 2437 2439
subst 2431 1003 162 1137 2440
refl 2417
law 2442
subst 2430 2416 162 2441 2443
subst 2421 1119 858 1123 2444
subst 2421 858 265 2429 2445
mp 2418 2419 2446
intro 2447
mp 2403 2415 2448
mp 266 2449 354
intro 2450
dne 2451
intro 2452
mp 267 354 2453
= 269 268
+ 1179 0
s 2456
+ 2457 1
+ 1183 51
= 2458 2459
imp 2460 84
all 2461
imp 2462 84
+ 1189 0
s 2464
+ 2465 1
= 2466 5
imp 2467 84
all 2468
imp 2469 84
= 2456 1
imp 2471 84
imp 2470 2472
spec 120 269 354
spec 2473 268 2474
s 269
+ 2476 1004
= 2477 268
spec 2461 1004 354
+ 2457 1008
= 2480 1
= 1 2459
= 2459 1
= 2459 378
refl 268
law 2485
subst 2484 239 858 1226 2486
subst 2483 1014 1011 1029 2487
subst 2482 268 1011 2488 2486
= 2480 1145
= 2457 140
= 2456 404
refl 269
law 2493
subst 2492 237 0 1242 2494
subst 2471 128 0 382 2495
refl 2476
law 2497
subst 2491 269 0 2496 2498
refl 2477
law 2500
subst 2490 2476 51 2499 2501
subst 2481 1115 1011 1144 2502
subst 2481 1011 268 2489 2503
mp 2478 2479 2504
intro 2505
mp 2463 2475 2506
subst 2482 268 269 354 2486
mp 2455 2507 2508
intro 2509
mp 270 2510 354
intro 2511
dne 2512
intro 2513
mp 271 354 2514
+ 1265 51
s 2516
+ 2517 1
+ 1270 0
= 2518 2519
imp 2520 84
all 2521
imp 2522 84
+ 1276 51
s 2524
+ 2525 1
= 2526 5
imp 2527 84
all 2528
imp 2529 84
= 2516 1
imp 2531 84
imp 2530 2532
spec 120 272 354
spec 2533 273 2534
s 272
+ 2536 2220
= 2537 273
spec 2521 2220 354
+ 2517 2226
= 2540 1
= 1 2519
= 2519 1
= 2519 404
refl 273
law 2545
subst 2544 244 1313 1738 2546
subst 2543 1498 1313 1500 2547
subst 2542 273 1313 2548 2546
= 2540 2300
= 2517 1
= 2517 140
= 2516 378
refl 272
law 2554
subst 2553 246 0 2170 2555
subst 2531 129 51 377 2556
refl 2536
law 2558
subst 2552 272 51 2557 2559
subst 2551 1003 162 1137 2560
refl 2537
law 2562
subst 2550 2536 162 2561 2563
subst 2541 2255 2253 2299 2564
subst 2541 2253 1313 2254 2565
subst 2541 1313 273 2549 2566
mp 2538 2539 2567
intro 2568
mp 2523 2535 2569
mp 274 2570 354
intro 2571
dne 2572
intro 2573
mp 275 354 2574
= 277 276
+ 2194 0
s 2577
+ 2578 1
+ 2198 51
= 2579 2580
imp 2581 84
all 2582
imp 2583 84
+ 2204 0
s 2585
+ 2586 1
= 2587 5
imp 2588 84
all 2589
imp 2590 84
= 2577 1
imp 2592 84
imp 2591 2593
spec 120 277 354
spec 2594 276 2595
s 277
+ 2597 1296
= 2598 276
spec 2582 1296 354
+ 2578 1303
= 2601 1
= 1 2580
= 2580 1
= 2580 378
refl 276
law 2606
subst 2605 252 1313 2247 2607
subst 2604 1317 1314 1495 2608
subst 2603 276 1314 2609 2607
= 2601 2160
= 2578 140
= 2577 404
refl 277
law 2614
subst 2613 250 0 2311 2615
subst 2592 128 0 382 2616
refl 2597
law 2618
subst 2612 277 0 2617 2619
refl 2598
law 2621
subst 2611 2597 51 2620 2622
subst 2602 1744 1314 2159 2623
subst 2602 1314 276 2610 2624
mp 2599 2600 2625
intro 2626
mp 2584 2596 2627
subst 2603 276 277 354 2607
mp 2576 2628 2629
intro 2630
mp 278 2631 354
intro 2632
dne 2633
intro 2634
mp 279 2575 2635
intro 2636
mp 282 2515 2637
intro 2638
mp 285 2454 2639
intro 2640
mp 288 2395 2641
intro 2642
mp 291 2333 2643
intro 2644
mp 294 2193 2645
intro 2646
mp 297 1263 2647
intro 2648
mp 300 1178 2649
intro 2650
mp 303 976 2651
intro 2652
mp 306 817 2653
intro 2654
mp 309 816 2655
intro 2656
mp 312 815 2657
intro 2658
mp 315 814 2659
intro 2660
mp 318 813 2661
intro 2662
mp 321 804 2663
intro 2664
mp 324 803 2665
intro 2666
mp 327 802 2667
intro 2668
mp 330 801 2669
intro 2670
mp 333 800 2671
intro 2672
mp 336 784 2673
intro 2674
mp 339 707 2675
intro 2676
mp 342 559 2677
intro 2678
mp 345 492 2679
intro 2680
mp 348 430 2681
intro 2682
gen 2683
gen 2684
intro 2685
= 113 17
imp 2687 84
all 2688
imp 2689 84
spec 110 5 354
= 8 17
imp 2692 84
all 2693
imp 2694 84
+ 830 1
= 2696 17
imp 2697 84
all 2698
imp 2699 84
= 2696 5
imp 2701 84
all 2702
imp 2703 84
imp 87 2704
imp 2700 2705
v n4
s 2707
+ 2708 1
= 2709 17
imp 2710 84
all 2711
imp 2712 84
= 2709 5
imp 2714 84
all 2715
imp 2716 84
imp 87 2717
imp 2713 2718
all 2719
spec 104 6 354
spec 2720 1 2721
spec 2706 5 2722
mp 117 2723 354
= 1 5
spec 89 1 354
spec 88 5 2726
= 1 17
refl 5
law 2729
subst 2728 5 1 354 2730
mp 2725 2727 2731
mp 2695 2724 2732
mp 2690 2691 2733
intro 2734
intro 2735
gen 2736
gen 2737
mp 121 2686 2738
intro 2739
= 140 0
nz 1
law 2742
+ 5 140
= 2744 648
+ 1 6
= 2746 404
= 6 0
imp 2747 2748
+ 1 112
= 2750 13
= 112 5
imp 2751 2752
all 2753
spec 46 140 354
spec 2754 0 2755
spec 2749 5 2756
+ 17 6
= 2758 1
+ 112 5
= 2760 1
= 1 903
refl 648
law 2763
subst 2762 648 5 907 2764
subst 2761 5 648 2765 354
+ 51 13
= 1 2760
+ 865 5
= 2769 1
+ 51 18
= 2771 598
refl 618
law 2773
subst 2772 8 13 1838 2774
spec 879 1 880
subst 2770 618 2767 2775 2776
= 2760 13
refl 7
law 2779
subst 2778 6 605 917 2780
subst 2761 617 2767 2777 2781
subst 2768 7 2767 2782 2780
+ 17 605
= 2784 1
spec 1398 1 1404
subst 2785 618 2767 2775 2786
= 2758 25
refl 2744
law 2789
subst 2788 140 598 662 2790
subst 2759 1355 2767 2787 2791
subst 2759 2767 7 2783 2792
subst 2759 7 648 2766 2793
mp 2745 2757 2794
mp 2741 2743 2795
mp 84 354 2796
intro 2797
gen 2798
mp 108 354 2799
intro 2800
dne 2801
intro 2802
gen 2803
mp 111 2740 2804
intro 2805
+ 2707 1
= 2807 17
imp 2808 84
all 2809
imp 2810 84
v n5
+ 2812 1
= 2813 91
imp 2814 84
all 2815
imp 2816 84
+ 2707 8
= 2818 17
spec 2815 8 354
+ 2812 18
= 2821 1
= 1 91
+ 2707 5
= 1 2824
refl 92
law 2826
subst 2825 92 17 354 2827
refl 17
law 2829
subst 2823 17 92 2828 2830
= 2821 13
= 1 2707
+ 2812 17
= 1 2834
refl 2824
law 2836
subst 2835 2824 91 354 2837
refl 91
law 2839
subst 2833 91 2824 2838 2840
+ 5 2707
+ 1 2842
+ 2824 1
+ 2834 5
= 1 2845
= 2845 1
+ 2842 1
+ 17 2812
+ 2849 5
= 2850 1
+ 1 2707
+ 5 2852
spec 32 2707 1822
+ 5 2807
+ 2812 5
+ 17 2856
= 2857 25
+ 1 2812
= 2813 2859
spec 15 2707 354
spec 2860 1 2861
refl 2855
law 2863
subst 2858 2807 2852 2862 2864
+ 2849 1
+ 17 2813
= 2866 2867
spec 1418 2707 1419
spec 2868 1 2869
subst 2851 2855 2853 2865 2870
subst 2851 2853 2843 2854 2871
= 2845 13
spec 2860 5 2861
refl 2844
law 2875
subst 2873 2824 2842 2874 2876
subst 2847 2848 2843 2872 2877
subst 2846 2844 2843 2878 2876
+ 2707 13
+ 2812 1813
= 2881 1
+ 1 2824
+ 5 2834
= 2884 8
refl 2883
law 2886
subst 2885 2824 2842 2874 2887
+ 2812 8
+ 5 2813
= 2889 2890
v n6
+ 2892 8
+ 2892 1
+ 5 2894
= 2893 2895
all 2896
spec 34 2707 354
spec 2897 1 2898
spec 2891 5 2899
subst 2882 2883 2843 2888 2900
= 2821 2813
refl 2818
law 2903
subst 2902 8 13 1838 2904
subst 2822 2880 2843 2901 2905
subst 2822 2843 2844 2879 2906
subst 2832 2824 91 2841 2907
subst 2822 92 17 2831 2908
mp 2819 2820 2909
intro 2910
mp 2817 354 2911
intro 2912
gen 2913
mp 95 354 2914
intro 2915
dne 2916
mp 2811 354 2917
intro 2918
gen 2919
mp 95 354 2920
intro 2921
dne 2922
intro 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 105 2806 2928
intro 2929
= 648 1
spec 85 0 354
= 903 1
subst 2933 5 1 354 907
mp 2931 2932 2934
intro 2935
intro 2936
gen 2937
gen 2938
mp 90 2930 2939
intro 2940
+ 91 17
* 2942 5
= 2943 1
* 1 18
* 5 2942
= 2946 1
+ 1611 64
* 5 91
+ 2949 1318
= 2950 1
+ 70 64
+ 1628 1318
+ 1628 1
= 2953 2954
spec 66 1 354
spec 65 5 2956
refl 2952
law 2958
subst 2955 64 59 2957 2959
+ 1 1318
= 2950 2961
spec 65 17 2956
refl 2948
law 2964
subst 2962 1611 70 2963 2965
subst 2951 2952 77 2960 2966
* 5 92
+ 2949 59
= 2968 2969
spec 74 1 354
spec 73 17 2971
spec 2970 5 2972
subst 2947 2948 77 2967 2973
* 2942 1
* 1 2942
= 2975 2976
spec 66 18 354
spec 2977 1 2978
subst 2944 2945 77 2974 2979
gen 2980
gen 2981
gen 2982
mp 81 2941 2983
intro 2984
* 17 2744
* 17 140
+ 69 2987
= 2986 2988
imp 72 2989
all 2990
* 5 404
* 5 0
+ 59 2993
= 2992 2994
ind 72
* 17 648
= 2997 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3001 3002
* 17 0
= 1 3004
mul0 5
law 3006
refl 2993
law 3008
subst 3005 2993 0 3007 3009
refl 3000
law 3011
subst 3003 0 2993 3010 3012
= 1 3001
add0 59
law 3015
subst 3014 3000 59 3016 3012
subst 2999 3000 2994 3013 3017
= 2997 70
refl 2992
law 3020
subst 3019 404 1 652 3021
subst 2998 59 2994 3018 3022
mp 2995 2996 3023
* 91 2758
= 3025 1
* 17 9
s 18
* 91 3028
= 3029 1
+ 68 17
* 91 18
+ 3032 91
= 3033 1
+ 71 17
* 91 17
+ 3036 1628
+ 3037 91
= 3038 1
+ 70 17
+ 69 3040
+ 1628 91
+ 3036 3042
+ 3036 1
= 3043 3044
* 91 6
= 1 3046
mulS 17 1
law 3048
refl 2987
law 3050
subst 3047 2987 3040 3049 3051
refl 3041
law 3053
subst 3045 3040 2987 3052 3054
+ 3037 1
+ 3036 2954
= 3056 3057
* 2707 91
+ 3059 5
+ 3060 1
+ 3059 8
= 3061 3062
all 3063
spec 23 69 354
spec 3064 70 3065
spec 3058 17 3066
subst 3039 3041 2988 3055 3067
+ 1 91
= 3033 3069
refl 3031
law 3071
subst 3070 68 71 354 3072
subst 3034 3035 2988 3068 3073
mulS 17 8
law 3075
subst 3030 3031 2988 3074 3076
= 3025 1629
addS 5 1
law 3079
refl 2986
law 3081
subst 3078 2744 9 3080 3082
subst 3026 3027 2988 3077 3083
intro 3084
gen 3085
mp 2991 3024 3086
gen 3087
gen 3088
mp 75 2985 3089
intro 3090
* 5 140
* 140 5
= 3092 3093
imp 65 3094
all 3095
= 862 48
ind 65
= 2993 1
* 0 5
= 1 3100
spec 49 1 354
refl 48
law 3103
subst 3101 48 0 3102 3104
mul0 1
law 3106
subst 3099 0 48 3105 3107
mp 3097 3098 3108
* 17 6
= 3110 1
+ 59 5
+ 69 17
= 3113 1
* 6 17
= 1 3115
spec 62 1 354
spec 61 5 3117
refl 3093
law 3119
subst 3116 3093 1587 3118 3120
= 3113 42
refl 3112
law 3123
subst 3122 59 64 354 3124
subst 3114 1587 3093 3121 3125
mulS 5 1
law 3127
subst 3111 3112 3093 3126 3128
intro 3129
gen 3130
mp 3096 3109 3131
gen 3132
mp 67 3091 3133
intro 3134
* 6 140
+ 3092 140
= 3136 3137
imp 61 3138
all 3139
* 140 0
+ 862 0
= 3141 3142
ind 61
* 6 0
= 3145 1
= 0 1
+ 2993 0
= 1 3148
add0 862
law 3150
refl 3142
law 3152
subst 3149 3142 862 3151 3153
= 1 2993
refl 862
law 3156
subst 3155 862 0 3107 3157
subst 3147 862 3142 3154 3158
mul0 140
law 3160
subst 3146 0 3142 3159 3161
mp 3143 3144 3162
* 112 6
= 3164 1
+ 58 6
* 112 5
+ 3167 112
= 3168 1
+ 60 6
+ 69 5
+ 3171 112
= 3172 1
+ 60 5
s 3174
+ 3171 17
s 3176
= 3177 1
+ 3112 1
s 3179
+ 3113 5
s 3181
= 3182 1
+ 3112 140
+ 3113 6
= 3185 2746
= 1 3110
refl 3092
law 3188
subst 3187 3092 3112 3128 3189
refl 3184
law 3191
subst 3186 3112 3092 3190 3192
= 1 3185
addS 3112 1
law 3195
subst 3194 3184 3180 3196 3192
subst 3183 3184 3137 3193 3197
= 3177 140
+ 3171 1
+ 3002 5
= 3200 3201
+ 3036 5
+ 3203 1
+ 3044 5
= 3204 3205
all 3206
spec 29 59 354
spec 3207 1 3208
spec 3202 5 3209
refl 3175
law 3211
subst 3199 3174 3179 3210 3212
subst 3178 3180 3137 3198 3213
addS 60 5
law 3215
subst 3173 3175 3137 3214 3216
= 3168 2750
refl 3166
law 3219
subst 3218 58 60 354 3220
subst 3169 3170 3137 3217 3221
mulS 6 1
law 3223
subst 3165 3166 3137 3222 3224
intro 3225
gen 3226
mp 3140 3163 3227
gen 3228
mp 63 3135 3229
intro 3230
* 51 140
= 3232 140
imp 56 3233
all 3234
= 153 0
ind 56
mul0 51
law 3238
mp 3236 3237 3239
* 51 6
= 3241 1
+ 55 51
+ 1666 51
= 3244 1
+ 55 0
s 3246
+ 1666 0
s 3248
= 3249 1
s 55
s 1666
= 3252 140
refl 3251
law 3254
subst 3253 55 1 354 3255
= 3249 140
add0 55
law 3258
refl 3247
law 3260
subst 3257 3246 55 3259 3261
subst 3250 3251 140 3256 3262
addS 55 0
law 3264
subst 3245 3247 140 3263 3265
mulS 51 1
law 3267
subst 3242 3243 140 3266 3268
intro 3269
gen 3270
mp 3235 3240 3271
mp 57 3231 3272
intro 3273
= 1055 1
+ 862 1
+ 2993 5
= 3277 1
spec 3 1 354
= 3277 13
refl 3276
law 3281
subst 3280 862 0 3107 3282
subst 3278 2 1 3279 3283
mulS 1 0
law 3285
subst 3275 3276 1 3284 3286
gen 3287
mp 54 3274 3288
intro 3289
* 0 140
= 3291 0
imp 49 3292
all 3293
= 123 0
ind 49
mp 3295 3296 386
* 0 6
= 3298 1
+ 48 0
+ 3100 0
= 3301 1
add0 48
law 3303
subst 3302 48 0 354 3304
mulS 0 1
law 3306
subst 3299 3300 0 3305 3307
intro 3308
gen 3309
mp 3294 3297 3310
mp 50 3290 3311
intro 3312
= 92 25
= 91 17
imp 3314 3315
= 2807 8
= 2707 5
imp 3317 3318
all 3319
spec 40 17 354
spec 3320 5 3321
spec 3316 1 3322
= 1415 1
+ 5 91
= 3325 1
spec 14 5 612
subst 3326 13 8 3327 354
= 92 3069
spec 15 17 354
spec 3329 1 3330
subst 3324 42 8 3328 3331
mp 36 3323 3332
intro 3333
gen 3334
gen 3335
gen 3336
mp 47 3313 3337
intro 3338
+ 17 140
= 3340 2744
imp 3341 37
imp 38 3342
all 3343
= 648 404
imp 3345 82
ind 38
= 17 1
subst 2933 404 1 652 354
subst 3348 648 1 3349 2765
intro 3350
mp 3346 3347 3351
s 25
= 3353 9
inj 25 8
law 3355
s 1415
= 3357 1
+ 91 6
= 3359 1
subst 3360 2744 9 3080 354
= 1 3359
addS 17 1
law 3363
refl 3340
law 3365
subst 3362 3340 3353 3364 3366
subst 3358 3340 9 3361 3367
mp 3354 3356 3368
mp 36 354 3369
intro 3370
intro 3371
gen 3372
mp 3344 3352 3373
gen 3374
gen 3375
mp 41 3339 3376
intro 3377
+ 91 18
= 3379 1
+ 2942 5
= 3381 1
+ 1813 1
+ 17 91
+ 3384 1
+ 17 92
= 3385 3386
spec 1418 17 1419
spec 3387 1 3388
= 3381 13
spec 3329 5 3330
refl 19
law 3392
subst 3390 18 1813 3391 3393
subst 3382 3383 31 3389 3394
= 1 3381
+ 2942 1
+ 91 25
= 3397 3398
= 2844 2818
all 3400
spec 23 17 354
spec 3401 5 3402
spec 3399 1 3403
subst 3396 19 20 3404 3393
subst 3380 19 31 3395 3405
gen 3406
gen 3407
gen 3408
mp 35 3378 3409
intro 3410
+ 17 13
+ 1415 17
= 1 3413
spec 3401 1 3402
spec 1417 5 3415
refl 26
law 3417
subst 3414 26 3412 3416 3418
= 3379 92
refl 20
law 3421
subst 3420 8 13 1838 3422
subst 3380 3412 26 3419 3423
subst 3382 20 26 3424 3404
gen 3425
gen 3426
gen 3427
mp 30 3411 3428
intro 3429
+ 18 140
+ 17 2744
= 3431 3432
imp 21 3433
all 3434
+ 8 0
+ 5 404
= 3436 3437
ind 21
+ 18 0
= 3440 1
= 18 25
= 1 648
refl 404
law 3444
subst 3443 404 1 652 3445
refl 8
law 3447
subst 3442 1 404 3446 3448
add0 8
law 3450
subst 3441 8 3437 3449 3451
mp 3438 3439 3452
+ 2942 6
= 3454 1
s 19
s 3381
= 3457 1
s 20
s 3379
= 3460 1
+ 17 9
+ 91 3028
= 3463 92
= 1 2758
subst 3465 2744 9 3080 2790
refl 3462
law 3467
subst 3464 9 2744 3466 3468
= 1 3463
addS 17 8
law 3471
subst 3470 3462 3459 3472 3468
subst 3461 3462 3432 3469 3473
= 3457 140
refl 3456
law 3476
subst 3475 19 20 354 3477
subst 3458 3459 3432 3474 3478
addS 18 1
law 3480
subst 3455 3456 3432 3479 3481
intro 3482
gen 3483
mp 3435 3453 3484
gen 3485
gen 3486
mp 24 3430 3487
intro 3488
+ 140 5
= 2744 3490
imp 14 3491
all 3492
= 404 2
ind 14
+ 0 5
= 1 3496
refl 2
law 3498
subst 3497 2 1 3279 3499
subst 2931 1 2 3500 652
mp 3494 3495 3501
= 3028 1
s 13
+ 6 17
= 1 3505
spec 11 1 354
spec 10 5 3507
refl 3490
law 3509
subst 3506 3490 3504 3508 3510
= 3028 140
refl 9
law 3513
subst 3512 8 13 354 3514
subst 3503 3504 3490 3511 3515
subst 2759 9 3490 3516 3080
intro 3517
gen 3518
mp 3493 3502 3519
gen 3520
mp 16 3489 3521
intro 3522
+ 6 140
s 2744
= 3524 3525
imp 10 3526
all 3527
+ 140 0
= 3529 647
ind 10
+ 6 0
= 3532 1
= 6 140
refl 140
law 3535
subst 3534 1 404 3446 3536
add0 140
law 3538
subst 3533 140 647 3537 3539
mp 3530 3531 3540
+ 112 6
= 3542 1
s 7
s 2760
= 3545 1
s 9
s 3028
= 3548 140
refl 3547
law 3550
subst 3549 9 2744 3466 3551
= 3545 140
refl 3544
law 3554
subst 3553 7 9 354 3555
subst 3546 3547 3525 3552 3556
addS 6 1
law 3558
subst 3543 3544 3525 3557 3559
intro 3560
gen 3561
mp 3528 3541 3562
gen 3563
mp 12 3523 3564
intro 3565
+ 0 140
= 3567 140
imp 3 3568
all 3569
= 128 0
ind 3
mp 3571 3572 382
+ 0 6
= 3574 1
s 2
s 3496
= 3577 140
refl 3576
law 3579
subst 3578 2 1 354 3580
addS 0 1
law 3582
subst 3575 3576 140 3581 3583
intro 3584
gen 3585
mp 3570 3573 3586
mp 4 3566 3587"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))))))))))))))))))))))))))))) :=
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
