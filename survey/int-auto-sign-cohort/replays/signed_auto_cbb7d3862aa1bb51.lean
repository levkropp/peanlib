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
= 8 7
bot
imp 10 11
imp 9 12
imp 13 11
imp 14 11
imp 9 11
imp 10 16
imp 17 11
imp 15 18
imp 6 19
imp 19 6
imp 21 11
imp 20 22
imp 23 11
* 0 3
+ 25 1
+ 26 3
+ 26 0
= 27 28
+ 3 3
= 30 7
imp 31 11
imp 9 32
imp 33 11
imp 34 11
+ 3 0
= 36 8
imp 37 11
imp 10 38
imp 39 11
imp 35 40
imp 29 41
imp 41 29
imp 43 11
imp 42 44
imp 45 11
+ 1 25
+ 47 3
+ 47 0
= 48 49
= 8 36
imp 51 11
imp 9 52
imp 53 11
imp 54 11
= 7 30
imp 56 11
imp 10 57
imp 58 11
imp 55 59
imp 50 60
imp 60 50
imp 62 11
imp 61 63
imp 64 11
v n0
s 66
s 67
* 0 68
+ 69 1
+ 70 3
+ 70 0
= 71 72
+ 68 3
= 74 7
imp 75 11
imp 9 76
imp 77 11
imp 78 11
+ 68 0
= 80 8
imp 81 11
imp 10 82
imp 83 11
imp 79 84
imp 73 85
imp 85 73
imp 87 11
imp 86 88
imp 89 11
+ 1 69
+ 91 3
+ 91 0
= 92 93
= 8 80
imp 95 11
imp 9 96
imp 97 11
imp 98 11
= 7 74
imp 100 11
imp 10 101
imp 102 11
imp 99 103
imp 94 104
imp 104 94
imp 106 11
imp 105 107
imp 108 11
* 3 0
+ 110 1
+ 111 3
+ 1 110
+ 113 0
= 112 114
imp 37 12
imp 116 11
imp 117 11
imp 31 16
imp 119 11
imp 118 120
imp 115 121
imp 121 115
imp 123 11
imp 122 124
imp 125 11
* 3 3
+ 127 1
+ 128 3
+ 25 110
+ 130 0
= 129 131
imp 37 32
imp 133 11
imp 134 11
imp 31 38
imp 136 11
imp 135 137
imp 132 138
imp 138 132
imp 140 11
imp 139 141
imp 142 11
+ 110 25
+ 144 3
+ 1 127
+ 146 0
= 145 147
imp 37 52
imp 149 11
imp 150 11
imp 31 57
imp 152 11
imp 151 153
imp 148 154
imp 154 148
imp 156 11
imp 155 157
imp 158 11
* 3 68
+ 160 1
+ 161 3
+ 69 110
+ 163 0
= 162 164
imp 37 76
imp 166 11
imp 167 11
imp 31 82
imp 169 11
imp 168 170
imp 165 171
imp 171 165
imp 173 11
imp 172 174
imp 175 11
+ 110 69
+ 177 3
+ 1 160
+ 179 0
= 178 180
imp 37 96
imp 182 11
imp 183 11
imp 31 101
imp 185 11
imp 184 186
imp 181 187
imp 187 181
imp 189 11
imp 188 190
imp 191 11
+ 113 3
+ 111 0
= 193 194
imp 56 12
imp 196 11
imp 197 11
imp 51 16
imp 199 11
imp 198 200
imp 195 201
imp 201 195
imp 203 11
imp 202 204
imp 205 11
+ 130 3
+ 128 0
= 207 208
imp 56 32
imp 210 11
imp 211 11
imp 51 38
imp 213 11
imp 212 214
imp 209 215
imp 215 209
imp 217 11
imp 216 218
imp 219 11
+ 146 3
+ 144 0
= 221 222
imp 56 52
imp 224 11
imp 225 11
imp 51 57
imp 227 11
imp 226 228
imp 223 229
imp 229 223
imp 231 11
imp 230 232
imp 233 11
+ 163 3
+ 161 0
= 235 236
imp 56 76
imp 238 11
imp 239 11
imp 51 82
imp 241 11
imp 240 242
imp 237 243
imp 243 237
imp 245 11
imp 244 246
imp 247 11
+ 179 3
+ 177 0
= 249 250
imp 56 96
imp 252 11
imp 253 11
imp 51 101
imp 255 11
imp 254 256
imp 251 257
imp 257 251
imp 259 11
imp 258 260
imp 261 11
v n1
s 263
s 264
* 265 0
+ 266 1
+ 267 3
+ 1 266
+ 269 0
= 268 270
+ 265 0
= 272 8
imp 273 12
imp 274 11
imp 275 11
+ 265 3
= 277 7
imp 278 16
imp 279 11
imp 276 280
imp 271 281
imp 281 271
imp 283 11
imp 282 284
imp 285 11
* 265 3
+ 287 1
+ 288 3
+ 25 266
+ 290 0
= 289 291
imp 273 32
imp 293 11
imp 294 11
imp 278 38
imp 296 11
imp 295 297
imp 292 298
imp 298 292
imp 300 11
imp 299 301
imp 302 11
+ 266 25
+ 304 3
+ 1 287
+ 306 0
= 305 307
imp 273 52
imp 309 11
imp 310 11
imp 278 57
imp 312 11
imp 311 313
imp 308 314
imp 314 308
imp 316 11
imp 315 317
imp 318 11
* 265 68
+ 320 1
+ 321 3
+ 69 266
+ 323 0
= 322 324
imp 273 76
imp 326 11
imp 327 11
imp 278 82
imp 329 11
imp 328 330
imp 325 331
imp 331 325
imp 333 11
imp 332 334
imp 335 11
+ 266 69
+ 337 3
+ 1 320
+ 339 0
= 338 340
imp 273 96
imp 342 11
imp 343 11
imp 278 101
imp 345 11
imp 344 346
imp 341 347
imp 347 341
imp 349 11
imp 348 350
imp 351 11
+ 269 3
+ 267 0
= 353 354
= 7 277
imp 356 12
imp 357 11
imp 358 11
= 8 272
imp 360 16
imp 361 11
imp 359 362
imp 355 363
imp 363 355
imp 365 11
imp 364 366
imp 367 11
+ 290 3
+ 288 0
= 369 370
imp 356 32
imp 372 11
imp 373 11
imp 360 38
imp 375 11
imp 374 376
imp 371 377
imp 377 371
imp 379 11
imp 378 380
imp 381 11
+ 306 3
+ 304 0
= 383 384
imp 356 52
imp 386 11
imp 387 11
imp 360 57
imp 389 11
imp 388 390
imp 385 391
imp 391 385
imp 393 11
imp 392 394
imp 395 11
+ 323 3
+ 321 0
= 397 398
imp 356 76
imp 400 11
imp 401 11
imp 360 82
imp 403 11
imp 402 404
imp 399 405
imp 405 399
imp 407 11
imp 406 408
imp 409 11
+ 339 3
+ 337 0
= 411 412
imp 356 96
imp 414 11
imp 415 11
imp 360 101
imp 417 11
imp 416 418
imp 413 419
imp 419 413
imp 421 11
imp 420 422
imp 423 11
imp 424 11
imp 410 425
imp 426 11
imp 427 11
imp 396 428
imp 429 11
imp 430 11
imp 382 431
imp 432 11
imp 433 11
imp 368 434
imp 435 11
imp 436 11
imp 352 437
imp 438 11
imp 439 11
imp 336 440
imp 441 11
imp 442 11
imp 319 443
imp 444 11
imp 445 11
imp 303 446
imp 447 11
imp 448 11
imp 286 449
imp 450 11
imp 451 11
imp 262 452
imp 453 11
imp 454 11
imp 248 455
imp 456 11
imp 457 11
imp 234 458
imp 459 11
imp 460 11
imp 220 461
imp 462 11
imp 463 11
imp 206 464
imp 465 11
imp 466 11
imp 192 467
imp 468 11
imp 469 11
imp 176 470
imp 471 11
imp 472 11
imp 159 473
imp 474 11
imp 475 11
imp 143 476
imp 477 11
imp 478 11
imp 126 479
imp 480 11
imp 481 11
imp 109 482
imp 483 11
imp 484 11
imp 90 485
imp 486 11
imp 487 11
imp 65 488
imp 489 11
imp 490 11
imp 46 491
imp 492 11
imp 493 11
imp 24 494
imp 495 11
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
+ 124 51
+ 124 0
= 125 126
+ 0 0
+ 0 51
= 128 129
+ 51 51
= 131 128
imp 132 84
imp 130 133
imp 134 84
imp 135 84
= 129 128
+ 51 0
= 138 129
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
+ 149 51
+ 149 0
= 150 151
= 129 138
imp 153 84
imp 130 154
imp 155 84
imp 156 84
= 128 131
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
+ 171 51
+ 171 0
= 172 173
+ 169 51
= 175 128
imp 176 84
imp 130 177
imp 178 84
imp 179 84
+ 169 0
= 181 129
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
+ 192 51
+ 192 0
= 193 194
= 129 181
imp 196 84
imp 130 197
imp 198 84
imp 199 84
= 128 175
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
+ 212 51
+ 123 211
+ 214 0
= 213 215
imp 137 84
imp 139 217
imp 218 84
imp 219 84
imp 130 84
imp 132 221
imp 222 84
imp 220 223
imp 216 224
imp 224 216
imp 226 84
imp 225 227
imp 228 84
* 51 51
+ 230 123
+ 231 51
+ 122 211
+ 233 0
= 232 234
imp 139 133
imp 236 84
imp 237 84
imp 132 140
imp 239 84
imp 238 240
imp 235 241
imp 241 235
imp 243 84
imp 242 244
imp 245 84
+ 211 122
+ 247 51
+ 123 230
+ 249 0
= 248 250
imp 139 154
imp 252 84
imp 253 84
imp 132 159
imp 255 84
imp 254 256
imp 251 257
imp 257 251
imp 259 84
imp 258 260
imp 261 84
* 51 169
+ 263 123
+ 264 51
+ 170 211
+ 266 0
= 265 267
imp 139 177
imp 269 84
imp 270 84
imp 132 183
imp 272 84
imp 271 273
imp 268 274
imp 274 268
imp 276 84
imp 275 277
imp 278 84
+ 211 170
+ 280 51
+ 123 263
+ 282 0
= 281 283
imp 139 197
imp 285 84
imp 286 84
imp 132 202
imp 288 84
imp 287 289
imp 284 290
imp 290 284
imp 292 84
imp 291 293
imp 294 84
+ 214 51
+ 212 0
= 296 297
imp 158 217
imp 299 84
imp 300 84
imp 153 221
imp 302 84
imp 301 303
imp 298 304
imp 304 298
imp 306 84
imp 305 307
imp 308 84
+ 233 51
+ 231 0
= 310 311
imp 158 133
imp 313 84
imp 314 84
imp 153 140
imp 316 84
imp 315 317
imp 312 318
imp 318 312
imp 320 84
imp 319 321
imp 322 84
+ 249 51
+ 247 0
= 324 325
imp 158 154
imp 327 84
imp 328 84
imp 153 159
imp 330 84
imp 329 331
imp 326 332
imp 332 326
imp 334 84
imp 333 335
imp 336 84
+ 266 51
+ 264 0
= 338 339
imp 158 177
imp 341 84
imp 342 84
imp 153 183
imp 344 84
imp 343 345
imp 340 346
imp 346 340
imp 348 84
imp 347 349
imp 350 84
+ 282 51
+ 280 0
= 352 353
imp 158 197
imp 355 84
imp 356 84
imp 153 202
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
+ 368 51
+ 123 367
+ 370 0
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
+ 389 51
+ 122 367
+ 391 0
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
+ 405 51
+ 123 388
+ 407 0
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
+ 422 51
+ 170 367
+ 424 0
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
+ 438 51
+ 123 421
+ 440 0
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
+ 370 51
+ 368 0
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
+ 391 51
+ 389 0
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
+ 407 51
+ 405 0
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
+ 424 51
+ 422 0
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
+ 440 51
+ 438 0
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
+ 595 51
+ 595 0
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
= 597 596
s 597
+ 612 1
= 613 596
imp 614 84
all 615
imp 616 84
= 613 5
imp 618 84
all 619
imp 620 84
= 597 1
imp 622 84
imp 621 623
spec 120 597 610
spec 624 596 625
+ 612 0
= 627 596
spec 615 0 610
= 627 1
= 1 596
= 596 1
spec 3 51 610
+ 1 51
= 596 634
= 595 1
add0 0
law 637
+ 0 123
= 639 2
mul0 0
law 641
refl 639
law 643
subst 640 123 0 642 644
+ 1 123
= 595 646
refl 595
law 648
subst 647 123 0 642 649
subst 636 639 128 645 650
subst 636 128 0 638 651
refl 596
law 653
subst 635 595 0 652 654
subst 632 129 51 633 655
subst 631 596 51 656 654
add0 51
law 658
+ 1 0
= 627 660
= 612 168
= 597 660
refl 597
law 664
subst 663 595 0 652 665
subst 622 128 0 638 666
refl 612
law 668
subst 662 597 0 667 669
refl 627
law 671
subst 661 612 51 670 672
subst 630 138 51 659 673
subst 630 51 596 657 674
mp 628 629 675
intro 676
mp 617 626 677
subst 631 596 597 610 654
mp 611 678 679
intro 680
mp 598 681 610
intro 682
dne 683
intro 684
mp 605 610 685
s 128
+ 687 1
= 688 129
imp 689 84
all 690
imp 691 84
= 688 5
imp 693 84
all 694
imp 695 84
= 128 1
imp 697 84
imp 696 698
spec 120 128 610
spec 699 129 700
+ 687 0
= 702 129
spec 690 0 610
= 702 1
= 1 129
refl 129
law 707
subst 706 129 51 633 708
= 702 660
= 687 168
refl 687
law 712
subst 711 128 0 638 713
refl 702
law 715
subst 710 687 51 714 716
subst 705 138 51 659 717
subst 705 51 129 709 718
mp 703 704 719
intro 720
mp 692 701 721
subst 706 129 128 610 708
mp 130 722 723
intro 724
mp 137 610 610
intro 726
intro 727
mp 602 610 728
intro 729
dne 730
mp 137 725 731
intro 732
mp 130 610 610
intro 734
intro 735
mp 599 610 736
intro 737
dne 738
mp 130 722 739
intro 740
mp 600 741 610
intro 742
dne 743
intro 744
mp 601 610 745
mp 603 733 746
intro 747
mp 604 748 610
intro 749
dne 750
intro 751
mp 606 686 752
intro 753
mp 609 610 754
= 126 125
s 126
+ 757 1
= 758 125
imp 759 84
all 760
imp 761 84
= 758 5
imp 763 84
all 764
imp 765 84
= 126 1
imp 767 84
imp 766 768
spec 120 126 610
spec 769 125 770
+ 757 0
= 772 125
spec 760 0 610
= 772 1
= 1 125
= 125 1
= 125 634
= 124 1
= 124 646
spec 49 51 610
refl 124
law 782
subst 780 122 0 781 783
subst 779 639 128 645 784
subst 779 128 0 638 785
refl 125
law 787
subst 778 124 0 786 788
subst 777 129 51 633 789
subst 776 125 51 790 788
= 772 660
= 757 168
= 126 660
refl 126
law 795
subst 794 124 0 786 796
subst 767 128 0 638 797
refl 757
law 799
subst 793 126 0 798 800
refl 772
law 802
subst 792 757 51 801 803
subst 775 138 51 659 804
subst 775 51 125 791 805
mp 773 774 806
intro 807
mp 762 771 808
subst 776 125 126 610 788
mp 756 809 810
intro 811
mp 127 812 610
intro 813
dne 814
intro 815
mp 144 610 816
mp 141 610 728
intro 818
dne 819
mp 137 725 820
intro 821
mp 134 610 736
intro 823
dne 824
mp 130 722 825
intro 826
mp 135 827 610
intro 828
dne 829
intro 830
mp 136 610 831
mp 142 822 832
intro 833
mp 143 834 610
intro 835
dne 836
intro 837
mp 145 817 838
intro 839
mp 148 610 840
= 151 150
s 151
+ 843 1
= 844 150
imp 845 84
all 846
imp 847 84
= 844 5
imp 849 84
all 850
imp 851 84
= 151 1
imp 853 84
imp 852 854
spec 120 151 610
spec 855 150 856
+ 843 0
= 858 150
spec 846 0 610
= 858 1
= 1 150
= 150 1
= 150 634
= 149 1
+ 0 122
= 866 2
refl 866
law 868
subst 867 122 0 781 869
+ 1 122
= 149 871
refl 149
law 873
subst 872 123 0 642 874
subst 865 866 128 870 875
subst 865 128 0 638 876
refl 150
law 878
subst 864 149 0 877 879
subst 863 129 51 633 880
subst 862 150 51 881 879
= 858 660
= 843 168
= 151 660
refl 151
law 886
subst 885 149 0 877 887
subst 853 128 0 638 888
refl 843
law 890
subst 884 151 0 889 891
refl 858
law 893
subst 883 843 51 892 894
subst 861 138 51 659 895
subst 861 51 150 882 896
mp 859 860 897
intro 898
mp 848 857 899
subst 862 150 151 610 879
mp 842 900 901
intro 902
mp 152 903 610
intro 904
dne 905
intro 906
mp 163 610 907
mp 160 610 728
intro 909
dne 910
mp 137 725 911
intro 912
mp 155 610 736
intro 914
dne 915
mp 130 722 916
intro 917
mp 156 918 610
intro 919
dne 920
intro 921
mp 157 610 922
mp 161 913 923
intro 924
mp 162 925 610
intro 926
dne 927
intro 928
mp 164 908 929
intro 930
mp 167 610 931
= 173 172
* 0 366
+ 934 123
+ 935 0
s 936
+ 937 1
+ 935 51
= 938 939
imp 940 84
all 941
imp 942 84
s 112
* 0 944
+ 945 123
+ 946 0
s 947
+ 948 1
= 949 5
imp 950 84
all 951
imp 952 84
= 936 1
imp 954 84
imp 953 955
spec 120 173 610
spec 956 172 957
s 173
+ 959 0
= 960 172
spec 941 0 610
+ 937 0
= 963 1
= 1 939
= 939 1
= 939 634
= 935 1
= 935 646
= 934 1
+ 51 1
+ 51 971
* 0 972
spec 49 972 610
= 934 48
= 366 1
+ 971 51
+ 51 5
+ 978 51
= 979 1
+ 51 634
+ 5 51
+ 51 982
= 983 971
spec 15 1 610
spec 14 51 985
refl 981
law 987
subst 984 634 971 986 988
+ 978 1
+ 51 8
= 990 991
all 992
spec 23 51 610
spec 993 1 994
spec 992 51 995
subst 980 981 972 989 996
s 971
= 1 979
+ 971 0
s 1000
+ 978 0
s 1002
= 1003 168
add0 971
law 1005
refl 1001
law 1007
subst 1004 1000 971 1006 1008
addS 971 0
law 1010
subst 980 1001 998 1009 1011
refl 977
law 1013
subst 999 977 998 1012 1014
= 366 168
= 6 1
= 1 982
= 982 1
s 660
+ 5 0
s 1021
= 1022 168
add0 1
law 1024
refl 1020
law 1026
subst 1023 660 1 1025 1027
addS 1 0
law 1029
subst 1019 1020 168 1028 1030
refl 634
law 1032
subst 1018 634 168 1031 1033
subst 1017 634 971 986 1034
refl 169
law 1036
subst 1016 168 971 1035 1037
subst 976 998 977 1015 1038
subst 976 977 972 997 1039
refl 170
law 1041
subst 975 169 972 1040 1042
subst 970 973 0 974 1043
refl 171
law 1045
subst 969 170 0 1044 1046
subst 968 639 128 645 1047
subst 968 128 0 638 1048
refl 172
law 1050
subst 967 171 0 1049 1051
subst 966 129 51 633 1052
subst 965 172 51 1053 1051
= 963 660
= 937 168
= 936 660
refl 173
law 1058
subst 1057 171 0 1049 1059
subst 954 128 0 638 1060
refl 959
law 1062
subst 1056 173 0 1061 1063
refl 960
law 1065
subst 1055 959 51 1064 1066
subst 964 138 51 659 1067
subst 964 51 172 1054 1068
mp 961 962 1069
intro 1070
mp 943 958 1071
subst 965 172 173 610 1051
mp 933 1072 1073
intro 1074
mp 174 1075 610
intro 1076
dne 1077
intro 1078
mp 187 610 1079
mp 184 610 728
intro 1081
dne 1082
mp 137 725 1083
intro 1084
mp 178 610 736
intro 1086
dne 1087
mp 130 722 1088
intro 1089
mp 179 1090 610
intro 1091
dne 1092
intro 1093
mp 180 610 1094
mp 185 1085 1095
intro 1096
mp 186 1097 610
intro 1098
dne 1099
intro 1100
mp 188 1080 1101
intro 1102
mp 191 610 1103
= 194 193
+ 123 934
+ 1106 0
s 1107
+ 1108 1
+ 1106 51
= 1109 1110
imp 1111 84
all 1112
imp 1113 84
+ 123 945
+ 1115 0
s 1116
+ 1117 1
= 1118 5
imp 1119 84
all 1120
imp 1121 84
= 1107 1
imp 1123 84
imp 1122 1124
spec 120 194 610
spec 1125 193 1126
s 194
+ 1128 0
= 1129 193
spec 1112 0 610
+ 1108 0
= 1132 1
= 1 1110
= 1110 1
= 1110 634
= 1106 1
+ 0 170
+ 0 934
= 1139 2
refl 1138
law 1141
subst 1140 170 0 1044 1142
+ 1 934
= 1106 1144
refl 192
law 1146
subst 1145 123 0 642 1147
subst 1137 1138 128 1143 1148
subst 1137 128 0 638 1149
refl 193
law 1151
subst 1136 192 0 1150 1152
subst 1135 129 51 633 1153
subst 1134 193 51 1154 1152
= 1132 660
= 1108 168
= 1107 660
refl 194
law 1159
subst 1158 192 0 1150 1160
subst 1123 128 0 638 1161
refl 1128
law 1163
subst 1157 194 0 1162 1164
refl 1129
law 1166
subst 1156 1128 51 1165 1167
subst 1133 138 51 659 1168
subst 1133 51 193 1155 1169
mp 1130 1131 1170
intro 1171
mp 1114 1127 1172
subst 1134 193 194 610 1152
mp 1105 1173 1174
intro 1175
mp 195 1176 610
intro 1177
dne 1178
intro 1179
mp 206 610 1180
mp 203 610 728
intro 1182
dne 1183
mp 137 725 1184
intro 1185
mp 198 610 736
intro 1187
dne 1188
mp 130 722 1189
intro 1190
mp 199 1191 610
intro 1192
dne 1193
intro 1194
mp 200 610 1195
mp 204 1186 1196
intro 1197
mp 205 1198 610
intro 1199
dne 1200
intro 1201
mp 207 1181 1202
intro 1203
mp 210 610 1204
= 215 213
s 215
+ 1207 1
= 1208 213
imp 1209 84
all 1210
imp 1211 84
= 1208 5
imp 1213 84
all 1214
imp 1215 84
= 215 1
imp 1217 84
imp 1216 1218
spec 120 215 610
spec 1219 213 1220
+ 1207 0
= 1222 213
spec 1210 0 610
= 1222 1
= 1 213
= 213 1
= 213 634
= 212 1
= 212 646
mul0 51
law 1231
refl 212
law 1233
subst 1230 211 0 1232 1234
subst 1229 639 128 645 1235
subst 1229 128 0 638 1236
refl 213
law 1238
subst 1228 212 0 1237 1239
subst 1227 129 51 633 1240
subst 1226 213 51 1241 1239
= 1222 660
= 1207 168
= 215 660
= 214 1
+ 0 211
= 1247 2
refl 1247
law 1249
subst 1248 211 0 1232 1250
+ 1 211
= 214 1252
refl 214
law 1254
subst 1253 123 0 642 1255
subst 1246 1247 128 1251 1256
subst 1246 128 0 638 1257
refl 215
law 1259
subst 1245 214 0 1258 1260
subst 1217 128 0 638 1261
refl 1207
law 1263
subst 1244 215 0 1262 1264
refl 1222
law 1266
subst 1243 1207 51 1265 1267
subst 1225 138 51 659 1268
subst 1225 51 213 1242 1269
mp 1223 1224 1270
intro 1271
mp 1212 1221 1272
subst 1226 213 215 610 1239
mp 1206 1273 1274
intro 1275
mp 216 1276 610
intro 1277
dne 1278
intro 1279
mp 225 610 1280
= 688 131
imp 1282 84
all 1283
imp 1284 84
spec 699 131 700
+ 687 51
= 1287 131
spec 1283 51 610
= 1287 634
refl 1287
law 1291
subst 1290 687 51 714 1292
mp 1288 1289 1293
intro 1294
mp 1285 1286 1295
= 1 131
refl 131
law 1298
subst 1297 131 128 610 1299
mp 158 1296 1300
intro 1301
mp 132 610 610
intro 1303
intro 1304
mp 222 610 1305
intro 1306
dne 1307
mp 132 1302 1308
intro 1309
mp 218 610 728
intro 1311
dne 1312
mp 137 725 1313
intro 1314
mp 219 1315 610
intro 1316
dne 1317
intro 1318
mp 220 610 1319
mp 223 1310 1320
intro 1321
mp 224 1322 610
intro 1323
dne 1324
intro 1325
mp 226 1281 1326
intro 1327
mp 229 610 1328
= 234 232
s 234
+ 1331 1
= 1332 232
imp 1333 84
all 1334
imp 1335 84
= 1332 5
imp 1337 84
all 1338
imp 1339 84
= 234 1
imp 1341 84
imp 1340 1342
spec 120 234 610
spec 1343 232 1344
+ 1331 51
= 1346 232
spec 1334 51 610
= 1346 1
= 1 232
= 232 634
= 231 1
+ 51 123
= 1353 971
refl 1353
law 1355
subst 1354 123 0 642 1356
= 231 646
spec 56 51 610
refl 231
law 1360
subst 1358 230 51 1359 1361
subst 1352 1353 138 1357 1362
subst 1352 138 51 659 1363
refl 232
law 1365
subst 1351 231 51 1364 1366
subst 1350 232 131 1367 1366
= 1346 634
= 1331 168
= 234 660
= 233 1
= 233 1252
refl 233
law 1374
subst 1373 122 0 781 1375
subst 1372 1247 128 1251 1376
subst 1372 128 0 638 1377
refl 234
law 1379
subst 1371 233 0 1378 1380
subst 1341 128 0 638 1381
refl 1331
law 1383
subst 1370 234 0 1382 1384
refl 1346
law 1386
subst 1369 1331 51 1385 1387
subst 1349 131 232 1368 1388
mp 1347 1348 1389
intro 1390
mp 1336 1345 1391
subst 1350 232 234 610 1366
mp 1330 1392 1393
intro 1394
mp 235 1395 610
intro 1396
dne 1397
intro 1398
mp 242 610 1399
mp 239 610 1305
intro 1401
dne 1402
mp 132 1302 1403
intro 1404
mp 236 610 1305
intro 1406
dne 1407
mp 132 1302 1408
intro 1409
mp 237 1410 610
intro 1411
dne 1412
intro 1413
mp 238 610 1414
mp 240 1405 1415
intro 1416
mp 241 1417 610
intro 1418
dne 1419
intro 1420
mp 243 1400 1421
intro 1422
mp 246 610 1423
intro 610
= 138 1
subst 1426 51 129 709 659
mp 139 610 1427
= 129 1
= 1 138
refl 138
law 1431
subst 1430 138 51 659 1432
subst 1429 51 138 1433 633
mp 153 1428 1434
intro 1435
mp 253 610 1436
mp 84 1425 1437
intro 1438
mp 254 1439 610
intro 1440
dne 1441
intro 1442
intro 1443
mp 258 610 1444
= 248 1
= 1 250
= 250 1
= 250 660
= 249 1
+ 0 230
= 1451 2
refl 1451
law 1453
subst 1452 230 51 1359 1454
+ 1 230
= 249 1456
refl 249
law 1458
subst 1457 123 0 642 1459
subst 1450 1451 129 1455 1460
subst 1450 129 51 633 1461
refl 250
law 1463
subst 1449 249 51 1462 1464
subst 1448 138 51 659 1465
subst 1447 250 51 1466 1464
= 248 634
= 247 1
= 247 871
refl 247
law 1471
subst 1470 211 0 1232 1472
subst 1469 866 128 870 1473
subst 1469 128 0 638 1474
refl 248
law 1476
subst 1468 247 0 1475 1477
subst 1446 129 51 633 1478
subst 1446 51 250 1467 1479
intro 1480
mp 259 1445 1481
intro 1482
mp 262 610 1483
= 267 265
+ 934 211
+ 1486 0
s 1487
+ 1488 1
* 51 366
+ 1490 123
+ 1491 51
= 1489 1492
imp 1493 84
all 1494
imp 1495 84
+ 945 211
+ 1497 0
s 1498
+ 1499 1
= 1500 5
imp 1501 84
all 1502
imp 1503 84
= 1487 1
imp 1505 84
imp 1504 1506
spec 120 267 610
spec 1507 265 1508
s 267
s 51
+ 1511 1
+ 1510 1512
= 1513 265
spec 1494 1512 610
+ 1511 5
+ 1488 1516
= 1517 1
+ 51 972
= 1 1492
= 1492 1
+ 972 51
+ 51 978
+ 1523 51
= 1524 1
+ 51 977
+ 51 979
= 1527 971
refl 1526
law 1529
subst 1528 977 972 997 1530
+ 1523 1
+ 51 990
= 1532 1533
spec 993 971 994
spec 1534 51 1535
subst 1525 1526 1519 1531 1536
= 1492 634
= 1491 1
+ 972 0
add0 972
law 1541
+ 972 123
+ 1523 123
= 1544 1532
refl 1543
law 1546
subst 1545 123 0 642 1547
= 1491 646
= 1490 1
* 51 972
* 51 1523
= 1552 1
* 51 971
+ 230 1554
* 51 978
+ 230 1556
= 1557 1
+ 51 1554
+ 51 1556
= 1560 971
= 1556 1
+ 230 55
* 51 5
+ 230 1564
= 1565 1
+ 51 55
+ 51 1564
= 1568 971
spec 56 1 610
refl 1567
law 1571
subst 1569 55 1 1570 1572
+ 1 1564
= 1565 1574
refl 1563
law 1576
subst 1575 230 51 1359 1577
subst 1566 1567 971 1573 1578
= 1554 1563
* 51 8
+ 1564 55
= 1581 1582
all 1583
spec 74 51 610
spec 1584 51 1585
spec 1580 1 1586
subst 1562 1563 971 1579 1587
refl 1559
law 1589
subst 1561 1554 971 1588 1590
+ 1 1556
= 1557 1592
refl 1555
law 1594
subst 1593 230 51 1359 1595
subst 1558 1559 972 1591 1596
spec 1580 971 1586
subst 1553 1555 972 1597 1598
= 1490 55
refl 263
law 1601
subst 1600 169 972 1040 1602
subst 1550 1551 972 1599 1603
refl 264
law 1605
subst 1549 263 972 1604 1606
subst 1539 1543 1540 1548 1607
subst 1539 1540 972 1542 1608
refl 265
law 1610
subst 1538 264 972 1609 1611
subst 1521 1522 1519 1537 1612
subst 1520 265 1519 1613 1611
+ 51 1512
+ 51 1516
= 1616 971
= 1516 1
+ 131 1
= 1619 972
spec 993 51 994
spec 1620 1 1621
= 1516 13
= 131 1
s 138
= 1625 168
refl 1625
law 1627
subst 1626 138 51 659 1628
addS 51 0
law 1630
subst 1624 1625 1511 1629 1631
subst 1297 131 1511 1632 1299
refl 1512
law 1634
subst 1623 1511 131 1633 1635
subst 1618 1619 972 1622 1636
refl 1615
law 1638
subst 1617 1512 972 1637 1639
+ 1 1516
= 1517 1641
= 1488 168
= 1487 660
= 1486 1
= 1486 1252
refl 266
law 1647
subst 1646 170 0 1044 1648
subst 1645 1247 128 1251 1649
subst 1645 128 0 638 1650
refl 267
law 1652
subst 1644 266 0 1651 1653
subst 1505 128 0 638 1654
refl 1510
law 1656
subst 1643 267 0 1655 1657
refl 1513
law 1659
subst 1642 1510 51 1658 1660
subst 1518 1615 1519 1640 1661
subst 1518 1519 265 1614 1662
mp 1514 1515 1663
intro 1664
mp 1496 1509 1665
subst 1520 265 267 610 1611
mp 1485 1666 1667
intro 1668
mp 268 1669 610
intro 1670
dne 1671
intro 1672
mp 275 610 1673
mp 272 610 1305
intro 1675
dne 1676
mp 132 1302 1677
intro 1678
= 688 378
imp 1680 84
all 1681
imp 1682 84
spec 699 175 700
+ 687 1512
= 1685 175
spec 1681 1512 610
+ 687 1516
= 1688 1
= 1 378
= 378 1
= 378 634
refl 175
law 1693
subst 1692 169 972 1040 1694
subst 1691 1522 1519 1537 1695
subst 1690 175 1519 1696 1694
= 1688 1641
refl 1685
law 1699
subst 1698 687 51 714 1700
subst 1689 1615 1519 1640 1701
subst 1689 1519 175 1697 1702
mp 1686 1687 1703
intro 1704
mp 1683 1684 1705
subst 1690 175 128 610 1694
mp 201 1706 1707
intro 1708
mp 176 610 610
intro 1710
intro 1711
mp 269 610 1712
intro 1713
dne 1714
mp 176 1709 1715
intro 1716
mp 270 1717 610
intro 1718
dne 1719
intro 1720
mp 271 610 1721
mp 273 1679 1722
intro 1723
mp 274 1724 610
intro 1725
dne 1726
intro 1727
mp 276 1674 1728
intro 1729
mp 279 610 1730
+ 211 934
+ 1732 51
s 1733
+ 1734 1
+ 123 1490
+ 1736 0
= 1735 1737
imp 1738 84
all 1739
imp 1740 84
+ 211 945
+ 1742 51
s 1743
+ 1744 1
= 1745 5
imp 1746 84
all 1747
imp 1748 84
= 1733 1
imp 1750 84
imp 1749 1751
spec 120 281 610
spec 1752 283 1753
s 281
+ 1755 1
= 1756 283
spec 1739 1 610
+ 1734 5
= 1759 1
= 1 1737
= 1737 1
= 1737 660
= 1736 1
+ 0 972
spec 3 972 610
+ 0 263
+ 0 1490
= 1768 2
refl 1767
law 1770
subst 1769 263 972 1604 1771
+ 1 1490
= 1736 1773
refl 282
law 1775
subst 1774 123 0 642 1776
subst 1764 1767 1765 1772 1777
subst 1764 1765 972 1766 1778
refl 283
law 1780
subst 1763 282 972 1779 1781
subst 1762 1540 972 1542 1782
subst 1761 283 972 1783 1781
= 1759 13
= 1734 1
= 1734 168
= 1733 634
= 1732 1
= 1732 1144
refl 280
law 1791
subst 1790 211 0 1232 1792
subst 1789 1138 128 1143 1793
subst 1789 128 0 638 1794
refl 281
law 1796
subst 1788 280 0 1795 1797
subst 1750 129 51 633 1798
refl 1755
law 1800
subst 1787 281 51 1799 1801
subst 1786 1511 131 1633 1802
refl 1756
law 1804
subst 1785 1755 131 1803 1805
subst 1760 1619 972 1622 1806
subst 1760 972 283 1784 1807
mp 1757 1758 1808
intro 1809
mp 1741 1754 1810
mp 284 1811 610
intro 1812
dne 1813
intro 1814
mp 291 610 1815
mp 288 610 1305
intro 1817
dne 1818
mp 132 1302 1819
intro 1820
s 129
+ 1822 1
= 1823 373
imp 1824 84
all 1825
imp 1826 84
= 1823 5
imp 1828 84
all 1829
imp 1830 84
imp 1429 84
imp 1831 1832
spec 120 129 610
spec 1833 181 1834
= 1823 181
spec 1825 1 610
+ 1822 5
= 1838 1
= 1 373
= 373 1
= 373 660
refl 181
law 1843
subst 1842 169 972 1040 1844
subst 1841 1540 972 1542 1845
subst 1840 181 972 1846 1844
= 1838 13
= 1822 1
= 1822 168
refl 1822
law 1851
subst 1850 129 51 633 1852
subst 1849 1511 131 1633 1853
refl 1823
law 1855
subst 1848 1822 131 1854 1856
subst 1839 1619 972 1622 1857
subst 1839 972 181 1847 1858
mp 1836 1837 1859
intro 1860
mp 1827 1835 1861
mp 196 610 610
intro 1863
intro 1864
mp 285 610 1865
intro 1866
dne 1867
mp 196 1862 1868
intro 1869
mp 286 1870 610
intro 1871
dne 1872
intro 1873
mp 287 610 1874
mp 289 1821 1875
intro 1876
mp 290 1877 610
intro 1878
dne 1879
intro 1880
mp 292 1816 1881
intro 1882
mp 295 610 1883
= 297 296
s 297
+ 1886 1
= 1887 296
imp 1888 84
all 1889
imp 1890 84
= 1887 5
imp 1892 84
all 1893
imp 1894 84
= 297 1
imp 1896 84
imp 1895 1897
spec 120 297 610
spec 1898 296 1899
+ 1886 0
= 1901 296
spec 1889 0 610
= 1901 1
= 1 296
= 296 1
= 296 634
refl 296
law 1908
subst 1907 214 0 1258 1909
subst 1906 129 51 633 1910
subst 1905 296 51 1911 1909
= 1901 660
= 1886 168
= 297 660
refl 297
law 1916
subst 1915 212 0 1237 1917
subst 1896 128 0 638 1918
refl 1886
law 1920
subst 1914 297 0 1919 1921
refl 1901
law 1923
subst 1913 1886 51 1922 1924
subst 1904 138 51 659 1925
subst 1904 51 296 1912 1926
mp 1902 1903 1927
intro 1928
mp 1891 1900 1929
subst 1905 296 297 610 1909
mp 1885 1930 1931
intro 1932
mp 298 1933 610
intro 1934
dne 1935
intro 1936
mp 305 610 1937
mp 302 610 736
intro 1939
dne 1940
mp 130 722 1941
intro 1942
mp 158 610 610
intro 1944
intro 1945
mp 299 610 1946
intro 1947
dne 1948
mp 158 1296 1949
intro 1950
mp 300 1951 610
intro 1952
dne 1953
intro 1954
mp 301 610 1955
mp 303 1943 1956
intro 1957
mp 304 1958 610
intro 1959
dne 1960
intro 1961
mp 306 1938 1962
intro 1963
mp 309 610 1964
mp 153 610 1434
mp 139 1966 1427
intro 1967
intro 1968
intro 1969
mp 319 610 1970
= 310 1
= 1 311
= 311 1
= 311 660
refl 311
law 1976
subst 1975 231 51 1364 1977
subst 1974 138 51 659 1978
subst 1973 311 51 1979 1977
= 310 634
refl 310
law 1982
subst 1981 233 0 1378 1983
subst 1972 129 51 633 1984
subst 1972 51 311 1980 1985
intro 1986
mp 320 1971 1987
intro 1988
mp 323 610 1989
= 325 324
s 325
+ 1992 1
= 1993 324
imp 1994 84
all 1995
imp 1996 84
= 1993 5
imp 1998 84
all 1999
imp 2000 84
= 325 1
imp 2002 84
imp 2001 2003
spec 120 325 610
spec 2004 324 2005
+ 1992 51
= 2007 324
spec 1995 51 610
= 2007 1
= 1 324
= 324 634
refl 324
law 2013
subst 2012 249 51 1462 2014
subst 2011 324 131 2015 2014
= 2007 634
= 1992 168
= 325 660
refl 325
law 2020
subst 2019 247 0 1475 2021
subst 2002 128 0 638 2022
refl 1992
law 2024
subst 2018 325 0 2023 2025
refl 2007
law 2027
subst 2017 1992 51 2026 2028
subst 2010 131 324 2016 2029
mp 2008 2009 2030
intro 2031
mp 1997 2006 2032
subst 2011 324 325 610 2014
mp 1991 2033 2034
intro 2035
mp 326 2036 610
intro 2037
dne 2038
intro 2039
mp 333 610 2040
mp 330 610 1946
intro 2042
dne 2043
mp 158 1296 2044
intro 2045
mp 327 610 1946
intro 2047
dne 2048
mp 158 1296 2049
intro 2050
mp 328 2051 610
intro 2052
dne 2053
intro 2054
mp 329 610 2055
mp 331 2046 2056
intro 2057
mp 332 2058 610
intro 2059
dne 2060
intro 2061
mp 334 2041 2062
intro 2063
mp 337 610 2064
+ 1486 51
s 2066
+ 2067 1
+ 1491 0
= 2068 2069
imp 2070 84
all 2071
imp 2072 84
+ 1497 51
s 2074
+ 2075 1
= 2076 5
imp 2077 84
all 2078
imp 2079 84
= 2066 1
imp 2081 84
imp 2080 2082
spec 120 338 610
spec 2083 339 2084
s 338
+ 2086 1
= 2087 339
spec 2071 1 610
+ 2067 5
= 2090 1
= 1 2069
= 2069 1
= 2069 660
refl 339
law 2095
subst 2094 264 972 1609 2096
subst 2093 1540 972 1542 2097
subst 2092 339 972 2098 2096
= 2090 13
= 2067 1
= 2067 168
= 2066 634
refl 338
law 2104
subst 2103 266 0 1651 2105
subst 2081 129 51 633 2106
refl 2086
law 2108
subst 2102 338 51 2107 2109
subst 2101 1511 131 1633 2110
refl 2087
law 2112
subst 2100 2086 131 2111 2113
subst 2091 1619 972 1622 2114
subst 2091 972 339 2099 2115
mp 2088 2089 2116
intro 2117
mp 2073 2085 2118
mp 340 2119 610
intro 2120
dne 2121
intro 2122
mp 347 610 2123
subst 1840 181 129 610 1844
mp 196 1862 2125
intro 2126
mp 182 610 610
intro 2128
intro 2129
mp 344 610 2130
intro 2131
dne 2132
mp 182 2127 2133
intro 2134
mp 341 610 1946
intro 2136
dne 2137
mp 158 1296 2138
intro 2139
mp 342 2140 610
intro 2141
dne 2142
intro 2143
mp 343 610 2144
mp 345 2135 2145
intro 2146
mp 346 2147 610
intro 2148
dne 2149
intro 2150
mp 348 2124 2151
intro 2152
mp 351 610 2153
= 353 352
+ 1732 0
s 2156
+ 2157 1
+ 1736 51
= 2158 2159
imp 2160 84
all 2161
imp 2162 84
+ 1742 0
s 2164
+ 2165 1
= 2166 5
imp 2167 84
all 2168
imp 2169 84
= 2156 1
imp 2171 84
imp 2170 2172
spec 120 353 610
spec 2173 352 2174
s 353
+ 2176 1512
= 2177 352
spec 2161 1512 610
+ 2157 1516
= 2180 1
= 1 2159
= 2159 1
= 2159 634
refl 352
law 2185
subst 2184 282 972 1779 2186
subst 2183 1522 1519 1537 2187
subst 2182 352 1519 2188 2186
= 2180 1641
= 2157 168
= 2156 660
refl 353
law 2193
subst 2192 280 0 1795 2194
subst 2171 128 0 638 2195
refl 2176
law 2197
subst 2191 353 0 2196 2198
refl 2177
law 2200
subst 2190 2176 51 2199 2201
subst 2181 1615 1519 1640 2202
subst 2181 1519 352 2189 2203
mp 2178 2179 2204
intro 2205
mp 2163 2175 2206
subst 2182 352 353 610 2186
mp 2155 2207 2208
intro 2209
mp 354 2210 610
intro 2211
dne 2212
intro 2213
mp 361 610 2214
mp 201 610 610
intro 2216
intro 2217
mp 358 610 2218
intro 2219
dne 2220
mp 201 1706 2221
intro 2222
mp 355 610 1946
intro 2224
dne 2225
mp 158 1296 2226
intro 2227
mp 356 2228 610
intro 2229
dne 2230
intro 2231
mp 357 610 2232
mp 359 2223 2233
intro 2234
mp 360 2235 610
intro 2236
dne 2237
intro 2238
mp 362 2215 2239
intro 2240
mp 365 610 2241
= 371 369
* 944 0
+ 123 2244
+ 2245 0
s 2246
+ 2247 1
+ 2244 123
+ 2249 51
= 2248 2250
imp 2251 84
all 2252
imp 2253 84
s 91
s 2255
* 2256 0
+ 123 2257
+ 2258 0
s 2259
+ 2260 1
= 2261 5
imp 2262 84
all 2263
imp 2264 84
= 2246 1
imp 2266 84
imp 2265 2267
spec 120 371 610
spec 2268 369 2269
s 371
+ 2271 0
= 2272 369
spec 2252 0 610
+ 2247 0
= 2275 1
= 1 2250
= 2250 1
= 2250 634
= 2249 1
= 2249 646
= 2244 1
* 1523 0
mul0 1523
law 2284
* 1 0
= 2244 2286
= 944 1
+ 51 17
+ 2289 51
= 2290 1
+ 17 51
+ 51 2292
= 2293 971
= 25 42
spec 15 5 610
spec 2295 51 2296
refl 983
law 2298
subst 2294 982 978 2297 2299
+ 2289 1
+ 51 25
= 2301 2302
spec 993 5 994
spec 2303 51 2304
subst 2291 983 1523 2300 2305
s 978
= 1 2290
+ 2289 0
s 2309
= 2310 168
add0 978
law 2312
refl 1003
law 2314
subst 2311 1002 978 2313 2315
addS 978 0
law 2317
subst 2291 1003 2307 2316 2318
refl 979
law 2320
subst 2308 979 2307 2319 2321
= 944 168
= 112 1
= 1 2292
= 2292 1
+ 17 0
s 2327
= 2328 168
add0 5
law 2330
refl 1022
law 2332
subst 2329 1021 5 2331 2333
addS 5 0
law 2335
subst 2326 1022 6 2334 2336
refl 982
law 2338
subst 2325 982 6 2337 2339
subst 2324 982 978 2297 2340
refl 366
law 2342
subst 2323 6 978 2341 2343
subst 2288 2307 979 2322 2344
subst 2288 979 1523 2306 2345
refl 367
law 2347
subst 2287 366 1523 2346 2348
subst 2282 2283 0 2285 2349
refl 368
law 2351
subst 2281 367 0 2350 2352
subst 2280 639 128 645 2353
subst 2280 128 0 638 2354
refl 369
law 2356
subst 2279 368 0 2355 2357
subst 2278 129 51 633 2358
subst 2277 369 51 2359 2357
= 2275 660
= 2247 168
= 2246 660
= 2245 1
+ 0 367
+ 0 2244
= 2366 2
refl 2365
law 2368
subst 2367 367 0 2350 2369
+ 1 2244
= 2245 2371
refl 370
law 2373
subst 2372 123 0 642 2374
subst 2364 2365 128 2370 2375
subst 2364 128 0 638 2376
refl 371
law 2378
subst 2363 370 0 2377 2379
subst 2266 128 0 638 2380
refl 2271
law 2382
subst 2362 371 0 2381 2383
refl 2272
law 2385
subst 2361 2271 51 2384 2386
subst 2276 138 51 659 2387
subst 2276 51 369 2360 2388
mp 2273 2274 2389
intro 2390
mp 2254 2270 2391
subst 2277 369 371 610 2357
mp 2243 2392 2393
intro 2394
mp 372 2395 610
intro 2396
dne 2397
intro 2398
mp 383 610 2399
+ 944 51
= 688 2401
imp 2402 84
all 2403
imp 2404 84
spec 699 378 700
= 1688 378
spec 2403 1516 610
+ 1511 17
+ 687 2409
= 2410 1
+ 51 1523
= 1 2401
= 2401 1
+ 51 2289
+ 2415 51
= 2416 1
+ 51 2290
= 2418 971
refl 1527
law 2420
subst 2419 979 1523 2306 2421
+ 2415 1
+ 51 2301
= 2423 2424
spec 993 978 994
spec 2425 51 2426
subst 2417 1527 2412 2422 2427
= 2401 634
refl 378
law 2430
subst 2429 366 1523 2346 2431
subst 2414 1524 2412 2428 2432
subst 2413 378 2412 2433 2431
+ 51 2409
= 2435 971
= 2409 1
+ 131 5
spec 1620 5 1621
= 2409 42
refl 1516
law 2441
subst 2440 1511 131 1633 2442
subst 2437 2438 1523 2439 2443
refl 1616
law 2445
subst 2436 1516 1523 2444 2446
+ 1 2409
= 2410 2448
refl 1688
law 2450
subst 2449 687 51 714 2451
subst 2411 1616 2412 2447 2452
subst 2411 2412 378 2434 2453
mp 2407 2408 2454
intro 2455
mp 2405 2406 2456
subst 2413 378 128 610 2431
mp 457 2457 2458
intro 2459
mp 379 610 610
intro 2461
intro 2462
mp 380 610 2463
intro 2464
dne 2465
mp 379 2460 2466
intro 2467
+ 944 0
= 1823 2469
imp 2470 84
all 2471
imp 2472 84
spec 1833 373 1834
= 1838 373
spec 2471 5 610
+ 1822 17
= 2477 1
= 1 2469
= 2469 1
+ 1523 0
add0 1523
law 2482
= 2469 660
refl 373
law 2485
subst 2484 366 1523 2346 2486
subst 2480 2481 1523 2483 2487
subst 2479 373 1523 2488 2486
= 2477 42
refl 1838
law 2491
subst 2490 1822 131 1854 2492
subst 2478 2438 1523 2439 2493
subst 2478 1523 373 2489 2494
mp 2475 2476 2495
intro 2496
mp 2473 2474 2497
subst 2479 373 129 610 2486
mp 461 2498 2499
intro 2500
mp 374 610 610
intro 2502
intro 2503
mp 375 610 2504
intro 2505
dne 2506
mp 374 2501 2507
intro 2508
mp 376 2509 610
intro 2510
dne 2511
intro 2512
mp 377 610 2513
mp 381 2468 2514
intro 2515
mp 382 2516 610
intro 2517
dne 2518
intro 2519
mp 384 2400 2520
intro 2521
mp 387 610 2522
= 392 390
+ 122 2244
+ 2525 0
s 2526
+ 2527 1
* 944 51
+ 2529 123
+ 2530 51
= 2528 2531
imp 2532 84
all 2533
imp 2534 84
+ 122 2257
+ 2536 0
s 2537
+ 2538 1
= 2539 5
imp 2540 84
all 2541
imp 2542 84
= 2526 1
imp 2544 84
imp 2543 2545
spec 120 392 610
spec 2546 390 2547
s 392
+ 2549 1516
= 2550 390
spec 2533 1516 610
+ 2527 2409
= 2553 1
= 1 2531
= 2531 1
= 2531 634
= 2530 1
+ 2415 123
= 2559 2423
refl 1544
law 2561
subst 2560 123 0 642 2562
= 2530 646
= 2529 1
* 1523 51
* 2415 51
= 2567 1
* 978 51
+ 230 2569
* 2289 51
+ 230 2571
= 2572 1
+ 51 2569
+ 51 2571
= 2575 971
= 2571 1
* 5 51
+ 230 2578
* 17 51
+ 230 2580
= 2581 1
+ 51 2578
+ 51 2580
= 2584 971
spec 53 5 610
refl 2583
law 2587
subst 2585 2578 5 2586 2588
+ 1 2580
= 2581 2590
refl 2579
law 2592
subst 2591 230 51 1359 2593
subst 2582 2583 978 2589 2594
* 2289 1
+ 55 70
= 2596 2597
* 978 1
+ 55 59
= 2599 2600
all 2601
spec 80 51 610
spec 2602 5 2603
spec 2598 51 2604
subst 2577 2579 978 2595 2605
refl 2574
law 2607
subst 2576 2569 978 2606 2608
+ 1 2571
= 2572 2610
refl 2570
law 2612
subst 2611 230 51 1359 2613
subst 2573 2574 1523 2609 2614
* 2415 1
+ 55 2596
= 2616 2617
spec 2602 978 2603
spec 2618 51 2619
subst 2568 2570 1523 2615 2620
= 2529 52
refl 388
law 2623
subst 2622 366 1523 2346 2624
subst 2565 2566 1523 2621 2625
refl 389
law 2627
subst 2564 388 1523 2626 2628
subst 2558 1544 2481 2563 2629
subst 2558 2481 1523 2483 2630
refl 390
law 2632
subst 2557 389 1523 2631 2633
subst 2556 1524 2412 2428 2634
subst 2555 390 2412 2635 2633
= 2553 2448
= 2527 168
= 2526 660
= 2525 1
= 2525 2371
refl 391
law 2642
subst 2641 122 0 781 2643
subst 2640 2365 128 2370 2644
subst 2640 128 0 638 2645
refl 392
law 2647
subst 2639 391 0 2646 2648
subst 2544 128 0 638 2649
refl 2549
law 2651
subst 2638 392 0 2650 2652
refl 2550
law 2654
subst 2637 2549 51 2653 2655
subst 2554 1616 2412 2447 2656
subst 2554 2412 390 2636 2657
mp 2551 2552 2658
intro 2659
mp 2535 2548 2660
subst 2555 390 392 610 2633
mp 2524 2661 2662
intro 2663
mp 393 2664 610
intro 2665
dne 2666
intro 2667
mp 400 610 2668
mp 397 610 2463
intro 2670
dne 2671
mp 379 2460 2672
intro 2673
mp 394 610 2504
intro 2675
dne 2676
mp 374 2501 2677
intro 2678
mp 395 2679 610
intro 2680
dne 2681
intro 2682
mp 396 610 2683
mp 398 2674 2684
intro 2685
mp 399 2686 610
intro 2687
dne 2688
intro 2689
mp 401 2669 2690
intro 2691
mp 404 610 2692
+ 2244 122
+ 2694 51
s 2695
+ 2696 1
+ 123 2529
+ 2698 0
= 2697 2699
imp 2700 84
all 2701
imp 2702 84
+ 2257 122
+ 2704 51
s 2705
+ 2706 1
= 2707 5
imp 2708 84
all 2709
imp 2710 84
= 2695 1
imp 2712 84
imp 2711 2713
spec 120 406 610
spec 2714 408 2715
s 406
+ 2717 5
= 2718 408
spec 2701 5 610
+ 2696 17
= 2721 1
= 1 2699
= 2699 1
= 2699 660
= 2698 1
+ 0 1523
spec 3 1523 610
+ 0 388
+ 0 2529
= 2730 2
refl 2729
law 2732
subst 2731 388 1523 2626 2733
+ 1 2529
= 2698 2735
refl 407
law 2737
subst 2736 123 0 642 2738
subst 2726 2729 2727 2734 2739
subst 2726 2727 1523 2728 2740
refl 408
law 2742
subst 2725 407 1523 2741 2743
subst 2724 2481 1523 2483 2744
subst 2723 408 1523 2745 2743
= 2721 42
= 2696 1
= 2696 168
= 2695 634
= 2694 1
= 2694 871
refl 405
law 2753
subst 2752 367 0 2350 2754
subst 2751 866 128 870 2755
subst 2751 128 0 638 2756
refl 406
law 2758
subst 2750 405 0 2757 2759
subst 2712 129 51 633 2760
refl 2717
law 2762
subst 2749 406 51 2761 2763
subst 2748 1511 131 1633 2764
refl 2718
law 2766
subst 2747 2717 131 2765 2767
subst 2722 2438 1523 2439 2768
subst 2722 1523 408 2746 2769
mp 2719 2720 2770
intro 2771
mp 2703 2716 2772
mp 409 2773 610
intro 2774
dne 2775
intro 2776
mp 416 610 2777
mp 413 610 2463
intro 2779
dne 2780
mp 379 2460 2781
intro 2782
mp 410 610 2504
intro 2784
dne 2785
mp 374 2501 2786
intro 2787
mp 411 2788 610
intro 2789
dne 2790
intro 2791
mp 412 610 2792
mp 414 2783 2793
intro 2794
mp 415 2795 610
intro 2796
dne 2797
intro 2798
mp 417 2778 2799
intro 2800
mp 420 610 2801
= 425 423
+ 934 2244
+ 2804 0
s 2805
+ 2806 1
* 944 366
+ 2808 123
+ 2809 51
= 2807 2810
imp 2811 84
all 2812
imp 2813 84
+ 945 2257
+ 2815 0
s 2816
+ 2817 1
= 2818 5
imp 2819 84
all 2820
imp 2821 84
= 2805 1
imp 2823 84
imp 2822 2824
spec 120 425 610
spec 2825 423 2826
s 425
s 1511
s 2829
* 1511 5
+ 2830 2831
+ 2832 59
* 1511 1
+ 2833 2834
+ 2828 2835
= 2836 423
spec 2812 2835 610
* 1511 17
+ 2830 2839
+ 2840 69
+ 2841 2831
+ 2806 2842
= 2843 1
+ 5 5
+ 64 2845
+ 1 2846
+ 1 2847
+ 51 2848
+ 51 2849
+ 51 2850
+ 51 2851
+ 51 2852
= 1 2810
= 2810 1
+ 2852 51
* 5 17
+ 17 17
+ 2857 2858
+ 5 2859
+ 5 2860
+ 51 2861
+ 51 2862
+ 51 2863
+ 51 2864
+ 2865 51
= 2866 1
+ 2851 51
+ 51 2868
+ 2864 51
+ 51 2870
= 2871 971
= 2870 1
+ 2850 51
+ 51 2874
+ 2863 51
+ 51 2876
= 2877 971
= 2876 1
+ 2849 51
+ 51 2880
+ 2862 51
+ 51 2882
= 2883 971
= 2882 1
+ 2848 51
+ 51 2886
+ 2861 51
+ 51 2888
= 2889 971
= 2888 1
+ 51 2847
+ 1 2892
+ 5 971
= 2894 991
spec 34 1 610
spec 33 51 2896
spec 2895 2847 2897
+ 2847 51
+ 1 2899
+ 2860 51
+ 5 2901
= 2902 8
= 2901 1
+ 51 2846
+ 1 2905
spec 2895 2846 2897
+ 2846 51
+ 1 2908
+ 2859 51
+ 5 2910
= 2911 8
= 2910 1
+ 51 2845
+ 64 2914
+ 2857 971
+ 2857 1
+ 51 2917
= 2916 2918
* 17 91
+ 2920 8
+ 2920 1
+ 5 2922
= 2921 2923
all 2924
spec 34 64 610
spec 2925 51 2926
spec 2919 2845 2927
+ 2845 51
+ 64 2929
+ 2858 51
+ 2857 2931
= 2932 2917
= 2931 1
+ 5 978
+ 17 971
= 2936 2302
+ 91 8
+ 5 92
= 2938 2939
all 2940
spec 34 5 610
spec 2941 51 2942
spec 2937 5 2943
+ 5 982
+ 17 2292
= 2946 25
refl 2945
law 2948
subst 2947 982 978 2297 2949
+ 2858 1
+ 17 25
= 2951 2952
+ 91 5
+ 2954 1
= 2955 2938
all 2956
spec 23 5 610
spec 2957 5 2958
spec 2953 51 2959
subst 2934 2945 2935 2950 2960
subst 2934 2935 2914 2944 2961
refl 2930
law 2963
subst 2933 2929 2914 2962 2964
+ 2859 1
+ 2857 2951
= 2966 2967
+ 2920 5
+ 2969 1
= 2970 2921
all 2971
spec 23 64 610
spec 2972 2845 2973
spec 2968 51 2974
subst 2913 2930 2915 2965 2975
subst 2913 2915 2905 2928 2976
refl 2909
law 2978
subst 2912 2908 2905 2977 2979
+ 2860 1
+ 5 2966
= 2981 2982
spec 23 1 610
spec 22 2846 2984
spec 2983 51 2985
subst 2904 2909 2906 2980 2986
subst 2904 2906 2892 2907 2987
refl 2900
law 2989
subst 2903 2899 2892 2988 2990
+ 2861 1
+ 5 2981
= 2992 2993
spec 22 2847 2984
spec 2994 51 2995
subst 2891 2900 2893 2991 2996
subst 2891 2893 2849 2898 2997
refl 2887
law 2999
subst 2890 2886 2849 2998 3000
+ 2862 1
+ 51 2992
= 3002 3003
spec 993 2848 994
spec 3004 51 3005
subst 2885 2887 2850 3001 3006
refl 2881
law 3008
subst 2884 2880 2850 3007 3009
+ 2863 1
+ 51 3002
= 3011 3012
spec 993 2849 994
spec 3013 51 3014
subst 2879 2881 2851 3010 3015
refl 2875
law 3017
subst 2878 2874 2851 3016 3018
+ 2864 1
+ 51 3011
= 3020 3021
spec 993 2850 994
spec 3022 51 3023
subst 2873 2875 2852 3019 3024
refl 2869
law 3026
subst 2872 2868 2852 3025 3027
+ 2865 1
+ 51 3020
= 3029 3030
spec 993 2851 994
spec 3031 51 3032
subst 2867 2869 2853 3028 3033
= 2810 634
= 2809 1
+ 2852 0
add0 2852
law 3038
+ 2852 123
+ 2865 123
= 3041 3029
refl 3040
law 3043
subst 3042 123 0 642 3044
= 2809 646
= 2808 1
* 1523 972
* 2415 1523
= 3049 1
+ 51 2892
+ 972 3051
+ 51 2860
+ 51 3053
+ 1523 3054
= 3055 1
+ 971 3051
+ 51 3057
+ 978 3054
+ 51 3059
= 3060 971
= 3059 1
+ 1 3051
+ 51 3063
+ 5 3054
+ 51 3065
= 3066 971
= 3065 1
+ 51 2893
+ 5 3053
+ 51 3070
= 3071 971
refl 3069
law 3073
subst 3072 2893 2849 2898 3074
spec 2895 2892 2897
subst 3068 3069 2850 3075 3076
refl 3064
law 3078
subst 3067 3063 2850 3077 3079
spec 992 3051 995
subst 3062 3064 2851 3080 3081
refl 3058
law 3083
subst 3061 3057 2851 3082 3084
spec 1534 3051 1535
subst 3056 3058 2852 3085 3086
* 978 972
+ 1551 3088
* 2289 1523
+ 1552 3090
= 3091 1
+ 972 3088
+ 1523 3090
= 3094 1532
= 3090 1
+ 972 2846
+ 1523 2859
= 3098 1
+ 971 2846
+ 51 3100
+ 978 2859
+ 51 3102
= 3103 971
spec 992 2846 995
refl 3101
law 3106
subst 3104 3100 2892 3105 3107
spec 1534 2846 1535
subst 3099 3101 3051 3108 3109
* 5 972
+ 1551 3111
* 17 1523
+ 1552 3113
= 3114 1
+ 972 3111
+ 1523 3113
= 3117 1532
= 3113 1
+ 64 5
+ 5 3120
+ 17 2917
+ 2857 25
= 3122 3123
spec 2941 64 2942
spec 3124 5 3125
* 5 971
+ 2578 3127
* 17 978
+ 2580 3129
= 3130 1
+ 5 3127
+ 17 3129
= 3133 25
= 3129 1
+ 5 64
spec 2295 64 2296
+ 2578 59
+ 2580 69
= 3139 1
+ 5 59
+ 17 69
= 3142 25
* 1 17
= 70 3144
spec 66 5 610
spec 3145 1 3146
refl 3141
law 3148
subst 3143 59 64 3147 3149
+ 1 69
= 3139 3151
refl 3138
law 3153
subst 3152 2578 5 2586 3154
subst 3140 3141 3136 3150 3155
* 17 971
+ 2580 70
= 3157 3158
* 91 8
* 91 5
* 91 1
+ 3161 3162
= 3160 3163
all 3164
spec 74 5 610
spec 3165 51 3166
spec 3159 1 3167
subst 3135 3138 3136 3156 3168
subst 3135 3136 3120 3137 3169
refl 3132
law 3171
subst 3134 3127 3120 3170 3172
+ 1 3129
= 3130 3174
refl 3128
law 3176
subst 3175 2578 5 2586 3177
subst 3131 3132 3121 3173 3178
spec 3159 971 3167
subst 3119 3128 3121 3179 3180
subst 3119 3121 2846 3126 3181
refl 3116
law 3183
subst 3118 3111 2846 3182 3184
+ 1 3113
= 3114 3186
refl 3112
law 3188
subst 3187 1551 972 1599 3189
subst 3115 3116 3097 3185 3190
spec 2598 972 2604
subst 3096 3112 3097 3191 3192
subst 3096 3097 3051 3110 3193
refl 3093
law 3195
subst 3095 3088 3051 3194 3196
+ 1 3090
= 3091 3198
refl 3089
law 3200
subst 3199 1551 972 1599 3201
subst 3092 3093 3052 3197 3202
spec 2618 972 2619
subst 3050 3089 3052 3203 3204
subst 3050 3052 2852 3087 3205
* 1523 169
* 2415 366
= 3208 2616
refl 3207
law 3210
subst 3209 169 972 1040 3211
* 1 366
= 2808 3213
refl 421
law 3215
subst 3214 366 1523 2346 3216
subst 3047 3207 3048 3212 3217
subst 3047 3048 2852 3206 3218
refl 422
law 3220
subst 3046 421 2852 3219 3221
subst 3036 3040 3037 3045 3222
subst 3036 3037 2852 3039 3223
refl 423
law 3225
subst 3035 422 2852 3224 3226
subst 2855 2856 2853 3034 3227
subst 2854 423 2853 3228 3226
+ 51 2835
+ 51 2842
= 3231 971
= 2842 1
+ 51 2905
+ 51 3234
+ 51 3235
+ 1 1
+ 3236 3237
+ 51 2859
+ 51 3239
+ 51 3240
+ 51 3241
+ 3242 2845
= 3243 1
+ 3235 3237
+ 51 3245
+ 3241 2845
+ 51 3247
= 3248 971
= 3247 1
+ 3234 3237
+ 51 3251
+ 3240 2845
+ 51 3253
= 3254 971
= 3253 1
+ 2905 3237
+ 51 3257
+ 3239 2845
+ 51 3259
= 3260 971
= 3259 1
+ 2846 3237
+ 51 3263
+ 2859 2845
+ 51 3265
= 3266 971
= 3265 1
+ 1 2845
+ 1 3269
+ 64 3270
+ 5 2858
+ 5 3272
+ 2857 3273
= 3274 1
+ 64 3269
+ 1 3276
+ 2857 3272
+ 5 3278
= 3279 8
+ 2857 8
+ 5 2917
= 3281 3282
spec 2925 1 2926
spec 3283 2845 3284
refl 3277
law 3286
subst 3280 3276 2847 3285 3287
spec 3283 3269 3284
subst 3275 3277 2848 3288 3289
+ 2845 3237
+ 64 3291
+ 2858 2845
+ 2857 3293
= 3294 2917
= 3293 1
+ 1 13
+ 5 3297
+ 5 17
+ 5 3299
+ 17 3300
= 3301 1
+ 5 13
+ 1 3303
+ 17 3299
+ 5 3305
= 3306 8
spec 2941 1 2942
spec 32 5 3308
refl 3304
law 3310
subst 3307 3303 3269 3309 3311
spec 32 13 3308
subst 3302 3304 3270 3312 3313
+ 5 3237
+ 5 3315
+ 17 2845
+ 17 3317
= 3318 25
= 3317 1
+ 1 8
+ 5 18
= 3322 8
spec 2295 1 2296
refl 3321
law 3325
subst 3323 8 13 3324 3326
spec 32 1 3308
subst 3320 3321 3297 3327 3328
refl 3316
law 3330
subst 3319 3315 3297 3329 3331
spec 2953 3237 2959
subst 3296 3316 3298 3332 3333
subst 3296 3298 3270 3314 3334
refl 3292
law 3336
subst 3295 3291 3270 3335 3337
spec 2968 3237 2974
subst 3268 3292 3271 3338 3339
subst 3268 3271 2848 3290 3340
refl 3264
law 3342
subst 3267 3263 2848 3341 3343
+ 3239 1
+ 51 2966
= 3345 3346
spec 993 2846 994
spec 3347 3237 3348
subst 3262 3264 2849 3344 3349
refl 3258
law 3351
subst 3261 3257 2849 3350 3352
+ 3240 1
+ 51 3345
= 3354 3355
spec 993 2905 994
spec 3356 3237 3357
subst 3256 3258 2850 3353 3358
refl 3252
law 3360
subst 3255 3251 2850 3359 3361
+ 3241 1
+ 51 3354
= 3363 3364
spec 993 3234 994
spec 3365 3237 3366
subst 3250 3252 2851 3362 3367
refl 3246
law 3369
subst 3249 3245 2851 3368 3370
+ 3242 1
+ 51 3363
= 3372 3373
spec 993 3235 994
spec 3374 3237 3375
subst 3244 3246 2852 3371 3376
+ 3236 2834
+ 3242 2831
= 3379 3372
= 2831 1
* 131 1
* 131 5
= 3383 1
+ 55 55
+ 1564 1564
= 3386 1
+ 1 55
+ 5 1564
= 3389 8
refl 3388
law 3391
subst 3390 55 1 1570 3392
= 3386 1574
refl 3385
law 3395
subst 3394 55 1 1570 3396
subst 3387 3388 3237 3393 3397
= 3382 3385
spec 2602 51 2603
spec 3399 1 3400
subst 3384 3385 3237 3398 3401
= 2831 64
refl 2834
law 3404
subst 3403 1511 131 1633 3405
subst 3381 3382 3237 3402 3406
refl 3378
law 3408
subst 3380 2834 3237 3407 3409
+ 1 2831
= 2842 3411
= 2841 1
+ 51 2914
+ 51 3414
+ 51 3415
+ 3416 64
+ 51 2858
+ 51 3418
+ 51 3419
+ 51 3420
+ 3421 2857
= 3422 1
+ 3415 64
+ 51 3424
+ 3420 2857
+ 51 3426
= 3427 971
= 3426 1
+ 3414 64
+ 51 3430
+ 3419 2857
+ 51 3432
= 3433 971
= 3432 1
+ 2914 64
+ 51 3436
+ 3418 2857
+ 51 3438
= 3439 971
= 3438 1
+ 2845 64
+ 51 3442
+ 2858 2857
+ 51 3444
= 3445 971
= 3444 1
+ 5 3136
+ 17 2857
+ 17 3449
= 3450 25
refl 3448
law 3452
subst 3451 3136 3120 3137 3453
spec 2953 64 2959
subst 3447 3448 3121 3454 3455
subst 3447 3121 2846 3126 3456
refl 3443
law 3458
subst 3446 3442 2846 3457 3459
+ 3418 1
+ 51 2951
= 3461 3462
spec 993 2845 994
spec 3463 64 3464
subst 3441 3443 2905 3460 3465
refl 3437
law 3467
subst 3440 3436 2905 3466 3468
+ 3419 1
+ 51 3461
= 3470 3471
spec 993 2914 994
spec 3472 64 3473
subst 3435 3437 3234 3469 3474
refl 3431
law 3476
subst 3434 3430 3234 3475 3477
+ 3420 1
+ 51 3470
= 3479 3480
spec 993 3414 994
spec 3481 64 3482
subst 3429 3431 3235 3478 3483
refl 3425
law 3485
subst 3428 3424 3235 3484 3486
+ 3421 1
+ 51 3479
= 3488 3489
spec 993 3415 994
spec 3490 64 3491
subst 3423 3425 3236 3487 3492
+ 3416 59
+ 3421 69
= 3495 3488
refl 3494
law 3497
subst 3496 59 64 3147 3498
= 2841 3151
= 2840 1
+ 51 131
+ 51 3502
+ 3503 2845
+ 3503 2858
= 3505 1
+ 3502 2845
+ 51 3507
+ 3502 2858
+ 51 3509
= 3510 971
= 3509 1
+ 131 2845
+ 51 3513
+ 131 2858
+ 51 3515
= 3516 971
spec 1620 2845 1621
refl 3514
law 3519
subst 3517 3513 3414 3518 3520
+ 3502 1
+ 51 1619
= 3522 3523
spec 993 131 994
spec 3524 2845 3525
subst 3512 3514 3415 3521 3526
refl 3508
law 3528
subst 3511 3507 3415 3527 3529
+ 3503 1
+ 51 3522
= 3531 3532
spec 993 3502 994
spec 3533 2845 3534
subst 3506 3508 3416 3530 3535
+ 3503 2831
+ 3503 2839
= 3538 3531
= 2839 1
* 131 17
= 3541 1
* 51 17
+ 3543 3543
= 3544 1
+ 17 3543
= 3546 25
spec 56 5 610
refl 3389
law 3549
subst 3547 1564 5 3548 3550
+ 1 3543
= 3544 3552
refl 3386
law 3554
subst 3553 1564 5 3548 3555
subst 3545 3389 2845 3551 3556
spec 3399 5 3400
subst 3542 3386 2845 3557 3558
= 2839 3144
refl 2831
law 3561
subst 3560 1511 131 1633 3562
subst 3540 3383 2845 3559 3563
refl 3537
law 3565
subst 3539 2831 2845 3564 3566
+ 1 2839
= 2840 3568
= 2830 1
+ 3502 51
= 3571 1
+ 131 51
+ 51 3573
= 3574 971
spec 1620 51 1621
refl 3574
law 3577
subst 3575 3573 3502 3576 3578
spec 3524 51 3525
subst 3572 3574 3503 3579 3580
s 3502
= 1 3571
+ 3502 0
s 3584
= 3585 168
add0 3502
law 3587
refl 3585
law 3589
subst 3586 3584 3502 3588 3590
addS 3502 0
law 3592
subst 3572 3585 3582 3591 3593
refl 3571
law 3595
subst 3583 3571 3582 3594 3596
= 2830 168
= 2829 1
s 131
= 1 3573
= 3573 1
+ 131 0
s 3603
= 3604 168
add0 131
law 3606
refl 3604
law 3608
subst 3605 3603 131 3607 3609
addS 131 0
law 3611
subst 3602 3604 3600 3610 3612
refl 3573
law 3614
subst 3601 3573 3600 3613 3615
= 2829 168
refl 2829
law 3618
subst 3617 1511 131 1633 3619
subst 3599 3600 3573 3616 3620
subst 3599 3573 3502 3576 3621
refl 2830
law 3623
subst 3598 2829 3502 3622 3624
subst 3570 3582 3571 3597 3625
subst 3570 3571 3503 3581 3626
refl 2832
law 3628
subst 3569 2830 3503 3627 3629
subst 3501 3537 3504 3567 3630
subst 3501 3504 3416 3536 3631
refl 2833
law 3633
subst 3500 2832 3416 3632 3634
subst 3413 3494 3417 3499 3635
subst 3413 3417 3236 3493 3636
refl 2835
law 3638
subst 3412 2833 3236 3637 3639
subst 3233 3378 3238 3410 3640
subst 3233 3238 2852 3377 3641
refl 3230
law 3643
subst 3232 2835 2852 3642 3644
+ 1 2842
= 2843 3646
= 2806 168
= 2805 660
= 2804 1
= 2804 2371
refl 424
law 3652
subst 3651 170 0 1044 3653
subst 3650 2365 128 2370 3654
subst 3650 128 0 638 3655
refl 425
law 3657
subst 3649 424 0 3656 3658
subst 2823 128 0 638 3659
refl 2828
law 3661
subst 3648 425 0 3660 3662
refl 2836
law 3664
subst 3647 2828 51 3663 3665
subst 2844 3230 2853 3645 3666
subst 2844 2853 423 3229 3667
mp 2837 2838 3668
intro 3669
mp 2814 2827 3670
subst 2854 423 425 610 3226
mp 2803 3671 3672
intro 3673
mp 426 3674 610
intro 3675
dne 3676
intro 3677
mp 433 610 3678
mp 430 610 2463
intro 3680
dne 3681
mp 379 2460 3682
intro 3683
mp 427 610 2504
intro 3685
dne 3686
mp 374 2501 3687
intro 3688
mp 428 3689 610
intro 3690
dne 3691
intro 3692
mp 429 610 3693
mp 431 3684 3694
intro 3695
mp 432 3696 610
intro 3697
dne 3698
intro 3699
mp 434 3679 3700
intro 3701
mp 437 610 3702
+ 2244 934
+ 3704 51
s 3705
+ 3706 1
+ 123 2808
+ 3708 0
= 3707 3709
imp 3710 84
all 3711
imp 3712 84
+ 2257 945
+ 3714 51
s 3715
+ 3716 1
= 3717 5
imp 3718 84
all 3719
imp 3720 84
= 3705 1
imp 3722 84
imp 3721 3723
spec 120 439 610
spec 3724 441 3725
s 439
+ 1511 2831
+ 3728 59
+ 3729 2834
+ 3727 3730
= 3731 441
spec 3711 3730 610
+ 1511 2839
+ 3734 69
+ 3735 2831
+ 3706 3736
= 3737 1
= 1 3709
= 3709 1
= 3709 660
= 3708 1
+ 0 2852
spec 3 2852 610
+ 0 421
+ 0 2808
= 3746 2
refl 3745
law 3748
subst 3747 421 2852 3219 3749
+ 1 2808
= 3708 3751
refl 440
law 3753
subst 3752 123 0 642 3754
subst 3742 3745 3743 3750 3755
subst 3742 3743 2852 3744 3756
refl 441
law 3758
subst 3741 440 2852 3757 3759
subst 3740 3037 2852 3039 3760
subst 3739 441 2852 3761 3759
+ 131 2850
spec 1620 2850 1621
+ 131 3730
+ 131 3736
= 3766 1619
= 3736 1
+ 3234 2834
+ 3240 2831
= 3770 3354
refl 3769
law 3772
subst 3771 2834 3237 3407 3773
= 3736 3411
= 3735 1
+ 3414 59
+ 3419 69
= 3778 3470
refl 3777
law 3780
subst 3779 59 64 3147 3781
= 3735 3151
= 3734 1
+ 131 2831
+ 131 2839
= 3786 1619
refl 3785
law 3788
subst 3787 2831 2845 3564 3789
= 3734 3568
refl 3728
law 3792
subst 3791 1511 131 1633 3793
subst 3784 3785 3513 3790 3794
subst 3784 3513 3414 3518 3795
refl 3729
law 3797
subst 3783 3728 3414 3796 3798
subst 3776 3777 3430 3782 3799
subst 3776 3430 3234 3475 3800
refl 3730
law 3802
subst 3775 3729 3234 3801 3803
subst 3768 3769 3251 3774 3804
subst 3768 3251 2850 3359 3805
refl 3765
law 3807
subst 3767 3730 2850 3806 3808
+ 1 3736
= 3737 3810
= 3706 1
= 3706 168
= 3705 634
= 3704 1
= 3704 1144
refl 438
law 3817
subst 3816 367 0 2350 3818
subst 3815 1138 128 1143 3819
subst 3815 128 0 638 3820
refl 439
law 3822
subst 3814 438 0 3821 3823
subst 3722 129 51 633 3824
refl 3727
law 3826
subst 3813 439 51 3825 3827
subst 3812 1511 131 1633 3828
refl 3731
law 3830
subst 3811 3727 131 3829 3831
subst 3738 3765 3763 3809 3832
subst 3738 3763 2852 3764 3833
subst 3738 2852 441 3762 3834
mp 3732 3733 3835
intro 3836
mp 3713 3726 3837
mp 442 3838 610
intro 3839
dne 3840
intro 3841
mp 449 610 3842
mp 446 610 2463
intro 3844
dne 3845
mp 379 2460 3846
intro 3847
mp 443 610 2504
intro 3849
dne 3850
mp 374 2501 3851
intro 3852
mp 444 3853 610
intro 3854
dne 3855
intro 3856
mp 445 610 3857
mp 447 3848 3858
intro 3859
mp 448 3860 610
intro 3861
dne 3862
intro 3863
mp 450 3843 3864
intro 3865
mp 453 610 3866
= 455 454
+ 2249 0
s 3869
+ 3870 1
+ 2245 51
= 3871 3872
imp 3873 84
all 3874
imp 3875 84
+ 2257 123
+ 3877 0
s 3878
+ 3879 1
= 3880 5
imp 3881 84
all 3882
imp 3883 84
= 3869 1
imp 3885 84
imp 3884 3886
spec 120 455 610
spec 3887 454 3888
s 455
+ 3890 0
= 3891 454
spec 3874 0 610
+ 3870 0
= 3894 1
= 1 3872
= 3872 1
= 3872 634
refl 454
law 3899
subst 3898 370 0 2377 3900
subst 3897 129 51 633 3901
subst 3896 454 51 3902 3900
= 3894 660
= 3870 168
= 3869 660
refl 455
law 3907
subst 3906 368 0 2355 3908
subst 3885 128 0 638 3909
refl 3890
law 3911
subst 3905 455 0 3910 3912
refl 3891
law 3914
subst 3904 3890 51 3913 3915
subst 3895 138 51 659 3916
subst 3895 51 454 3903 3917
mp 3892 3893 3918
intro 3919
mp 3876 3889 3920
subst 3896 454 455 610 3900
mp 3868 3921 3922
intro 3923
mp 456 3924 610
intro 3925
dne 3926
intro 3927
mp 465 610 3928
mp 461 610 610
intro 3930
intro 3931
mp 462 610 3932
intro 3933
dne 3934
mp 461 2498 3935
intro 3936
mp 457 610 610
intro 3938
intro 3939
mp 458 610 3940
intro 3941
dne 3942
mp 457 2457 3943
intro 3944
mp 459 3945 610
intro 3946
dne 3947
intro 3948
mp 460 610 3949
mp 463 3937 3950
intro 3951
mp 464 3952 610
intro 3953
dne 3954
intro 3955
mp 466 3929 3956
intro 3957
mp 469 610 3958
+ 2525 51
s 3960
+ 3961 1
+ 2530 0
= 3962 3963
imp 3964 84
all 3965
imp 3966 84
+ 2536 51
s 3968
+ 3969 1
= 3970 5
imp 3971 84
all 3972
imp 3973 84
= 3960 1
imp 3975 84
imp 3974 3976
spec 120 470 610
spec 3977 471 3978
s 470
+ 3980 5
= 3981 471
spec 3965 5 610
+ 3961 17
= 3984 1
= 1 3963
= 3963 1
= 3963 660
refl 471
law 3989
subst 3988 389 1523 2631 3990
subst 3987 2481 1523 2483 3991
subst 3986 471 1523 3992 3990
= 3984 42
= 3961 1
= 3961 168
= 3960 634
refl 470
law 3998
subst 3997 391 0 2646 3999
subst 3975 129 51 633 4000
refl 3980
law 4002
subst 3996 470 51 4001 4003
subst 3995 1511 131 1633 4004
refl 3981
law 4006
subst 3994 3980 131 4005 4007
subst 3985 2438 1523 2439 4008
subst 3985 1523 471 3993 4009
mp 3982 3983 4010
intro 4011
mp 3967 3979 4012
mp 472 4013 610
intro 4014
dne 4015
intro 4016
mp 479 610 4017
mp 476 610 3932
intro 4019
dne 4020
mp 461 2498 4021
intro 4022
mp 473 610 3940
intro 4024
dne 4025
mp 457 2457 4026
intro 4027
mp 474 4028 610
intro 4029
dne 4030
intro 4031
mp 475 610 4032
mp 477 4023 4033
intro 4034
mp 478 4035 610
intro 4036
dne 4037
intro 4038
mp 480 4018 4039
intro 4040
mp 483 610 4041
= 485 484
+ 2694 0
s 4044
+ 4045 1
+ 2698 51
= 4046 4047
imp 4048 84
all 4049
imp 4050 84
+ 2704 0
s 4052
+ 4053 1
= 4054 5
imp 4055 84
all 4056
imp 4057 84
= 4044 1
imp 4059 84
imp 4058 4060
spec 120 485 610
spec 4061 484 4062
s 485
+ 4064 1516
= 4065 484
spec 4049 1516 610
+ 4045 2409
= 4068 1
= 1 4047
= 4047 1
= 4047 634
refl 484
law 4073
subst 4072 407 1523 2741 4074
subst 4071 1524 2412 2428 4075
subst 4070 484 2412 4076 4074
= 4068 2448
= 4045 168
= 4044 660
refl 485
law 4081
subst 4080 405 0 2757 4082
subst 4059 128 0 638 4083
refl 4064
law 4085
subst 4079 485 0 4084 4086
refl 4065
law 4088
subst 4078 4064 51 4087 4089
subst 4069 1616 2412 2447 4090
subst 4069 2412 484 4077 4091
mp 4066 4067 4092
intro 4093
mp 4051 4063 4094
subst 4070 484 485 610 4074
mp 4043 4095 4096
intro 4097
mp 486 4098 610
intro 4099
dne 4100
intro 4101
mp 493 610 4102
mp 490 610 3932
intro 4104
dne 4105
mp 461 2498 4106
intro 4107
mp 487 610 3940
intro 4109
dne 4110
mp 457 2457 4111
intro 4112
mp 488 4113 610
intro 4114
dne 4115
intro 4116
mp 489 610 4117
mp 491 4108 4118
intro 4119
mp 492 4120 610
intro 4121
dne 4122
intro 4123
mp 494 4103 4124
intro 4125
mp 497 610 4126
+ 2804 51
s 4128
+ 4129 1
+ 2809 0
= 4130 4131
imp 4132 84
all 4133
imp 4134 84
+ 2815 51
s 4136
+ 4137 1
= 4138 5
imp 4139 84
all 4140
imp 4141 84
= 4128 1
imp 4143 84
imp 4142 4144
spec 120 498 610
spec 4145 499 4146
s 498
+ 4148 3730
= 4149 499
spec 4133 3730 610
+ 4129 3736
= 4152 1
= 1 4131
= 4131 1
= 4131 660
refl 499
law 4157
subst 4156 422 2852 3224 4158
subst 4155 3037 2852 3039 4159
subst 4154 499 2852 4160 4158
= 4152 3810
= 4129 1
= 4129 168
= 4128 634
refl 498
law 4166
subst 4165 424 0 3656 4167
subst 4143 129 51 633 4168
refl 4148
law 4170
subst 4164 498 51 4169 4171
subst 4163 1511 131 1633 4172
refl 4149
law 4174
subst 4162 4148 131 4173 4175
subst 4153 3765 3763 3809 4176
subst 4153 3763 2852 3764 4177
subst 4153 2852 499 4161 4178
mp 4150 4151 4179
intro 4180
mp 4135 4147 4181
mp 500 4182 610
intro 4183
dne 4184
intro 4185
mp 507 610 4186
mp 504 610 3932
intro 4188
dne 4189
mp 461 2498 4190
intro 4191
mp 501 610 3940
intro 4193
dne 4194
mp 457 2457 4195
intro 4196
mp 502 4197 610
intro 4198
dne 4199
intro 4200
mp 503 610 4201
mp 505 4192 4202
intro 4203
mp 506 4204 610
intro 4205
dne 4206
intro 4207
mp 508 4187 4208
intro 4209
mp 511 610 4210
= 513 512
+ 3704 0
s 4213
+ 4214 1
+ 3708 51
= 4215 4216
imp 4217 84
all 4218
imp 4219 84
+ 3714 0
s 4221
+ 4222 1
= 4223 5
imp 4224 84
all 4225
imp 4226 84
= 4213 1
imp 4228 84
imp 4227 4229
spec 120 513 610
spec 4230 512 4231
s 513
+ 4233 2835
= 4234 512
spec 4218 2835 610
+ 4214 2842
= 4237 1
= 1 4216
= 4216 1
= 4216 634
refl 512
law 4242
subst 4241 440 2852 3757 4243
subst 4240 2856 2853 3034 4244
subst 4239 512 2853 4245 4243
= 4237 3646
= 4214 168
= 4213 660
refl 513
law 4250
subst 4249 438 0 3821 4251
subst 4228 128 0 638 4252
refl 4233
law 4254
subst 4248 513 0 4253 4255
refl 4234
law 4257
subst 4247 4233 51 4256 4258
subst 4238 3230 2853 3645 4259
subst 4238 2853 512 4246 4260
mp 4235 4236 4261
intro 4262
mp 4220 4232 4263
subst 4239 512 513 610 4243
mp 4212 4264 4265
intro 4266
mp 514 4267 610
intro 4268
dne 4269
intro 4270
mp 521 610 4271
mp 518 610 3932
intro 4273
dne 4274
mp 461 2498 4275
intro 4276
mp 515 610 3940
intro 4278
dne 4279
mp 457 2457 4280
intro 4281
mp 516 4282 610
intro 4283
dne 4284
intro 4285
mp 517 610 4286
mp 519 4277 4287
intro 4288
mp 520 4289 610
intro 4290
dne 4291
intro 4292
mp 522 4272 4293
intro 4294
mp 525 4211 4295
intro 4296
mp 528 4127 4297
intro 4298
mp 531 4042 4299
intro 4300
mp 534 3959 4301
intro 4302
mp 537 3867 4303
intro 4304
mp 540 3703 4305
intro 4306
mp 543 2802 4307
intro 4308
mp 546 2693 4309
intro 4310
mp 549 2523 4311
intro 4312
mp 552 2242 4313
intro 4314
mp 555 2154 4315
intro 4316
mp 558 2065 4317
intro 4318
mp 561 1990 4319
intro 4320
mp 564 1965 4321
intro 4322
mp 567 1884 4323
intro 4324
mp 570 1731 4325
intro 4326
mp 573 1484 4327
intro 4328
mp 576 1424 4329
intro 4330
mp 579 1329 4331
intro 4332
mp 582 1205 4333
intro 4334
mp 585 1104 4335
intro 4336
mp 588 932 4337
intro 4338
mp 591 841 4339
intro 4340
mp 594 755 4341
intro 4342
gen 4343
gen 4344
intro 4345
= 113 17
imp 4347 84
all 4348
imp 4349 84
spec 110 5 610
= 8 17
imp 4352 84
all 4353
imp 4354 84
+ 2255 1
= 4356 17
imp 4357 84
all 4358
imp 4359 84
= 4356 5
imp 4361 84
all 4362
imp 4363 84
imp 87 4364
imp 4360 4365
v n4
s 4367
+ 4368 1
= 4369 17
imp 4370 84
all 4371
imp 4372 84
= 4369 5
imp 4374 84
all 4375
imp 4376 84
imp 87 4377
imp 4373 4378
all 4379
spec 104 6 610
spec 4380 1 4381
spec 4366 5 4382
mp 117 4383 610
= 1 5
spec 89 1 610
spec 88 5 4386
= 1 17
refl 5
law 4389
subst 4388 5 1 610 4390
mp 4385 4387 4391
mp 4355 4384 4392
mp 4350 4351 4393
intro 4394
intro 4395
gen 4396
gen 4397
mp 121 4346 4398
intro 4399
= 168 0
nz 1
law 4402
+ 5 168
= 4404 1021
+ 1 6
= 4406 660
= 6 0
imp 4407 4408
+ 1 112
= 4410 13
= 112 5
imp 4411 4412
all 4413
spec 46 168 610
spec 4414 0 4415
spec 4409 5 4416
+ 17 6
= 4418 1
+ 112 5
= 4420 1
= 1 2327
refl 1021
law 4423
subst 4422 1021 5 2331 4424
subst 4421 5 1021 4425 610
+ 51 13
= 1 4420
+ 2289 5
= 4429 1
+ 51 18
= 4431 971
refl 991
law 4433
subst 4432 8 13 3324 4434
spec 2303 1 2304
subst 4430 991 4427 4435 4436
= 4420 13
refl 7
law 4439
subst 4438 6 978 2341 4440
subst 4421 990 4427 4437 4441
subst 4428 7 4427 4442 4440
+ 17 978
= 4444 1
spec 2937 1 2943
subst 4445 991 4427 4435 4446
= 4418 25
refl 4404
law 4449
subst 4448 168 971 1035 4450
subst 4419 2894 4427 4447 4451
subst 4419 4427 7 4443 4452
subst 4419 7 1021 4426 4453
mp 4405 4417 4454
mp 4401 4403 4455
mp 84 610 4456
intro 4457
gen 4458
mp 108 610 4459
intro 4460
dne 4461
intro 4462
gen 4463
mp 111 4400 4464
intro 4465
+ 4367 1
= 4467 17
imp 4468 84
all 4469
imp 4470 84
v n5
+ 4472 1
= 4473 91
imp 4474 84
all 4475
imp 4476 84
+ 4367 8
= 4478 17
spec 4475 8 610
+ 4472 18
= 4481 1
= 1 91
+ 4367 5
= 1 4484
refl 92
law 4486
subst 4485 92 17 610 4487
refl 17
law 4489
subst 4483 17 92 4488 4490
= 4481 13
= 1 4367
+ 4472 17
= 1 4494
refl 4484
law 4496
subst 4495 4484 91 610 4497
refl 91
law 4499
subst 4493 91 4484 4498 4500
+ 5 4367
+ 1 4502
+ 4484 1
+ 4494 5
= 1 4505
= 4505 1
+ 4502 1
+ 17 4472
+ 4509 5
= 4510 1
+ 1 4367
+ 5 4512
spec 32 4367 3308
+ 5 4467
+ 4472 5
+ 17 4516
= 4517 25
+ 1 4472
= 4473 4519
spec 15 4367 610
spec 4520 1 4521
refl 4515
law 4523
subst 4518 4467 4512 4522 4524
+ 4509 1
+ 17 4473
= 4526 4527
spec 2957 4367 2958
spec 4528 1 4529
subst 4511 4515 4513 4525 4530
subst 4511 4513 4503 4514 4531
= 4505 13
spec 4520 5 4521
refl 4504
law 4535
subst 4533 4484 4502 4534 4536
subst 4507 4508 4503 4532 4537
subst 4506 4504 4503 4538 4536
+ 4367 13
+ 4472 3299
= 4541 1
+ 1 4484
+ 5 4494
= 4544 8
refl 4543
law 4546
subst 4545 4484 4502 4534 4547
+ 4472 8
+ 5 4473
= 4549 4550
v n6
+ 4552 8
+ 4552 1
+ 5 4554
= 4553 4555
all 4556
spec 34 4367 610
spec 4557 1 4558
spec 4551 5 4559
subst 4542 4543 4503 4548 4560
= 4481 4473
refl 4478
law 4563
subst 4562 8 13 3324 4564
subst 4482 4540 4503 4561 4565
subst 4482 4503 4504 4539 4566
subst 4492 4484 91 4501 4567
subst 4482 92 17 4491 4568
mp 4479 4480 4569
intro 4570
mp 4477 610 4571
intro 4572
gen 4573
mp 95 610 4574
intro 4575
dne 4576
mp 4471 610 4577
intro 4578
gen 4579
mp 95 610 4580
intro 4581
dne 4582
intro 4583
intro 4584
gen 4585
gen 4586
gen 4587
mp 105 4466 4588
intro 4589
= 1021 1
spec 85 0 610
= 2327 1
subst 4593 5 1 610 2331
mp 4591 4592 4594
intro 4595
intro 4596
gen 4597
gen 4598
mp 90 4590 4599
intro 4600
+ 91 17
* 4602 5
= 4603 1
* 1 18
* 5 4602
= 4606 1
+ 3144 64
* 5 91
+ 4609 2857
= 4610 1
+ 70 64
+ 3161 2857
+ 3161 1
= 4613 4614
spec 66 1 610
spec 65 5 4616
refl 4612
law 4618
subst 4615 64 59 4617 4619
+ 1 2857
= 4610 4621
spec 65 17 4616
refl 4608
law 4624
subst 4622 3144 70 4623 4625
subst 4611 4612 77 4620 4626
* 5 92
+ 4609 59
= 4628 4629
spec 74 1 610
spec 73 17 4631
spec 4630 5 4632
subst 4607 4608 77 4627 4633
* 4602 1
* 1 4602
= 4635 4636
spec 66 18 610
spec 4637 1 4638
subst 4604 4605 77 4634 4639
gen 4640
gen 4641
gen 4642
mp 81 4601 4643
intro 4644
* 17 4404
* 17 168
+ 69 4647
= 4646 4648
imp 72 4649
all 4650
* 5 660
* 5 0
+ 59 4653
= 4652 4654
ind 72
* 17 1021
= 4657 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4661 4662
* 17 0
= 1 4664
mul0 5
law 4666
refl 4653
law 4668
subst 4665 4653 0 4667 4669
refl 4660
law 4671
subst 4663 0 4653 4670 4672
= 1 4661
add0 59
law 4675
subst 4674 4660 59 4676 4672
subst 4659 4660 4654 4673 4677
= 4657 70
refl 4652
law 4680
subst 4679 660 1 1025 4681
subst 4658 59 4654 4678 4682
mp 4655 4656 4683
* 91 4418
= 4685 1
* 17 9
s 18
* 91 4688
= 4689 1
+ 68 17
* 91 18
+ 4692 91
= 4693 1
+ 71 17
* 91 17
+ 4696 3161
+ 4697 91
= 4698 1
+ 70 17
+ 69 4700
+ 3161 91
+ 4696 4702
+ 4696 1
= 4703 4704
* 91 6
= 1 4706
mulS 17 1
law 4708
refl 4647
law 4710
subst 4707 4647 4700 4709 4711
refl 4701
law 4713
subst 4705 4700 4647 4712 4714
+ 4697 1
+ 4696 4614
= 4716 4717
* 4367 91
+ 4719 5
+ 4720 1
+ 4719 8
= 4721 4722
all 4723
spec 23 69 610
spec 4724 70 4725
spec 4718 17 4726
subst 4699 4701 4648 4715 4727
+ 1 91
= 4693 4729
refl 4691
law 4731
subst 4730 68 71 610 4732
subst 4694 4695 4648 4728 4733
mulS 17 8
law 4735
subst 4690 4691 4648 4734 4736
= 4685 3162
addS 5 1
law 4739
refl 4646
law 4741
subst 4738 4404 9 4740 4742
subst 4686 4687 4648 4737 4743
intro 4744
gen 4745
mp 4651 4684 4746
gen 4747
gen 4748
mp 75 4645 4749
intro 4750
* 5 168
* 168 5
= 4752 4753
imp 65 4754
all 4755
= 2286 48
ind 65
= 4653 1
* 0 5
= 1 4760
spec 49 1 610
refl 48
law 4763
subst 4761 48 0 4762 4764
mul0 1
law 4766
subst 4759 0 48 4765 4767
mp 4757 4758 4768
* 17 6
= 4770 1
+ 59 5
+ 69 17
= 4773 1
* 6 17
= 1 4775
spec 62 1 610
spec 61 5 4777
refl 4753
law 4779
subst 4776 4753 3120 4778 4780
= 4773 42
refl 4772
law 4783
subst 4782 59 64 610 4784
subst 4774 3120 4753 4781 4785
mulS 5 1
law 4787
subst 4771 4772 4753 4786 4788
intro 4789
gen 4790
mp 4756 4769 4791
gen 4792
mp 67 4751 4793
intro 4794
* 6 168
+ 4752 168
= 4796 4797
imp 61 4798
all 4799
* 168 0
+ 2286 0
= 4801 4802
ind 61
* 6 0
= 4805 1
= 0 1
+ 4653 0
= 1 4808
add0 2286
law 4810
refl 4802
law 4812
subst 4809 4802 2286 4811 4813
= 1 4653
refl 2286
law 4816
subst 4815 2286 0 4767 4817
subst 4807 2286 4802 4814 4818
mul0 168
law 4820
subst 4806 0 4802 4819 4821
mp 4803 4804 4822
* 112 6
= 4824 1
+ 58 6
* 112 5
+ 4827 112
= 4828 1
+ 60 6
+ 69 5
+ 4831 112
= 4832 1
+ 60 5
s 4834
+ 4831 17
s 4836
= 4837 1
+ 4772 1
s 4839
+ 4773 5
s 4841
= 4842 1
+ 4772 168
+ 4773 6
= 4845 4406
= 1 4770
refl 4752
law 4848
subst 4847 4752 4772 4788 4849
refl 4844
law 4851
subst 4846 4772 4752 4850 4852
= 1 4845
addS 4772 1
law 4855
subst 4854 4844 4840 4856 4852
subst 4843 4844 4797 4853 4857
= 4837 168
+ 4831 1
+ 4662 5
= 4860 4861
+ 4696 5
+ 4863 1
+ 4704 5
= 4864 4865
all 4866
spec 29 59 610
spec 4867 1 4868
spec 4862 5 4869
refl 4835
law 4871
subst 4859 4834 4839 4870 4872
subst 4838 4840 4797 4858 4873
addS 60 5
law 4875
subst 4833 4835 4797 4874 4876
= 4828 4410
refl 4826
law 4879
subst 4878 58 60 610 4880
subst 4829 4830 4797 4877 4881
mulS 6 1
law 4883
subst 4825 4826 4797 4882 4884
intro 4885
gen 4886
mp 4800 4823 4887
gen 4888
mp 63 4795 4889
intro 4890
* 51 168
= 4892 168
imp 56 4893
all 4894
= 211 0
ind 56
mp 4896 4897 1232
* 51 6
= 4899 1
+ 55 51
+ 1564 51
= 4902 1
+ 55 0
s 4904
+ 1564 0
s 4906
= 4907 1
s 55
s 1564
= 4910 168
refl 4909
law 4912
subst 4911 55 1 610 4913
= 4907 168
add0 55
law 4916
refl 4905
law 4918
subst 4915 4904 55 4917 4919
subst 4908 4909 168 4914 4920
addS 55 0
law 4922
subst 4903 4905 168 4921 4923
mulS 51 1
law 4925
subst 4900 4901 168 4924 4926
intro 4927
gen 4928
mp 4895 4898 4929
mp 57 4891 4930
intro 4931
= 2578 1
+ 2286 1
+ 4653 5
= 4935 1
spec 3 1 610
= 4935 13
refl 4934
law 4939
subst 4938 2286 0 4767 4940
subst 4936 2 1 4937 4941
mulS 1 0
law 4943
subst 4933 4934 1 4942 4944
gen 4945
mp 54 4932 4946
intro 4947
* 0 168
= 4949 0
imp 49 4950
all 4951
= 123 0
ind 49
mp 4953 4954 642
* 0 6
= 4956 1
+ 48 0
+ 4760 0
= 4959 1
add0 48
law 4961
subst 4960 48 0 610 4962
mulS 0 1
law 4964
subst 4957 4958 0 4963 4965
intro 4966
gen 4967
mp 4952 4955 4968
mp 50 4948 4969
intro 4970
= 92 25
= 91 17
imp 4972 4973
= 4467 8
= 4367 5
imp 4975 4976
all 4977
spec 40 17 610
spec 4978 5 4979
spec 4974 1 4980
= 2954 1
+ 5 91
= 4983 1
spec 14 5 985
subst 4984 13 8 4985 610
= 92 4729
spec 15 17 610
spec 4987 1 4988
subst 4982 42 8 4986 4989
mp 36 4981 4990
intro 4991
gen 4992
gen 4993
gen 4994
mp 47 4971 4995
intro 4996
+ 17 168
= 4998 4404
imp 4999 37
imp 38 5000
all 5001
= 1021 660
imp 5003 82
ind 38
= 17 1
subst 4593 660 1 1025 610
subst 5006 1021 1 5007 4425
intro 5008
mp 5004 5005 5009
s 25
= 5011 9
inj 25 8
law 5013
s 2954
= 5015 1
+ 91 6
= 5017 1
subst 5018 4404 9 4740 610
= 1 5017
addS 17 1
law 5021
refl 4998
law 5023
subst 5020 4998 5011 5022 5024
subst 5016 4998 9 5019 5025
mp 5012 5014 5026
mp 36 610 5027
intro 5028
intro 5029
gen 5030
mp 5002 5010 5031
gen 5032
gen 5033
mp 41 4997 5034
intro 5035
+ 91 18
= 5037 1
+ 4602 5
= 5039 1
+ 3299 1
+ 17 91
+ 5042 1
+ 17 92
= 5043 5044
spec 2957 17 2958
spec 5045 1 5046
= 5039 13
spec 4987 5 4988
refl 19
law 5050
subst 5048 18 3299 5049 5051
subst 5040 5041 31 5047 5052
= 1 5039
+ 4602 1
+ 91 25
= 5055 5056
= 4504 4478
all 5058
spec 23 17 610
spec 5059 5 5060
spec 5057 1 5061
subst 5054 19 20 5062 5051
subst 5038 19 31 5053 5063
gen 5064
gen 5065
gen 5066
mp 35 5036 5067
intro 5068
+ 17 13
+ 2954 17
= 1 5071
spec 5059 1 5060
spec 2956 5 5073
refl 26
law 5075
subst 5072 26 5070 5074 5076
= 5037 92
refl 20
law 5079
subst 5078 8 13 3324 5080
subst 5038 5070 26 5077 5081
subst 5040 20 26 5082 5062
gen 5083
gen 5084
gen 5085
mp 30 5069 5086
intro 5087
+ 18 168
+ 17 4404
= 5089 5090
imp 21 5091
all 5092
+ 8 0
+ 5 660
= 5094 5095
ind 21
+ 18 0
= 5098 1
= 18 25
= 1 1021
refl 660
law 5102
subst 5101 660 1 1025 5103
refl 8
law 5105
subst 5100 1 660 5104 5106
add0 8
law 5108
subst 5099 8 5095 5107 5109
mp 5096 5097 5110
+ 4602 6
= 5112 1
s 19
s 5039
= 5115 1
s 20
s 5037
= 5118 1
+ 17 9
+ 91 4688
= 5121 92
= 1 4418
subst 5123 4404 9 4740 4450
refl 5120
law 5125
subst 5122 9 4404 5124 5126
= 1 5121
addS 17 8
law 5129
subst 5128 5120 5117 5130 5126
subst 5119 5120 5090 5127 5131
= 5115 168
refl 5114
law 5134
subst 5133 19 20 610 5135
subst 5116 5117 5090 5132 5136
addS 18 1
law 5138
subst 5113 5114 5090 5137 5139
intro 5140
gen 5141
mp 5093 5111 5142
gen 5143
gen 5144
mp 24 5088 5145
intro 5146
+ 168 5
= 4404 5148
imp 14 5149
all 5150
= 660 2
ind 14
+ 0 5
= 1 5154
refl 2
law 5156
subst 5155 2 1 4937 5157
subst 4591 1 2 5158 1025
mp 5152 5153 5159
= 4688 1
s 13
+ 6 17
= 1 5163
spec 11 1 610
spec 10 5 5165
refl 5148
law 5167
subst 5164 5148 5162 5166 5168
= 4688 168
refl 9
law 5171
subst 5170 8 13 610 5172
subst 5161 5162 5148 5169 5173
subst 4419 9 5148 5174 4740
intro 5175
gen 5176
mp 5151 5160 5177
gen 5178
mp 16 5147 5179
intro 5180
+ 6 168
s 4404
= 5182 5183
imp 10 5184
all 5185
+ 168 0
= 5187 1020
ind 10
+ 6 0
= 5190 1
= 6 168
refl 168
law 5193
subst 5192 1 660 5104 5194
add0 168
law 5196
subst 5191 168 1020 5195 5197
mp 5188 5189 5198
+ 112 6
= 5200 1
s 7
s 4420
= 5203 1
s 9
s 4688
= 5206 168
refl 5205
law 5208
subst 5207 9 4404 5124 5209
= 5203 168
refl 5202
law 5212
subst 5211 7 9 610 5213
subst 5204 5205 5183 5210 5214
addS 6 1
law 5216
subst 5201 5202 5183 5215 5217
intro 5218
gen 5219
mp 5186 5199 5220
gen 5221
mp 12 5181 5222
intro 5223
+ 0 168
= 5225 168
imp 3 5226
all 5227
= 128 0
ind 3
mp 5229 5230 638
+ 0 6
= 5232 1
s 2
s 5154
= 5235 168
refl 5234
law 5237
subst 5236 2 1 610 5238
addS 0 1
law 5240
subst 5233 5234 168 5239 5241
intro 5242
gen 5243
mp 5228 5231 5244
mp 4 5224 5245"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0))) → False)) → False) → (((((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → False)) → False) → (((((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False)) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0))) → False)) → False) → ((((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0))) → False)) → False) → ((((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False)) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → False)) → False) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → ((((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False)) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0))))) → ((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)))) ∧ (((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)))) ∧ (((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))))) → ((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)))) ∧ (((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))))) → ((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)))) ∧ ((((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)))) ∧ ((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)))) ∧ ((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))))) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)))) ∧ ((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)))) ∧ ((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))))) → (((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)))) ∧ (((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)))) ∧ (((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)))) ∧ (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)))) ∧ (((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)))) ∧ ((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)))) ∧ ((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))))) → (((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)))) ∧ ((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))))) → (((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)))) ∧ (((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)))) ∧ (((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)))) ∧ (((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)))) ∧ (((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))))) → ((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))))) → ((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)))))))))))))))))))))))))))))) :=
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
