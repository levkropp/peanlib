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
v n0
+ 3 4
= 5 3
bot
imp 6 7
all 8
imp 9 7
+ 0 0
+ 11 4
= 12 11
imp 13 7
all 14
imp 15 7
imp 16 7
imp 16 17
imp 18 7
imp 19 7
imp 20 19
imp 10 21
imp 21 10
imp 23 7
imp 22 24
imp 25 7
s 0
* 0 27
+ 28 1
+ 0 29
+ 30 4
= 31 30
imp 32 7
all 33
imp 34 7
+ 0 27
= 12 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 16 41
imp 42 7
imp 43 7
+ 27 0
+ 45 4
= 46 11
imp 47 7
all 48
imp 49 7
imp 50 7
imp 16 51
imp 52 7
imp 44 53
imp 35 54
imp 54 35
imp 56 7
imp 55 57
imp 58 7
+ 1 28
+ 0 60
+ 61 4
= 62 61
imp 63 7
all 64
imp 65 7
+ 36 4
= 67 11
imp 68 7
all 69
imp 70 7
imp 71 7
imp 16 72
imp 73 7
imp 74 7
= 12 45
imp 76 7
all 77
imp 78 7
imp 79 7
imp 16 80
imp 81 7
imp 75 82
imp 66 83
imp 83 66
imp 85 7
imp 84 86
imp 87 7
v n1
s 89
s 90
* 0 91
+ 92 1
+ 0 93
+ 94 4
= 95 94
imp 96 7
all 97
imp 98 7
+ 0 91
= 12 100
imp 101 7
all 102
imp 103 7
imp 104 7
imp 16 105
imp 106 7
imp 107 7
+ 91 0
+ 109 4
= 110 11
imp 111 7
all 112
imp 113 7
imp 114 7
imp 16 115
imp 116 7
imp 108 117
imp 99 118
imp 118 99
imp 120 7
imp 119 121
imp 122 7
+ 1 92
+ 0 124
+ 125 4
= 126 125
imp 127 7
all 128
imp 129 7
+ 100 4
= 131 11
imp 132 7
all 133
imp 134 7
imp 135 7
imp 16 136
imp 137 7
imp 138 7
= 12 109
imp 140 7
all 141
imp 142 7
imp 143 7
imp 16 144
imp 145 7
imp 139 146
imp 130 147
imp 147 130
imp 149 7
imp 148 150
imp 151 7
* 27 0
+ 1 153
+ 0 154
+ 155 4
+ 153 1
+ 0 157
= 156 158
imp 159 7
all 160
imp 161 7
imp 40 17
imp 163 7
imp 164 7
imp 50 17
imp 166 7
imp 165 167
imp 162 168
imp 168 162
imp 170 7
imp 169 171
imp 172 7
+ 28 153
+ 0 174
+ 175 4
* 27 27
+ 177 1
+ 0 178
= 176 179
imp 180 7
all 181
imp 182 7
imp 40 41
imp 184 7
imp 185 7
imp 50 51
imp 187 7
imp 186 188
imp 183 189
imp 189 183
imp 191 7
imp 190 192
imp 193 7
+ 1 177
+ 0 195
+ 196 4
+ 153 28
+ 0 198
= 197 199
imp 200 7
all 201
imp 202 7
imp 40 72
imp 204 7
imp 205 7
imp 50 80
imp 207 7
imp 206 208
imp 203 209
imp 209 203
imp 211 7
imp 210 212
imp 213 7
+ 92 153
+ 0 215
+ 216 4
* 27 91
+ 218 1
+ 0 219
= 217 220
imp 221 7
all 222
imp 223 7
imp 40 105
imp 225 7
imp 226 7
imp 50 115
imp 228 7
imp 227 229
imp 224 230
imp 230 224
imp 232 7
imp 231 233
imp 234 7
+ 1 218
+ 0 236
+ 237 4
+ 153 92
+ 0 239
= 238 240
imp 241 7
all 242
imp 243 7
imp 40 136
imp 245 7
imp 246 7
imp 50 144
imp 248 7
imp 247 249
imp 244 250
imp 250 244
imp 252 7
imp 251 253
imp 254 7
+ 158 4
= 256 155
imp 257 7
all 258
imp 259 7
imp 71 17
imp 261 7
imp 262 7
imp 79 17
imp 264 7
imp 263 265
imp 260 266
imp 266 260
imp 268 7
imp 267 269
imp 270 7
+ 179 4
= 272 175
imp 273 7
all 274
imp 275 7
imp 71 41
imp 277 7
imp 278 7
imp 79 51
imp 280 7
imp 279 281
imp 276 282
imp 282 276
imp 284 7
imp 283 285
imp 286 7
+ 199 4
= 288 196
imp 289 7
all 290
imp 291 7
imp 71 72
imp 293 7
imp 294 7
imp 79 80
imp 296 7
imp 295 297
imp 292 298
imp 298 292
imp 300 7
imp 299 301
imp 302 7
+ 220 4
= 304 216
imp 305 7
all 306
imp 307 7
imp 71 105
imp 309 7
imp 310 7
imp 79 115
imp 312 7
imp 311 313
imp 308 314
imp 314 308
imp 316 7
imp 315 317
imp 318 7
+ 240 4
= 320 237
imp 321 7
all 322
imp 323 7
imp 71 136
imp 325 7
imp 326 7
imp 79 144
imp 328 7
imp 327 329
imp 324 330
imp 330 324
imp 332 7
imp 331 333
imp 334 7
v n2
s 336
s 337
* 338 0
+ 1 339
+ 0 340
+ 341 4
+ 339 1
+ 0 343
= 342 344
imp 345 7
all 346
imp 347 7
+ 0 338
= 12 349
imp 350 7
all 351
imp 352 7
imp 353 17
imp 354 7
imp 355 7
+ 338 0
+ 357 4
= 358 11
imp 359 7
all 360
imp 361 7
imp 362 17
imp 363 7
imp 356 364
imp 348 365
imp 365 348
imp 367 7
imp 366 368
imp 369 7
+ 28 339
+ 0 371
+ 372 4
* 338 27
+ 374 1
+ 0 375
= 373 376
imp 377 7
all 378
imp 379 7
imp 353 41
imp 381 7
imp 382 7
imp 362 51
imp 384 7
imp 383 385
imp 380 386
imp 386 380
imp 388 7
imp 387 389
imp 390 7
+ 1 374
+ 0 392
+ 393 4
+ 339 28
+ 0 395
= 394 396
imp 397 7
all 398
imp 399 7
imp 353 72
imp 401 7
imp 402 7
imp 362 80
imp 404 7
imp 403 405
imp 400 406
imp 406 400
imp 408 7
imp 407 409
imp 410 7
+ 92 339
+ 0 412
+ 413 4
* 338 91
+ 415 1
+ 0 416
= 414 417
imp 418 7
all 419
imp 420 7
imp 353 105
imp 422 7
imp 423 7
imp 362 115
imp 425 7
imp 424 426
imp 421 427
imp 427 421
imp 429 7
imp 428 430
imp 431 7
+ 1 415
+ 0 433
+ 434 4
+ 339 92
+ 0 436
= 435 437
imp 438 7
all 439
imp 440 7
imp 353 136
imp 442 7
imp 443 7
imp 362 144
imp 445 7
imp 444 446
imp 441 447
imp 447 441
imp 449 7
imp 448 450
imp 451 7
+ 344 4
= 453 341
imp 454 7
all 455
imp 456 7
+ 349 4
= 458 11
imp 459 7
all 460
imp 461 7
imp 462 17
imp 463 7
imp 464 7
= 12 357
imp 466 7
all 467
imp 468 7
imp 469 17
imp 470 7
imp 465 471
imp 457 472
imp 472 457
imp 474 7
imp 473 475
imp 476 7
+ 376 4
= 478 372
imp 479 7
all 480
imp 481 7
imp 462 41
imp 483 7
imp 484 7
imp 469 51
imp 486 7
imp 485 487
imp 482 488
imp 488 482
imp 490 7
imp 489 491
imp 492 7
+ 396 4
= 494 393
imp 495 7
all 496
imp 497 7
imp 462 72
imp 499 7
imp 500 7
imp 469 80
imp 502 7
imp 501 503
imp 498 504
imp 504 498
imp 506 7
imp 505 507
imp 508 7
+ 417 4
= 510 413
imp 511 7
all 512
imp 513 7
imp 462 105
imp 515 7
imp 516 7
imp 469 115
imp 518 7
imp 517 519
imp 514 520
imp 520 514
imp 522 7
imp 521 523
imp 524 7
+ 437 4
= 526 434
imp 527 7
all 528
imp 529 7
imp 462 136
imp 531 7
imp 532 7
imp 469 144
imp 534 7
imp 533 535
imp 530 536
imp 536 530
imp 538 7
imp 537 539
imp 540 7
imp 541 7
imp 525 542
imp 543 7
imp 544 7
imp 509 545
imp 546 7
imp 547 7
imp 493 548
imp 549 7
imp 550 7
imp 477 551
imp 552 7
imp 553 7
imp 452 554
imp 555 7
imp 556 7
imp 432 557
imp 558 7
imp 559 7
imp 411 560
imp 561 7
imp 562 7
imp 391 563
imp 564 7
imp 565 7
imp 370 566
imp 567 7
imp 568 7
imp 335 569
imp 570 7
imp 571 7
imp 319 572
imp 573 7
imp 574 7
imp 303 575
imp 576 7
imp 577 7
imp 287 578
imp 579 7
imp 580 7
imp 271 581
imp 582 7
imp 583 7
imp 255 584
imp 585 7
imp 586 7
imp 235 587
imp 588 7
imp 589 7
imp 214 590
imp 591 7
imp 592 7
imp 194 593
imp 594 7
imp 595 7
imp 173 596
imp 597 7
imp 598 7
imp 152 599
imp 600 7
imp 601 7
imp 123 602
imp 603 7
imp 604 7
imp 88 605
imp 606 7
imp 607 7
imp 59 608
imp 609 7
imp 610 7
imp 26 611
imp 612 7
all 613
all 614"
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
+ 151 1
= 152 151
imp 153 83
all 154
imp 155 83
+ 0 0
+ 157 1
= 158 157
imp 159 83
all 160
imp 161 83
+ 0 51
= 158 163
imp 164 83
all 165
imp 166 83
imp 167 83
imp 162 168
imp 169 83
imp 170 83
+ 51 0
+ 172 1
= 173 157
imp 174 83
all 175
imp 176 83
imp 177 83
imp 162 178
imp 179 83
imp 171 180
imp 156 181
imp 181 156
imp 183 83
imp 182 184
imp 185 83
+ 149 148
+ 0 187
+ 188 1
= 189 188
imp 190 83
all 191
imp 192 83
+ 163 1
= 194 157
imp 195 83
all 196
imp 197 83
imp 198 83
imp 162 199
imp 200 83
imp 201 83
= 158 172
imp 203 83
all 204
imp 205 83
imp 206 83
imp 162 207
imp 208 83
imp 202 209
imp 193 210
imp 210 193
imp 212 83
imp 211 213
imp 214 83
s 6
* 0 216
+ 217 149
+ 0 218
+ 219 1
= 220 219
imp 221 83
all 222
imp 223 83
+ 0 216
= 158 225
imp 226 83
all 227
imp 228 83
imp 229 83
imp 162 230
imp 231 83
imp 232 83
+ 216 0
+ 234 1
= 235 157
imp 236 83
all 237
imp 238 83
imp 239 83
imp 162 240
imp 241 83
imp 233 242
imp 224 243
imp 243 224
imp 245 83
imp 244 246
imp 247 83
+ 149 217
+ 0 249
+ 250 1
= 251 250
imp 252 83
all 253
imp 254 83
+ 225 1
= 256 157
imp 257 83
all 258
imp 259 83
imp 260 83
imp 162 261
imp 262 83
imp 263 83
= 158 234
imp 265 83
all 266
imp 267 83
imp 268 83
imp 162 269
imp 270 83
imp 264 271
imp 255 272
imp 272 255
imp 274 83
imp 273 275
imp 276 83
* 51 0
+ 149 278
+ 0 279
+ 280 1
+ 278 149
+ 0 282
= 281 283
imp 284 83
all 285
imp 286 83
imp 162 83
imp 167 288
imp 289 83
imp 290 83
imp 177 288
imp 292 83
imp 291 293
imp 287 294
imp 294 287
imp 296 83
imp 295 297
imp 298 83
+ 148 278
+ 0 300
+ 301 1
* 51 51
+ 303 149
+ 0 304
= 302 305
imp 306 83
all 307
imp 308 83
imp 167 168
imp 310 83
imp 311 83
imp 177 178
imp 313 83
imp 312 314
imp 309 315
imp 315 309
imp 317 83
imp 316 318
imp 319 83
+ 149 303
+ 0 321
+ 322 1
+ 278 148
+ 0 324
= 323 325
imp 326 83
all 327
imp 328 83
imp 167 199
imp 330 83
imp 331 83
imp 177 207
imp 333 83
imp 332 334
imp 329 335
imp 335 329
imp 337 83
imp 336 338
imp 339 83
+ 217 278
+ 0 341
+ 342 1
* 51 216
+ 344 149
+ 0 345
= 343 346
imp 347 83
all 348
imp 349 83
imp 167 230
imp 351 83
imp 352 83
imp 177 240
imp 354 83
imp 353 355
imp 350 356
imp 356 350
imp 358 83
imp 357 359
imp 360 83
+ 149 344
+ 0 362
+ 363 1
+ 278 217
+ 0 365
= 364 366
imp 367 83
all 368
imp 369 83
imp 167 261
imp 371 83
imp 372 83
imp 177 269
imp 374 83
imp 373 375
imp 370 376
imp 376 370
imp 378 83
imp 377 379
imp 380 83
+ 283 1
= 382 280
imp 383 83
all 384
imp 385 83
imp 198 288
imp 387 83
imp 388 83
imp 206 288
imp 390 83
imp 389 391
imp 386 392
imp 392 386
imp 394 83
imp 393 395
imp 396 83
+ 305 1
= 398 301
imp 399 83
all 400
imp 401 83
imp 198 168
imp 403 83
imp 404 83
imp 206 178
imp 406 83
imp 405 407
imp 402 408
imp 408 402
imp 410 83
imp 409 411
imp 412 83
+ 325 1
= 414 322
imp 415 83
all 416
imp 417 83
imp 198 199
imp 419 83
imp 420 83
imp 206 207
imp 422 83
imp 421 423
imp 418 424
imp 424 418
imp 426 83
imp 425 427
imp 428 83
+ 346 1
= 430 342
imp 431 83
all 432
imp 433 83
imp 198 230
imp 435 83
imp 436 83
imp 206 240
imp 438 83
imp 437 439
imp 434 440
imp 440 434
imp 442 83
imp 441 443
imp 444 83
+ 366 1
= 446 363
imp 447 83
all 448
imp 449 83
imp 198 261
imp 451 83
imp 452 83
imp 206 269
imp 454 83
imp 453 455
imp 450 456
imp 456 450
imp 458 83
imp 457 459
imp 460 83
s 117
* 462 0
+ 149 463
+ 0 464
+ 465 1
+ 463 149
+ 0 467
= 466 468
imp 469 83
all 470
imp 471 83
+ 0 462
= 158 473
imp 474 83
all 475
imp 476 83
imp 477 288
imp 478 83
imp 479 83
+ 462 0
+ 481 1
= 482 157
imp 483 83
all 484
imp 485 83
imp 486 288
imp 487 83
imp 480 488
imp 472 489
imp 489 472
imp 491 83
imp 490 492
imp 493 83
+ 148 463
+ 0 495
+ 496 1
* 462 51
+ 498 149
+ 0 499
= 497 500
imp 501 83
all 502
imp 503 83
imp 477 168
imp 505 83
imp 506 83
imp 486 178
imp 508 83
imp 507 509
imp 504 510
imp 510 504
imp 512 83
imp 511 513
imp 514 83
+ 149 498
+ 0 516
+ 517 1
+ 463 148
+ 0 519
= 518 520
imp 521 83
all 522
imp 523 83
imp 477 199
imp 525 83
imp 526 83
imp 486 207
imp 528 83
imp 527 529
imp 524 530
imp 530 524
imp 532 83
imp 531 533
imp 534 83
+ 217 463
+ 0 536
+ 537 1
* 462 216
+ 539 149
+ 0 540
= 538 541
imp 542 83
all 543
imp 544 83
imp 477 230
imp 546 83
imp 547 83
imp 486 240
imp 549 83
imp 548 550
imp 545 551
imp 551 545
imp 553 83
imp 552 554
imp 555 83
+ 149 539
+ 0 557
+ 558 1
+ 463 217
+ 0 560
= 559 561
imp 562 83
all 563
imp 564 83
imp 477 261
imp 566 83
imp 567 83
imp 486 269
imp 569 83
imp 568 570
imp 565 571
imp 571 565
imp 573 83
imp 572 574
imp 575 83
+ 468 1
= 577 465
imp 578 83
all 579
imp 580 83
+ 473 1
= 582 157
imp 583 83
all 584
imp 585 83
imp 586 288
imp 587 83
imp 588 83
= 158 481
imp 590 83
all 591
imp 592 83
imp 593 288
imp 594 83
imp 589 595
imp 581 596
imp 596 581
imp 598 83
imp 597 599
imp 600 83
+ 500 1
= 602 496
imp 603 83
all 604
imp 605 83
imp 586 168
imp 607 83
imp 608 83
imp 593 178
imp 610 83
imp 609 611
imp 606 612
imp 612 606
imp 614 83
imp 613 615
imp 616 83
+ 520 1
= 618 517
imp 619 83
all 620
imp 621 83
imp 586 199
imp 623 83
imp 624 83
imp 593 207
imp 626 83
imp 625 627
imp 622 628
imp 628 622
imp 630 83
imp 629 631
imp 632 83
+ 541 1
= 634 537
imp 635 83
all 636
imp 637 83
imp 586 230
imp 639 83
imp 640 83
imp 593 240
imp 642 83
imp 641 643
imp 638 644
imp 644 638
imp 646 83
imp 645 647
imp 648 83
+ 561 1
= 650 558
imp 651 83
all 652
imp 653 83
imp 586 261
imp 655 83
imp 656 83
imp 593 269
imp 658 83
imp 657 659
imp 654 660
imp 660 654
imp 662 83
imp 661 663
imp 664 83
imp 665 83
imp 649 666
imp 667 83
imp 668 83
imp 633 669
imp 670 83
imp 671 83
imp 617 672
imp 673 83
imp 674 83
imp 601 675
imp 676 83
imp 677 83
imp 576 678
imp 679 83
imp 680 83
imp 556 681
imp 682 83
imp 683 83
imp 535 684
imp 685 83
imp 686 83
imp 515 687
imp 688 83
imp 689 83
imp 494 690
imp 691 83
imp 692 83
imp 461 693
imp 694 83
imp 695 83
imp 445 696
imp 697 83
imp 698 83
imp 429 699
imp 700 83
imp 701 83
imp 413 702
imp 703 83
imp 704 83
imp 397 705
imp 706 83
imp 707 83
imp 381 708
imp 709 83
imp 710 83
imp 361 711
imp 712 83
imp 713 83
imp 340 714
imp 715 83
imp 716 83
imp 320 717
imp 718 83
imp 719 83
imp 299 720
imp 721 83
imp 722 83
imp 277 723
imp 724 83
imp 725 83
imp 248 726
imp 727 83
imp 728 83
imp 215 729
imp 730 83
imp 731 83
imp 186 732
imp 733 83
+ 149 149
+ 0 735
+ 736 1
= 737 736
imp 738 83
all 739
imp 740 83
imp 162 288
imp 742 83
imp 743 83
imp 744 743
imp 741 745
imp 745 741
imp 747 83
imp 746 748
imp 749 83
hyp
+ 157 0
= 752 157
spec 160 0 751
= 752 1
= 1 157
add0 0
law 757
refl 157
law 759
subst 756 157 0 758 760
+ 1 0
= 752 762
refl 752
law 764
subst 763 157 0 758 765
subst 755 157 0 758 766
subst 755 0 157 761 767
mp 753 754 768
intro 769
mp 162 751 770
mp 162 771 770
intro 772
intro 773
intro 774
mp 746 751 775
+ 736 0
= 777 736
spec 739 0 751
= 777 1
= 1 736
= 736 1
= 736 2
= 735 1
+ 0 149
= 785 2
mul0 0
law 787
refl 785
law 789
subst 786 149 0 788 790
+ 1 149
= 735 792
refl 735
law 794
subst 793 149 0 788 795
subst 784 785 157 791 796
subst 784 157 0 758 797
refl 736
law 799
subst 783 735 0 798 800
subst 782 157 0 758 801
subst 781 736 0 802 800
= 777 762
refl 777
law 805
subst 804 736 0 802 806
subst 780 157 0 758 807
subst 780 0 736 803 808
mp 778 779 809
intro 810
intro 811
mp 747 776 812
intro 813
mp 750 751 814
intro 751
+ 157 51
= 817 163
spec 165 51 751
= 817 1
= 1 163
spec 3 51 751
refl 163
law 823
subst 821 163 51 822 824
+ 1 51
= 817 826
refl 817
law 828
subst 827 157 0 758 829
subst 820 163 51 822 830
subst 820 51 163 825 831
mp 818 819 832
intro 833
mp 167 771 834
intro 835
mp 170 751 836
mp 83 816 837
intro 838
mp 171 839 751
intro 840
dne 841
intro 842
intro 843
mp 182 751 844
+ 151 0
= 846 151
spec 154 0 751
= 846 1
= 1 151
= 151 1
= 151 2
= 150 1
= 150 792
spec 49 51 751
refl 150
law 856
subst 854 148 0 855 857
subst 853 785 157 791 858
subst 853 157 0 758 859
refl 151
law 861
subst 852 150 0 860 862
subst 851 157 0 758 863
subst 850 151 0 864 862
= 846 762
refl 846
law 867
subst 866 151 0 864 868
subst 849 157 0 758 869
subst 849 0 151 865 870
mp 847 848 871
intro 872
intro 873
mp 183 845 874
intro 875
mp 186 751 876
= 817 172
spec 204 51 751
= 1 172
add0 51
law 881
refl 172
law 883
subst 880 172 51 882 884
subst 820 51 172 885 831
mp 878 879 886
intro 887
mp 206 771 888
intro 889
intro 890
intro 891
mp 211 751 892
+ 188 0
= 894 188
spec 191 0 751
= 894 1
= 1 188
= 188 1
= 188 2
= 187 1
+ 0 148
= 902 2
refl 902
law 904
subst 903 148 0 855 905
+ 1 148
= 187 907
refl 187
law 909
subst 908 149 0 788 910
subst 901 902 157 906 911
subst 901 157 0 758 912
refl 188
law 914
subst 900 187 0 913 915
subst 899 157 0 758 916
subst 898 188 0 917 915
= 894 762
refl 894
law 920
subst 919 188 0 917 921
subst 897 157 0 758 922
subst 897 0 188 918 923
mp 895 896 924
intro 925
intro 926
mp 212 893 927
intro 928
mp 215 751 929
s 51
+ 931 1
+ 157 932
s 129
+ 0 934
= 933 935
spec 227 932 751
+ 931 5
+ 157 938
= 939 1
+ 51 1
+ 51 941
= 1 225
= 225 1
+ 0 942
spec 3 942 751
= 225 2
= 216 1
+ 941 51
+ 51 5
+ 950 51
= 951 1
+ 51 826
+ 5 51
+ 51 954
= 955 941
spec 15 1 751
spec 14 51 957
refl 953
law 959
subst 956 826 941 958 960
+ 950 1
+ 51 8
= 962 963
all 964
spec 23 51 751
spec 965 1 966
spec 964 51 967
subst 952 953 942 961 968
s 941
= 1 951
+ 941 0
s 972
+ 950 0
s 974
= 975 129
add0 941
law 977
refl 973
law 979
subst 976 972 941 978 980
addS 941 0
law 982
subst 952 973 970 981 983
refl 949
law 985
subst 971 949 970 984 986
= 216 129
= 6 1
= 1 954
= 954 1
s 762
+ 5 0
s 993
= 994 129
add0 1
law 996
refl 992
law 998
subst 995 762 1 997 999
addS 1 0
law 1001
subst 991 992 129 1000 1002
refl 826
law 1004
subst 990 826 129 1003 1005
subst 989 826 941 958 1006
refl 934
law 1008
subst 988 129 941 1007 1009
subst 948 970 949 987 1010
subst 948 949 942 969 1011
refl 935
law 1013
subst 947 934 942 1012 1014
subst 944 945 942 946 1015
subst 943 935 942 1016 1014
+ 0 932
+ 0 938
= 1019 2
= 938 1
+ 51 51
+ 1022 1
= 1023 942
spec 965 51 966
spec 1024 1 1025
= 938 13
= 1 1022
= 1022 1
s 172
= 1030 129
refl 1030
law 1032
subst 1031 172 51 882 1033
addS 51 0
law 1035
subst 1029 1030 931 1034 1036
refl 1022
law 1038
subst 1028 1022 931 1037 1039
refl 932
law 1041
subst 1027 931 1022 1040 1042
subst 1021 1023 942 1026 1043
refl 1018
law 1045
subst 1020 932 942 1044 1046
+ 1 938
= 939 1048
refl 933
law 1050
subst 1049 157 0 758 1051
subst 940 1018 945 1047 1052
subst 940 945 942 946 1053
subst 940 942 935 1017 1054
mp 936 937 1055
intro 1056
mp 229 771 1057
intro 1058
mp 232 751 1059
mp 83 816 1060
intro 1061
mp 233 1062 751
intro 1063
dne 1064
intro 1065
intro 1066
mp 244 751 1067
* 0 934
+ 1069 149
+ 0 1070
+ 1071 0
= 1072 1071
spec 222 0 751
+ 219 0
= 1075 1
= 1 219
= 219 1
= 219 2
= 218 1
= 218 792
= 217 1
* 0 942
spec 49 942 751
= 217 48
refl 1069
law 1086
subst 1085 934 942 1012 1087
subst 1082 1083 0 1084 1088
refl 1070
law 1090
subst 1081 1069 0 1089 1091
subst 1080 785 157 791 1092
subst 1080 157 0 758 1093
refl 1071
law 1095
subst 1079 1070 0 1094 1096
subst 1078 157 0 758 1097
subst 1077 1071 0 1098 1096
= 1075 762
refl 1072
law 1101
subst 1100 1071 0 1098 1102
subst 1076 157 0 758 1103
subst 1076 0 1071 1099 1104
mp 1073 1074 1105
intro 1106
intro 1107
mp 245 1068 1108
intro 1109
mp 248 751 1110
+ 934 0
= 933 1112
spec 266 932 751
= 1 234
= 234 1
+ 942 0
add0 942
law 1118
= 234 762
refl 1112
law 1121
subst 1120 934 942 1012 1122
subst 1116 1117 942 1119 1123
subst 1115 1112 942 1124 1122
subst 940 942 1112 1125 1054
mp 1113 1114 1126
intro 1127
mp 268 771 1128
intro 1129
intro 1130
intro 1131
mp 273 751 1132
+ 149 1069
+ 0 1134
+ 1135 0
= 1136 1135
spec 253 0 751
+ 250 0
= 1139 1
= 1 250
= 250 1
= 250 2
= 249 1
+ 0 1069
+ 0 217
= 1146 2
refl 1145
law 1148
subst 1147 1069 0 1089 1149
+ 1 217
= 249 1151
refl 1134
law 1153
subst 1152 149 0 788 1154
subst 1144 1145 157 1150 1155
subst 1144 157 0 758 1156
refl 1135
law 1158
subst 1143 1134 0 1157 1159
subst 1142 157 0 758 1160
subst 1141 1135 0 1161 1159
= 1139 762
refl 1136
law 1164
subst 1163 1135 0 1161 1165
subst 1140 157 0 758 1166
subst 1140 0 1135 1162 1167
mp 1137 1138 1168
intro 1169
intro 1170
mp 274 1133 1171
intro 1172
mp 277 751 1173
mp 167 751 834
mp 162 1175 770
intro 1176
mp 290 751 1177
mp 83 816 1178
intro 1179
mp 291 1180 751
intro 1181
dne 1182
intro 1183
intro 1184
mp 295 751 1185
+ 280 0
= 1187 283
spec 285 0 751
= 1187 1
= 1 283
= 283 1
= 283 2
= 282 1
= 282 792
mul0 51
law 1196
refl 282
law 1198
subst 1195 278 0 1197 1199
subst 1194 785 157 791 1200
subst 1194 157 0 758 1201
refl 283
law 1203
subst 1193 282 0 1202 1204
subst 1192 157 0 758 1205
subst 1191 283 0 1206 1204
= 1187 762
= 280 1
= 280 2
= 279 1
+ 0 278
= 1212 2
refl 1212
law 1214
subst 1213 278 0 1197 1215
+ 1 278
= 279 1217
refl 279
law 1219
subst 1218 149 0 788 1220
subst 1211 1212 157 1216 1221
subst 1211 157 0 758 1222
refl 280
law 1224
subst 1210 279 0 1223 1225
subst 1209 157 0 758 1226
refl 1187
law 1228
subst 1208 280 0 1227 1229
subst 1190 157 0 758 1230
subst 1190 0 283 1207 1231
mp 1188 1189 1232
intro 1233
intro 1234
mp 296 1186 1235
intro 1236
mp 299 751 1237
mp 167 1175 834
intro 1239
mp 311 751 1240
mp 83 816 1241
intro 1242
mp 312 1243 751
intro 1244
dne 1245
intro 1246
intro 1247
mp 316 751 1248
+ 301 51
= 1250 305
spec 307 51 751
= 1250 1
= 1 305
= 305 1
= 305 2
= 304 1
+ 51 149
= 1258 941
refl 1258
law 1260
subst 1259 149 0 788 1261
= 304 792
spec 56 51 751
refl 304
law 1265
subst 1263 303 51 1264 1266
subst 1257 1258 172 1262 1267
subst 1257 172 51 882 1268
refl 305
law 1270
subst 1256 304 51 1269 1271
subst 1255 163 51 822 1272
subst 1254 305 51 1273 1271
= 1250 826
= 301 1
= 301 2
= 300 1
= 300 1217
refl 300
law 1280
subst 1279 148 0 855 1281
subst 1278 1212 157 1216 1282
subst 1278 157 0 758 1283
refl 301
law 1285
subst 1277 300 0 1284 1286
subst 1276 157 0 758 1287
refl 1250
law 1289
subst 1275 301 0 1288 1290
subst 1253 163 51 822 1291
subst 1253 51 305 1274 1292
mp 1251 1252 1293
intro 1294
intro 1295
mp 317 1249 1296
intro 1297
mp 320 751 1298
= 325 322
s 325
+ 1301 1
= 1302 322
imp 1303 83
all 1304
imp 1305 83
= 1302 5
imp 1307 83
all 1308
imp 1309 83
= 325 1
imp 1311 83
imp 1310 1312
spec 125 325 751
spec 1313 322 1314
+ 1301 0
= 1316 322
spec 1304 0 751
= 1316 1
= 1 322
= 322 1
= 322 2
= 321 1
+ 0 303
= 1324 2
refl 1324
law 1326
subst 1325 303 51 1264 1327
+ 1 303
= 321 1329
refl 321
law 1331
subst 1330 149 0 788 1332
subst 1323 1324 163 1328 1333
subst 1323 163 51 822 1334
refl 322
law 1336
subst 1322 321 51 1335 1337
subst 1321 163 51 822 1338
subst 1320 322 51 1339 1337
= 1316 762
= 1301 129
= 325 2
= 324 1
= 324 907
refl 324
law 1346
subst 1345 278 0 1197 1347
subst 1344 902 157 906 1348
subst 1344 157 0 758 1349
refl 325
law 1351
subst 1343 324 0 1350 1352
subst 1311 157 0 758 1353
refl 1301
law 1355
subst 1342 325 0 1354 1356
refl 1316
law 1358
subst 1341 1301 51 1357 1359
subst 1319 172 51 882 1360
subst 1319 51 322 1340 1361
mp 1317 1318 1362
intro 1363
mp 1306 1315 1364
= 414 5
imp 1366 83
all 1367
imp 1368 83
= 8 325
imp 1370 83
all 1371
imp 1372 83
imp 1373 1311
imp 1369 1374
spec 146 325 751
spec 1375 322 1376
= 414 1301
imp 1378 83
all 1379
imp 1380 83
imp 1310 1369
imp 1381 1382
= 414 17
imp 1384 83
all 1385
imp 1386 83
imp 92 1369
imp 1387 1388
all 1389
spec 109 325 751
spec 1390 1301 1391
spec 1383 322 1392
spec 86 325 751
mp 1381 1393 1394
mp 1306 1395 1364
mp 418 1377 1396
mp 329 1397 751
mp 1300 1365 1398
intro 1399
mp 329 1400 751
intro 1401
dne 1402
intro 1403
mp 336 751 1404
= 157 172
s 157
+ 1407 1
= 1408 172
imp 1409 83
all 1410
imp 1411 83
= 1408 5
imp 1413 83
all 1414
imp 1415 83
= 157 1
imp 1417 83
imp 1416 1418
spec 125 157 751
spec 1419 172 1420
+ 1407 0
= 1422 172
spec 1410 0 751
= 1422 1
= 1422 762
= 1407 129
refl 1407
law 1428
subst 1427 157 0 758 1429
refl 1422
law 1431
subst 1426 1407 51 1430 1432
subst 1425 172 51 882 1433
subst 1425 51 172 885 1434
mp 1423 1424 1435
intro 1436
mp 1412 1421 1437
= 158 5
imp 1439 83
all 1440
imp 1441 83
= 8 157
imp 1443 83
all 1444
imp 1445 83
imp 1446 1417
imp 1442 1447
spec 146 157 751
spec 1448 172 1449
= 158 1407
imp 1451 83
all 1452
imp 1453 83
imp 1416 1442
imp 1454 1455
= 158 17
imp 1457 83
all 1458
imp 1459 83
imp 92 1442
imp 1460 1461
all 1462
spec 109 157 751
spec 1463 1407 1464
spec 1456 172 1465
spec 86 157 751
mp 1454 1466 1467
mp 1412 1468 1437
mp 206 1450 1469
mp 177 1470 751
mp 1406 1438 1471
intro 1472
mp 177 751 751
intro 1474
intro 1475
mp 333 751 1476
intro 1477
dne 1478
mp 177 1473 1479
intro 1480
= 157 163
= 1408 163
imp 1483 83
all 1484
imp 1485 83
spec 1419 163 1420
= 1422 163
spec 1484 0 751
subst 1425 51 163 825 1434
mp 1488 1489 1490
intro 1491
mp 1486 1487 1492
spec 1448 163 1449
spec 1456 163 1465
mp 1454 1495 1467
mp 1486 1496 1492
mp 167 1494 1497
mp 198 1498 751
mp 1482 1493 1499
intro 1500
mp 198 751 751
intro 1502
intro 1503
mp 330 751 1504
intro 1505
dne 1506
mp 198 1501 1507
intro 1508
mp 331 1509 751
intro 1510
dne 1511
intro 1512
mp 332 751 1513
mp 334 1481 1514
intro 1515
mp 335 1516 751
intro 1517
dne 1518
intro 1519
mp 337 1405 1520
intro 1521
mp 340 751 1522
mp 229 1175 1057
intro 1524
mp 352 751 1525
mp 83 816 1526
intro 1527
mp 353 1528 751
intro 1529
dne 1530
intro 1531
intro 1532
mp 357 751 1533
+ 1069 278
+ 0 1535
+ 1536 932
* 51 934
+ 1538 149
+ 0 1539
= 1537 1540
spec 348 932 751
+ 342 938
= 1543 1
= 1 346
= 346 1
= 346 2
= 345 1
+ 942 149
+ 51 950
+ 1550 149
+ 1550 1
= 1551 1552
refl 1549
law 1554
subst 1553 149 0 788 1555
= 345 792
= 344 1
* 51 942
* 51 1550
= 1560 1
* 51 941
+ 303 1562
* 51 950
+ 303 1564
= 1565 1
+ 51 1562
+ 51 1564
= 1568 941
= 1564 1
+ 303 55
* 51 5
+ 303 1572
= 1573 1
+ 51 55
+ 51 1572
= 1576 941
spec 56 1 751
refl 1575
law 1579
subst 1577 55 1 1578 1580
+ 1 1572
= 1573 1582
refl 1571
law 1584
subst 1583 303 51 1264 1585
subst 1574 1575 941 1581 1586
= 1562 1571
* 51 8
+ 1572 55
= 1589 1590
all 1591
spec 74 51 751
spec 1592 51 1593
spec 1588 1 1594
subst 1570 1571 941 1587 1595
refl 1567
law 1597
subst 1569 1562 941 1596 1598
+ 1 1564
= 1565 1600
refl 1563
law 1602
subst 1601 303 51 1264 1603
subst 1566 1567 942 1599 1604
spec 1588 941 1594
subst 1561 1563 942 1605 1606
= 344 55
refl 1538
law 1609
subst 1608 934 942 1012 1610
subst 1558 1559 942 1607 1611
refl 1539
law 1613
subst 1557 1538 942 1612 1614
subst 1548 1549 1117 1556 1615
subst 1548 1117 942 1119 1616
refl 1540
law 1618
subst 1547 1539 942 1617 1619
subst 1546 945 942 946 1620
subst 1545 1540 942 1621 1619
= 1543 1048
= 342 1
= 342 2
= 341 1
= 341 1217
refl 1535
law 1628
subst 1627 1069 0 1089 1629
subst 1626 1212 157 1216 1630
subst 1626 157 0 758 1631
refl 1536
law 1633
subst 1625 1535 0 1632 1634
subst 1624 157 0 758 1635
refl 1537
law 1637
subst 1623 1536 0 1636 1638
subst 1544 1018 945 1047 1639
subst 1544 945 942 946 1640
subst 1544 942 1540 1622 1641
mp 1541 1542 1642
intro 1643
intro 1644
mp 358 1534 1645
intro 1646
mp 361 751 1647
+ 278 1069
+ 0 1649
+ 149 1538
+ 0 1651
= 1650 1652
s 366
+ 1654 1
= 1655 363
imp 1656 83
all 1657
imp 1658 83
* 0 462
+ 278 1660
+ 0 1661
s 1662
+ 1663 1
= 1664 5
imp 1665 83
all 1666
imp 1667 83
= 366 1
imp 1669 83
imp 1668 1670
spec 125 1650 751
spec 1671 1652 1672
s 1650
+ 1674 941
= 1675 1652
spec 1657 941 751
+ 1654 950
= 1678 1
= 1 363
= 363 1
= 363 2
= 362 1
+ 0 1538
+ 0 344
= 1685 2
refl 1684
law 1687
subst 1686 1538 942 1612 1688
+ 1 344
= 362 1690
refl 1651
law 1692
subst 1691 149 0 788 1693
subst 1683 1684 945 1689 1694
subst 1683 945 942 946 1695
refl 1652
law 1697
subst 1682 1651 942 1696 1698
subst 1681 945 942 946 1699
subst 1680 1652 942 1700 1698
+ 1 950
= 1678 1702
= 1654 129
= 366 2
= 365 1
= 365 1151
refl 1649
law 1708
subst 1707 278 0 1197 1709
subst 1706 1145 157 1150 1710
subst 1706 157 0 758 1711
refl 1650
law 1713
subst 1705 1649 0 1712 1714
subst 1669 157 0 758 1715
refl 1674
law 1717
subst 1704 1650 0 1716 1718
refl 1675
law 1720
subst 1703 1674 51 1719 1721
subst 1679 942 1652 1701 1722
mp 1676 1677 1723
intro 1724
mp 1659 1673 1725
+ 1662 1
= 1727 5
imp 1728 83
all 1729
imp 1730 83
= 8 1662
imp 1732 83
all 1733
imp 1734 83
imp 1735 1669
imp 1731 1736
spec 146 1650 751
spec 1737 1652 1738
= 446 1654
imp 1740 83
all 1741
imp 1742 83
= 1727 1663
imp 1744 83
all 1745
imp 1746 83
imp 1668 1731
imp 1747 1748
s 96
s 1750
* 0 1751
+ 278 1752
+ 0 1753
+ 1754 1
= 1755 17
imp 1756 83
all 1757
imp 1758 83
= 1755 5
imp 1760 83
all 1761
imp 1762 83
imp 92 1763
imp 1759 1764
all 1765
spec 109 1650 751
spec 1766 1674 1767
spec 1749 1652 1768
spec 86 1650 751
mp 1743 1769 1770
mp 1659 1771 1725
mp 450 1739 1772
mp 370 1773 751
mp 1653 1726 1774
intro 1775
mp 370 1776 751
intro 1777
dne 1778
intro 1779
mp 377 751 1780
mp 374 751 1476
intro 1782
dne 1783
mp 177 1473 1784
intro 1785
= 157 935
= 1408 225
imp 1788 83
all 1789
imp 1790 83
spec 1419 935 1420
+ 1407 941
= 1793 935
spec 1789 941 751
+ 1407 950
= 1796 1
= 1796 1702
refl 1793
law 1799
subst 1798 1407 51 1430 1800
subst 1797 942 935 1017 1801
mp 1794 1795 1802
intro 1803
mp 1791 1792 1804
spec 1448 935 1449
spec 1456 935 1465
mp 1454 1807 1467
mp 1791 1808 1804
mp 229 1806 1809
mp 260 1810 751
mp 1787 1805 1811
intro 1812
mp 260 751 751
intro 1814
intro 1815
mp 371 751 1816
intro 1817
dne 1818
mp 260 1813 1819
intro 1820
mp 372 1821 751
intro 1822
dne 1823
intro 1824
mp 373 751 1825
mp 375 1786 1826
intro 1827
mp 376 1828 751
intro 1829
dne 1830
intro 1831
mp 378 1781 1832
intro 1833
mp 381 751 1834
mp 206 751 888
mp 162 1836 770
intro 1837
intro 1838
intro 1839
mp 393 751 1840
+ 283 0
= 1842 280
spec 384 0 751
= 1842 1
= 1 280
subst 1846 280 0 1227 1225
= 1842 762
refl 1842
law 1849
subst 1848 283 0 1206 1850
subst 1845 157 0 758 1851
subst 1845 0 280 1847 1852
mp 1843 1844 1853
intro 1854
intro 1855
mp 394 1841 1856
intro 1857
mp 397 751 1858
= 301 305
s 301
+ 1861 1
= 1862 305
imp 1863 83
all 1864
imp 1865 83
= 1862 5
imp 1867 83
all 1868
imp 1869 83
imp 1276 83
imp 1870 1871
spec 125 301 751
spec 1872 305 1873
+ 1861 0
= 1875 305
spec 1864 0 751
= 1875 1
= 1875 762
= 1861 129
refl 1861
law 1881
subst 1880 301 0 1288 1882
refl 1875
law 1884
subst 1879 1861 51 1883 1885
subst 1878 172 51 882 1886
subst 1878 51 305 1274 1887
mp 1876 1877 1888
intro 1889
mp 1866 1874 1890
= 302 5
imp 1892 83
all 1893
imp 1894 83
= 8 301
imp 1896 83
all 1897
imp 1898 83
imp 1899 1276
imp 1895 1900
spec 146 301 751
spec 1901 305 1902
= 302 1861
imp 1904 83
all 1905
imp 1906 83
imp 1870 1895
imp 1907 1908
= 302 17
imp 1910 83
all 1911
imp 1912 83
imp 92 1895
imp 1913 1914
all 1915
spec 109 301 751
spec 1916 1861 1917
spec 1909 305 1918
spec 86 301 751
mp 1907 1919 1920
mp 1866 1921 1890
mp 309 1903 1922
mp 402 1923 751
mp 1860 1891 1924
intro 1925
mp 402 1926 751
intro 1927
dne 1928
intro 1929
mp 409 751 1930
mp 406 751 1476
intro 1932
dne 1933
mp 177 1473 1934
intro 1935
mp 403 751 1504
intro 1937
dne 1938
mp 198 1501 1939
intro 1940
mp 404 1941 751
intro 1942
dne 1943
intro 1944
mp 405 751 1945
mp 407 1936 1946
intro 1947
mp 408 1948 751
intro 1949
dne 1950
intro 1951
mp 410 1931 1952
intro 1953
mp 413 751 1954
mp 206 1836 888
intro 1956
intro 1957
intro 1958
mp 425 751 1959
+ 325 51
= 1961 322
spec 416 51 751
= 1961 1
= 1961 826
refl 1961
law 1966
subst 1965 325 0 1354 1967
subst 1964 163 51 822 1968
subst 1964 51 322 1340 1969
mp 1962 1963 1970
intro 1971
intro 1972
mp 426 1960 1973
intro 1974
mp 429 751 1975
= 1536 1540
s 342
+ 1978 1
= 1979 346
imp 1980 83
all 1981
imp 1982 83
+ 1660 278
+ 0 1984
s 1985
+ 1986 1
= 1987 5
imp 1988 83
all 1989
imp 1990 83
imp 1624 83
imp 1991 1992
spec 125 1536 751
spec 1993 1540 1994
s 1536
+ 1996 941
= 1997 1540
spec 1981 941 751
+ 1978 950
= 2000 1
= 2000 1702
= 1978 129
refl 1996
law 2004
subst 2003 1536 0 1636 2005
refl 1997
law 2007
subst 2002 1996 51 2006 2008
subst 2001 942 1540 1622 2009
mp 1998 1999 2010
intro 2011
mp 1983 1995 2012
+ 1985 1
= 2014 5
imp 2015 83
all 2016
imp 2017 83
= 8 1985
imp 2019 83
all 2020
imp 2021 83
imp 2022 1624
imp 2018 2023
spec 146 1536 751
spec 2024 1540 2025
= 343 1978
imp 2027 83
all 2028
imp 2029 83
= 2014 1986
imp 2031 83
all 2032
imp 2033 83
imp 1991 2018
imp 2034 2035
+ 1752 278
+ 0 2037
+ 2038 1
= 2039 17
imp 2040 83
all 2041
imp 2042 83
= 2039 5
imp 2044 83
all 2045
imp 2046 83
imp 92 2047
imp 2043 2048
all 2049
spec 109 1536 751
spec 2050 1996 2051
spec 2036 1540 2052
spec 86 1536 751
mp 2030 2053 2054
mp 1983 2055 2012
mp 350 2026 2056
mp 434 2057 751
mp 1977 2013 2058
intro 2059
mp 434 2060 751
intro 2061
dne 2062
intro 2063
mp 441 751 2064
= 157 1112
= 1408 234
imp 2067 83
all 2068
imp 2069 83
spec 1419 1112 1420
= 1793 1112
spec 2068 941 751
subst 1797 942 1112 1125 1801
mp 2072 2073 2074
intro 2075
mp 2070 2071 2076
spec 1448 1112 1449
spec 1456 1112 1465
mp 1454 2079 1467
mp 2070 2080 2076
mp 268 2078 2081
mp 239 2082 751
mp 2066 2077 2083
intro 2084
mp 239 751 751
intro 2086
intro 2087
mp 438 751 2088
intro 2089
dne 2090
mp 239 2085 2091
intro 2092
mp 435 751 1504
intro 2094
dne 2095
mp 198 1501 2096
intro 2097
mp 436 2098 751
intro 2099
dne 2100
intro 2101
mp 437 751 2102
mp 439 2093 2103
intro 2104
mp 440 2105 751
intro 2106
dne 2107
intro 2108
mp 442 2065 2109
intro 2110
mp 445 751 2111
mp 268 1836 1128
intro 2113
intro 2114
intro 2115
mp 457 751 2116
+ 1650 932
= 2118 1652
spec 448 932 751
+ 366 938
= 2121 1
= 2121 1048
refl 2118
law 2124
subst 2123 1650 0 1716 2125
subst 2122 1018 945 1047 2126
subst 2122 945 942 946 2127
subst 2122 942 1652 1701 2128
mp 2119 2120 2129
intro 2130
intro 2131
mp 458 2117 2132
intro 2133
mp 461 751 2134
= 939 225
spec 475 938 751
+ 931 17
+ 157 2138
= 2139 1
= 1 473
= 473 1
+ 0 1550
spec 3 1550 751
= 473 2
= 462 1
+ 51 17
+ 2147 51
= 2148 1
+ 17 51
+ 51 2150
= 2151 941
= 25 42
spec 15 5 751
spec 2153 51 2154
refl 955
law 2156
subst 2152 954 950 2155 2157
+ 2147 1
+ 51 25
= 2159 2160
spec 965 5 966
spec 2161 51 2162
subst 2149 955 1550 2158 2163
s 950
= 1 2148
+ 2147 0
s 2167
= 2168 129
add0 950
law 2170
refl 975
law 2172
subst 2169 974 950 2171 2173
addS 950 0
law 2175
subst 2149 975 2165 2174 2176
refl 951
law 2178
subst 2166 951 2165 2177 2179
= 462 129
= 117 1
= 1 2150
= 2150 1
+ 17 0
s 2185
= 2186 129
add0 5
law 2188
refl 994
law 2190
subst 2187 993 5 2189 2191
addS 5 0
law 2193
subst 2184 994 6 2192 2194
refl 954
law 2196
subst 2183 954 6 2195 2197
subst 2182 954 950 2155 2198
refl 216
law 2200
subst 2181 6 950 2199 2201
subst 2146 2165 951 2180 2202
subst 2146 951 1550 2164 2203
refl 225
law 2205
subst 2145 216 1550 2204 2206
subst 2142 2143 1550 2144 2207
subst 2141 225 1550 2208 2206
+ 0 2138
= 2210 2
= 2138 1
+ 1022 5
spec 1024 5 1025
= 2138 42
refl 938
law 2216
subst 2215 931 1022 1040 2217
subst 2212 2213 1550 2214 2218
refl 1019
law 2220
subst 2211 938 1550 2219 2221
+ 1 2138
= 2139 2223
refl 939
law 2225
subst 2224 157 0 758 2226
subst 2140 1019 2143 2222 2227
subst 2140 2143 1550 2144 2228
subst 2140 1550 225 2209 2229
mp 2136 2137 2230
intro 2231
mp 477 751 2232
mp 162 2233 770
intro 2234
mp 479 751 2235
mp 83 816 2236
intro 2237
mp 480 2238 751
intro 2239
dne 2240
intro 2241
intro 2242
mp 490 751 2243
* 216 0
+ 149 2245
+ 0 2246
+ 2247 0
+ 2245 149
+ 0 2249
= 2248 2250
spec 470 0 751
+ 465 0
= 2253 1
= 1 468
= 468 1
= 468 2
= 467 1
= 467 792
= 463 1
* 1550 0
mul0 1550
law 2262
* 1 0
= 463 2264
refl 2245
law 2266
subst 2265 216 1550 2204 2267
subst 2260 2261 0 2263 2268
refl 2249
law 2270
subst 2259 2245 0 2269 2271
subst 2258 785 157 791 2272
subst 2258 157 0 758 2273
refl 2250
law 2275
subst 2257 2249 0 2274 2276
subst 2256 157 0 758 2277
subst 2255 2250 0 2278 2276
= 2253 762
= 465 1
= 465 2
= 464 1
+ 0 2245
+ 0 463
= 2285 2
refl 2284
law 2287
subst 2286 2245 0 2269 2288
+ 1 463
= 464 2290
refl 2246
law 2292
subst 2291 149 0 788 2293
subst 2283 2284 157 2289 2294
subst 2283 157 0 758 2295
refl 2247
law 2297
subst 2282 2246 0 2296 2298
subst 2281 157 0 758 2299
refl 2248
law 2301
subst 2280 2247 0 2300 2302
subst 2254 157 0 758 2303
subst 2254 0 2250 2279 2304
mp 2251 2252 2305
intro 2306
intro 2307
mp 491 2244 2308
intro 2309
mp 494 751 2310
mp 167 2233 834
intro 2312
mp 506 751 2313
mp 83 816 2314
intro 2315
mp 507 2316 751
intro 2317
dne 2318
intro 2319
intro 2320
mp 511 751 2321
+ 148 2245
+ 0 2323
+ 2324 938
* 216 51
+ 2326 149
+ 0 2327
= 2325 2328
spec 502 938 751
+ 496 2138
= 2331 1
= 1 500
= 500 1
= 500 2
= 499 1
+ 1550 0
add0 1550
law 2338
+ 51 2147
+ 2340 149
+ 2340 1
= 2341 2342
refl 1551
law 2344
subst 2343 149 0 788 2345
= 499 792
= 498 1
* 1550 51
* 2340 51
= 2350 1
* 950 51
+ 303 2352
* 2147 51
+ 303 2354
= 2355 1
+ 51 2352
+ 51 2354
= 2358 941
= 2354 1
* 5 51
+ 303 2361
* 17 51
+ 303 2363
= 2364 1
+ 51 2361
+ 51 2363
= 2367 941
spec 53 5 751
refl 2366
law 2370
subst 2368 2361 5 2369 2371
+ 1 2363
= 2364 2373
refl 2362
law 2375
subst 2374 303 51 1264 2376
subst 2365 2366 950 2372 2377
* 2147 1
+ 55 70
= 2379 2380
* 950 1
+ 55 59
= 2382 2383
all 2384
spec 80 51 751
spec 2385 5 2386
spec 2381 51 2387
subst 2360 2362 950 2378 2388
refl 2357
law 2390
subst 2359 2352 950 2389 2391
+ 1 2354
= 2355 2393
refl 2353
law 2395
subst 2394 303 51 1264 2396
subst 2356 2357 1550 2392 2397
* 2340 1
+ 55 2379
= 2399 2400
spec 2385 950 2386
spec 2401 51 2402
subst 2351 2353 1550 2398 2403
= 498 52
refl 2326
law 2406
subst 2405 216 1550 2204 2407
subst 2348 2349 1550 2404 2408
refl 2327
law 2410
subst 2347 2326 1550 2409 2411
subst 2336 1551 2337 2346 2412
subst 2336 2337 1550 2339 2413
refl 2328
law 2415
subst 2335 2327 1550 2414 2416
subst 2334 2143 1550 2144 2417
subst 2333 2328 1550 2418 2416
= 2331 2223
= 496 1
= 496 2
= 495 1
= 495 2290
refl 2323
law 2425
subst 2424 148 0 855 2426
subst 2423 2284 157 2289 2427
subst 2423 157 0 758 2428
refl 2324
law 2430
subst 2422 2323 0 2429 2431
subst 2421 157 0 758 2432
refl 2325
law 2434
subst 2420 2324 0 2433 2435
subst 2332 1019 2143 2222 2436
subst 2332 2143 1550 2144 2437
subst 2332 1550 2328 2419 2438
mp 2329 2330 2439
intro 2440
intro 2441
mp 512 2322 2442
intro 2443
mp 515 751 2444
+ 2245 148
+ 0 2446
+ 149 2326
+ 0 2448
= 2447 2449
s 520
+ 2451 1
= 2452 517
imp 2453 83
all 2454
imp 2455 83
* 1751 0
+ 2457 148
+ 0 2458
s 2459
+ 2460 1
= 2461 5
imp 2462 83
all 2463
imp 2464 83
= 520 1
imp 2466 83
imp 2465 2467
spec 125 2447 751
spec 2468 2449 2469
s 2447
+ 2471 950
= 2472 2449
spec 2454 950 751
+ 2451 2147
= 2475 1
= 1 517
= 517 1
= 517 2
= 516 1
+ 0 2326
+ 0 498
= 2482 2
refl 2481
law 2484
subst 2483 2326 1550 2409 2485
+ 1 498
= 516 2487
refl 2448
law 2489
subst 2488 149 0 788 2490
subst 2480 2481 2143 2486 2491
subst 2480 2143 1550 2144 2492
refl 2449
law 2494
subst 2479 2448 1550 2493 2495
subst 2478 2143 1550 2144 2496
subst 2477 2449 1550 2497 2495
+ 1 2147
= 2475 2499
= 2451 129
= 520 2
= 519 1
= 519 907
refl 2446
law 2505
subst 2504 2245 0 2269 2506
subst 2503 902 157 906 2507
subst 2503 157 0 758 2508
refl 2447
law 2510
subst 2502 2446 0 2509 2511
subst 2466 157 0 758 2512
refl 2471
law 2514
subst 2501 2447 0 2513 2515
refl 2472
law 2517
subst 2500 2471 51 2516 2518
subst 2476 1550 2449 2498 2519
mp 2473 2474 2520
intro 2521
mp 2456 2470 2522
+ 2459 1
= 2524 5
imp 2525 83
all 2526
imp 2527 83
= 8 2459
imp 2529 83
all 2530
imp 2531 83
imp 2532 2466
imp 2528 2533
spec 146 2447 751
spec 2534 2449 2535
= 618 2451
imp 2537 83
all 2538
imp 2539 83
= 2524 2460
imp 2541 83
all 2542
imp 2543 83
imp 2465 2528
imp 2544 2545
v n4
s 2547
s 2548
* 2549 0
+ 2550 148
+ 0 2551
+ 2552 1
= 2553 17
imp 2554 83
all 2555
imp 2556 83
= 2553 5
imp 2558 83
all 2559
imp 2560 83
imp 92 2561
imp 2557 2562
all 2563
spec 109 2447 751
spec 2564 2471 2565
spec 2546 2449 2566
spec 86 2447 751
mp 2540 2567 2568
mp 2456 2569 2522
mp 622 2536 2570
mp 524 2571 751
mp 2450 2523 2572
intro 2573
mp 524 2574 751
intro 2575
dne 2576
intro 2577
mp 531 751 2578
= 157 234
= 1408 481
imp 2581 83
all 2582
imp 2583 83
spec 1419 234 1420
= 1796 234
spec 2582 950 751
+ 1407 2147
= 2588 1
= 1 481
= 481 1
= 481 762
refl 234
law 2593
subst 2592 216 1550 2204 2594
subst 2591 2337 1550 2339 2595
subst 2590 234 1550 2596 2594
= 2588 2499
refl 1796
law 2599
subst 2598 1407 51 1430 2600
subst 2589 1550 234 2597 2601
mp 2586 2587 2602
intro 2603
mp 2584 2585 2604
spec 1448 234 1449
spec 1456 234 1465
mp 1454 2607 1467
mp 2584 2608 2604
mp 593 2606 2609
mp 486 2610 751
mp 2580 2605 2611
intro 2612
mp 486 751 751
intro 2614
intro 2615
mp 528 751 2616
intro 2617
dne 2618
mp 486 2613 2619
intro 2620
mp 525 751 1504
intro 2622
dne 2623
mp 198 1501 2624
intro 2625
mp 526 2626 751
intro 2627
dne 2628
intro 2629
mp 527 751 2630
mp 529 2621 2631
intro 2632
mp 530 2633 751
intro 2634
dne 2635
intro 2636
mp 532 2579 2637
intro 2638
mp 535 751 2639
mp 229 2233 1057
intro 2641
mp 547 751 2642
mp 83 816 2643
intro 2644
mp 548 2645 751
intro 2646
dne 2647
intro 2648
intro 2649
mp 552 751 2650
+ 1069 2245
+ 0 2652
s 931
s 2654
* 931 5
+ 2655 2656
+ 2657 59
* 931 1
+ 2658 2659
+ 2653 2660
* 216 934
+ 2662 149
+ 0 2663
= 2661 2664
spec 543 2660 751
* 931 17
+ 2655 2667
+ 2668 69
+ 2669 2656
+ 537 2670
= 2671 1
+ 5 5
+ 64 2673
+ 1 2674
+ 1 2675
+ 51 2676
+ 51 2677
+ 51 2678
+ 51 2679
= 1 541
= 541 1
+ 0 2680
spec 3 2680 751
= 541 2
= 540 1
+ 2680 0
add0 2680
law 2688
+ 2680 149
* 5 17
+ 17 17
+ 2691 2692
+ 5 2693
+ 5 2694
+ 51 2695
+ 51 2696
+ 51 2697
+ 51 2698
+ 2699 149
+ 2699 1
= 2700 2701
refl 2690
law 2703
subst 2702 149 0 788 2704
= 540 792
= 539 1
* 1550 942
* 2340 1550
= 2709 1
+ 51 2675
+ 51 2711
+ 942 2712
+ 51 2694
+ 51 2714
+ 1550 2715
= 2716 1
+ 941 2712
+ 51 2718
+ 950 2715
+ 51 2720
= 2721 941
= 2720 1
+ 1 2712
+ 51 2724
+ 5 2715
+ 51 2726
= 2727 941
= 2726 1
+ 1 2711
+ 51 2730
+ 5 2714
+ 51 2732
= 2733 941
+ 5 941
= 2735 963
spec 34 1 751
spec 33 51 2737
spec 2736 2675 2738
refl 2731
law 2740
subst 2734 2730 2677 2739 2741
spec 2736 2711 2738
subst 2729 2731 2678 2742 2743
refl 2725
law 2745
subst 2728 2724 2678 2744 2746
spec 964 2712 967
subst 2723 2725 2679 2747 2748
refl 2719
law 2750
subst 2722 2718 2679 2749 2751
+ 51 962
= 1552 2753
spec 965 941 966
spec 2754 2712 2755
subst 2717 2719 2680 2752 2756
* 950 942
+ 1559 2758
* 2147 1550
+ 1560 2760
= 2761 1
+ 942 2758
+ 1550 2760
= 2764 1552
= 2760 1
+ 942 2674
+ 1550 2693
= 2768 1
+ 941 2674
+ 51 2770
+ 950 2693
+ 51 2772
= 2773 941
spec 964 2674 967
refl 2771
law 2776
subst 2774 2770 2711 2775 2777
spec 2754 2674 2755
subst 2769 2771 2712 2778 2779
* 5 942
+ 1559 2781
* 17 1550
+ 1560 2783
= 2784 1
+ 942 2781
+ 1550 2783
= 2787 1552
= 2783 1
+ 64 5
+ 5 2790
+ 2691 1
+ 17 2792
+ 2691 25
= 2793 2794
+ 96 8
+ 5 97
= 2796 2797
all 2798
spec 34 5 751
spec 2799 64 2800
spec 2795 5 2801
* 5 941
+ 2361 2803
* 17 950
+ 2363 2805
= 2806 1
+ 5 2803
+ 17 2805
= 2809 25
= 2805 1
+ 5 64
spec 2153 64 2154
+ 2361 59
+ 2363 69
= 2815 1
+ 5 59
+ 17 69
= 2818 25
* 1 17
= 70 2820
spec 66 5 751
spec 2821 1 2822
refl 2817
law 2824
subst 2819 59 64 2823 2825
+ 1 69
= 2815 2827
refl 2814
law 2829
subst 2828 2361 5 2369 2830
subst 2816 2817 2812 2826 2831
* 17 941
+ 2363 70
= 2833 2834
* 96 8
* 96 5
* 96 1
+ 2837 2838
= 2836 2839
all 2840
spec 74 5 751
spec 2841 51 2842
spec 2835 1 2843
subst 2811 2814 2812 2832 2844
subst 2811 2812 2790 2813 2845
refl 2808
law 2847
subst 2810 2803 2790 2846 2848
+ 1 2805
= 2806 2850
refl 2804
law 2852
subst 2851 2361 5 2369 2853
subst 2807 2808 2791 2849 2854
spec 2835 941 2843
subst 2789 2804 2791 2855 2856
subst 2789 2791 2674 2802 2857
refl 2786
law 2859
subst 2788 2781 2674 2858 2860
+ 1 2783
= 2784 2862
refl 2782
law 2864
subst 2863 1559 942 1607 2865
subst 2785 2786 2767 2861 2866
spec 2381 942 2387
subst 2766 2782 2767 2867 2868
subst 2766 2767 2712 2780 2869
refl 2763
law 2871
subst 2765 2758 2712 2870 2872
+ 1 2760
= 2761 2874
refl 2759
law 2876
subst 2875 1559 942 1607 2877
subst 2762 2763 2713 2873 2878
spec 2401 942 2402
subst 2710 2759 2713 2879 2880
subst 2710 2713 2680 2757 2881
* 1550 934
* 2340 216
= 2884 2399
refl 2883
law 2886
subst 2885 934 942 1012 2887
* 1 216
= 539 2889
refl 2662
law 2891
subst 2890 216 1550 2204 2892
subst 2707 2883 2708 2888 2893
subst 2707 2708 2680 2882 2894
refl 2663
law 2896
subst 2706 2662 2680 2895 2897
subst 2686 2690 2687 2705 2898
subst 2686 2687 2680 2689 2899
refl 2664
law 2901
subst 2685 2663 2680 2900 2902
subst 2682 2683 2680 2684 2903
subst 2681 2664 2680 2904 2902
+ 0 2660
+ 0 2670
= 2907 2
= 2670 1
+ 51 2674
+ 51 2910
+ 51 2911
+ 51 2912
+ 1 1
+ 2913 2914
+ 51 2693
+ 51 2916
+ 51 2917
+ 51 2918
+ 2919 2673
= 2920 1
+ 2912 2914
+ 51 2922
+ 2918 2673
+ 51 2924
= 2925 941
= 2924 1
+ 2911 2914
+ 51 2928
+ 2917 2673
+ 51 2930
= 2931 941
= 2930 1
+ 2910 2914
+ 51 2934
+ 2916 2673
+ 51 2936
= 2937 941
= 2936 1
+ 2674 2914
+ 51 2940
+ 2693 2673
+ 51 2942
= 2943 941
= 2942 1
+ 1 2673
+ 1 2946
+ 64 2947
+ 5 2692
+ 5 2949
+ 2691 2950
= 2951 1
+ 64 2946
+ 1 2953
+ 2691 2949
+ 5 2955
= 2956 8
+ 2691 8
+ 5 2792
= 2958 2959
* 17 96
+ 2961 8
+ 2961 1
+ 5 2963
= 2962 2964
all 2965
spec 34 64 751
spec 2966 1 2967
spec 2960 2673 2968
refl 2954
law 2970
subst 2957 2953 2675 2969 2971
spec 2960 2946 2968
subst 2952 2954 2676 2972 2973
+ 2673 2914
+ 64 2975
+ 2692 2673
+ 2691 2977
= 2978 2792
= 2977 1
+ 1 13
+ 5 2981
+ 5 17
+ 5 2983
+ 17 2984
= 2985 1
+ 5 13
+ 1 2987
+ 17 2983
+ 5 2989
= 2990 8
spec 2799 1 2800
spec 32 5 2992
refl 2988
law 2994
subst 2991 2987 2946 2993 2995
spec 32 13 2992
subst 2986 2988 2947 2996 2997
+ 5 2914
+ 5 2999
+ 17 2673
+ 17 3001
= 3002 25
= 3001 1
+ 1 8
+ 5 18
= 3006 8
spec 2153 1 2154
refl 3005
law 3009
subst 3007 8 13 3008 3010
spec 32 1 2992
subst 3004 3005 2981 3011 3012
refl 3000
law 3014
subst 3003 2999 2981 3013 3015
+ 2692 1
+ 17 25
= 3017 3018
+ 96 5
+ 3020 1
= 3021 2796
all 3022
spec 23 5 751
spec 3023 5 3024
spec 3019 2914 3025
subst 2980 3000 2982 3016 3026
subst 2980 2982 2947 2998 3027
refl 2976
law 3029
subst 2979 2975 2947 3028 3030
+ 2693 1
+ 2691 3017
= 3032 3033
+ 2961 5
+ 3035 1
= 3036 2962
all 3037
spec 23 64 751
spec 3038 2673 3039
spec 3034 2914 3040
subst 2945 2976 2948 3031 3041
subst 2945 2948 2676 2974 3042
refl 2941
law 3044
subst 2944 2940 2676 3043 3045
+ 2916 1
+ 51 3032
= 3047 3048
spec 965 2674 966
spec 3049 2914 3050
subst 2939 2941 2677 3046 3051
refl 2935
law 3053
subst 2938 2934 2677 3052 3054
+ 2917 1
+ 51 3047
= 3056 3057
spec 965 2910 966
spec 3058 2914 3059
subst 2933 2935 2678 3055 3060
refl 2929
law 3062
subst 2932 2928 2678 3061 3063
+ 2918 1
+ 51 3056
= 3065 3066
spec 965 2911 966
spec 3067 2914 3068
subst 2927 2929 2679 3064 3069
refl 2923
law 3071
subst 2926 2922 2679 3070 3072
+ 2919 1
+ 51 3065
= 3074 3075
spec 965 2912 966
spec 3076 2914 3077
subst 2921 2923 2680 3073 3078
+ 2913 2659
+ 2919 2656
= 3081 3074
= 2656 1
* 1022 1
* 1022 5
= 3085 1
+ 55 55
+ 1572 1572
= 3088 1
+ 1 55
+ 5 1572
= 3091 8
refl 3090
law 3093
subst 3092 55 1 1578 3094
= 3088 1582
refl 3087
law 3097
subst 3096 55 1 1578 3098
subst 3089 3090 2914 3095 3099
= 3084 3087
spec 2385 51 2386
spec 3101 1 3102
subst 3086 3087 2914 3100 3103
= 2656 64
refl 2659
law 3106
subst 3105 931 1022 1040 3107
subst 3083 3084 2914 3104 3108
refl 3080
law 3110
subst 3082 2659 2914 3109 3111
+ 1 2656
= 2670 3113
= 2669 1
+ 51 2673
+ 51 3116
+ 51 3117
+ 51 3118
+ 3119 64
+ 51 2692
+ 51 3121
+ 51 3122
+ 51 3123
+ 3124 2691
= 3125 1
+ 3118 64
+ 51 3127
+ 3123 2691
+ 51 3129
= 3130 941
= 3129 1
+ 3117 64
+ 51 3133
+ 3122 2691
+ 51 3135
= 3136 941
= 3135 1
+ 3116 64
+ 51 3139
+ 3121 2691
+ 51 3141
= 3142 941
= 3141 1
+ 2673 64
+ 51 3145
+ 2692 2691
+ 51 3147
= 3148 941
= 3147 1
+ 5 2812
+ 17 2691
+ 17 3152
= 3153 25
refl 3151
law 3155
subst 3154 2812 2790 2813 3156
spec 3019 64 3025
subst 3150 3151 2791 3157 3158
subst 3150 2791 2674 2802 3159
refl 3146
law 3161
subst 3149 3145 2674 3160 3162
+ 3121 1
+ 51 3017
= 3164 3165
spec 965 2673 966
spec 3166 64 3167
subst 3144 3146 2910 3163 3168
refl 3140
law 3170
subst 3143 3139 2910 3169 3171
+ 3122 1
+ 51 3164
= 3173 3174
spec 965 3116 966
spec 3175 64 3176
subst 3138 3140 2911 3172 3177
refl 3134
law 3179
subst 3137 3133 2911 3178 3180
+ 3123 1
+ 51 3173
= 3182 3183
spec 965 3117 966
spec 3184 64 3185
subst 3132 3134 2912 3181 3186
refl 3128
law 3188
subst 3131 3127 2912 3187 3189
+ 3124 1
+ 51 3182
= 3191 3192
spec 965 3118 966
spec 3193 64 3194
subst 3126 3128 2913 3190 3195
+ 3119 59
+ 3124 69
= 3198 3191
refl 3197
law 3200
subst 3199 59 64 2823 3201
= 2669 2827
= 2668 1
+ 51 1022
+ 51 3205
+ 3206 2673
+ 3206 2692
= 3208 1
+ 3205 2673
+ 51 3210
+ 3205 2692
+ 51 3212
= 3213 941
= 3212 1
+ 1022 2673
+ 51 3216
+ 1022 2692
+ 51 3218
= 3219 941
spec 1024 2673 1025
refl 3217
law 3222
subst 3220 3216 3117 3221 3223
+ 3205 1
+ 51 1023
= 3225 3226
spec 965 1022 966
spec 3227 2673 3228
subst 3215 3217 3118 3224 3229
refl 3211
law 3231
subst 3214 3210 3118 3230 3232
+ 3206 1
+ 51 3225
= 3234 3235
spec 965 3205 966
spec 3236 2673 3237
subst 3209 3211 3119 3233 3238
+ 3206 2656
+ 3206 2667
= 3241 3234
= 2667 1
* 1022 17
= 3244 1
* 51 17
+ 3246 3246
= 3247 1
+ 17 3246
= 3249 25
spec 56 5 751
refl 3091
law 3252
subst 3250 1572 5 3251 3253
+ 1 3246
= 3247 3255
refl 3088
law 3257
subst 3256 1572 5 3251 3258
subst 3248 3091 2673 3254 3259
spec 3101 5 3102
subst 3245 3088 2673 3260 3261
= 2667 2820
refl 2656
law 3264
subst 3263 931 1022 1040 3265
subst 3243 3085 2673 3262 3266
refl 3240
law 3268
subst 3242 2656 2673 3267 3269
+ 1 2667
= 2668 3271
= 2655 1
+ 3205 51
= 3274 1
+ 1022 51
+ 51 3276
= 3277 941
spec 1024 51 1025
refl 3277
law 3280
subst 3278 3276 3205 3279 3281
spec 3227 51 3228
subst 3275 3277 3206 3282 3283
s 3205
= 1 3274
+ 3205 0
s 3287
= 3288 129
add0 3205
law 3290
refl 3288
law 3292
subst 3289 3287 3205 3291 3293
addS 3205 0
law 3295
subst 3275 3288 3285 3294 3296
refl 3274
law 3298
subst 3286 3274 3285 3297 3299
= 2655 129
= 2654 1
s 1022
= 1 3276
= 3276 1
+ 1022 0
s 3306
= 3307 129
add0 1022
law 3309
refl 3307
law 3311
subst 3308 3306 1022 3310 3312
addS 1022 0
law 3314
subst 3305 3307 3303 3313 3315
refl 3276
law 3317
subst 3304 3276 3303 3316 3318
= 2654 129
refl 2654
law 3321
subst 3320 931 1022 1040 3322
subst 3302 3303 3276 3319 3323
subst 3302 3276 3205 3279 3324
refl 2655
law 3326
subst 3301 2654 3205 3325 3327
subst 3273 3285 3274 3300 3328
subst 3273 3274 3206 3284 3329
refl 2657
law 3331
subst 3272 2655 3206 3330 3332
subst 3204 3240 3207 3270 3333
subst 3204 3207 3119 3239 3334
refl 2658
law 3336
subst 3203 2657 3119 3335 3337
subst 3115 3197 3120 3202 3338
subst 3115 3120 2913 3196 3339
refl 2660
law 3341
subst 3114 2658 2913 3340 3342
subst 2909 3080 2915 3112 3343
subst 2909 2915 2680 3079 3344
refl 2906
law 3346
subst 2908 2660 2680 3345 3347
+ 1 2670
= 2671 3349
= 537 1
= 537 2
= 536 1
= 536 2290
refl 2652
law 3355
subst 3354 1069 0 1089 3356
subst 3353 2284 157 2289 3357
subst 3353 157 0 758 3358
refl 2653
law 3360
subst 3352 2652 0 3359 3361
subst 3351 157 0 758 3362
refl 2661
law 3364
subst 3350 2653 0 3363 3365
subst 2672 2906 2683 3348 3366
subst 2672 2683 2680 2684 3367
subst 2672 2680 2664 2905 3368
mp 2665 2666 3369
intro 3370
intro 3371
mp 553 2651 3372
intro 3373
mp 556 751 3374
+ 2245 1069
+ 0 3376
+ 149 2662
+ 0 3378
= 3377 3379
s 561
+ 3381 1
= 3382 558
imp 3383 83
all 3384
imp 3385 83
+ 2457 1660
+ 0 3387
s 3388
+ 3389 1
= 3390 5
imp 3391 83
all 3392
imp 3393 83
= 561 1
imp 3395 83
imp 3394 3396
spec 125 3377 751
spec 3397 3379 3398
s 3377
+ 2654 2656
+ 3401 59
+ 3402 2659
+ 3400 3403
= 3404 3379
spec 3384 3403 751
+ 2654 2667
+ 3407 69
+ 3408 2656
+ 3381 3409
= 3410 1
= 1 558
= 558 1
= 558 2
= 557 1
+ 0 2662
+ 0 539
= 3417 2
refl 3416
law 3419
subst 3418 2662 2680 2895 3420
+ 1 539
= 557 3422
refl 3378
law 3424
subst 3423 149 0 788 3425
subst 3415 3416 2683 3421 3426
subst 3415 2683 2680 2684 3427
refl 3379
law 3429
subst 3414 3378 2680 3428 3430
subst 3413 2683 2680 2684 3431
subst 3412 3379 2680 3432 3430
+ 51 3403
+ 51 3409
= 3435 941
= 3409 1
+ 2912 2659
+ 2918 2656
= 3439 3065
refl 3438
law 3441
subst 3440 2659 2914 3109 3442
= 3409 3113
= 3408 1
+ 3118 59
+ 3123 69
= 3447 3182
refl 3446
law 3449
subst 3448 59 64 2823 3450
= 3408 2827
= 3407 1
+ 3205 2656
+ 3205 2667
= 3455 3225
refl 3454
law 3457
subst 3456 2656 2673 3267 3458
= 3407 3271
refl 3401
law 3461
subst 3460 2654 3205 3325 3462
subst 3453 3454 3210 3459 3463
subst 3453 3210 3118 3230 3464
refl 3402
law 3466
subst 3452 3401 3118 3465 3467
subst 3445 3446 3127 3451 3468
subst 3445 3127 2912 3187 3469
refl 3403
law 3471
subst 3444 3402 2912 3470 3472
subst 3437 3438 2922 3443 3473
subst 3437 2922 2679 3070 3474
refl 3434
law 3476
subst 3436 3403 2679 3475 3477
+ 1 3409
= 3410 3479
= 3381 129
= 561 2
= 560 1
= 560 1151
refl 3376
law 3485
subst 3484 2245 0 2269 3486
subst 3483 1145 157 1150 3487
subst 3483 157 0 758 3488
refl 3377
law 3490
subst 3482 3376 0 3489 3491
subst 3395 157 0 758 3492
refl 3400
law 3494
subst 3481 3377 0 3493 3495
refl 3404
law 3497
subst 3480 3400 51 3496 3498
subst 3411 3434 2680 3478 3499
subst 3411 2680 3379 3433 3500
mp 3405 3406 3501
intro 3502
mp 3386 3399 3503
+ 3388 1
= 3505 5
imp 3506 83
all 3507
imp 3508 83
= 8 3388
imp 3510 83
all 3511
imp 3512 83
imp 3513 3395
imp 3509 3514
spec 146 3377 751
spec 3515 3379 3516
= 650 3381
imp 3518 83
all 3519
imp 3520 83
= 3505 3389
imp 3522 83
all 3523
imp 3524 83
imp 3394 3509
imp 3525 3526
+ 2550 1752
+ 0 3528
+ 3529 1
= 3530 17
imp 3531 83
all 3532
imp 3533 83
= 3530 5
imp 3535 83
all 3536
imp 3537 83
imp 92 3538
imp 3534 3539
all 3540
spec 109 3377 751
spec 3541 3400 3542
spec 3527 3379 3543
spec 86 3377 751
mp 3521 3544 3545
mp 3386 3546 3503
mp 654 3517 3547
mp 565 3548 751
mp 3380 3504 3549
intro 3550
mp 565 3551 751
intro 3552
dne 3553
intro 3554
mp 572 751 3555
mp 569 751 2616
intro 3557
dne 3558
mp 486 2613 3559
intro 3560
mp 566 751 1816
intro 3562
dne 3563
mp 260 1813 3564
intro 3565
mp 567 3566 751
intro 3567
dne 3568
intro 3569
mp 568 751 3570
mp 570 3561 3571
intro 3572
mp 571 3573 751
intro 3574
dne 3575
intro 3576
mp 573 3556 3577
intro 3578
mp 576 751 3579
= 939 234
spec 591 938 751
subst 2140 1550 234 2597 2229
mp 3581 3582 3583
intro 3584
mp 593 751 3585
mp 162 3586 770
intro 3587
intro 3588
intro 3589
mp 597 751 3590
+ 2250 0
= 3592 2247
spec 579 0 751
+ 468 0
= 3595 1
= 1 465
subst 3597 2247 0 2300 2298
= 3595 762
refl 3592
law 3600
subst 3599 2250 0 2278 3601
subst 3596 157 0 758 3602
subst 3596 0 2247 3598 3603
mp 3593 3594 3604
intro 3605
intro 3606
mp 598 3591 3607
intro 3608
mp 601 751 3609
= 2324 2328
s 496
+ 3612 1
= 3613 500
imp 3614 83
all 3615
imp 3616 83
+ 148 2457
+ 0 3618
s 3619
+ 3620 1
= 3621 5
imp 3622 83
all 3623
imp 3624 83
imp 2421 83
imp 3625 3626
spec 125 2324 751
spec 3627 2328 3628
s 2324
+ 3630 950
= 3631 2328
spec 3615 950 751
+ 3612 2147
= 3634 1
= 3634 2499
= 3612 129
refl 3630
law 3638
subst 3637 2324 0 2433 3639
refl 3631
law 3641
subst 3636 3630 51 3640 3642
subst 3635 1550 2328 2419 3643
mp 3632 3633 3644
intro 3645
mp 3617 3629 3646
+ 3619 1
= 3648 5
imp 3649 83
all 3650
imp 3651 83
= 8 3619
imp 3653 83
all 3654
imp 3655 83
imp 3656 2421
imp 3652 3657
spec 146 2324 751
spec 3658 2328 3659
= 497 3612
imp 3661 83
all 3662
imp 3663 83
= 3648 3620
imp 3665 83
all 3666
imp 3667 83
imp 3625 3652
imp 3668 3669
+ 148 2550
+ 0 3671
+ 3672 1
= 3673 17
imp 3674 83
all 3675
imp 3676 83
= 3673 5
imp 3678 83
all 3679
imp 3680 83
imp 92 3681
imp 3677 3682
all 3683
spec 109 2324 751
spec 3684 3630 3685
spec 3670 2328 3686
spec 86 2324 751
mp 3664 3687 3688
mp 3617 3689 3646
mp 504 3660 3690
mp 606 3691 751
mp 3611 3647 3692
intro 3693
mp 606 3694 751
intro 3695
dne 3696
intro 3697
mp 613 751 3698
mp 610 751 1476
intro 3700
dne 3701
mp 177 1473 3702
intro 3703
= 157 225
= 1408 473
imp 3706 83
all 3707
imp 3708 83
spec 1419 225 1420
= 1796 225
spec 3707 950 751
subst 2589 1550 225 2209 2601
mp 3711 3712 3713
intro 3714
mp 3709 3710 3715
spec 1448 225 1449
spec 1456 225 1465
mp 1454 3718 1467
mp 3709 3719 3715
mp 477 3717 3720
mp 586 3721 751
mp 3705 3716 3722
intro 3723
mp 586 751 751
intro 3725
intro 3726
mp 607 751 3727
intro 3728
dne 3729
mp 586 3724 3730
intro 3731
mp 608 3732 751
intro 3733
dne 3734
intro 3735
mp 609 751 3736
mp 611 3704 3737
intro 3738
mp 612 3739 751
intro 3740
dne 3741
intro 3742
mp 614 3699 3743
intro 3744
mp 617 751 3745
mp 206 3586 888
intro 3747
intro 3748
intro 3749
mp 629 751 3750
+ 2447 938
= 3752 2449
spec 620 938 751
+ 520 2138
= 3755 1
= 3755 2223
refl 3752
law 3758
subst 3757 2447 0 2513 3759
subst 3756 1019 2143 2222 3760
subst 3756 2143 1550 2144 3761
subst 3756 1550 2449 2498 3762
mp 3753 3754 3763
intro 3764
intro 3765
mp 630 3751 3766
intro 3767
mp 633 751 3768
= 2653 2664
s 537
+ 3771 1
= 3772 541
imp 3773 83
all 3774
imp 3775 83
+ 1660 2457
+ 0 3777
s 3778
+ 3779 1
= 3780 5
imp 3781 83
all 3782
imp 3783 83
imp 3351 83
imp 3784 3785
spec 125 2653 751
spec 3786 2664 3787
s 2653
+ 3789 3403
= 3790 2664
spec 3774 3403 751
+ 3771 3409
= 3793 1
= 3793 3479
= 3771 129
refl 3789
law 3797
subst 3796 2653 0 3363 3798
refl 3790
law 3800
subst 3795 3789 51 3799 3801
subst 3794 3434 2680 3478 3802
subst 3794 2680 2664 2905 3803
mp 3791 3792 3804
intro 3805
mp 3776 3788 3806
+ 3778 1
= 3808 5
imp 3809 83
all 3810
imp 3811 83
= 8 3778
imp 3813 83
all 3814
imp 3815 83
imp 3816 3351
imp 3812 3817
spec 146 2653 751
spec 3818 2664 3819
= 538 3771
imp 3821 83
all 3822
imp 3823 83
= 3808 3779
imp 3825 83
all 3826
imp 3827 83
imp 3784 3812
imp 3828 3829
+ 1752 2550
+ 0 3831
+ 3832 1
= 3833 17
imp 3834 83
all 3835
imp 3836 83
= 3833 5
imp 3838 83
all 3839
imp 3840 83
imp 92 3841
imp 3837 3842
all 3843
spec 109 2653 751
spec 3844 3789 3845
spec 3830 2664 3846
spec 86 2653 751
mp 3824 3847 3848
mp 3776 3849 3806
mp 545 3820 3850
mp 638 3851 751
mp 3770 3807 3852
intro 3853
mp 638 3854 751
intro 3855
dne 3856
intro 3857
mp 645 751 3858
mp 642 751 2088
intro 3860
dne 3861
mp 239 2085 3862
intro 3863
mp 639 751 3727
intro 3865
dne 3866
mp 586 3724 3867
intro 3868
mp 640 3869 751
intro 3870
dne 3871
intro 3872
mp 641 751 3873
mp 643 3864 3874
intro 3875
mp 644 3876 751
intro 3877
dne 3878
intro 3879
mp 646 3859 3880
intro 3881
mp 649 751 3882
mp 268 3586 1128
intro 3884
intro 3885
intro 3886
mp 661 751 3887
+ 3377 2660
= 3889 3379
spec 652 2660 751
+ 561 2670
= 3892 1
= 3892 3349
refl 3889
law 3895
subst 3894 3377 0 3493 3896
subst 3893 2906 2683 3348 3897
subst 3893 2683 2680 2684 3898
subst 3893 2680 3379 3433 3899
mp 3890 3891 3900
intro 3901
intro 3902
mp 662 3888 3903
intro 3904
mp 665 3883 3905
intro 3906
mp 668 3769 3907
intro 3908
mp 671 3746 3909
intro 3910
mp 674 3610 3911
intro 3912
mp 677 3580 3913
intro 3914
mp 680 3375 3915
intro 3916
mp 683 2640 3917
intro 3918
mp 686 2445 3919
intro 3920
mp 689 2311 3921
intro 3922
mp 692 2135 3923
intro 3924
mp 695 2112 3925
intro 3926
mp 698 1976 3927
intro 3928
mp 701 1955 3929
intro 3930
mp 704 1859 3931
intro 3932
mp 707 1835 3933
intro 3934
mp 710 1648 3935
intro 3936
mp 713 1523 3937
intro 3938
mp 716 1299 3939
intro 3940
mp 719 1238 3941
intro 3942
mp 722 1174 3943
intro 3944
mp 725 1111 3945
intro 3946
mp 728 930 3947
intro 3948
mp 731 877 3949
intro 3950
mp 734 815 3951
intro 3952
gen 3953
gen 3954
intro 3955
= 118 17
imp 3957 83
all 3958
imp 3959 83
spec 115 5 751
+ 1750 1
= 3962 17
imp 3963 83
all 3964
imp 3965 83
= 3962 5
imp 3967 83
all 3968
imp 3969 83
imp 92 3970
imp 3966 3971
+ 2548 1
= 3973 17
imp 3974 83
all 3975
imp 3976 83
= 3973 5
imp 3978 83
all 3979
imp 3980 83
imp 92 3981
imp 3977 3982
all 3983
spec 109 6 751
spec 3984 1 3985
spec 3972 5 3986
= 17 1
imp 3988 83
imp 3989 3970
imp 105 3990
spec 138 5 751
spec 3991 1 3992
mp 92 3993 751
mp 123 3994 751
mp 122 3987 3995
mp 143 3996 751
mp 3960 3961 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
gen 4003
mp 147 3956 4004
intro 4005
spec 134 1 751
mp 128 4007 751
= 3973 96
imp 4009 83
all 4010
imp 4011 83
spec 4010 1 751
+ 2548 5
= 4014 1
= 1 96
+ 2547 17
= 1 4017
refl 3020
law 4019
subst 4018 3020 17 751 4020
refl 17
law 4022
subst 4016 17 3020 4021 4023
+ 2547 1
= 4014 4025
= 1 17
refl 5
law 4028
subst 4027 5 129 751 4029
+ 1 96
+ 51 4031
+ 96 129
+ 2547 6
= 1 4034
= 4034 1
+ 96 941
+ 2547 950
= 4038 1
+ 51 97
+ 2547 5
+ 51 4041
= 4042 941
+ 1 2547
= 4025 4044
spec 15 96 751
spec 4045 1 4046
refl 4040
law 4048
subst 4043 97 4031 4047 4049
+ 2547 941
+ 51 4025
= 4051 4052
v n5
+ 4054 8
+ 4054 1
+ 5 4056
= 4055 4057
all 4058
spec 34 96 751
spec 4059 51 4060
spec 4053 1 4061
subst 4039 4040 4032 4050 4062
= 4034 4025
refl 4033
law 4065
subst 4064 129 941 1007 4066
subst 4036 4037 4032 4063 4067
subst 4035 4033 4032 4068 4066
+ 51 96
+ 4070 1
+ 51 2547
+ 4072 5
= 4073 1
+ 4072 1
= 4075 4052
spec 965 96 966
spec 4076 1 4077
subst 4074 4040 4032 4050 4078
= 4014 13
= 2548 1
+ 96 51
spec 4045 51 4046
+ 2547 51
= 1 4084
= 4084 1
+ 96 0
s 4087
+ 2547 0
s 4089
= 4090 129
add0 96
law 4092
refl 4088
law 4094
subst 4091 4087 96 4093 4095
addS 96 0
law 4097
subst 4086 4088 1750 4096 4098
refl 4082
law 4100
subst 4085 4082 1750 4099 4101
subst 4081 4082 4070 4083 4102
refl 3962
law 4104
subst 4080 1750 4070 4103 4105
subst 4015 4071 4032 4079 4106
subst 4015 4032 4033 4069 4107
subst 4026 129 5 4030 4108
subst 4015 3020 17 4024 4109
mp 3963 4013 4110
intro 4111
mp 4012 751 4112
intro 4113
gen 4114
mp 132 4008 4115
intro 4116
dne 4117
mp 3966 751 4118
intro 4119
= 96 1
= 96 97
= 1 5
refl 1
law 4124
subst 4123 1 0 751 4125
= 1 4087
add0 17
law 4128
refl 2185
law 4130
subst 4127 2185 17 4129 4131
subst 4122 0 1 4126 4132
subst 4121 25 5 751 4133
mp 37 751 4134
intro 4135
dne 4136
mp 3966 751 4137
intro 4138
mp 128 4120 4139
intro 4140
dne 4141
mp 3966 751 4142
intro 4143
gen 4144
mp 91 751 4145
intro 4146
dne 4147
intro 4148
intro 4149
gen 4150
gen 4151
mp 139 4006 4152
intro 4153
= 129 0
imp 4155 83
= 6 129
imp 4157 83
all 4158
imp 4159 83
imp 4156 4160
imp 134 4161
all 4162
= 0 0
imp 4164 83
= 0 129
imp 4166 83
all 4167
imp 4168 83
imp 4165 4169
ind 134
refl 0
law 4172
mp 4164 751 4173
intro 4174
dne 4175
intro 4176
mp 4170 4171 4177
= 129 129
spec 4158 1 751
refl 129
law 4181
mp 4179 4180 4182
intro 4183
intro 4184
intro 4185
gen 4186
mp 4163 4178 4187
mp 135 4154 4188
intro 4189
mp 122 3987 751
spec 94 1 751
spec 93 5 4192
subst 4027 5 1 751 4029
mp 4123 4193 4194
mp 143 4191 4195
mp 3960 3961 4196
intro 4197
intro 4198
gen 4199
gen 4200
mp 126 4190 4201
intro 4202
nz 1
law 4204
+ 5 129
= 4206 993
+ 1 6
= 4208 762
= 6 0
imp 4209 4210
+ 1 117
= 4212 13
= 117 5
imp 4213 4214
all 4215
spec 46 129 751
spec 4216 0 4217
spec 4211 5 4218
+ 17 6
= 4220 1
+ 117 5
= 4222 1
= 1 2185
refl 993
law 4225
subst 4224 993 5 2189 4226
subst 4223 5 993 4227 751
+ 51 13
= 1 4222
+ 2147 5
= 4231 1
+ 51 18
= 4233 941
refl 963
law 4235
subst 4234 8 13 3008 4236
spec 2161 1 2162
subst 4232 963 4229 4237 4238
= 4222 13
refl 7
law 4241
subst 4240 6 950 2199 4242
subst 4223 962 4229 4239 4243
subst 4230 7 4229 4244 4242
+ 17 950
= 4246 1
+ 17 941
= 4248 2160
spec 2799 51 2800
spec 4249 1 4250
subst 4247 963 4229 4237 4251
= 4220 25
refl 4206
law 4254
subst 4253 129 941 1007 4255
subst 4221 2735 4229 4252 4256
subst 4221 4229 7 4245 4257
subst 4221 7 993 4228 4258
mp 4207 4219 4259
mp 4155 4205 4260
mp 83 751 4261
intro 4262
gen 4263
mp 113 751 4264
intro 4265
dne 4266
intro 4267
gen 4268
mp 116 4203 4269
intro 4270
= 4025 17
imp 4272 83
all 4273
imp 4274 83
= 4056 96
imp 4276 83
all 4277
imp 4278 83
+ 2547 8
= 4280 17
spec 4277 8 751
+ 4054 18
= 4283 1
= 1 4041
refl 97
law 4286
subst 4285 97 17 751 4287
subst 4016 17 97 4288 4023
= 4283 13
= 1 2547
+ 4054 17
= 1 4292
refl 4041
law 4294
subst 4293 4041 96 751 4295
refl 96
law 4297
subst 4291 96 4041 4296 4298
+ 5 2547
+ 1 4300
+ 4041 1
+ 4292 5
= 1 4303
= 4303 1
+ 4300 1
+ 17 4054
+ 4307 5
= 4308 1
+ 5 4044
spec 32 2547 2992
+ 5 4025
+ 4054 5
+ 17 4313
= 4314 25
+ 1 4054
= 4056 4316
spec 15 2547 751
spec 4317 1 4318
refl 4312
law 4320
subst 4315 4025 4044 4319 4321
+ 4307 1
+ 17 4056
= 4323 4324
spec 3023 2547 3024
spec 4325 1 4326
subst 4309 4312 4310 4322 4327
subst 4309 4310 4301 4311 4328
= 4303 13
spec 4317 5 4318
refl 4302
law 4332
subst 4330 4041 4300 4331 4333
subst 4305 4306 4301 4329 4334
subst 4304 4302 4301 4335 4333
+ 2547 13
+ 4054 2983
= 4338 1
+ 1 4041
+ 5 4292
= 4341 8
refl 4340
law 4343
subst 4342 4041 4300 4331 4344
v n6
+ 4346 8
+ 4346 1
+ 5 4348
= 4347 4349
all 4350
spec 34 2547 751
spec 4351 1 4352
spec 4058 5 4353
subst 4339 4340 4301 4345 4354
= 4283 4056
refl 4280
law 4357
subst 4356 8 13 3008 4358
subst 4284 4337 4301 4355 4359
subst 4284 4301 4302 4336 4360
subst 4290 4041 96 4299 4361
subst 4284 97 17 4289 4362
mp 4281 4282 4363
intro 4364
mp 4279 751 4365
intro 4366
gen 4367
mp 100 751 4368
intro 4369
dne 4370
mp 4275 751 4371
intro 4372
gen 4373
mp 100 751 4374
intro 4375
dne 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
mp 110 4271 4382
intro 4383
= 993 1
spec 90 0 751
= 2185 1
subst 4387 5 1 751 2189
mp 4385 4386 4388
intro 4389
intro 4390
gen 4391
gen 4392
mp 95 4384 4393
intro 4394
= 826 129
spec 84 51 751
= 1 6
subst 4398 129 941 1007 4182
subst 991 941 129 4399 958
mp 4396 4397 4400
intro 4401
gen 4402
mp 87 4395 4403
intro 4404
+ 96 17
* 4406 5
= 4407 1
* 1 18
* 5 4406
= 4410 1
+ 2820 64
* 5 96
+ 4413 2691
= 4414 1
+ 70 64
+ 2837 2691
+ 2837 1
= 4417 4418
spec 66 1 751
spec 65 5 4420
refl 4416
law 4422
subst 4419 64 59 4421 4423
+ 1 2691
= 4414 4425
spec 65 17 4420
refl 4412
law 4428
subst 4426 2820 70 4427 4429
subst 4415 4416 77 4424 4430
* 5 97
+ 4413 59
= 4432 4433
spec 74 1 751
spec 73 17 4435
spec 4434 5 4436
subst 4411 4412 77 4431 4437
* 4406 1
* 1 4406
= 4439 4440
spec 66 18 751
spec 4441 1 4442
subst 4408 4409 77 4438 4443
gen 4444
gen 4445
gen 4446
mp 81 4405 4447
intro 4448
* 17 4206
* 17 129
+ 69 4451
= 4450 4452
imp 72 4453
all 4454
* 5 762
* 5 0
+ 59 4457
= 4456 4458
ind 72
* 17 993
= 4461 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4465 4466
* 17 0
= 1 4468
mul0 5
law 4470
refl 4457
law 4472
subst 4469 4457 0 4471 4473
refl 4464
law 4475
subst 4467 0 4457 4474 4476
= 1 4465
add0 59
law 4479
subst 4478 4464 59 4480 4476
subst 4463 4464 4458 4477 4481
= 4461 70
refl 4456
law 4484
subst 4483 762 1 997 4485
subst 4462 59 4458 4482 4486
mp 4459 4460 4487
* 96 4220
= 4489 1
* 17 9
s 18
* 96 4492
= 4493 1
+ 68 17
* 96 18
+ 4496 96
= 4497 1
+ 71 17
* 96 17
+ 4500 2837
+ 4501 96
= 4502 1
+ 70 17
+ 69 4504
+ 2837 96
+ 4500 4506
+ 4500 1
= 4507 4508
* 96 6
= 1 4510
mulS 17 1
law 4512
refl 4451
law 4514
subst 4511 4451 4504 4513 4515
refl 4505
law 4517
subst 4509 4504 4451 4516 4518
+ 4501 1
+ 4500 4418
= 4520 4521
* 2547 96
+ 4523 5
+ 4524 1
+ 4523 8
= 4525 4526
all 4527
spec 23 69 751
spec 4528 70 4529
spec 4522 17 4530
subst 4503 4505 4452 4519 4531
= 4497 4031
refl 4495
law 4534
subst 4533 68 71 751 4535
subst 4498 4499 4452 4532 4536
mulS 17 8
law 4538
subst 4494 4495 4452 4537 4539
= 4489 2838
addS 5 1
law 4542
refl 4450
law 4544
subst 4541 4206 9 4543 4545
subst 4490 4491 4452 4540 4546
intro 4547
gen 4548
mp 4455 4488 4549
gen 4550
gen 4551
mp 75 4449 4552
intro 4553
* 5 129
* 129 5
= 4555 4556
imp 65 4557
all 4558
= 2264 48
ind 65
= 4457 1
* 0 5
= 1 4563
spec 49 1 751
refl 48
law 4566
subst 4564 48 0 4565 4567
mul0 1
law 4569
subst 4562 0 48 4568 4570
mp 4560 4561 4571
* 17 6
= 4573 1
+ 59 5
+ 69 17
= 4576 1
* 6 17
= 1 4578
spec 62 1 751
spec 61 5 4580
refl 4556
law 4582
subst 4579 4556 2790 4581 4583
= 4576 42
refl 4575
law 4586
subst 4585 59 64 751 4587
subst 4577 2790 4556 4584 4588
mulS 5 1
law 4590
subst 4574 4575 4556 4589 4591
intro 4592
gen 4593
mp 4559 4572 4594
gen 4595
mp 67 4554 4596
intro 4597
* 6 129
+ 4555 129
= 4599 4600
imp 61 4601
all 4602
* 129 0
+ 2264 0
= 4604 4605
ind 61
* 6 0
= 4608 1
= 0 1
+ 4457 0
= 1 4611
add0 2264
law 4613
refl 4605
law 4615
subst 4612 4605 2264 4614 4616
= 1 4457
refl 2264
law 4619
subst 4618 2264 0 4570 4620
subst 4610 2264 4605 4617 4621
mul0 129
law 4623
subst 4609 0 4605 4622 4624
mp 4606 4607 4625
* 117 6
= 4627 1
+ 58 6
* 117 5
+ 4630 117
= 4631 1
+ 60 6
+ 69 5
+ 4634 117
= 4635 1
+ 60 5
s 4637
+ 4634 17
s 4639
= 4640 1
+ 4575 1
s 4642
+ 4576 5
s 4644
= 4645 1
+ 4575 129
+ 4576 6
= 4648 4208
= 1 4573
refl 4555
law 4651
subst 4650 4555 4575 4591 4652
refl 4647
law 4654
subst 4649 4575 4555 4653 4655
= 1 4648
addS 4575 1
law 4658
subst 4657 4647 4643 4659 4655
subst 4646 4647 4600 4656 4660
= 4640 129
+ 4634 1
+ 4466 5
= 4663 4664
+ 4500 5
+ 4666 1
+ 4508 5
= 4667 4668
all 4669
spec 29 59 751
spec 4670 1 4671
spec 4665 5 4672
refl 4638
law 4674
subst 4662 4637 4642 4673 4675
subst 4641 4643 4600 4661 4676
addS 60 5
law 4678
subst 4636 4638 4600 4677 4679
= 4631 4212
refl 4629
law 4682
subst 4681 58 60 751 4683
subst 4632 4633 4600 4680 4684
mulS 6 1
law 4686
subst 4628 4629 4600 4685 4687
intro 4688
gen 4689
mp 4603 4626 4690
gen 4691
mp 63 4598 4692
intro 4693
* 51 129
= 4695 129
imp 56 4696
all 4697
= 278 0
ind 56
mp 4699 4700 1197
* 51 6
= 4702 1
+ 55 51
+ 1572 51
= 4705 1
+ 55 0
s 4707
+ 1572 0
s 4709
= 4710 1
s 55
s 1572
= 4713 129
refl 4712
law 4715
subst 4714 55 1 751 4716
= 4710 129
add0 55
law 4719
refl 4708
law 4721
subst 4718 4707 55 4720 4722
subst 4711 4712 129 4717 4723
addS 55 0
law 4725
subst 4706 4708 129 4724 4726
mulS 51 1
law 4728
subst 4703 4704 129 4727 4729
intro 4730
gen 4731
mp 4698 4701 4732
mp 57 4694 4733
intro 4734
= 2361 1
+ 2264 1
+ 4457 5
= 4738 1
spec 3 1 751
= 4738 13
refl 4737
law 4742
subst 4741 2264 0 4570 4743
subst 4739 2 1 4740 4744
mulS 1 0
law 4746
subst 4736 4737 1 4745 4747
gen 4748
mp 54 4735 4749
intro 4750
* 0 129
= 4752 0
imp 49 4753
all 4754
= 149 0
ind 49
mp 4756 4757 788
* 0 6
= 4759 1
+ 48 0
+ 4563 0
= 4762 1
add0 48
law 4764
subst 4763 48 0 751 4765
mulS 0 1
law 4767
subst 4760 4761 0 4766 4768
intro 4769
gen 4770
mp 4755 4758 4771
mp 50 4751 4772
intro 4773
= 97 25
= 96 17
imp 4775 4776
= 4025 8
= 2547 5
imp 4778 4779
all 4780
spec 40 17 751
spec 4781 5 4782
spec 4777 1 4783
= 3020 1
+ 5 96
= 4786 1
spec 14 5 957
subst 4787 13 8 4788 751
= 97 4031
spec 15 17 751
spec 4790 1 4791
subst 4785 42 8 4789 4792
mp 36 4784 4793
intro 4794
gen 4795
gen 4796
gen 4797
mp 47 4774 4798
intro 4799
+ 17 129
= 4801 4206
imp 4802 37
imp 38 4803
all 4804
= 993 762
imp 4806 88
ind 38
subst 4387 762 1 997 751
subst 3988 993 1 4809 4227
intro 4810
mp 4807 4808 4811
s 25
= 4813 9
inj 25 8
law 4815
s 3020
= 4817 1
+ 96 6
= 4819 1
subst 4820 4206 9 4543 751
= 1 4819
addS 17 1
law 4823
refl 4801
law 4825
subst 4822 4801 4813 4824 4826
subst 4818 4801 9 4821 4827
mp 4814 4816 4828
mp 36 751 4829
intro 4830
intro 4831
gen 4832
mp 4805 4812 4833
gen 4834
gen 4835
mp 41 4800 4836
intro 4837
+ 96 18
= 4839 1
+ 4406 5
= 4841 1
+ 2983 1
+ 17 96
+ 4844 1
+ 17 97
= 4845 4846
spec 3023 17 3024
spec 4847 1 4848
= 4841 13
spec 4790 5 4791
refl 19
law 4852
subst 4850 18 2983 4851 4853
subst 4842 4843 31 4849 4854
= 1 4841
+ 4406 1
+ 96 25
= 4857 4858
= 4302 4280
all 4860
spec 23 17 751
spec 4861 5 4862
spec 4859 1 4863
subst 4856 19 20 4864 4853
subst 4840 19 31 4855 4865
gen 4866
gen 4867
gen 4868
mp 35 4838 4869
intro 4870
+ 17 13
+ 3020 17
= 1 4873
spec 4861 1 4862
spec 3022 5 4875
refl 26
law 4877
subst 4874 26 4872 4876 4878
= 4839 97
refl 20
law 4881
subst 4880 8 13 3008 4882
subst 4840 4872 26 4879 4883
subst 4842 20 26 4884 4864
gen 4885
gen 4886
gen 4887
mp 30 4871 4888
intro 4889
+ 18 129
+ 17 4206
= 4891 4892
imp 21 4893
all 4894
+ 8 0
+ 5 762
= 4896 4897
ind 21
+ 18 0
= 4900 1
= 18 25
= 1 993
refl 762
law 4904
subst 4903 762 1 997 4905
refl 8
law 4907
subst 4902 1 762 4906 4908
add0 8
law 4910
subst 4901 8 4897 4909 4911
mp 4898 4899 4912
+ 4406 6
= 4914 1
s 19
s 4841
= 4917 1
s 20
s 4839
= 4920 1
+ 17 9
+ 96 4492
= 4923 97
= 1 4220
subst 4925 4206 9 4543 4255
refl 4922
law 4927
subst 4924 9 4206 4926 4928
= 1 4923
addS 17 8
law 4931
subst 4930 4922 4919 4932 4928
subst 4921 4922 4892 4929 4933
= 4917 129
refl 4916
law 4936
subst 4935 19 20 751 4937
subst 4918 4919 4892 4934 4938
addS 18 1
law 4940
subst 4915 4916 4892 4939 4941
intro 4942
gen 4943
mp 4895 4913 4944
gen 4945
gen 4946
mp 24 4890 4947
intro 4948
+ 129 5
= 4206 4950
imp 14 4951
all 4952
= 762 2
ind 14
+ 0 5
= 1 4956
refl 2
law 4958
subst 4957 2 1 4740 4959
subst 4385 1 2 4960 997
mp 4954 4955 4961
= 4492 1
s 13
+ 6 17
= 1 4965
spec 11 1 751
spec 10 5 4967
refl 4950
law 4969
subst 4966 4950 4964 4968 4970
= 4492 129
refl 9
law 4973
subst 4972 8 13 751 4974
subst 4963 4964 4950 4971 4975
subst 4221 9 4950 4976 4543
intro 4977
gen 4978
mp 4953 4962 4979
gen 4980
mp 16 4949 4981
intro 4982
+ 6 129
s 4206
= 4984 4985
imp 10 4986
all 4987
+ 129 0
= 4989 992
ind 10
+ 6 0
= 4992 1
subst 4157 1 762 4906 4182
add0 129
law 4995
subst 4993 129 992 4994 4996
mp 4990 4991 4997
+ 117 6
= 4999 1
s 7
s 4222
= 5002 1
s 9
s 4492
= 5005 129
refl 5004
law 5007
subst 5006 9 4206 4926 5008
= 5002 129
refl 5001
law 5011
subst 5010 7 9 751 5012
subst 5003 5004 4985 5009 5013
addS 6 1
law 5015
subst 5000 5001 4985 5014 5016
intro 5017
gen 5018
mp 4988 4998 5019
gen 5020
mp 12 4983 5021
intro 5022
+ 0 129
= 5024 129
imp 3 5025
all 5026
= 157 0
ind 3
mp 5028 5029 758
+ 0 6
= 5031 1
s 2
s 4956
= 5034 129
refl 5033
law 5036
subst 5035 2 1 751 5037
addS 0 1
law 5039
subst 5032 5033 129 5038 5040
intro 5041
gen 5042
mp 5027 5030 5043
mp 4 5023 5044"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))))))) ∧ ((((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))))))))))))))))))))))))))))))))) :=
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
