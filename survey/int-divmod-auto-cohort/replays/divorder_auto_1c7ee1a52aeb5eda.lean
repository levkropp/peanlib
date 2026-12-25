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
  peanis_table% "v n6
z
+ 0 1
s 2
v n0
+ 3 4
v n5
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n7
v n4
v n1
* 14 15
* 6 4
+ 16 17
+ 13 18
* 6 15
* 14 4
+ 20 21
+ 0 22
= 19 23
v n2
v n3
+ 25 26
s 27
+ 28 4
+ 15 14
= 29 30
imp 31 9
all 32
imp 33 9
* 0 14
* 6 26
+ 35 36
+ 37 13
s 38
+ 39 4
* 6 14
* 0 26
+ 41 42
v n8
+ 43 44
= 40 45
imp 46 9
all 47
imp 48 9
imp 34 49
imp 49 34
imp 51 9
imp 50 52
imp 53 9
imp 24 54
imp 12 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 106 5
+ 140 1
= 141 18
imp 142 83
all 143
imp 144 83
imp 145 111
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 83
all 153
imp 154 83
imp 102 155
all 156
all 157
= 7 5
imp 159 83
all 160
imp 161 83
imp 162 83
all 163
= 151 5
imp 165 83
all 166
imp 167 83
imp 98 83
imp 168 169
all 170
all 171
= 1 0
imp 173 83
s 1
= 5 175
imp 176 83
all 177
imp 178 83
imp 174 179
all 180
imp 102 83
= 8 17
imp 183 83
all 184
imp 185 83
imp 182 186
all 187
all 188
imp 169 168
imp 102 190
all 191
all 192
imp 186 98
imp 102 194
all 195
all 196
= 8 0
imp 198 173
all 199
all 200
* 17 175
* 5 175
= 202 203
imp 204 37
imp 111 205
all 206
all 207
all 208
all 205
all 210
all 211
* 106 6
+ 213 1
* 17 6
= 214 215
imp 216 83
all 217
imp 218 83
imp 219 111
all 220
all 221
all 222
= 106 17
imp 224 83
* 5 106
* 1 17
+ 226 227
* 1 106
* 5 17
+ 229 230
= 228 231
imp 232 98
imp 225 233
all 234
all 235
all 236
all 237
s 106
+ 239 1
= 240 121
imp 241 83
all 242
imp 243 83
* 17 121
+ 245 226
+ 246 1
* 5 121
* 17 106
+ 248 249
= 247 250
imp 251 83
all 252
imp 253 83
imp 102 254
imp 244 255
all 256
all 257
all 258
all 259
imp 254 102
imp 244 261
all 262
all 263
all 264
all 265
s 246
+ 267 1
= 268 250
imp 269 83
all 270
imp 271 83
imp 168 272
imp 244 273
all 274
all 275
all 276
all 277
imp 272 168
imp 244 279
all 280
all 281
all 282
all 283
v n6
* 285 121
v n5
* 287 106
+ 286 288
v n7
+ 289 290
s 291
+ 292 1
* 287 121
* 285 106
+ 294 295
v n8
+ 296 297
= 293 298
imp 299 83
all 300
imp 301 83
+ 17 106
s 303
+ 304 1
+ 5 121
= 305 306
imp 307 83
all 308
imp 309 83
imp 302 310
imp 310 302
hyp
* 303 287
* 306 285
+ 314 315
s 316
+ 317 1
* 306 287
* 303 285
+ 319 320
= 318 321
imp 322 83
all 323
imp 324 83
* 290 287
+ 326 286
+ 327 297
s 328
+ 329 1
* 285 287
* 290 121
+ 331 332
v n9
+ 333 334
= 330 335
imp 336 83
all 337
imp 338 83
spec 337 1 313
* 287 17
* 285 5
+ 341 342
+ 297 343
* 344 0
* 285 17
* 287 5
+ 346 347
+ 290 348
* 349 51
+ 345 350
* 318 51
* 321 0
+ 352 353
+ 351 354
* 349 0
* 344 51
+ 356 357
* 321 51
* 318 0
+ 359 360
+ 358 361
= 355 362
+ 293 362
+ 298 362
= 364 365
+ 329 5
+ 367 1
+ 335 1
= 368 369
= 367 335
imp 370 371
* 297 285
+ 373 326
+ 374 334
s 375
+ 376 17
+ 377 1
= 378 8
= 377 5
imp 379 380
all 381
spec 40 293 313
spec 382 298 383
spec 372 362 384
mp 366 385 313
intro 386
* 290 106
+ 388 346
+ 297 389
* 390 0
* 290 17
+ 295 392
+ 334 393
* 394 51
+ 391 395
+ 17 287
* 397 285
+ 106 121
* 399 290
+ 398 400
* 401 51
* 399 285
* 397 290
+ 403 404
s 405
+ 406 5
* 407 0
+ 402 408
+ 396 409
+ 367 410
= 411 1
+ 298 355
+ 335 410
= 369 414
* 394 0
* 390 51
+ 416 417
* 407 51
* 401 0
+ 419 420
+ 418 421
= 1 422
refl 355
law 424
subst 423 355 362 313 425
refl 365
law 427
subst 415 362 355 426 428
* 5 287
* 5 285
* 17 287
* 17 285
* 106 287
* 106 285
* 121 287
* 121 285
+ 290 297
+ 437 438
+ 436 439
+ 435 440
+ 434 441
+ 433 442
+ 432 443
+ 431 444
+ 430 445
+ 1 446
+ 51 447
+ 335 422
= 1 449
= 449 1
+ 436 297
+ 435 452
+ 437 290
+ 434 454
+ 433 455
+ 432 456
+ 431 457
+ 430 458
+ 1 459
+ 51 460
+ 453 461
* 121 290
* 287 285
+ 464 334
+ 463 465
* 17 290
* 106 290
* 287 290
+ 469 297
+ 437 470
+ 468 471
+ 435 472
+ 467 473
+ 433 474
+ 5 475
+ 51 476
+ 466 477
= 478 1
+ 434 440
+ 433 480
+ 432 481
+ 431 482
+ 430 483
+ 1 484
+ 51 485
+ 435 486
+ 297 334
+ 469 488
+ 464 489
+ 437 490
+ 468 491
+ 435 492
+ 467 493
+ 433 494
+ 5 495
+ 51 496
+ 463 497
= 498 1
+ 435 485
+ 51 500
+ 463 496
+ 51 502
+ 51 1
= 503 504
= 502 1
+ 435 484
+ 1 507
+ 463 495
+ 5 509
= 510 8
= 509 1
+ 435 483
+ 430 513
+ 463 494
+ 433 515
+ 433 1
= 516 517
= 515 1
+ 435 482
+ 431 520
+ 463 493
+ 467 522
+ 467 1
= 523 524
= 522 1
+ 435 481
+ 432 527
+ 463 492
+ 435 529
+ 435 1
= 530 531
= 529 1
+ 435 480
+ 433 534
+ 463 491
+ 468 536
+ 468 1
= 537 538
+ 437 1
+ 463 540
+ 463 1
+ 437 542
= 541 543
* 287 297
+ 545 8
+ 545 1
+ 5 547
= 546 548
all 549
spec 34 435 313
spec 550 434 551
spec 544 440 552
refl 535
law 554
subst 539 534 442 553 555
+ 463 538
+ 468 542
= 557 558
spec 550 433 551
spec 559 480 560
subst 533 535 443 556 561
refl 528
law 563
subst 532 527 443 562 564
+ 463 531
+ 435 542
= 566 567
spec 550 432 551
spec 568 481 569
subst 526 528 444 565 570
refl 521
law 572
subst 525 520 444 571 573
+ 463 524
+ 467 542
= 575 576
spec 550 431 551
spec 577 482 578
subst 519 521 445 574 579
refl 514
law 581
subst 518 513 445 580 582
+ 463 517
+ 433 542
= 584 585
spec 550 430 551
spec 586 483 587
subst 512 514 446 583 588
refl 508
law 590
subst 511 507 446 589 591
+ 463 8
+ 5 542
= 593 594
spec 550 1 551
spec 595 484 596
subst 506 508 447 592 597
refl 501
law 599
subst 505 500 447 598 600
+ 463 504
+ 51 542
= 602 603
spec 550 51 551
spec 604 485 605
subst 499 501 448 601 606
+ 452 461
+ 435 608
+ 465 477
+ 463 610
= 611 542
= 610 1
+ 434 439
+ 433 614
+ 432 615
+ 431 616
+ 430 617
+ 1 618
+ 51 619
+ 436 620
+ 437 489
+ 468 622
+ 435 623
+ 467 624
+ 433 625
+ 5 626
+ 51 627
+ 464 628
= 629 1
+ 436 619
+ 51 631
+ 464 627
+ 51 633
= 634 504
= 633 1
+ 436 618
+ 1 637
+ 464 626
+ 5 639
= 640 8
= 639 1
+ 436 617
+ 430 643
+ 464 625
+ 433 645
= 646 517
= 645 1
+ 436 616
+ 431 649
+ 464 624
+ 467 651
= 652 524
= 651 1
+ 436 615
+ 432 655
+ 464 623
+ 435 657
= 658 531
= 657 1
+ 436 614
+ 433 661
+ 464 622
+ 468 663
= 664 538
+ 464 540
+ 464 1
+ 437 667
= 666 668
* 285 290
+ 670 8
+ 670 1
+ 5 672
= 671 673
all 674
spec 34 436 313
spec 675 434 676
spec 669 439 677
refl 662
law 679
subst 665 661 480 678 680
+ 464 538
+ 468 667
= 682 683
spec 675 433 676
spec 684 614 685
subst 660 662 481 681 686
refl 656
law 688
subst 659 655 481 687 689
+ 464 531
+ 435 667
= 691 692
spec 675 432 676
spec 693 615 694
subst 654 656 482 690 695
refl 650
law 697
subst 653 649 482 696 698
+ 464 524
+ 467 667
= 700 701
spec 675 431 676
spec 702 616 703
subst 648 650 483 699 704
refl 644
law 706
subst 647 643 483 705 707
+ 464 517
+ 433 667
= 709 710
spec 675 430 676
spec 711 617 712
subst 642 644 484 708 713
refl 638
law 715
subst 641 637 484 714 716
+ 464 8
+ 5 667
= 718 719
spec 675 1 676
spec 720 618 721
subst 636 638 485 717 722
refl 632
law 724
subst 635 631 485 723 725
+ 464 504
+ 51 667
= 727 728
spec 675 51 676
spec 729 619 730
subst 630 632 486 726 731
+ 297 461
+ 436 733
+ 334 477
+ 464 735
= 736 667
= 735 1
+ 297 460
+ 51 739
+ 334 476
+ 51 741
= 742 504
= 741 1
+ 297 459
+ 1 745
+ 334 475
+ 5 747
= 748 8
= 747 1
+ 297 458
+ 430 751
+ 334 474
+ 433 753
= 754 517
= 753 1
+ 297 457
+ 431 757
+ 334 473
+ 467 759
= 760 524
= 759 1
+ 297 456
+ 432 763
+ 334 472
+ 435 765
= 766 531
= 765 1
+ 297 455
+ 433 769
+ 334 471
+ 468 771
= 772 538
= 771 1
+ 297 454
+ 434 775
+ 334 470
+ 437 777
= 778 540
= 777 1
+ 297 290
+ 437 781
+ 334 297
+ 469 783
+ 469 1
= 784 785
+ 334 1
+ 1 334
= 787 788
spec 15 297 313
spec 789 290 790
refl 782
law 792
subst 786 781 438 791 793
+ 334 785
+ 469 787
= 795 796
v n10
+ 798 8
+ 798 1
+ 5 800
= 799 801
all 802
spec 34 297 313
spec 803 437 804
spec 797 290 805
subst 780 782 439 794 806
refl 776
law 808
subst 779 775 439 807 809
+ 334 540
+ 437 787
= 811 812
spec 803 434 804
spec 813 454 814
subst 774 776 614 810 815
refl 770
law 817
subst 773 769 614 816 818
+ 334 538
+ 468 787
= 820 821
spec 803 433 804
spec 822 455 823
subst 768 770 615 819 824
refl 764
law 826
subst 767 763 615 825 827
+ 334 531
+ 435 787
= 829 830
spec 803 432 804
spec 831 456 832
subst 762 764 616 828 833
refl 758
law 835
subst 761 757 616 834 836
+ 334 524
+ 467 787
= 838 839
spec 803 431 804
spec 840 457 841
subst 756 758 617 837 842
refl 752
law 844
subst 755 751 617 843 845
+ 334 517
+ 433 787
= 847 848
spec 803 430 804
spec 849 458 850
subst 750 752 618 846 851
refl 746
law 853
subst 749 745 618 852 854
+ 334 8
+ 5 787
= 856 857
spec 803 1 804
spec 858 459 859
subst 744 746 619 855 860
refl 740
law 862
subst 743 739 619 861 863
+ 334 504
+ 51 787
= 865 866
spec 803 51 804
spec 867 460 868
subst 738 740 620 864 869
refl 734
law 871
subst 737 733 620 870 872
+ 465 1
+ 464 787
= 874 875
+ 670 5
+ 877 1
= 878 671
all 879
spec 23 436 313
spec 880 297 881
spec 876 461 882
subst 613 734 621 873 883
subst 613 621 486 732 884
refl 609
law 886
subst 612 608 486 885 887
+ 466 1
+ 463 874
= 889 890
+ 545 5
+ 892 1
= 893 546
all 894
spec 23 435 313
spec 895 452 896
spec 891 461 897
subst 479 609 487 888 898
subst 479 487 448 607 899
+ 453 355
+ 466 422
= 902 889
= 422 1
+ 433 290
+ 430 905
+ 434 437
+ 432 907
+ 431 908
+ 1 909
+ 51 910
+ 906 911
+ 468 297
+ 433 913
+ 437 469
+ 435 915
+ 467 916
+ 5 917
+ 51 918
+ 914 919
= 920 1
+ 1 458
+ 51 922
+ 430 923
+ 5 474
+ 51 925
+ 433 926
= 927 1
+ 430 922
+ 51 929
+ 433 925
+ 51 931
= 932 504
+ 433 8
+ 5 517
= 934 935
+ 468 8
+ 5 538
= 937 938
all 939
spec 34 430 313
spec 940 1 941
spec 936 458 942
refl 930
law 944
subst 933 929 460 943 945
+ 433 504
+ 51 517
= 947 948
spec 940 51 941
spec 949 922 950
subst 928 930 461 946 951
+ 905 911
+ 430 953
+ 913 919
+ 433 955
= 956 517
= 955 1
+ 432 455
+ 431 959
+ 1 960
+ 51 961
+ 433 962
+ 435 471
+ 467 964
+ 5 965
+ 51 966
+ 468 967
= 968 1
+ 433 961
+ 51 970
+ 468 966
+ 51 972
= 973 504
= 972 1
+ 433 960
+ 1 976
+ 468 965
+ 5 978
= 979 8
= 978 1
+ 433 959
+ 431 982
+ 468 964
+ 467 984
= 985 524
+ 468 531
+ 435 538
= 987 988
* 121 297
+ 990 8
+ 990 1
+ 5 992
= 991 993
all 994
spec 34 433 313
spec 995 432 996
spec 989 455 997
refl 983
law 999
subst 986 982 457 998 1000
+ 468 524
+ 467 538
= 1002 1003
spec 995 431 996
spec 1004 959 1005
subst 981 983 458 1001 1006
refl 977
law 1008
subst 980 976 458 1007 1009
spec 995 1 996
spec 939 960 1011
subst 975 977 922 1010 1012
refl 971
law 1014
subst 974 970 922 1013 1015
+ 468 504
+ 51 538
= 1017 1018
spec 995 51 996
spec 1019 961 1020
subst 969 971 923 1016 1021
+ 290 911
+ 433 1023
+ 297 919
+ 468 1025
= 1026 538
= 1025 1
+ 290 910
+ 51 1029
+ 297 918
+ 51 1031
= 1032 504
= 1031 1
+ 290 909
+ 1 1035
+ 297 917
+ 5 1037
= 1038 8
= 1037 1
+ 290 908
+ 431 1041
+ 297 916
+ 467 1043
= 1044 524
= 1043 1
+ 290 907
+ 432 1047
+ 297 915
+ 435 1049
= 1050 531
= 1049 1
+ 290 437
+ 434 1053
+ 297 469
+ 437 1055
= 1056 540
+ 297 1
+ 1 297
= 1058 1059
spec 15 290 313
spec 1060 437 1061
refl 1054
law 1063
subst 1057 1053 454 1062 1064
+ 297 540
+ 437 1058
= 1066 1067
all 858
spec 34 290 313
spec 1069 434 1070
spec 1068 437 1071
subst 1052 1054 455 1065 1072
refl 1048
law 1074
subst 1051 1047 455 1073 1075
+ 297 531
+ 435 1058
= 1077 1078
spec 1069 432 1070
spec 1079 907 1080
subst 1046 1048 959 1076 1081
refl 1042
law 1083
subst 1045 1041 959 1082 1084
+ 297 524
+ 467 1058
= 1086 1087
spec 1069 431 1070
spec 1088 908 1089
subst 1040 1042 960 1085 1090
refl 1036
law 1092
subst 1039 1035 960 1091 1093
+ 297 8
+ 5 1058
= 1095 1096
spec 1069 1 1070
spec 1097 909 1098
subst 1034 1036 961 1094 1099
refl 1030
law 1101
subst 1033 1029 961 1100 1102
+ 297 504
+ 51 1058
= 1104 1105
spec 1069 51 1070
spec 1106 910 1107
subst 1028 1030 962 1103 1108
refl 1024
law 1110
subst 1027 1023 962 1109 1111
+ 913 1
+ 468 1058
= 1113 1114
+ 990 5
+ 1116 1
= 1117 991
all 1118
spec 23 433 313
spec 1119 290 1120
spec 1115 911 1121
subst 958 1024 963 1112 1122
subst 958 963 923 1022 1123
refl 954
law 1125
subst 957 953 923 1124 1126
+ 914 1
+ 433 1113
= 1128 1129
+ 468 5
+ 1131 1
= 1132 937
all 1133
spec 23 430 313
spec 1134 905 1135
spec 1130 911 1136
subst 921 954 924 1127 1137
subst 921 924 461 952 1138
+ 906 354
+ 914 421
= 1141 1128
= 421 1
+ 911 0
add0 911
law 1145
+ 911 353
+ 919 420
+ 919 1
= 1148 1149
= 420 1
+ 435 436
+ 433 1152
+ 430 1153
* 1154 0
mul0 1154
law 1156
* 1 0
= 420 1158
= 401 1
+ 430 436
+ 433 435
+ 1161 1162
+ 433 464
+ 468 463
+ 1164 1165
= 1166 1
+ 436 1162
+ 430 1168
+ 464 1165
+ 433 1170
= 1171 517
= 1170 1
+ 436 435
+ 433 1174
+ 464 463
+ 468 1176
= 1177 538
+ 1 464
= 667 1179
spec 15 436 313
spec 1180 435 1181
refl 1175
law 1183
subst 1178 1174 1152 1182 1184
spec 684 435 685
subst 1173 1175 1153 1185 1186
refl 1169
law 1188
subst 1172 1168 1153 1187 1189
+ 1164 1
= 1191 710
spec 1134 436 1135
spec 1192 1162 1193
subst 1167 1169 1154 1190 1194
+ 1161 320
+ 1164 400
= 1197 1191
* 399 1
* 106 1
* 121 1
+ 1200 1201
= 1199 1202
+ 121 5
* 1204 1
+ 1201 59
= 1205 1206
all 1207
spec 80 17 313
spec 1208 106 1209
spec 1203 285 1210
refl 1196
law 1212
subst 1198 320 1162 1211 1213
+ 1 400
= 401 1215
* 397 1
* 287 1
+ 70 1218
= 1217 1219
* 140 1
+ 1200 59
= 1221 1222
all 1223
spec 80 5 313
spec 1224 121 1225
spec 1220 287 1226
refl 321
law 1228
subst 1216 319 1161 1227 1229
subst 1160 1196 1163 1214 1230
subst 1160 1163 1154 1195 1231
refl 353
law 1233
subst 1159 321 1154 1232 1234
subst 1151 1155 0 1157 1235
refl 1147
law 1237
subst 1150 353 0 1236 1238
+ 1 420
= 421 1240
= 419 1
* 911 51
* 919 51
= 1244 1
* 51 51
* 910 51
+ 1246 1247
* 918 51
+ 1246 1249
= 1250 1
+ 51 1247
+ 51 1249
= 1253 504
= 1249 1
* 909 51
+ 52 1256
* 5 51
* 917 51
+ 1258 1259
= 1260 1
+ 1 1256
+ 5 1259
= 1263 8
= 1259 1
* 431 51
* 908 51
+ 1266 1267
* 467 51
* 916 51
+ 1269 1270
= 1271 1
+ 431 1267
+ 467 1270
= 1274 524
= 1270 1
* 432 51
* 907 51
+ 1277 1278
* 435 51
* 915 51
+ 1280 1281
= 1282 1
+ 432 1278
+ 435 1281
= 1285 531
= 1281 1
* 434 51
* 437 51
+ 1288 1289
* 469 51
+ 1289 1291
= 1292 1
+ 434 1289
+ 437 1291
= 1295 540
spec 53 437 313
refl 1294
law 1298
subst 1296 1289 437 1297 1299
+ 1 1291
= 1292 1301
spec 53 434 313
refl 1290
law 1304
subst 1302 1288 434 1303 1305
subst 1293 1294 907 1300 1306
* 915 1
* 437 1
* 469 1
+ 1309 1310
= 1308 1311
+ 469 5
* 1313 1
+ 1310 59
= 1314 1315
all 1316
spec 80 434 313
spec 1317 437 1318
spec 1312 51 1319
subst 1287 1290 907 1307 1320
refl 1284
law 1322
subst 1286 1278 907 1321 1323
+ 1 1281
= 1282 1325
spec 53 432 313
refl 1279
law 1328
subst 1326 1277 432 1327 1329
subst 1283 1284 908 1324 1330
* 916 1
* 435 1
+ 1333 1308
= 1332 1334
+ 463 5
* 1336 1
* 463 1
+ 1338 59
= 1337 1339
all 1340
spec 80 432 313
spec 1341 907 1342
spec 1335 51 1343
subst 1276 1279 908 1331 1344
refl 1273
law 1346
subst 1275 1267 908 1345 1347
+ 1 1270
= 1271 1349
spec 53 431 313
refl 1268
law 1352
subst 1350 1266 431 1351 1353
subst 1272 1273 909 1348 1354
* 917 1
* 467 1
+ 1357 1332
= 1356 1358
* 106 297
+ 1360 5
* 1361 1
* 1360 1
+ 1363 59
= 1362 1364
all 1365
spec 80 431 313
spec 1366 908 1367
spec 1359 51 1368
subst 1265 1268 909 1355 1369
refl 1262
law 1371
subst 1264 1256 909 1370 1372
+ 1 1259
= 1260 1374
spec 53 1 313
refl 1257
law 1377
subst 1375 52 1 1376 1378
subst 1261 1262 910 1373 1379
* 918 1
+ 59 1356
= 1381 1382
spec 80 1 313
spec 79 909 1384
spec 1383 51 1385
subst 1255 1257 910 1380 1386
refl 1252
law 1388
subst 1254 1247 910 1387 1389
+ 1 1249
= 1250 1391
spec 56 51 313
refl 1248
law 1394
subst 1392 1246 51 1393 1395
subst 1251 1252 911 1390 1396
* 919 1
+ 55 1381
= 1398 1399
+ 51 5
* 1401 1
+ 55 59
= 1402 1403
all 1404
spec 80 51 313
spec 1405 910 1406
spec 1400 51 1407
subst 1245 1248 911 1397 1408
= 419 52
= 407 1
+ 51 909
+ 1412 1
+ 51 917
+ 1414 5
= 1415 1
+ 909 1
+ 51 1417
+ 917 5
+ 51 1419
= 1420 504
= 1419 1
+ 1 908
+ 431 1423
+ 467 8
+ 5 524
= 1425 1426
+ 1360 8
+ 1360 1
+ 5 1429
= 1428 1430
all 1431
spec 34 431 313
spec 1432 1 1433
spec 1427 908 1434
+ 908 1
+ 431 1436
+ 916 5
+ 467 1438
= 1439 524
= 1438 1
+ 1 907
+ 432 1442
+ 435 8
+ 5 531
= 1444 1445
all 595
spec 34 432 313
spec 1447 1 1448
spec 1446 907 1449
+ 907 1
+ 432 1451
+ 915 5
+ 435 1453
= 1454 531
= 1453 1
+ 1 437
+ 434 1457
+ 437 8
+ 5 540
= 1459 1460
+ 469 8
+ 5 785
= 1462 1463
all 1464
spec 34 434 313
spec 1465 1 1466
spec 1461 437 1467
+ 434 540
+ 437 1313
= 1470 540
+ 1 469
= 785 1472
spec 15 437 313
spec 1473 1 1474
refl 1469
law 1476
subst 1471 540 1457 1475 1477
+ 915 1
+ 437 785
= 1479 1480
+ 1313 1
= 1482 1462
all 1483
spec 23 434 313
spec 1484 437 1485
spec 1481 1 1486
subst 1456 1469 1458 1478 1487
subst 1456 1458 1442 1468 1488
refl 1452
law 1490
subst 1455 1451 1442 1489 1491
+ 916 1
+ 435 1479
= 1493 1494
+ 1336 1
= 1496 593
all 1497
spec 23 432 313
spec 1498 907 1499
spec 1495 1 1500
subst 1441 1452 1443 1492 1501
subst 1441 1443 1423 1450 1502
refl 1437
law 1504
subst 1440 1436 1423 1503 1505
+ 917 1
+ 467 1493
= 1507 1508
+ 1361 1
= 1510 1428
all 1511
spec 23 431 313
spec 1512 908 1513
spec 1509 1 1514
subst 1422 1437 1424 1506 1515
subst 1422 1424 910 1435 1516
refl 1418
law 1518
subst 1421 1417 910 1517 1519
+ 1414 1
+ 51 1507
= 1521 1522
+ 1401 1
+ 51 8
= 1524 1525
all 1526
spec 23 51 313
spec 1527 909 1528
spec 1523 1 1529
subst 1416 1418 911 1520 1530
= 407 13
= 406 1
+ 909 51
+ 917 51
= 1535 1
+ 51 908
+ 431 1537
+ 467 504
+ 51 524
= 1539 1540
spec 1432 51 1433
spec 1541 908 1542
+ 908 51
+ 431 1544
+ 916 51
+ 467 1546
= 1547 524
= 1546 1
+ 51 907
+ 432 1550
+ 435 504
+ 51 531
= 1552 1553
spec 1447 51 1448
spec 1554 907 1555
+ 907 51
+ 432 1557
+ 915 51
+ 435 1559
= 1560 531
= 1559 1
+ 51 437
+ 434 1563
+ 437 504
+ 51 540
= 1565 1566
spec 1465 51 1466
spec 1567 437 1568
+ 437 51
+ 434 1570
+ 469 51
+ 437 1572
= 1573 540
spec 1473 51 1474
refl 1571
law 1576
subst 1574 1570 1563 1575 1577
spec 1481 51 1486
subst 1562 1571 1564 1578 1579
subst 1562 1564 1550 1569 1580
refl 1558
law 1582
subst 1561 1557 1550 1581 1583
spec 1495 51 1500
subst 1549 1558 1551 1584 1585
subst 1549 1551 1537 1556 1586
refl 1545
law 1588
subst 1548 1544 1537 1587 1589
spec 1509 51 1514
subst 1536 1545 1538 1590 1591
subst 1536 1538 1412 1543 1592
s 909
= 1 1535
+ 909 0
s 1596
+ 917 0
s 1598
= 1599 175
add0 909
law 1601
refl 1597
law 1603
subst 1600 1596 909 1602 1604
addS 909 0
law 1606
subst 1536 1597 1594 1605 1607
refl 1534
law 1609
subst 1595 1534 1594 1608 1610
= 406 175
= 405 1
+ 432 434
+ 431 437
+ 1614 1615
+ 435 437
+ 467 469
+ 1617 1618
= 1619 1
+ 431 907
+ 432 1621
+ 435 524
+ 467 531
= 1623 1624
spec 1447 431 1448
spec 1625 907 1626
+ 434 1615
+ 432 1628
+ 437 1618
+ 435 1630
= 1631 531
+ 437 524
+ 467 540
= 1633 1634
spec 1465 431 1466
spec 1635 437 1636
refl 1629
law 1638
subst 1632 1628 1621 1637 1639
+ 1617 1
+ 435 540
= 1641 1642
spec 1498 434 1499
spec 1643 1615 1644
subst 1620 1629 1622 1640 1645
subst 1620 1622 909 1627 1646
+ 1614 315
+ 1617 404
= 1649 1641
spec 1220 285 1226
refl 1648
law 1652
subst 1650 315 1615 1651 1653
+ 1 404
= 405 1655
spec 1203 287 1210
refl 316
law 1658
subst 1656 314 1614 1657 1659
subst 1613 1648 1616 1654 1660
subst 1613 1616 909 1647 1661
refl 317
law 1663
subst 1612 316 909 1662 1664
subst 1533 1594 1534 1611 1665
subst 1533 1534 1412 1593 1666
refl 318
law 1668
subst 1532 317 1412 1667 1669
subst 1411 1413 911 1531 1670
refl 352
law 1672
subst 1410 318 911 1671 1673
subst 1242 1243 911 1409 1674
refl 354
law 1676
subst 1241 352 911 1675 1677
subst 1143 1147 1144 1239 1678
subst 1143 1144 911 1146 1679
refl 1140
law 1681
subst 1142 354 911 1680 1682
+ 1 421
= 422 1684
= 418 1
+ 0 906
spec 3 906 313
+ 0 350
+ 0 417
= 1690 2
= 417 1
* 906 51
* 914 51
= 1694 1
* 430 51
* 905 51
+ 1696 1697
* 433 51
* 913 51
+ 1699 1700
= 1701 1
+ 430 1697
+ 433 1700
= 1704 517
= 1700 1
* 290 51
+ 1699 1707
* 468 51
* 297 51
+ 1709 1710
= 1711 1
+ 433 1707
+ 468 1710
= 1714 538
spec 53 290 313
refl 1713
law 1717
subst 1715 1707 290 1716 1718
+ 1 1710
= 1711 1720
spec 53 433 313
refl 1708
law 1723
subst 1721 1699 433 1722 1724
subst 1712 1713 905 1719 1725
* 913 1
* 468 1
* 297 1
+ 1728 1729
= 1727 1730
* 1116 1
* 990 1
+ 1733 59
= 1732 1734
all 1735
spec 80 433 313
spec 1736 290 1737
spec 1731 51 1738
subst 1706 1708 905 1726 1739
refl 1703
law 1741
subst 1705 1697 905 1740 1742
+ 1 1700
= 1701 1744
spec 53 430 313
refl 1698
law 1747
subst 1745 1696 430 1746 1748
subst 1702 1703 906 1743 1749
* 914 1
* 433 1
+ 1752 1727
= 1751 1753
* 1131 1
+ 1728 59
= 1755 1756
all 1757
spec 80 430 313
spec 1758 905 1759
spec 1754 51 1760
subst 1695 1698 906 1750 1761
= 417 52
= 390 1
+ 430 433
+ 290 1765
+ 433 468
+ 297 1767
= 1768 1
+ 290 433
+ 430 1770
+ 297 468
+ 433 1772
= 1773 517
spec 1060 433 1061
refl 1771
law 1776
subst 1774 1770 905 1775 1777
+ 297 517
+ 433 1058
= 1779 1780
spec 1069 430 1070
spec 1781 433 1782
subst 1769 1771 906 1778 1783
= 390 1058
= 389 1
+ 433 430
+ 1 468
= 538 1788
spec 15 433 313
spec 1789 430 1790
+ 433 347
+ 468 346
= 1793 538
* 285 1
* 1 285
= 1795 1796
spec 66 287 313
spec 1797 5 1798
refl 1792
law 1800
subst 1794 347 430 1799 1801
+ 1 346
= 389 1803
* 290 1
* 1 290
= 1805 1806
spec 66 285 313
spec 1807 17 1808
refl 348
law 1810
subst 1804 346 433 1809 1811
subst 1786 1792 1787 1802 1812
subst 1786 1787 1765 1791 1813
refl 349
law 1815
subst 1785 348 1765 1814 1816
subst 1764 1766 906 1784 1817
refl 350
law 1819
subst 1763 349 906 1818 1820
subst 1692 1693 906 1762 1821
refl 1689
law 1823
subst 1691 350 906 1822 1824
+ 1 417
= 418 1826
= 416 1
+ 432 297
+ 431 1829
* 1830 0
mul0 1830
law 1832
= 416 1158
= 394 1
+ 431 432
+ 297 1836
+ 467 435
+ 334 1838
= 1839 1
+ 297 432
+ 431 1841
+ 334 435
+ 467 1843
= 1844 524
spec 789 432 790
refl 1842
law 1847
subst 1845 1841 1829 1846 1848
spec 840 432 841
subst 1840 1842 1830 1849 1850
= 394 787
= 393 1
+ 432 431
+ 1 435
= 531 1855
spec 15 432 313
spec 1856 431 1857
+ 432 342
+ 435 392
= 1860 531
spec 1807 5 1808
refl 1859
law 1863
subst 1861 342 431 1862 1864
+ 1 392
= 393 1866
spec 1797 17 1798
refl 343
law 1869
subst 1867 341 432 1868 1870
subst 1853 1859 1854 1865 1871
subst 1853 1854 1836 1858 1872
refl 344
law 1874
subst 1852 343 1836 1873 1875
subst 1835 1837 1830 1851 1876
refl 345
law 1878
subst 1834 344 1830 1877 1879
subst 1828 1831 0 1833 1880
refl 351
law 1882
subst 1827 345 0 1881 1883
subst 1686 1689 1687 1825 1884
subst 1686 1687 906 1688 1885
subst 1685 351 906 1886 425
subst 904 1140 912 1683 1887
subst 904 912 461 1139 1888
refl 901
law 1890
subst 903 355 461 1889 1891
+ 1 422
= 449 1893
= 335 1
+ 1152 297
+ 463 464
+ 1897 1
+ 463 667
= 1898 1899
spec 895 436 896
spec 1900 297 1901
= 335 788
= 333 1
+ 436 295
+ 464 332
= 1906 667
spec 1807 106 1808
refl 1905
law 1909
subst 1907 295 435 1908 1910
+ 1 332
= 333 1912
spec 1797 121 1798
refl 296
law 1915
subst 1913 294 436 1914 1916
subst 1904 1905 1174 1911 1917
subst 1904 1174 1152 1182 1918
refl 298
law 1920
subst 1903 296 1152 1919 1921
subst 1895 1896 453 1902 1922
refl 413
law 1924
subst 1894 298 453 1923 1925
subst 451 901 462 1892 1926
subst 451 462 448 900 1927
subst 450 413 448 1928 1925
+ 1 455
+ 51 1930
+ 433 453
+ 432 1932
+ 431 1933
+ 430 1934
+ 1931 1935
+ 5 471
+ 51 1937
+ 468 466
+ 435 1939
+ 467 1940
+ 433 1941
+ 1938 1942
= 1943 1
+ 1930 1935
+ 51 1945
+ 1937 1942
+ 51 1947
= 1948 504
= 1947 1
+ 455 1935
+ 1 1951
+ 471 1942
+ 5 1953
= 1954 8
= 1953 1
+ 433 441
+ 432 1957
+ 431 1958
+ 430 1959
+ 434 1960
+ 463 490
+ 468 1962
+ 435 1963
+ 467 1964
+ 433 1965
+ 437 1966
= 1967 1
+ 434 1959
+ 430 1969
+ 437 1965
+ 433 1971
= 1972 517
= 1971 1
+ 434 1958
+ 431 1975
+ 437 1964
+ 467 1977
= 1978 524
= 1977 1
+ 434 1957
+ 432 1981
+ 437 1963
+ 435 1983
= 1984 531
+ 437 538
+ 468 540
= 1986 1987
spec 1465 433 1466
spec 1988 441 1989
refl 1982
law 1991
subst 1985 1981 443 1990 1992
+ 437 531
= 1994 1642
spec 1465 432 1466
spec 1995 1957 1996
subst 1980 1982 444 1993 1997
refl 1976
law 1999
subst 1979 1975 444 1998 2000
spec 1635 1958 1636
subst 1974 1976 445 2001 2002
refl 1970
law 2004
subst 1973 1969 445 2003 2005
+ 437 517
+ 433 540
= 2007 2008
spec 1465 430 1466
spec 2009 1959 2010
subst 1968 1970 446 2006 2011
+ 454 1935
+ 434 2013
+ 470 1942
+ 437 2015
= 2016 540
= 2015 1
+ 436 438
+ 435 2019
+ 433 2020
+ 432 2021
+ 431 2022
+ 430 2023
+ 437 2024
+ 464 488
+ 463 2026
+ 468 2027
+ 435 2028
+ 467 2029
+ 433 2030
+ 469 2031
= 2032 1
+ 437 2023
+ 430 2034
+ 469 2030
+ 433 2036
= 2037 517
= 2036 1
+ 437 2022
+ 431 2040
+ 469 2029
+ 467 2042
= 2043 524
= 2042 1
+ 437 2021
+ 432 2046
+ 469 2028
+ 435 2048
= 2049 531
= 2048 1
+ 437 2020
+ 433 2052
+ 469 2027
+ 468 2054
= 2055 538
= 2054 1
+ 437 2019
+ 435 2058
+ 469 2026
+ 463 2060
= 2061 542
+ 469 667
+ 464 785
= 2063 2064
* 285 297
+ 2066 8
+ 2066 1
+ 5 2068
= 2067 2069
all 2070
spec 34 437 313
spec 2071 436 2072
spec 2065 438 2073
refl 2059
law 2075
subst 2062 2058 440 2074 2076
+ 469 542
+ 463 785
= 2078 2079
spec 2071 435 2072
spec 2080 2019 2081
subst 2057 2059 441 2077 2082
refl 2053
law 2084
subst 2056 2052 441 2083 2085
+ 469 538
+ 468 785
= 2087 2088
spec 2071 433 2072
spec 2089 2020 2090
subst 2051 2053 1957 2086 2091
refl 2047
law 2093
subst 2050 2046 1957 2092 2094
+ 469 531
+ 435 785
= 2096 2097
spec 2071 432 2072
spec 2098 2021 2099
subst 2045 2047 1958 2095 2100
refl 2041
law 2102
subst 2044 2040 1958 2101 2103
+ 469 524
+ 467 785
= 2105 2106
spec 2071 431 2072
spec 2107 2022 2108
subst 2039 2041 1959 2104 2109
refl 2035
law 2111
subst 2038 2034 1959 2110 2112
+ 469 517
+ 433 785
= 2114 2115
spec 2071 430 2072
spec 2116 2023 2117
subst 2033 2035 1960 2113 2118
+ 290 1935
+ 437 2120
+ 297 1942
+ 469 2122
= 2123 785
= 2122 1
+ 290 1934
+ 430 2126
+ 297 1941
+ 433 2128
= 2129 517
= 2128 1
+ 290 1933
+ 431 2132
+ 297 1940
+ 467 2134
= 2135 524
= 2134 1
+ 290 1932
+ 432 2138
+ 297 1939
+ 435 2140
= 2141 531
= 2140 1
+ 290 453
+ 433 2144
+ 297 466
+ 468 2146
= 2147 538
= 2146 1
+ 290 452
+ 435 2150
+ 297 465
+ 463 2152
= 2153 542
+ 297 667
+ 464 1058
= 2155 2156
spec 1069 436 1070
spec 2157 297 2158
refl 2151
law 2160
subst 2154 2150 2019 2159 2161
+ 297 542
+ 463 1058
= 2163 2164
spec 1069 435 1070
spec 2165 452 2166
subst 2149 2151 2020 2162 2167
refl 2145
law 2169
subst 2148 2144 2020 2168 2170
+ 297 538
= 2172 1114
spec 1069 433 1070
spec 2173 453 2174
subst 2143 2145 2021 2171 2175
refl 2139
law 2177
subst 2142 2138 2021 2176 2178
spec 1079 1932 1080
subst 2137 2139 2022 2179 2180
refl 2133
law 2182
subst 2136 2132 2022 2181 2183
spec 1088 1933 1089
subst 2131 2133 2023 2184 2185
refl 2127
law 2187
subst 2130 2126 2023 2186 2188
spec 1781 1934 1782
subst 2125 2127 2024 2189 2190
refl 2121
law 2192
subst 2124 2120 2024 2191 2193
+ 470 1
+ 469 1058
= 2195 2196
+ 2066 5
+ 2198 1
= 2199 2067
all 2200
spec 23 437 313
spec 2201 290 2202
spec 2197 1935 2203
subst 2018 2121 2025 2194 2204
subst 2018 2025 1960 2119 2205
refl 2014
law 2207
subst 2017 2013 1960 2206 2208
+ 471 1
+ 437 2195
= 2210 2211
spec 1484 454 1485
spec 2212 1935 2213
subst 1956 2014 1961 2209 2214
subst 1956 1961 446 2012 2215
refl 1952
law 2217
subst 1955 1951 446 2216 2218
+ 1937 1
+ 5 2210
= 2220 2221
spec 23 1 313
spec 22 455 2223
spec 2222 1935 2224
subst 1950 1952 447 2219 2225
refl 1946
law 2227
subst 1949 1945 447 2226 2228
+ 1938 1
+ 51 2220
= 2230 2231
spec 1527 1930 1528
spec 2232 1935 2233
subst 1944 1946 448 2229 2234
+ 1931 362
+ 1938 410
= 2237 2230
= 410 1
+ 1830 1154
+ 435 334
+ 467 2241
+ 468 1897
+ 433 2243
+ 2242 2244
= 2245 1
+ 430 1933
+ 431 2247
+ 467 517
+ 433 524
= 2249 2250
spec 1432 430 1433
spec 2251 1933 2252
+ 1829 1154
+ 431 2254
+ 2241 2244
+ 467 2256
= 2257 524
= 2256 1
+ 430 1932
+ 432 2260
+ 435 517
+ 433 531
= 2262 2263
spec 1447 430 1448
spec 2264 1932 2265
+ 297 1154
+ 432 2267
+ 334 2244
+ 435 2269
= 2270 531
= 2269 1
+ 297 1153
+ 430 2273
+ 334 2243
+ 433 2275
= 2276 517
= 2275 1
+ 297 1152
+ 433 2279
+ 334 1897
+ 468 2281
= 2282 538
= 2281 1
+ 297 436
+ 435 2285
+ 334 464
+ 463 2287
= 2288 542
spec 789 436 790
refl 2286
law 2291
subst 2289 2285 452 2290 2292
+ 334 542
+ 463 787
= 2294 2295
spec 803 435 804
spec 2296 436 2297
subst 2284 2286 453 2293 2298
refl 2280
law 2300
subst 2283 2279 453 2299 2301
spec 822 1152 823
subst 2278 2280 1932 2302 2303
refl 2274
law 2305
subst 2277 2273 1932 2304 2306
spec 849 1153 850
subst 2272 2274 2260 2307 2308
refl 2268
law 2310
subst 2271 2267 2260 2309 2311
+ 2241 1
= 2313 830
spec 1498 297 1499
spec 2314 1154 2315
subst 2259 2268 2261 2312 2316
subst 2259 2261 2247 2266 2317
refl 2255
law 2319
subst 2258 2254 2247 2318 2320
+ 2242 1
+ 467 2313
= 2322 2323
spec 1512 1829 1513
spec 2324 1154 2325
subst 2246 2255 2248 2321 2326
subst 2246 2248 1935 2253 2327
+ 1830 361
+ 2242 409
= 2330 2322
= 409 1
+ 1154 0
add0 1154
law 2334
+ 1154 360
+ 2244 408
+ 2244 1
= 2337 2338
= 408 1
* 911 0
mul0 911
law 2342
= 408 1158
refl 360
law 2345
subst 2344 318 911 1671 2346
subst 2340 2341 0 2343 2347
refl 2336
law 2349
subst 2339 360 0 2348 2350
+ 1 408
= 409 2352
= 402 1
* 1154 51
* 2244 51
= 2356 1
* 1153 51
+ 1696 2358
* 2243 51
+ 1699 2360
= 2361 1
+ 430 2358
+ 433 2360
= 2364 517
= 2360 1
* 1152 51
+ 1699 2367
* 1897 51
+ 1709 2369
= 2370 1
+ 433 2367
+ 468 2369
= 2373 538
= 2369 1
* 436 51
+ 1280 2376
* 463 51
* 464 51
+ 2378 2379
= 2380 1
+ 435 2376
+ 463 2379
= 2383 542
spec 53 436 313
refl 2382
law 2386
subst 2384 2376 436 2385 2387
+ 1 2379
= 2380 2389
spec 53 435 313
refl 2377
law 2392
subst 2390 1280 435 2391 2393
subst 2381 2382 1152 2388 2394
* 1897 1
* 464 1
+ 1338 2397
= 2396 2398
* 892 1
* 545 1
+ 2401 59
= 2400 2402
all 2403
spec 80 435 313
spec 2404 436 2405
spec 2399 51 2406
subst 2375 2377 1152 2395 2407
refl 2372
law 2409
subst 2374 2367 1152 2408 2410
+ 1 2369
= 2370 2412
refl 2368
law 2414
subst 2413 1699 433 1722 2415
subst 2371 2372 1153 2411 2416
* 2243 1
+ 1728 2396
= 2418 2419
spec 1736 1152 1737
spec 2420 51 2421
subst 2366 2368 1153 2417 2422
refl 2363
law 2424
subst 2365 2358 1153 2423 2425
+ 1 2360
= 2361 2427
refl 2359
law 2429
subst 2428 1696 430 1746 2430
subst 2362 2363 1154 2426 2431
* 2244 1
+ 1752 2418
= 2433 2434
spec 1758 1153 1759
spec 2435 51 2436
subst 2357 2359 1154 2432 2437
= 402 52
refl 359
law 2440
subst 2439 321 1154 1232 2441
subst 2354 2355 1154 2438 2442
refl 361
law 2444
subst 2353 359 1154 2443 2445
subst 2332 2336 2333 2351 2446
subst 2332 2333 1154 2335 2447
refl 2329
law 2449
subst 2331 361 1154 2448 2450
+ 1 409
= 410 2452
= 396 1
+ 0 1830
spec 3 1830 313
+ 0 357
+ 0 395
= 2458 2
= 395 1
* 1830 51
* 2242 51
= 2462 1
* 1829 51
+ 1266 2464
* 2241 51
+ 1269 2466
= 2467 1
+ 431 2464
+ 467 2466
= 2470 524
= 2466 1
+ 1277 1710
* 334 51
+ 1280 2474
= 2475 1
+ 432 1710
+ 435 2474
= 2478 531
spec 53 297 313
refl 2477
law 2481
subst 2479 1710 297 2480 2482
+ 1 2474
= 2475 2484
refl 2473
law 2486
subst 2485 1277 432 1327 2487
subst 2476 2477 1829 2483 2488
* 2241 1
* 334 1
+ 1333 2491
= 2490 2492
spec 1341 297 1342
spec 2493 51 2494
subst 2472 2473 1829 2489 2495
refl 2469
law 2497
subst 2471 2464 1829 2496 2498
+ 1 2466
= 2467 2500
refl 2465
law 2502
subst 2501 1266 431 1351 2503
subst 2468 2469 1830 2499 2504
* 2242 1
+ 1357 2490
= 2506 2507
spec 1366 1829 1367
spec 2508 51 2509
subst 2463 2465 1830 2505 2510
= 395 52
refl 357
law 2513
subst 2512 344 1830 1877 2514
subst 2460 2461 1830 2511 2515
refl 2457
law 2517
subst 2459 357 1830 2516 2518
+ 1 395
= 396 2520
= 391 1
* 906 0
mul0 906
law 2524
= 391 1158
refl 356
law 2527
subst 2526 349 906 1818 2528
subst 2522 2523 0 2525 2529
refl 358
law 2531
subst 2521 356 0 2530 2532
subst 2454 2457 2455 2519 2533
subst 2454 2455 1830 2456 2534
refl 362
law 2536
subst 2453 358 1830 2535 2537
subst 2239 2329 2240 2451 2538
subst 2239 2240 1935 2328 2539
refl 2236
law 2541
subst 2238 362 1935 2540 2542
+ 1 410
= 411 2544
= 367 1
+ 51 455
+ 2547 1
+ 51 471
+ 2549 5
= 2550 1
+ 455 1
+ 51 2552
+ 471 5
+ 51 2554
= 2555 504
= 2554 1
+ 1 454
+ 434 2558
spec 1461 454 1467
+ 454 1
+ 434 2561
+ 470 5
+ 437 2563
= 2564 540
= 2563 1
+ 1 290
+ 437 2567
spec 2071 1 2072
spec 1464 290 2569
+ 290 1
+ 437 2571
+ 297 5
+ 469 2573
= 2574 785
spec 1060 1 1061
refl 2572
law 2577
subst 2575 2571 2567 2576 2578
spec 2197 1 2203
subst 2566 2572 2568 2579 2580
subst 2566 2568 2558 2570 2581
refl 2562
law 2583
subst 2565 2561 2558 2582 2584
spec 2212 1 2213
subst 2557 2562 2559 2585 2586
subst 2557 2559 1930 2560 2587
refl 2553
law 2589
subst 2556 2552 1930 2588 2590
+ 2549 1
+ 51 2210
= 2592 2593
spec 1527 455 1528
spec 2594 1 2595
subst 2551 2553 1931 2591 2596
= 367 13
= 329 1
+ 455 51
+ 471 51
= 2601 1
+ 51 454
+ 434 2603
spec 1567 454 1568
+ 454 51
+ 434 2606
+ 470 51
+ 437 2608
= 2609 540
= 2608 1
+ 51 290
+ 437 2612
+ 469 504
+ 51 785
= 2614 2615
spec 2071 51 2072
spec 2616 290 2617
+ 290 51
+ 437 2619
+ 297 51
+ 469 2621
= 2622 785
spec 1060 51 1061
refl 2620
law 2625
subst 2623 2619 2612 2624 2626
spec 2197 51 2203
subst 2611 2620 2613 2627 2628
subst 2611 2613 2603 2618 2629
refl 2607
law 2631
subst 2610 2606 2603 2630 2632
spec 2212 51 2213
subst 2602 2607 2604 2633 2634
subst 2602 2604 2547 2605 2635
s 455
= 1 2601
+ 455 0
s 2639
+ 471 0
s 2641
= 2642 175
add0 455
law 2644
refl 2640
law 2646
subst 2643 2639 455 2645 2647
addS 455 0
law 2649
subst 2602 2640 2637 2648 2650
refl 2600
law 2652
subst 2638 2600 2637 2651 2653
= 329 175
= 328 1
+ 907 290
spec 1481 290 1486
= 328 1059
= 327 1
+ 437 434
spec 1473 434 1474
+ 437 288
+ 469 286
= 2664 785
spec 1797 106 1798
refl 2663
law 2667
subst 2665 288 434 2666 2668
+ 1 286
= 327 2670
spec 1807 121 1808
refl 289
law 2673
subst 2671 286 437 2672 2674
subst 2660 2663 2661 2669 2675
subst 2660 2661 907 2662 2676
refl 291
law 2678
subst 2659 289 907 2677 2679
subst 2656 2657 455 2658 2680
refl 292
law 2682
subst 2655 291 455 2681 2683
subst 2599 2637 2600 2654 2684
subst 2599 2600 2547 2636 2685
refl 293
law 2687
subst 2598 292 2547 2686 2688
subst 2546 2548 1931 2597 2689
refl 364
law 2691
subst 2545 293 1931 2690 2692
subst 412 2236 1936 2543 2693
subst 412 1936 448 2235 2694
subst 412 448 413 1929 2695
subst 412 413 365 429 2696
mp 366 387 2697
intro 2698
+ 52 420
+ 418 2700
+ 402 1158
+ 396 2702
= 2701 2703
= 1 407
subst 2705 318 321 313 1669
+ 1158 417
+ 402 420
+ 2707 2708
+ 391 52
+ 2710 2708
= 2709 2711
= 1 394
subst 2713 344 349 313 1875
+ 356 350
+ 359 353
+ 2715 2716
refl 2717
law 2718
subst 2712 349 344 2714 2719
subst 2704 321 318 2706 2720
mp 363 2699 2721
mp 299 340 2722
intro 2723
mp 339 313 2724
intro 2725
gen 2726
mp 324 313 2727
intro 2728
dne 2729
intro 2730
s 285
+ 2732 1
= 2733 287
imp 2734 83
all 2735
imp 2736 83
s 290
+ 2738 1
= 2739 285
imp 2740 83
all 2741
imp 2742 83
s 399
+ 2744 1
= 2745 5
imp 2746 83
all 2747
imp 2748 83
* 5 290
+ 403 2750
s 2751
+ 2752 1
+ 431 400
= 2753 2754
imp 2755 83
all 2756
imp 2757 83
imp 2749 2758
imp 2743 2759
+ 1 106
s 297
+ 2762 1
= 2763 290
imp 2764 83
all 2765
imp 2766 83
* 5 297
+ 467 2768
s 2769
+ 2770 1
* 17 297
+ 2750 2772
= 2771 2773
imp 2774 83
all 2775
imp 2776 83
imp 168 2777
imp 2767 2778
all 2779
+ 5 17
= 240 297
imp 2782 83
all 2783
imp 2784 83
+ 2772 226
s 2786
+ 2787 1
+ 2768 249
= 2788 2789
imp 2790 83
all 2791
imp 2792 83
imp 168 2793
imp 2785 2794
all 2795
all 2796
spec 277 121 313
spec 2797 287 2798
spec 2780 2781 2799
spec 2760 2761 2800
= 7 285
imp 2802 83
all 2803
imp 2804 83
+ 287 0
= 1 285
+ 285 0
= 1 2808
add0 287
law 2810
refl 2806
law 2812
subst 2809 2806 287 2811 2813
refl 287
law 2815
subst 2807 287 2806 2814 2816
+ 290 0
s 2818
+ 2819 1
= 2820 5
imp 2821 83
all 2822
imp 2823 83
+ 121 0
= 1 287
= 1 2806
add0 121
law 2828
refl 2825
law 2830
subst 2827 2825 121 2829 2831
refl 121
law 2833
subst 2826 121 2825 2832 2834
subst 2824 2825 121 2835 313
subst 2805 2806 287 2817 2836
mp 2737 2801 2837
mp 310 2838 313
mp 325 2731 2839
intro 2840
mp 312 313 2841
intro 313
imp 2758 2749
imp 2743 2844
imp 2777 168
imp 2767 2846
all 2847
imp 2793 168
imp 2785 2849
all 2850
all 2851
spec 283 121 313
spec 2852 287 2853
spec 2848 2781 2854
spec 2845 2761 2855
mp 2737 2856 2837
mp 325 2857 313
mp 310 2843 2858
intro 2859
+ 406 1
= 2861 401
imp 2862 83
all 2863
imp 2864 83
spec 2863 1 313
+ 357 356
* 293 51
* 298 0
+ 2868 2869
+ 2867 2870
+ 350 345
* 298 51
* 293 0
+ 2873 2874
+ 2872 2875
= 2871 2876
+ 318 2876
+ 321 2876
= 2878 2879
+ 407 1
+ 401 1
= 2881 2882
= 407 401
imp 2883 2884
+ 121 287
* 2886 290
+ 106 285
* 2888 297
+ 2887 2889
s 2890
+ 2891 17
+ 2892 1
= 2893 8
= 2892 5
imp 2894 2895
all 2896
spec 40 318 313
spec 2897 321 2898
spec 2885 2876 2899
mp 2880 2900 313
intro 2901
+ 417 416
* 335 51
* 367 0
+ 2904 2905
+ 2903 2906
+ 407 2907
= 2908 1
+ 321 2871
+ 401 2907
= 2882 2911
+ 395 391
* 367 51
* 335 0
+ 2914 2915
+ 2913 2916
= 1 2917
refl 2871
law 2919
subst 2918 2871 2876 313 2920
refl 2879
law 2922
subst 2912 2876 2871 2921 2923
+ 401 2917
= 1 2925
= 2925 1
+ 432 614
+ 431 2928
+ 1 2929
+ 51 2930
+ 1154 2931
+ 435 622
+ 467 2933
+ 5 2934
+ 51 2935
+ 2244 2936
= 2937 1
+ 1 445
+ 51 2939
+ 430 2940
+ 437 1962
+ 468 2942
+ 435 2943
+ 467 2944
+ 5 2945
+ 51 2946
+ 433 2947
= 2948 1
+ 430 2939
+ 51 2950
+ 433 2946
+ 51 2952
= 2953 504
spec 936 445 942
refl 2951
law 2956
subst 2954 2950 447 2955 2957
spec 949 2939 950
subst 2949 2951 448 2958 2959
+ 1153 2931
+ 430 2961
+ 2243 2936
+ 433 2963
= 2964 517
= 2963 1
+ 432 442
+ 431 2967
+ 1 2968
+ 51 2969
+ 433 2970
+ 435 2942
+ 467 2972
+ 5 2973
+ 51 2974
+ 468 2975
= 2976 1
+ 433 2969
+ 51 2978
+ 468 2974
+ 51 2980
= 2981 504
= 2980 1
+ 433 2968
+ 1 2984
+ 468 2973
+ 5 2986
= 2987 8
= 2986 1
+ 433 2967
+ 431 2990
+ 468 2972
+ 467 2992
= 2993 524
spec 989 442 997
refl 2991
law 2996
subst 2994 2990 444 2995 2997
spec 1004 2967 1005
subst 2989 2991 445 2998 2999
refl 2985
law 3001
subst 2988 2984 445 3000 3002
spec 939 2968 1011
subst 2983 2985 2939 3003 3004
refl 2979
law 3006
subst 2982 2978 2939 3005 3007
spec 1019 2969 1020
subst 2977 2979 2940 3008 3009
+ 1152 2931
+ 433 3011
+ 1897 2936
+ 468 3013
= 3014 538
= 3013 1
+ 432 480
+ 431 3017
+ 1 3018
+ 51 3019
+ 435 3020
+ 435 491
+ 467 3022
+ 5 3023
+ 51 3024
+ 463 3025
= 3026 1
+ 435 3019
+ 51 3028
+ 463 3024
+ 51 3030
= 3031 504
= 3030 1
+ 435 3018
+ 1 3034
+ 463 3023
+ 5 3036
= 3037 8
= 3036 1
+ 435 3017
+ 431 3040
+ 463 3022
+ 467 3042
= 3043 524
= 3042 1
+ 432 534
+ 435 536
= 3047 531
refl 3046
law 3049
subst 3048 534 442 553 3050
spec 568 480 569
subst 3045 3046 2967 3051 3052
refl 3041
law 3054
subst 3044 3040 2967 3053 3055
spec 577 3017 578
subst 3039 3041 2968 3056 3057
refl 3035
law 3059
subst 3038 3034 2968 3058 3060
spec 595 3018 596
subst 3033 3035 2969 3061 3062
refl 3029
law 3064
subst 3032 3028 2969 3063 3065
spec 604 3019 605
subst 3027 3029 2970 3066 3067
+ 436 2931
+ 435 3069
+ 464 2936
+ 463 3071
= 3072 542
= 3071 1
+ 436 2930
+ 51 3075
+ 464 2935
+ 51 3077
= 3078 504
= 3077 1
+ 436 2929
+ 1 3081
+ 464 2934
+ 5 3083
= 3084 8
= 3083 1
+ 436 2928
+ 431 3087
+ 464 2933
+ 467 3089
= 3090 524
= 3089 1
+ 432 661
+ 435 663
= 3094 531
refl 3093
law 3096
subst 3095 661 480 678 3097
spec 693 614 694
subst 3092 3093 3017 3098 3099
refl 3088
law 3101
subst 3091 3087 3017 3100 3102
spec 702 2928 703
subst 3086 3088 3018 3103 3104
refl 3082
law 3106
subst 3085 3081 3018 3105 3107
spec 720 2929 721
subst 3080 3082 3019 3108 3109
refl 3076
law 3111
subst 3079 3075 3019 3110 3112
spec 729 2930 730
subst 3074 3076 3020 3113 3114
refl 3070
law 3116
subst 3073 3069 3020 3115 3117
spec 1900 2931 1901
subst 3016 3070 3021 3118 3119
subst 3016 3021 2970 3068 3120
refl 3012
law 3122
subst 3015 3011 2970 3121 3123
+ 2243 1
+ 468 1898
= 3125 3126
spec 1119 1152 1120
spec 3127 2931 3128
subst 2966 3012 2971 3124 3129
subst 2966 2971 2940 3010 3130
refl 2962
law 3132
subst 2965 2961 2940 3131 3133
+ 433 3125
= 2338 3135
spec 1134 1153 1135
spec 3136 2931 3137
subst 2938 2962 2941 3134 3138
subst 2938 2941 448 2960 3139
+ 1154 2871
+ 2244 2917
= 3142 2338
= 2917 1
+ 1830 1931
+ 2242 1938
= 3146 1
+ 1 2928
+ 51 3148
+ 431 3149
+ 5 2933
+ 51 3151
+ 467 3152
= 3153 1
+ 431 3148
+ 51 3155
+ 467 3151
+ 51 3157
= 3158 504
spec 1427 2928 1434
refl 3156
law 3161
subst 3159 3155 2930 3160 3162
spec 1541 3148 1542
subst 3154 3156 2931 3163 3164
+ 1829 1931
+ 431 3166
+ 2241 1938
+ 467 3168
= 3169 524
= 3168 1
+ 1 614
+ 51 3172
+ 432 3173
+ 5 622
+ 51 3175
+ 435 3176
= 3177 1
+ 432 3172
+ 51 3179
+ 435 3175
+ 51 3181
= 3182 504
spec 1446 614 1449
refl 3180
law 3185
subst 3183 3179 3148 3184 3186
spec 1554 3172 1555
subst 3178 3180 3149 3187 3188
+ 297 1931
+ 432 3190
+ 334 1938
+ 435 3192
= 3193 531
= 3192 1
+ 297 1930
+ 51 3196
+ 334 1937
+ 51 3198
= 3199 504
= 3198 1
+ 1 769
+ 5 771
= 3203 8
refl 3202
law 3205
subst 3204 769 614 816 3206
spec 858 455 859
subst 3201 3202 3172 3207 3208
refl 3197
law 3210
subst 3200 3196 3172 3209 3211
spec 867 1930 868
subst 3195 3197 3173 3212 3213
refl 3191
law 3215
subst 3194 3190 3173 3214 3216
spec 2314 1931 2315
subst 3171 3191 3174 3217 3218
subst 3171 3174 3149 3189 3219
refl 3167
law 3221
subst 3170 3166 3149 3220 3222
spec 2324 1931 2325
subst 3147 3167 3150 3223 3224
subst 3147 3150 2931 3165 3225
+ 1830 2870
+ 2242 2916
= 3228 2322
= 2916 1
+ 1931 0
add0 1931
law 3232
+ 1931 2869
+ 1938 2915
= 3235 2230
= 2915 1
* 453 0
mul0 453
law 3239
= 2915 1158
refl 2869
law 3242
subst 3241 298 453 1923 3243
subst 3237 3238 0 3240 3244
refl 3234
law 3246
subst 3236 2869 0 3245 3247
+ 1 2915
= 2916 3249
= 2914 1
* 1931 51
* 1938 51
= 3253 1
* 1930 51
+ 1246 3255
* 1937 51
+ 1246 3257
= 3258 1
+ 51 3255
+ 51 3257
= 3261 504
= 3257 1
* 455 51
+ 52 3264
* 471 51
+ 1258 3266
= 3267 1
+ 1 3264
+ 5 3266
= 3270 8
= 3266 1
* 454 51
+ 1288 3273
* 470 51
+ 1289 3275
= 3276 1
+ 434 3273
+ 437 3275
= 3279 540
= 3275 1
+ 1289 1707
+ 1291 1710
= 3283 1
+ 437 1707
+ 469 1710
= 3286 785
refl 3285
law 3288
subst 3287 1707 290 1716 3289
= 3283 1720
refl 3282
law 3292
subst 3291 1289 437 1297 3293
subst 3284 3285 454 3290 3294
* 470 1
+ 1310 1729
= 3296 3297
* 2198 1
* 2066 1
+ 3300 59
= 3299 3301
all 3302
spec 80 437 313
spec 3303 290 3304
spec 3298 51 3305
subst 3281 3282 454 3295 3306
refl 3278
law 3308
subst 3280 3273 454 3307 3309
+ 1 3275
= 3276 3311
refl 3274
law 3313
subst 3312 1288 434 1303 3314
subst 3277 3278 455 3310 3315
* 471 1
+ 1309 3296
= 3317 3318
spec 1317 454 1318
spec 3319 51 3320
subst 3272 3274 455 3316 3321
refl 3269
law 3323
subst 3271 3264 455 3322 3324
+ 1 3266
= 3267 3326
refl 3265
law 3328
subst 3327 52 1 1376 3329
subst 3268 3269 1930 3325 3330
* 1937 1
+ 59 3317
= 3332 3333
spec 79 455 1384
spec 3334 51 3335
subst 3263 3265 1930 3331 3336
refl 3260
law 3338
subst 3262 3255 1930 3337 3339
+ 1 3257
= 3258 3341
refl 3256
law 3343
subst 3342 1246 51 1393 3344
subst 3259 3260 1931 3340 3345
* 1938 1
+ 55 3332
= 3347 3348
spec 1405 1930 1406
spec 3349 51 3350
subst 3254 3256 1931 3346 3351
= 2914 52
refl 2868
law 3354
subst 3353 293 1931 2690 3355
subst 3251 3252 1931 3352 3356
refl 2870
law 3358
subst 3250 2868 1931 3357 3359
subst 3230 3234 3231 3248 3360
subst 3230 3231 1931 3233 3361
refl 3227
law 3363
subst 3229 2870 1931 3362 3364
+ 1 2916
= 2917 3366
= 2913 1
+ 1830 0
add0 1830
law 3370
+ 1830 356
+ 2242 391
= 3373 2322
refl 3372
law 3375
subst 3374 356 0 2530 3376
+ 1 391
= 2913 3378
refl 2867
law 3380
subst 3379 357 1830 2516 3381
subst 3368 3372 3369 3377 3382
subst 3368 3369 1830 3371 3383
subst 3367 2867 1830 3384 2920
subst 3144 3227 3145 3365 3385
subst 3144 3145 2931 3226 3386
refl 3141
law 3388
subst 3143 2871 2931 3387 3389
+ 1 2917
= 2925 3391
refl 2910
law 3393
subst 3392 321 1154 1232 3394
subst 2927 3141 2932 3390 3395
subst 2927 2932 448 3140 3396
subst 2926 2910 448 3397 3394
+ 430 2021
+ 911 3399
+ 433 2028
+ 919 3401
= 3402 1
+ 910 3399
+ 51 3404
+ 918 3401
+ 51 3406
= 3407 504
= 3406 1
+ 909 3399
+ 1 3410
+ 917 3401
+ 5 3412
= 3413 8
= 3412 1
+ 430 444
+ 431 3416
spec 2251 444 2252
+ 908 3399
+ 431 3419
+ 916 3401
+ 467 3421
= 3422 524
= 3421 1
+ 430 443
+ 432 3425
spec 2264 443 2265
+ 907 3399
+ 432 3428
+ 915 3401
+ 435 3430
= 3431 531
= 3430 1
+ 430 1957
+ 434 3434
+ 433 1963
+ 437 3436
= 3437 1
+ 430 1981
+ 433 1983
= 3440 517
refl 3439
law 3442
subst 3441 1981 443 1990 3443
spec 2009 1957 2010
subst 3438 3439 3425 3444 3445
+ 437 3399
+ 434 3447
+ 469 3401
+ 437 3449
= 3450 540
= 3449 1
+ 430 2046
+ 433 2048
= 3454 517
refl 3453
law 3456
subst 3455 2046 1957 2092 3457
spec 2116 2021 2117
subst 3452 3453 3434 3458 3459
refl 3448
law 3461
subst 3451 3447 3434 3460 3462
spec 1481 3399 1486
subst 3433 3448 3435 3463 3464
subst 3433 3435 3425 3446 3465
refl 3429
law 3467
subst 3432 3428 3425 3466 3468
spec 1495 3399 1500
subst 3424 3429 3426 3469 3470
subst 3424 3426 3416 3427 3471
refl 3420
law 3473
subst 3423 3419 3416 3472 3474
spec 1509 3399 1514
subst 3415 3420 3417 3475 3476
subst 3415 3417 446 3418 3477
refl 3411
law 3479
subst 3414 3410 446 3478 3480
+ 918 1
+ 5 1507
= 3482 3483
spec 22 909 2223
spec 3484 3399 3485
subst 3409 3411 447 3481 3486
refl 3405
law 3488
subst 3408 3404 447 3487 3489
+ 51 3482
= 1149 3491
spec 1527 910 1528
spec 3492 3399 3493
subst 3403 3405 448 3490 3494
+ 911 2876
+ 919 2907
= 3497 1149
= 2907 1
+ 906 453
+ 914 466
= 3501 1
+ 905 453
+ 430 3503
+ 913 466
+ 433 3505
= 3506 517
= 3505 1
spec 1115 453 1121
subst 3508 2145 2021 2171 3509
refl 3504
law 3511
subst 3507 3503 2021 3510 3512
spec 1130 453 1136
subst 3502 3504 3399 3513 3514
+ 906 2875
+ 914 2906
= 3517 1128
= 2906 1
+ 453 0
add0 453
law 3521
+ 453 2874
+ 466 2905
= 3524 889
= 2905 1
* 1931 0
mul0 1931
law 3528
= 2905 1158
refl 2874
law 3531
subst 3530 293 1931 2690 3532
subst 3526 3527 0 3529 3533
refl 3523
law 3535
subst 3525 2874 0 3534 3536
+ 1 2905
= 2906 3538
= 2904 1
* 453 51
* 466 51
= 3542 1
* 452 51
+ 1280 3544
* 465 51
+ 2378 3546
= 3547 1
+ 435 3544
+ 463 3546
= 3550 542
= 3546 1
+ 2376 1710
+ 2379 2474
= 3554 1
+ 436 1710
+ 464 2474
= 3557 667
refl 3556
law 3559
subst 3558 1710 297 2480 3560
= 3554 2484
refl 3553
law 3563
subst 3562 2376 436 2385 3564
subst 3555 3556 452 3561 3565
* 465 1
+ 2397 2491
= 3567 3568
* 877 1
* 670 1
+ 3571 59
= 3570 3572
all 3573
spec 80 436 313
spec 3574 297 3575
spec 3569 51 3576
subst 3552 3553 452 3566 3577
refl 3549
law 3579
subst 3551 3544 452 3578 3580
+ 1 3546
= 3547 3582
refl 3545
law 3584
subst 3583 1280 435 2391 3585
subst 3548 3549 453 3581 3586
* 466 1
+ 1338 3567
= 3588 3589
spec 2404 452 2405
spec 3590 51 3591
subst 3543 3545 453 3587 3592
= 2904 52
refl 2873
law 3595
subst 3594 298 453 1923 3596
subst 3540 3541 453 3593 3597
refl 2875
law 3599
subst 3539 2873 453 3598 3600
subst 3519 3523 3520 3537 3601
subst 3519 3520 453 3522 3602
refl 3516
law 3604
subst 3518 2875 453 3603 3605
+ 1 2906
= 2907 3607
= 2903 1
+ 906 0
add0 906
law 3611
+ 906 345
+ 914 416
= 3614 1128
refl 3613
law 3616
subst 3615 345 0 1881 3617
+ 1 416
= 2903 3619
refl 2872
law 3621
subst 3620 350 906 1822 3622
subst 3609 3613 3610 3618 3623
subst 3609 3610 906 3612 3624
refl 2876
law 3626
subst 3608 2872 906 3625 3627
subst 3499 3516 3500 3606 3628
subst 3499 3500 3399 3515 3629
refl 3496
law 3631
subst 3498 2876 3399 3630 3632
+ 1 2907
= 2908 3634
refl 2878
law 3636
subst 3635 318 911 1671 3637
subst 2909 3496 3400 3633 3638
subst 2909 3400 448 3495 3639
subst 2909 448 2910 3398 3640
subst 2909 2910 2879 2924 3641
mp 2880 2902 3642
intro 3643
+ 52 2915
+ 2913 3645
+ 2904 1158
+ 2903 3647
= 3646 3648
= 1 367
subst 3650 293 298 313 2688
+ 52 391
+ 2904 2915
+ 3652 3653
+ 417 1158
+ 3655 3653
= 3654 3656
+ 350 356
+ 2873 2869
+ 3658 3659
refl 3660
law 3661
subst 3657 349 344 2714 3662
subst 3649 298 293 3651 3663
mp 2877 3644 3664
mp 322 2866 3665
intro 3666
mp 2865 313 3667
intro 3668
gen 3669
mp 301 313 3670
intro 3671
dne 3672
mp 325 2860 3673
intro 3674
mp 311 2842 3675
intro 3676
intro 3677
intro 3678
gen 3679
gen 3680
gen 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
intro 3687
= 17 1
imp 3689 83
= 240 5
imp 3691 83
all 3692
imp 3693 83
imp 3690 3694
imp 115 3695
spec 192 5 313
spec 3696 1 3697
mp 102 3698 313
+ 434 245
s 3700
+ 3701 1
= 3702 5
imp 3703 83
all 3704
imp 3705 83
= 246 1
imp 3707 83
imp 3706 3708
spec 171 228 313
spec 3709 231 3710
mp 272 3711 313
* 1 121
+ 3713 226
+ 248 229
= 3714 3715
= 1 17
refl 5
law 3718
subst 3717 5 1 313 3719
+ 229 227
refl 3721
law 3722
subst 3716 1 5 3720 3723
mp 232 3712 3724
intro 3725
mp 169 3699 3726
intro 3727
s 121
+ 3729 1
= 3730 287
imp 3731 83
all 3732
imp 3733 83
+ 434 248
+ 3735 1
* 106 121
+ 430 3737
= 3736 3738
imp 3739 83
all 3740
imp 3741 83
imp 3742 115
imp 3734 3743
s 287
+ 3745 1
= 3746 285
imp 3747 83
all 3748
imp 3749 83
+ 1787 1
= 3751 1836
imp 3752 83
all 3753
imp 3754 83
imp 3755 102
imp 3750 3756
all 3757
= 240 290
imp 3759 83
all 3760
imp 3761 83
+ 467 226
+ 3763 1
+ 2750 249
= 3764 3765
imp 3766 83
all 3767
imp 3768 83
imp 3769 102
imp 3762 3770
all 3771
all 3772
spec 265 106 313
spec 3773 17 3774
spec 3758 5 3775
spec 3744 1 3776
mp 244 3777 313
= 247 267
imp 3779 83
all 3780
imp 3781 83
+ 3700 1
= 3783 3701
imp 3784 83
all 3785
imp 3786 83
= 3783 5
imp 3788 83
all 3789
imp 3790 83
imp 3706 3791
imp 3787 3792
+ 2661 1
= 3794 17
imp 3795 83
all 3796
imp 3797 83
= 3794 5
imp 3799 83
all 3800
imp 3801 83
imp 102 3802
imp 3798 3803
all 3804
s 228
spec 119 228 313
spec 3805 3806 3807
spec 3793 231 3808
spec 96 228 313
mp 3782 3809 3810
mp 272 3811 313
mp 254 3778 3812
mp 102 3728 3813
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 284 3688 3820
intro 3821
imp 232 83
imp 3708 3706
imp 3791 3824
spec 192 228 313
spec 3825 231 3826
mp 254 3827 313
imp 3694 3690
spec 171 5 313
spec 3829 1 3830
mp 168 3831 313
= 121 106
imp 3833 83
+ 245 229
+ 3713 249
= 3835 3836
imp 3837 3689
imp 3834 3838
= 287 121
imp 3840 83
+ 430 3713
* 1 287
+ 3843 248
= 3842 3844
imp 3845 98
imp 3841 3846
all 3847
= 285 17
imp 3849 83
+ 431 227
+ 1796 230
= 3851 3852
imp 3853 98
imp 3850 3854
all 3855
all 3856
spec 237 106 313
spec 3857 17 3858
spec 3848 5 3859
spec 3839 1 3860
mp 225 3861 313
mp 232 3862 313
mp 98 3832 3863
intro 3864
mp 3823 3828 3865
intro 3866
imp 115 3742
imp 3734 3868
imp 102 3755
imp 3750 3870
all 3871
imp 102 3769
imp 3762 3873
all 3874
all 3875
spec 259 106 313
spec 3876 17 3877
spec 3872 5 3878
spec 3869 1 3879
mp 244 3880 313
= 25 150
imp 3882 83
all 3883
imp 3884 83
= 107 239
imp 3886 83
all 3887
imp 3888 83
imp 3694 115
imp 3889 3890
= 122 17
imp 3892 83
all 3893
imp 3894 83
= 122 5
imp 3896 83
all 3897
imp 3898 83
imp 102 3899
imp 3895 3900
all 3901
spec 119 5 313
spec 3902 6 3903
spec 3891 1 3904
spec 96 5 313
mp 3885 3905 3906
mp 168 3907 313
mp 102 3881 3908
mp 254 3867 3909
intro 3910
= 17 106
= 3730 5
imp 3913 83
all 3914
imp 3915 83
= 106 1
imp 3917 83
imp 3916 3918
spec 171 17 313
spec 3919 106 3920
mp 244 3921 313
= 1 121
refl 106
law 3924
subst 3923 106 17 313 3925
mp 3912 3922 3926
intro 3927
mp 225 3911 3928
intro 3929
intro 3930
gen 3931
gen 3932
gen 3933
gen 3934
mp 278 3822 3935
intro 3936
+ 106 175
= 3938 121
+ 249 226
+ 202 3940
= 3941 246
+ 203 3940
= 3943 250
+ 3737 245
+ 213 3945
+ 3946 1
+ 215 3945
= 3947 3948
imp 3949 83
all 3950
imp 3951 83
* 121 6
+ 3953 1
= 3954 213
imp 3955 83
all 3956
imp 3957 83
imp 3958 126
* 287 6
+ 3960 1
= 3961 215
imp 3962 83
all 3963
imp 3964 83
+ 287 1
= 3966 17
imp 3967 83
all 3968
imp 3969 83
imp 3965 3970
all 3971
spec 222 17 313
spec 3972 5 3973
spec 3959 1 3974
mp 219 3975 313
intro 3976
* 121 150
+ 3978 5
+ 3979 1
* 106 150
+ 3981 5
= 3980 3982
imp 3983 83
all 3984
imp 3985 83
+ 3978 1
= 3987 3981
imp 3988 83
all 3989
imp 3990 83
imp 3986 3991
* 287 239
+ 3993 5
+ 3994 1
= 3995 18
imp 3996 83
all 3997
imp 3998 83
+ 3993 1
= 4000 17
imp 4001 83
all 4002
imp 4003 83
imp 3999 4004
all 4005
spec 148 202 313
spec 4006 203 4007
spec 3992 3940 4008
mp 3952 4009 313
mp 219 3977 4010
intro 4011
+ 436 434
+ 3981 4013
= 8 4014
imp 4015 83
all 4016
imp 4017 83
= 1 3946
refl 3941
law 4020
subst 4019 3941 246 313 4021
= 1 3948
refl 3943
law 4024
subst 4023 3943 250 313 4025
subst 3802 250 3943 4026 313
subst 4018 246 3941 4022 4027
mp 3952 4012 4028
intro 4029
+ 70 3737
= 3948 4031
+ 121 6
= 1 4033
refl 3938
law 4035
subst 4034 3938 121 313 4036
subst 2826 121 3938 4037 2834
= 3948 1
+ 226 249
+ 5 4040
+ 64 4041
* 5 3938
+ 4043 249
* 17 4033
+ 4045 3737
= 1 4046
= 4046 1
+ 5 226
+ 64 4049
+ 4050 249
+ 17 245
+ 230 4052
+ 4053 3737
= 4054 1
+ 4049 249
+ 64 4056
+ 4052 3737
+ 230 4058
+ 230 1
= 4059 4060
+ 4052 1
+ 245 1
+ 17 4063
= 4062 4064
+ 106 8
= 141 4066
all 4067
spec 23 5 313
spec 4068 226 4069
spec 4065 249 4070
refl 4057
law 4072
subst 4061 4056 4041 4071 4073
+ 4053 1
+ 230 4062
= 4075 4076
+ 249 5
+ 4078 1
+ 249 8
= 4079 4080
all 4081
spec 23 64 313
spec 4082 4049 4083
spec 4077 249 4084
subst 4055 4057 4042 4074 4085
+ 1 3737
= 4046 4087
= 4045 1
+ 51 2761
* 5 4090
+ 51 306
* 17 4092
= 4093 1
+ 64 226
+ 5 4095
+ 17 4060
+ 230 25
= 4097 4098
+ 5 107
= 4066 4100
all 4101
spec 34 5 313
spec 4102 64 4103
spec 4099 226 4104
* 5 2761
+ 1258 4106
* 17 51
* 17 306
+ 4108 4109
= 4110 1
+ 5 4106
+ 17 4109
= 4113 25
= 4109 1
+ 59 226
+ 69 245
+ 1 245
= 4117 4118
= 70 227
spec 66 5 313
spec 4120 1 4121
refl 4116
law 4123
subst 4119 59 64 4122 4124
* 106 8
+ 129 1200
= 4126 4127
all 4128
spec 74 5 313
spec 4129 1 4130
spec 72 106 4131
subst 4115 4116 4095 4125 4132
refl 4112
law 4134
subst 4114 4106 4095 4133 4135
+ 1 4109
= 4110 4137
spec 53 5 313
refl 4107
law 4140
subst 4138 1258 5 4139 4141
subst 4111 4112 4096 4136 4142
* 17 504
+ 4108 70
= 4144 4145
spec 4129 51 4130
spec 4146 2761 4147
subst 4094 4107 4096 4143 4148
subst 4094 4096 4050 4105 4149
= 4045 70
= 4033 1
+ 106 504
+ 121 1401
= 4154 1
+ 51 107
+ 51 1204
= 4157 504
+ 1 121
= 122 4159
spec 15 106 313
spec 4160 1 4161
refl 4156
law 4163
subst 4158 107 2761 4162 4164
+ 121 504
+ 51 122
= 4166 4167
+ 287 8
+ 5 3966
= 4169 4170
all 4171
spec 34 106 313
spec 4172 51 4173
spec 4168 1 4174
subst 4155 4156 4090 4165 4175
= 4033 122
= 6 1
+ 1 51
spec 15 1 313
spec 14 51 4180
+ 5 51
= 1 4182
= 4182 1
+ 1 0
s 4185
+ 5 0
s 4187
= 4188 175
add0 1
law 4190
refl 4186
law 4192
subst 4189 4185 1 4191 4193
addS 1 0
law 4195
subst 4184 4186 175 4194 4196
refl 4179
law 4198
subst 4183 4179 175 4197 4199
subst 4178 4179 504 4181 4200
subst 4177 175 504 4201 4036
subst 4152 4153 4090 4176 4202
refl 4043
law 4204
subst 4151 3938 4090 4203 4205
subst 4089 4091 4050 4150 4206
refl 4044
law 4208
subst 4088 4043 4050 4207 4209
subst 4048 4051 4042 4086 4210
subst 4047 4044 4042 4211 4209
+ 64 5
+ 4213 4040
+ 230 17
+ 4215 1
= 4216 4098
spec 4082 5 4083
spec 4217 4040 4218
+ 4213 3940
+ 4215 3945
= 4221 4216
+ 3737 1
= 4223 4087
spec 15 249 313
spec 4224 226 4225
refl 4220
law 4227
subst 4222 3940 4040 4226 4228
+ 1 3945
= 3948 4230
= 215 1
* 5 504
* 17 1401
= 4234 1
+ 5 64
= 25 42
spec 15 5 313
spec 4237 64 4238
+ 1258 59
+ 4108 69
= 4241 1
+ 5 59
+ 17 69
= 4244 25
refl 4243
law 4246
subst 4245 59 64 4122 4247
+ 1 69
= 4241 4249
refl 4240
law 4251
subst 4250 1258 5 4139 4252
subst 4242 4243 4236 4248 4253
spec 4146 1 4147
subst 4235 4240 4236 4254 4255
subst 4235 4236 4213 4239 4256
= 215 70
refl 203
law 4259
subst 4258 175 504 4201 4260
subst 4232 4233 4213 4257 4261
subst 4231 203 4213 4262 4025
subst 4039 4220 4214 4229 4263
subst 4039 4214 4042 4219 4264
subst 4039 4042 4044 4212 4265
subst 4032 3938 121 4038 4266
mp 3944 4030 4267
intro 4268
+ 1200 245
= 3946 4270
= 3946 1
+ 17 249
+ 226 4273
+ 227 4274
* 17 3938
+ 4276 226
* 106 4033
+ 4278 245
= 1 4279
= 4279 1
+ 227 4273
+ 4282 226
+ 106 3737
+ 226 4284
+ 4285 245
= 4286 1
+ 4273 226
+ 227 4288
+ 4284 245
+ 226 4290
+ 226 1
= 4291 4292
= 4290 1
+ 17 4040
+ 106 4063
+ 245 107
= 4296 4297
+ 121 8
+ 5 122
= 4299 4300
all 4301
spec 34 17 313
spec 4302 226 4303
spec 4298 249 4304
+ 17 3940
+ 106 3945
= 4307 107
refl 4306
law 4309
subst 4308 3940 4040 4226 4310
+ 4284 1
+ 106 4223
= 4312 4313
+ 1204 1
= 4315 4299
all 4316
spec 23 17 313
spec 4317 249 4318
spec 4314 226 4319
subst 4294 4306 4295 4311 4320
subst 4294 4295 4274 4305 4321
refl 4289
law 4323
subst 4293 4288 4274 4322 4324
+ 4285 1
+ 226 4312
= 4326 4327
+ 245 5
+ 4329 1
+ 245 8
= 4330 4331
all 4332
spec 23 227 313
spec 4333 4273 4334
spec 4328 226 4335
subst 4287 4289 4275 4325 4336
= 4279 4118
= 4278 1
* 17 4090
* 106 4092
= 4341 1
+ 227 249
+ 17 4343
+ 106 4292
+ 226 107
= 4345 4346
spec 4302 227 4303
spec 4347 249 4348
* 17 2761
+ 4108 4350
* 106 51
* 106 306
+ 4352 4353
= 4354 1
+ 17 4350
+ 106 4353
= 4357 107
= 4353 1
+ 70 249
+ 129 3737
= 4361 4087
= 1200 229
spec 66 17 313
spec 4363 1 4364
refl 4360
law 4366
subst 4362 70 227 4365 4367
* 121 8
* 121 5
+ 4370 1201
= 4369 4371
all 4372
spec 74 17 313
spec 4373 1 4374
spec 4128 106 4375
subst 4359 4360 4343 4368 4376
refl 4356
law 4378
subst 4358 4350 4343 4377 4379
+ 1 4353
= 4354 4381
spec 53 17 313
refl 4351
law 4384
subst 4382 4108 17 4383 4385
subst 4355 4356 4344 4380 4386
* 106 504
+ 4352 1200
= 4388 4389
spec 4373 51 4374
spec 4390 2761 4391
subst 4342 4351 4344 4387 4392
subst 4342 4344 4282 4349 4393
= 4278 1200
refl 4276
law 4396
subst 4395 3938 4090 4203 4397
subst 4339 4340 4282 4394 4398
refl 4277
law 4400
subst 4338 4276 4282 4399 4401
subst 4281 4283 4275 4337 4402
subst 4280 4277 4275 4403 4401
+ 227 17
+ 4405 4040
+ 226 106
+ 245 3737
+ 4407 4408
= 4409 1
+ 227 4295
+ 106 4408
+ 226 4412
= 4413 4292
refl 4411
law 4415
subst 4414 4295 4274 4305 4416
+ 4407 1
= 4418 4346
spec 4333 17 4334
spec 4419 4040 4420
subst 4410 4411 4275 4417 4421
+ 4405 3940
+ 4407 3945
= 4424 4418
refl 4423
law 4426
subst 4425 3940 4040 4226 4427
= 3946 4230
= 213 1
* 106 1401
= 4431 1
+ 17 227
= 107 2761
spec 15 17 313
spec 4434 227 4435
+ 4352 129
= 4437 1
+ 17 70
+ 106 129
= 4440 107
refl 4439
law 4442
subst 4441 70 227 4365 4443
+ 1 129
= 4437 4445
refl 4145
law 4447
subst 4446 4108 17 4383 4448
subst 4438 4439 4433 4444 4449
spec 4390 1 4391
subst 4432 4145 4433 4450 4451
subst 4432 4433 4405 4436 4452
= 213 1200
refl 202
law 4455
subst 4454 175 504 4201 4456
subst 4430 4144 4405 4453 4457
subst 4429 202 4405 4458 4021
subst 4272 4423 4406 4428 4459
subst 4272 4406 4275 4422 4460
subst 4272 4275 4277 4404 4461
subst 4271 3938 121 4038 4462
mp 3942 4269 4463
intro 4464
+ 3729 5
= 1 4466
= 4466 1
+ 51 106
+ 4469 1
+ 51 121
+ 4471 5
= 4472 1
+ 4471 1
= 4474 4167
spec 1527 106 1528
spec 4475 1 4476
subst 4473 4156 4090 4165 4477
= 4466 13
= 3729 1
+ 106 51
spec 4160 51 4161
+ 121 51
= 1 4483
= 4483 1
+ 106 0
s 4486
s 2825
= 4488 175
add0 106
law 4490
refl 4487
law 4492
subst 4489 4486 106 4491 4493
addS 106 0
law 4495
subst 4485 4487 239 4494 4496
refl 4481
law 4498
subst 4484 4481 239 4497 4499
subst 4480 4481 4469 4482 4500
refl 240
law 4502
subst 4479 239 4469 4501 4503
subst 4468 4470 4090 4478 4504
subst 4467 240 4090 4505 4503
subst 4152 4090 240 4506 4203
subst 4152 240 121 313 4507
mp 3939 4465 4508
mp 111 313 4509
intro 4510
gen 4511
mp 243 313 4512
intro 4513
dne 4514
intro 4515
intro 4516
gen 4517
gen 4518
gen 4519
gen 4520
mp 266 3937 4521
intro 4522
+ 432 3737
= 3783 4524
imp 4525 83
all 4526
imp 4527 83
= 3794 1152
imp 4529 83
all 4530
imp 4531 83
* 1 6
+ 3700 4533
= 4534 4524
spec 4530 4533 313
+ 1201 434
* 5 150
+ 4537 4538
+ 1200 436
= 4539 4540
+ 287 150
= 1 4542
refl 4033
law 4544
subst 4543 4033 287 313 4545
subst 2807 287 4033 4546 2816
* 121 4542
+ 4548 3843
+ 4549 4538
* 1 4542
+ 4551 436
= 4550 4552
= 1 106
= 1 1204
refl 107
law 4556
subst 4555 107 17 313 4557
refl 17
law 4559
subst 4554 17 107 4558 4560
* 1204 287
+ 4548 4562
+ 4563 4538
= 4564 1
+ 3737 3737
+ 106 4566
+ 226 4567
+ 3713 4568
+ 64 4569
+ 1 4570
* 107 4033
+ 4572 3737
* 1204 4542
+ 4574 436
= 1 4575
= 4575 1
+ 3713 4285
+ 64 4578
+ 1 4579
+ 4580 3737
+ 121 436
+ 245 4582
+ 430 4583
+ 230 4584
+ 5 4585
+ 4586 436
= 4587 1
+ 4579 3737
+ 1 4589
+ 4585 436
+ 5 4591
= 4592 8
= 4591 1
+ 4578 3737
+ 64 4595
+ 4584 436
+ 230 4597
= 4598 4060
= 4597 1
+ 4285 3737
+ 3713 4601
+ 4583 436
+ 430 4603
+ 430 1
= 4604 4605
= 4603 1
+ 4284 3737
+ 226 4608
+ 4582 436
+ 245 4610
= 4611 4063
+ 4582 1
+ 436 1
+ 121 4614
= 4613 4615
+ 287 5
+ 4617 1
= 4618 4169
all 4619
spec 23 106 313
spec 4620 3737 4621
spec 4616 3737 4622
refl 4609
law 4624
subst 4612 4608 4567 4623 4625
+ 4583 1
+ 245 4613
= 4627 4628
+ 434 5
+ 4630 1
+ 434 8
= 4631 4632
all 4633
spec 23 226 313
spec 4634 4284 4635
spec 4629 3737 4636
subst 4607 4609 4568 4626 4637
refl 4602
law 4639
subst 4606 4601 4568 4638 4640
+ 4584 1
+ 430 4627
= 4642 4643
+ 433 5
+ 4645 1
= 4646 934
all 4647
spec 23 3713 313
spec 4648 4285 4649
spec 4644 3737 4650
subst 4600 4602 4569 4641 4651
refl 4596
law 4653
subst 4599 4595 4569 4652 4654
+ 4585 1
+ 230 4642
= 4656 4657
spec 4082 4578 4083
spec 4658 3737 4659
subst 4594 4596 4570 4655 4660
refl 4590
law 4662
subst 4593 4589 4570 4661 4663
+ 4586 1
+ 5 4656
= 4665 4666
spec 22 4579 2223
spec 4667 3737 4668
subst 4588 4590 4571 4664 4669
+ 1 436
= 4575 4671
= 4574 1
* 2761 4092
+ 51 397
* 306 4675
= 4676 1
+ 64 3713
+ 1 4678
+ 4679 4285
+ 230 430
+ 5 4681
+ 4682 4583
= 4683 1
+ 4678 4285
+ 1 4685
+ 4681 4583
+ 5 4687
= 4688 8
+ 4681 1
+ 230 4605
= 4690 4691
spec 4082 3713 4083
spec 4692 4285 4693
refl 4686
law 4695
subst 4689 4685 4579 4694 4696
+ 4682 1
+ 5 4690
= 4698 4699
spec 22 4678 2223
spec 4700 4285 4701
subst 4684 4686 4580 4697 4702
* 1 4092
+ 4704 4341
* 5 4675
* 121 4675
+ 4706 4707
= 4708 1
+ 4679 4341
+ 4682 4707
= 4711 4698
= 4707 1
+ 226 3737
+ 106 4714
+ 121 4063
+ 245 122
= 4716 4717
spec 4172 226 4173
spec 4718 3737 4719
* 121 51
* 121 397
+ 4721 4722
= 4723 1
+ 121 4722
= 4725 122
= 4722 1
+ 127 436
= 4728 4671
= 1201 3713
spec 66 106 313
spec 4730 5 4731
refl 4361
law 4733
subst 4729 129 226 4732 4734
* 121 25
+ 127 1201
= 4736 4737
* 287 8
+ 347 1218
= 4739 4740
all 4741
spec 74 106 313
spec 4742 5 4743
spec 4738 121 4744
subst 4727 4361 4714 4735 4745
refl 4357
law 4747
subst 4726 4353 4714 4746 4748
+ 1 4722
= 4723 4750
spec 53 106 313
refl 4354
law 4753
subst 4751 4352 106 4752 4754
subst 4724 4357 4715 4749 4755
* 121 504
+ 4721 1201
= 4757 4758
spec 4742 51 4743
spec 4759 306 4760
subst 4713 4354 4715 4756 4761
subst 4713 4715 4285 4720 4762
refl 4710
law 4764
subst 4712 4341 4285 4763 4765
+ 1 4707
= 4708 4767
= 4706 1
* 1 306
+ 52 4770
* 5 397
+ 1258 4772
= 4773 1
+ 1 4770
+ 5 4772
= 4776 8
* 5 25
+ 230 59
= 4778 4779
spec 74 1 313
spec 73 5 4781
spec 4780 121 4782
refl 4775
law 4784
subst 4777 4770 4678 4783 4785
+ 1 4772
= 4773 4787
refl 4771
law 4789
subst 4788 52 1 1376 4790
subst 4774 4775 4679 4786 4791
= 4233 4240
spec 73 51 4781
spec 4793 306 4794
subst 4769 4771 4679 4792 4795
refl 4705
law 4797
subst 4768 4704 4679 4796 4798
subst 4709 4710 4680 4766 4799
* 306 1
+ 59 1201
= 4801 4802
spec 79 106 1384
spec 4803 4092 4804
subst 4677 4705 4680 4800 4805
subst 4677 4680 4580 4703 4806
* 2761 4033
* 306 4542
= 4809 4801
= 4542 1
+ 51 17
+ 287 4812
= 4813 1
+ 287 17
+ 51 4815
= 4816 504
+ 1 287
= 3966 4818
spec 15 121 313
spec 4819 5 4820
refl 4157
law 4822
subst 4817 1204 306 4821 4823
+ 287 504
+ 51 3966
= 4825 4826
+ 285 8
+ 285 1
+ 5 4829
= 4828 4830
all 4831
spec 34 121 313
spec 4832 51 4833
spec 4827 5 4834
subst 4814 4157 4092 4824 4835
= 4542 3966
= 150 1
spec 4237 51 4238
+ 17 51
= 1 4840
= 4840 1
+ 17 0
s 4843
= 4844 175
add0 5
law 4846
refl 4188
law 4848
subst 4845 4187 5 4847 4849
addS 5 0
law 4851
subst 4842 4188 6 4850 4852
refl 4182
law 4854
subst 4841 4182 6 4853 4855
subst 4838 4182 1401 4839 4856
subst 4837 6 1401 4857 4545
subst 4811 4154 4092 4836 4858
refl 4808
law 4860
subst 4810 4033 4092 4859 4861
= 4574 4551
refl 4572
law 4864
subst 4863 107 2761 4162 4865
subst 4673 4808 4674 4862 4866
subst 4673 4674 4580 4807 4867
refl 4573
law 4869
subst 4672 4572 4580 4868 4870
subst 4577 4581 4571 4670 4871
subst 4576 4573 4571 4872 4870
+ 1 64
+ 4569 4874
+ 436 436
+ 121 4876
+ 245 4877
+ 430 4878
+ 5 230
+ 4879 4880
= 4881 1
+ 64 4568
+ 1 4883
+ 3713 4884
+ 230 4878
+ 5 4886
+ 430 4887
= 4888 1
+ 3713 4883
+ 1 4890
+ 430 4886
+ 5 4892
= 4893 8
+ 430 4060
= 4895 4691
all 936
spec 34 3713 313
spec 4897 64 4898
spec 4896 4568 4899
refl 4891
law 4901
subst 4894 4890 4570 4900 4902
+ 430 8
+ 5 4605
= 4904 4905
spec 4897 1 4898
spec 4906 4883 4907
subst 4889 4891 4571 4903 4908
+ 4568 4874
+ 3713 4910
+ 4878 4880
+ 430 4912
= 4913 4605
= 4912 1
+ 64 4567
+ 1 4916
+ 226 4917
+ 230 4877
+ 5 4919
+ 245 4920
= 4921 1
+ 226 4916
+ 1 4923
+ 245 4919
+ 5 4925
= 4926 8
+ 245 4060
+ 230 4063
= 4928 4929
+ 434 1
+ 5 4931
= 4632 4932
all 4933
spec 34 226 313
spec 4934 64 4935
spec 4930 4567 4936
refl 4924
law 4938
subst 4927 4923 4883 4937 4939
+ 5 4063
= 4331 4941
spec 4934 1 4935
spec 4942 4916 4943
subst 4922 4924 4884 4940 4944
+ 4567 4874
+ 226 4946
+ 4877 4880
+ 245 4948
= 4949 4063
= 4948 1
+ 64 4566
+ 1 4952
+ 106 4953
+ 230 4876
+ 5 4955
+ 121 4956
= 4957 1
+ 106 4952
+ 1 4959
+ 121 4955
+ 5 4961
= 4962 8
+ 121 4060
+ 230 122
= 4964 4965
spec 4172 64 4173
spec 4966 4566 4967
refl 4960
law 4969
subst 4963 4959 4916 4968 4970
spec 4172 1 4173
spec 4301 4952 4972
subst 4958 4960 4917 4971 4973
+ 4566 4874
+ 106 4975
+ 4876 4880
+ 121 4977
= 4978 122
= 4977 1
+ 64 3737
+ 1 4981
+ 3737 4982
+ 230 436
+ 5 4984
+ 436 4985
= 4986 1
+ 3737 4981
+ 1 4988
+ 436 4984
+ 5 4990
= 4991 8
+ 436 4060
+ 230 4614
= 4993 4994
all 720
spec 34 3737 313
spec 4996 64 4997
spec 4995 3737 4998
refl 4989
law 5000
subst 4992 4988 4952 4999 5001
+ 436 8
+ 5 4614
= 5003 5004
spec 4996 1 4997
spec 5005 4981 5006
subst 4987 4989 4953 5002 5007
+ 3737 4874
+ 3737 5009
+ 436 4880
+ 436 5011
= 5012 4614
= 5011 1
+ 3737 64
+ 1 5015
+ 436 230
+ 5 5017
= 5018 8
= 4614 4671
spec 15 3737 313
spec 5020 64 5021
refl 5016
law 5023
subst 5019 5015 4981 5022 5024
spec 5005 64 5006
subst 5014 5016 4982 5025 5026
refl 5010
law 5028
subst 5013 5009 4982 5027 5029
+ 4876 1
+ 436 4614
= 5031 5032
+ 464 5
+ 5034 1
= 5035 718
all 5036
spec 23 3737 313
spec 5037 3737 5038
spec 5033 4874 5039
subst 4980 5010 4983 5030 5040
subst 4980 4983 4953 5008 5041
refl 4976
law 5043
subst 4979 4975 4953 5042 5044
+ 4877 1
+ 121 5031
= 5046 5047
spec 4620 4566 4621
spec 5048 4874 5049
subst 4951 4976 4954 5045 5050
subst 4951 4954 4917 4974 5051
refl 4947
law 5053
subst 4950 4946 4917 5052 5054
+ 4878 1
+ 245 5046
= 5056 5057
spec 4634 4567 4635
spec 5058 4874 5059
subst 4915 4947 4918 5055 5060
subst 4915 4918 4884 4945 5061
refl 4911
law 5063
subst 4914 4910 4884 5062 5064
+ 4879 1
+ 430 5056
= 5066 5067
spec 4648 4568 4649
spec 5068 4874 5069
subst 4882 4911 4885 5065 5070
subst 4882 4885 4571 4909 5071
+ 4569 4533
+ 4879 4538
= 5074 5066
= 4538 1
* 1 1401
* 5 4812
= 5078 1
+ 52 64
+ 1258 230
+ 1 230
= 5081 5082
refl 5080
law 5084
subst 5083 52 1 1376 5085
spec 4793 5 4794
subst 5079 5080 4874 5086 5087
= 4538 59
refl 4533
law 5090
subst 5089 6 1401 4857 5091
subst 5076 5077 4874 5088 5092
refl 5073
law 5094
subst 5075 4533 4874 5093 5095
+ 1 4538
= 4564 5097
* 107 121
+ 4278 5099
= 4563 1
+ 3713 3737
+ 4285 5102
+ 4583 1161
= 5104 1
+ 3713 4567
+ 226 5106
+ 245 4605
+ 430 4063
= 5108 5109
spec 4934 3713 4935
spec 5110 4567 5111
+ 4284 5102
+ 226 5113
+ 4582 1161
+ 245 5115
= 5116 4063
= 5115 1
+ 3713 4566
+ 106 5119
+ 121 4605
+ 430 122
= 5121 5122
spec 4172 3713 4173
spec 5123 4566 5124
+ 3737 5102
+ 106 5126
+ 436 1161
+ 121 5128
= 5129 122
+ 436 4605
+ 430 4614
= 5131 5132
spec 4996 3713 4997
spec 5133 3737 5134
refl 5127
law 5136
subst 5130 5126 5119 5135 5137
spec 4616 5102 4622
subst 5118 5127 5120 5138 5139
subst 5118 5120 5106 5125 5140
refl 5114
law 5142
subst 5117 5113 5106 5141 5143
spec 4629 5102 4636
subst 5105 5114 5107 5144 5145
subst 5105 5107 4569 5112 5146
+ 4285 5099
+ 4583 4562
= 5149 4627
= 4562 1
* 2761 121
spec 4803 121 4804
= 4562 3843
refl 5099
law 5155
subst 5154 107 2761 4162 5156
subst 5151 5152 5102 5153 5157
refl 5148
law 5159
subst 5150 5099 5102 5158 5160
+ 1 4562
= 4563 5162
= 4548 1
= 4548 1201
refl 4278
law 5166
subst 5165 4033 4092 4859 5167
subst 5164 4341 4285 4763 5168
refl 5100
law 5170
subst 5163 4278 4285 5169 5171
subst 5101 5148 5103 5161 5172
subst 5101 5103 4569 5147 5173
+ 5100 4533
refl 5175
law 5176
subst 5098 5100 4569 5174 5177
subst 4565 5073 4875 5096 5178
subst 4565 4875 4571 5072 5179
subst 4565 4571 4573 4873 5180
subst 4553 107 17 4561 5181
subst 4541 4033 287 4547 5182
mp 4535 4536 5183
intro 5184
mp 4532 313 5185
intro 5186
gen 5187
mp 110 313 5188
intro 5189
dne 5190
intro 5191
mp 3939 5192 4508
mp 4528 313 5193
intro 5194
gen 5195
mp 243 313 5196
intro 5197
dne 5198
intro 5199
intro 5200
gen 5201
gen 5202
gen 5203
gen 5204
mp 260 4523 5205
intro 5206
imp 126 83
= 107 121
imp 5209 83
all 5210
imp 5211 83
imp 3912 83
+ 227 226
+ 230 229
= 5214 5215
spec 180 1 313
mp 174 5217 313
+ 121 175
= 5219 287
* 106 175
+ 5221 4408
+ 202 4408
= 5222 5223
= 5221 202
* 121 175
= 5226 5221
imp 5227 3833
* 287 175
= 5229 203
= 287 5
imp 5230 5231
all 5232
spec 211 106 313
spec 5233 17 5234
spec 5228 1 5235
= 3954 214
= 3953 213
imp 5237 5238
* 287 150
+ 5240 1
= 5241 8
= 5240 5
imp 5242 5243
all 5244
spec 40 5221 313
spec 5245 202 5246
spec 5239 4408 5247
mp 5224 5248 313
mp 5225 5236 5249
intro 5250
+ 434 436
+ 3953 5252
= 5253 1
* 106 5219
+ 245 5255
+ 287 6
* 121 5257
+ 434 5258
= 5259 1
* 17 5219
+ 3737 5261
* 106 5257
+ 436 5263
= 5264 1
+ 17 4408
+ 227 5266
+ 213 5252
= 1 5268
= 5268 1
+ 4405 4408
spec 4419 4408 4420
+ 1 5252
= 5268 5273
refl 5223
law 5275
subst 5274 202 4405 4458 5276
subst 5270 5271 5267 5272 5277
subst 5269 5223 5267 5278 5276
+ 227 4052
+ 3737 5280
+ 106 434
+ 226 5282
+ 436 5283
= 5284 1
+ 3737 4052
+ 227 5286
+ 436 5282
+ 226 5288
= 5289 4292
= 5288 1
+ 17 3945
+ 106 4013
= 5293 107
spec 5020 245 5021
refl 5292
law 5296
subst 5294 3945 4408 5295 5297
+ 436 107
+ 106 4614
= 5299 5300
spec 4996 17 4997
spec 5301 245 5302
subst 5291 5292 5266 5298 5303
refl 5287
law 5305
subst 5290 5286 5266 5304 5306
+ 436 4292
+ 226 4614
= 5308 5309
spec 4996 227 4997
spec 5310 4052 5311
subst 5285 5287 5267 5307 5312
= 5264 4614
= 5263 1
+ 51 4159
* 17 5316
+ 5 287
+ 51 5318
* 106 5319
= 5320 1
+ 227 245
+ 17 5322
spec 4347 245 4348
* 17 4159
+ 4108 5325
* 106 5318
+ 4352 5327
= 5328 1
+ 17 5325
+ 106 5327
= 5331 107
= 5327 1
+ 70 245
+ 129 434
+ 1 434
= 5335 5336
refl 5334
law 5338
subst 5337 70 227 4365 5339
spec 4128 121 4375
subst 5333 5334 5322 5340 5341
refl 5330
law 5343
subst 5332 5325 5322 5342 5344
+ 1 5327
= 5328 5346
refl 5326
law 5348
subst 5347 4108 17 4383 5349
subst 5329 5330 5323 5345 5350
spec 4390 4159 4391
subst 5321 5326 5323 5351 5352
subst 5321 5323 5280 5324 5353
= 5263 1200
= 5257 1
+ 287 1401
= 5357 1
+ 51 4617
= 5359 504
spec 4819 1 4820
refl 4167
law 5362
subst 5360 122 4159 5361 5363
spec 4827 1 4834
subst 5358 4167 5316 5364 5365
= 5257 3966
refl 5219
law 5368
subst 5367 175 504 4201 5369
subst 5356 4166 5316 5366 5370
refl 5261
law 5372
subst 5355 5219 5316 5371 5373
subst 5315 5317 5280 5354 5374
refl 5262
law 5376
subst 5314 5261 5280 5375 5377
subst 5265 5281 5267 5313 5378
subst 5265 5267 5223 5279 5379
+ 434 1201
+ 436 1200
= 5381 5382
= 1 5257
subst 5384 5219 287 313 5369
subst 5383 287 5219 5385 313
subst 5260 5262 5223 5380 5386
+ 245 4284
+ 229 5388
= 1 5259
+ 229 4284
+ 245 5391
+ 248 1
+ 434 5393
+ 248 4931
= 5394 5395
all 1461
spec 34 245 313
spec 5397 229 5398
spec 5396 4284 5399
= 5259 4931
= 5258 1
* 106 5316
* 121 5319
= 5404 1
+ 229 3737
+ 106 5406
+ 121 5393
+ 248 122
= 5408 5409
spec 4172 229 4173
spec 5410 3737 5411
* 106 4159
+ 4352 5413
* 121 5318
+ 4721 5415
= 5416 1
+ 106 5413
+ 121 5415
= 5419 122
= 5415 1
+ 1200 3737
+ 4370 436
= 5423 4671
spec 4730 1 4731
refl 5422
law 5426
subst 5424 1200 229 5425 5427
spec 4742 1 4743
spec 4372 121 5429
subst 5421 5422 5406 5428 5430
refl 5418
law 5432
subst 5420 5413 5406 5431 5433
+ 1 5415
= 5416 5435
refl 5414
law 5437
subst 5436 4352 106 4752 5438
subst 5417 5418 5407 5434 5439
spec 4759 4159 4760
subst 5405 5414 5407 5440 5441
subst 5405 5407 5391 5412 5442
= 5258 1201
refl 5255
law 5445
subst 5444 5219 5316 5371 5446
subst 5402 5403 5391 5443 5447
refl 5256
law 5449
subst 5401 5255 5391 5448 5450
subst 5260 5392 5389 5400 5451
subst 5390 5256 5389 5452 5450
+ 229 106
+ 5454 4408
+ 248 121
+ 5456 5252
= 5457 1
+ 229 4412
+ 121 5252
+ 248 5460
= 5461 5393
+ 121 4931
+ 434 122
= 5463 5464
spec 4172 245 4173
spec 5465 3737 5466
refl 5459
law 5468
subst 5462 4412 5388 5467 5469
+ 5456 1
= 5471 5409
+ 432 5
+ 5473 1
+ 432 8
= 5474 5475
all 5476
spec 23 229 313
spec 5477 106 5478
spec 5472 4408 5479
subst 5458 5459 5389 5470 5480
= 5253 5273
= 3953 1
* 121 1401
= 5484 1
+ 106 229
spec 4160 229 4161
+ 4721 4370
= 5488 1
+ 106 1200
+ 121 4370
= 5491 122
refl 5490
law 5493
subst 5492 1200 229 5425 5494
+ 1 4370
= 5488 5496
refl 4389
law 5498
subst 5497 4352 106 4752 5499
subst 5489 5490 5486 5495 5500
spec 4759 1 4760
subst 5485 4389 5486 5501 5502
subst 5485 5486 5454 5487 5503
= 3953 1201
refl 5221
law 5506
subst 5505 175 504 4201 5507
subst 5483 4388 5454 5504 5508
refl 5222
law 5510
subst 5482 5221 5454 5509 5511
subst 5254 5455 5389 5481 5512
subst 5254 5389 5256 5453 5513
subst 5254 5256 5223 5387 5514
mp 5224 5251 5515
intro 5516
= 3966 285
= 1 6
subst 3717 5 175 313 3719
refl 175
law 5521
subst 5519 175 5 5520 5522
subst 5518 5 175 5523 313
mp 5220 5517 5524
mp 224 313 5525
intro 5526
gen 5527
mp 178 5218 5528
intro 5529
dne 5530
intro 5531
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 5537
subst 5536 1 0 313 5538
= 1 2825
refl 4486
law 5541
subst 5540 4486 106 4491 5542
subst 5535 0 1 5539 5543
subst 5534 107 121 313 5544
mp 5533 313 5545
intro 5546
mp 174 5532 5547
mp 37 313 5548
intro 5549
gen 5550
mp 5211 313 5551
intro 5552
dne 5553
intro 5554
+ 226 245
= 5556 1
+ 249 248
= 1 5558
+ 249 1
+ 1 249
= 5560 5561
spec 15 230 313
spec 5562 229 5563
refl 5215
law 5565
subst 5559 5215 231 5564 5566
subst 3707 231 5215 5567 313
= 1 246
= 4063 4118
spec 15 226 313
spec 5570 227 5571
refl 228
law 5573
subst 5569 228 5214 5572 5574
subst 5557 228 5215 5568 5575
mp 5216 5555 5576
intro 5577
subst 4554 17 106 313 4560
mp 224 313 5579
intro 5580
mp 5213 5578 5581
intro 5582
= 3966 5
imp 5584 83
all 5585
imp 5586 83
imp 5587 83
= 8 287
imp 5589 83
all 5590
imp 5591 83
imp 5588 5592
spec 188 106 313
spec 5593 17 5594
mp 5208 5595 313
mp 5212 5583 5596
mp 98 313 5597
intro 5598
+ 287 175
= 5600 121
+ 434 432
+ 202 5602
+ 5221 5602
= 5603 5604
= 202 5221
= 5221 5226
imp 5607 5533
= 5226 203
= 121 5
imp 5609 5610
all 5611
spec 211 17 313
spec 5612 106 5613
spec 5608 1 5614
= 214 3954
= 213 3953
imp 5616 5617
= 3987 8
= 3978 5
imp 5619 5620
all 5621
spec 40 202 313
spec 5622 5221 5623
spec 5618 5602 5624
mp 5605 5625 313
mp 5606 5615 5626
subst 4554 17 106 5627 4560
intro 5628
+ 437 435
+ 213 5630
= 5631 1
* 17 5600
+ 434 5633
+ 285 6
* 106 5635
+ 437 5636
= 5637 1
* 106 5600
+ 432 5639
* 121 5635
+ 435 5641
= 5642 1
+ 432 5282
+ 229 5644
+ 3953 5630
= 1 5646
= 5646 1
+ 5454 1614
+ 5456 1617
= 5650 1
+ 106 1614
+ 229 5652
+ 121 1617
+ 248 5654
= 5655 5393
+ 121 531
+ 435 122
= 5657 5658
spec 4172 432 4173
spec 5659 434 5660
refl 5653
law 5662
subst 5656 5652 5644 5661 5663
spec 5472 1614 5479
subst 5651 5653 5645 5664 5665
+ 5454 5602
+ 5456 5630
= 5668 5471
= 540 1457
spec 15 434 313
spec 5670 432 5671
refl 5667
law 5673
subst 5669 5602 1614 5672 5674
+ 1 5630
= 5646 5676
refl 5604
law 5678
subst 5677 5221 5454 5509 5679
subst 5648 5667 5649 5675 5680
subst 5648 5649 5645 5666 5681
subst 5647 5604 5645 5682 5679
+ 229 5282
+ 432 5684
+ 435 5393
+ 248 531
= 5686 5687
spec 1447 229 1448
spec 5688 5282 5689
= 5642 531
= 5641 1
+ 51 4818
* 106 5693
+ 5 285
+ 51 5695
* 121 5696
= 5697 1
+ 229 434
+ 106 5699
spec 5410 434 5411
* 106 4818
+ 4352 5702
* 121 5695
+ 4721 5704
= 5705 1
+ 106 5702
+ 121 5704
= 5708 122
= 5704 1
+ 1200 434
+ 4370 437
= 5712 1457
refl 5711
law 5714
subst 5713 1200 229 5425 5715
spec 4372 287 5429
subst 5710 5711 5699 5716 5717
refl 5707
law 5719
subst 5709 5702 5699 5718 5720
+ 1 5704
= 5705 5722
refl 5703
law 5724
subst 5723 4352 106 4752 5725
subst 5706 5707 5700 5721 5726
spec 4759 4818 4760
subst 5698 5703 5700 5727 5728
subst 5698 5700 5684 5701 5729
= 5641 1201
= 5635 1
+ 285 1401
= 5733 1
+ 285 5
+ 51 5735
= 5736 504
+ 1 285
= 4829 5738
spec 15 287 313
spec 5739 1 5740
refl 4826
law 5742
subst 5737 3966 4818 5741 5743
+ 285 504
+ 51 4829
= 5745 5746
+ 290 8
+ 5 2571
= 5748 5749
all 5750
spec 34 287 313
spec 5751 51 5752
spec 5747 1 5753
subst 5734 4826 5693 5744 5754
= 5635 4829
refl 5600
law 5757
subst 5756 175 504 4201 5758
subst 5732 4825 5693 5755 5759
refl 5639
law 5761
subst 5731 5600 5693 5760 5762
subst 5692 5694 5684 5730 5763
refl 5640
law 5765
subst 5691 5639 5684 5764 5766
subst 5643 5685 5645 5690 5767
subst 5643 5645 5604 5683 5768
+ 437 1200
+ 435 1201
= 5770 5771
= 1 5635
subst 5773 5600 121 313 5758
subst 5772 121 5600 5774 313
subst 5638 5640 5604 5769 5775
+ 17 1614
+ 227 5777
= 1 5637
+ 17 432
+ 227 5780
+ 434 5781
+ 106 435
+ 226 5783
+ 437 5784
= 5785 1
+ 434 5780
+ 227 5787
+ 437 5783
+ 226 5789
= 5790 4292
= 5789 1
+ 17 5602
+ 106 5630
= 5794 107
refl 5793
law 5796
subst 5795 5602 1614 5672 5797
+ 437 107
+ 106 540
= 5799 5800
spec 1465 17 1466
spec 5801 432 5802
subst 5792 5793 5777 5798 5803
refl 5788
law 5805
subst 5791 5787 5777 5804 5806
+ 437 4292
+ 226 540
= 5808 5809
spec 1465 227 1466
spec 5810 5780 5811
subst 5786 5788 5778 5807 5812
= 5637 540
= 5636 1
* 17 5693
* 106 5696
= 5817 1
+ 227 432
+ 17 5819
spec 4347 432 4348
* 17 4818
+ 4108 5822
* 106 5695
+ 4352 5824
= 5825 1
+ 17 5822
+ 106 5824
= 5828 107
= 5824 1
+ 70 432
+ 129 435
= 5832 1855
refl 5831
law 5834
subst 5833 70 227 4365 5835
spec 4128 287 4375
subst 5830 5831 5819 5836 5837
refl 5827
law 5839
subst 5829 5822 5819 5838 5840
+ 1 5824
= 5825 5842
refl 5823
law 5844
subst 5843 4108 17 4383 5845
subst 5826 5827 5820 5841 5846
spec 4390 4818 4391
subst 5818 5823 5820 5847 5848
subst 5818 5820 5781 5821 5849
= 5636 1200
refl 5633
law 5852
subst 5851 5600 5693 5760 5853
subst 5815 5816 5781 5850 5854
refl 5634
law 5856
subst 5814 5633 5781 5855 5857
subst 5638 5782 5778 5813 5858
subst 5779 5634 5778 5859 5857
+ 4405 1614
spec 4419 1614 4420
+ 4405 5602
+ 4407 5630
= 5864 4418
refl 5863
law 5866
subst 5865 5602 1614 5672 5867
= 5631 5676
refl 5603
law 5870
subst 5869 202 4405 4458 5871
subst 5632 5863 5861 5868 5872
subst 5632 5861 5778 5862 5873
subst 5632 5778 5634 5860 5874
subst 5632 5634 5604 5776 5875
mp 5605 5629 5876
intro 5877
= 4829 287
subst 5879 5 175 5523 313
mp 5601 5878 5880
mp 224 313 5881
intro 5882
gen 5883
mp 178 5218 5884
intro 5885
dne 5886
intro 5887
= 287 1
= 287 3966
subst 5890 0 1 5539 2832
subst 5889 122 106 313 5891
mp 3833 313 5892
intro 5893
mp 174 5888 5894
mp 37 313 5895
intro 5896
gen 5897
mp 125 313 5898
intro 5899
dne 5900
mp 98 313 5901
intro 5902
mp 5208 5599 5903
intro 5904
dne 5905
intro 5906
intro 5907
gen 5908
gen 5909
gen 5910
gen 5911
mp 238 5207 5912
intro 5913
imp 111 83
imp 3917 3899
spec 104 17 313
spec 5916 5 5917
imp 5225 224
spec 5612 5 5613
spec 5919 1 5920
+ 215 1
= 5922 213
imp 5923 83
all 5924
imp 5925 83
= 3987 5
imp 5927 83
all 5928
imp 5929 83
= 8 3978
imp 5931 83
all 5932
imp 5933 83
imp 5934 4430
imp 5930 5935
spec 196 202 313
spec 5936 203 5937
mp 219 5938 313
= 7 6
imp 5940 83
all 5941
imp 5942 83
= 25 106
imp 5944 83
all 5945
imp 5946 83
+ 3981 1
= 5948 4370
imp 5949 83
all 5950
imp 5951 83
imp 168 5952
imp 5212 5953
= 122 287
imp 5955 83
all 5956
imp 5957 83
= 128 347
imp 5959 83
all 5960
imp 5961 83
imp 102 5962
imp 5958 5963
all 5964
= 3966 106
imp 5966 83
all 5967
imp 5968 83
+ 341 1
= 5970 129
imp 5971 83
all 5972
imp 5973 83
imp 102 5974
imp 5969 5975
all 5976
all 5977
spec 138 5 313
spec 5978 17 5979
spec 5965 175 5980
spec 5954 175 5981
imp 3899 83
= 8 121
imp 5984 83
all 5985
imp 5986 83
imp 5983 5987
spec 188 17 313
spec 5988 5 5989
mp 5915 5990 313
mp 5947 5982 5991
spec 86 175 313
mp 5943 5992 5993
mp 5926 5939 5994
mp 204 5921 5995
mp 37 5918 5996
mp 111 313 5997
intro 5998
mp 111 313 313
intro 6000
mp 5915 5999 6001
intro 6002
dne 6003
intro 6004
gen 6005
gen 6006
gen 6007
mp 223 5914 6008
intro 6009
= 203 202
imp 5606 3912
imp 5212 6012
= 5221 203
= 106 5
imp 6014 6015
imp 3895 6016
all 6017
spec 208 5 313
spec 6018 17 6019
spec 6013 1 6020
mp 5947 6021 5991
= 1 213
subst 6023 202 203 313 4456
mp 6011 6022 6024
subst 3717 5 17 6025 3719
mp 37 313 6026
intro 6027
imp 126 5919
imp 3970 5611
all 6030
spec 208 17 313
spec 6031 5 6032
spec 6029 1 6033
mp 111 6034 313
mp 204 6035 313
mp 37 313 6036
intro 6037
mp 5915 6028 6038
intro 6039
dne 6040
intro 6041
gen 6042
gen 6043
gen 6044
mp 212 6010 6045
intro 6046
= 4533 0
subst 5534 107 17 313 5544
intro 6049
+ 64 1
= 6051 0
= 4060 0
imp 6053 173
spec 200 64 313
spec 6054 1 6055
+ 230 5
= 6057 1
= 1 4538
mulS 1 5
law 6060
subst 6059 4533 6051 6061 5091
subst 6058 4533 0 313 6062
mp 6052 6056 6063
mp 173 6050 6064
intro 6065
+ 213 4533
+ 213 0
= 6067 6068
= 5097 4185
= 4538 0
imp 6070 6071
* 17 239
+ 1 6073
= 6074 13
= 6073 5
imp 6075 6076
all 6077
spec 46 4533 313
spec 6078 0 6079
spec 6072 213 6080
+ 3978 4538
= 6082 1
* 107 6
* 1204 150
= 6085 1
= 3981 1
+ 3978 0
= 1 6088
add0 213
law 6090
refl 6068
law 6092
subst 6089 6068 213 6091 6093
= 1 3978
refl 213
law 6096
subst 6095 213 215 313 6097
subst 6087 213 6068 6094 6098
* 1 150
= 6085 6100
refl 6084
law 6102
subst 6101 107 17 313 6103
subst 6086 215 6068 6099 6104
+ 64 4407
+ 1 6106
= 1 6085
* 2761 1401
* 306 4812
= 6110 1
+ 4874 4407
+ 4880 1
+ 5 4060
= 6113 6114
spec 22 64 2223
spec 6115 4407 6116
+ 5077 4431
* 121 4812
+ 5078 6119
= 6120 1
+ 4874 4431
+ 4880 6119
= 6123 6113
= 6119 1
+ 106 226
spec 4160 226 4161
+ 4721 127
= 6128 1
+ 121 127
= 6130 122
refl 4440
law 6132
subst 6131 129 226 4732 6133
+ 1 127
= 6128 6135
refl 4437
law 6137
subst 6136 4352 106 4752 6138
subst 6129 4440 6126 6134 6139
spec 4759 5 4760
subst 6125 4437 6126 6140 6141
subst 6125 6126 4407 6127 6142
refl 6122
law 6144
subst 6124 4431 4407 6143 6145
+ 1 6119
= 6120 6147
refl 6118
law 6149
subst 6148 5077 4874 5088 6150
subst 6121 6122 6112 6146 6151
spec 4803 1401 4804
subst 6111 6118 6112 6152 6153
subst 6111 6112 6107 6117 6154
* 2761 6
* 306 150
= 6157 4801
refl 6156
law 6159
subst 6158 6 1401 4857 6160
subst 6101 107 2761 4162 6103
subst 6086 6156 6109 6161 6162
subst 6086 6109 6107 6155 6163
subst 6108 6084 6107 6164 6103
+ 4407 4874
+ 245 121
+ 6167 4880
= 6168 1
+ 64 106
+ 1 6170
+ 226 6171
+ 230 121
+ 5 6173
+ 245 6174
= 6175 1
+ 226 6170
+ 1 6177
+ 245 6173
+ 5 6179
= 6180 8
spec 4930 106 4936
refl 6178
law 6183
subst 6181 6177 6106 6182 6184
spec 4942 6170 4943
subst 6176 6178 6107 6185 6186
+ 106 4874
+ 226 6188
+ 121 4880
+ 245 6190
= 6191 4063
= 6190 1
+ 106 64
+ 1 6194
+ 121 230
+ 5 6196
= 6197 8
spec 4160 64 4161
refl 6195
law 6200
subst 6198 6194 6170 6199 6201
spec 4301 64 4972
subst 6193 6195 6171 6202 6203
refl 6189
law 6205
subst 6192 6188 6171 6204 6206
+ 6167 1
= 6208 4717
spec 4634 106 4635
spec 6209 4874 6210
subst 6169 6189 6172 6207 6211
subst 6169 6172 6107 6187 6212
+ 4407 4533
+ 6167 4538
= 6215 6208
refl 6214
law 6217
subst 6216 4533 4874 5093 6218
= 6082 5097
= 3978 1
= 3978 1201
subst 6222 6 1401 4857 6097
subst 6221 4431 4407 6143 6223
refl 6067
law 6225
subst 6220 213 4407 6224 6226
subst 6083 6214 6166 6219 6227
subst 6083 6166 6107 6213 6228
subst 6083 6107 6084 6165 6229
subst 6083 6084 6068 6105 6230
mp 6069 6081 6231
mp 6048 6066 6232
mp 224 313 6233
intro 6234
gen 6235
mp 110 313 6236
intro 6237
dne 6238
intro 6239
intro 6240
gen 6241
gen 6242
gen 6243
mp 209 6047 6244
intro 6245
+ 5 175
= 6247 0
= 175 0
imp 6248 6249
imp 199 6250
all 6251
= 4185 0
= 0 0
imp 6253 6254
ind 199
refl 0
law 6257
intro 6258
mp 6255 6256 6259
= 9 0
nz 8
law 6262
s 18
= 6264 1
+ 17 6
= 1 6266
addS 5 1
law 6268
refl 6247
law 6270
subst 6267 6247 9 6269 6271
subst 6265 6247 0 313 6272
mp 6261 6263 6273
intro 6274
dne 6275
intro 6276
intro 6277
gen 6278
mp 6252 6260 6279
gen 6280
mp 201 6246 6281
intro 6282
= 151 17
imp 6284 83
all 6285
imp 6286 83
spec 163 5 313
= 240 17
imp 6289 83
all 6290
imp 6291 83
imp 102 3694
imp 6292 6293
= 3730 17
imp 6295 83
all 6296
imp 6297 83
imp 102 3916
imp 6298 6299
all 6300
spec 119 6 313
spec 6301 1 6302
spec 6294 5 6303
mp 169 3699 313
mp 168 6304 6305
mp 186 6306 313
mp 6287 6288 6307
intro 6308
dne 6309
intro 6310
intro 6311
gen 6312
gen 6313
mp 197 6283 6314
intro 6315
= 3730 106
imp 6317 83
all 6318
imp 6319 83
spec 6318 1 313
+ 121 17
= 1 6322
refl 140
law 6324
subst 6323 140 17 313 6325
subst 4554 17 140 6326 4560
= 4466 122
subst 4034 3938 4090 4203 4036
subst 4468 4090 3938 6329 4505
subst 6328 175 5 5520 6330
subst 4468 140 17 6327 6331
mp 6289 6321 6332
intro 6333
mp 6320 313 6334
intro 6335
gen 6336
mp 178 5218 6337
intro 6338
dne 6339
mp 6292 313 6340
intro 6341
= 106 107
= 1 4486
add0 17
law 6345
refl 4843
law 6347
subst 6344 4843 17 6346 6348
subst 6343 0 1 5539 6349
subst 3917 25 5 313 6350
mp 37 313 6351
intro 6352
dne 6353
mp 6292 313 6354
intro 6355
mp 174 6342 6356
intro 6357
dne 6358
mp 6292 313 6359
intro 6360
gen 6361
mp 101 313 6362
intro 6363
dne 6364
intro 6365
intro 6366
gen 6367
gen 6368
mp 193 6316 6369
intro 6370
imp 168 83
= 8 150
imp 6373 83
all 6374
imp 6375 83
imp 6372 6376
all 6377
imp 188 6378
all 6379
imp 91 83
imp 198 83
all 6382
imp 6383 83
imp 6381 6384
all 6385
ind 188
spec 91 1 313
mp 91 313 6388
intro 6389
dne 6390
intro 6391
gen 6392
mp 6386 6387 6393
= 25 239
imp 6395 83
all 6396
imp 6397 83
= 8 3729
imp 6399 83
all 6400
imp 6401 83
= 8 106
imp 6403 83
all 6404
imp 6405 83
spec 157 1 313
spec 156 17 6407
imp 115 83
spec 5988 1 313
= 3730 6
imp 6411 83
all 6412
imp 6413 83
imp 3899 6414
spec 157 17 313
spec 6415 1 6416
mp 115 6417 313
subst 3916 175 5 5520 6418
mp 6292 313 6419
intro 6420
mp 6409 6410 6421
mp 6406 6408 6422
subst 6402 175 5 5520 6423
mp 6398 313 6424
intro 6425
gen 6426
mp 178 5218 6427
intro 6428
dne 6429
mp 6376 313 6430
intro 6431
= 8 239
imp 6433 83
all 6434
imp 6435 83
spec 91 6 313
subst 6436 0 1 5539 6437
mp 6376 313 6438
intro 6439
mp 174 6432 6440
intro 6441
dne 6442
intro 6443
gen 6444
intro 6445
gen 6446
mp 6380 6394 6447
mp 189 6371 6448
intro 6449
imp 6249 83
= 6 175
imp 6452 83
all 6453
imp 6454 83
imp 6451 6455
imp 180 6456
all 6457
imp 6254 83
= 0 175
imp 6460 83
all 6461
imp 6462 83
imp 6459 6463
ind 180
mp 6254 313 6258
intro 6466
dne 6467
intro 6468
mp 6464 6465 6469
= 175 175
spec 6453 1 313
mp 6471 6472 5522
intro 6473
intro 6474
intro 6475
gen 6476
mp 6458 6470 6477
mp 181 6450 6478
intro 6479
mp 168 6304 313
spec 104 1 313
spec 103 5 6482
mp 5536 6483 3720
mp 186 6481 6484
mp 6287 6288 6485
intro 6486
intro 6487
gen 6488
gen 6489
mp 172 6480 6490
intro 6491
nz 1
law 6493
= 6247 4187
+ 1 6
= 6496 4185
= 6 0
imp 6497 6498
+ 1 150
= 6500 13
= 150 5
imp 6501 6502
all 6503
spec 46 175 313
spec 6504 0 6505
spec 6499 5 6506
= 6266 1
+ 150 5
= 6509 1
= 1 4843
refl 4187
law 6512
subst 6511 4187 5 4847 6513
subst 6510 5 4187 6514 313
+ 51 13
= 1 6509
+ 4812 5
= 6518 1
+ 51 18
= 6520 504
spec 4237 1 4238
refl 1525
law 6523
subst 6521 8 13 6522 6524
+ 4812 1
+ 51 25
= 6526 6527
spec 1527 5 1528
spec 6528 1 6529
subst 6519 1525 6516 6525 6530
= 6509 13
refl 7
law 6533
subst 6532 6 1401 4857 6534
subst 6510 1524 6516 6531 6535
subst 6517 7 6516 6536 6534
+ 5 504
+ 17 1401
= 6539 1
+ 17 504
= 6541 6527
spec 4102 51 4103
spec 6542 1 6543
subst 6540 1525 6516 6525 6544
= 6266 25
subst 6546 175 504 4201 6271
subst 6508 6538 6516 6545 6547
subst 6508 6516 7 6537 6548
subst 6508 7 4187 6515 6549
mp 6495 6507 6550
mp 6249 6494 6551
mp 83 313 6552
intro 6553
gen 6554
mp 161 313 6555
intro 6556
dne 6557
intro 6558
gen 6559
mp 164 6492 6560
intro 6561
= 240 150
imp 6563 83
all 6564
imp 6565 83
spec 6564 1 313
+ 239 5
= 6568 175
= 1 140
refl 25
law 6571
subst 6570 25 5 313 6572
subst 3717 5 25 6573 3719
= 6568 1
+ 51 42
s 25
s 140
= 1 6578
= 6578 1
+ 42 51
+ 5 106
+ 6582 51
= 6583 1
+ 1 4812
= 6538 1525
spec 34 1 313
spec 33 51 6587
spec 6586 17 6588
+ 1 4840
+ 5 4481
= 6591 8
spec 4434 51 4435
refl 6590
law 6594
subst 6592 4840 4812 6593 6595
+ 6582 1
= 6597 4100
spec 22 17 2223
spec 6598 51 6599
subst 6584 6590 6585 6596 6600
subst 6584 6585 6576 6589 6601
s 42
= 1 6583
+ 42 0
s 6605
+ 6582 0
s 6607
= 6608 175
add0 42
law 6610
refl 6606
law 6612
subst 6609 6605 42 6611 6613
addS 42 0
law 6615
subst 6584 6606 6603 6614 6616
refl 6581
law 6618
subst 6604 6581 6603 6617 6619
= 6578 175
spec 4434 1 4435
refl 6577
law 6623
subst 6621 25 42 6622 6624
subst 6580 6603 6581 6620 6625
subst 6580 6581 6576 6602 6626
subst 6579 6577 6576 6627 6624
+ 4469 5
= 6629 1
+ 51 140
= 6631 504
refl 6527
law 6633
subst 6632 25 42 6622 6634
= 4470 4156
spec 1527 17 1528
spec 6636 1 6637
subst 6630 6527 6576 6635 6638
= 6568 13
= 239 1
= 1 4481
= 4481 1
= 4487 175
refl 4844
law 6645
subst 6644 4843 17 6346 6646
addS 17 0
law 6648
subst 6643 4844 150 6647 6649
refl 4840
law 6651
subst 6642 4840 150 6650 6652
subst 6641 4840 4812 6593 6653
refl 151
law 6655
subst 6640 150 4812 6654 6656
subst 6575 6526 6576 6639 6657
subst 6575 6576 6577 6628 6658
subst 6569 25 5 6574 6659
mp 152 6567 6660
intro 6661
mp 6566 313 6662
intro 6663
gen 6664
mp 101 313 6665
intro 6666
dne 6667
intro 6668
gen 6669
gen 6670
mp 158 6562 6671
intro 6672
spec 124 1 313
+ 107 5
= 6675 18
= 4315 107
= 1204 106
imp 6677 6678
+ 4815 1
= 6680 8
= 4815 5
imp 6681 6682
all 6683
spec 40 107 313
spec 6684 17 6685
spec 6679 5 6686
+ 1204 17
= 6688 1
+ 1 6582
+ 6322 5
= 1 6691
= 6691 1
+ 17 121
+ 6694 5
= 6695 1
+ 5 2761
spec 4102 1 4103
spec 32 106 6698
+ 17 1204
= 6700 25
refl 4100
law 6702
subst 6701 107 2761 4162 6703
+ 6694 1
+ 17 122
= 6705 6706
spec 4068 106 4069
spec 6707 1 6708
subst 6696 4100 6697 6704 6709
subst 6696 6697 6690 6699 6710
= 6691 13
spec 4160 5 4161
refl 141
law 6714
subst 6712 140 6582 6713 6715
subst 6693 6597 6690 6711 6716
subst 6692 141 6690 6717 6715
+ 2761 5
+ 306 17
= 6720 1
+ 1 140
+ 5 6322
= 6723 8
refl 6722
law 6725
subst 6724 140 6582 6713 6726
+ 306 1
= 6728 4300
spec 22 106 2223
spec 6729 5 6730
subst 6721 6722 6690 6727 6731
= 6688 42
refl 6675
law 6734
subst 6733 107 2761 4162 6735
subst 6689 6719 6690 6732 6736
subst 6689 6690 141 6718 6737
subst 6689 141 18 313 6738
mp 6676 6687 6739
mp 108 6674 6740
intro 6741
mp 126 313 6742
intro 6743
gen 6744
mp 144 313 6745
intro 6746
dne 6747
intro 6748
gen 6749
gen 6750
gen 6751
mp 149 6673 6752
intro 6753
+ 288 1
= 6755 127
imp 6756 83
all 6757
imp 6758 83
+ 286 1
= 6760 288
imp 6761 83
all 6762
imp 6763 83
+ 226 1201
+ 288 6765
= 6766 127
spec 6762 6765 313
+ 245 64
+ 286 6769
= 6770 229
+ 285 17
= 1 6772
refl 4617
law 6774
subst 6773 4617 121 313 6775
subst 2826 121 4617 6776 2834
* 6772 5
+ 245 6778
+ 286 6779
* 6772 1
= 6780 6781
= 6780 1
+ 226 434
+ 3843 6784
+ 64 6785
* 4617 107
* 6772 1204
= 1 6788
= 6788 1
* 5318 2761
+ 17 285
* 6792 306
= 6793 1
+ 3843 434
+ 4095 6795
+ 230 245
+ 6797 1615
= 6798 1
+ 226 6795
+ 64 6800
+ 245 1615
+ 230 6802
= 6803 4060
+ 431 1
+ 245 6805
+ 431 4063
= 6806 6807
spec 4934 3843 4935
spec 6808 434 6809
refl 6801
law 6811
subst 6804 6800 6785 6810 6812
+ 6797 1
= 6814 4929
spec 4082 226 4083
spec 6815 6795 6816
subst 6799 6801 6786 6813 6817
* 287 2761
+ 4106 6819
* 285 306
+ 4109 6821
= 6822 1
+ 4095 6819
+ 6797 6821
= 6825 6814
= 6821 1
+ 1218 288
+ 342 286
= 6829 1
+ 3843 288
+ 431 286
= 6832 6805
refl 6831
law 6834
subst 6833 288 434 2666 6835
= 6829 2670
spec 1797 1 1798
refl 6828
law 6839
subst 6837 1218 3843 6838 6840
subst 6830 6831 6795 6836 6841
* 285 8
+ 342 1795
= 6843 6844
* 290 8
* 290 5
+ 6847 1805
= 6846 6848
all 6849
spec 74 287 313
spec 6850 1 6851
spec 6845 106 6852
subst 6827 6828 6795 6842 6853
refl 6824
law 6855
subst 6826 6819 6795 6854 6856
+ 1 6821
= 6822 6858
refl 6820
law 6860
subst 6859 4106 4095 4133 6861
subst 6823 6824 6796 6857 6862
* 6792 1
+ 70 1795
= 6864 6865
spec 1224 287 1225
spec 6866 2761 6867
subst 6794 6820 6796 6863 6868
subst 6794 6796 6786 6818 6869
* 5318 107
* 6792 1204
= 6872 6864
refl 6871
law 6874
subst 6873 107 2761 4162 6875
* 1 1204
= 6788 6877
spec 5739 5 5740
refl 6787
law 6880
subst 6878 4617 5318 6879 6881
subst 6790 6871 6791 6876 6882
subst 6790 6791 6786 6870 6883
subst 6789 6787 6786 6884 6881
+ 3843 226
+ 64 6886
+ 434 6887
+ 431 245
+ 230 6889
+ 437 6890
= 6891 1
+ 434 6886
+ 64 6893
+ 437 6889
+ 230 6895
= 6896 4060
= 6895 1
+ 434 226
+ 3843 6899
+ 437 245
+ 431 6901
= 6902 6805
spec 5670 226 5671
refl 6900
law 6905
subst 6903 6899 6784 6904 6906
+ 437 6805
+ 431 540
= 6908 6909
spec 1465 3843 1466
spec 6910 226 6911
subst 6898 6900 6785 6907 6912
refl 6894
law 6914
subst 6897 6893 6785 6913 6915
+ 437 4060
+ 230 540
= 6917 6918
spec 1465 64 1466
spec 6919 6886 6920
subst 6892 6894 6786 6916 6921
* 4617 1
+ 226 6923
+ 434 6924
+ 437 6779
= 6926 540
= 6779 1
+ 64 3843
+ 226 6929
+ 230 431
+ 245 6931
= 6932 1
+ 226 3843
+ 64 6934
+ 245 431
+ 230 6936
= 6937 4060
spec 5570 3843 5571
refl 6935
law 6940
subst 6938 6934 6886 6939 6941
spec 4930 3843 4936
subst 6933 6935 6887 6942 6943
= 6779 4063
= 6778 1
* 5318 1
* 6792 5
= 6948 1
+ 59 1218
+ 69 342
= 6951 1
+ 64 1218
+ 230 342
= 6954 4060
refl 6953
law 6956
subst 6955 1218 3843 6838 6957
+ 1 342
= 6951 6959
refl 6950
law 6961
subst 6960 59 64 4122 6962
subst 6952 6953 6929 6958 6963
spec 6866 1 6867
subst 6949 6950 6929 6964 6965
= 6778 64
refl 6923
law 6968
subst 6967 4617 5318 6879 6969
subst 6946 6947 6929 6966 6970
refl 6924
law 6972
subst 6945 6923 6929 6971 6973
subst 6928 6930 6887 6944 6974
refl 6925
law 6976
subst 6927 6924 6887 6975 6977
+ 1 6779
= 6780 6979
+ 288 6924
refl 6981
law 6982
subst 6980 288 434 2666 6983
subst 6783 6925 6888 6978 6984
subst 6783 6888 6786 6922 6985
subst 6783 6786 6787 6885 6986
subst 6782 107 17 4561 6987
subst 6771 4617 121 6777 6988
mp 6767 6768 6989
intro 6990
mp 6764 313 6991
intro 6992
gen 6993
mp 110 313 6994
intro 6995
dne 6996
mp 6759 313 6997
intro 6998
gen 6999
mp 125 313 7000
intro 7001
dne 7002
intro 7003
intro 7004
gen 7005
gen 7006
gen 7007
gen 7008
mp 139 6754 7009
intro 7010
= 4299 17
spec 5967 8 313
+ 287 18
= 7014 1
= 7014 13
= 1 4815
refl 1204
law 7018
subst 7017 1204 106 313 7019
subst 3923 106 1204 7020 3925
+ 1 306
+ 4815 5
= 1 7023
= 7023 1
+ 397 5
= 7026 1
+ 5 4159
spec 32 121 6698
+ 17 4617
= 7030 25
refl 4300
law 7032
subst 7031 122 4159 5361 7033
+ 397 1
+ 17 3966
= 7035 7036
spec 4068 121 4069
spec 7037 1 7038
subst 7027 4300 7028 7034 7039
subst 7027 7028 7022 7029 7040
= 7023 13
refl 4315
law 7043
subst 7042 1204 306 4821 7044
subst 7025 6728 7022 7041 7045
subst 7024 4315 7022 7046 7044
+ 121 13
+ 287 2781
= 7049 1
+ 1 1204
+ 5 4815
= 7052 8
refl 7051
law 7054
subst 7053 1204 306 4821 7055
spec 4832 1 4833
spec 4171 5 7057
subst 7050 7051 7022 7056 7058
= 7014 3966
refl 4299
law 7061
subst 7060 8 13 6522 7062
subst 7015 7048 7022 7059 7063
subst 7015 7022 4315 7047 7064
subst 7016 1204 106 7021 7065
subst 7015 107 17 4561 7066
mp 7012 7013 7067
intro 7068
mp 5969 313 7069
intro 7070
gen 7071
mp 110 313 7072
intro 7073
dne 7074
mp 3895 313 7075
intro 7076
gen 7077
mp 110 313 7078
intro 7079
dne 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
mp 120 7011 7086
intro 7087
= 4187 1
spec 100 0 313
= 4843 1
subst 7091 5 1 313 4847
mp 7089 7090 7092
intro 7093
intro 7094
gen 7095
gen 7096
mp 105 7088 7097
intro 7098
= 4179 175
spec 94 51 313
subst 5519 175 504 4201 5522
subst 4184 504 175 7102 4181
mp 7100 7101 7103
intro 7104
gen 7105
mp 97 7099 7106
intro 7107
spec 89 1 313
spec 3 1 313
mp 3 7109 7110
intro 7111
gen 7112
mp 92 7108 7113
intro 7114
= 4185 1
spec 84 0 313
mp 7116 7117 4191
intro 7118
gen 7119
mp 87 7115 7120
intro 7121
+ 106 17
* 7123 5
= 7124 1
* 1 18
* 5 7123
= 7127 1
+ 227 64
+ 226 230
= 7130 1
+ 70 64
+ 129 230
+ 129 1
= 7133 7134
spec 66 1 313
spec 65 5 7136
refl 7132
law 7138
subst 7135 64 59 7137 7139
= 7130 5082
spec 65 17 7136
refl 7129
law 7143
subst 7141 227 70 7142 7144
subst 7131 7132 77 7140 7145
* 5 107
+ 226 59
= 7147 7148
spec 73 17 4781
spec 7149 5 7150
subst 7128 7129 77 7146 7151
* 7123 1
* 1 7123
= 7153 7154
spec 66 18 313
spec 7155 1 7156
subst 7125 7126 77 7152 7157
gen 7158
gen 7159
gen 7160
mp 81 7122 7161
intro 7162
* 17 6247
+ 69 202
= 7164 7165
imp 72 7166
all 7167
* 5 4185
* 5 0
+ 59 7170
= 7169 7171
ind 72
* 17 4187
= 7174 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7178 7179
* 17 0
= 1 7181
mul0 5
law 7183
refl 7170
law 7185
subst 7182 7170 0 7184 7186
refl 7177
law 7188
subst 7180 0 7170 7187 7189
= 1 7178
add0 59
law 7192
subst 7191 7177 59 7193 7189
subst 7176 7177 7171 7190 7194
= 7174 70
refl 7169
law 7197
subst 7196 4185 1 4191 7198
subst 7175 59 7171 7195 7199
mp 7172 7173 7200
* 106 6266
= 7202 1
* 17 9
* 106 6264
= 7205 1
+ 68 17
* 106 18
+ 7208 106
= 7209 1
+ 71 17
* 106 17
+ 7212 129
+ 7213 106
= 7214 1
+ 70 17
+ 69 7216
+ 129 106
+ 7212 7218
+ 7212 1
= 7219 7220
mulS 17 1
law 7222
subst 6023 202 7216 7223 4456
refl 7217
law 7225
subst 7221 7216 202 7224 7226
+ 7213 1
+ 7212 7134
= 7228 7229
* 121 106
+ 7231 5
+ 7232 1
+ 7231 8
= 7233 7234
all 7235
spec 23 69 313
spec 7236 70 7237
spec 7230 17 7238
subst 7215 7217 7165 7227 7239
= 7209 2761
refl 7207
law 7242
subst 7241 68 71 313 7243
subst 7210 7211 7165 7240 7244
mulS 17 8
law 7246
subst 7206 7207 7165 7245 7247
= 7202 1200
refl 7164
law 7250
subst 7249 6247 9 6269 7251
subst 7203 7204 7165 7248 7252
intro 7253
gen 7254
mp 7168 7201 7255
gen 7256
gen 7257
mp 75 7163 7258
intro 7259
* 175 5
= 203 7261
imp 65 7262
all 7263
= 1158 48
ind 65
= 7170 1
* 0 5
= 1 7268
spec 49 1 313
refl 48
law 7271
subst 7269 48 0 7270 7272
mul0 1
law 7274
subst 7267 0 48 7273 7275
mp 7265 7266 7276
+ 59 5
+ 69 17
= 7279 1
* 6 17
= 1 7281
spec 62 1 313
spec 61 5 7283
refl 7261
law 7285
subst 7282 7261 4213 7284 7286
= 7279 42
refl 7278
law 7289
subst 7288 59 64 313 7290
subst 7280 4213 7261 7287 7291
mulS 5 1
law 7293
subst 4232 7278 7261 7292 7294
intro 7295
gen 7296
mp 7264 7277 7297
gen 7298
mp 67 7260 7299
intro 7300
* 6 175
+ 203 175
= 7302 7303
imp 61 7304
all 7305
* 175 0
+ 1158 0
= 7307 7308
ind 61
* 6 0
= 7311 1
= 0 1
+ 7170 0
= 1 7314
add0 1158
law 7316
refl 7308
law 7318
subst 7315 7308 1158 7317 7319
= 1 7170
refl 1158
law 7322
subst 7321 1158 0 7275 7323
subst 7313 1158 7308 7320 7324
mul0 175
law 7326
subst 7312 0 7308 7325 7327
mp 7309 7310 7328
* 150 6
= 7330 1
+ 58 6
* 150 5
+ 7333 150
= 7334 1
+ 60 6
+ 69 5
+ 7337 150
= 7338 1
+ 60 5
s 7340
+ 7337 17
s 7342
= 7343 1
+ 7278 1
s 7345
+ 7279 5
s 7347
= 7348 1
+ 7278 175
+ 7279 6
= 7351 6496
= 1 215
subst 7353 203 7278 7294 4260
refl 7350
law 7355
subst 7352 7278 203 7354 7356
= 1 7351
addS 7278 1
law 7359
subst 7358 7350 7346 7360 7356
subst 7349 7350 7303 7357 7361
= 7343 175
+ 7337 1
+ 7179 5
= 7364 7365
+ 7212 5
+ 7367 1
+ 7220 5
= 7368 7369
all 7370
spec 29 59 313
spec 7371 1 7372
spec 7366 5 7373
refl 7341
law 7375
subst 7363 7340 7345 7374 7376
subst 7344 7346 7303 7362 7377
addS 60 5
law 7379
subst 7339 7341 7303 7378 7380
= 7334 6500
refl 7332
law 7383
subst 7382 58 60 313 7384
subst 7335 7336 7303 7381 7385
mulS 6 1
law 7387
subst 7331 7332 7303 7386 7388
intro 7389
gen 7390
mp 7306 7329 7391
gen 7392
mp 63 7301 7393
intro 7394
* 51 175
= 7396 175
imp 56 7397
all 7398
* 51 0
= 7400 0
ind 56
mul0 51
law 7403
mp 7401 7402 7404
* 51 6
= 7406 1
+ 55 51
* 51 5
+ 7409 51
= 7410 1
+ 55 0
s 7412
+ 7409 0
s 7414
= 7415 1
s 55
s 7409
= 7418 175
refl 7417
law 7420
subst 7419 55 1 313 7421
= 7415 175
add0 55
law 7424
refl 7413
law 7426
subst 7423 7412 55 7425 7427
subst 7416 7417 175 7422 7428
addS 55 0
law 7430
subst 7411 7413 175 7429 7431
mulS 51 1
law 7433
subst 7407 7408 175 7432 7434
intro 7435
gen 7436
mp 7399 7405 7437
mp 57 7395 7438
intro 7439
= 1258 1
+ 1158 1
+ 7170 5
= 7443 1
= 7443 13
refl 7442
law 7446
subst 7445 1158 0 7275 7447
subst 7444 2 1 7110 7448
mulS 1 0
law 7450
subst 7441 7442 1 7449 7451
gen 7452
mp 54 7440 7453
intro 7454
* 0 175
= 7456 0
imp 49 7457
all 7458
* 0 0
= 7460 0
ind 49
mul0 0
law 7463
mp 7461 7462 7464
* 0 6
= 7466 1
+ 48 0
+ 7268 0
= 7469 1
add0 48
law 7471
subst 7470 48 0 313 7472
mulS 0 1
law 7474
subst 7467 7468 0 7473 7475
intro 7476
gen 7477
mp 7459 7465 7478
mp 50 7455 7479
intro 7480
= 107 25
imp 7482 224
= 122 8
imp 7484 5610
all 7485
spec 40 17 313
spec 7486 5 7487
spec 7483 1 7488
= 140 1
= 6582 1
spec 14 5 4180
subst 7491 13 8 7492 313
subst 7490 42 8 7493 6622
mp 36 7489 7494
intro 7495
gen 7496
gen 7497
gen 7498
mp 47 7481 7499
intro 7500
+ 17 175
= 7502 6247
imp 7503 37
imp 38 7504
all 7505
= 4187 4185
imp 7507 98
ind 38
subst 7091 4185 1 4191 313
subst 3689 4187 1 7510 6514
intro 7511
mp 7508 7509 7512
= 6577 9
inj 25 8
law 7515
+ 106 6
= 7517 1
subst 7518 6247 9 6269 313
= 1 7517
addS 17 1
law 7521
refl 7502
law 7523
subst 7520 7502 6577 7522 7524
subst 6580 7502 9 7519 7525
mp 7514 7516 7526
mp 36 313 7527
intro 7528
intro 7529
gen 7530
mp 7506 7513 7531
gen 7532
gen 7533
mp 41 7501 7534
intro 7535
+ 106 18
= 7537 1
+ 7123 5
= 7539 1
+ 2781 1
+ 303 1
+ 17 107
= 7542 7543
spec 4068 17 4069
spec 7544 1 7545
= 7539 13
spec 4434 5 4435
refl 19
law 7549
subst 7547 18 2781 7548 7550
subst 7540 7541 31 7546 7551
= 1 7539
+ 7123 1
+ 106 25
= 7554 7555
spec 4317 5 4318
spec 7556 1 7557
subst 7553 19 20 7558 7550
subst 7538 19 31 7552 7559
gen 7560
gen 7561
gen 7562
mp 35 7536 7563
intro 7564
+ 17 13
+ 140 17
= 1 7567
spec 4317 1 4318
spec 4067 5 7569
refl 26
law 7571
subst 7568 26 7566 7570 7572
= 7537 107
refl 20
law 7575
subst 7574 8 13 6522 7576
subst 7538 7566 26 7573 7577
subst 7540 20 26 7578 7558
gen 7579
gen 7580
gen 7581
mp 30 7565 7582
intro 7583
+ 18 175
+ 17 6247
= 7585 7586
imp 21 7587
all 7588
+ 8 0
+ 5 4185
= 7590 7591
ind 21
+ 18 0
= 7594 1
= 18 25
= 1 4187
refl 4185
law 7598
subst 7597 4185 1 4191 7599
refl 8
law 7601
subst 7596 1 4185 7600 7602
add0 8
law 7604
subst 7595 8 7591 7603 7605
mp 7592 7593 7606
+ 7123 6
= 7608 1
s 19
s 7539
= 7611 1
s 20
s 7537
= 7614 1
+ 17 9
+ 106 6264
= 7617 107
refl 7616
law 7619
subst 7618 9 6247 6272 7620
= 1 7617
addS 17 8
law 7623
subst 7622 7616 7613 7624 7620
subst 7615 7616 7586 7621 7625
= 7611 175
refl 7610
law 7628
subst 7627 19 20 313 7629
subst 7612 7613 7586 7626 7630
addS 18 1
law 7632
subst 7609 7610 7586 7631 7633
intro 7634
gen 7635
mp 7589 7607 7636
gen 7637
gen 7638
mp 24 7584 7639
intro 7640
+ 175 5
= 6247 7642
imp 14 7643
all 7644
= 4185 2
ind 14
+ 0 5
= 1 7648
refl 2
law 7650
subst 7649 2 1 7110 7651
subst 7089 1 2 7652 4191
mp 7646 7647 7653
s 13
+ 6 17
= 1 7656
spec 11 1 313
spec 10 5 7658
refl 7642
law 7660
subst 7657 7642 7655 7659 7661
= 6264 175
refl 9
law 7664
subst 7663 8 13 313 7665
subst 6265 7655 7642 7662 7666
subst 6508 9 7642 7667 6269
intro 7668
gen 7669
mp 7645 7654 7670
gen 7671
mp 16 7641 7672
intro 7673
+ 6 175
s 6247
= 7675 7676
imp 10 7677
all 7678
+ 175 0
= 7680 4186
ind 10
+ 6 0
= 7683 1
subst 6452 1 4185 7600 5522
add0 175
law 7686
subst 7684 175 4186 7685 7687
mp 7681 7682 7688
+ 150 6
= 7690 1
s 7
s 6509
= 7693 1
s 9
s 6264
= 7696 175
refl 7695
law 7698
subst 7697 9 6247 6272 7699
= 7693 175
refl 7692
law 7702
subst 7701 7 9 313 7703
subst 7694 7695 7676 7700 7704
addS 6 1
law 7706
subst 7691 7692 7676 7705 7707
intro 7708
gen 7709
mp 7679 7689 7710
gen 7711
mp 12 7674 7712
intro 7713
+ 0 175
= 7715 175
imp 3 7716
all 7717
+ 0 0
= 7719 0
ind 3
add0 0
law 7722
mp 7720 7721 7723
+ 0 6
= 7725 1
s 2
s 7648
= 7728 175
refl 7727
law 7730
subst 7729 2 1 313 7731
addS 0 1
law 7733
subst 7726 7727 175 7732 7734
intro 7735
gen 7736
mp 7718 7724 7737
mp 4 7714 7738"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (n2 + 0)) + n8) = (n3 + 0)) → False)) → False) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n5)) + n8) = (n7 + n4)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (((n2 * n4) + (n3 * n5)) + n1)) + n8) = (((n3 * n4) + (n2 * n5)) + n0)) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ (((n2 * n4) + (n3 * n5)) + n1)) + n8) = (((n3 * n4) + (n2 * n5)) + n0)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n6 + n5)) + n8) = (n7 + n4)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (n2 + 0)) + n8) = (n3 + 0))) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((∃ n8 : Nat, (((Nat.succ (n6 + n5)) + n8) = (n7 + n4))) → (∃ n8 : Nat, (((Nat.succ (((n2 * n4) + (n3 * n5)) + n1)) + n8) = (((n3 * n4) + (n2 * n5)) + n0)))) ∧ ((∃ n8 : Nat, (((Nat.succ (((n2 * n4) + (n3 * n5)) + n1)) + n8) = (((n3 * n4) + (n2 * n5)) + n0))) → (∃ n8 : Nat, (((Nat.succ (n6 + n5)) + n8) = (n7 + n4))))))))))))))) :=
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
