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
  peanis_table% "z
v n5
+ 0 1
s 2
v n0
+ 3 4
v n6
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n7
v n4
v n1
* 14 15
* 1 4
+ 16 17
+ 13 18
* 1 15
* 14 4
+ 20 21
+ 6 22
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
v n8
* 1 14
* 6 26
+ 36 37
+ 35 38
s 39
+ 40 4
* 6 14
* 1 26
+ 42 43
+ 13 44
= 41 45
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
v n8
v n5
* 286 121
v n6
* 288 106
+ 287 289
+ 285 290
s 291
+ 292 1
v n7
* 288 121
* 286 106
+ 295 296
+ 294 297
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
* 303 288
* 306 286
+ 314 315
s 316
+ 317 1
* 306 288
* 303 286
+ 319 320
= 318 321
imp 322 83
all 323
imp 324 83
v n9
* 288 286
* 294 121
+ 327 328
+ 326 329
s 330
+ 331 1
* 294 286
+ 333 295
+ 285 334
= 332 335
imp 336 83
all 337
imp 338 83
spec 337 1 313
* 286 17
* 288 5
+ 341 342
+ 285 343
* 344 51
* 288 17
* 286 5
+ 346 347
+ 294 348
* 349 0
+ 345 350
* 318 51
* 321 0
+ 352 353
+ 351 354
* 349 51
* 344 0
+ 356 357
* 321 51
* 318 0
+ 359 360
+ 358 361
= 355 362
+ 293 362
+ 298 362
= 364 365
+ 331 5
+ 367 1
+ 335 1
= 368 369
= 367 335
imp 370 371
v n10
* 294 288
* 285 286
+ 374 375
+ 373 376
s 377
+ 378 17
+ 379 1
= 380 8
= 379 5
imp 381 382
all 383
spec 40 293 313
spec 384 298 385
spec 372 362 386
mp 366 387 313
intro 388
* 294 106
+ 390 346
+ 285 391
* 392 51
* 294 17
+ 289 394
+ 326 395
* 396 0
+ 393 397
+ 17 286
* 399 294
+ 106 121
* 401 288
+ 400 402
* 403 51
* 401 294
* 399 288
+ 405 406
s 407
+ 408 5
* 409 0
+ 404 410
+ 398 411
+ 367 412
= 413 1
+ 298 355
+ 335 412
= 369 416
* 396 51
* 392 0
+ 418 419
* 409 51
* 403 0
+ 421 422
+ 420 423
= 1 424
refl 355
law 426
subst 425 355 362 313 427
refl 365
law 429
subst 417 362 355 428 430
* 5 286
* 5 288
* 17 286
* 17 288
* 106 286
* 106 288
* 121 286
* 121 288
+ 294 285
+ 439 440
+ 438 441
+ 437 442
+ 436 443
+ 435 444
+ 434 445
+ 433 446
+ 432 447
+ 1 448
+ 51 449
+ 335 424
= 1 451
= 451 1
+ 439 294
+ 436 454
+ 438 285
+ 437 456
+ 435 457
+ 434 458
+ 433 459
+ 432 460
+ 1 461
+ 51 462
+ 455 463
* 286 294
+ 465 285
+ 439 466
* 17 294
* 106 294
* 121 294
* 286 288
+ 471 326
+ 470 472
+ 469 473
+ 437 474
+ 468 475
+ 435 476
+ 5 477
+ 51 478
+ 467 479
= 480 1
+ 435 443
+ 434 482
+ 433 483
+ 432 484
+ 1 485
+ 51 486
+ 436 487
+ 285 326
+ 465 489
+ 471 490
+ 470 491
+ 469 492
+ 437 493
+ 468 494
+ 435 495
+ 5 496
+ 51 497
+ 439 498
= 499 1
+ 436 486
+ 51 501
+ 439 497
+ 51 503
+ 51 1
= 504 505
= 503 1
+ 436 485
+ 1 508
+ 439 496
+ 5 510
= 511 8
= 510 1
+ 436 484
+ 432 514
+ 439 495
+ 435 516
+ 435 1
= 517 518
= 516 1
+ 436 483
+ 433 521
+ 439 494
+ 468 523
+ 468 1
= 524 525
= 523 1
+ 436 482
+ 434 528
+ 439 493
+ 437 530
+ 437 1
= 531 532
+ 469 1
+ 439 534
+ 439 1
+ 469 536
= 535 537
+ 465 8
+ 465 1
+ 5 540
= 539 541
all 542
spec 34 436 313
spec 543 435 544
spec 538 443 545
refl 529
law 547
subst 533 528 445 546 548
+ 439 532
+ 437 536
= 550 551
spec 543 434 544
spec 552 482 553
subst 527 529 446 549 554
refl 522
law 556
subst 526 521 446 555 557
+ 439 525
+ 468 536
= 559 560
spec 543 433 544
spec 561 483 562
subst 520 522 447 558 563
refl 515
law 565
subst 519 514 447 564 566
+ 439 518
+ 435 536
= 568 569
spec 543 432 544
spec 570 484 571
subst 513 515 448 567 572
refl 509
law 574
subst 512 508 448 573 575
+ 439 8
+ 5 536
= 577 578
spec 543 1 544
spec 579 485 580
subst 507 509 449 576 581
refl 502
law 583
subst 506 501 449 582 584
+ 439 505
+ 51 536
= 586 587
spec 543 51 544
spec 588 486 589
subst 500 502 450 585 590
+ 454 463
+ 436 592
+ 466 479
+ 439 594
= 595 536
= 594 1
+ 438 440
+ 437 598
+ 435 599
+ 434 600
+ 433 601
+ 432 602
+ 1 603
+ 51 604
+ 439 605
+ 471 489
+ 470 607
+ 469 608
+ 437 609
+ 468 610
+ 435 611
+ 5 612
+ 51 613
+ 465 614
= 615 1
+ 439 604
+ 51 617
+ 465 613
+ 51 619
= 620 505
= 619 1
+ 439 603
+ 1 623
+ 465 612
+ 5 625
= 626 8
= 625 1
+ 439 602
+ 432 629
+ 465 611
+ 435 631
= 632 518
= 631 1
+ 439 601
+ 433 635
+ 465 610
+ 468 637
= 638 525
= 637 1
+ 439 600
+ 434 641
+ 465 609
+ 437 643
= 644 532
= 643 1
+ 439 599
+ 435 647
+ 465 608
+ 469 649
= 650 534
= 649 1
+ 439 598
+ 437 653
+ 465 607
+ 470 655
+ 470 1
= 656 657
+ 471 1
+ 465 659
+ 471 540
= 660 661
* 288 285
+ 663 8
+ 663 1
+ 5 665
= 664 666
all 667
spec 34 439 313
spec 668 438 669
spec 662 440 670
refl 654
law 672
subst 658 653 442 671 673
+ 465 657
+ 470 540
= 675 676
spec 668 437 669
spec 677 598 678
subst 652 654 443 674 679
refl 648
law 681
subst 651 647 443 680 682
+ 465 534
+ 469 540
= 684 685
spec 668 435 669
spec 686 599 687
subst 646 648 482 683 688
refl 642
law 690
subst 645 641 482 689 691
+ 465 532
+ 437 540
= 693 694
spec 668 434 669
spec 695 600 696
subst 640 642 483 692 697
refl 636
law 699
subst 639 635 483 698 700
+ 465 525
+ 468 540
= 702 703
spec 668 433 669
spec 704 601 705
subst 634 636 484 701 706
refl 630
law 708
subst 633 629 484 707 709
+ 465 518
+ 435 540
= 711 712
spec 668 432 669
spec 713 602 714
subst 628 630 485 710 715
refl 624
law 717
subst 627 623 485 716 718
spec 668 1 669
spec 542 603 720
subst 622 624 486 719 721
refl 618
law 723
subst 621 617 486 722 724
+ 465 505
+ 51 540
= 726 727
spec 668 51 669
spec 728 604 729
subst 616 618 487 725 730
+ 294 463
+ 439 732
+ 285 479
+ 465 734
= 735 540
= 734 1
+ 294 462
+ 51 738
+ 285 478
+ 51 740
= 741 505
= 740 1
+ 294 461
+ 1 744
+ 285 477
+ 5 746
= 747 8
= 746 1
+ 294 460
+ 432 750
+ 285 476
+ 435 752
= 753 518
= 752 1
+ 294 459
+ 433 756
+ 285 475
+ 468 758
= 759 525
= 758 1
+ 294 458
+ 434 762
+ 285 474
+ 437 764
= 765 532
= 764 1
+ 294 457
+ 435 768
+ 285 473
+ 469 770
= 771 534
= 770 1
+ 294 456
+ 437 774
+ 285 472
+ 470 776
= 777 657
+ 285 659
+ 285 1
+ 471 780
= 779 781
+ 326 8
+ 326 1
+ 5 784
= 783 785
all 786
spec 34 294 313
spec 787 438 788
spec 782 285 789
refl 775
law 791
subst 778 774 598 790 792
+ 285 657
+ 470 780
= 794 795
spec 787 437 788
spec 796 456 797
subst 773 775 599 793 798
refl 769
law 800
subst 772 768 599 799 801
+ 285 534
+ 469 780
= 803 804
spec 787 435 788
spec 805 457 806
subst 767 769 600 802 807
refl 763
law 809
subst 766 762 600 808 810
+ 285 532
+ 437 780
= 812 813
spec 787 434 788
spec 814 458 815
subst 761 763 601 811 816
refl 757
law 818
subst 760 756 601 817 819
+ 285 525
+ 468 780
= 821 822
spec 787 433 788
spec 823 459 824
subst 755 757 602 820 825
refl 751
law 827
subst 754 750 602 826 828
+ 285 518
+ 435 780
= 830 831
spec 787 432 788
spec 832 460 833
subst 749 751 603 829 834
refl 745
law 836
subst 748 744 603 835 837
+ 285 8
+ 5 780
= 839 840
spec 787 1 788
spec 841 461 842
subst 743 745 604 838 843
refl 739
law 845
subst 742 738 604 844 846
+ 285 505
+ 51 780
= 848 849
spec 787 51 788
spec 850 462 851
subst 737 739 605 847 852
refl 733
law 854
subst 736 732 605 853 855
+ 466 1
+ 465 780
= 857 858
+ 663 5
+ 860 1
= 861 664
all 862
spec 23 439 313
spec 863 294 864
spec 859 463 865
subst 597 733 606 856 866
subst 597 606 487 731 867
refl 593
law 869
subst 596 592 487 868 870
+ 467 1
+ 439 857
= 872 873
+ 465 5
+ 875 1
= 876 539
all 877
spec 23 436 313
spec 878 454 879
spec 874 463 880
subst 481 593 488 871 881
subst 481 488 450 591 882
+ 455 355
+ 467 424
= 885 872
= 424 1
+ 434 285
+ 433 888
+ 437 438
+ 435 890
+ 432 891
+ 1 892
+ 51 893
+ 889 894
+ 437 326
+ 468 896
+ 470 471
+ 469 898
+ 435 899
+ 5 900
+ 51 901
+ 897 902
= 903 1
+ 432 459
+ 1 905
+ 51 906
+ 433 907
+ 435 475
+ 5 909
+ 51 910
+ 468 911
= 912 1
+ 433 906
+ 51 914
+ 468 910
+ 51 916
= 917 505
= 916 1
+ 433 905
+ 1 920
+ 468 909
+ 5 922
= 923 8
+ 468 518
+ 435 525
= 925 926
* 106 285
+ 928 8
+ 928 1
+ 5 930
= 929 931
all 932
spec 34 433 313
spec 933 432 934
spec 927 459 935
refl 921
law 937
subst 924 920 461 936 938
+ 468 8
+ 5 525
= 940 941
spec 933 1 934
spec 942 905 943
subst 919 921 462 939 944
refl 915
law 946
subst 918 914 462 945 947
+ 468 505
+ 51 525
= 949 950
spec 933 51 934
spec 951 906 952
subst 913 915 463 948 953
+ 888 894
+ 433 955
+ 896 902
+ 468 957
= 958 525
= 957 1
+ 432 458
+ 1 961
+ 51 962
+ 434 963
+ 435 474
+ 5 965
+ 51 966
+ 437 967
= 968 1
+ 434 962
+ 51 970
+ 437 966
+ 51 972
= 973 505
= 972 1
+ 434 961
+ 1 976
+ 437 965
+ 5 978
= 979 8
+ 437 518
+ 435 532
= 981 982
+ 470 8
+ 5 657
= 984 985
all 986
spec 34 434 313
spec 987 432 988
spec 983 458 989
refl 977
law 991
subst 980 976 905 990 992
+ 437 8
+ 5 532
= 994 995
spec 987 1 988
spec 996 961 997
subst 975 977 906 993 998
refl 971
law 1000
subst 974 970 906 999 1001
+ 437 505
+ 51 532
= 1003 1004
spec 987 51 988
spec 1005 962 1006
subst 969 971 907 1002 1007
+ 285 894
+ 434 1009
+ 326 902
+ 437 1011
= 1012 532
= 1011 1
+ 285 893
+ 51 1015
+ 326 901
+ 51 1017
= 1018 505
= 1017 1
+ 285 892
+ 1 1021
+ 326 900
+ 5 1023
= 1024 8
= 1023 1
+ 285 891
+ 432 1027
+ 326 899
+ 435 1029
= 1030 518
= 1029 1
+ 285 890
+ 435 1033
+ 326 898
+ 469 1035
= 1036 534
= 1035 1
+ 285 438
+ 437 1039
+ 326 471
+ 470 1041
= 1042 657
+ 1 326
= 784 1044
spec 15 285 313
spec 1045 438 1046
refl 1040
law 1048
subst 1043 1039 456 1047 1049
+ 326 657
+ 470 784
= 1051 1052
+ 373 8
+ 373 1
+ 5 1055
= 1054 1056
all 1057
spec 34 285 313
spec 1058 437 1059
spec 1053 438 1060
subst 1038 1040 457 1050 1061
refl 1034
law 1063
subst 1037 1033 457 1062 1064
+ 326 534
+ 469 784
= 1066 1067
spec 1058 435 1059
spec 1068 890 1069
subst 1032 1034 458 1065 1070
refl 1028
law 1072
subst 1031 1027 458 1071 1073
+ 326 518
+ 435 784
= 1075 1076
spec 1058 432 1059
spec 1077 891 1078
subst 1026 1028 961 1074 1079
refl 1022
law 1081
subst 1025 1021 961 1080 1082
spec 1058 1 1059
spec 786 892 1084
subst 1020 1022 962 1083 1085
refl 1016
law 1087
subst 1019 1015 962 1086 1088
+ 326 505
+ 51 784
= 1090 1091
spec 1058 51 1059
spec 1092 893 1093
subst 1014 1016 963 1089 1094
refl 1010
law 1096
subst 1013 1009 963 1095 1097
+ 896 1
+ 437 784
= 1099 1100
+ 470 5
+ 1102 1
= 1103 984
all 1104
spec 23 434 313
spec 1105 285 1106
spec 1101 894 1107
subst 960 1010 964 1098 1108
subst 960 964 907 1008 1109
refl 956
law 1111
subst 959 955 907 1110 1112
+ 897 1
+ 468 1099
= 1114 1115
+ 928 5
+ 1117 1
= 1118 929
all 1119
spec 23 433 313
spec 1120 888 1121
spec 1116 894 1122
subst 904 956 908 1113 1123
subst 904 908 463 954 1124
+ 889 354
+ 897 423
= 1127 1114
= 423 1
+ 894 0
add0 894
law 1131
+ 894 353
+ 902 422
+ 902 1
= 1134 1135
= 422 1
+ 436 439
+ 434 1138
+ 433 1139
* 1140 0
mul0 1140
law 1142
* 1 0
= 422 1144
= 403 1
+ 433 439
+ 434 436
+ 1147 1148
+ 468 465
+ 437 439
+ 1150 1151
= 1152 1
+ 439 1148
+ 433 1154
+ 465 1151
+ 468 1156
= 1157 525
= 1156 1
+ 439 436
+ 434 1160
+ 465 439
+ 437 1162
= 1163 532
+ 1 465
= 540 1165
spec 15 439 313
spec 1166 436 1167
refl 1161
law 1169
subst 1164 1160 1138 1168 1170
spec 695 436 696
subst 1159 1161 1139 1171 1172
refl 1155
law 1174
subst 1158 1154 1139 1173 1175
+ 1150 1
= 1177 703
spec 1120 439 1121
spec 1178 1148 1179
subst 1153 1155 1140 1176 1180
+ 1147 320
+ 1150 402
= 1183 1177
* 401 1
* 106 1
* 121 1
+ 1186 1187
= 1185 1188
+ 121 5
* 1190 1
+ 1187 59
= 1191 1192
all 1193
spec 80 17 313
spec 1194 106 1195
spec 1189 286 1196
refl 1182
law 1198
subst 1184 320 1148 1197 1199
+ 1 402
= 403 1201
* 399 1
* 286 1
+ 70 1204
= 1203 1205
* 140 1
+ 1186 59
= 1207 1208
all 1209
spec 80 5 313
spec 1210 121 1211
spec 1206 288 1212
refl 321
law 1214
subst 1202 319 1147 1213 1215
subst 1146 1182 1149 1200 1216
subst 1146 1149 1140 1181 1217
refl 353
law 1219
subst 1145 321 1140 1218 1220
subst 1137 1141 0 1143 1221
refl 1133
law 1223
subst 1136 353 0 1222 1224
+ 1 422
= 423 1226
= 421 1
* 894 51
* 902 51
= 1230 1
* 51 51
* 893 51
+ 1232 1233
* 901 51
+ 1232 1235
= 1236 1
+ 51 1233
+ 51 1235
= 1239 505
= 1235 1
* 892 51
+ 52 1242
* 5 51
* 900 51
+ 1244 1245
= 1246 1
+ 1 1242
+ 5 1245
= 1249 8
= 1245 1
* 432 51
* 891 51
+ 1252 1253
* 435 51
* 899 51
+ 1255 1256
= 1257 1
+ 432 1253
+ 435 1256
= 1260 518
= 1256 1
* 890 51
+ 1255 1263
* 469 51
* 898 51
+ 1265 1266
= 1267 1
+ 435 1263
+ 469 1266
= 1270 534
= 1266 1
* 437 51
* 438 51
+ 1273 1274
* 470 51
* 471 51
+ 1276 1277
= 1278 1
+ 437 1274
+ 470 1277
= 1281 657
spec 53 438 313
refl 1280
law 1284
subst 1282 1274 438 1283 1285
+ 1 1277
= 1278 1287
spec 53 437 313
refl 1275
law 1290
subst 1288 1273 437 1289 1291
subst 1279 1280 890 1286 1292
* 898 1
* 470 1
* 471 1
+ 1295 1296
= 1294 1297
* 286 285
+ 1299 5
* 1300 1
* 1299 1
+ 1302 59
= 1301 1303
all 1304
spec 80 437 313
spec 1305 438 1306
spec 1298 51 1307
subst 1272 1275 890 1293 1308
refl 1269
law 1310
subst 1271 1263 890 1309 1311
+ 1 1266
= 1267 1313
spec 53 435 313
refl 1264
law 1316
subst 1314 1255 435 1315 1317
subst 1268 1269 891 1312 1318
* 899 1
* 469 1
+ 1321 1294
= 1320 1322
* 121 285
+ 1324 5
* 1325 1
* 1324 1
+ 1327 59
= 1326 1328
all 1329
spec 80 435 313
spec 1330 890 1331
spec 1323 51 1332
subst 1262 1264 891 1319 1333
refl 1259
law 1335
subst 1261 1253 891 1334 1336
+ 1 1256
= 1257 1338
spec 53 432 313
refl 1254
law 1341
subst 1339 1252 432 1340 1342
subst 1258 1259 892 1337 1343
* 900 1
* 435 1
+ 1346 1320
= 1345 1347
+ 469 5
* 1349 1
+ 1321 59
= 1350 1351
all 1352
spec 80 432 313
spec 1353 891 1354
spec 1348 51 1355
subst 1251 1254 892 1344 1356
refl 1248
law 1358
subst 1250 1242 892 1357 1359
+ 1 1245
= 1246 1361
spec 53 1 313
refl 1243
law 1364
subst 1362 52 1 1363 1365
subst 1247 1248 893 1360 1366
* 901 1
+ 59 1345
= 1368 1369
spec 80 1 313
spec 79 892 1371
spec 1370 51 1372
subst 1241 1243 893 1367 1373
refl 1238
law 1375
subst 1240 1233 893 1374 1376
+ 1 1235
= 1236 1378
spec 56 51 313
refl 1234
law 1381
subst 1379 1232 51 1380 1382
subst 1237 1238 894 1377 1383
* 902 1
+ 55 1368
= 1385 1386
+ 51 5
* 1388 1
+ 55 59
= 1389 1390
all 1391
spec 80 51 313
spec 1392 893 1393
spec 1387 51 1394
subst 1231 1234 894 1384 1395
= 421 52
= 409 1
+ 51 892
+ 1399 1
+ 51 900
+ 1401 5
= 1402 1
+ 892 1
+ 51 1404
+ 900 5
+ 51 1406
= 1407 505
= 1406 1
+ 1 891
+ 432 1410
+ 435 8
+ 5 518
= 1412 1413
+ 469 8
+ 5 534
= 1415 1416
all 1417
spec 34 432 313
spec 1418 1 1419
spec 1414 891 1420
+ 891 1
+ 432 1422
+ 899 5
+ 435 1424
= 1425 518
= 1424 1
+ 1 890
+ 435 1428
+ 1324 8
+ 1324 1
+ 5 1431
= 1430 1432
all 1433
spec 34 435 313
spec 1434 1 1435
spec 1417 890 1436
+ 890 1
+ 435 1438
+ 898 5
+ 469 1440
= 1441 534
= 1440 1
+ 1 438
+ 437 1444
+ 1299 8
+ 1299 1
+ 5 1447
= 1446 1448
all 1449
spec 34 437 313
spec 1450 1 1451
spec 986 438 1452
+ 438 1
+ 437 1454
+ 471 5
+ 470 1456
= 1457 657
+ 1 471
= 659 1459
spec 15 438 313
spec 1460 1 1461
refl 1455
law 1463
subst 1458 1454 1444 1462 1464
+ 898 1
+ 470 659
= 1466 1467
+ 1300 1
= 1469 1446
all 1470
spec 23 437 313
spec 1471 438 1472
spec 1468 1 1473
subst 1443 1455 1445 1465 1474
subst 1443 1445 1428 1453 1475
refl 1439
law 1477
subst 1442 1438 1428 1476 1478
+ 899 1
+ 469 1466
= 1480 1481
+ 1325 1
= 1483 1430
all 1484
spec 23 435 313
spec 1485 890 1486
spec 1482 1 1487
subst 1427 1439 1429 1479 1488
subst 1427 1429 1410 1437 1489
refl 1423
law 1491
subst 1426 1422 1410 1490 1492
+ 900 1
+ 435 1480
= 1494 1495
+ 1349 1
= 1497 1415
all 1498
spec 23 432 313
spec 1499 891 1500
spec 1496 1 1501
subst 1409 1423 1411 1493 1502
subst 1409 1411 893 1421 1503
refl 1405
law 1505
subst 1408 1404 893 1504 1506
+ 1401 1
+ 51 1494
= 1508 1509
+ 1388 1
+ 51 8
= 1511 1512
all 1513
spec 23 51 313
spec 1514 892 1515
spec 1510 1 1516
subst 1403 1405 894 1507 1517
= 409 13
= 408 1
+ 892 51
+ 900 51
= 1522 1
+ 51 891
+ 432 1524
+ 435 505
+ 51 518
= 1526 1527
spec 1418 51 1419
spec 1528 891 1529
+ 891 51
+ 432 1531
+ 899 51
+ 435 1533
= 1534 518
= 1533 1
+ 51 890
+ 435 1537
+ 469 505
+ 51 534
= 1539 1540
spec 1434 51 1435
spec 1541 890 1542
+ 890 51
+ 435 1544
+ 898 51
+ 469 1546
= 1547 534
= 1546 1
+ 51 438
+ 437 1550
+ 470 505
+ 51 657
= 1552 1553
spec 1450 51 1451
spec 1554 438 1555
+ 438 51
+ 437 1557
+ 471 51
+ 470 1559
= 1560 657
spec 1460 51 1461
refl 1558
law 1563
subst 1561 1557 1550 1562 1564
spec 1468 51 1473
subst 1549 1558 1551 1565 1566
subst 1549 1551 1537 1556 1567
refl 1545
law 1569
subst 1548 1544 1537 1568 1570
spec 1482 51 1487
subst 1536 1545 1538 1571 1572
subst 1536 1538 1524 1543 1573
refl 1532
law 1575
subst 1535 1531 1524 1574 1576
spec 1496 51 1501
subst 1523 1532 1525 1577 1578
subst 1523 1525 1399 1530 1579
s 892
= 1 1522
+ 892 0
s 1583
+ 900 0
s 1585
= 1586 175
add0 892
law 1588
refl 1584
law 1590
subst 1587 1583 892 1589 1591
addS 892 0
law 1593
subst 1523 1584 1581 1592 1594
refl 1521
law 1596
subst 1582 1521 1581 1595 1597
= 408 175
= 407 1
+ 435 437
+ 432 438
+ 1601 1602
+ 469 470
+ 435 471
+ 1604 1605
= 1606 1
+ 432 890
+ 435 1608
+ 469 518
+ 435 534
= 1610 1611
spec 1434 432 1435
spec 1612 890 1613
+ 437 1602
+ 435 1615
+ 470 1605
+ 469 1617
= 1618 534
+ 470 518
+ 435 657
= 1620 1621
spec 1450 432 1451
spec 1622 438 1623
refl 1616
law 1625
subst 1619 1615 1608 1624 1626
+ 1604 1
+ 469 657
= 1628 1629
spec 1485 437 1486
spec 1630 1602 1631
subst 1607 1616 1609 1627 1632
subst 1607 1609 892 1614 1633
+ 1601 315
+ 1604 406
= 1636 1628
spec 1206 286 1212
refl 1635
law 1639
subst 1637 315 1602 1638 1640
+ 1 406
= 407 1642
spec 1189 288 1196
refl 316
law 1645
subst 1643 314 1601 1644 1646
subst 1600 1635 1603 1641 1647
subst 1600 1603 892 1634 1648
refl 317
law 1650
subst 1599 316 892 1649 1651
subst 1520 1581 1521 1598 1652
subst 1520 1521 1399 1580 1653
refl 318
law 1655
subst 1519 317 1399 1654 1656
subst 1398 1400 894 1518 1657
refl 352
law 1659
subst 1397 318 894 1658 1660
subst 1228 1229 894 1396 1661
refl 354
law 1663
subst 1227 352 894 1662 1664
subst 1129 1133 1130 1225 1665
subst 1129 1130 894 1132 1666
refl 1126
law 1668
subst 1128 354 894 1667 1669
+ 1 423
= 424 1671
= 420 1
+ 889 0
add0 889
law 1675
+ 889 350
+ 897 419
= 1678 1114
= 419 1
+ 435 294
+ 432 1681
* 1682 0
mul0 1682
law 1684
= 419 1144
= 392 1
+ 432 435
+ 294 1688
+ 435 469
+ 285 1690
= 1691 1
+ 294 435
+ 432 1693
+ 285 469
+ 435 1695
= 1696 518
+ 1 285
= 780 1698
spec 15 294 313
spec 1699 435 1700
refl 1694
law 1702
subst 1697 1693 1681 1701 1703
spec 832 435 833
subst 1692 1694 1682 1704 1705
= 392 780
= 391 1
+ 435 432
+ 1 469
= 534 1710
spec 15 435 313
spec 1711 432 1712
+ 435 347
+ 469 346
= 1715 534
* 288 1
* 1 288
= 1717 1718
spec 66 286 313
spec 1719 5 1720
refl 1714
law 1722
subst 1716 347 432 1721 1723
+ 1 346
= 391 1725
* 294 1
* 1 294
= 1727 1728
spec 66 288 313
spec 1729 17 1730
refl 348
law 1732
subst 1726 346 435 1731 1733
subst 1708 1714 1709 1724 1734
subst 1708 1709 1688 1713 1735
refl 349
law 1737
subst 1707 348 1688 1736 1738
subst 1687 1689 1682 1706 1739
refl 350
law 1741
subst 1686 349 1682 1740 1742
subst 1680 1683 0 1685 1743
refl 1677
law 1745
subst 1679 350 0 1744 1746
+ 1 419
= 420 1748
= 418 1
* 889 51
* 897 51
= 1752 1
* 433 51
* 888 51
+ 1754 1755
* 468 51
* 896 51
+ 1757 1758
= 1759 1
+ 433 1755
+ 468 1758
= 1762 525
= 1758 1
* 434 51
* 285 51
+ 1765 1766
* 326 51
+ 1273 1768
= 1769 1
+ 434 1766
+ 437 1768
= 1772 532
spec 53 285 313
refl 1771
law 1775
subst 1773 1766 285 1774 1776
+ 1 1768
= 1769 1778
spec 53 434 313
refl 1767
law 1781
subst 1779 1765 434 1780 1782
subst 1770 1771 888 1777 1783
* 896 1
* 437 1
* 326 1
+ 1786 1787
= 1785 1788
* 1102 1
+ 1295 59
= 1790 1791
all 1792
spec 80 434 313
spec 1793 285 1794
spec 1789 51 1795
subst 1764 1767 888 1784 1796
refl 1761
law 1798
subst 1763 1755 888 1797 1799
+ 1 1758
= 1759 1801
spec 53 433 313
refl 1756
law 1804
subst 1802 1754 433 1803 1805
subst 1760 1761 889 1800 1806
* 897 1
* 468 1
+ 1809 1785
= 1808 1810
* 1117 1
* 928 1
+ 1813 59
= 1812 1814
all 1815
spec 80 433 313
spec 1816 888 1817
spec 1811 51 1818
subst 1753 1756 889 1807 1819
= 418 52
= 396 1
+ 433 434
+ 285 1823
+ 468 437
+ 326 1825
= 1826 1
+ 285 434
+ 433 1828
+ 326 437
+ 468 1830
= 1831 525
spec 1045 434 1046
refl 1829
law 1834
subst 1832 1828 888 1833 1835
+ 326 525
+ 468 784
= 1837 1838
spec 1058 433 1059
spec 1839 434 1840
subst 1827 1829 889 1836 1841
= 396 784
= 395 1
+ 434 433
+ 1 437
= 532 1846
spec 15 434 313
spec 1847 433 1848
+ 434 342
+ 437 394
= 1851 532
spec 1729 5 1730
refl 1850
law 1854
subst 1852 342 433 1853 1855
+ 1 394
= 395 1857
spec 1719 17 1720
refl 343
law 1860
subst 1858 341 434 1859 1861
subst 1844 1850 1845 1856 1862
subst 1844 1845 1823 1849 1863
refl 344
law 1865
subst 1843 343 1823 1864 1866
subst 1822 1824 889 1842 1867
refl 345
law 1869
subst 1821 344 889 1868 1870
subst 1750 1751 889 1820 1871
refl 351
law 1873
subst 1749 345 889 1872 1874
subst 1673 1677 1674 1747 1875
subst 1673 1674 889 1676 1876
subst 1672 351 889 1877 427
subst 887 1126 895 1670 1878
subst 887 895 463 1125 1879
refl 884
law 1881
subst 886 355 463 1880 1882
+ 1 424
= 451 1884
= 335 1
+ 294 1138
+ 439 465
+ 285 1888
= 1889 1
+ 294 439
+ 436 1891
+ 285 465
+ 439 1893
= 1894 536
spec 1699 439 1700
refl 1892
law 1897
subst 1895 1891 454 1896 1898
+ 285 536
+ 439 780
= 1900 1901
spec 787 436 788
spec 1902 439 1903
subst 1890 1892 455 1899 1904
= 335 780
= 334 1
+ 439 296
+ 465 295
= 1909 540
spec 1719 106 1720
refl 1908
law 1912
subst 1910 296 436 1911 1913
+ 1 295
= 334 1915
spec 1729 121 1730
refl 297
law 1918
subst 1916 295 439 1917 1919
subst 1907 1908 1160 1914 1920
subst 1907 1160 1138 1168 1921
refl 298
law 1923
subst 1906 297 1138 1922 1924
subst 1886 1887 455 1905 1925
refl 415
law 1927
subst 1885 298 455 1926 1928
subst 453 884 464 1883 1929
subst 453 464 450 883 1930
subst 452 415 450 1931 1928
+ 1 457
+ 51 1933
+ 435 455
+ 434 1935
+ 433 1936
+ 432 1937
+ 1934 1938
+ 5 473
+ 51 1940
+ 469 467
+ 437 1942
+ 468 1943
+ 435 1944
+ 1941 1945
= 1946 1
+ 1933 1938
+ 51 1948
+ 1940 1945
+ 51 1950
= 1951 505
= 1950 1
+ 457 1938
+ 1 1954
+ 473 1945
+ 5 1956
= 1957 8
= 1956 1
+ 436 442
+ 435 1960
+ 434 1961
+ 433 1962
+ 432 1963
+ 437 1964
+ 439 491
+ 469 1966
+ 437 1967
+ 468 1968
+ 435 1969
+ 470 1970
= 1971 1
+ 437 1963
+ 432 1973
+ 470 1969
+ 435 1975
= 1976 518
= 1975 1
+ 437 1962
+ 433 1979
+ 470 1968
+ 468 1981
= 1982 525
= 1981 1
+ 437 1961
+ 434 1985
+ 470 1967
+ 437 1987
= 1988 532
= 1987 1
+ 437 1960
+ 435 1991
+ 470 1966
+ 469 1993
= 1994 534
+ 470 536
+ 439 657
= 1996 1997
spec 1450 436 1451
spec 1998 442 1999
refl 1992
law 2001
subst 1995 1991 444 2000 2002
+ 470 534
= 2004 1629
spec 1450 435 1451
spec 2005 1960 2006
subst 1990 1992 445 2003 2007
refl 1986
law 2009
subst 1989 1985 445 2008 2010
+ 470 532
+ 437 657
= 2012 2013
spec 1450 434 1451
spec 2014 1961 2015
subst 1984 1986 446 2011 2016
refl 1980
law 2018
subst 1983 1979 446 2017 2019
+ 470 525
+ 468 657
= 2021 2022
spec 1450 433 1451
spec 2023 1962 2024
subst 1978 1980 447 2020 2025
refl 1974
law 2027
subst 1977 1973 447 2026 2028
spec 1622 1963 1623
subst 1972 1974 448 2029 2030
+ 456 1938
+ 437 2032
+ 472 1945
+ 470 2034
= 2035 657
= 2034 1
+ 436 441
+ 435 2038
+ 434 2039
+ 433 2040
+ 432 2041
+ 438 2042
+ 439 490
+ 469 2044
+ 437 2045
+ 468 2046
+ 435 2047
+ 471 2048
= 2049 1
+ 438 2041
+ 432 2051
+ 471 2047
+ 435 2053
= 2054 518
= 2053 1
+ 438 2040
+ 433 2057
+ 471 2046
+ 468 2059
= 2060 525
= 2059 1
+ 438 2039
+ 434 2063
+ 471 2045
+ 437 2065
= 2066 532
= 2065 1
+ 438 2038
+ 435 2069
+ 471 2044
+ 469 2071
= 2072 534
+ 471 536
+ 439 659
= 2074 2075
* 288 294
+ 2077 8
+ 2077 1
+ 5 2079
= 2078 2080
all 2081
spec 34 438 313
spec 2082 436 2083
spec 2076 441 2084
refl 2070
law 2086
subst 2073 2069 1960 2085 2087
+ 471 534
+ 469 659
= 2089 2090
spec 2082 435 2083
spec 2091 2038 2092
subst 2068 2070 1961 2088 2093
refl 2064
law 2095
subst 2067 2063 1961 2094 2096
+ 471 532
+ 437 659
= 2098 2099
spec 2082 434 2083
spec 2100 2039 2101
subst 2062 2064 1962 2097 2102
refl 2058
law 2104
subst 2061 2057 1962 2103 2105
+ 471 525
+ 468 659
= 2107 2108
spec 2082 433 2083
spec 2109 2040 2110
subst 2056 2058 1963 2106 2111
refl 2052
law 2113
subst 2055 2051 1963 2112 2114
+ 471 518
+ 435 659
= 2116 2117
spec 2082 432 2083
spec 2118 2041 2119
subst 2050 2052 1964 2115 2120
+ 285 1938
+ 438 2122
+ 326 1945
+ 471 2124
= 2125 659
= 2124 1
+ 285 1937
+ 432 2128
+ 326 1944
+ 435 2130
= 2131 518
= 2130 1
+ 285 1936
+ 433 2134
+ 326 1943
+ 468 2136
= 2137 525
= 2136 1
+ 285 1935
+ 434 2140
+ 326 1942
+ 437 2142
= 2143 532
= 2142 1
+ 285 455
+ 435 2146
+ 326 467
+ 469 2148
= 2149 534
= 2148 1
+ 285 454
+ 436 2152
+ 326 466
+ 439 2154
= 2155 536
= 2154 1
+ 285 294
+ 439 2158
+ 326 285
+ 465 2160
= 2161 540
spec 1045 294 1046
refl 2159
law 2164
subst 2162 2158 440 2163 2165
+ 326 540
+ 465 784
= 2167 2168
spec 1058 439 1059
spec 2169 294 2170
subst 2157 2159 441 2166 2171
refl 2153
law 2173
subst 2156 2152 441 2172 2174
+ 326 536
+ 439 784
= 2176 2177
spec 1058 436 1059
spec 2178 454 2179
subst 2151 2153 2038 2175 2180
refl 2147
law 2182
subst 2150 2146 2038 2181 2183
spec 1068 455 1069
subst 2145 2147 2039 2184 2185
refl 2141
law 2187
subst 2144 2140 2039 2186 2188
+ 326 532
= 2190 1100
spec 1058 434 1059
spec 2191 1935 2192
subst 2139 2141 2040 2189 2193
refl 2135
law 2195
subst 2138 2134 2040 2194 2196
spec 1839 1936 1840
subst 2133 2135 2041 2197 2198
refl 2129
law 2200
subst 2132 2128 2041 2199 2201
spec 1077 1937 1078
subst 2127 2129 2042 2202 2203
refl 2123
law 2205
subst 2126 2122 2042 2204 2206
+ 472 1
+ 471 784
= 2208 2209
+ 2077 5
+ 2211 1
= 2212 2078
all 2213
spec 23 438 313
spec 2214 285 2215
spec 2210 1938 2216
subst 2037 2123 2043 2207 2217
subst 2037 2043 1964 2121 2218
refl 2033
law 2220
subst 2036 2032 1964 2219 2221
+ 473 1
+ 470 2208
= 2223 2224
spec 1471 456 1472
spec 2225 1938 2226
subst 1959 2033 1965 2222 2227
subst 1959 1965 448 2031 2228
refl 1955
law 2230
subst 1958 1954 448 2229 2231
+ 1940 1
+ 5 2223
= 2233 2234
spec 23 1 313
spec 22 457 2236
spec 2235 1938 2237
subst 1953 1955 449 2232 2238
refl 1949
law 2240
subst 1952 1948 449 2239 2241
+ 1941 1
+ 51 2233
= 2243 2244
spec 1514 1933 1515
spec 2245 1938 2246
subst 1947 1949 450 2242 2247
+ 1934 362
+ 1941 412
= 2250 2243
= 412 1
+ 1682 1140
+ 469 285
+ 435 2254
+ 437 1888
+ 468 2256
+ 2255 2257
= 2258 1
+ 1681 1140
+ 432 2260
+ 2254 2257
+ 435 2262
= 2263 518
= 2262 1
+ 434 455
+ 433 2266
+ 435 2267
+ 437 467
+ 468 2269
+ 469 2270
= 2271 1
+ 435 2266
+ 433 2273
+ 469 2269
+ 468 2275
= 2276 525
+ 469 532
+ 437 534
= 2278 2279
spec 1434 434 1435
spec 2280 455 2281
refl 2274
law 2283
subst 2277 2273 1936 2282 2284
+ 469 525
+ 468 534
= 2286 2287
spec 1434 433 1435
spec 2288 2266 2289
subst 2272 2274 1937 2285 2290
+ 294 1140
+ 435 2292
+ 285 2257
+ 469 2294
= 2295 534
= 2294 1
+ 294 1139
+ 433 2298
+ 285 2256
+ 468 2300
= 2301 525
= 2300 1
+ 434 1887
+ 437 1889
= 2305 532
refl 2304
law 2307
subst 2306 1887 455 1905 2308
spec 814 1138 815
subst 2303 2304 2266 2309 2310
refl 2299
law 2312
subst 2302 2298 2266 2311 2313
spec 823 1139 824
subst 2297 2299 2267 2314 2315
refl 2293
law 2317
subst 2296 2292 2267 2316 2318
+ 2254 1
= 2320 804
spec 1485 294 1486
spec 2321 1140 2322
subst 2265 2293 2268 2319 2323
subst 2265 2268 1937 2291 2324
refl 2261
law 2326
subst 2264 2260 1937 2325 2327
+ 2255 1
+ 435 2320
= 2329 2330
spec 1499 1681 1500
spec 2331 1140 2332
subst 2259 2261 1938 2328 2333
+ 1682 361
+ 2255 411
= 2336 2329
= 411 1
+ 1140 0
add0 1140
law 2340
+ 1140 360
+ 2257 410
+ 2257 1
= 2343 2344
= 410 1
* 894 0
mul0 894
law 2348
= 410 1144
refl 360
law 2351
subst 2350 318 894 1658 2352
subst 2346 2347 0 2349 2353
refl 2342
law 2355
subst 2345 360 0 2354 2356
+ 1 410
= 411 2358
= 404 1
* 1140 51
* 2257 51
= 2362 1
* 1139 51
+ 1754 2364
* 2256 51
+ 1757 2366
= 2367 1
+ 433 2364
+ 468 2366
= 2370 525
= 2366 1
* 1138 51
+ 1765 2373
* 1888 51
+ 1273 2375
= 2376 1
+ 434 2373
+ 437 2375
= 2379 532
= 2375 1
* 436 51
* 439 51
+ 2382 2383
* 465 51
+ 2383 2385
= 2386 1
+ 436 2383
+ 439 2385
= 2389 536
spec 53 439 313
refl 2388
law 2392
subst 2390 2383 439 2391 2393
+ 1 2385
= 2386 2395
spec 53 436 313
refl 2384
law 2398
subst 2396 2382 436 2397 2399
subst 2387 2388 1138 2394 2400
* 1888 1
* 439 1
* 465 1
+ 2403 2404
= 2402 2405
* 875 1
+ 2404 59
= 2407 2408
all 2409
spec 80 436 313
spec 2410 439 2411
spec 2406 51 2412
subst 2381 2384 1138 2401 2413
refl 2378
law 2415
subst 2380 2373 1138 2414 2416
+ 1 2375
= 2376 2418
refl 2374
law 2420
subst 2419 1765 434 1780 2421
subst 2377 2378 1139 2417 2422
* 2256 1
+ 1786 2402
= 2424 2425
spec 1793 1138 1794
spec 2426 51 2427
subst 2372 2374 1139 2423 2428
refl 2369
law 2430
subst 2371 2364 1139 2429 2431
+ 1 2366
= 2367 2433
refl 2365
law 2435
subst 2434 1754 433 1803 2436
subst 2368 2369 1140 2432 2437
* 2257 1
+ 1809 2424
= 2439 2440
spec 1816 1139 1817
spec 2441 51 2442
subst 2363 2365 1140 2438 2443
= 404 52
refl 359
law 2446
subst 2445 321 1140 1218 2447
subst 2360 2361 1140 2444 2448
refl 361
law 2450
subst 2359 359 1140 2449 2451
subst 2338 2342 2339 2357 2452
subst 2338 2339 1140 2341 2453
refl 2335
law 2455
subst 2337 361 1140 2454 2456
+ 1 411
= 412 2458
= 398 1
+ 1682 0
add0 1682
law 2462
+ 1682 357
+ 2255 397
= 2465 2329
= 397 1
* 889 0
mul0 889
law 2469
= 397 1144
refl 357
law 2472
subst 2471 344 889 1868 2473
subst 2467 2468 0 2470 2474
refl 2464
law 2476
subst 2466 357 0 2475 2477
+ 1 397
= 398 2479
= 393 1
* 1682 51
* 2255 51
= 2483 1
* 1681 51
+ 1252 2485
* 2254 51
+ 1255 2487
= 2488 1
+ 432 2485
+ 435 2487
= 2491 518
= 2487 1
* 294 51
+ 1255 2494
+ 1265 1766
= 2496 1
+ 435 2494
+ 469 1766
= 2499 534
spec 53 294 313
refl 2498
law 2502
subst 2500 2494 294 2501 2503
+ 1 1766
= 2496 2505
refl 2495
law 2507
subst 2506 1255 435 1315 2508
subst 2497 2498 1681 2504 2509
* 2254 1
* 285 1
+ 1321 2512
= 2511 2513
spec 1330 294 1331
spec 2514 51 2515
subst 2493 2495 1681 2510 2516
refl 2490
law 2518
subst 2492 2485 1681 2517 2519
+ 1 2487
= 2488 2521
refl 2486
law 2523
subst 2522 1252 432 1340 2524
subst 2489 2490 1682 2520 2525
* 2255 1
+ 1346 2511
= 2527 2528
spec 1353 1681 1354
spec 2529 51 2530
subst 2484 2486 1682 2526 2531
= 393 52
refl 356
law 2534
subst 2533 349 1682 1740 2535
subst 2481 2482 1682 2532 2536
refl 358
law 2538
subst 2480 356 1682 2537 2539
subst 2460 2464 2461 2478 2540
subst 2460 2461 1682 2463 2541
refl 362
law 2543
subst 2459 358 1682 2542 2544
subst 2252 2335 2253 2457 2545
subst 2252 2253 1938 2334 2546
refl 2249
law 2548
subst 2251 362 1938 2547 2549
+ 1 412
= 413 2551
= 367 1
+ 51 457
+ 2554 1
+ 51 473
+ 2556 5
= 2557 1
+ 457 1
+ 51 2559
+ 473 5
+ 51 2561
= 2562 505
= 2561 1
+ 1 456
+ 437 2565
spec 986 456 1452
+ 456 1
+ 437 2568
+ 472 5
+ 470 2570
= 2571 657
= 2570 1
+ 438 1698
+ 471 8
+ 5 659
= 2575 2576
spec 2082 1 2083
spec 2577 285 2578
+ 438 780
+ 326 5
+ 471 2581
= 2582 659
spec 1045 1 1046
refl 2580
law 2585
subst 2583 780 1698 2584 2586
spec 2210 1 2216
subst 2573 2580 2574 2587 2588
subst 2573 2574 2565 2579 2589
refl 2569
law 2591
subst 2572 2568 2565 2590 2592
spec 2225 1 2226
subst 2564 2569 2566 2593 2594
subst 2564 2566 1933 2567 2595
refl 2560
law 2597
subst 2563 2559 1933 2596 2598
+ 2556 1
+ 51 2223
= 2600 2601
spec 1514 457 1515
spec 2602 1 2603
subst 2558 2560 1934 2599 2604
= 367 13
= 331 1
+ 457 51
+ 473 51
= 2609 1
+ 51 456
+ 437 2611
spec 1554 456 1555
+ 456 51
+ 437 2614
+ 472 51
+ 470 2616
= 2617 657
= 2616 1
+ 51 285
+ 438 2620
+ 471 505
+ 51 659
= 2622 2623
spec 2082 51 2083
spec 2624 285 2625
+ 285 51
+ 438 2627
+ 326 51
+ 471 2629
= 2630 659
spec 1045 51 1046
refl 2628
law 2633
subst 2631 2627 2620 2632 2634
spec 2210 51 2216
subst 2619 2628 2621 2635 2636
subst 2619 2621 2611 2626 2637
refl 2615
law 2639
subst 2618 2614 2611 2638 2640
spec 2225 51 2226
subst 2610 2615 2612 2641 2642
subst 2610 2612 2554 2613 2643
s 457
= 1 2609
+ 457 0
s 2647
+ 473 0
s 2649
= 2650 175
add0 457
law 2652
refl 2648
law 2654
subst 2651 2647 457 2653 2655
addS 457 0
law 2657
subst 2610 2648 2645 2656 2658
refl 2608
law 2660
subst 2646 2608 2645 2659 2661
= 331 175
= 330 1
= 330 784
= 329 1
+ 438 437
spec 1460 437 1461
+ 438 289
+ 471 328
= 2670 659
spec 1729 106 1730
refl 2669
law 2673
subst 2671 289 437 2672 2674
+ 1 328
= 329 2676
spec 1719 121 1720
refl 290
law 2679
subst 2677 287 438 2678 2680
subst 2666 2669 2667 2675 2681
subst 2666 2667 890 2668 2682
refl 291
law 2684
subst 2665 290 890 2683 2685
subst 2664 1033 457 1062 2686
refl 292
law 2688
subst 2663 291 457 2687 2689
subst 2607 2645 2608 2662 2690
subst 2607 2608 2554 2644 2691
refl 293
law 2693
subst 2606 292 2554 2692 2694
subst 2553 2555 1934 2605 2695
refl 364
law 2697
subst 2552 293 1934 2696 2698
subst 414 2249 1939 2550 2699
subst 414 1939 450 2248 2700
subst 414 450 415 1932 2701
subst 414 415 365 431 2702
mp 366 389 2703
intro 2704
+ 52 422
+ 420 2706
+ 404 1144
+ 398 2708
= 2707 2709
= 1 409
subst 2711 318 321 313 1656
+ 52 419
+ 404 422
+ 2713 2714
+ 393 1144
+ 2716 2714
= 2715 2717
= 1 396
subst 2719 344 349 313 1866
+ 356 350
+ 359 353
+ 2721 2722
refl 2723
law 2724
subst 2718 349 344 2720 2725
subst 2710 321 318 2712 2726
mp 363 2705 2727
mp 299 340 2728
intro 2729
mp 339 313 2730
intro 2731
gen 2732
mp 324 313 2733
intro 2734
dne 2735
intro 2736
s 286
+ 2738 1
= 2739 288
imp 2740 83
all 2741
imp 2742 83
s 288
+ 2744 1
= 2745 294
imp 2746 83
all 2747
imp 2748 83
s 401
+ 2750 1
= 2751 5
imp 2752 83
all 2753
imp 2754 83
+ 405 433
s 2756
+ 2757 1
* 5 294
+ 2759 402
= 2758 2760
imp 2761 83
all 2762
imp 2763 83
imp 2755 2764
imp 2749 2765
+ 1 106
s 294
+ 2768 1
= 2769 285
imp 2770 83
all 2771
imp 2772 83
* 17 285
+ 2774 2759
s 2775
+ 2776 1
* 5 285
+ 2778 468
= 2777 2779
imp 2780 83
all 2781
imp 2782 83
imp 168 2783
imp 2773 2784
all 2785
+ 5 17
= 240 326
imp 2788 83
all 2789
imp 2790 83
* 17 326
+ 2792 226
s 2793
+ 2794 1
* 5 326
+ 2796 249
= 2795 2797
imp 2798 83
all 2799
imp 2800 83
imp 168 2801
imp 2791 2802
all 2803
all 2804
spec 277 286 313
spec 2805 121 2806
spec 2786 2787 2807
spec 2766 2767 2808
= 7 294
imp 2810 83
all 2811
imp 2812 83
+ 0 121
= 1 286
+ 0 286
= 1 2816
spec 3 121 313
refl 2814
law 2819
subst 2817 2814 121 2818 2820
refl 121
law 2822
subst 2815 121 2814 2821 2823
+ 0 288
s 2825
+ 2826 1
= 2827 5
imp 2828 83
all 2829
imp 2830 83
= 1 288
= 1 2825
spec 3 286 313
refl 2816
law 2835
subst 2833 2816 286 2834 2836
refl 286
law 2838
subst 2832 286 2816 2837 2839
subst 2831 2816 286 2840 313
subst 2813 2814 121 2824 2841
mp 2743 2809 2842
mp 310 2843 313
mp 325 2737 2844
intro 2845
mp 312 313 2846
intro 313
imp 2764 2755
imp 2749 2849
imp 2783 168
imp 2773 2851
all 2852
imp 2801 168
imp 2791 2854
all 2855
all 2856
spec 283 286 313
spec 2857 121 2858
spec 2853 2787 2859
spec 2850 2767 2860
mp 2743 2861 2842
mp 325 2862 313
mp 310 2848 2863
intro 2864
+ 408 1
= 2866 403
imp 2867 83
all 2868
imp 2869 83
spec 2868 1 313
+ 357 356
* 293 51
* 298 0
+ 2873 2874
+ 2872 2875
+ 350 345
* 298 51
* 293 0
+ 2878 2879
+ 2877 2880
= 2876 2881
+ 318 2881
+ 321 2881
= 2883 2884
+ 409 1
+ 403 1
= 2886 2887
= 409 403
imp 2888 2889
+ 121 286
* 2891 285
+ 106 288
* 2893 294
+ 2892 2894
s 2895
+ 2896 17
+ 2897 1
= 2898 8
= 2897 5
imp 2899 2900
all 2901
spec 40 318 313
spec 2902 321 2903
spec 2890 2881 2904
mp 2885 2905 313
intro 2906
+ 419 418
* 335 51
* 367 0
+ 2909 2910
+ 2908 2911
+ 409 2912
= 2913 1
+ 321 2876
+ 403 2912
= 2887 2916
+ 397 393
* 367 51
* 335 0
+ 2919 2920
+ 2918 2921
= 1 2922
refl 2876
law 2924
subst 2923 2876 2881 313 2925
refl 2884
law 2927
subst 2917 2881 2876 2926 2928
+ 403 2922
= 1 2930
= 2930 1
+ 432 600
+ 1 2933
+ 51 2934
+ 1140 2935
+ 435 609
+ 5 2937
+ 51 2938
+ 2257 2939
= 2940 1
+ 432 446
+ 1 2942
+ 51 2943
+ 433 2944
+ 439 492
+ 469 2946
+ 437 2947
+ 435 2948
+ 5 2949
+ 51 2950
+ 468 2951
= 2952 1
+ 433 2943
+ 51 2954
+ 468 2950
+ 51 2956
= 2957 505
= 2956 1
+ 433 2942
+ 1 2960
+ 468 2949
+ 5 2962
= 2963 8
spec 927 446 935
refl 2961
law 2966
subst 2964 2960 448 2965 2967
spec 942 2942 943
subst 2959 2961 449 2968 2969
refl 2955
law 2971
subst 2958 2954 449 2970 2972
spec 951 2943 952
subst 2953 2955 450 2973 2974
+ 1139 2935
+ 433 2976
+ 2256 2939
+ 468 2978
= 2979 525
= 2978 1
+ 432 445
+ 1 2982
+ 51 2983
+ 434 2984
+ 435 2947
+ 5 2986
+ 51 2987
+ 437 2988
= 2989 1
+ 434 2983
+ 51 2991
+ 437 2987
+ 51 2993
= 2994 505
= 2993 1
+ 434 2982
+ 1 2997
+ 437 2986
+ 5 2999
= 3000 8
spec 983 445 989
refl 2998
law 3003
subst 3001 2997 2942 3002 3004
spec 996 2982 997
subst 2996 2998 2943 3005 3006
refl 2992
law 3008
subst 2995 2991 2943 3007 3009
spec 1005 2983 1006
subst 2990 2992 2944 3010 3011
+ 1138 2935
+ 434 3013
+ 1888 2939
+ 437 3015
= 3016 532
= 3015 1
+ 432 482
+ 1 3019
+ 51 3020
+ 436 3021
+ 435 493
+ 5 3023
+ 51 3024
+ 439 3025
= 3026 1
+ 436 3020
+ 51 3028
+ 439 3024
+ 51 3030
= 3031 505
= 3030 1
+ 436 3019
+ 1 3034
+ 439 3023
+ 5 3036
= 3037 8
= 3036 1
+ 432 528
+ 435 530
= 3041 518
refl 3040
law 3043
subst 3042 528 445 546 3044
spec 570 482 571
subst 3039 3040 2982 3045 3046
refl 3035
law 3048
subst 3038 3034 2982 3047 3049
spec 579 3019 580
subst 3033 3035 2983 3050 3051
refl 3029
law 3053
subst 3032 3028 2983 3052 3054
spec 588 3020 589
subst 3027 3029 2984 3055 3056
+ 439 2935
+ 436 3058
+ 465 2939
+ 439 3060
= 3061 536
= 3060 1
+ 439 2934
+ 51 3064
+ 465 2938
+ 51 3066
= 3067 505
= 3066 1
+ 439 2933
+ 1 3070
+ 465 2937
+ 5 3072
= 3073 8
= 3072 1
+ 432 641
+ 435 643
= 3077 518
refl 3076
law 3079
subst 3078 641 482 689 3080
spec 713 600 714
subst 3075 3076 3019 3081 3082
refl 3071
law 3084
subst 3074 3070 3019 3083 3085
spec 542 2933 720
subst 3069 3071 3020 3086 3087
refl 3065
law 3089
subst 3068 3064 3020 3088 3090
spec 728 2934 729
subst 3063 3065 3021 3091 3092
refl 3059
law 3094
subst 3062 3058 3021 3093 3095
+ 1888 1
+ 439 540
= 3097 3098
spec 878 439 879
spec 3099 2935 3100
subst 3018 3059 3022 3096 3101
subst 3018 3022 2984 3057 3102
refl 3014
law 3104
subst 3017 3013 2984 3103 3105
+ 2256 1
+ 437 3097
= 3107 3108
spec 1105 1138 1106
spec 3109 2935 3110
subst 2981 3014 2985 3106 3111
subst 2981 2985 2944 3012 3112
refl 2977
law 3114
subst 2980 2976 2944 3113 3115
+ 468 3107
= 2344 3117
spec 1120 1139 1121
spec 3118 2935 3119
subst 2941 2977 2945 3116 3120
subst 2941 2945 450 2975 3121
+ 1140 2876
+ 2257 2922
= 3124 2344
= 2922 1
+ 1682 1934
+ 2255 1941
= 3128 1
+ 1 600
+ 51 3130
+ 432 3131
+ 5 609
+ 51 3133
+ 435 3134
= 3135 1
+ 432 3130
+ 51 3137
+ 435 3133
+ 51 3139
= 3140 505
spec 1414 600 1420
refl 3138
law 3143
subst 3141 3137 2934 3142 3144
spec 1528 3130 1529
subst 3136 3138 2935 3145 3146
+ 1681 1934
+ 432 3148
+ 2254 1941
+ 435 3150
= 3151 518
= 3150 1
+ 1 599
+ 51 3154
+ 435 3155
+ 5 608
+ 51 3157
+ 469 3158
= 3159 1
+ 435 3154
+ 51 3161
+ 469 3157
+ 51 3163
= 3164 505
spec 1417 599 1436
refl 3162
law 3167
subst 3165 3161 3130 3166 3168
spec 1541 3154 1542
subst 3160 3162 3131 3169 3170
+ 294 1934
+ 435 3172
+ 285 1941
+ 469 3174
= 3175 534
= 3174 1
+ 294 1933
+ 51 3178
+ 285 1940
+ 51 3180
= 3181 505
= 3180 1
+ 1 768
+ 5 770
= 3185 8
refl 3184
law 3187
subst 3186 768 599 799 3188
spec 841 457 842
subst 3183 3184 3154 3189 3190
refl 3179
law 3192
subst 3182 3178 3154 3191 3193
spec 850 1933 851
subst 3177 3179 3155 3194 3195
refl 3173
law 3197
subst 3176 3172 3155 3196 3198
spec 2321 1934 2322
subst 3153 3173 3156 3199 3200
subst 3153 3156 3131 3171 3201
refl 3149
law 3203
subst 3152 3148 3131 3202 3204
spec 2331 1934 2332
subst 3129 3149 3132 3205 3206
subst 3129 3132 2935 3147 3207
+ 1682 2875
+ 2255 2921
= 3210 2329
= 2921 1
+ 1934 0
add0 1934
law 3214
+ 1934 2874
+ 1941 2920
= 3217 2243
= 2920 1
* 455 0
mul0 455
law 3221
= 2920 1144
refl 2874
law 3224
subst 3223 298 455 1926 3225
subst 3219 3220 0 3222 3226
refl 3216
law 3228
subst 3218 2874 0 3227 3229
+ 1 2920
= 2921 3231
= 2919 1
* 1934 51
* 1941 51
= 3235 1
* 1933 51
+ 1232 3237
* 1940 51
+ 1232 3239
= 3240 1
+ 51 3237
+ 51 3239
= 3243 505
= 3239 1
* 457 51
+ 52 3246
* 473 51
+ 1244 3248
= 3249 1
+ 1 3246
+ 5 3248
= 3252 8
= 3248 1
* 456 51
+ 1273 3255
* 472 51
+ 1276 3257
= 3258 1
+ 437 3255
+ 470 3257
= 3261 657
= 3257 1
+ 1274 1766
+ 1277 1768
= 3265 1
+ 438 1766
+ 471 1768
= 3268 659
refl 3267
law 3270
subst 3269 1766 285 1774 3271
= 3265 1778
refl 3264
law 3274
subst 3273 1274 438 1283 3275
subst 3266 3267 456 3272 3276
* 472 1
+ 1296 1787
= 3278 3279
* 2211 1
* 2077 1
+ 3282 59
= 3281 3283
all 3284
spec 80 438 313
spec 3285 285 3286
spec 3280 51 3287
subst 3263 3264 456 3277 3288
refl 3260
law 3290
subst 3262 3255 456 3289 3291
+ 1 3257
= 3258 3293
refl 3256
law 3295
subst 3294 1273 437 1289 3296
subst 3259 3260 457 3292 3297
* 473 1
+ 1295 3278
= 3299 3300
spec 1305 456 1306
spec 3301 51 3302
subst 3254 3256 457 3298 3303
refl 3251
law 3305
subst 3253 3246 457 3304 3306
+ 1 3248
= 3249 3308
refl 3247
law 3310
subst 3309 52 1 1363 3311
subst 3250 3251 1933 3307 3312
* 1940 1
+ 59 3299
= 3314 3315
spec 79 457 1371
spec 3316 51 3317
subst 3245 3247 1933 3313 3318
refl 3242
law 3320
subst 3244 3237 1933 3319 3321
+ 1 3239
= 3240 3323
refl 3238
law 3325
subst 3324 1232 51 1380 3326
subst 3241 3242 1934 3322 3327
* 1941 1
+ 55 3314
= 3329 3330
spec 1392 1933 1393
spec 3331 51 3332
subst 3236 3238 1934 3328 3333
= 2919 52
refl 2873
law 3336
subst 3335 293 1934 2696 3337
subst 3233 3234 1934 3334 3338
refl 2875
law 3340
subst 3232 2873 1934 3339 3341
subst 3212 3216 3213 3230 3342
subst 3212 3213 1934 3215 3343
refl 3209
law 3345
subst 3211 2875 1934 3344 3346
+ 1 2921
= 2922 3348
= 2918 1
+ 0 1682
spec 3 1682 313
+ 0 356
+ 0 393
= 3354 2
refl 3353
law 3356
subst 3355 356 1682 2537 3357
+ 1 393
= 2918 3359
refl 2872
law 3361
subst 3360 357 0 2475 3362
subst 3350 3353 3351 3358 3363
subst 3350 3351 1682 3352 3364
subst 3349 2872 1682 3365 2925
subst 3126 3209 3127 3347 3366
subst 3126 3127 2935 3208 3367
refl 3123
law 3369
subst 3125 2876 2935 3368 3370
+ 1 2922
= 2930 3372
refl 2915
law 3374
subst 3373 321 1140 1218 3375
subst 2932 3123 2936 3371 3376
subst 2932 2936 450 3122 3377
subst 2931 2915 450 3378 3375
+ 434 2038
+ 433 3380
+ 894 3381
+ 437 2044
+ 468 3383
+ 902 3384
= 3385 1
+ 893 3381
+ 51 3387
+ 901 3384
+ 51 3389
= 3390 505
= 3389 1
+ 892 3381
+ 1 3393
+ 900 3384
+ 5 3395
= 3396 8
= 3395 1
+ 891 3381
+ 432 3399
+ 899 3384
+ 435 3401
= 3402 518
= 3401 1
+ 434 444
+ 433 3405
+ 435 3406
+ 437 2946
+ 468 3408
+ 469 3409
= 3410 1
+ 435 3405
+ 433 3412
+ 469 3408
+ 468 3414
= 3415 525
spec 2280 444 2281
refl 3413
law 3418
subst 3416 3412 446 3417 3419
spec 2288 3405 2289
subst 3411 3413 447 3420 3421
+ 890 3381
+ 435 3423
+ 898 3384
+ 469 3425
= 3426 534
= 3425 1
+ 434 1960
+ 433 3429
+ 437 3430
+ 437 1966
+ 468 3432
+ 470 3433
= 3434 1
+ 437 3429
+ 433 3436
+ 470 3432
+ 468 3438
= 3439 525
= 3438 1
+ 434 1991
+ 437 1993
= 3443 532
refl 3442
law 3445
subst 3444 1991 444 2000 3446
spec 2014 1960 2015
subst 3441 3442 3405 3447 3448
refl 3437
law 3450
subst 3440 3436 3405 3449 3451
spec 2023 3429 2024
subst 3435 3437 3406 3452 3453
+ 438 3381
+ 437 3455
+ 471 3384
+ 470 3457
= 3458 657
= 3457 1
+ 438 3380
+ 433 3461
+ 471 3383
+ 468 3463
= 3464 525
= 3463 1
+ 434 2069
+ 437 2071
= 3468 532
refl 3467
law 3470
subst 3469 2069 1960 2085 3471
spec 2100 2038 2101
subst 3466 3467 3429 3472 3473
refl 3462
law 3475
subst 3465 3461 3429 3474 3476
spec 2109 3380 2110
subst 3460 3462 3430 3477 3478
refl 3456
law 3480
subst 3459 3455 3430 3479 3481
spec 1468 3381 1473
subst 3428 3456 3431 3482 3483
subst 3428 3431 3406 3454 3484
refl 3424
law 3486
subst 3427 3423 3406 3485 3487
spec 1482 3381 1487
subst 3404 3424 3407 3488 3489
subst 3404 3407 447 3422 3490
refl 3400
law 3492
subst 3403 3399 447 3491 3493
spec 1496 3381 1501
subst 3398 3400 448 3494 3495
refl 3394
law 3497
subst 3397 3393 448 3496 3498
+ 901 1
+ 5 1494
= 3500 3501
spec 22 892 2236
spec 3502 3381 3503
subst 3392 3394 449 3499 3504
refl 3388
law 3506
subst 3391 3387 449 3505 3507
+ 51 3500
= 1135 3509
spec 1514 893 1515
spec 3510 3381 3511
subst 3386 3388 450 3508 3512
+ 894 2881
+ 902 2912
= 3515 1135
= 2912 1
+ 889 455
+ 897 467
= 3519 1
+ 888 455
+ 433 3521
+ 896 467
+ 468 3523
= 3524 525
= 3523 1
+ 434 2146
+ 437 2148
= 3528 532
refl 3527
law 3530
subst 3529 2146 2038 2181 3531
spec 1101 455 1107
subst 3526 3527 3380 3532 3533
refl 3522
law 3535
subst 3525 3521 3380 3534 3536
spec 1116 455 1122
subst 3520 3522 3381 3537 3538
+ 889 2880
+ 897 2911
= 3541 1114
= 2911 1
+ 455 0
add0 455
law 3545
+ 455 2879
+ 467 2910
= 3548 872
= 2910 1
* 1934 0
mul0 1934
law 3552
= 2910 1144
refl 2879
law 3555
subst 3554 293 1934 2696 3556
subst 3550 3551 0 3553 3557
refl 3547
law 3559
subst 3549 2879 0 3558 3560
+ 1 2910
= 2911 3562
= 2909 1
* 455 51
* 467 51
= 3566 1
* 454 51
+ 2382 3568
* 466 51
+ 2383 3570
= 3571 1
+ 436 3568
+ 439 3570
= 3574 536
= 3570 1
+ 2383 2494
+ 2385 1766
= 3578 1
+ 439 2494
+ 465 1766
= 3581 540
refl 3580
law 3583
subst 3582 2494 294 2501 3584
= 3578 2505
refl 3577
law 3587
subst 3586 2383 439 2391 3588
subst 3579 3580 454 3585 3589
* 466 1
+ 2404 2512
= 3591 3592
* 860 1
* 663 1
+ 3595 59
= 3594 3596
all 3597
spec 80 439 313
spec 3598 294 3599
spec 3593 51 3600
subst 3576 3577 454 3590 3601
refl 3573
law 3603
subst 3575 3568 454 3602 3604
+ 1 3570
= 3571 3606
refl 3569
law 3608
subst 3607 2382 436 2397 3609
subst 3572 3573 455 3605 3610
* 467 1
+ 2403 3591
= 3612 3613
spec 2410 454 2411
spec 3614 51 3615
subst 3567 3569 455 3611 3616
= 2909 52
refl 2878
law 3619
subst 3618 298 455 1926 3620
subst 3564 3565 455 3617 3621
refl 2880
law 3623
subst 3563 2878 455 3622 3624
subst 3543 3547 3544 3561 3625
subst 3543 3544 455 3546 3626
refl 3540
law 3628
subst 3542 2880 455 3627 3629
+ 1 2911
= 2912 3631
= 2908 1
+ 0 889
spec 3 889 313
+ 0 345
+ 0 418
= 3637 2
refl 3636
law 3639
subst 3638 345 889 1872 3640
+ 1 418
= 2908 3642
refl 2877
law 3644
subst 3643 350 0 1744 3645
subst 3633 3636 3634 3641 3646
subst 3633 3634 889 3635 3647
refl 2881
law 3649
subst 3632 2877 889 3648 3650
subst 3517 3540 3518 3630 3651
subst 3517 3518 3381 3539 3652
refl 3514
law 3654
subst 3516 2881 3381 3653 3655
+ 1 2912
= 2913 3657
refl 2883
law 3659
subst 3658 318 894 1658 3660
subst 2914 3514 3382 3656 3661
subst 2914 3382 450 3513 3662
subst 2914 450 2915 3379 3663
subst 2914 2915 2884 2929 3664
mp 2885 2907 3665
intro 3666
+ 52 2920
+ 2918 3668
+ 2909 1144
+ 2908 3670
= 3669 3671
= 1 367
subst 3673 293 298 313 2694
+ 1144 393
+ 2909 2920
+ 3675 3676
+ 419 52
+ 3678 3676
= 3677 3679
+ 350 356
+ 2878 2874
+ 3681 3682
refl 3683
law 3684
subst 3680 349 344 2720 3685
subst 3672 298 293 3674 3686
mp 2882 3667 3687
mp 322 2871 3688
intro 3689
mp 2870 313 3690
intro 3691
gen 3692
mp 301 313 3693
intro 3694
dne 3695
mp 325 2865 3696
intro 3697
mp 311 2847 3698
intro 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
gen 3705
gen 3706
gen 3707
gen 3708
gen 3709
intro 3710
= 17 1
imp 3712 83
= 240 5
imp 3714 83
all 3715
imp 3716 83
imp 3713 3717
imp 115 3718
spec 192 5 313
spec 3719 1 3720
mp 102 3721 313
+ 436 245
s 3723
+ 3724 1
= 3725 5
imp 3726 83
all 3727
imp 3728 83
= 246 1
imp 3730 83
imp 3729 3731
spec 171 228 313
spec 3732 231 3733
mp 272 3734 313
* 1 121
+ 3736 226
+ 248 229
= 3737 3738
= 1 17
refl 5
law 3741
subst 3740 5 1 313 3742
+ 229 227
refl 3744
law 3745
subst 3739 1 5 3743 3746
mp 232 3735 3747
intro 3748
mp 169 3722 3749
intro 3750
s 121
+ 3752 1
= 3753 286
imp 3754 83
all 3755
imp 3756 83
+ 436 248
+ 3758 1
* 106 121
+ 432 3760
= 3759 3761
imp 3762 83
all 3763
imp 3764 83
imp 3765 115
imp 3757 3766
+ 1709 1
= 3768 1823
imp 3769 83
all 3770
imp 3771 83
imp 3772 102
imp 2743 3773
all 3774
= 240 294
imp 3776 83
all 3777
imp 3778 83
+ 468 226
+ 3780 1
+ 2759 249
= 3781 3782
imp 3783 83
all 3784
imp 3785 83
imp 3786 102
imp 3779 3787
all 3788
all 3789
spec 265 106 313
spec 3790 17 3791
spec 3775 5 3792
spec 3767 1 3793
mp 244 3794 313
= 247 267
imp 3796 83
all 3797
imp 3798 83
+ 3723 1
= 3800 3724
imp 3801 83
all 3802
imp 3803 83
= 3800 5
imp 3805 83
all 3806
imp 3807 83
imp 3729 3808
imp 3804 3809
+ 1160 1
= 3811 17
imp 3812 83
all 3813
imp 3814 83
= 3811 5
imp 3816 83
all 3817
imp 3818 83
imp 102 3819
imp 3815 3820
all 3821
s 228
spec 119 228 313
spec 3822 3823 3824
spec 3810 231 3825
spec 96 228 313
mp 3799 3826 3827
mp 272 3828 313
mp 254 3795 3829
mp 102 3751 3830
intro 3831
intro 3832
gen 3833
gen 3834
gen 3835
gen 3836
mp 284 3711 3837
intro 3838
imp 232 83
imp 3731 3729
imp 3808 3841
spec 192 228 313
spec 3842 231 3843
mp 254 3844 313
imp 3717 3713
spec 171 5 313
spec 3846 1 3847
mp 168 3848 313
= 121 106
imp 3850 83
+ 245 229
+ 3736 249
= 3852 3853
imp 3854 3712
imp 3851 3855
= 286 121
imp 3857 83
+ 432 3736
* 1 286
+ 3860 248
= 3859 3861
imp 3862 98
imp 3858 3863
all 3864
= 288 17
imp 3866 83
+ 433 227
+ 1718 230
= 3868 3869
imp 3870 98
imp 3867 3871
all 3872
all 3873
spec 237 106 313
spec 3874 17 3875
spec 3865 5 3876
spec 3856 1 3877
mp 225 3878 313
mp 232 3879 313
mp 98 3849 3880
intro 3881
mp 3840 3845 3882
intro 3883
imp 115 3765
imp 3757 3885
imp 102 3772
imp 2743 3887
all 3888
imp 102 3786
imp 3779 3890
all 3891
all 3892
spec 259 106 313
spec 3893 17 3894
spec 3889 5 3895
spec 3886 1 3896
mp 244 3897 313
= 25 150
imp 3899 83
all 3900
imp 3901 83
= 107 239
imp 3903 83
all 3904
imp 3905 83
imp 3717 115
imp 3906 3907
= 122 17
imp 3909 83
all 3910
imp 3911 83
= 122 5
imp 3913 83
all 3914
imp 3915 83
imp 102 3916
imp 3912 3917
all 3918
spec 119 5 313
spec 3919 6 3920
spec 3908 1 3921
spec 96 5 313
mp 3902 3922 3923
mp 168 3924 313
mp 102 3898 3925
mp 254 3884 3926
intro 3927
= 17 106
= 3753 5
imp 3930 83
all 3931
imp 3932 83
= 106 1
imp 3934 83
imp 3933 3935
spec 171 17 313
spec 3936 106 3937
mp 244 3938 313
= 1 121
refl 106
law 3941
subst 3940 106 17 313 3942
mp 3929 3939 3943
intro 3944
mp 225 3928 3945
intro 3946
intro 3947
gen 3948
gen 3949
gen 3950
gen 3951
mp 278 3839 3952
intro 3953
+ 106 175
= 3955 121
+ 249 226
+ 202 3957
= 3958 246
+ 203 3957
= 3960 250
+ 3760 245
+ 213 3962
+ 3963 1
+ 215 3962
= 3964 3965
imp 3966 83
all 3967
imp 3968 83
* 121 6
+ 3970 1
= 3971 213
imp 3972 83
all 3973
imp 3974 83
imp 3975 126
* 286 6
+ 3977 1
= 3978 215
imp 3979 83
all 3980
imp 3981 83
+ 286 1
= 3983 17
imp 3984 83
all 3985
imp 3986 83
imp 3982 3987
all 3988
spec 222 17 313
spec 3989 5 3990
spec 3976 1 3991
mp 219 3992 313
intro 3993
* 121 150
+ 3995 5
+ 3996 1
* 106 150
+ 3998 5
= 3997 3999
imp 4000 83
all 4001
imp 4002 83
+ 3995 1
= 4004 3998
imp 4005 83
all 4006
imp 4007 83
imp 4003 4008
* 286 239
+ 4010 5
+ 4011 1
= 4012 18
imp 4013 83
all 4014
imp 4015 83
+ 4010 1
= 4017 17
imp 4018 83
all 4019
imp 4020 83
imp 4016 4021
all 4022
spec 148 202 313
spec 4023 203 4024
spec 4009 3957 4025
mp 3969 4026 313
mp 219 3994 4027
intro 4028
+ 438 436
+ 3998 4030
= 8 4031
imp 4032 83
all 4033
imp 4034 83
= 1 3963
refl 3958
law 4037
subst 4036 3958 246 313 4038
= 1 3965
refl 3960
law 4041
subst 4040 3960 250 313 4042
subst 3819 250 3960 4043 313
subst 4035 246 3958 4039 4044
mp 3969 4029 4045
intro 4046
+ 70 3760
= 3965 4048
+ 121 6
= 1 4050
refl 3955
law 4052
subst 4051 3955 121 313 4053
subst 2815 121 3955 4054 2823
= 3965 1
+ 226 249
+ 5 4057
+ 64 4058
* 5 3955
+ 4060 249
* 17 4050
+ 4062 3760
= 1 4063
= 4063 1
+ 5 226
+ 64 4066
+ 4067 249
+ 17 245
+ 230 4069
+ 4070 3760
= 4071 1
+ 4066 249
+ 64 4073
+ 4069 3760
+ 230 4075
+ 230 1
= 4076 4077
+ 4069 1
+ 245 1
+ 17 4080
= 4079 4081
+ 106 8
= 141 4083
all 4084
spec 23 5 313
spec 4085 226 4086
spec 4082 249 4087
refl 4074
law 4089
subst 4078 4073 4058 4088 4090
+ 4070 1
+ 230 4079
= 4092 4093
+ 249 5
+ 4095 1
+ 249 8
= 4096 4097
all 4098
spec 23 64 313
spec 4099 4066 4100
spec 4094 249 4101
subst 4072 4074 4059 4091 4102
+ 1 3760
= 4063 4104
= 4062 1
+ 51 2767
* 5 4107
+ 51 306
* 17 4109
= 4110 1
+ 64 226
+ 5 4112
+ 17 4077
+ 230 25
= 4114 4115
+ 5 107
= 4083 4117
all 4118
spec 34 5 313
spec 4119 64 4120
spec 4116 226 4121
* 5 2767
+ 1244 4123
* 17 51
* 17 306
+ 4125 4126
= 4127 1
+ 5 4123
+ 17 4126
= 4130 25
= 4126 1
+ 59 226
+ 69 245
+ 1 245
= 4134 4135
= 70 227
spec 66 5 313
spec 4137 1 4138
refl 4133
law 4140
subst 4136 59 64 4139 4141
* 106 8
+ 129 1186
= 4143 4144
all 4145
spec 74 5 313
spec 4146 1 4147
spec 72 106 4148
subst 4132 4133 4112 4142 4149
refl 4129
law 4151
subst 4131 4123 4112 4150 4152
+ 1 4126
= 4127 4154
spec 53 5 313
refl 4124
law 4157
subst 4155 1244 5 4156 4158
subst 4128 4129 4113 4153 4159
* 17 505
+ 4125 70
= 4161 4162
spec 4146 51 4147
spec 4163 2767 4164
subst 4111 4124 4113 4160 4165
subst 4111 4113 4067 4122 4166
= 4062 70
= 4050 1
+ 106 505
+ 121 1388
= 4171 1
+ 51 107
+ 51 1190
= 4174 505
+ 1 121
= 122 4176
spec 15 106 313
spec 4177 1 4178
refl 4173
law 4180
subst 4175 107 2767 4179 4181
+ 121 505
+ 51 122
= 4183 4184
+ 286 8
+ 5 3983
= 4186 4187
all 4188
spec 34 106 313
spec 4189 51 4190
spec 4185 1 4191
subst 4172 4173 4107 4182 4192
= 4050 122
= 6 1
+ 1 51
spec 15 1 313
spec 14 51 4197
+ 5 51
= 1 4199
= 4199 1
+ 1 0
s 4202
+ 5 0
s 4204
= 4205 175
add0 1
law 4207
refl 4203
law 4209
subst 4206 4202 1 4208 4210
addS 1 0
law 4212
subst 4201 4203 175 4211 4213
refl 4196
law 4215
subst 4200 4196 175 4214 4216
subst 4195 4196 505 4198 4217
subst 4194 175 505 4218 4053
subst 4169 4170 4107 4193 4219
refl 4060
law 4221
subst 4168 3955 4107 4220 4222
subst 4106 4108 4067 4167 4223
refl 4061
law 4225
subst 4105 4060 4067 4224 4226
subst 4065 4068 4059 4103 4227
subst 4064 4061 4059 4228 4226
+ 64 5
+ 4230 4057
+ 230 17
+ 4232 1
= 4233 4115
spec 4099 5 4100
spec 4234 4057 4235
+ 4230 3957
+ 4232 3962
= 4238 4233
+ 3760 1
= 4240 4104
spec 15 249 313
spec 4241 226 4242
refl 4237
law 4244
subst 4239 3957 4057 4243 4245
+ 1 3962
= 3965 4247
= 215 1
* 5 505
* 17 1388
= 4251 1
+ 5 64
= 25 42
spec 15 5 313
spec 4254 64 4255
+ 1244 59
+ 4125 69
= 4258 1
+ 5 59
+ 17 69
= 4261 25
refl 4260
law 4263
subst 4262 59 64 4139 4264
+ 1 69
= 4258 4266
refl 4257
law 4268
subst 4267 1244 5 4156 4269
subst 4259 4260 4253 4265 4270
spec 4163 1 4164
subst 4252 4257 4253 4271 4272
subst 4252 4253 4230 4256 4273
= 215 70
refl 203
law 4276
subst 4275 175 505 4218 4277
subst 4249 4250 4230 4274 4278
subst 4248 203 4230 4279 4042
subst 4056 4237 4231 4246 4280
subst 4056 4231 4059 4236 4281
subst 4056 4059 4061 4229 4282
subst 4049 3955 121 4055 4283
mp 3961 4047 4284
intro 4285
+ 1186 245
= 3963 4287
= 3963 1
+ 17 249
+ 226 4290
+ 227 4291
* 17 3955
+ 4293 226
* 106 4050
+ 4295 245
= 1 4296
= 4296 1
+ 227 4290
+ 4299 226
+ 106 3760
+ 226 4301
+ 4302 245
= 4303 1
+ 4290 226
+ 227 4305
+ 4301 245
+ 226 4307
+ 226 1
= 4308 4309
= 4307 1
+ 17 4057
+ 106 4080
+ 245 107
= 4313 4314
+ 121 8
+ 5 122
= 4316 4317
all 4318
spec 34 17 313
spec 4319 226 4320
spec 4315 249 4321
+ 17 3957
+ 106 3962
= 4324 107
refl 4323
law 4326
subst 4325 3957 4057 4243 4327
+ 4301 1
+ 106 4240
= 4329 4330
+ 1190 1
= 4332 4316
all 4333
spec 23 17 313
spec 4334 249 4335
spec 4331 226 4336
subst 4311 4323 4312 4328 4337
subst 4311 4312 4291 4322 4338
refl 4306
law 4340
subst 4310 4305 4291 4339 4341
+ 4302 1
+ 226 4329
= 4343 4344
+ 245 5
+ 4346 1
+ 245 8
= 4347 4348
all 4349
spec 23 227 313
spec 4350 4290 4351
spec 4345 226 4352
subst 4304 4306 4292 4342 4353
= 4296 4135
= 4295 1
* 17 4107
* 106 4109
= 4358 1
+ 227 249
+ 17 4360
+ 106 4309
+ 226 107
= 4362 4363
spec 4319 227 4320
spec 4364 249 4365
* 17 2767
+ 4125 4367
* 106 51
* 106 306
+ 4369 4370
= 4371 1
+ 17 4367
+ 106 4370
= 4374 107
= 4370 1
+ 70 249
+ 129 3760
= 4378 4104
= 1186 229
spec 66 17 313
spec 4380 1 4381
refl 4377
law 4383
subst 4379 70 227 4382 4384
* 121 8
* 121 5
+ 4387 1187
= 4386 4388
all 4389
spec 74 17 313
spec 4390 1 4391
spec 4145 106 4392
subst 4376 4377 4360 4385 4393
refl 4373
law 4395
subst 4375 4367 4360 4394 4396
+ 1 4370
= 4371 4398
spec 53 17 313
refl 4368
law 4401
subst 4399 4125 17 4400 4402
subst 4372 4373 4361 4397 4403
* 106 505
+ 4369 1186
= 4405 4406
spec 4390 51 4391
spec 4407 2767 4408
subst 4359 4368 4361 4404 4409
subst 4359 4361 4299 4366 4410
= 4295 1186
refl 4293
law 4413
subst 4412 3955 4107 4220 4414
subst 4356 4357 4299 4411 4415
refl 4294
law 4417
subst 4355 4293 4299 4416 4418
subst 4298 4300 4292 4354 4419
subst 4297 4294 4292 4420 4418
+ 227 17
+ 4422 4057
+ 226 106
+ 245 3760
+ 4424 4425
= 4426 1
+ 227 4312
+ 106 4425
+ 226 4429
= 4430 4309
refl 4428
law 4432
subst 4431 4312 4291 4322 4433
+ 4424 1
= 4435 4363
spec 4350 17 4351
spec 4436 4057 4437
subst 4427 4428 4292 4434 4438
+ 4422 3957
+ 4424 3962
= 4441 4435
refl 4440
law 4443
subst 4442 3957 4057 4243 4444
= 3963 4247
= 213 1
* 106 1388
= 4448 1
+ 17 227
= 107 2767
spec 15 17 313
spec 4451 227 4452
+ 4369 129
= 4454 1
+ 17 70
+ 106 129
= 4457 107
refl 4456
law 4459
subst 4458 70 227 4382 4460
+ 1 129
= 4454 4462
refl 4162
law 4464
subst 4463 4125 17 4400 4465
subst 4455 4456 4450 4461 4466
spec 4407 1 4408
subst 4449 4162 4450 4467 4468
subst 4449 4450 4422 4453 4469
= 213 1186
refl 202
law 4472
subst 4471 175 505 4218 4473
subst 4447 4161 4422 4470 4474
subst 4446 202 4422 4475 4038
subst 4289 4440 4423 4445 4476
subst 4289 4423 4292 4439 4477
subst 4289 4292 4294 4421 4478
subst 4288 3955 121 4055 4479
mp 3959 4286 4480
intro 4481
+ 3752 5
= 1 4483
= 4483 1
+ 51 106
+ 4486 1
+ 51 121
+ 4488 5
= 4489 1
+ 4488 1
= 4491 4184
spec 1514 106 1515
spec 4492 1 4493
subst 4490 4173 4107 4182 4494
= 4483 13
= 3752 1
+ 106 51
spec 4177 51 4178
+ 121 51
= 1 4500
= 4500 1
+ 106 0
s 4503
+ 121 0
s 4505
= 4506 175
add0 106
law 4508
refl 4504
law 4510
subst 4507 4503 106 4509 4511
addS 106 0
law 4513
subst 4502 4504 239 4512 4514
refl 4498
law 4516
subst 4501 4498 239 4515 4517
subst 4497 4498 4486 4499 4518
refl 240
law 4520
subst 4496 239 4486 4519 4521
subst 4485 4487 4107 4495 4522
subst 4484 240 4107 4523 4521
subst 4169 4107 240 4524 4220
subst 4169 240 121 313 4525
mp 3956 4482 4526
mp 111 313 4527
intro 4528
gen 4529
mp 243 313 4530
intro 4531
dne 4532
intro 4533
intro 4534
gen 4535
gen 4536
gen 4537
gen 4538
mp 266 3954 4539
intro 4540
+ 434 3760
= 3800 4542
imp 4543 83
all 4544
imp 4545 83
= 3811 890
imp 4547 83
all 4548
imp 4549 83
* 1 6
+ 3723 4551
= 4552 4542
spec 4548 4551 313
+ 1187 436
* 5 150
+ 4555 4556
+ 1186 438
= 4557 4558
+ 286 150
= 1 4560
refl 4050
law 4562
subst 4561 4050 286 313 4563
subst 2832 286 4050 4564 2839
* 121 4560
+ 4566 3860
+ 4567 4556
* 1 4560
+ 4569 438
= 4568 4570
= 1 106
= 1 1190
refl 107
law 4574
subst 4573 107 17 313 4575
refl 17
law 4577
subst 4572 17 107 4576 4578
* 1190 286
+ 4566 4580
+ 4581 4556
= 4582 1
+ 3760 3760
+ 106 4584
+ 226 4585
+ 3736 4586
+ 64 4587
+ 1 4588
* 107 4050
+ 4590 3760
* 1190 4560
+ 4592 438
= 1 4593
= 4593 1
+ 3736 4302
+ 64 4596
+ 1 4597
+ 4598 3760
+ 121 438
+ 245 4600
+ 432 4601
+ 230 4602
+ 5 4603
+ 4604 438
= 4605 1
+ 4597 3760
+ 1 4607
+ 4603 438
+ 5 4609
= 4610 8
= 4609 1
+ 4596 3760
+ 64 4613
+ 4602 438
+ 230 4615
= 4616 4077
= 4615 1
+ 4302 3760
+ 3736 4619
+ 4601 438
+ 432 4621
+ 432 1
= 4622 4623
= 4621 1
+ 4301 3760
+ 226 4626
+ 4600 438
+ 245 4628
= 4629 4080
+ 4600 1
+ 121 1454
= 4631 4632
+ 286 5
+ 4634 1
= 4635 4186
all 4636
spec 23 106 313
spec 4637 3760 4638
spec 4633 3760 4639
refl 4627
law 4641
subst 4630 4626 4585 4640 4642
+ 4601 1
+ 245 4631
= 4644 4645
+ 436 5
+ 4647 1
+ 436 8
= 4648 4649
all 4650
spec 23 226 313
spec 4651 4301 4652
spec 4646 3760 4653
subst 4625 4627 4586 4643 4654
refl 4620
law 4656
subst 4624 4619 4586 4655 4657
+ 4602 1
+ 432 4644
= 4659 4660
+ 435 5
+ 4662 1
= 4663 1412
all 4664
spec 23 3736 313
spec 4665 4302 4666
spec 4661 3760 4667
subst 4618 4620 4587 4658 4668
refl 4614
law 4670
subst 4617 4613 4587 4669 4671
+ 4603 1
+ 230 4659
= 4673 4674
spec 4099 4596 4100
spec 4675 3760 4676
subst 4612 4614 4588 4672 4677
refl 4608
law 4679
subst 4611 4607 4588 4678 4680
+ 4604 1
+ 5 4673
= 4682 4683
spec 22 4597 2236
spec 4684 3760 4685
subst 4606 4608 4589 4681 4686
= 4593 1444
= 4592 1
* 2767 4109
+ 51 399
* 306 4691
= 4692 1
+ 64 3736
+ 1 4694
+ 4695 4302
+ 230 432
+ 5 4697
+ 4698 4601
= 4699 1
+ 4694 4302
+ 1 4701
+ 4697 4601
+ 5 4703
= 4704 8
+ 4697 1
+ 230 4623
= 4706 4707
spec 4099 3736 4100
spec 4708 4302 4709
refl 4702
law 4711
subst 4705 4701 4597 4710 4712
+ 4698 1
+ 5 4706
= 4714 4715
spec 22 4694 2236
spec 4716 4302 4717
subst 4700 4702 4598 4713 4718
* 1 4109
+ 4720 4358
* 5 4691
* 121 4691
+ 4722 4723
= 4724 1
+ 4695 4358
+ 4698 4723
= 4727 4714
= 4723 1
+ 226 3760
+ 106 4730
+ 121 4080
+ 245 122
= 4732 4733
spec 4189 226 4190
spec 4734 3760 4735
* 121 51
* 121 399
+ 4737 4738
= 4739 1
+ 121 4738
= 4741 122
= 4738 1
+ 127 438
= 4744 1444
= 1187 3736
spec 66 106 313
spec 4746 5 4747
refl 4378
law 4749
subst 4745 129 226 4748 4750
* 121 25
+ 127 1187
= 4752 4753
* 286 8
+ 347 1204
= 4755 4756
all 4757
spec 74 106 313
spec 4758 5 4759
spec 4754 121 4760
subst 4743 4378 4730 4751 4761
refl 4374
law 4763
subst 4742 4370 4730 4762 4764
+ 1 4738
= 4739 4766
spec 53 106 313
refl 4371
law 4769
subst 4767 4369 106 4768 4770
subst 4740 4374 4731 4765 4771
* 121 505
+ 4737 1187
= 4773 4774
spec 4758 51 4759
spec 4775 306 4776
subst 4729 4371 4731 4772 4777
subst 4729 4731 4302 4736 4778
refl 4726
law 4780
subst 4728 4358 4302 4779 4781
+ 1 4723
= 4724 4783
= 4722 1
* 1 306
+ 52 4786
* 5 399
+ 1244 4788
= 4789 1
+ 1 4786
+ 5 4788
= 4792 8
* 5 25
+ 230 59
= 4794 4795
spec 74 1 313
spec 73 5 4797
spec 4796 121 4798
refl 4791
law 4800
subst 4793 4786 4694 4799 4801
+ 1 4788
= 4789 4803
refl 4787
law 4805
subst 4804 52 1 1363 4806
subst 4790 4791 4695 4802 4807
= 4250 4257
spec 73 51 4797
spec 4809 306 4810
subst 4785 4787 4695 4808 4811
refl 4721
law 4813
subst 4784 4720 4695 4812 4814
subst 4725 4726 4696 4782 4815
* 306 1
+ 59 1187
= 4817 4818
spec 79 106 1371
spec 4819 4109 4820
subst 4693 4721 4696 4816 4821
subst 4693 4696 4598 4719 4822
* 2767 4050
* 306 4560
= 4825 4817
= 4560 1
+ 51 17
+ 286 4828
= 4829 1
+ 286 17
+ 51 4831
= 4832 505
+ 1 286
= 3983 4834
spec 15 121 313
spec 4835 5 4836
refl 4174
law 4838
subst 4833 1190 306 4837 4839
+ 286 505
+ 51 3983
= 4841 4842
+ 288 8
+ 288 1
+ 5 4845
= 4844 4846
all 4847
spec 34 121 313
spec 4848 51 4849
spec 4843 5 4850
subst 4830 4174 4109 4840 4851
= 4560 3983
= 150 1
spec 4254 51 4255
+ 17 51
= 1 4856
= 4856 1
+ 17 0
s 4859
= 4860 175
add0 5
law 4862
refl 4205
law 4864
subst 4861 4204 5 4863 4865
addS 5 0
law 4867
subst 4858 4205 6 4866 4868
refl 4199
law 4870
subst 4857 4199 6 4869 4871
subst 4854 4199 1388 4855 4872
subst 4853 6 1388 4873 4563
subst 4827 4171 4109 4852 4874
refl 4824
law 4876
subst 4826 4050 4109 4875 4877
= 4592 4569
refl 4590
law 4880
subst 4879 107 2767 4179 4881
subst 4689 4824 4690 4878 4882
subst 4689 4690 4598 4823 4883
refl 4591
law 4885
subst 4688 4590 4598 4884 4886
subst 4595 4599 4589 4687 4887
subst 4594 4591 4589 4888 4886
+ 1 64
+ 4587 4890
+ 438 438
+ 121 4892
+ 245 4893
+ 432 4894
+ 5 230
+ 4895 4896
= 4897 1
+ 64 4586
+ 1 4899
+ 3736 4900
+ 230 4894
+ 5 4902
+ 432 4903
= 4904 1
+ 3736 4899
+ 1 4906
+ 432 4902
+ 5 4908
= 4909 8
+ 432 4077
= 4911 4707
all 1414
spec 34 3736 313
spec 4913 64 4914
spec 4912 4586 4915
refl 4907
law 4917
subst 4910 4906 4588 4916 4918
+ 432 8
+ 5 4623
= 4920 4921
spec 4913 1 4914
spec 4922 4899 4923
subst 4905 4907 4589 4919 4924
+ 4586 4890
+ 3736 4926
+ 4894 4896
+ 432 4928
= 4929 4623
= 4928 1
+ 64 4585
+ 1 4932
+ 226 4933
+ 230 4893
+ 5 4935
+ 245 4936
= 4937 1
+ 226 4932
+ 1 4939
+ 245 4935
+ 5 4941
= 4942 8
+ 245 4077
+ 230 4080
= 4944 4945
+ 436 1
+ 5 4947
= 4649 4948
all 4949
spec 34 226 313
spec 4950 64 4951
spec 4946 4585 4952
refl 4940
law 4954
subst 4943 4939 4899 4953 4955
+ 5 4080
= 4348 4957
spec 4950 1 4951
spec 4958 4932 4959
subst 4938 4940 4900 4956 4960
+ 4585 4890
+ 226 4962
+ 4893 4896
+ 245 4964
= 4965 4080
= 4964 1
+ 64 4584
+ 1 4968
+ 106 4969
+ 230 4892
+ 5 4971
+ 121 4972
= 4973 1
+ 106 4968
+ 1 4975
+ 121 4971
+ 5 4977
= 4978 8
+ 121 4077
+ 230 122
= 4980 4981
spec 4189 64 4190
spec 4982 4584 4983
refl 4976
law 4985
subst 4979 4975 4932 4984 4986
spec 4189 1 4190
spec 4318 4968 4988
subst 4974 4976 4933 4987 4989
+ 4584 4890
+ 106 4991
+ 4892 4896
+ 121 4993
= 4994 122
= 4993 1
+ 64 3760
+ 1 4997
+ 3760 4998
+ 230 438
+ 5 5000
+ 438 5001
= 5002 1
+ 3760 4997
+ 1 5004
+ 438 5000
+ 5 5006
= 5007 8
+ 438 4077
+ 230 1454
= 5009 5010
all 2577
spec 34 3760 313
spec 5012 64 5013
spec 5011 3760 5014
refl 5005
law 5016
subst 5008 5004 4968 5015 5017
+ 438 8
+ 5 1454
= 5019 5020
spec 5012 1 5013
spec 5021 4997 5022
subst 5003 5005 4969 5018 5023
+ 3760 4890
+ 3760 5025
+ 438 4896
+ 438 5027
= 5028 1454
= 5027 1
+ 3760 64
+ 1 5031
+ 438 230
+ 5 5033
= 5034 8
= 1454 1444
spec 15 3760 313
spec 5036 64 5037
refl 5032
law 5039
subst 5035 5031 4997 5038 5040
spec 5021 64 5022
subst 5030 5032 4998 5041 5042
refl 5026
law 5044
subst 5029 5025 4998 5043 5045
+ 4892 1
+ 438 1454
= 5047 5048
+ 1456 1
= 5050 2575
all 5051
spec 23 3760 313
spec 5052 3760 5053
spec 5049 4890 5054
subst 4996 5026 4999 5046 5055
subst 4996 4999 4969 5024 5056
refl 4992
law 5058
subst 4995 4991 4969 5057 5059
+ 4893 1
+ 121 5047
= 5061 5062
spec 4637 4584 4638
spec 5063 4890 5064
subst 4967 4992 4970 5060 5065
subst 4967 4970 4933 4990 5066
refl 4963
law 5068
subst 4966 4962 4933 5067 5069
+ 4894 1
+ 245 5061
= 5071 5072
spec 4651 4585 4652
spec 5073 4890 5074
subst 4931 4963 4934 5070 5075
subst 4931 4934 4900 4961 5076
refl 4927
law 5078
subst 4930 4926 4900 5077 5079
+ 4895 1
+ 432 5071
= 5081 5082
spec 4665 4586 4666
spec 5083 4890 5084
subst 4898 4927 4901 5080 5085
subst 4898 4901 4589 4925 5086
+ 4587 4551
+ 4895 4556
= 5089 5081
= 4556 1
* 1 1388
* 5 4828
= 5093 1
+ 52 64
+ 1244 230
+ 1 230
= 5096 5097
refl 5095
law 5099
subst 5098 52 1 1363 5100
spec 4809 5 4810
subst 5094 5095 4890 5101 5102
= 4556 59
refl 4551
law 5105
subst 5104 6 1388 4873 5106
subst 5091 5092 4890 5103 5107
refl 5088
law 5109
subst 5090 4551 4890 5108 5110
+ 1 4556
= 4582 5112
* 107 121
+ 4295 5114
= 4581 1
+ 3736 3760
+ 4302 5117
+ 4601 1602
= 5119 1
+ 3736 4585
+ 226 5121
+ 245 4623
+ 432 4080
= 5123 5124
spec 4950 3736 4951
spec 5125 4585 5126
+ 4301 5117
+ 226 5128
+ 4600 1602
+ 245 5130
= 5131 4080
= 5130 1
+ 3736 4584
+ 106 5134
+ 121 4623
+ 432 122
= 5136 5137
spec 4189 3736 4190
spec 5138 4584 5139
+ 3760 5117
+ 106 5141
+ 438 1602
+ 121 5143
= 5144 122
+ 438 4623
+ 432 1454
= 5146 5147
spec 5012 3736 5013
spec 5148 3760 5149
refl 5142
law 5151
subst 5145 5141 5134 5150 5152
spec 4633 5117 4639
subst 5133 5142 5135 5153 5154
subst 5133 5135 5121 5140 5155
refl 5129
law 5157
subst 5132 5128 5121 5156 5158
spec 4646 5117 4653
subst 5120 5129 5122 5159 5160
subst 5120 5122 4587 5127 5161
+ 4302 5114
+ 4601 4580
= 5164 4644
= 4580 1
* 2767 121
spec 4819 121 4820
= 4580 3860
refl 5114
law 5170
subst 5169 107 2767 4179 5171
subst 5166 5167 5117 5168 5172
refl 5163
law 5174
subst 5165 5114 5117 5173 5175
+ 1 4580
= 4581 5177
= 4566 1
= 4566 1187
refl 4295
law 5181
subst 5180 4050 4109 4875 5182
subst 5179 4358 4302 4779 5183
refl 5115
law 5185
subst 5178 4295 4302 5184 5186
subst 5116 5163 5118 5176 5187
subst 5116 5118 4587 5162 5188
+ 5115 4551
refl 5190
law 5191
subst 5113 5115 4587 5189 5192
subst 4583 5088 4891 5111 5193
subst 4583 4891 4589 5087 5194
subst 4583 4589 4591 4889 5195
subst 4571 107 17 4579 5196
subst 4559 4050 286 4565 5197
mp 4553 4554 5198
intro 5199
mp 4550 313 5200
intro 5201
gen 5202
mp 110 313 5203
intro 5204
dne 5205
intro 5206
mp 3956 5207 4526
mp 4546 313 5208
intro 5209
gen 5210
mp 243 313 5211
intro 5212
dne 5213
intro 5214
intro 5215
gen 5216
gen 5217
gen 5218
gen 5219
mp 260 4541 5220
intro 5221
imp 126 83
= 107 121
imp 5224 83
all 5225
imp 5226 83
imp 3929 83
+ 227 226
+ 230 229
= 5229 5230
spec 180 1 313
mp 174 5232 313
+ 121 175
= 5234 286
* 106 175
+ 5236 4425
+ 202 4425
= 5237 5238
= 5236 202
* 121 175
= 5241 5236
imp 5242 3850
* 286 175
= 5244 203
= 286 5
imp 5245 5246
all 5247
spec 211 106 313
spec 5248 17 5249
spec 5243 1 5250
= 3971 214
= 3970 213
imp 5252 5253
* 286 150
+ 5255 1
= 5256 8
= 5255 5
imp 5257 5258
all 5259
spec 40 5236 313
spec 5260 202 5261
spec 5254 4425 5262
mp 5239 5263 313
mp 5240 5251 5264
intro 5265
+ 436 438
+ 3970 5267
= 5268 1
* 106 5234
+ 245 5270
+ 286 6
* 121 5272
+ 436 5273
= 5274 1
* 17 5234
+ 3760 5276
* 106 5272
+ 438 5278
= 5279 1
+ 17 4425
+ 227 5281
+ 213 5267
= 1 5283
= 5283 1
+ 4422 4425
spec 4436 4425 4437
+ 1 5267
= 5283 5288
refl 5238
law 5290
subst 5289 202 4422 4475 5291
subst 5285 5286 5282 5287 5292
subst 5284 5238 5282 5293 5291
+ 227 4069
+ 3760 5295
+ 106 436
+ 226 5297
+ 438 5298
= 5299 1
+ 3760 4069
+ 227 5301
+ 438 5297
+ 226 5303
= 5304 4309
= 5303 1
+ 17 3962
+ 106 4030
= 5308 107
spec 5036 245 5037
refl 5307
law 5311
subst 5309 3962 4425 5310 5312
+ 438 107
+ 106 1454
= 5314 5315
spec 5012 17 5013
spec 5316 245 5317
subst 5306 5307 5281 5313 5318
refl 5302
law 5320
subst 5305 5301 5281 5319 5321
+ 438 4309
+ 226 1454
= 5323 5324
spec 5012 227 5013
spec 5325 4069 5326
subst 5300 5302 5282 5322 5327
= 5279 1454
= 5278 1
+ 51 4176
* 17 5331
+ 5 286
+ 51 5333
* 106 5334
= 5335 1
+ 227 245
+ 17 5337
spec 4364 245 4365
* 17 4176
+ 4125 5340
* 106 5333
+ 4369 5342
= 5343 1
+ 17 5340
+ 106 5342
= 5346 107
= 5342 1
+ 70 245
+ 129 436
+ 1 436
= 5350 5351
refl 5349
law 5353
subst 5352 70 227 4382 5354
spec 4145 121 4392
subst 5348 5349 5337 5355 5356
refl 5345
law 5358
subst 5347 5340 5337 5357 5359
+ 1 5342
= 5343 5361
refl 5341
law 5363
subst 5362 4125 17 4400 5364
subst 5344 5345 5338 5360 5365
spec 4407 4176 4408
subst 5336 5341 5338 5366 5367
subst 5336 5338 5295 5339 5368
= 5278 1186
= 5272 1
+ 286 1388
= 5372 1
+ 51 4634
= 5374 505
spec 4835 1 4836
refl 4184
law 5377
subst 5375 122 4176 5376 5378
spec 4843 1 4850
subst 5373 4184 5331 5379 5380
= 5272 3983
refl 5234
law 5383
subst 5382 175 505 4218 5384
subst 5371 4183 5331 5381 5385
refl 5276
law 5387
subst 5370 5234 5331 5386 5388
subst 5330 5332 5295 5369 5389
refl 5277
law 5391
subst 5329 5276 5295 5390 5392
subst 5280 5296 5282 5328 5393
subst 5280 5282 5238 5294 5394
+ 436 1187
+ 438 1186
= 5396 5397
= 1 5272
subst 5399 5234 286 313 5384
subst 5398 286 5234 5400 313
subst 5275 5277 5238 5395 5401
+ 245 4301
+ 229 5403
= 1 5274
+ 229 4301
+ 245 5406
+ 248 1
+ 436 5408
+ 248 4947
= 5409 5410
all 579
spec 34 245 313
spec 5412 229 5413
spec 5411 4301 5414
= 5274 4947
= 5273 1
* 106 5331
* 121 5334
= 5419 1
+ 229 3760
+ 106 5421
+ 121 5408
+ 248 122
= 5423 5424
spec 4189 229 4190
spec 5425 3760 5426
* 106 4176
+ 4369 5428
* 121 5333
+ 4737 5430
= 5431 1
+ 106 5428
+ 121 5430
= 5434 122
= 5430 1
+ 1186 3760
+ 4387 438
= 5438 1444
spec 4746 1 4747
refl 5437
law 5441
subst 5439 1186 229 5440 5442
spec 4758 1 4759
spec 4389 121 5444
subst 5436 5437 5421 5443 5445
refl 5433
law 5447
subst 5435 5428 5421 5446 5448
+ 1 5430
= 5431 5450
refl 5429
law 5452
subst 5451 4369 106 4768 5453
subst 5432 5433 5422 5449 5454
spec 4775 4176 4776
subst 5420 5429 5422 5455 5456
subst 5420 5422 5406 5427 5457
= 5273 1187
refl 5270
law 5460
subst 5459 5234 5331 5386 5461
subst 5417 5418 5406 5458 5462
refl 5271
law 5464
subst 5416 5270 5406 5463 5465
subst 5275 5407 5404 5415 5466
subst 5405 5271 5404 5467 5465
+ 229 106
+ 5469 4425
+ 248 121
+ 5471 5267
= 5472 1
+ 229 4429
+ 121 5267
+ 248 5475
= 5476 5408
+ 121 4947
+ 436 122
= 5478 5479
spec 4189 245 4190
spec 5480 3760 5481
refl 5474
law 5483
subst 5477 4429 5403 5482 5484
+ 5471 1
= 5486 5424
+ 434 5
+ 5488 1
+ 434 8
= 5489 5490
all 5491
spec 23 229 313
spec 5492 106 5493
spec 5487 4425 5494
subst 5473 5474 5404 5485 5495
= 5268 5288
= 3970 1
* 121 1388
= 5499 1
+ 106 229
spec 4177 229 4178
+ 4737 4387
= 5503 1
+ 106 1186
+ 121 4387
= 5506 122
refl 5505
law 5508
subst 5507 1186 229 5440 5509
+ 1 4387
= 5503 5511
refl 4406
law 5513
subst 5512 4369 106 4768 5514
subst 5504 5505 5501 5510 5515
spec 4775 1 4776
subst 5500 4406 5501 5516 5517
subst 5500 5501 5469 5502 5518
= 3970 1187
refl 5236
law 5521
subst 5520 175 505 4218 5522
subst 5498 4405 5469 5519 5523
refl 5237
law 5525
subst 5497 5236 5469 5524 5526
subst 5269 5470 5404 5496 5527
subst 5269 5404 5271 5468 5528
subst 5269 5271 5238 5402 5529
mp 5239 5266 5530
intro 5531
= 3983 288
= 1 6
subst 3740 5 175 313 3742
refl 175
law 5536
subst 5534 175 5 5535 5537
subst 5533 5 175 5538 313
mp 5235 5532 5539
mp 224 313 5540
intro 5541
gen 5542
mp 178 5233 5543
intro 5544
dne 5545
intro 5546
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 5552
subst 5551 1 0 313 5553
= 1 4505
refl 4503
law 5556
subst 5555 4503 106 4509 5557
subst 5550 0 1 5554 5558
subst 5549 107 121 313 5559
mp 5548 313 5560
intro 5561
mp 174 5547 5562
mp 37 313 5563
intro 5564
gen 5565
mp 5226 313 5566
intro 5567
dne 5568
intro 5569
+ 226 245
= 5571 1
+ 249 248
= 1 5573
+ 249 1
+ 1 249
= 5575 5576
spec 15 230 313
spec 5577 229 5578
refl 5230
law 5580
subst 5574 5230 231 5579 5581
subst 3730 231 5230 5582 313
= 1 246
= 4080 4135
spec 15 226 313
spec 5585 227 5586
refl 228
law 5588
subst 5584 228 5229 5587 5589
subst 5572 228 5230 5583 5590
mp 5231 5570 5591
intro 5592
subst 4572 17 106 313 4578
mp 224 313 5594
intro 5595
mp 5228 5593 5596
intro 5597
= 3983 5
imp 5599 83
all 5600
imp 5601 83
imp 5602 83
= 8 286
imp 5604 83
all 5605
imp 5606 83
imp 5603 5607
spec 188 106 313
spec 5608 17 5609
mp 5223 5610 313
mp 5227 5598 5611
mp 98 313 5612
intro 5613
+ 286 175
= 5615 121
+ 436 434
+ 202 5617
+ 5236 5617
= 5618 5619
= 202 5236
= 5236 5241
imp 5622 5548
= 5241 203
= 121 5
imp 5624 5625
all 5626
spec 211 17 313
spec 5627 106 5628
spec 5623 1 5629
= 214 3971
= 213 3970
imp 5631 5632
= 4004 8
= 3995 5
imp 5634 5635
all 5636
spec 40 202 313
spec 5637 5236 5638
spec 5633 5617 5639
mp 5620 5640 313
mp 5621 5630 5641
subst 4572 17 106 5642 4578
intro 5643
+ 439 437
+ 213 5645
= 5646 1
* 17 5615
+ 436 5648
+ 288 6
* 106 5650
+ 439 5651
= 5652 1
* 106 5615
+ 434 5654
* 121 5650
+ 437 5656
= 5657 1
+ 434 5297
+ 229 5659
+ 3970 5645
= 1 5661
= 5661 1
+ 5469 1148
+ 5471 1151
= 5665 1
+ 106 1148
+ 229 5667
+ 121 1151
+ 248 5669
= 5670 5408
+ 121 532
+ 437 122
= 5672 5673
spec 4189 434 4190
spec 5674 436 5675
refl 5668
law 5677
subst 5671 5667 5659 5676 5678
spec 5487 1148 5494
subst 5666 5668 5660 5679 5680
+ 5469 5617
+ 5471 5645
= 5683 5486
+ 1 439
= 536 5685
spec 15 436 313
spec 5686 434 5687
refl 5682
law 5689
subst 5684 5617 1148 5688 5690
+ 1 5645
= 5661 5692
refl 5619
law 5694
subst 5693 5236 5469 5524 5695
subst 5663 5682 5664 5691 5696
subst 5663 5664 5660 5681 5697
subst 5662 5619 5660 5698 5695
+ 229 5297
+ 434 5700
+ 437 5408
+ 248 532
= 5702 5703
spec 987 229 988
spec 5704 5297 5705
= 5657 532
= 5656 1
+ 51 4834
* 106 5709
+ 5 288
+ 51 5711
* 121 5712
= 5713 1
+ 229 436
+ 106 5715
spec 5425 436 5426
* 106 4834
+ 4369 5718
* 121 5711
+ 4737 5720
= 5721 1
+ 106 5718
+ 121 5720
= 5724 122
= 5720 1
+ 1186 436
+ 4387 439
= 5728 5685
refl 5727
law 5730
subst 5729 1186 229 5440 5731
spec 4389 286 5444
subst 5726 5727 5715 5732 5733
refl 5723
law 5735
subst 5725 5718 5715 5734 5736
+ 1 5720
= 5721 5738
refl 5719
law 5740
subst 5739 4369 106 4768 5741
subst 5722 5723 5716 5737 5742
spec 4775 4834 4776
subst 5714 5719 5716 5743 5744
subst 5714 5716 5700 5717 5745
= 5656 1187
= 5650 1
+ 288 1388
= 5749 1
+ 288 5
+ 51 5751
= 5752 505
+ 1 288
= 4845 5754
spec 15 286 313
spec 5755 1 5756
refl 4842
law 5758
subst 5753 3983 4834 5757 5759
+ 288 505
+ 51 4845
= 5761 5762
+ 294 8
+ 294 1
+ 5 5765
= 5764 5766
all 5767
spec 34 286 313
spec 5768 51 5769
spec 5763 1 5770
subst 5750 4842 5709 5760 5771
= 5650 4845
refl 5615
law 5774
subst 5773 175 505 4218 5775
subst 5748 4841 5709 5772 5776
refl 5654
law 5778
subst 5747 5615 5709 5777 5779
subst 5708 5710 5700 5746 5780
refl 5655
law 5782
subst 5707 5654 5700 5781 5783
subst 5658 5701 5660 5706 5784
subst 5658 5660 5619 5699 5785
+ 439 1186
+ 437 1187
= 5787 5788
= 1 5650
subst 5790 5615 121 313 5775
subst 5789 121 5615 5791 313
subst 5653 5655 5619 5786 5792
+ 17 1148
+ 227 5794
= 1 5652
+ 17 434
+ 227 5797
+ 436 5798
+ 106 437
+ 226 5800
+ 439 5801
= 5802 1
+ 436 5797
+ 227 5804
+ 439 5800
+ 226 5806
= 5807 4309
= 5806 1
+ 17 5617
+ 106 5645
= 5811 107
refl 5810
law 5813
subst 5812 5617 1148 5688 5814
+ 439 107
+ 106 536
= 5816 5817
spec 543 17 544
spec 5818 434 5819
subst 5809 5810 5794 5815 5820
refl 5805
law 5822
subst 5808 5804 5794 5821 5823
+ 439 4309
+ 226 536
= 5825 5826
spec 543 227 544
spec 5827 5797 5828
subst 5803 5805 5795 5824 5829
= 5652 536
= 5651 1
* 17 5709
* 106 5712
= 5834 1
+ 227 434
+ 17 5836
spec 4364 434 4365
* 17 4834
+ 4125 5839
* 106 5711
+ 4369 5841
= 5842 1
+ 17 5839
+ 106 5841
= 5845 107
= 5841 1
+ 70 434
+ 129 437
= 5849 1846
refl 5848
law 5851
subst 5850 70 227 4382 5852
spec 4145 286 4392
subst 5847 5848 5836 5853 5854
refl 5844
law 5856
subst 5846 5839 5836 5855 5857
+ 1 5841
= 5842 5859
refl 5840
law 5861
subst 5860 4125 17 4400 5862
subst 5843 5844 5837 5858 5863
spec 4407 4834 4408
subst 5835 5840 5837 5864 5865
subst 5835 5837 5798 5838 5866
= 5651 1186
refl 5648
law 5869
subst 5868 5615 5709 5777 5870
subst 5832 5833 5798 5867 5871
refl 5649
law 5873
subst 5831 5648 5798 5872 5874
subst 5653 5799 5795 5830 5875
subst 5796 5649 5795 5876 5874
+ 4422 1148
spec 4436 1148 4437
+ 4422 5617
+ 4424 5645
= 5881 4435
refl 5880
law 5883
subst 5882 5617 1148 5688 5884
= 5646 5692
refl 5618
law 5887
subst 5886 202 4422 4475 5888
subst 5647 5880 5878 5885 5889
subst 5647 5878 5795 5879 5890
subst 5647 5795 5649 5877 5891
subst 5647 5649 5619 5793 5892
mp 5620 5644 5893
intro 5894
= 4845 286
subst 5896 5 175 5538 313
mp 5616 5895 5897
mp 224 313 5898
intro 5899
gen 5900
mp 178 5233 5901
intro 5902
dne 5903
intro 5904
= 286 1
= 286 3983
+ 286 0
= 1 5908
add0 121
law 5910
refl 4505
law 5912
subst 5909 4505 121 5911 5913
subst 5907 0 1 5554 5914
subst 5906 122 106 313 5915
mp 3850 313 5916
intro 5917
mp 174 5905 5918
mp 37 313 5919
intro 5920
gen 5921
mp 125 313 5922
intro 5923
dne 5924
mp 98 313 5925
intro 5926
mp 5223 5614 5927
intro 5928
dne 5929
intro 5930
intro 5931
gen 5932
gen 5933
gen 5934
gen 5935
mp 238 5222 5936
intro 5937
imp 111 83
imp 3934 3916
spec 104 17 313
spec 5940 5 5941
imp 5240 224
spec 5627 5 5628
spec 5943 1 5944
+ 215 1
= 5946 213
imp 5947 83
all 5948
imp 5949 83
= 4004 5
imp 5951 83
all 5952
imp 5953 83
= 8 3995
imp 5955 83
all 5956
imp 5957 83
imp 5958 4447
imp 5954 5959
spec 196 202 313
spec 5960 203 5961
mp 219 5962 313
= 7 6
imp 5964 83
all 5965
imp 5966 83
= 25 106
imp 5968 83
all 5969
imp 5970 83
+ 3998 1
= 5972 4387
imp 5973 83
all 5974
imp 5975 83
imp 168 5976
imp 5227 5977
= 122 286
imp 5979 83
all 5980
imp 5981 83
= 128 347
imp 5983 83
all 5984
imp 5985 83
imp 102 5986
imp 5982 5987
all 5988
= 3983 106
imp 5990 83
all 5991
imp 5992 83
+ 341 1
= 5994 129
imp 5995 83
all 5996
imp 5997 83
imp 102 5998
imp 5993 5999
all 6000
all 6001
spec 138 5 313
spec 6002 17 6003
spec 5989 175 6004
spec 5978 175 6005
imp 3916 83
= 8 121
imp 6008 83
all 6009
imp 6010 83
imp 6007 6011
spec 188 17 313
spec 6012 5 6013
mp 5939 6014 313
mp 5971 6006 6015
spec 86 175 313
mp 5967 6016 6017
mp 5950 5963 6018
mp 204 5945 6019
mp 37 5942 6020
mp 111 313 6021
intro 6022
mp 111 313 313
intro 6024
mp 5939 6023 6025
intro 6026
dne 6027
intro 6028
gen 6029
gen 6030
gen 6031
mp 223 5938 6032
intro 6033
= 203 202
imp 5621 3929
imp 5227 6036
= 5236 203
= 106 5
imp 6038 6039
imp 3912 6040
all 6041
spec 208 5 313
spec 6042 17 6043
spec 6037 1 6044
mp 5971 6045 6015
= 1 213
subst 6047 202 203 313 4473
mp 6035 6046 6048
subst 3740 5 17 6049 3742
mp 37 313 6050
intro 6051
imp 126 5943
imp 3987 5626
all 6054
spec 208 17 313
spec 6055 5 6056
spec 6053 1 6057
mp 111 6058 313
mp 204 6059 313
mp 37 313 6060
intro 6061
mp 5939 6052 6062
intro 6063
dne 6064
intro 6065
gen 6066
gen 6067
gen 6068
mp 212 6034 6069
intro 6070
= 4551 0
subst 5549 107 17 313 5559
intro 6073
+ 64 1
= 6075 0
= 4077 0
imp 6077 173
spec 200 64 313
spec 6078 1 6079
+ 230 5
= 6081 1
= 1 4556
mulS 1 5
law 6084
subst 6083 4551 6075 6085 5106
subst 6082 4551 0 313 6086
mp 6076 6080 6087
mp 173 6074 6088
intro 6089
+ 213 4551
+ 213 0
= 6091 6092
= 5112 4202
= 4556 0
imp 6094 6095
* 17 239
+ 1 6097
= 6098 13
= 6097 5
imp 6099 6100
all 6101
spec 46 4551 313
spec 6102 0 6103
spec 6096 213 6104
+ 3995 4556
= 6106 1
* 107 6
* 1190 150
= 6109 1
= 3998 1
+ 3995 0
= 1 6112
add0 213
law 6114
refl 6092
law 6116
subst 6113 6092 213 6115 6117
= 1 3995
refl 213
law 6120
subst 6119 213 215 313 6121
subst 6111 213 6092 6118 6122
* 1 150
= 6109 6124
refl 6108
law 6126
subst 6125 107 17 313 6127
subst 6110 215 6092 6123 6128
+ 64 4424
+ 1 6130
= 1 6109
* 2767 1388
* 306 4828
= 6134 1
+ 4890 4424
+ 4896 1
+ 5 4077
= 6137 6138
spec 22 64 2236
spec 6139 4424 6140
+ 5092 4448
* 121 4828
+ 5093 6143
= 6144 1
+ 4890 4448
+ 4896 6143
= 6147 6137
= 6143 1
+ 106 226
spec 4177 226 4178
+ 4737 127
= 6152 1
+ 121 127
= 6154 122
refl 4457
law 6156
subst 6155 129 226 4748 6157
+ 1 127
= 6152 6159
refl 4454
law 6161
subst 6160 4369 106 4768 6162
subst 6153 4457 6150 6158 6163
spec 4775 5 4776
subst 6149 4454 6150 6164 6165
subst 6149 6150 4424 6151 6166
refl 6146
law 6168
subst 6148 4448 4424 6167 6169
+ 1 6143
= 6144 6171
refl 6142
law 6173
subst 6172 5092 4890 5103 6174
subst 6145 6146 6136 6170 6175
spec 4819 1388 4820
subst 6135 6142 6136 6176 6177
subst 6135 6136 6131 6141 6178
* 2767 6
* 306 150
= 6181 4817
refl 6180
law 6183
subst 6182 6 1388 4873 6184
subst 6125 107 2767 4179 6127
subst 6110 6180 6133 6185 6186
subst 6110 6133 6131 6179 6187
subst 6132 6108 6131 6188 6127
+ 4424 4890
+ 245 121
+ 6191 4896
= 6192 1
+ 64 106
+ 1 6194
+ 226 6195
+ 230 121
+ 5 6197
+ 245 6198
= 6199 1
+ 226 6194
+ 1 6201
+ 245 6197
+ 5 6203
= 6204 8
spec 4946 106 4952
refl 6202
law 6207
subst 6205 6201 6130 6206 6208
spec 4958 6194 4959
subst 6200 6202 6131 6209 6210
+ 106 4890
+ 226 6212
+ 121 4896
+ 245 6214
= 6215 4080
= 6214 1
+ 106 64
+ 1 6218
+ 121 230
+ 5 6220
= 6221 8
spec 4177 64 4178
refl 6219
law 6224
subst 6222 6218 6194 6223 6225
spec 4318 64 4988
subst 6217 6219 6195 6226 6227
refl 6213
law 6229
subst 6216 6212 6195 6228 6230
+ 6191 1
= 6232 4733
spec 4651 106 4652
spec 6233 4890 6234
subst 6193 6213 6196 6231 6235
subst 6193 6196 6131 6211 6236
+ 4424 4551
+ 6191 4556
= 6239 6232
refl 6238
law 6241
subst 6240 4551 4890 5108 6242
= 6106 5112
= 3995 1
= 3995 1187
subst 6246 6 1388 4873 6121
subst 6245 4448 4424 6167 6247
refl 6091
law 6249
subst 6244 213 4424 6248 6250
subst 6107 6238 6190 6243 6251
subst 6107 6190 6131 6237 6252
subst 6107 6131 6108 6189 6253
subst 6107 6108 6092 6129 6254
mp 6093 6105 6255
mp 6072 6090 6256
mp 224 313 6257
intro 6258
gen 6259
mp 110 313 6260
intro 6261
dne 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 209 6071 6268
intro 6269
+ 5 175
= 6271 0
= 175 0
imp 6272 6273
imp 199 6274
all 6275
= 4202 0
= 0 0
imp 6277 6278
ind 199
refl 0
law 6281
intro 6282
mp 6279 6280 6283
= 9 0
nz 8
law 6286
s 18
= 6288 1
+ 17 6
= 1 6290
addS 5 1
law 6292
refl 6271
law 6294
subst 6291 6271 9 6293 6295
subst 6289 6271 0 313 6296
mp 6285 6287 6297
intro 6298
dne 6299
intro 6300
intro 6301
gen 6302
mp 6276 6284 6303
gen 6304
mp 201 6270 6305
intro 6306
= 151 17
imp 6308 83
all 6309
imp 6310 83
spec 163 5 313
= 240 17
imp 6313 83
all 6314
imp 6315 83
imp 102 3717
imp 6316 6317
= 3753 17
imp 6319 83
all 6320
imp 6321 83
imp 102 3933
imp 6322 6323
all 6324
spec 119 6 313
spec 6325 1 6326
spec 6318 5 6327
mp 169 3722 313
mp 168 6328 6329
mp 186 6330 313
mp 6311 6312 6331
intro 6332
dne 6333
intro 6334
intro 6335
gen 6336
gen 6337
mp 197 6307 6338
intro 6339
= 3753 106
imp 6341 83
all 6342
imp 6343 83
spec 6342 1 313
+ 121 17
= 1 6346
refl 140
law 6348
subst 6347 140 17 313 6349
subst 4572 17 140 6350 4578
= 4483 122
subst 4051 3955 4107 4220 4053
subst 4485 4107 3955 6353 4523
subst 6352 175 5 5535 6354
subst 4485 140 17 6351 6355
mp 6313 6345 6356
intro 6357
mp 6344 313 6358
intro 6359
gen 6360
mp 178 5233 6361
intro 6362
dne 6363
mp 6316 313 6364
intro 6365
= 106 107
= 1 4503
add0 17
law 6369
refl 4859
law 6371
subst 6368 4859 17 6370 6372
subst 6367 0 1 5554 6373
subst 3934 25 5 313 6374
mp 37 313 6375
intro 6376
dne 6377
mp 6316 313 6378
intro 6379
mp 174 6366 6380
intro 6381
dne 6382
mp 6316 313 6383
intro 6384
gen 6385
mp 101 313 6386
intro 6387
dne 6388
intro 6389
intro 6390
gen 6391
gen 6392
mp 193 6340 6393
intro 6394
imp 168 83
= 8 150
imp 6397 83
all 6398
imp 6399 83
imp 6396 6400
all 6401
imp 188 6402
all 6403
imp 91 83
imp 198 83
all 6406
imp 6407 83
imp 6405 6408
all 6409
ind 188
spec 91 1 313
mp 91 313 6412
intro 6413
dne 6414
intro 6415
gen 6416
mp 6410 6411 6417
= 25 239
imp 6419 83
all 6420
imp 6421 83
= 8 3752
imp 6423 83
all 6424
imp 6425 83
= 8 106
imp 6427 83
all 6428
imp 6429 83
spec 157 1 313
spec 156 17 6431
imp 115 83
spec 6012 1 313
= 3753 6
imp 6435 83
all 6436
imp 6437 83
imp 3916 6438
spec 157 17 313
spec 6439 1 6440
mp 115 6441 313
subst 3933 175 5 5535 6442
mp 6316 313 6443
intro 6444
mp 6433 6434 6445
mp 6430 6432 6446
subst 6426 175 5 5535 6447
mp 6422 313 6448
intro 6449
gen 6450
mp 178 5233 6451
intro 6452
dne 6453
mp 6400 313 6454
intro 6455
= 8 239
imp 6457 83
all 6458
imp 6459 83
spec 91 6 313
subst 6460 0 1 5554 6461
mp 6400 313 6462
intro 6463
mp 174 6456 6464
intro 6465
dne 6466
intro 6467
gen 6468
intro 6469
gen 6470
mp 6404 6418 6471
mp 189 6395 6472
intro 6473
imp 6273 83
= 6 175
imp 6476 83
all 6477
imp 6478 83
imp 6475 6479
imp 180 6480
all 6481
imp 6278 83
= 0 175
imp 6484 83
all 6485
imp 6486 83
imp 6483 6487
ind 180
mp 6278 313 6282
intro 6490
dne 6491
intro 6492
mp 6488 6489 6493
= 175 175
spec 6477 1 313
mp 6495 6496 5537
intro 6497
intro 6498
intro 6499
gen 6500
mp 6482 6494 6501
mp 181 6474 6502
intro 6503
mp 168 6328 313
spec 104 1 313
spec 103 5 6506
mp 5551 6507 3743
mp 186 6505 6508
mp 6311 6312 6509
intro 6510
intro 6511
gen 6512
gen 6513
mp 172 6504 6514
intro 6515
nz 1
law 6517
= 6271 4204
+ 1 6
= 6520 4202
= 6 0
imp 6521 6522
+ 1 150
= 6524 13
= 150 5
imp 6525 6526
all 6527
spec 46 175 313
spec 6528 0 6529
spec 6523 5 6530
= 6290 1
+ 150 5
= 6533 1
= 1 4859
refl 4204
law 6536
subst 6535 4204 5 4863 6537
subst 6534 5 4204 6538 313
+ 51 13
= 1 6533
+ 4828 5
= 6542 1
+ 51 18
= 6544 505
spec 4254 1 4255
refl 1512
law 6547
subst 6545 8 13 6546 6548
+ 4828 1
+ 51 25
= 6550 6551
spec 1514 5 1515
spec 6552 1 6553
subst 6543 1512 6540 6549 6554
= 6533 13
refl 7
law 6557
subst 6556 6 1388 4873 6558
subst 6534 1511 6540 6555 6559
subst 6541 7 6540 6560 6558
+ 5 505
+ 17 1388
= 6563 1
+ 17 505
= 6565 6551
spec 4119 51 4120
spec 6566 1 6567
subst 6564 1512 6540 6549 6568
= 6290 25
subst 6570 175 505 4218 6295
subst 6532 6562 6540 6569 6571
subst 6532 6540 7 6561 6572
subst 6532 7 4204 6539 6573
mp 6519 6531 6574
mp 6273 6518 6575
mp 83 313 6576
intro 6577
gen 6578
mp 161 313 6579
intro 6580
dne 6581
intro 6582
gen 6583
mp 164 6516 6584
intro 6585
= 240 150
imp 6587 83
all 6588
imp 6589 83
spec 6588 1 313
+ 239 5
= 6592 175
= 1 140
refl 25
law 6595
subst 6594 25 5 313 6596
subst 3740 5 25 6597 3742
= 6592 1
+ 51 42
s 25
s 140
= 1 6602
= 6602 1
+ 42 51
+ 5 106
+ 6606 51
= 6607 1
+ 1 4828
= 6562 1512
spec 34 1 313
spec 33 51 6611
spec 6610 17 6612
+ 1 4856
+ 5 4498
= 6615 8
spec 4451 51 4452
refl 6614
law 6618
subst 6616 4856 4828 6617 6619
+ 6606 1
= 6621 4117
spec 22 17 2236
spec 6622 51 6623
subst 6608 6614 6609 6620 6624
subst 6608 6609 6600 6613 6625
s 42
= 1 6607
+ 42 0
s 6629
+ 6606 0
s 6631
= 6632 175
add0 42
law 6634
refl 6630
law 6636
subst 6633 6629 42 6635 6637
addS 42 0
law 6639
subst 6608 6630 6627 6638 6640
refl 6605
law 6642
subst 6628 6605 6627 6641 6643
= 6602 175
spec 4451 1 4452
refl 6601
law 6647
subst 6645 25 42 6646 6648
subst 6604 6627 6605 6644 6649
subst 6604 6605 6600 6626 6650
subst 6603 6601 6600 6651 6648
+ 4486 5
= 6653 1
+ 51 140
= 6655 505
refl 6551
law 6657
subst 6656 25 42 6646 6658
= 4487 4173
spec 1514 17 1515
spec 6660 1 6661
subst 6654 6551 6600 6659 6662
= 6592 13
= 239 1
= 1 4498
= 4498 1
= 4504 175
refl 4860
law 6669
subst 6668 4859 17 6370 6670
addS 17 0
law 6672
subst 6667 4860 150 6671 6673
refl 4856
law 6675
subst 6666 4856 150 6674 6676
subst 6665 4856 4828 6617 6677
refl 151
law 6679
subst 6664 150 4828 6678 6680
subst 6599 6550 6600 6663 6681
subst 6599 6600 6601 6652 6682
subst 6593 25 5 6598 6683
mp 152 6591 6684
intro 6685
mp 6590 313 6686
intro 6687
gen 6688
mp 101 313 6689
intro 6690
dne 6691
intro 6692
gen 6693
gen 6694
mp 158 6586 6695
intro 6696
spec 124 1 313
+ 107 5
= 6699 18
= 4332 107
= 1190 106
imp 6701 6702
+ 4831 1
= 6704 8
= 4831 5
imp 6705 6706
all 6707
spec 40 107 313
spec 6708 17 6709
spec 6703 5 6710
+ 1190 17
= 6712 1
+ 1 6606
+ 6346 5
= 1 6715
= 6715 1
+ 17 121
+ 6718 5
= 6719 1
+ 5 2767
spec 4119 1 4120
spec 32 106 6722
+ 17 1190
= 6724 25
refl 4117
law 6726
subst 6725 107 2767 4179 6727
+ 6718 1
+ 17 122
= 6729 6730
spec 4085 106 4086
spec 6731 1 6732
subst 6720 4117 6721 6728 6733
subst 6720 6721 6714 6723 6734
= 6715 13
spec 4177 5 4178
refl 141
law 6738
subst 6736 140 6606 6737 6739
subst 6717 6621 6714 6735 6740
subst 6716 141 6714 6741 6739
+ 2767 5
+ 306 17
= 6744 1
+ 1 140
+ 5 6346
= 6747 8
refl 6746
law 6749
subst 6748 140 6606 6737 6750
+ 306 1
= 6752 4317
spec 22 106 2236
spec 6753 5 6754
subst 6745 6746 6714 6751 6755
= 6712 42
refl 6699
law 6758
subst 6757 107 2767 4179 6759
subst 6713 6743 6714 6756 6760
subst 6713 6714 141 6742 6761
subst 6713 141 18 313 6762
mp 6700 6711 6763
mp 108 6698 6764
intro 6765
mp 126 313 6766
intro 6767
gen 6768
mp 144 313 6769
intro 6770
dne 6771
intro 6772
gen 6773
gen 6774
gen 6775
mp 149 6697 6776
intro 6777
+ 296 1
= 6779 127
imp 6780 83
all 6781
imp 6782 83
+ 295 1
= 6784 296
imp 6785 83
all 6786
imp 6787 83
+ 226 1187
+ 296 6789
= 6790 127
spec 6786 6789 313
+ 245 64
+ 295 6793
= 6794 229
+ 288 17
= 1 6796
refl 4634
law 6798
subst 6797 4634 121 313 6799
subst 2815 121 4634 6800 2823
* 6796 5
+ 245 6802
+ 295 6803
* 6796 1
= 6804 6805
= 6804 1
+ 226 436
+ 3860 6808
+ 64 6809
* 4634 107
* 6796 1190
= 1 6812
= 6812 1
* 5333 2767
+ 17 288
* 6816 306
= 6817 1
+ 3860 436
+ 4112 6819
+ 230 245
+ 6821 1147
= 6822 1
+ 226 6819
+ 64 6824
+ 245 1147
+ 230 6826
= 6827 4077
+ 433 1
+ 245 6829
+ 433 4080
= 6830 6831
spec 4950 3860 4951
spec 6832 436 6833
refl 6825
law 6835
subst 6828 6824 6809 6834 6836
+ 6821 1
= 6838 4945
spec 4099 226 4100
spec 6839 6819 6840
subst 6823 6825 6810 6837 6841
* 286 2767
+ 4123 6843
* 288 306
+ 4126 6845
= 6846 1
+ 4112 6843
+ 6821 6845
= 6849 6838
= 6845 1
+ 1204 296
+ 342 295
= 6853 1
+ 3860 296
+ 433 295
= 6856 6829
refl 6855
law 6858
subst 6857 296 436 1911 6859
= 6853 1915
spec 1719 1 1720
refl 6852
law 6863
subst 6861 1204 3860 6862 6864
subst 6854 6855 6819 6860 6865
* 288 8
+ 342 1717
= 6867 6868
* 294 8
* 294 5
+ 6871 1727
= 6870 6872
all 6873
spec 74 286 313
spec 6874 1 6875
spec 6869 106 6876
subst 6851 6852 6819 6866 6877
refl 6848
law 6879
subst 6850 6843 6819 6878 6880
+ 1 6845
= 6846 6882
refl 6844
law 6884
subst 6883 4123 4112 4150 6885
subst 6847 6848 6820 6881 6886
* 6816 1
+ 70 1717
= 6888 6889
spec 1210 286 1211
spec 6890 2767 6891
subst 6818 6844 6820 6887 6892
subst 6818 6820 6810 6842 6893
* 5333 107
* 6816 1190
= 6896 6888
refl 6895
law 6898
subst 6897 107 2767 4179 6899
* 1 1190
= 6812 6901
spec 5755 5 5756
refl 6811
law 6904
subst 6902 4634 5333 6903 6905
subst 6814 6895 6815 6900 6906
subst 6814 6815 6810 6894 6907
subst 6813 6811 6810 6908 6905
+ 3860 226
+ 64 6910
+ 436 6911
+ 433 245
+ 230 6913
+ 439 6914
= 6915 1
+ 436 6910
+ 64 6917
+ 439 6913
+ 230 6919
= 6920 4077
= 6919 1
+ 436 226
+ 3860 6923
+ 439 245
+ 433 6925
= 6926 6829
spec 5686 226 5687
refl 6924
law 6929
subst 6927 6923 6808 6928 6930
+ 439 6829
+ 433 536
= 6932 6933
spec 543 3860 544
spec 6934 226 6935
subst 6922 6924 6809 6931 6936
refl 6918
law 6938
subst 6921 6917 6809 6937 6939
+ 439 4077
+ 230 536
= 6941 6942
spec 543 64 544
spec 6943 6910 6944
subst 6916 6918 6810 6940 6945
* 4634 1
+ 226 6947
+ 436 6948
+ 439 6803
= 6950 536
= 6803 1
+ 64 3860
+ 226 6953
+ 230 433
+ 245 6955
= 6956 1
+ 226 3860
+ 64 6958
+ 245 433
+ 230 6960
= 6961 4077
spec 5585 3860 5586
refl 6959
law 6964
subst 6962 6958 6910 6963 6965
spec 4946 3860 4952
subst 6957 6959 6911 6966 6967
= 6803 4080
= 6802 1
* 5333 1
* 6816 5
= 6972 1
+ 59 1204
+ 69 342
= 6975 1
+ 64 1204
+ 230 342
= 6978 4077
refl 6977
law 6980
subst 6979 1204 3860 6862 6981
+ 1 342
= 6975 6983
refl 6974
law 6985
subst 6984 59 64 4139 6986
subst 6976 6977 6953 6982 6987
spec 6890 1 6891
subst 6973 6974 6953 6988 6989
= 6802 64
refl 6947
law 6992
subst 6991 4634 5333 6903 6993
subst 6970 6971 6953 6990 6994
refl 6948
law 6996
subst 6969 6947 6953 6995 6997
subst 6952 6954 6911 6968 6998
refl 6949
law 7000
subst 6951 6948 6911 6999 7001
+ 1 6803
= 6804 7003
+ 296 6948
refl 7005
law 7006
subst 7004 296 436 1911 7007
subst 6807 6949 6912 7002 7008
subst 6807 6912 6810 6946 7009
subst 6807 6810 6811 6909 7010
subst 6806 107 17 4579 7011
subst 6795 4634 121 6801 7012
mp 6791 6792 7013
intro 7014
mp 6788 313 7015
intro 7016
gen 7017
mp 110 313 7018
intro 7019
dne 7020
mp 6783 313 7021
intro 7022
gen 7023
mp 125 313 7024
intro 7025
dne 7026
intro 7027
intro 7028
gen 7029
gen 7030
gen 7031
gen 7032
mp 139 6778 7033
intro 7034
= 4316 17
spec 5991 8 313
+ 286 18
= 7038 1
= 7038 13
= 1 4831
refl 1190
law 7042
subst 7041 1190 106 313 7043
subst 3940 106 1190 7044 3942
+ 1 306
+ 4831 5
= 1 7047
= 7047 1
+ 399 5
= 7050 1
+ 5 4176
spec 32 121 6722
+ 17 4634
= 7054 25
refl 4317
law 7056
subst 7055 122 4176 5376 7057
+ 399 1
+ 17 3983
= 7059 7060
spec 4085 121 4086
spec 7061 1 7062
subst 7051 4317 7052 7058 7063
subst 7051 7052 7046 7053 7064
= 7047 13
refl 4332
law 7067
subst 7066 1190 306 4837 7068
subst 7049 6752 7046 7065 7069
subst 7048 4332 7046 7070 7068
+ 121 13
+ 286 2787
= 7073 1
+ 1 1190
+ 5 4831
= 7076 8
refl 7075
law 7078
subst 7077 1190 306 4837 7079
spec 4848 1 4849
spec 4188 5 7081
subst 7074 7075 7046 7080 7082
= 7038 3983
refl 4316
law 7085
subst 7084 8 13 6546 7086
subst 7039 7072 7046 7083 7087
subst 7039 7046 4332 7071 7088
subst 7040 1190 106 7045 7089
subst 7039 107 17 4579 7090
mp 7036 7037 7091
intro 7092
mp 5993 313 7093
intro 7094
gen 7095
mp 110 313 7096
intro 7097
dne 7098
mp 3912 313 7099
intro 7100
gen 7101
mp 110 313 7102
intro 7103
dne 7104
intro 7105
intro 7106
gen 7107
gen 7108
gen 7109
mp 120 7035 7110
intro 7111
= 4204 1
spec 100 0 313
= 4859 1
subst 7115 5 1 313 4863
mp 7113 7114 7116
intro 7117
intro 7118
gen 7119
gen 7120
mp 105 7112 7121
intro 7122
= 4196 175
spec 94 51 313
subst 5534 175 505 4218 5537
subst 4201 505 175 7126 4198
mp 7124 7125 7127
intro 7128
gen 7129
mp 97 7123 7130
intro 7131
spec 89 1 313
spec 3 1 313
mp 3 7133 7134
intro 7135
gen 7136
mp 92 7132 7137
intro 7138
= 4202 1
spec 84 0 313
mp 7140 7141 4208
intro 7142
gen 7143
mp 87 7139 7144
intro 7145
+ 106 17
* 7147 5
= 7148 1
* 1 18
* 5 7147
= 7151 1
+ 227 64
+ 226 230
= 7154 1
+ 70 64
+ 129 230
+ 129 1
= 7157 7158
spec 66 1 313
spec 65 5 7160
refl 7156
law 7162
subst 7159 64 59 7161 7163
= 7154 5097
spec 65 17 7160
refl 7153
law 7167
subst 7165 227 70 7166 7168
subst 7155 7156 77 7164 7169
* 5 107
+ 226 59
= 7171 7172
spec 73 17 4797
spec 7173 5 7174
subst 7152 7153 77 7170 7175
* 7147 1
* 1 7147
= 7177 7178
spec 66 18 313
spec 7179 1 7180
subst 7149 7150 77 7176 7181
gen 7182
gen 7183
gen 7184
mp 81 7146 7185
intro 7186
* 17 6271
+ 69 202
= 7188 7189
imp 72 7190
all 7191
* 5 4202
* 5 0
+ 59 7194
= 7193 7195
ind 72
* 17 4204
= 7198 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7202 7203
* 17 0
= 1 7205
mul0 5
law 7207
refl 7194
law 7209
subst 7206 7194 0 7208 7210
refl 7201
law 7212
subst 7204 0 7194 7211 7213
= 1 7202
add0 59
law 7216
subst 7215 7201 59 7217 7213
subst 7200 7201 7195 7214 7218
= 7198 70
refl 7193
law 7221
subst 7220 4202 1 4208 7222
subst 7199 59 7195 7219 7223
mp 7196 7197 7224
* 106 6290
= 7226 1
* 17 9
* 106 6288
= 7229 1
+ 68 17
* 106 18
+ 7232 106
= 7233 1
+ 71 17
* 106 17
+ 7236 129
+ 7237 106
= 7238 1
+ 70 17
+ 69 7240
+ 129 106
+ 7236 7242
+ 7236 1
= 7243 7244
mulS 17 1
law 7246
subst 6047 202 7240 7247 4473
refl 7241
law 7249
subst 7245 7240 202 7248 7250
+ 7237 1
+ 7236 7158
= 7252 7253
* 121 106
+ 7255 5
+ 7256 1
+ 7255 8
= 7257 7258
all 7259
spec 23 69 313
spec 7260 70 7261
spec 7254 17 7262
subst 7239 7241 7189 7251 7263
= 7233 2767
refl 7231
law 7266
subst 7265 68 71 313 7267
subst 7234 7235 7189 7264 7268
mulS 17 8
law 7270
subst 7230 7231 7189 7269 7271
= 7226 1186
refl 7188
law 7274
subst 7273 6271 9 6293 7275
subst 7227 7228 7189 7272 7276
intro 7277
gen 7278
mp 7192 7225 7279
gen 7280
gen 7281
mp 75 7187 7282
intro 7283
* 175 5
= 203 7285
imp 65 7286
all 7287
= 1144 48
ind 65
= 7194 1
* 0 5
= 1 7292
spec 49 1 313
refl 48
law 7295
subst 7293 48 0 7294 7296
mul0 1
law 7298
subst 7291 0 48 7297 7299
mp 7289 7290 7300
+ 59 5
+ 69 17
= 7303 1
* 6 17
= 1 7305
spec 62 1 313
spec 61 5 7307
refl 7285
law 7309
subst 7306 7285 4230 7308 7310
= 7303 42
refl 7302
law 7313
subst 7312 59 64 313 7314
subst 7304 4230 7285 7311 7315
mulS 5 1
law 7317
subst 4249 7302 7285 7316 7318
intro 7319
gen 7320
mp 7288 7301 7321
gen 7322
mp 67 7284 7323
intro 7324
* 6 175
+ 203 175
= 7326 7327
imp 61 7328
all 7329
* 175 0
+ 1144 0
= 7331 7332
ind 61
* 6 0
= 7335 1
= 0 1
+ 7194 0
= 1 7338
add0 1144
law 7340
refl 7332
law 7342
subst 7339 7332 1144 7341 7343
= 1 7194
refl 1144
law 7346
subst 7345 1144 0 7299 7347
subst 7337 1144 7332 7344 7348
mul0 175
law 7350
subst 7336 0 7332 7349 7351
mp 7333 7334 7352
* 150 6
= 7354 1
+ 58 6
* 150 5
+ 7357 150
= 7358 1
+ 60 6
+ 69 5
+ 7361 150
= 7362 1
+ 60 5
s 7364
+ 7361 17
s 7366
= 7367 1
+ 7302 1
s 7369
+ 7303 5
s 7371
= 7372 1
+ 7302 175
+ 7303 6
= 7375 6520
= 1 215
subst 7377 203 7302 7318 4277
refl 7374
law 7379
subst 7376 7302 203 7378 7380
= 1 7375
addS 7302 1
law 7383
subst 7382 7374 7370 7384 7380
subst 7373 7374 7327 7381 7385
= 7367 175
+ 7361 1
+ 7203 5
= 7388 7389
+ 7236 5
+ 7391 1
+ 7244 5
= 7392 7393
all 7394
spec 29 59 313
spec 7395 1 7396
spec 7390 5 7397
refl 7365
law 7399
subst 7387 7364 7369 7398 7400
subst 7368 7370 7327 7386 7401
addS 60 5
law 7403
subst 7363 7365 7327 7402 7404
= 7358 6524
refl 7356
law 7407
subst 7406 58 60 313 7408
subst 7359 7360 7327 7405 7409
mulS 6 1
law 7411
subst 7355 7356 7327 7410 7412
intro 7413
gen 7414
mp 7330 7353 7415
gen 7416
mp 63 7325 7417
intro 7418
* 51 175
= 7420 175
imp 56 7421
all 7422
* 51 0
= 7424 0
ind 56
mul0 51
law 7427
mp 7425 7426 7428
* 51 6
= 7430 1
+ 55 51
* 51 5
+ 7433 51
= 7434 1
+ 55 0
s 7436
+ 7433 0
s 7438
= 7439 1
s 55
s 7433
= 7442 175
refl 7441
law 7444
subst 7443 55 1 313 7445
= 7439 175
add0 55
law 7448
refl 7437
law 7450
subst 7447 7436 55 7449 7451
subst 7440 7441 175 7446 7452
addS 55 0
law 7454
subst 7435 7437 175 7453 7455
mulS 51 1
law 7457
subst 7431 7432 175 7456 7458
intro 7459
gen 7460
mp 7423 7429 7461
mp 57 7419 7462
intro 7463
= 1244 1
+ 1144 1
+ 7194 5
= 7467 1
= 7467 13
refl 7466
law 7470
subst 7469 1144 0 7299 7471
subst 7468 2 1 7134 7472
mulS 1 0
law 7474
subst 7465 7466 1 7473 7475
gen 7476
mp 54 7464 7477
intro 7478
* 0 175
= 7480 0
imp 49 7481
all 7482
* 0 0
= 7484 0
ind 49
mul0 0
law 7487
mp 7485 7486 7488
* 0 6
= 7490 1
+ 48 0
+ 7292 0
= 7493 1
add0 48
law 7495
subst 7494 48 0 313 7496
mulS 0 1
law 7498
subst 7491 7492 0 7497 7499
intro 7500
gen 7501
mp 7483 7489 7502
mp 50 7479 7503
intro 7504
= 107 25
imp 7506 224
= 122 8
imp 7508 5625
all 7509
spec 40 17 313
spec 7510 5 7511
spec 7507 1 7512
= 140 1
= 6606 1
spec 14 5 4197
subst 7515 13 8 7516 313
subst 7514 42 8 7517 6646
mp 36 7513 7518
intro 7519
gen 7520
gen 7521
gen 7522
mp 47 7505 7523
intro 7524
+ 17 175
= 7526 6271
imp 7527 37
imp 38 7528
all 7529
= 4204 4202
imp 7531 98
ind 38
subst 7115 4202 1 4208 313
subst 3712 4204 1 7534 6538
intro 7535
mp 7532 7533 7536
= 6601 9
inj 25 8
law 7539
+ 106 6
= 7541 1
subst 7542 6271 9 6293 313
= 1 7541
addS 17 1
law 7545
refl 7526
law 7547
subst 7544 7526 6601 7546 7548
subst 6604 7526 9 7543 7549
mp 7538 7540 7550
mp 36 313 7551
intro 7552
intro 7553
gen 7554
mp 7530 7537 7555
gen 7556
gen 7557
mp 41 7525 7558
intro 7559
+ 106 18
= 7561 1
+ 7147 5
= 7563 1
+ 2787 1
+ 303 1
+ 17 107
= 7566 7567
spec 4085 17 4086
spec 7568 1 7569
= 7563 13
spec 4451 5 4452
refl 19
law 7573
subst 7571 18 2787 7572 7574
subst 7564 7565 31 7570 7575
= 1 7563
+ 7147 1
+ 106 25
= 7578 7579
spec 4334 5 4335
spec 7580 1 7581
subst 7577 19 20 7582 7574
subst 7562 19 31 7576 7583
gen 7584
gen 7585
gen 7586
mp 35 7560 7587
intro 7588
+ 17 13
+ 140 17
= 1 7591
spec 4334 1 4335
spec 4084 5 7593
refl 26
law 7595
subst 7592 26 7590 7594 7596
= 7561 107
refl 20
law 7599
subst 7598 8 13 6546 7600
subst 7562 7590 26 7597 7601
subst 7564 20 26 7602 7582
gen 7603
gen 7604
gen 7605
mp 30 7589 7606
intro 7607
+ 18 175
+ 17 6271
= 7609 7610
imp 21 7611
all 7612
+ 8 0
+ 5 4202
= 7614 7615
ind 21
+ 18 0
= 7618 1
= 18 25
= 1 4204
refl 4202
law 7622
subst 7621 4202 1 4208 7623
refl 8
law 7625
subst 7620 1 4202 7624 7626
add0 8
law 7628
subst 7619 8 7615 7627 7629
mp 7616 7617 7630
+ 7147 6
= 7632 1
s 19
s 7563
= 7635 1
s 20
s 7561
= 7638 1
+ 17 9
+ 106 6288
= 7641 107
refl 7640
law 7643
subst 7642 9 6271 6296 7644
= 1 7641
addS 17 8
law 7647
subst 7646 7640 7637 7648 7644
subst 7639 7640 7610 7645 7649
= 7635 175
refl 7634
law 7652
subst 7651 19 20 313 7653
subst 7636 7637 7610 7650 7654
addS 18 1
law 7656
subst 7633 7634 7610 7655 7657
intro 7658
gen 7659
mp 7613 7631 7660
gen 7661
gen 7662
mp 24 7608 7663
intro 7664
+ 175 5
= 6271 7666
imp 14 7667
all 7668
= 4202 2
ind 14
+ 0 5
= 1 7672
refl 2
law 7674
subst 7673 2 1 7134 7675
subst 7113 1 2 7676 4208
mp 7670 7671 7677
s 13
+ 6 17
= 1 7680
spec 11 1 313
spec 10 5 7682
refl 7666
law 7684
subst 7681 7666 7679 7683 7685
= 6288 175
refl 9
law 7688
subst 7687 8 13 313 7689
subst 6289 7679 7666 7686 7690
subst 6532 9 7666 7691 6293
intro 7692
gen 7693
mp 7669 7678 7694
gen 7695
mp 16 7665 7696
intro 7697
+ 6 175
s 6271
= 7699 7700
imp 10 7701
all 7702
+ 175 0
= 7704 4203
ind 10
+ 6 0
= 7707 1
subst 6476 1 4202 7624 5537
add0 175
law 7710
subst 7708 175 4203 7709 7711
mp 7705 7706 7712
+ 150 6
= 7714 1
s 7
s 6533
= 7717 1
s 9
s 6288
= 7720 175
refl 7719
law 7722
subst 7721 9 6271 6296 7723
= 7717 175
refl 7716
law 7726
subst 7725 7 9 313 7727
subst 7718 7719 7700 7724 7728
addS 6 1
law 7730
subst 7715 7716 7700 7729 7731
intro 7732
gen 7733
mp 7703 7713 7734
gen 7735
mp 12 7698 7736
intro 7737
+ 0 175
= 7739 175
imp 3 7740
all 7741
+ 0 0
= 7743 0
ind 3
add0 0
law 7746
mp 7744 7745 7747
+ 0 6
= 7749 1
s 2
s 7672
= 7752 175
refl 7751
law 7754
subst 7753 2 1 313 7755
addS 0 1
law 7757
subst 7750 7751 175 7756 7758
intro 7759
gen 7760
mp 7742 7748 7761
mp 4 7738 7762"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n3)) + n8) = (0 + n2)) → False)) → False) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n5)) + n8) = (n7 + n4)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n0 + ((n3 * n4) + (n2 * n5)))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ (n0 + ((n3 * n4) + (n2 * n5)))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n6 + n5)) + n8) = (n7 + n4)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n3)) + n8) = (0 + n2))) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((∃ n8 : Nat, (((Nat.succ (n6 + n5)) + n8) = (n7 + n4))) → (∃ n8 : Nat, (((Nat.succ (n0 + ((n3 * n4) + (n2 * n5)))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n0 + ((n3 * n4) + (n2 * n5)))) + n8) = (n1 + ((n2 * n4) + (n3 * n5))))) → (∃ n8 : Nat, (((Nat.succ (n6 + n5)) + n8) = (n7 + n4))))))))))))))) :=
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
