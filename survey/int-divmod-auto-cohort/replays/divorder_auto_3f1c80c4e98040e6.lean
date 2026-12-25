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
+ 27 4
+ 15 14
= 28 29
imp 30 9
all 31
imp 32 9
v n8
* 1 14
* 6 26
+ 35 36
+ 34 37
+ 38 4
* 6 14
* 1 26
+ 40 41
+ 13 42
= 39 43
imp 44 9
all 45
imp 46 9
imp 33 47
imp 47 33
imp 49 9
imp 48 50
imp 51 9
imp 24 52
imp 12 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
* 118 17
+ 124 1
* 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
+ 103 5
+ 137 1
= 138 18
imp 139 80
all 140
imp 141 80
imp 142 108
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 80
all 150
imp 151 80
imp 99 152
all 153
all 154
= 7 5
imp 156 80
all 157
imp 158 80
imp 159 80
all 160
= 148 5
imp 162 80
all 163
imp 164 80
imp 95 80
imp 165 166
all 167
all 168
= 1 0
imp 170 80
s 1
= 5 172
imp 173 80
all 174
imp 175 80
imp 171 176
all 177
imp 99 80
= 8 17
imp 180 80
all 181
imp 182 80
imp 179 183
all 184
all 185
imp 166 165
imp 99 187
all 188
all 189
imp 183 95
imp 99 191
all 192
all 193
= 8 0
imp 195 170
all 196
all 197
* 17 172
* 5 172
= 199 200
imp 201 37
imp 108 202
all 203
all 204
all 205
all 202
all 207
all 208
* 103 6
+ 210 1
* 17 6
= 211 212
imp 213 80
all 214
imp 215 80
imp 216 108
all 217
all 218
all 219
= 103 17
imp 221 80
* 5 103
* 1 17
+ 223 224
* 1 103
* 5 17
+ 226 227
= 225 228
imp 229 95
imp 222 230
all 231
all 232
all 233
all 234
s 103
+ 236 1
= 237 118
imp 238 80
all 239
imp 240 80
* 17 118
+ 242 223
+ 243 1
* 5 118
* 17 103
+ 245 246
= 244 247
imp 248 80
all 249
imp 250 80
imp 99 251
imp 241 252
all 253
all 254
all 255
all 256
imp 251 99
imp 241 258
all 259
all 260
all 261
all 262
s 243
+ 264 1
= 265 247
imp 266 80
all 267
imp 268 80
imp 165 269
imp 241 270
all 271
all 272
all 273
all 274
imp 269 165
imp 241 276
all 277
all 278
all 279
all 280
v n8
v n5
* 283 118
v n6
* 285 103
+ 284 286
+ 282 287
+ 288 1
v n7
* 285 118
* 283 103
+ 291 292
+ 290 293
= 289 294
imp 295 80
all 296
imp 297 80
+ 17 103
+ 299 1
+ 5 118
= 300 301
imp 302 80
all 303
imp 304 80
imp 298 305
imp 305 298
hyp
* 299 285
* 301 283
+ 309 310
+ 311 1
* 301 285
* 299 283
+ 313 314
= 312 315
imp 316 80
all 317
imp 318 80
v n9
* 285 283
* 290 118
+ 321 322
+ 320 323
+ 324 1
* 290 283
+ 326 291
+ 282 327
= 325 328
imp 329 80
all 330
imp 331 80
spec 330 1 308
* 283 17
* 285 5
+ 334 335
+ 282 336
* 337 51
* 285 17
* 283 5
+ 339 340
+ 290 341
* 342 0
+ 338 343
* 312 51
* 315 0
+ 345 346
+ 344 347
* 342 51
* 337 0
+ 349 350
* 315 51
* 312 0
+ 352 353
+ 351 354
= 348 355
+ 289 355
+ 294 355
= 357 358
+ 324 5
+ 360 1
+ 328 1
= 361 362
= 360 328
imp 363 364
v n10
* 290 285
* 282 283
+ 367 368
+ 366 369
+ 370 17
+ 371 1
= 372 8
= 371 5
imp 373 374
all 375
spec 40 289 308
spec 376 294 377
spec 365 355 378
mp 359 379 308
intro 380
* 290 103
+ 382 339
+ 282 383
* 384 51
* 290 17
+ 286 386
+ 320 387
* 388 0
+ 385 389
+ 17 283
* 391 290
+ 103 118
* 393 285
+ 392 394
* 395 51
* 393 290
* 391 285
+ 397 398
+ 399 5
* 400 0
+ 396 401
+ 390 402
+ 360 403
= 404 1
+ 294 348
+ 328 403
= 362 407
* 388 51
* 384 0
+ 409 410
* 400 51
* 395 0
+ 412 413
+ 411 414
= 1 415
refl 348
law 417
subst 416 348 355 308 418
refl 358
law 420
subst 408 355 348 419 421
* 5 283
* 5 285
* 17 283
* 17 285
* 103 283
* 103 285
* 118 283
* 118 285
+ 290 282
+ 430 431
+ 429 432
+ 428 433
+ 427 434
+ 426 435
+ 425 436
+ 424 437
+ 423 438
+ 1 439
+ 328 415
= 1 441
= 441 1
+ 430 290
+ 427 444
+ 429 282
+ 428 446
+ 426 447
+ 425 448
+ 424 449
+ 423 450
+ 1 451
+ 445 452
* 283 290
+ 454 282
+ 430 455
* 17 290
* 103 290
* 118 290
* 283 285
+ 460 320
+ 459 461
+ 458 462
+ 428 463
+ 457 464
+ 426 465
+ 5 466
+ 456 467
= 468 1
+ 426 434
+ 425 470
+ 424 471
+ 423 472
+ 1 473
+ 427 474
+ 282 320
+ 454 476
+ 460 477
+ 459 478
+ 458 479
+ 428 480
+ 457 481
+ 426 482
+ 5 483
+ 430 484
= 485 1
+ 427 473
+ 1 487
+ 430 483
+ 5 489
= 490 8
= 489 1
+ 427 472
+ 423 493
+ 430 482
+ 426 495
+ 426 1
= 496 497
= 495 1
+ 427 471
+ 424 500
+ 430 481
+ 457 502
+ 457 1
= 503 504
= 502 1
+ 427 470
+ 425 507
+ 430 480
+ 428 509
+ 428 1
= 510 511
+ 458 1
+ 430 513
+ 430 1
+ 458 515
= 514 516
+ 454 8
+ 454 1
+ 5 519
= 518 520
all 521
spec 34 427 308
spec 522 426 523
spec 517 434 524
refl 508
law 526
subst 512 507 436 525 527
+ 430 511
+ 428 515
= 529 530
spec 522 425 523
spec 531 470 532
subst 506 508 437 528 533
refl 501
law 535
subst 505 500 437 534 536
+ 430 504
+ 457 515
= 538 539
spec 522 424 523
spec 540 471 541
subst 499 501 438 537 542
refl 494
law 544
subst 498 493 438 543 545
+ 430 497
+ 426 515
= 547 548
spec 522 423 523
spec 549 472 550
subst 492 494 439 546 551
refl 488
law 553
subst 491 487 439 552 554
+ 430 8
+ 5 515
= 556 557
spec 522 1 523
spec 558 473 559
subst 486 488 440 555 560
+ 444 452
+ 427 562
+ 455 467
+ 430 564
= 565 515
= 564 1
+ 429 431
+ 428 568
+ 426 569
+ 425 570
+ 424 571
+ 423 572
+ 1 573
+ 430 574
+ 460 476
+ 459 576
+ 458 577
+ 428 578
+ 457 579
+ 426 580
+ 5 581
+ 454 582
= 583 1
+ 430 573
+ 1 585
+ 454 581
+ 5 587
= 588 8
= 587 1
+ 430 572
+ 423 591
+ 454 580
+ 426 593
= 594 497
= 593 1
+ 430 571
+ 424 597
+ 454 579
+ 457 599
= 600 504
= 599 1
+ 430 570
+ 425 603
+ 454 578
+ 428 605
= 606 511
= 605 1
+ 430 569
+ 426 609
+ 454 577
+ 458 611
= 612 513
= 611 1
+ 430 568
+ 428 615
+ 454 576
+ 459 617
+ 459 1
= 618 619
+ 460 1
+ 454 621
+ 460 519
= 622 623
* 285 282
+ 625 8
+ 625 1
+ 5 627
= 626 628
all 629
spec 34 430 308
spec 630 429 631
spec 624 431 632
refl 616
law 634
subst 620 615 433 633 635
+ 454 619
+ 459 519
= 637 638
spec 630 428 631
spec 639 568 640
subst 614 616 434 636 641
refl 610
law 643
subst 613 609 434 642 644
+ 454 513
+ 458 519
= 646 647
spec 630 426 631
spec 648 569 649
subst 608 610 470 645 650
refl 604
law 652
subst 607 603 470 651 653
+ 454 511
+ 428 519
= 655 656
spec 630 425 631
spec 657 570 658
subst 602 604 471 654 659
refl 598
law 661
subst 601 597 471 660 662
+ 454 504
+ 457 519
= 664 665
spec 630 424 631
spec 666 571 667
subst 596 598 472 663 668
refl 592
law 670
subst 595 591 472 669 671
+ 454 497
+ 426 519
= 673 674
spec 630 423 631
spec 675 572 676
subst 590 592 473 672 677
refl 586
law 679
subst 589 585 473 678 680
spec 630 1 631
spec 521 573 682
subst 584 586 474 681 683
+ 290 452
+ 430 685
+ 282 467
+ 454 687
= 688 519
= 687 1
+ 290 451
+ 1 691
+ 282 466
+ 5 693
= 694 8
= 693 1
+ 290 450
+ 423 697
+ 282 465
+ 426 699
= 700 497
= 699 1
+ 290 449
+ 424 703
+ 282 464
+ 457 705
= 706 504
= 705 1
+ 290 448
+ 425 709
+ 282 463
+ 428 711
= 712 511
= 711 1
+ 290 447
+ 426 715
+ 282 462
+ 458 717
= 718 513
= 717 1
+ 290 446
+ 428 721
+ 282 461
+ 459 723
= 724 619
+ 282 621
+ 282 1
+ 460 727
= 726 728
+ 320 8
+ 320 1
+ 5 731
= 730 732
all 733
spec 34 290 308
spec 734 429 735
spec 729 282 736
refl 722
law 738
subst 725 721 568 737 739
+ 282 619
+ 459 727
= 741 742
spec 734 428 735
spec 743 446 744
subst 720 722 569 740 745
refl 716
law 747
subst 719 715 569 746 748
+ 282 513
+ 458 727
= 750 751
spec 734 426 735
spec 752 447 753
subst 714 716 570 749 754
refl 710
law 756
subst 713 709 570 755 757
+ 282 511
+ 428 727
= 759 760
spec 734 425 735
spec 761 448 762
subst 708 710 571 758 763
refl 704
law 765
subst 707 703 571 764 766
+ 282 504
+ 457 727
= 768 769
spec 734 424 735
spec 770 449 771
subst 702 704 572 767 772
refl 698
law 774
subst 701 697 572 773 775
+ 282 497
+ 426 727
= 777 778
spec 734 423 735
spec 779 450 780
subst 696 698 573 776 781
refl 692
law 783
subst 695 691 573 782 784
+ 282 8
+ 5 727
= 786 787
spec 734 1 735
spec 788 451 789
subst 690 692 574 785 790
refl 686
law 792
subst 689 685 574 791 793
+ 455 1
+ 454 727
= 795 796
+ 625 5
+ 798 1
= 799 626
all 800
spec 23 430 308
spec 801 290 802
spec 797 452 803
subst 567 686 575 794 804
subst 567 575 474 684 805
refl 563
law 807
subst 566 562 474 806 808
+ 456 1
+ 430 795
= 810 811
+ 454 5
+ 813 1
= 814 518
all 815
spec 23 427 308
spec 816 444 817
spec 812 452 818
subst 469 563 475 809 819
subst 469 475 440 561 820
+ 445 348
+ 456 415
= 823 810
= 415 1
+ 425 282
+ 424 826
+ 428 429
+ 426 828
+ 423 829
+ 1 830
+ 827 831
+ 428 320
+ 457 833
+ 459 460
+ 458 835
+ 426 836
+ 5 837
+ 834 838
= 839 1
+ 423 449
+ 1 841
+ 424 842
+ 426 464
+ 5 844
+ 457 845
= 846 1
+ 424 841
+ 1 848
+ 457 844
+ 5 850
= 851 8
+ 457 497
+ 426 504
= 853 854
* 103 282
+ 856 8
+ 856 1
+ 5 858
= 857 859
all 860
spec 34 424 308
spec 861 423 862
spec 855 449 863
refl 849
law 865
subst 852 848 451 864 866
+ 457 8
+ 5 504
= 868 869
spec 861 1 862
spec 870 841 871
subst 847 849 452 867 872
+ 826 831
+ 424 874
+ 833 838
+ 457 876
= 877 504
= 876 1
+ 423 448
+ 1 880
+ 425 881
+ 426 463
+ 5 883
+ 428 884
= 885 1
+ 425 880
+ 1 887
+ 428 883
+ 5 889
= 890 8
+ 428 497
+ 426 511
= 892 893
+ 459 8
+ 5 619
= 895 896
all 897
spec 34 425 308
spec 898 423 899
spec 894 448 900
refl 888
law 902
subst 891 887 841 901 903
+ 428 8
+ 5 511
= 905 906
spec 898 1 899
spec 907 880 908
subst 886 888 842 904 909
+ 282 831
+ 425 911
+ 320 838
+ 428 913
= 914 511
= 913 1
+ 282 830
+ 1 917
+ 320 837
+ 5 919
= 920 8
= 919 1
+ 282 829
+ 423 923
+ 320 836
+ 426 925
= 926 497
= 925 1
+ 282 828
+ 426 929
+ 320 835
+ 458 931
= 932 513
= 931 1
+ 282 429
+ 428 935
+ 320 460
+ 459 937
= 938 619
+ 1 320
= 731 940
spec 15 282 308
spec 941 429 942
refl 936
law 944
subst 939 935 446 943 945
+ 320 619
+ 459 731
= 947 948
+ 366 8
+ 366 1
+ 5 951
= 950 952
all 953
spec 34 282 308
spec 954 428 955
spec 949 429 956
subst 934 936 447 946 957
refl 930
law 959
subst 933 929 447 958 960
+ 320 513
+ 458 731
= 962 963
spec 954 426 955
spec 964 828 965
subst 928 930 448 961 966
refl 924
law 968
subst 927 923 448 967 969
+ 320 497
+ 426 731
= 971 972
spec 954 423 955
spec 973 829 974
subst 922 924 880 970 975
refl 918
law 977
subst 921 917 880 976 978
spec 954 1 955
spec 733 830 980
subst 916 918 881 979 981
refl 912
law 983
subst 915 911 881 982 984
+ 833 1
+ 428 731
= 986 987
+ 459 5
+ 989 1
= 990 895
all 991
spec 23 425 308
spec 992 282 993
spec 988 831 994
subst 879 912 882 985 995
subst 879 882 842 910 996
refl 875
law 998
subst 878 874 842 997 999
+ 834 1
+ 457 986
= 1001 1002
+ 856 5
+ 1004 1
= 1005 857
all 1006
spec 23 424 308
spec 1007 826 1008
spec 1003 831 1009
subst 840 875 843 1000 1010
subst 840 843 452 873 1011
+ 827 347
+ 834 414
= 1014 1001
= 414 1
+ 831 0
add0 831
law 1018
+ 831 346
+ 838 413
+ 838 1
= 1021 1022
= 413 1
+ 427 430
+ 425 1025
+ 424 1026
* 1027 0
mul0 1027
law 1029
* 1 0
= 413 1031
= 395 1
+ 424 430
+ 425 427
+ 1034 1035
+ 457 454
+ 428 430
+ 1037 1038
= 1039 1
+ 430 1035
+ 424 1041
+ 454 1038
+ 457 1043
= 1044 504
= 1043 1
+ 430 427
+ 425 1047
+ 454 430
+ 428 1049
= 1050 511
+ 1 454
= 519 1052
spec 15 430 308
spec 1053 427 1054
refl 1048
law 1056
subst 1051 1047 1025 1055 1057
spec 657 427 658
subst 1046 1048 1026 1058 1059
refl 1042
law 1061
subst 1045 1041 1026 1060 1062
+ 1037 1
= 1064 665
spec 1007 430 1008
spec 1065 1035 1066
subst 1040 1042 1027 1063 1067
+ 1034 314
+ 1037 394
= 1070 1064
* 393 1
* 103 1
* 118 1
+ 1073 1074
= 1072 1075
+ 118 5
* 1077 1
+ 1074 56
= 1078 1079
all 1080
spec 77 17 308
spec 1081 103 1082
spec 1076 283 1083
refl 1069
law 1085
subst 1071 314 1035 1084 1086
+ 1 394
= 395 1088
* 391 1
* 283 1
+ 67 1091
= 1090 1092
* 137 1
+ 1073 56
= 1094 1095
all 1096
spec 77 5 308
spec 1097 118 1098
spec 1093 285 1099
refl 315
law 1101
subst 1089 313 1034 1100 1102
subst 1033 1069 1036 1087 1103
subst 1033 1036 1027 1068 1104
refl 346
law 1106
subst 1032 315 1027 1105 1107
subst 1024 1028 0 1030 1108
refl 1020
law 1110
subst 1023 346 0 1109 1111
+ 1 413
= 414 1113
= 412 1
* 831 51
* 838 51
= 1117 1
* 830 51
+ 52 1119
* 5 51
* 837 51
+ 1121 1122
= 1123 1
+ 1 1119
+ 5 1122
= 1126 8
= 1122 1
* 423 51
* 829 51
+ 1129 1130
* 426 51
* 836 51
+ 1132 1133
= 1134 1
+ 423 1130
+ 426 1133
= 1137 497
= 1133 1
* 828 51
+ 1132 1140
* 458 51
* 835 51
+ 1142 1143
= 1144 1
+ 426 1140
+ 458 1143
= 1147 513
= 1143 1
* 428 51
* 429 51
+ 1150 1151
* 459 51
* 460 51
+ 1153 1154
= 1155 1
+ 428 1151
+ 459 1154
= 1158 619
spec 53 429 308
refl 1157
law 1161
subst 1159 1151 429 1160 1162
+ 1 1154
= 1155 1164
spec 53 428 308
refl 1152
law 1167
subst 1165 1150 428 1166 1168
subst 1156 1157 828 1163 1169
* 835 1
* 459 1
* 460 1
+ 1172 1173
= 1171 1174
* 283 282
+ 1176 5
* 1177 1
* 1176 1
+ 1179 56
= 1178 1180
all 1181
spec 77 428 308
spec 1182 429 1183
spec 1175 51 1184
subst 1149 1152 828 1170 1185
refl 1146
law 1187
subst 1148 1140 828 1186 1188
+ 1 1143
= 1144 1190
spec 53 426 308
refl 1141
law 1193
subst 1191 1132 426 1192 1194
subst 1145 1146 829 1189 1195
* 836 1
* 458 1
+ 1198 1171
= 1197 1199
* 118 282
+ 1201 5
* 1202 1
* 1201 1
+ 1204 56
= 1203 1205
all 1206
spec 77 426 308
spec 1207 828 1208
spec 1200 51 1209
subst 1139 1141 829 1196 1210
refl 1136
law 1212
subst 1138 1130 829 1211 1213
+ 1 1133
= 1134 1215
spec 53 423 308
refl 1131
law 1218
subst 1216 1129 423 1217 1219
subst 1135 1136 830 1214 1220
* 837 1
* 426 1
+ 1223 1197
= 1222 1224
+ 458 5
* 1226 1
+ 1198 56
= 1227 1228
all 1229
spec 77 423 308
spec 1230 829 1231
spec 1225 51 1232
subst 1128 1131 830 1221 1233
refl 1125
law 1235
subst 1127 1119 830 1234 1236
+ 1 1122
= 1123 1238
spec 53 1 308
refl 1120
law 1241
subst 1239 52 1 1240 1242
subst 1124 1125 831 1237 1243
* 838 1
+ 56 1222
= 1245 1246
spec 77 1 308
spec 76 830 1248
spec 1247 51 1249
subst 1118 1120 831 1244 1250
= 412 52
= 400 1
+ 830 1
+ 837 5
= 1255 1
+ 1 829
+ 423 1257
+ 426 8
+ 5 497
= 1259 1260
+ 458 8
+ 5 513
= 1262 1263
all 1264
spec 34 423 308
spec 1265 1 1266
spec 1261 829 1267
+ 829 1
+ 423 1269
+ 836 5
+ 426 1271
= 1272 497
= 1271 1
+ 1 828
+ 426 1275
+ 1201 8
+ 1201 1
+ 5 1278
= 1277 1279
all 1280
spec 34 426 308
spec 1281 1 1282
spec 1264 828 1283
+ 828 1
+ 426 1285
+ 835 5
+ 458 1287
= 1288 513
= 1287 1
+ 1 429
+ 428 1291
+ 1176 8
+ 1176 1
+ 5 1294
= 1293 1295
all 1296
spec 34 428 308
spec 1297 1 1298
spec 897 429 1299
+ 429 1
+ 428 1301
+ 460 5
+ 459 1303
= 1304 619
+ 1 460
= 621 1306
spec 15 429 308
spec 1307 1 1308
refl 1302
law 1310
subst 1305 1301 1291 1309 1311
+ 835 1
+ 459 621
= 1313 1314
+ 1177 1
= 1316 1293
all 1317
spec 23 428 308
spec 1318 429 1319
spec 1315 1 1320
subst 1290 1302 1292 1312 1321
subst 1290 1292 1275 1300 1322
refl 1286
law 1324
subst 1289 1285 1275 1323 1325
+ 836 1
+ 458 1313
= 1327 1328
+ 1202 1
= 1330 1277
all 1331
spec 23 426 308
spec 1332 828 1333
spec 1329 1 1334
subst 1274 1286 1276 1326 1335
subst 1274 1276 1257 1284 1336
refl 1270
law 1338
subst 1273 1269 1257 1337 1339
+ 837 1
+ 426 1327
= 1341 1342
+ 1226 1
= 1344 1262
all 1345
spec 23 423 308
spec 1346 829 1347
spec 1343 1 1348
subst 1256 1270 1258 1340 1349
subst 1256 1258 831 1268 1350
= 400 13
= 399 1
+ 426 428
+ 423 429
+ 1354 1355
+ 458 459
+ 426 460
+ 1357 1358
= 1359 1
+ 423 828
+ 426 1361
+ 458 497
+ 426 513
= 1363 1364
spec 1281 423 1282
spec 1365 828 1366
+ 428 1355
+ 426 1368
+ 459 1358
+ 458 1370
= 1371 513
+ 459 497
+ 426 619
= 1373 1374
spec 1297 423 1298
spec 1375 429 1376
refl 1369
law 1378
subst 1372 1368 1361 1377 1379
+ 1357 1
+ 458 619
= 1381 1382
spec 1332 428 1333
spec 1383 1355 1384
subst 1360 1369 1362 1380 1385
subst 1360 1362 830 1367 1386
+ 1354 310
+ 1357 398
= 1389 1381
spec 1093 283 1099
refl 1388
law 1392
subst 1390 310 1355 1391 1393
+ 1 398
= 399 1395
spec 1076 285 1083
refl 311
law 1398
subst 1396 309 1354 1397 1399
subst 1353 1388 1356 1394 1400
subst 1353 1356 830 1387 1401
refl 312
law 1403
subst 1352 311 830 1402 1404
subst 1253 1254 831 1351 1405
refl 345
law 1407
subst 1252 312 831 1406 1408
subst 1115 1116 831 1251 1409
refl 347
law 1411
subst 1114 345 831 1410 1412
subst 1016 1020 1017 1112 1413
subst 1016 1017 831 1019 1414
refl 1013
law 1416
subst 1015 347 831 1415 1417
+ 1 414
= 415 1419
= 411 1
+ 827 0
add0 827
law 1423
+ 827 343
+ 834 410
= 1426 1001
= 410 1
+ 426 290
+ 423 1429
* 1430 0
mul0 1430
law 1432
= 410 1031
= 384 1
+ 423 426
+ 290 1436
+ 426 458
+ 282 1438
= 1439 1
+ 290 426
+ 423 1441
+ 282 458
+ 426 1443
= 1444 497
+ 1 282
= 727 1446
spec 15 290 308
spec 1447 426 1448
refl 1442
law 1450
subst 1445 1441 1429 1449 1451
spec 779 426 780
subst 1440 1442 1430 1452 1453
= 384 727
= 383 1
+ 426 423
+ 1 458
= 513 1458
spec 15 426 308
spec 1459 423 1460
+ 426 340
+ 458 339
= 1463 513
* 285 1
* 1 285
= 1465 1466
spec 63 283 308
spec 1467 5 1468
refl 1462
law 1470
subst 1464 340 423 1469 1471
+ 1 339
= 383 1473
* 290 1
* 1 290
= 1475 1476
spec 63 285 308
spec 1477 17 1478
refl 341
law 1480
subst 1474 339 426 1479 1481
subst 1456 1462 1457 1472 1482
subst 1456 1457 1436 1461 1483
refl 342
law 1485
subst 1455 341 1436 1484 1486
subst 1435 1437 1430 1454 1487
refl 343
law 1489
subst 1434 342 1430 1488 1490
subst 1428 1431 0 1433 1491
refl 1425
law 1493
subst 1427 343 0 1492 1494
+ 1 410
= 411 1496
= 409 1
* 827 51
* 834 51
= 1500 1
* 424 51
* 826 51
+ 1502 1503
* 457 51
* 833 51
+ 1505 1506
= 1507 1
+ 424 1503
+ 457 1506
= 1510 504
= 1506 1
* 425 51
* 282 51
+ 1513 1514
* 320 51
+ 1150 1516
= 1517 1
+ 425 1514
+ 428 1516
= 1520 511
spec 53 282 308
refl 1519
law 1523
subst 1521 1514 282 1522 1524
+ 1 1516
= 1517 1526
spec 53 425 308
refl 1515
law 1529
subst 1527 1513 425 1528 1530
subst 1518 1519 826 1525 1531
* 833 1
* 428 1
* 320 1
+ 1534 1535
= 1533 1536
* 989 1
+ 1172 56
= 1538 1539
all 1540
spec 77 425 308
spec 1541 282 1542
spec 1537 51 1543
subst 1512 1515 826 1532 1544
refl 1509
law 1546
subst 1511 1503 826 1545 1547
+ 1 1506
= 1507 1549
spec 53 424 308
refl 1504
law 1552
subst 1550 1502 424 1551 1553
subst 1508 1509 827 1548 1554
* 834 1
* 457 1
+ 1557 1533
= 1556 1558
* 1004 1
* 856 1
+ 1561 56
= 1560 1562
all 1563
spec 77 424 308
spec 1564 826 1565
spec 1559 51 1566
subst 1501 1504 827 1555 1567
= 409 52
= 388 1
+ 424 425
+ 282 1571
+ 457 428
+ 320 1573
= 1574 1
+ 282 425
+ 424 1576
+ 320 428
+ 457 1578
= 1579 504
spec 941 425 942
refl 1577
law 1582
subst 1580 1576 826 1581 1583
+ 320 504
+ 457 731
= 1585 1586
spec 954 424 955
spec 1587 425 1588
subst 1575 1577 827 1584 1589
= 388 731
= 387 1
+ 425 424
+ 1 428
= 511 1594
spec 15 425 308
spec 1595 424 1596
+ 425 335
+ 428 386
= 1599 511
spec 1477 5 1478
refl 1598
law 1602
subst 1600 335 424 1601 1603
+ 1 386
= 387 1605
spec 1467 17 1468
refl 336
law 1608
subst 1606 334 425 1607 1609
subst 1592 1598 1593 1604 1610
subst 1592 1593 1571 1597 1611
refl 337
law 1613
subst 1591 336 1571 1612 1614
subst 1570 1572 827 1590 1615
refl 338
law 1617
subst 1569 337 827 1616 1618
subst 1498 1499 827 1568 1619
refl 344
law 1621
subst 1497 338 827 1620 1622
subst 1421 1425 1422 1495 1623
subst 1421 1422 827 1424 1624
subst 1420 344 827 1625 418
subst 825 1013 832 1418 1626
subst 825 832 452 1012 1627
refl 822
law 1629
subst 824 348 452 1628 1630
+ 1 415
= 441 1632
= 328 1
+ 290 1025
+ 430 454
+ 282 1636
= 1637 1
+ 290 430
+ 427 1639
+ 282 454
+ 430 1641
= 1642 515
spec 1447 430 1448
refl 1640
law 1645
subst 1643 1639 444 1644 1646
+ 282 515
+ 430 727
= 1648 1649
spec 734 427 735
spec 1650 430 1651
subst 1638 1640 445 1647 1652
= 328 727
= 327 1
+ 430 292
+ 454 291
= 1657 519
spec 1467 103 1468
refl 1656
law 1660
subst 1658 292 427 1659 1661
+ 1 291
= 327 1663
spec 1477 118 1478
refl 293
law 1666
subst 1664 291 430 1665 1667
subst 1655 1656 1047 1662 1668
subst 1655 1047 1025 1055 1669
refl 294
law 1671
subst 1654 293 1025 1670 1672
subst 1634 1635 445 1653 1673
refl 406
law 1675
subst 1633 294 445 1674 1676
subst 443 822 453 1631 1677
subst 443 453 440 821 1678
subst 442 406 440 1679 1676
+ 1 447
+ 426 445
+ 425 1682
+ 424 1683
+ 423 1684
+ 1681 1685
+ 5 462
+ 458 456
+ 428 1688
+ 457 1689
+ 426 1690
+ 1687 1691
= 1692 1
+ 447 1685
+ 1 1694
+ 462 1691
+ 5 1696
= 1697 8
= 1696 1
+ 427 433
+ 426 1700
+ 425 1701
+ 424 1702
+ 423 1703
+ 428 1704
+ 430 478
+ 458 1706
+ 428 1707
+ 457 1708
+ 426 1709
+ 459 1710
= 1711 1
+ 428 1703
+ 423 1713
+ 459 1709
+ 426 1715
= 1716 497
= 1715 1
+ 428 1702
+ 424 1719
+ 459 1708
+ 457 1721
= 1722 504
= 1721 1
+ 428 1701
+ 425 1725
+ 459 1707
+ 428 1727
= 1728 511
= 1727 1
+ 428 1700
+ 426 1731
+ 459 1706
+ 458 1733
= 1734 513
+ 459 515
+ 430 619
= 1736 1737
spec 1297 427 1298
spec 1738 433 1739
refl 1732
law 1741
subst 1735 1731 435 1740 1742
+ 459 513
= 1744 1382
spec 1297 426 1298
spec 1745 1700 1746
subst 1730 1732 436 1743 1747
refl 1726
law 1749
subst 1729 1725 436 1748 1750
+ 459 511
+ 428 619
= 1752 1753
spec 1297 425 1298
spec 1754 1701 1755
subst 1724 1726 437 1751 1756
refl 1720
law 1758
subst 1723 1719 437 1757 1759
+ 459 504
+ 457 619
= 1761 1762
spec 1297 424 1298
spec 1763 1702 1764
subst 1718 1720 438 1760 1765
refl 1714
law 1767
subst 1717 1713 438 1766 1768
spec 1375 1703 1376
subst 1712 1714 439 1769 1770
+ 446 1685
+ 428 1772
+ 461 1691
+ 459 1774
= 1775 619
= 1774 1
+ 427 432
+ 426 1778
+ 425 1779
+ 424 1780
+ 423 1781
+ 429 1782
+ 430 477
+ 458 1784
+ 428 1785
+ 457 1786
+ 426 1787
+ 460 1788
= 1789 1
+ 429 1781
+ 423 1791
+ 460 1787
+ 426 1793
= 1794 497
= 1793 1
+ 429 1780
+ 424 1797
+ 460 1786
+ 457 1799
= 1800 504
= 1799 1
+ 429 1779
+ 425 1803
+ 460 1785
+ 428 1805
= 1806 511
= 1805 1
+ 429 1778
+ 426 1809
+ 460 1784
+ 458 1811
= 1812 513
+ 460 515
+ 430 621
= 1814 1815
* 285 290
+ 1817 8
+ 1817 1
+ 5 1819
= 1818 1820
all 1821
spec 34 429 308
spec 1822 427 1823
spec 1816 432 1824
refl 1810
law 1826
subst 1813 1809 1700 1825 1827
+ 460 513
+ 458 621
= 1829 1830
spec 1822 426 1823
spec 1831 1778 1832
subst 1808 1810 1701 1828 1833
refl 1804
law 1835
subst 1807 1803 1701 1834 1836
+ 460 511
+ 428 621
= 1838 1839
spec 1822 425 1823
spec 1840 1779 1841
subst 1802 1804 1702 1837 1842
refl 1798
law 1844
subst 1801 1797 1702 1843 1845
+ 460 504
+ 457 621
= 1847 1848
spec 1822 424 1823
spec 1849 1780 1850
subst 1796 1798 1703 1846 1851
refl 1792
law 1853
subst 1795 1791 1703 1852 1854
+ 460 497
+ 426 621
= 1856 1857
spec 1822 423 1823
spec 1858 1781 1859
subst 1790 1792 1704 1855 1860
+ 282 1685
+ 429 1862
+ 320 1691
+ 460 1864
= 1865 621
= 1864 1
+ 282 1684
+ 423 1868
+ 320 1690
+ 426 1870
= 1871 497
= 1870 1
+ 282 1683
+ 424 1874
+ 320 1689
+ 457 1876
= 1877 504
= 1876 1
+ 282 1682
+ 425 1880
+ 320 1688
+ 428 1882
= 1883 511
= 1882 1
+ 282 445
+ 426 1886
+ 320 456
+ 458 1888
= 1889 513
= 1888 1
+ 282 444
+ 427 1892
+ 320 455
+ 430 1894
= 1895 515
= 1894 1
+ 282 290
+ 430 1898
+ 320 282
+ 454 1900
= 1901 519
spec 941 290 942
refl 1899
law 1904
subst 1902 1898 431 1903 1905
+ 320 519
+ 454 731
= 1907 1908
spec 954 430 955
spec 1909 290 1910
subst 1897 1899 432 1906 1911
refl 1893
law 1913
subst 1896 1892 432 1912 1914
+ 320 515
+ 430 731
= 1916 1917
spec 954 427 955
spec 1918 444 1919
subst 1891 1893 1778 1915 1920
refl 1887
law 1922
subst 1890 1886 1778 1921 1923
spec 964 445 965
subst 1885 1887 1779 1924 1925
refl 1881
law 1927
subst 1884 1880 1779 1926 1928
+ 320 511
= 1930 987
spec 954 425 955
spec 1931 1682 1932
subst 1879 1881 1780 1929 1933
refl 1875
law 1935
subst 1878 1874 1780 1934 1936
spec 1587 1683 1588
subst 1873 1875 1781 1937 1938
refl 1869
law 1940
subst 1872 1868 1781 1939 1941
spec 973 1684 974
subst 1867 1869 1782 1942 1943
refl 1863
law 1945
subst 1866 1862 1782 1944 1946
+ 461 1
+ 460 731
= 1948 1949
+ 1817 5
+ 1951 1
= 1952 1818
all 1953
spec 23 429 308
spec 1954 282 1955
spec 1950 1685 1956
subst 1777 1863 1783 1947 1957
subst 1777 1783 1704 1861 1958
refl 1773
law 1960
subst 1776 1772 1704 1959 1961
+ 462 1
+ 459 1948
= 1963 1964
spec 1318 446 1319
spec 1965 1685 1966
subst 1699 1773 1705 1962 1967
subst 1699 1705 439 1771 1968
refl 1695
law 1970
subst 1698 1694 439 1969 1971
+ 1687 1
+ 5 1963
= 1973 1974
spec 23 1 308
spec 22 447 1976
spec 1975 1685 1977
subst 1693 1695 440 1972 1978
+ 1681 355
+ 1687 403
= 1981 1973
= 403 1
+ 1430 1027
+ 458 282
+ 426 1985
+ 428 1636
+ 457 1987
+ 1986 1988
= 1989 1
+ 1429 1027
+ 423 1991
+ 1985 1988
+ 426 1993
= 1994 497
= 1993 1
+ 425 445
+ 424 1997
+ 426 1998
+ 428 456
+ 457 2000
+ 458 2001
= 2002 1
+ 426 1997
+ 424 2004
+ 458 2000
+ 457 2006
= 2007 504
+ 458 511
+ 428 513
= 2009 2010
spec 1281 425 1282
spec 2011 445 2012
refl 2005
law 2014
subst 2008 2004 1683 2013 2015
+ 458 504
+ 457 513
= 2017 2018
spec 1281 424 1282
spec 2019 1997 2020
subst 2003 2005 1684 2016 2021
+ 290 1027
+ 426 2023
+ 282 1988
+ 458 2025
= 2026 513
= 2025 1
+ 290 1026
+ 424 2029
+ 282 1987
+ 457 2031
= 2032 504
= 2031 1
+ 425 1635
+ 428 1637
= 2036 511
refl 2035
law 2038
subst 2037 1635 445 1653 2039
spec 761 1025 762
subst 2034 2035 1997 2040 2041
refl 2030
law 2043
subst 2033 2029 1997 2042 2044
spec 770 1026 771
subst 2028 2030 1998 2045 2046
refl 2024
law 2048
subst 2027 2023 1998 2047 2049
+ 1985 1
= 2051 751
spec 1332 290 1333
spec 2052 1027 2053
subst 1996 2024 1999 2050 2054
subst 1996 1999 1684 2022 2055
refl 1992
law 2057
subst 1995 1991 1684 2056 2058
+ 1986 1
+ 426 2051
= 2060 2061
spec 1346 1429 1347
spec 2062 1027 2063
subst 1990 1992 1685 2059 2064
+ 1430 354
+ 1986 402
= 2067 2060
= 402 1
+ 1027 0
add0 1027
law 2071
+ 1027 353
+ 1988 401
+ 1988 1
= 2074 2075
= 401 1
* 831 0
mul0 831
law 2079
= 401 1031
refl 353
law 2082
subst 2081 312 831 1406 2083
subst 2077 2078 0 2080 2084
refl 2073
law 2086
subst 2076 353 0 2085 2087
+ 1 401
= 402 2089
= 396 1
* 1027 51
* 1988 51
= 2093 1
* 1026 51
+ 1502 2095
* 1987 51
+ 1505 2097
= 2098 1
+ 424 2095
+ 457 2097
= 2101 504
= 2097 1
* 1025 51
+ 1513 2104
* 1636 51
+ 1150 2106
= 2107 1
+ 425 2104
+ 428 2106
= 2110 511
= 2106 1
* 427 51
* 430 51
+ 2113 2114
* 454 51
+ 2114 2116
= 2117 1
+ 427 2114
+ 430 2116
= 2120 515
spec 53 430 308
refl 2119
law 2123
subst 2121 2114 430 2122 2124
+ 1 2116
= 2117 2126
spec 53 427 308
refl 2115
law 2129
subst 2127 2113 427 2128 2130
subst 2118 2119 1025 2125 2131
* 1636 1
* 430 1
* 454 1
+ 2134 2135
= 2133 2136
* 813 1
+ 2135 56
= 2138 2139
all 2140
spec 77 427 308
spec 2141 430 2142
spec 2137 51 2143
subst 2112 2115 1025 2132 2144
refl 2109
law 2146
subst 2111 2104 1025 2145 2147
+ 1 2106
= 2107 2149
refl 2105
law 2151
subst 2150 1513 425 1528 2152
subst 2108 2109 1026 2148 2153
* 1987 1
+ 1534 2133
= 2155 2156
spec 1541 1025 1542
spec 2157 51 2158
subst 2103 2105 1026 2154 2159
refl 2100
law 2161
subst 2102 2095 1026 2160 2162
+ 1 2097
= 2098 2164
refl 2096
law 2166
subst 2165 1502 424 1551 2167
subst 2099 2100 1027 2163 2168
* 1988 1
+ 1557 2155
= 2170 2171
spec 1564 1026 1565
spec 2172 51 2173
subst 2094 2096 1027 2169 2174
= 396 52
refl 352
law 2177
subst 2176 315 1027 1105 2178
subst 2091 2092 1027 2175 2179
refl 354
law 2181
subst 2090 352 1027 2180 2182
subst 2069 2073 2070 2088 2183
subst 2069 2070 1027 2072 2184
refl 2066
law 2186
subst 2068 354 1027 2185 2187
+ 1 402
= 403 2189
= 390 1
+ 1430 0
add0 1430
law 2193
+ 1430 350
+ 1986 389
= 2196 2060
= 389 1
* 827 0
mul0 827
law 2200
= 389 1031
refl 350
law 2203
subst 2202 337 827 1616 2204
subst 2198 2199 0 2201 2205
refl 2195
law 2207
subst 2197 350 0 2206 2208
+ 1 389
= 390 2210
= 385 1
* 1430 51
* 1986 51
= 2214 1
* 1429 51
+ 1129 2216
* 1985 51
+ 1132 2218
= 2219 1
+ 423 2216
+ 426 2218
= 2222 497
= 2218 1
* 290 51
+ 1132 2225
+ 1142 1514
= 2227 1
+ 426 2225
+ 458 1514
= 2230 513
spec 53 290 308
refl 2229
law 2233
subst 2231 2225 290 2232 2234
+ 1 1514
= 2227 2236
refl 2226
law 2238
subst 2237 1132 426 1192 2239
subst 2228 2229 1429 2235 2240
* 1985 1
* 282 1
+ 1198 2243
= 2242 2244
spec 1207 290 1208
spec 2245 51 2246
subst 2224 2226 1429 2241 2247
refl 2221
law 2249
subst 2223 2216 1429 2248 2250
+ 1 2218
= 2219 2252
refl 2217
law 2254
subst 2253 1129 423 1217 2255
subst 2220 2221 1430 2251 2256
* 1986 1
+ 1223 2242
= 2258 2259
spec 1230 1429 1231
spec 2260 51 2261
subst 2215 2217 1430 2257 2262
= 385 52
refl 349
law 2265
subst 2264 342 1430 1488 2266
subst 2212 2213 1430 2263 2267
refl 351
law 2269
subst 2211 349 1430 2268 2270
subst 2191 2195 2192 2209 2271
subst 2191 2192 1430 2194 2272
refl 355
law 2274
subst 2190 351 1430 2273 2275
subst 1983 2066 1984 2188 2276
subst 1983 1984 1685 2065 2277
refl 1980
law 2279
subst 1982 355 1685 2278 2280
+ 1 403
= 404 2282
= 360 1
+ 447 1
+ 462 5
= 2286 1
+ 1 446
+ 428 2288
spec 897 446 1299
+ 446 1
+ 428 2291
+ 461 5
+ 459 2293
= 2294 619
= 2293 1
+ 429 1446
+ 460 8
+ 5 621
= 2298 2299
spec 1822 1 1823
spec 2300 282 2301
+ 429 727
+ 320 5
+ 460 2304
= 2305 621
spec 941 1 942
refl 2303
law 2308
subst 2306 727 1446 2307 2309
spec 1950 1 1956
subst 2296 2303 2297 2310 2311
subst 2296 2297 2288 2302 2312
refl 2292
law 2314
subst 2295 2291 2288 2313 2315
spec 1965 1 1966
subst 2287 2292 2289 2316 2317
subst 2287 2289 1681 2290 2318
= 360 13
= 324 1
= 324 731
= 323 1
+ 429 428
spec 1307 428 1308
+ 429 286
+ 460 322
= 2327 621
spec 1477 103 1478
refl 2326
law 2330
subst 2328 286 428 2329 2331
+ 1 322
= 323 2333
spec 1467 118 1468
refl 287
law 2336
subst 2334 284 429 2335 2337
subst 2323 2326 2324 2332 2338
subst 2323 2324 828 2325 2339
refl 288
law 2341
subst 2322 287 828 2340 2342
subst 2321 929 447 958 2343
refl 289
law 2345
subst 2320 288 447 2344 2346
subst 2284 2285 1681 2319 2347
refl 357
law 2349
subst 2283 289 1681 2348 2350
subst 405 1980 1686 2281 2351
subst 405 1686 440 1979 2352
subst 405 440 406 1680 2353
subst 405 406 358 422 2354
mp 359 381 2355
intro 2356
+ 52 413
+ 411 2358
+ 396 1031
+ 390 2360
= 2359 2361
= 1 400
subst 2363 312 315 308 1404
+ 52 410
+ 396 413
+ 2365 2366
+ 385 1031
+ 2368 2366
= 2367 2369
= 1 388
subst 2371 337 342 308 1614
+ 349 343
+ 352 346
+ 2373 2374
refl 2375
law 2376
subst 2370 342 337 2372 2377
subst 2362 315 312 2364 2378
mp 356 2357 2379
mp 295 333 2380
intro 2381
mp 332 308 2382
intro 2383
gen 2384
mp 318 308 2385
intro 2386
dne 2387
intro 2388
s 283
+ 2390 1
= 2391 285
imp 2392 80
all 2393
imp 2394 80
s 285
+ 2396 1
= 2397 290
imp 2398 80
all 2399
imp 2400 80
+ 393 1
= 2402 5
imp 2403 80
all 2404
imp 2405 80
+ 397 424
+ 2407 1
* 5 290
+ 2409 394
= 2408 2410
imp 2411 80
all 2412
imp 2413 80
imp 2406 2414
imp 2401 2415
+ 1 103
s 290
+ 2418 1
= 2419 282
imp 2420 80
all 2421
imp 2422 80
* 17 282
+ 2424 2409
+ 2425 1
* 5 282
+ 2427 457
= 2426 2428
imp 2429 80
all 2430
imp 2431 80
imp 99 2432
imp 2423 2433
all 2434
+ 5 17
= 237 320
imp 2437 80
all 2438
imp 2439 80
* 17 320
+ 2441 223
+ 2442 1
* 5 320
+ 2444 246
= 2443 2445
imp 2446 80
all 2447
imp 2448 80
imp 99 2449
imp 2440 2450
all 2451
all 2452
spec 256 283 308
spec 2453 118 2454
spec 2435 2436 2455
spec 2416 2417 2456
= 7 290
imp 2458 80
all 2459
imp 2460 80
+ 0 118
= 1 283
+ 0 283
= 1 2464
spec 3 118 308
refl 2462
law 2467
subst 2465 2462 118 2466 2468
refl 118
law 2470
subst 2463 118 2462 2469 2471
+ 0 285
s 2473
+ 2474 1
= 2475 5
imp 2476 80
all 2477
imp 2478 80
= 1 285
= 1 2473
spec 3 283 308
refl 2464
law 2483
subst 2481 2464 283 2482 2484
refl 283
law 2486
subst 2480 283 2464 2485 2487
subst 2479 2464 283 2488 308
subst 2461 2462 118 2472 2489
mp 2395 2457 2490
mp 305 2491 308
mp 319 2389 2492
intro 2493
mp 307 308 2494
intro 308
imp 2414 2406
imp 2401 2497
imp 2432 99
imp 2423 2499
all 2500
imp 2449 99
imp 2440 2502
all 2503
all 2504
spec 262 283 308
spec 2505 118 2506
spec 2501 2436 2507
spec 2498 2417 2508
mp 2395 2509 2490
mp 319 2510 308
mp 305 2496 2511
intro 2512
+ 399 1
= 2514 395
imp 2515 80
all 2516
imp 2517 80
spec 2516 1 308
+ 350 349
* 289 51
* 294 0
+ 2521 2522
+ 2520 2523
+ 343 338
* 294 51
* 289 0
+ 2526 2527
+ 2525 2528
= 2524 2529
+ 312 2529
+ 315 2529
= 2531 2532
+ 400 1
+ 395 1
= 2534 2535
= 400 395
imp 2536 2537
+ 118 283
* 2539 282
+ 103 285
* 2541 290
+ 2540 2542
+ 2543 17
+ 2544 1
= 2545 8
= 2544 5
imp 2546 2547
all 2548
spec 40 312 308
spec 2549 315 2550
spec 2538 2529 2551
mp 2533 2552 308
intro 2553
+ 410 409
* 328 51
* 360 0
+ 2556 2557
+ 2555 2558
+ 400 2559
= 2560 1
+ 315 2524
+ 395 2559
= 2535 2563
+ 389 385
* 360 51
* 328 0
+ 2566 2567
+ 2565 2568
= 1 2569
refl 2524
law 2571
subst 2570 2524 2529 308 2572
refl 2532
law 2574
subst 2564 2529 2524 2573 2575
+ 395 2569
= 1 2577
= 2577 1
+ 423 570
+ 1 2580
+ 1027 2581
+ 426 578
+ 5 2583
+ 1988 2584
= 2585 1
+ 423 437
+ 1 2587
+ 424 2588
+ 430 479
+ 458 2590
+ 428 2591
+ 426 2592
+ 5 2593
+ 457 2594
= 2595 1
+ 424 2587
+ 1 2597
+ 457 2593
+ 5 2599
= 2600 8
spec 855 437 863
refl 2598
law 2603
subst 2601 2597 439 2602 2604
spec 870 2587 871
subst 2596 2598 440 2605 2606
+ 1026 2581
+ 424 2608
+ 1987 2584
+ 457 2610
= 2611 504
= 2610 1
+ 423 436
+ 1 2614
+ 425 2615
+ 426 2591
+ 5 2617
+ 428 2618
= 2619 1
+ 425 2614
+ 1 2621
+ 428 2617
+ 5 2623
= 2624 8
spec 894 436 900
refl 2622
law 2627
subst 2625 2621 2587 2626 2628
spec 907 2614 908
subst 2620 2622 2588 2629 2630
+ 1025 2581
+ 425 2632
+ 1636 2584
+ 428 2634
= 2635 511
= 2634 1
+ 423 470
+ 1 2638
+ 427 2639
+ 426 480
+ 5 2641
+ 430 2642
= 2643 1
+ 427 2638
+ 1 2645
+ 430 2641
+ 5 2647
= 2648 8
= 2647 1
+ 423 507
+ 426 509
= 2652 497
refl 2651
law 2654
subst 2653 507 436 525 2655
spec 549 470 550
subst 2650 2651 2614 2656 2657
refl 2646
law 2659
subst 2649 2645 2614 2658 2660
spec 558 2638 559
subst 2644 2646 2615 2661 2662
+ 430 2581
+ 427 2664
+ 454 2584
+ 430 2666
= 2667 515
= 2666 1
+ 430 2580
+ 1 2670
+ 454 2583
+ 5 2672
= 2673 8
= 2672 1
+ 423 603
+ 426 605
= 2677 497
refl 2676
law 2679
subst 2678 603 470 651 2680
spec 675 570 676
subst 2675 2676 2638 2681 2682
refl 2671
law 2684
subst 2674 2670 2638 2683 2685
spec 521 2580 682
subst 2669 2671 2639 2686 2687
refl 2665
law 2689
subst 2668 2664 2639 2688 2690
+ 1636 1
+ 430 519
= 2692 2693
spec 816 430 817
spec 2694 2581 2695
subst 2637 2665 2640 2691 2696
subst 2637 2640 2615 2663 2697
refl 2633
law 2699
subst 2636 2632 2615 2698 2700
+ 1987 1
+ 428 2692
= 2702 2703
spec 992 1025 993
spec 2704 2581 2705
subst 2613 2633 2616 2701 2706
subst 2613 2616 2588 2631 2707
refl 2609
law 2709
subst 2612 2608 2588 2708 2710
+ 457 2702
= 2075 2712
spec 1007 1026 1008
spec 2713 2581 2714
subst 2586 2609 2589 2711 2715
subst 2586 2589 440 2607 2716
+ 1027 2524
+ 1988 2569
= 2719 2075
= 2569 1
+ 1430 1681
+ 1986 1687
= 2723 1
+ 1 570
+ 423 2725
spec 1261 570 1267
+ 1429 1681
+ 423 2728
+ 1985 1687
+ 426 2730
= 2731 497
= 2730 1
+ 1 569
+ 426 2734
spec 1264 569 1283
+ 290 1681
+ 426 2737
+ 282 1687
+ 458 2739
= 2740 513
= 2739 1
+ 1 715
+ 5 717
= 2744 8
refl 2743
law 2746
subst 2745 715 569 746 2747
spec 788 447 789
subst 2742 2743 2734 2748 2749
refl 2738
law 2751
subst 2741 2737 2734 2750 2752
spec 2052 1681 2053
subst 2733 2738 2735 2753 2754
subst 2733 2735 2725 2736 2755
refl 2729
law 2757
subst 2732 2728 2725 2756 2758
spec 2062 1681 2063
subst 2724 2729 2726 2759 2760
subst 2724 2726 2581 2727 2761
+ 1430 2523
+ 1986 2568
= 2764 2060
= 2568 1
+ 1681 0
add0 1681
law 2768
+ 1681 2522
+ 1687 2567
= 2771 1973
= 2567 1
* 445 0
mul0 445
law 2775
= 2567 1031
refl 2522
law 2778
subst 2777 294 445 1674 2779
subst 2773 2774 0 2776 2780
refl 2770
law 2782
subst 2772 2522 0 2781 2783
+ 1 2567
= 2568 2785
= 2566 1
* 1681 51
* 1687 51
= 2789 1
* 447 51
+ 52 2791
* 462 51
+ 1121 2793
= 2794 1
+ 1 2791
+ 5 2793
= 2797 8
= 2793 1
* 446 51
+ 1150 2800
* 461 51
+ 1153 2802
= 2803 1
+ 428 2800
+ 459 2802
= 2806 619
= 2802 1
+ 1151 1514
+ 1154 1516
= 2810 1
+ 429 1514
+ 460 1516
= 2813 621
refl 2812
law 2815
subst 2814 1514 282 1522 2816
= 2810 1526
refl 2809
law 2819
subst 2818 1151 429 1160 2820
subst 2811 2812 446 2817 2821
* 461 1
+ 1173 1535
= 2823 2824
* 1951 1
* 1817 1
+ 2827 56
= 2826 2828
all 2829
spec 77 429 308
spec 2830 282 2831
spec 2825 51 2832
subst 2808 2809 446 2822 2833
refl 2805
law 2835
subst 2807 2800 446 2834 2836
+ 1 2802
= 2803 2838
refl 2801
law 2840
subst 2839 1150 428 1166 2841
subst 2804 2805 447 2837 2842
* 462 1
+ 1172 2823
= 2844 2845
spec 1182 446 1183
spec 2846 51 2847
subst 2799 2801 447 2843 2848
refl 2796
law 2850
subst 2798 2791 447 2849 2851
+ 1 2793
= 2794 2853
refl 2792
law 2855
subst 2854 52 1 1240 2856
subst 2795 2796 1681 2852 2857
* 1687 1
+ 56 2844
= 2859 2860
spec 76 447 1248
spec 2861 51 2862
subst 2790 2792 1681 2858 2863
= 2566 52
refl 2521
law 2866
subst 2865 289 1681 2348 2867
subst 2787 2788 1681 2864 2868
refl 2523
law 2870
subst 2786 2521 1681 2869 2871
subst 2766 2770 2767 2784 2872
subst 2766 2767 1681 2769 2873
refl 2763
law 2875
subst 2765 2523 1681 2874 2876
+ 1 2568
= 2569 2878
= 2565 1
+ 0 1430
spec 3 1430 308
+ 0 349
+ 0 385
= 2884 2
refl 2883
law 2886
subst 2885 349 1430 2268 2887
+ 1 385
= 2565 2889
refl 2520
law 2891
subst 2890 350 0 2206 2892
subst 2880 2883 2881 2888 2893
subst 2880 2881 1430 2882 2894
subst 2879 2520 1430 2895 2572
subst 2721 2763 2722 2877 2896
subst 2721 2722 2581 2762 2897
refl 2718
law 2899
subst 2720 2524 2581 2898 2900
+ 1 2569
= 2577 2902
refl 2562
law 2904
subst 2903 315 1027 1105 2905
subst 2579 2718 2582 2901 2906
subst 2579 2582 440 2717 2907
subst 2578 2562 440 2908 2905
+ 425 1778
+ 424 2910
+ 831 2911
+ 428 1784
+ 457 2913
+ 838 2914
= 2915 1
+ 830 2911
+ 1 2917
+ 837 2914
+ 5 2919
= 2920 8
= 2919 1
+ 829 2911
+ 423 2923
+ 836 2914
+ 426 2925
= 2926 497
= 2925 1
+ 425 435
+ 424 2929
+ 426 2930
+ 428 2590
+ 457 2932
+ 458 2933
= 2934 1
+ 426 2929
+ 424 2936
+ 458 2932
+ 457 2938
= 2939 504
spec 2011 435 2012
refl 2937
law 2942
subst 2940 2936 437 2941 2943
spec 2019 2929 2020
subst 2935 2937 438 2944 2945
+ 828 2911
+ 426 2947
+ 835 2914
+ 458 2949
= 2950 513
= 2949 1
+ 425 1700
+ 424 2953
+ 428 2954
+ 428 1706
+ 457 2956
+ 459 2957
= 2958 1
+ 428 2953
+ 424 2960
+ 459 2956
+ 457 2962
= 2963 504
= 2962 1
+ 425 1731
+ 428 1733
= 2967 511
refl 2966
law 2969
subst 2968 1731 435 1740 2970
spec 1754 1700 1755
subst 2965 2966 2929 2971 2972
refl 2961
law 2974
subst 2964 2960 2929 2973 2975
spec 1763 2953 1764
subst 2959 2961 2930 2976 2977
+ 429 2911
+ 428 2979
+ 460 2914
+ 459 2981
= 2982 619
= 2981 1
+ 429 2910
+ 424 2985
+ 460 2913
+ 457 2987
= 2988 504
= 2987 1
+ 425 1809
+ 428 1811
= 2992 511
refl 2991
law 2994
subst 2993 1809 1700 1825 2995
spec 1840 1778 1841
subst 2990 2991 2953 2996 2997
refl 2986
law 2999
subst 2989 2985 2953 2998 3000
spec 1849 2910 1850
subst 2984 2986 2954 3001 3002
refl 2980
law 3004
subst 2983 2979 2954 3003 3005
spec 1315 2911 1320
subst 2952 2980 2955 3006 3007
subst 2952 2955 2930 2978 3008
refl 2948
law 3010
subst 2951 2947 2930 3009 3011
spec 1329 2911 1334
subst 2928 2948 2931 3012 3013
subst 2928 2931 438 2946 3014
refl 2924
law 3016
subst 2927 2923 438 3015 3017
spec 1343 2911 1348
subst 2922 2924 439 3018 3019
refl 2918
law 3021
subst 2921 2917 439 3020 3022
+ 5 1341
= 1022 3024
spec 22 830 1976
spec 3025 2911 3026
subst 2916 2918 440 3023 3027
+ 831 2529
+ 838 2559
= 3030 1022
= 2559 1
+ 827 445
+ 834 456
= 3034 1
+ 826 445
+ 424 3036
+ 833 456
+ 457 3038
= 3039 504
= 3038 1
+ 425 1886
+ 428 1888
= 3043 511
refl 3042
law 3045
subst 3044 1886 1778 1921 3046
spec 988 445 994
subst 3041 3042 2910 3047 3048
refl 3037
law 3050
subst 3040 3036 2910 3049 3051
spec 1003 445 1009
subst 3035 3037 2911 3052 3053
+ 827 2528
+ 834 2558
= 3056 1001
= 2558 1
+ 445 0
add0 445
law 3060
+ 445 2527
+ 456 2557
= 3063 810
= 2557 1
* 1681 0
mul0 1681
law 3067
= 2557 1031
refl 2527
law 3070
subst 3069 289 1681 2348 3071
subst 3065 3066 0 3068 3072
refl 3062
law 3074
subst 3064 2527 0 3073 3075
+ 1 2557
= 2558 3077
= 2556 1
* 445 51
* 456 51
= 3081 1
* 444 51
+ 2113 3083
* 455 51
+ 2114 3085
= 3086 1
+ 427 3083
+ 430 3085
= 3089 515
= 3085 1
+ 2114 2225
+ 2116 1514
= 3093 1
+ 430 2225
+ 454 1514
= 3096 519
refl 3095
law 3098
subst 3097 2225 290 2232 3099
= 3093 2236
refl 3092
law 3102
subst 3101 2114 430 2122 3103
subst 3094 3095 444 3100 3104
* 455 1
+ 2135 2243
= 3106 3107
* 798 1
* 625 1
+ 3110 56
= 3109 3111
all 3112
spec 77 430 308
spec 3113 290 3114
spec 3108 51 3115
subst 3091 3092 444 3105 3116
refl 3088
law 3118
subst 3090 3083 444 3117 3119
+ 1 3085
= 3086 3121
refl 3084
law 3123
subst 3122 2113 427 2128 3124
subst 3087 3088 445 3120 3125
* 456 1
+ 2134 3106
= 3127 3128
spec 2141 444 2142
spec 3129 51 3130
subst 3082 3084 445 3126 3131
= 2556 52
refl 2526
law 3134
subst 3133 294 445 1674 3135
subst 3079 3080 445 3132 3136
refl 2528
law 3138
subst 3078 2526 445 3137 3139
subst 3058 3062 3059 3076 3140
subst 3058 3059 445 3061 3141
refl 3055
law 3143
subst 3057 2528 445 3142 3144
+ 1 2558
= 2559 3146
= 2555 1
+ 0 827
spec 3 827 308
+ 0 338
+ 0 409
= 3152 2
refl 3151
law 3154
subst 3153 338 827 1620 3155
+ 1 409
= 2555 3157
refl 2525
law 3159
subst 3158 343 0 1492 3160
subst 3148 3151 3149 3156 3161
subst 3148 3149 827 3150 3162
refl 2529
law 3164
subst 3147 2525 827 3163 3165
subst 3032 3055 3033 3145 3166
subst 3032 3033 2911 3054 3167
refl 3029
law 3169
subst 3031 2529 2911 3168 3170
+ 1 2559
= 2560 3172
refl 2531
law 3174
subst 3173 312 831 1406 3175
subst 2561 3029 2912 3171 3176
subst 2561 2912 440 3028 3177
subst 2561 440 2562 2909 3178
subst 2561 2562 2532 2576 3179
mp 2533 2554 3180
intro 3181
+ 52 2567
+ 2565 3183
+ 2556 1031
+ 2555 3185
= 3184 3186
= 1 360
subst 3188 289 294 308 2346
+ 1031 385
+ 2556 2567
+ 3190 3191
+ 410 52
+ 3193 3191
= 3192 3194
+ 343 349
+ 2526 2522
+ 3196 3197
refl 3198
law 3199
subst 3195 342 337 2372 3200
subst 3187 294 289 3189 3201
mp 2530 3182 3202
mp 316 2519 3203
intro 3204
mp 2518 308 3205
intro 3206
gen 3207
mp 297 308 3208
intro 3209
dne 3210
mp 319 2513 3211
intro 3212
mp 306 2495 3213
intro 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
intro 3225
= 17 1
imp 3227 80
= 237 5
imp 3229 80
all 3230
imp 3231 80
imp 3228 3232
imp 112 3233
spec 189 5 308
spec 3234 1 3235
mp 99 3236 308
+ 427 242
s 3238
+ 3239 1
= 3240 5
imp 3241 80
all 3242
imp 3243 80
= 243 1
imp 3245 80
imp 3244 3246
spec 168 225 308
spec 3247 228 3248
mp 269 3249 308
* 1 118
+ 3251 223
+ 245 226
= 3252 3253
= 1 17
refl 5
law 3256
subst 3255 5 1 308 3257
+ 226 224
refl 3259
law 3260
subst 3254 1 5 3258 3261
mp 229 3250 3262
intro 3263
mp 166 3237 3264
intro 3265
s 118
+ 3267 1
= 3268 283
imp 3269 80
all 3270
imp 3271 80
+ 427 245
+ 3273 1
* 103 118
+ 423 3275
= 3274 3276
imp 3277 80
all 3278
imp 3279 80
imp 3280 112
imp 3272 3281
+ 1457 1
= 3283 1571
imp 3284 80
all 3285
imp 3286 80
imp 3287 99
imp 2395 3288
all 3289
= 237 290
imp 3291 80
all 3292
imp 3293 80
+ 457 223
+ 3295 1
+ 2409 246
= 3296 3297
imp 3298 80
all 3299
imp 3300 80
imp 3301 99
imp 3294 3302
all 3303
all 3304
spec 262 103 308
spec 3305 17 3306
spec 3290 5 3307
spec 3282 1 3308
mp 241 3309 308
= 244 264
imp 3311 80
all 3312
imp 3313 80
+ 3238 1
= 3315 3239
imp 3316 80
all 3317
imp 3318 80
= 3315 5
imp 3320 80
all 3321
imp 3322 80
imp 3244 3323
imp 3319 3324
+ 1047 1
= 3326 17
imp 3327 80
all 3328
imp 3329 80
= 3326 5
imp 3331 80
all 3332
imp 3333 80
imp 99 3334
imp 3330 3335
all 3336
s 225
spec 116 225 308
spec 3337 3338 3339
spec 3325 228 3340
spec 93 225 308
mp 3314 3341 3342
mp 269 3343 308
mp 251 3310 3344
mp 99 3266 3345
intro 3346
intro 3347
gen 3348
gen 3349
gen 3350
gen 3351
mp 281 3226 3352
intro 3353
imp 229 80
imp 3246 3244
imp 3323 3356
spec 189 225 308
spec 3357 228 3358
mp 251 3359 308
imp 3232 3228
spec 168 5 308
spec 3361 1 3362
mp 165 3363 308
= 118 103
imp 3365 80
+ 242 226
+ 3251 246
= 3367 3368
imp 3369 3227
imp 3366 3370
= 283 118
imp 3372 80
+ 423 3251
* 1 283
+ 3375 245
= 3374 3376
imp 3377 95
imp 3373 3378
all 3379
= 285 17
imp 3381 80
+ 424 224
+ 1466 227
= 3383 3384
imp 3385 95
imp 3382 3386
all 3387
all 3388
spec 234 103 308
spec 3389 17 3390
spec 3380 5 3391
spec 3371 1 3392
mp 222 3393 308
mp 229 3394 308
mp 95 3364 3395
intro 3396
mp 3355 3360 3397
intro 3398
imp 112 3280
imp 3272 3400
imp 99 3287
imp 2395 3402
all 3403
imp 99 3301
imp 3294 3405
all 3406
all 3407
spec 256 103 308
spec 3408 17 3409
spec 3404 5 3410
spec 3401 1 3411
mp 241 3412 308
= 25 147
imp 3414 80
all 3415
imp 3416 80
= 104 236
imp 3418 80
all 3419
imp 3420 80
imp 3232 112
imp 3421 3422
= 119 17
imp 3424 80
all 3425
imp 3426 80
= 119 5
imp 3428 80
all 3429
imp 3430 80
imp 99 3431
imp 3427 3432
all 3433
spec 116 5 308
spec 3434 6 3435
spec 3423 1 3436
spec 93 5 308
mp 3417 3437 3438
mp 165 3439 308
mp 99 3413 3440
mp 251 3399 3441
intro 3442
= 17 103
= 3268 5
imp 3445 80
all 3446
imp 3447 80
= 103 1
imp 3449 80
imp 3448 3450
spec 168 17 308
spec 3451 103 3452
mp 241 3453 308
= 1 118
refl 103
law 3456
subst 3455 103 17 308 3457
mp 3444 3454 3458
intro 3459
mp 222 3443 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
gen 3466
mp 275 3354 3467
intro 3468
+ 103 172
= 3470 118
+ 246 223
+ 199 3472
= 3473 243
+ 200 3472
= 3475 247
+ 3275 242
+ 210 3477
+ 3478 1
+ 212 3477
= 3479 3480
imp 3481 80
all 3482
imp 3483 80
* 118 6
+ 3485 1
= 3486 210
imp 3487 80
all 3488
imp 3489 80
imp 3490 123
* 283 6
+ 3492 1
= 3493 212
imp 3494 80
all 3495
imp 3496 80
+ 283 1
= 3498 17
imp 3499 80
all 3500
imp 3501 80
imp 3497 3502
all 3503
spec 219 17 308
spec 3504 5 3505
spec 3491 1 3506
mp 216 3507 308
intro 3508
* 118 147
+ 3510 5
+ 3511 1
* 103 147
+ 3513 5
= 3512 3514
imp 3515 80
all 3516
imp 3517 80
+ 3510 1
= 3519 3513
imp 3520 80
all 3521
imp 3522 80
imp 3518 3523
* 283 236
+ 3525 5
+ 3526 1
= 3527 18
imp 3528 80
all 3529
imp 3530 80
+ 3525 1
= 3532 17
imp 3533 80
all 3534
imp 3535 80
imp 3531 3536
all 3537
spec 145 199 308
spec 3538 200 3539
spec 3524 3472 3540
mp 3484 3541 308
mp 216 3509 3542
intro 3543
+ 429 427
+ 3513 3545
= 8 3546
imp 3547 80
all 3548
imp 3549 80
= 1 3478
refl 3473
law 3552
subst 3551 3473 243 308 3553
= 1 3480
refl 3475
law 3556
subst 3555 3475 247 308 3557
subst 3334 247 3475 3558 308
subst 3550 243 3473 3554 3559
mp 3484 3544 3560
intro 3561
+ 67 3275
= 3480 3563
+ 118 6
= 1 3565
refl 3470
law 3567
subst 3566 3470 118 308 3568
subst 2463 118 3470 3569 2471
= 3480 1
+ 223 246
+ 5 3572
+ 61 3573
* 5 3470
+ 3575 246
* 17 3565
+ 3577 3275
= 1 3578
= 3578 1
+ 5 223
+ 61 3581
+ 3582 246
+ 17 242
+ 227 3584
+ 3585 3275
= 3586 1
+ 3581 246
+ 61 3588
+ 3584 3275
+ 227 3590
+ 227 1
= 3591 3592
+ 3584 1
+ 242 1
+ 17 3595
= 3594 3596
+ 103 8
= 138 3598
all 3599
spec 23 5 308
spec 3600 223 3601
spec 3597 246 3602
refl 3589
law 3604
subst 3593 3588 3573 3603 3605
+ 3585 1
+ 227 3594
= 3607 3608
+ 246 5
+ 3610 1
+ 246 8
= 3611 3612
all 3613
spec 23 61 308
spec 3614 3581 3615
spec 3609 246 3616
subst 3587 3589 3574 3606 3617
+ 1 3275
= 3578 3619
= 3577 1
+ 51 2417
* 5 3622
+ 51 301
* 17 3624
= 3625 1
+ 61 223
+ 5 3627
+ 17 3592
+ 227 25
= 3629 3630
+ 5 104
= 3598 3632
all 3633
spec 34 5 308
spec 3634 61 3635
spec 3631 223 3636
* 5 2417
+ 1121 3638
* 17 51
* 17 301
+ 3640 3641
= 3642 1
+ 5 3638
+ 17 3641
= 3645 25
= 3641 1
+ 56 223
+ 66 242
+ 1 242
= 3649 3650
= 67 224
spec 63 5 308
spec 3652 1 3653
refl 3648
law 3655
subst 3651 56 61 3654 3656
* 103 8
+ 126 1073
= 3658 3659
all 3660
spec 71 5 308
spec 3661 1 3662
spec 69 103 3663
subst 3647 3648 3627 3657 3664
refl 3644
law 3666
subst 3646 3638 3627 3665 3667
+ 1 3641
= 3642 3669
spec 53 5 308
refl 3639
law 3672
subst 3670 1121 5 3671 3673
subst 3643 3644 3628 3668 3674
+ 51 1
* 17 3676
+ 3640 67
= 3677 3678
spec 3661 51 3662
spec 3679 2417 3680
subst 3626 3639 3628 3675 3681
subst 3626 3628 3582 3637 3682
= 3577 67
= 3565 1
+ 103 3676
+ 51 5
+ 118 3687
= 3688 1
+ 51 104
+ 51 1077
= 3691 3676
+ 1 118
= 119 3693
spec 15 103 308
spec 3694 1 3695
refl 3690
law 3697
subst 3692 104 2417 3696 3698
+ 118 3676
+ 51 119
= 3700 3701
+ 283 8
+ 5 3498
= 3703 3704
all 3705
spec 34 103 308
spec 3706 51 3707
spec 3702 1 3708
subst 3689 3690 3622 3699 3709
= 3565 119
= 6 1
+ 1 51
spec 15 1 308
spec 14 51 3714
+ 5 51
= 1 3716
= 3716 1
+ 1 0
s 3719
+ 5 0
s 3721
= 3722 172
add0 1
law 3724
refl 3720
law 3726
subst 3723 3719 1 3725 3727
addS 1 0
law 3729
subst 3718 3720 172 3728 3730
refl 3713
law 3732
subst 3717 3713 172 3731 3733
subst 3712 3713 3676 3715 3734
subst 3711 172 3676 3735 3568
subst 3685 3686 3622 3710 3736
refl 3575
law 3738
subst 3684 3470 3622 3737 3739
subst 3621 3623 3582 3683 3740
refl 3576
law 3742
subst 3620 3575 3582 3741 3743
subst 3580 3583 3574 3618 3744
subst 3579 3576 3574 3745 3743
+ 61 5
+ 3747 3572
+ 227 17
+ 3749 1
= 3750 3630
spec 3614 5 3615
spec 3751 3572 3752
+ 3747 3472
+ 3749 3477
= 3755 3750
+ 3275 1
= 3757 3619
spec 15 246 308
spec 3758 223 3759
refl 3754
law 3761
subst 3756 3472 3572 3760 3762
+ 1 3477
= 3480 3764
= 212 1
* 5 3676
* 17 3687
= 3768 1
+ 5 61
= 25 42
spec 15 5 308
spec 3771 61 3772
+ 1121 56
+ 3640 66
= 3775 1
+ 5 56
+ 17 66
= 3778 25
refl 3777
law 3780
subst 3779 56 61 3654 3781
+ 1 66
= 3775 3783
refl 3774
law 3785
subst 3784 1121 5 3671 3786
subst 3776 3777 3770 3782 3787
spec 3679 1 3680
subst 3769 3774 3770 3788 3789
subst 3769 3770 3747 3773 3790
= 212 67
refl 200
law 3793
subst 3792 172 3676 3735 3794
subst 3766 3767 3747 3791 3795
subst 3765 200 3747 3796 3557
subst 3571 3754 3748 3763 3797
subst 3571 3748 3574 3753 3798
subst 3571 3574 3576 3746 3799
subst 3564 3470 118 3570 3800
mp 3476 3562 3801
intro 3802
+ 1073 242
= 3478 3804
= 3478 1
+ 17 246
+ 223 3807
+ 224 3808
* 17 3470
+ 3810 223
* 103 3565
+ 3812 242
= 1 3813
= 3813 1
+ 224 3807
+ 3816 223
+ 103 3275
+ 223 3818
+ 3819 242
= 3820 1
+ 3807 223
+ 224 3822
+ 3818 242
+ 223 3824
+ 223 1
= 3825 3826
= 3824 1
+ 17 3572
+ 103 3595
+ 242 104
= 3830 3831
+ 118 8
+ 5 119
= 3833 3834
all 3835
spec 34 17 308
spec 3836 223 3837
spec 3832 246 3838
+ 17 3472
+ 103 3477
= 3841 104
refl 3840
law 3843
subst 3842 3472 3572 3760 3844
+ 3818 1
+ 103 3757
= 3846 3847
+ 1077 1
= 3849 3833
all 3850
spec 23 17 308
spec 3851 246 3852
spec 3848 223 3853
subst 3828 3840 3829 3845 3854
subst 3828 3829 3808 3839 3855
refl 3823
law 3857
subst 3827 3822 3808 3856 3858
+ 3819 1
+ 223 3846
= 3860 3861
+ 242 5
+ 3863 1
+ 242 8
= 3864 3865
all 3866
spec 23 224 308
spec 3867 3807 3868
spec 3862 223 3869
subst 3821 3823 3809 3859 3870
= 3813 3650
= 3812 1
* 17 3622
* 103 3624
= 3875 1
+ 224 246
+ 17 3877
+ 103 3826
+ 223 104
= 3879 3880
spec 3836 224 3837
spec 3881 246 3882
* 17 2417
+ 3640 3884
* 103 51
* 103 301
+ 3886 3887
= 3888 1
+ 17 3884
+ 103 3887
= 3891 104
= 3887 1
+ 67 246
+ 126 3275
= 3895 3619
= 1073 226
spec 63 17 308
spec 3897 1 3898
refl 3894
law 3900
subst 3896 67 224 3899 3901
* 118 8
* 118 5
+ 3904 1074
= 3903 3905
all 3906
spec 71 17 308
spec 3907 1 3908
spec 3660 103 3909
subst 3893 3894 3877 3902 3910
refl 3890
law 3912
subst 3892 3884 3877 3911 3913
+ 1 3887
= 3888 3915
spec 53 17 308
refl 3885
law 3918
subst 3916 3640 17 3917 3919
subst 3889 3890 3878 3914 3920
* 103 3676
+ 3886 1073
= 3922 3923
spec 3907 51 3908
spec 3924 2417 3925
subst 3876 3885 3878 3921 3926
subst 3876 3878 3816 3883 3927
= 3812 1073
refl 3810
law 3930
subst 3929 3470 3622 3737 3931
subst 3873 3874 3816 3928 3932
refl 3811
law 3934
subst 3872 3810 3816 3933 3935
subst 3815 3817 3809 3871 3936
subst 3814 3811 3809 3937 3935
+ 224 17
+ 3939 3572
+ 223 103
+ 242 3275
+ 3941 3942
= 3943 1
+ 224 3829
+ 103 3942
+ 223 3946
= 3947 3826
refl 3945
law 3949
subst 3948 3829 3808 3839 3950
+ 3941 1
= 3952 3880
spec 3867 17 3868
spec 3953 3572 3954
subst 3944 3945 3809 3951 3955
+ 3939 3472
+ 3941 3477
= 3958 3952
refl 3957
law 3960
subst 3959 3472 3572 3760 3961
= 3478 3764
= 210 1
* 103 3687
= 3965 1
+ 17 224
= 104 2417
spec 15 17 308
spec 3968 224 3969
+ 3886 126
= 3971 1
+ 17 67
+ 103 126
= 3974 104
refl 3973
law 3976
subst 3975 67 224 3899 3977
+ 1 126
= 3971 3979
refl 3678
law 3981
subst 3980 3640 17 3917 3982
subst 3972 3973 3967 3978 3983
spec 3924 1 3925
subst 3966 3678 3967 3984 3985
subst 3966 3967 3939 3970 3986
= 210 1073
refl 199
law 3989
subst 3988 172 3676 3735 3990
subst 3964 3677 3939 3987 3991
subst 3963 199 3939 3992 3553
subst 3806 3957 3940 3962 3993
subst 3806 3940 3809 3956 3994
subst 3806 3809 3811 3938 3995
subst 3805 3470 118 3570 3996
mp 3474 3803 3997
intro 3998
+ 3267 5
= 1 4000
= 4000 1
+ 51 103
+ 4003 1
+ 51 118
+ 4005 5
= 4006 1
+ 4005 1
= 4008 3701
+ 3687 1
+ 51 8
= 4010 4011
all 4012
spec 23 51 308
spec 4013 103 4014
spec 4009 1 4015
subst 4007 3690 3622 3699 4016
= 4000 13
= 3267 1
+ 103 51
spec 3694 51 3695
+ 118 51
= 1 4022
= 4022 1
+ 103 0
s 4025
+ 118 0
s 4027
= 4028 172
add0 103
law 4030
refl 4026
law 4032
subst 4029 4025 103 4031 4033
addS 103 0
law 4035
subst 4024 4026 236 4034 4036
refl 4020
law 4038
subst 4023 4020 236 4037 4039
subst 4019 4020 4003 4021 4040
refl 237
law 4042
subst 4018 236 4003 4041 4043
subst 4002 4004 3622 4017 4044
subst 4001 237 3622 4045 4043
subst 3685 3622 237 4046 3737
subst 3685 237 118 308 4047
mp 3471 3999 4048
mp 108 308 4049
intro 4050
gen 4051
mp 240 308 4052
intro 4053
dne 4054
intro 4055
intro 4056
gen 4057
gen 4058
gen 4059
gen 4060
mp 263 3469 4061
intro 4062
+ 425 3275
= 3315 4064
imp 4065 80
all 4066
imp 4067 80
= 3326 828
imp 4069 80
all 4070
imp 4071 80
* 1 6
+ 3238 4073
= 4074 4064
spec 4070 4073 308
+ 1074 427
* 5 147
+ 4077 4078
+ 1073 429
= 4079 4080
+ 283 147
= 1 4082
refl 3565
law 4084
subst 4083 3565 283 308 4085
subst 2480 283 3565 4086 2487
* 118 4082
+ 4088 3375
+ 4089 4078
* 1 4082
+ 4091 429
= 4090 4092
= 1 103
= 1 1077
refl 104
law 4096
subst 4095 104 17 308 4097
refl 17
law 4099
subst 4094 17 104 4098 4100
* 1077 283
+ 4088 4102
+ 4103 4078
= 4104 1
+ 3275 3275
+ 103 4106
+ 223 4107
+ 3251 4108
+ 61 4109
+ 1 4110
* 104 3565
+ 4112 3275
* 1077 4082
+ 4114 429
= 1 4115
= 4115 1
+ 3251 3819
+ 61 4118
+ 1 4119
+ 4120 3275
+ 118 429
+ 242 4122
+ 423 4123
+ 227 4124
+ 5 4125
+ 4126 429
= 4127 1
+ 4119 3275
+ 1 4129
+ 4125 429
+ 5 4131
= 4132 8
= 4131 1
+ 4118 3275
+ 61 4135
+ 4124 429
+ 227 4137
= 4138 3592
= 4137 1
+ 3819 3275
+ 3251 4141
+ 4123 429
+ 423 4143
+ 423 1
= 4144 4145
= 4143 1
+ 3818 3275
+ 223 4148
+ 4122 429
+ 242 4150
= 4151 3595
+ 4122 1
+ 118 1301
= 4153 4154
+ 283 5
+ 4156 1
= 4157 3703
all 4158
spec 23 103 308
spec 4159 3275 4160
spec 4155 3275 4161
refl 4149
law 4163
subst 4152 4148 4107 4162 4164
+ 4123 1
+ 242 4153
= 4166 4167
+ 427 5
+ 4169 1
+ 427 8
= 4170 4171
all 4172
spec 23 223 308
spec 4173 3818 4174
spec 4168 3275 4175
subst 4147 4149 4108 4165 4176
refl 4142
law 4178
subst 4146 4141 4108 4177 4179
+ 4124 1
+ 423 4166
= 4181 4182
+ 426 5
+ 4184 1
= 4185 1259
all 4186
spec 23 3251 308
spec 4187 3819 4188
spec 4183 3275 4189
subst 4140 4142 4109 4180 4190
refl 4136
law 4192
subst 4139 4135 4109 4191 4193
+ 4125 1
+ 227 4181
= 4195 4196
spec 3614 4118 3615
spec 4197 3275 4198
subst 4134 4136 4110 4194 4199
refl 4130
law 4201
subst 4133 4129 4110 4200 4202
+ 4126 1
+ 5 4195
= 4204 4205
spec 22 4119 1976
spec 4206 3275 4207
subst 4128 4130 4111 4203 4208
= 4115 1291
= 4114 1
* 2417 3624
+ 51 391
* 301 4213
= 4214 1
+ 61 3251
+ 1 4216
+ 4217 3819
+ 227 423
+ 5 4219
+ 4220 4123
= 4221 1
+ 4216 3819
+ 1 4223
+ 4219 4123
+ 5 4225
= 4226 8
+ 4219 1
+ 227 4145
= 4228 4229
spec 3614 3251 3615
spec 4230 3819 4231
refl 4224
law 4233
subst 4227 4223 4119 4232 4234
+ 4220 1
+ 5 4228
= 4236 4237
spec 22 4216 1976
spec 4238 3819 4239
subst 4222 4224 4120 4235 4240
* 1 3624
+ 4242 3875
* 5 4213
* 118 4213
+ 4244 4245
= 4246 1
+ 4217 3875
+ 4220 4245
= 4249 4236
= 4245 1
+ 223 3275
+ 103 4252
+ 118 3595
+ 242 119
= 4254 4255
spec 3706 223 3707
spec 4256 3275 4257
* 118 51
* 118 391
+ 4259 4260
= 4261 1
+ 118 4260
= 4263 119
= 4260 1
+ 124 429
= 4266 1291
= 1074 3251
spec 63 103 308
spec 4268 5 4269
refl 3895
law 4271
subst 4267 126 223 4270 4272
* 118 25
+ 124 1074
= 4274 4275
* 283 8
+ 340 1091
= 4277 4278
all 4279
spec 71 103 308
spec 4280 5 4281
spec 4276 118 4282
subst 4265 3895 4252 4273 4283
refl 3891
law 4285
subst 4264 3887 4252 4284 4286
+ 1 4260
= 4261 4288
spec 53 103 308
refl 3888
law 4291
subst 4289 3886 103 4290 4292
subst 4262 3891 4253 4287 4293
* 118 3676
+ 4259 1074
= 4295 4296
spec 4280 51 4281
spec 4297 301 4298
subst 4251 3888 4253 4294 4299
subst 4251 4253 3819 4258 4300
refl 4248
law 4302
subst 4250 3875 3819 4301 4303
+ 1 4245
= 4246 4305
= 4244 1
* 1 301
+ 52 4308
* 5 391
+ 1121 4310
= 4311 1
+ 1 4308
+ 5 4310
= 4314 8
* 5 25
+ 227 56
= 4316 4317
spec 71 1 308
spec 70 5 4319
spec 4318 118 4320
refl 4313
law 4322
subst 4315 4308 4216 4321 4323
+ 1 4310
= 4311 4325
refl 4309
law 4327
subst 4326 52 1 1240 4328
subst 4312 4313 4217 4324 4329
= 3767 3774
spec 70 51 4319
spec 4331 301 4332
subst 4307 4309 4217 4330 4333
refl 4243
law 4335
subst 4306 4242 4217 4334 4336
subst 4247 4248 4218 4304 4337
* 301 1
+ 56 1074
= 4339 4340
spec 76 103 1248
spec 4341 3624 4342
subst 4215 4243 4218 4338 4343
subst 4215 4218 4120 4241 4344
* 2417 3565
* 301 4082
= 4347 4339
= 4082 1
+ 51 17
+ 283 4350
= 4351 1
+ 283 17
+ 51 4353
= 4354 3676
+ 1 283
= 3498 4356
spec 15 118 308
spec 4357 5 4358
refl 3691
law 4360
subst 4355 1077 301 4359 4361
+ 283 3676
+ 51 3498
= 4363 4364
+ 285 8
+ 285 1
+ 5 4367
= 4366 4368
all 4369
spec 34 118 308
spec 4370 51 4371
spec 4365 5 4372
subst 4352 3691 3624 4362 4373
= 4082 3498
= 147 1
spec 3771 51 3772
+ 17 51
= 1 4378
= 4378 1
+ 17 0
s 4381
= 4382 172
add0 5
law 4384
refl 3722
law 4386
subst 4383 3721 5 4385 4387
addS 5 0
law 4389
subst 4380 3722 6 4388 4390
refl 3716
law 4392
subst 4379 3716 6 4391 4393
subst 4376 3716 3687 4377 4394
subst 4375 6 3687 4395 4085
subst 4349 3688 3624 4374 4396
refl 4346
law 4398
subst 4348 3565 3624 4397 4399
= 4114 4091
refl 4112
law 4402
subst 4401 104 2417 3696 4403
subst 4211 4346 4212 4400 4404
subst 4211 4212 4120 4345 4405
refl 4113
law 4407
subst 4210 4112 4120 4406 4408
subst 4117 4121 4111 4209 4409
subst 4116 4113 4111 4410 4408
+ 1 61
+ 4109 4412
+ 429 429
+ 118 4414
+ 242 4415
+ 423 4416
+ 5 227
+ 4417 4418
= 4419 1
+ 61 4108
+ 1 4421
+ 3251 4422
+ 227 4416
+ 5 4424
+ 423 4425
= 4426 1
+ 3251 4421
+ 1 4428
+ 423 4424
+ 5 4430
= 4431 8
+ 423 3592
= 4433 4229
all 1261
spec 34 3251 308
spec 4435 61 4436
spec 4434 4108 4437
refl 4429
law 4439
subst 4432 4428 4110 4438 4440
+ 423 8
+ 5 4145
= 4442 4443
spec 4435 1 4436
spec 4444 4421 4445
subst 4427 4429 4111 4441 4446
+ 4108 4412
+ 3251 4448
+ 4416 4418
+ 423 4450
= 4451 4145
= 4450 1
+ 61 4107
+ 1 4454
+ 223 4455
+ 227 4415
+ 5 4457
+ 242 4458
= 4459 1
+ 223 4454
+ 1 4461
+ 242 4457
+ 5 4463
= 4464 8
+ 242 3592
+ 227 3595
= 4466 4467
+ 427 1
+ 5 4469
= 4171 4470
all 4471
spec 34 223 308
spec 4472 61 4473
spec 4468 4107 4474
refl 4462
law 4476
subst 4465 4461 4421 4475 4477
+ 5 3595
= 3865 4479
spec 4472 1 4473
spec 4480 4454 4481
subst 4460 4462 4422 4478 4482
+ 4107 4412
+ 223 4484
+ 4415 4418
+ 242 4486
= 4487 3595
= 4486 1
+ 61 4106
+ 1 4490
+ 103 4491
+ 227 4414
+ 5 4493
+ 118 4494
= 4495 1
+ 103 4490
+ 1 4497
+ 118 4493
+ 5 4499
= 4500 8
+ 118 3592
+ 227 119
= 4502 4503
spec 3706 61 3707
spec 4504 4106 4505
refl 4498
law 4507
subst 4501 4497 4454 4506 4508
spec 3706 1 3707
spec 3835 4490 4510
subst 4496 4498 4455 4509 4511
+ 4106 4412
+ 103 4513
+ 4414 4418
+ 118 4515
= 4516 119
= 4515 1
+ 61 3275
+ 1 4519
+ 3275 4520
+ 227 429
+ 5 4522
+ 429 4523
= 4524 1
+ 3275 4519
+ 1 4526
+ 429 4522
+ 5 4528
= 4529 8
+ 429 3592
+ 227 1301
= 4531 4532
all 2300
spec 34 3275 308
spec 4534 61 4535
spec 4533 3275 4536
refl 4527
law 4538
subst 4530 4526 4490 4537 4539
+ 429 8
+ 5 1301
= 4541 4542
spec 4534 1 4535
spec 4543 4519 4544
subst 4525 4527 4491 4540 4545
+ 3275 4412
+ 3275 4547
+ 429 4418
+ 429 4549
= 4550 1301
= 4549 1
+ 3275 61
+ 1 4553
+ 429 227
+ 5 4555
= 4556 8
= 1301 1291
spec 15 3275 308
spec 4558 61 4559
refl 4554
law 4561
subst 4557 4553 4519 4560 4562
spec 4543 61 4544
subst 4552 4554 4520 4563 4564
refl 4548
law 4566
subst 4551 4547 4520 4565 4567
+ 4414 1
+ 429 1301
= 4569 4570
+ 1303 1
= 4572 2298
all 4573
spec 23 3275 308
spec 4574 3275 4575
spec 4571 4412 4576
subst 4518 4548 4521 4568 4577
subst 4518 4521 4491 4546 4578
refl 4514
law 4580
subst 4517 4513 4491 4579 4581
+ 4415 1
+ 118 4569
= 4583 4584
spec 4159 4106 4160
spec 4585 4412 4586
subst 4489 4514 4492 4582 4587
subst 4489 4492 4455 4512 4588
refl 4485
law 4590
subst 4488 4484 4455 4589 4591
+ 4416 1
+ 242 4583
= 4593 4594
spec 4173 4107 4174
spec 4595 4412 4596
subst 4453 4485 4456 4592 4597
subst 4453 4456 4422 4483 4598
refl 4449
law 4600
subst 4452 4448 4422 4599 4601
+ 4417 1
+ 423 4593
= 4603 4604
spec 4187 4108 4188
spec 4605 4412 4606
subst 4420 4449 4423 4602 4607
subst 4420 4423 4111 4447 4608
+ 4109 4073
+ 4417 4078
= 4611 4603
= 4078 1
* 1 3687
* 5 4350
= 4615 1
+ 52 61
+ 1121 227
+ 1 227
= 4618 4619
refl 4617
law 4621
subst 4620 52 1 1240 4622
spec 4331 5 4332
subst 4616 4617 4412 4623 4624
= 4078 56
refl 4073
law 4627
subst 4626 6 3687 4395 4628
subst 4613 4614 4412 4625 4629
refl 4610
law 4631
subst 4612 4073 4412 4630 4632
+ 1 4078
= 4104 4634
* 104 118
+ 3812 4636
= 4103 1
+ 3251 3275
+ 3819 4639
+ 4123 1355
= 4641 1
+ 3251 4107
+ 223 4643
+ 242 4145
+ 423 3595
= 4645 4646
spec 4472 3251 4473
spec 4647 4107 4648
+ 3818 4639
+ 223 4650
+ 4122 1355
+ 242 4652
= 4653 3595
= 4652 1
+ 3251 4106
+ 103 4656
+ 118 4145
+ 423 119
= 4658 4659
spec 3706 3251 3707
spec 4660 4106 4661
+ 3275 4639
+ 103 4663
+ 429 1355
+ 118 4665
= 4666 119
+ 429 4145
+ 423 1301
= 4668 4669
spec 4534 3251 4535
spec 4670 3275 4671
refl 4664
law 4673
subst 4667 4663 4656 4672 4674
spec 4155 4639 4161
subst 4655 4664 4657 4675 4676
subst 4655 4657 4643 4662 4677
refl 4651
law 4679
subst 4654 4650 4643 4678 4680
spec 4168 4639 4175
subst 4642 4651 4644 4681 4682
subst 4642 4644 4109 4649 4683
+ 3819 4636
+ 4123 4102
= 4686 4166
= 4102 1
* 2417 118
spec 4341 118 4342
= 4102 3375
refl 4636
law 4692
subst 4691 104 2417 3696 4693
subst 4688 4689 4639 4690 4694
refl 4685
law 4696
subst 4687 4636 4639 4695 4697
+ 1 4102
= 4103 4699
= 4088 1
= 4088 1074
refl 3812
law 4703
subst 4702 3565 3624 4397 4704
subst 4701 3875 3819 4301 4705
refl 4637
law 4707
subst 4700 3812 3819 4706 4708
subst 4638 4685 4640 4698 4709
subst 4638 4640 4109 4684 4710
+ 4637 4073
refl 4712
law 4713
subst 4635 4637 4109 4711 4714
subst 4105 4610 4413 4633 4715
subst 4105 4413 4111 4609 4716
subst 4105 4111 4113 4411 4717
subst 4093 104 17 4101 4718
subst 4081 3565 283 4087 4719
mp 4075 4076 4720
intro 4721
mp 4072 308 4722
intro 4723
gen 4724
mp 107 308 4725
intro 4726
dne 4727
intro 4728
mp 3471 4729 4048
mp 4068 308 4730
intro 4731
gen 4732
mp 240 308 4733
intro 4734
dne 4735
intro 4736
intro 4737
gen 4738
gen 4739
gen 4740
gen 4741
mp 257 4063 4742
intro 4743
imp 123 80
= 104 118
imp 4746 80
all 4747
imp 4748 80
imp 3444 80
+ 224 223
+ 227 226
= 4751 4752
spec 177 1 308
mp 171 4754 308
+ 118 172
= 4756 283
* 103 172
+ 4758 3942
+ 199 3942
= 4759 4760
= 4758 199
* 118 172
= 4763 4758
imp 4764 3365
* 283 172
= 4766 200
= 283 5
imp 4767 4768
all 4769
spec 208 103 308
spec 4770 17 4771
spec 4765 1 4772
= 3486 211
= 3485 210
imp 4774 4775
* 283 147
+ 4777 1
= 4778 8
= 4777 5
imp 4779 4780
all 4781
spec 40 4758 308
spec 4782 199 4783
spec 4776 3942 4784
mp 4761 4785 308
mp 4762 4773 4786
intro 4787
+ 427 429
+ 3485 4789
= 4790 1
* 103 4756
+ 242 4792
+ 283 6
* 118 4794
+ 427 4795
= 4796 1
* 17 4756
+ 3275 4798
* 103 4794
+ 429 4800
= 4801 1
+ 17 3942
+ 224 4803
+ 210 4789
= 1 4805
= 4805 1
+ 3939 3942
spec 3953 3942 3954
+ 1 4789
= 4805 4810
refl 4760
law 4812
subst 4811 199 3939 3992 4813
subst 4807 4808 4804 4809 4814
subst 4806 4760 4804 4815 4813
+ 224 3584
+ 3275 4817
+ 103 427
+ 223 4819
+ 429 4820
= 4821 1
+ 3275 3584
+ 224 4823
+ 429 4819
+ 223 4825
= 4826 3826
= 4825 1
+ 17 3477
+ 103 3545
= 4830 104
spec 4558 242 4559
refl 4829
law 4833
subst 4831 3477 3942 4832 4834
+ 429 104
+ 103 1301
= 4836 4837
spec 4534 17 4535
spec 4838 242 4839
subst 4828 4829 4803 4835 4840
refl 4824
law 4842
subst 4827 4823 4803 4841 4843
+ 429 3826
+ 223 1301
= 4845 4846
spec 4534 224 4535
spec 4847 3584 4848
subst 4822 4824 4804 4844 4849
= 4801 1301
= 4800 1
+ 51 3693
* 17 4853
+ 5 283
+ 51 4855
* 103 4856
= 4857 1
+ 224 242
+ 17 4859
spec 3881 242 3882
* 17 3693
+ 3640 4862
* 103 4855
+ 3886 4864
= 4865 1
+ 17 4862
+ 103 4864
= 4868 104
= 4864 1
+ 67 242
+ 126 427
+ 1 427
= 4872 4873
refl 4871
law 4875
subst 4874 67 224 3899 4876
spec 3660 118 3909
subst 4870 4871 4859 4877 4878
refl 4867
law 4880
subst 4869 4862 4859 4879 4881
+ 1 4864
= 4865 4883
refl 4863
law 4885
subst 4884 3640 17 3917 4886
subst 4866 4867 4860 4882 4887
spec 3924 3693 3925
subst 4858 4863 4860 4888 4889
subst 4858 4860 4817 4861 4890
= 4800 1073
= 4794 1
+ 283 3687
= 4894 1
+ 51 4156
= 4896 3676
spec 4357 1 4358
refl 3701
law 4899
subst 4897 119 3693 4898 4900
spec 4365 1 4372
subst 4895 3701 4853 4901 4902
= 4794 3498
refl 4756
law 4905
subst 4904 172 3676 3735 4906
subst 4893 3700 4853 4903 4907
refl 4798
law 4909
subst 4892 4756 4853 4908 4910
subst 4852 4854 4817 4891 4911
refl 4799
law 4913
subst 4851 4798 4817 4912 4914
subst 4802 4818 4804 4850 4915
subst 4802 4804 4760 4816 4916
+ 427 1074
+ 429 1073
= 4918 4919
= 1 4794
subst 4921 4756 283 308 4906
subst 4920 283 4756 4922 308
subst 4797 4799 4760 4917 4923
+ 242 3818
+ 226 4925
= 1 4796
+ 226 3818
+ 242 4928
+ 245 1
+ 427 4930
+ 245 4469
= 4931 4932
all 558
spec 34 242 308
spec 4934 226 4935
spec 4933 3818 4936
= 4796 4469
= 4795 1
* 103 4853
* 118 4856
= 4941 1
+ 226 3275
+ 103 4943
+ 118 4930
+ 245 119
= 4945 4946
spec 3706 226 3707
spec 4947 3275 4948
* 103 3693
+ 3886 4950
* 118 4855
+ 4259 4952
= 4953 1
+ 103 4950
+ 118 4952
= 4956 119
= 4952 1
+ 1073 3275
+ 3904 429
= 4960 1291
spec 4268 1 4269
refl 4959
law 4963
subst 4961 1073 226 4962 4964
spec 4280 1 4281
spec 3906 118 4966
subst 4958 4959 4943 4965 4967
refl 4955
law 4969
subst 4957 4950 4943 4968 4970
+ 1 4952
= 4953 4972
refl 4951
law 4974
subst 4973 3886 103 4290 4975
subst 4954 4955 4944 4971 4976
spec 4297 3693 4298
subst 4942 4951 4944 4977 4978
subst 4942 4944 4928 4949 4979
= 4795 1074
refl 4792
law 4982
subst 4981 4756 4853 4908 4983
subst 4939 4940 4928 4980 4984
refl 4793
law 4986
subst 4938 4792 4928 4985 4987
subst 4797 4929 4926 4937 4988
subst 4927 4793 4926 4989 4987
+ 226 103
+ 4991 3942
+ 245 118
+ 4993 4789
= 4994 1
+ 226 3946
+ 118 4789
+ 245 4997
= 4998 4930
+ 118 4469
+ 427 119
= 5000 5001
spec 3706 242 3707
spec 5002 3275 5003
refl 4996
law 5005
subst 4999 3946 4925 5004 5006
+ 4993 1
= 5008 4946
+ 425 5
+ 5010 1
+ 425 8
= 5011 5012
all 5013
spec 23 226 308
spec 5014 103 5015
spec 5009 3942 5016
subst 4995 4996 4926 5007 5017
= 4790 4810
= 3485 1
* 118 3687
= 5021 1
+ 103 226
spec 3694 226 3695
+ 4259 3904
= 5025 1
+ 103 1073
+ 118 3904
= 5028 119
refl 5027
law 5030
subst 5029 1073 226 4962 5031
+ 1 3904
= 5025 5033
refl 3923
law 5035
subst 5034 3886 103 4290 5036
subst 5026 5027 5023 5032 5037
spec 4297 1 4298
subst 5022 3923 5023 5038 5039
subst 5022 5023 4991 5024 5040
= 3485 1074
refl 4758
law 5043
subst 5042 172 3676 3735 5044
subst 5020 3922 4991 5041 5045
refl 4759
law 5047
subst 5019 4758 4991 5046 5048
subst 4791 4992 4926 5018 5049
subst 4791 4926 4793 4990 5050
subst 4791 4793 4760 4924 5051
mp 4761 4788 5052
intro 5053
= 3498 285
= 1 6
subst 3255 5 172 308 3257
refl 172
law 5058
subst 5056 172 5 5057 5059
subst 5055 5 172 5060 308
mp 4757 5054 5061
mp 221 308 5062
intro 5063
gen 5064
mp 175 4755 5065
intro 5066
dne 5067
intro 5068
= 103 118
= 118 1
= 118 119
= 1 5
refl 1
law 5074
subst 5073 1 0 308 5075
= 1 4027
refl 4025
law 5078
subst 5077 4025 103 4031 5079
subst 5072 0 1 5076 5080
subst 5071 104 118 308 5081
mp 5070 308 5082
intro 5083
mp 171 5069 5084
mp 37 308 5085
intro 5086
gen 5087
mp 4748 308 5088
intro 5089
dne 5090
intro 5091
+ 223 242
= 5093 1
+ 246 245
= 1 5095
+ 246 1
+ 1 246
= 5097 5098
spec 15 227 308
spec 5099 226 5100
refl 4752
law 5102
subst 5096 4752 228 5101 5103
subst 3245 228 4752 5104 308
= 1 243
= 3595 3650
spec 15 223 308
spec 5107 224 5108
refl 225
law 5110
subst 5106 225 4751 5109 5111
subst 5094 225 4752 5105 5112
mp 4753 5092 5113
intro 5114
subst 4094 17 103 308 4100
mp 221 308 5116
intro 5117
mp 4750 5115 5118
intro 5119
= 3498 5
imp 5121 80
all 5122
imp 5123 80
imp 5124 80
= 8 283
imp 5126 80
all 5127
imp 5128 80
imp 5125 5129
spec 185 103 308
spec 5130 17 5131
mp 4745 5132 308
mp 4749 5120 5133
mp 95 308 5134
intro 5135
+ 283 172
= 5137 118
+ 427 425
+ 199 5139
+ 4758 5139
= 5140 5141
= 199 4758
= 4758 4763
imp 5144 5070
= 4763 200
= 118 5
imp 5146 5147
all 5148
spec 208 17 308
spec 5149 103 5150
spec 5145 1 5151
= 211 3486
= 210 3485
imp 5153 5154
= 3519 8
= 3510 5
imp 5156 5157
all 5158
spec 40 199 308
spec 5159 4758 5160
spec 5155 5139 5161
mp 5142 5162 308
mp 5143 5152 5163
subst 4094 17 103 5164 4100
intro 5165
+ 430 428
+ 210 5167
= 5168 1
* 17 5137
+ 427 5170
+ 285 6
* 103 5172
+ 430 5173
= 5174 1
* 103 5137
+ 425 5176
* 118 5172
+ 428 5178
= 5179 1
+ 425 4819
+ 226 5181
+ 3485 5167
= 1 5183
= 5183 1
+ 4991 1035
+ 4993 1038
= 5187 1
+ 103 1035
+ 226 5189
+ 118 1038
+ 245 5191
= 5192 4930
+ 118 511
+ 428 119
= 5194 5195
spec 3706 425 3707
spec 5196 427 5197
refl 5190
law 5199
subst 5193 5189 5181 5198 5200
spec 5009 1035 5016
subst 5188 5190 5182 5201 5202
+ 4991 5139
+ 4993 5167
= 5205 5008
+ 1 430
= 515 5207
spec 15 427 308
spec 5208 425 5209
refl 5204
law 5211
subst 5206 5139 1035 5210 5212
+ 1 5167
= 5183 5214
refl 5141
law 5216
subst 5215 4758 4991 5046 5217
subst 5185 5204 5186 5213 5218
subst 5185 5186 5182 5203 5219
subst 5184 5141 5182 5220 5217
+ 226 4819
+ 425 5222
+ 428 4930
+ 245 511
= 5224 5225
spec 898 226 899
spec 5226 4819 5227
= 5179 511
= 5178 1
+ 51 4356
* 103 5231
+ 5 285
+ 51 5233
* 118 5234
= 5235 1
+ 226 427
+ 103 5237
spec 4947 427 4948
* 103 4356
+ 3886 5240
* 118 5233
+ 4259 5242
= 5243 1
+ 103 5240
+ 118 5242
= 5246 119
= 5242 1
+ 1073 427
+ 3904 430
= 5250 5207
refl 5249
law 5252
subst 5251 1073 226 4962 5253
spec 3906 283 4966
subst 5248 5249 5237 5254 5255
refl 5245
law 5257
subst 5247 5240 5237 5256 5258
+ 1 5242
= 5243 5260
refl 5241
law 5262
subst 5261 3886 103 4290 5263
subst 5244 5245 5238 5259 5264
spec 4297 4356 4298
subst 5236 5241 5238 5265 5266
subst 5236 5238 5222 5239 5267
= 5178 1074
= 5172 1
+ 285 3687
= 5271 1
+ 285 5
+ 51 5273
= 5274 3676
+ 1 285
= 4367 5276
spec 15 283 308
spec 5277 1 5278
refl 4364
law 5280
subst 5275 3498 4356 5279 5281
+ 285 3676
+ 51 4367
= 5283 5284
+ 290 8
+ 290 1
+ 5 5287
= 5286 5288
all 5289
spec 34 283 308
spec 5290 51 5291
spec 5285 1 5292
subst 5272 4364 5231 5282 5293
= 5172 4367
refl 5137
law 5296
subst 5295 172 3676 3735 5297
subst 5270 4363 5231 5294 5298
refl 5176
law 5300
subst 5269 5137 5231 5299 5301
subst 5230 5232 5222 5268 5302
refl 5177
law 5304
subst 5229 5176 5222 5303 5305
subst 5180 5223 5182 5228 5306
subst 5180 5182 5141 5221 5307
+ 430 1073
+ 428 1074
= 5309 5310
= 1 5172
subst 5312 5137 118 308 5297
subst 5311 118 5137 5313 308
subst 5175 5177 5141 5308 5314
+ 17 1035
+ 224 5316
= 1 5174
+ 17 425
+ 224 5319
+ 427 5320
+ 103 428
+ 223 5322
+ 430 5323
= 5324 1
+ 427 5319
+ 224 5326
+ 430 5322
+ 223 5328
= 5329 3826
= 5328 1
+ 17 5139
+ 103 5167
= 5333 104
refl 5332
law 5335
subst 5334 5139 1035 5210 5336
+ 430 104
+ 103 515
= 5338 5339
spec 522 17 523
spec 5340 425 5341
subst 5331 5332 5316 5337 5342
refl 5327
law 5344
subst 5330 5326 5316 5343 5345
+ 430 3826
+ 223 515
= 5347 5348
spec 522 224 523
spec 5349 5319 5350
subst 5325 5327 5317 5346 5351
= 5174 515
= 5173 1
* 17 5231
* 103 5234
= 5356 1
+ 224 425
+ 17 5358
spec 3881 425 3882
* 17 4356
+ 3640 5361
* 103 5233
+ 3886 5363
= 5364 1
+ 17 5361
+ 103 5363
= 5367 104
= 5363 1
+ 67 425
+ 126 428
= 5371 1594
refl 5370
law 5373
subst 5372 67 224 3899 5374
spec 3660 283 3909
subst 5369 5370 5358 5375 5376
refl 5366
law 5378
subst 5368 5361 5358 5377 5379
+ 1 5363
= 5364 5381
refl 5362
law 5383
subst 5382 3640 17 3917 5384
subst 5365 5366 5359 5380 5385
spec 3924 4356 3925
subst 5357 5362 5359 5386 5387
subst 5357 5359 5320 5360 5388
= 5173 1073
refl 5170
law 5391
subst 5390 5137 5231 5299 5392
subst 5354 5355 5320 5389 5393
refl 5171
law 5395
subst 5353 5170 5320 5394 5396
subst 5175 5321 5317 5352 5397
subst 5318 5171 5317 5398 5396
+ 3939 1035
spec 3953 1035 3954
+ 3939 5139
+ 3941 5167
= 5403 3952
refl 5402
law 5405
subst 5404 5139 1035 5210 5406
= 5168 5214
refl 5140
law 5409
subst 5408 199 3939 3992 5410
subst 5169 5402 5400 5407 5411
subst 5169 5400 5317 5401 5412
subst 5169 5317 5171 5399 5413
subst 5169 5171 5141 5315 5414
mp 5142 5166 5415
intro 5416
= 4367 283
subst 5418 5 172 5060 308
mp 5138 5417 5419
mp 221 308 5420
intro 5421
gen 5422
mp 175 4755 5423
intro 5424
dne 5425
intro 5426
= 283 1
= 283 3498
+ 283 0
= 1 5430
add0 118
law 5432
refl 4027
law 5434
subst 5431 4027 118 5433 5435
subst 5429 0 1 5076 5436
subst 5428 119 103 308 5437
mp 3365 308 5438
intro 5439
mp 171 5427 5440
mp 37 308 5441
intro 5442
gen 5443
mp 122 308 5444
intro 5445
dne 5446
mp 95 308 5447
intro 5448
mp 4745 5136 5449
intro 5450
dne 5451
intro 5452
intro 5453
gen 5454
gen 5455
gen 5456
gen 5457
mp 235 4744 5458
intro 5459
imp 108 80
imp 3449 3431
spec 101 17 308
spec 5462 5 5463
imp 4762 221
spec 5149 5 5150
spec 5465 1 5466
+ 212 1
= 5468 210
imp 5469 80
all 5470
imp 5471 80
= 3519 5
imp 5473 80
all 5474
imp 5475 80
= 8 3510
imp 5477 80
all 5478
imp 5479 80
imp 5480 3964
imp 5476 5481
spec 193 199 308
spec 5482 200 5483
mp 216 5484 308
= 7 6
imp 5486 80
all 5487
imp 5488 80
= 25 103
imp 5490 80
all 5491
imp 5492 80
+ 3513 1
= 5494 3904
imp 5495 80
all 5496
imp 5497 80
imp 165 5498
imp 4749 5499
= 119 283
imp 5501 80
all 5502
imp 5503 80
= 125 340
imp 5505 80
all 5506
imp 5507 80
imp 99 5508
imp 5504 5509
all 5510
= 3498 103
imp 5512 80
all 5513
imp 5514 80
+ 334 1
= 5516 126
imp 5517 80
all 5518
imp 5519 80
imp 99 5520
imp 5515 5521
all 5522
all 5523
spec 135 5 308
spec 5524 17 5525
spec 5511 172 5526
spec 5500 172 5527
imp 3431 80
= 8 118
imp 5530 80
all 5531
imp 5532 80
imp 5529 5533
spec 185 17 308
spec 5534 5 5535
mp 5461 5536 308
mp 5493 5528 5537
spec 83 172 308
mp 5489 5538 5539
mp 5472 5485 5540
mp 201 5467 5541
mp 37 5464 5542
mp 108 308 5543
intro 5544
mp 108 308 308
intro 5546
mp 5461 5545 5547
intro 5548
dne 5549
intro 5550
gen 5551
gen 5552
gen 5553
mp 220 5460 5554
intro 5555
= 200 199
imp 5143 3444
imp 4749 5558
= 4758 200
= 103 5
imp 5560 5561
imp 3427 5562
all 5563
spec 205 5 308
spec 5564 17 5565
spec 5559 1 5566
mp 5493 5567 5537
= 1 210
subst 5569 199 200 308 3990
mp 5557 5568 5570
subst 3255 5 17 5571 3257
mp 37 308 5572
intro 5573
imp 123 5465
imp 3502 5148
all 5576
spec 205 17 308
spec 5577 5 5578
spec 5575 1 5579
mp 108 5580 308
mp 201 5581 308
mp 37 308 5582
intro 5583
mp 5461 5574 5584
intro 5585
dne 5586
intro 5587
gen 5588
gen 5589
gen 5590
mp 209 5556 5591
intro 5592
= 4073 0
subst 5071 104 17 308 5081
intro 5595
+ 61 1
= 5597 0
= 3592 0
imp 5599 170
spec 197 61 308
spec 5600 1 5601
+ 227 5
= 5603 1
= 1 4078
mulS 1 5
law 5606
subst 5605 4073 5597 5607 4628
subst 5604 4073 0 308 5608
mp 5598 5602 5609
mp 170 5596 5610
intro 5611
+ 210 4073
+ 210 0
= 5613 5614
= 4634 3719
= 4078 0
imp 5616 5617
* 17 236
+ 1 5619
= 5620 13
= 5619 5
imp 5621 5622
all 5623
spec 46 4073 308
spec 5624 0 5625
spec 5618 210 5626
+ 3510 4078
= 5628 1
* 104 6
* 1077 147
= 5631 1
= 3513 1
+ 3510 0
= 1 5634
add0 210
law 5636
refl 5614
law 5638
subst 5635 5614 210 5637 5639
= 1 3510
refl 210
law 5642
subst 5641 210 212 308 5643
subst 5633 210 5614 5640 5644
* 1 147
= 5631 5646
refl 5630
law 5648
subst 5647 104 17 308 5649
subst 5632 212 5614 5645 5650
+ 61 3941
+ 1 5652
= 1 5631
* 2417 3687
* 301 4350
= 5656 1
+ 4412 3941
+ 4418 1
+ 5 3592
= 5659 5660
spec 22 61 1976
spec 5661 3941 5662
+ 4614 3965
* 118 4350
+ 4615 5665
= 5666 1
+ 4412 3965
+ 4418 5665
= 5669 5659
= 5665 1
+ 103 223
spec 3694 223 3695
+ 4259 124
= 5674 1
+ 118 124
= 5676 119
refl 3974
law 5678
subst 5677 126 223 4270 5679
+ 1 124
= 5674 5681
refl 3971
law 5683
subst 5682 3886 103 4290 5684
subst 5675 3974 5672 5680 5685
spec 4297 5 4298
subst 5671 3971 5672 5686 5687
subst 5671 5672 3941 5673 5688
refl 5668
law 5690
subst 5670 3965 3941 5689 5691
+ 1 5665
= 5666 5693
refl 5664
law 5695
subst 5694 4614 4412 4625 5696
subst 5667 5668 5658 5692 5697
spec 4341 3687 4342
subst 5657 5664 5658 5698 5699
subst 5657 5658 5653 5663 5700
* 2417 6
* 301 147
= 5703 4339
refl 5702
law 5705
subst 5704 6 3687 4395 5706
subst 5647 104 2417 3696 5649
subst 5632 5702 5655 5707 5708
subst 5632 5655 5653 5701 5709
subst 5654 5630 5653 5710 5649
+ 3941 4412
+ 242 118
+ 5713 4418
= 5714 1
+ 61 103
+ 1 5716
+ 223 5717
+ 227 118
+ 5 5719
+ 242 5720
= 5721 1
+ 223 5716
+ 1 5723
+ 242 5719
+ 5 5725
= 5726 8
spec 4468 103 4474
refl 5724
law 5729
subst 5727 5723 5652 5728 5730
spec 4480 5716 4481
subst 5722 5724 5653 5731 5732
+ 103 4412
+ 223 5734
+ 118 4418
+ 242 5736
= 5737 3595
= 5736 1
+ 103 61
+ 1 5740
+ 118 227
+ 5 5742
= 5743 8
spec 3694 61 3695
refl 5741
law 5746
subst 5744 5740 5716 5745 5747
spec 3835 61 4510
subst 5739 5741 5717 5748 5749
refl 5735
law 5751
subst 5738 5734 5717 5750 5752
+ 5713 1
= 5754 4255
spec 4173 103 4174
spec 5755 4412 5756
subst 5715 5735 5718 5753 5757
subst 5715 5718 5653 5733 5758
+ 3941 4073
+ 5713 4078
= 5761 5754
refl 5760
law 5763
subst 5762 4073 4412 4630 5764
= 5628 4634
= 3510 1
= 3510 1074
subst 5768 6 3687 4395 5643
subst 5767 3965 3941 5689 5769
refl 5613
law 5771
subst 5766 210 3941 5770 5772
subst 5629 5760 5712 5765 5773
subst 5629 5712 5653 5759 5774
subst 5629 5653 5630 5711 5775
subst 5629 5630 5614 5651 5776
mp 5615 5627 5777
mp 5594 5612 5778
mp 221 308 5779
intro 5780
gen 5781
mp 107 308 5782
intro 5783
dne 5784
intro 5785
intro 5786
gen 5787
gen 5788
gen 5789
mp 206 5593 5790
intro 5791
+ 5 172
= 5793 0
= 172 0
imp 5794 5795
imp 196 5796
all 5797
= 3719 0
= 0 0
imp 5799 5800
ind 196
refl 0
law 5803
intro 5804
mp 5801 5802 5805
= 9 0
nz 8
law 5808
s 18
= 5810 1
+ 17 6
= 1 5812
addS 5 1
law 5814
refl 5793
law 5816
subst 5813 5793 9 5815 5817
subst 5811 5793 0 308 5818
mp 5807 5809 5819
intro 5820
dne 5821
intro 5822
intro 5823
gen 5824
mp 5798 5806 5825
gen 5826
mp 198 5792 5827
intro 5828
= 148 17
imp 5830 80
all 5831
imp 5832 80
spec 160 5 308
= 237 17
imp 5835 80
all 5836
imp 5837 80
imp 99 3232
imp 5838 5839
= 3268 17
imp 5841 80
all 5842
imp 5843 80
imp 99 3448
imp 5844 5845
all 5846
spec 116 6 308
spec 5847 1 5848
spec 5840 5 5849
mp 166 3237 308
mp 165 5850 5851
mp 183 5852 308
mp 5833 5834 5853
intro 5854
dne 5855
intro 5856
intro 5857
gen 5858
gen 5859
mp 194 5829 5860
intro 5861
= 3268 103
imp 5863 80
all 5864
imp 5865 80
spec 5864 1 308
+ 118 17
= 1 5868
refl 137
law 5870
subst 5869 137 17 308 5871
subst 4094 17 137 5872 4100
= 4000 119
subst 3566 3470 3622 3737 3568
subst 4002 3622 3470 5875 4045
subst 5874 172 5 5057 5876
subst 4002 137 17 5873 5877
mp 5835 5867 5878
intro 5879
mp 5866 308 5880
intro 5881
gen 5882
mp 175 4755 5883
intro 5884
dne 5885
mp 5838 308 5886
intro 5887
= 103 104
= 1 4025
add0 17
law 5891
refl 4381
law 5893
subst 5890 4381 17 5892 5894
subst 5889 0 1 5076 5895
subst 3449 25 5 308 5896
mp 37 308 5897
intro 5898
dne 5899
mp 5838 308 5900
intro 5901
mp 171 5888 5902
intro 5903
dne 5904
mp 5838 308 5905
intro 5906
gen 5907
mp 98 308 5908
intro 5909
dne 5910
intro 5911
intro 5912
gen 5913
gen 5914
mp 190 5862 5915
intro 5916
imp 165 80
= 8 147
imp 5919 80
all 5920
imp 5921 80
imp 5918 5922
all 5923
imp 185 5924
all 5925
imp 88 80
imp 195 80
all 5928
imp 5929 80
imp 5927 5930
all 5931
ind 185
spec 88 1 308
mp 88 308 5934
intro 5935
dne 5936
intro 5937
gen 5938
mp 5932 5933 5939
= 25 236
imp 5941 80
all 5942
imp 5943 80
= 8 3267
imp 5945 80
all 5946
imp 5947 80
= 8 103
imp 5949 80
all 5950
imp 5951 80
spec 154 1 308
spec 153 17 5953
imp 112 80
spec 5534 1 308
= 3268 6
imp 5957 80
all 5958
imp 5959 80
imp 3431 5960
spec 154 17 308
spec 5961 1 5962
mp 112 5963 308
subst 3448 172 5 5057 5964
mp 5838 308 5965
intro 5966
mp 5955 5956 5967
mp 5952 5954 5968
subst 5948 172 5 5057 5969
mp 5944 308 5970
intro 5971
gen 5972
mp 175 4755 5973
intro 5974
dne 5975
mp 5922 308 5976
intro 5977
= 8 236
imp 5979 80
all 5980
imp 5981 80
spec 88 6 308
subst 5982 0 1 5076 5983
mp 5922 308 5984
intro 5985
mp 171 5978 5986
intro 5987
dne 5988
intro 5989
gen 5990
intro 5991
gen 5992
mp 5926 5940 5993
mp 186 5917 5994
intro 5995
imp 5795 80
= 6 172
imp 5998 80
all 5999
imp 6000 80
imp 5997 6001
imp 177 6002
all 6003
imp 5800 80
= 0 172
imp 6006 80
all 6007
imp 6008 80
imp 6005 6009
ind 177
mp 5800 308 5804
intro 6012
dne 6013
intro 6014
mp 6010 6011 6015
= 172 172
spec 5999 1 308
mp 6017 6018 5059
intro 6019
intro 6020
intro 6021
gen 6022
mp 6004 6016 6023
mp 178 5996 6024
intro 6025
mp 165 5850 308
spec 101 1 308
spec 100 5 6028
mp 5073 6029 3258
mp 183 6027 6030
mp 5833 5834 6031
intro 6032
intro 6033
gen 6034
gen 6035
mp 169 6026 6036
intro 6037
nz 1
law 6039
= 5793 3721
+ 1 6
= 6042 3719
= 6 0
imp 6043 6044
+ 1 147
= 6046 13
= 147 5
imp 6047 6048
all 6049
spec 46 172 308
spec 6050 0 6051
spec 6045 5 6052
= 5812 1
+ 147 5
= 6055 1
= 1 4381
refl 3721
law 6058
subst 6057 3721 5 4385 6059
subst 6056 5 3721 6060 308
+ 51 13
= 1 6055
+ 4350 5
= 6064 1
+ 51 18
= 6066 3676
spec 3771 1 3772
refl 4011
law 6069
subst 6067 8 13 6068 6070
+ 4350 1
+ 51 25
= 6072 6073
spec 4013 5 4014
spec 6074 1 6075
subst 6065 4011 6062 6071 6076
= 6055 13
refl 7
law 6079
subst 6078 6 3687 4395 6080
subst 6056 4010 6062 6077 6081
subst 6063 7 6062 6082 6080
+ 5 3676
+ 17 3687
= 6085 1
+ 17 3676
= 6087 6073
spec 3634 51 3635
spec 6088 1 6089
subst 6086 4011 6062 6071 6090
= 5812 25
subst 6092 172 3676 3735 5817
subst 6054 6084 6062 6091 6093
subst 6054 6062 7 6083 6094
subst 6054 7 3721 6061 6095
mp 6041 6053 6096
mp 5795 6040 6097
mp 80 308 6098
intro 6099
gen 6100
mp 158 308 6101
intro 6102
dne 6103
intro 6104
gen 6105
mp 161 6038 6106
intro 6107
= 237 147
imp 6109 80
all 6110
imp 6111 80
spec 6110 1 308
+ 236 5
= 6114 172
= 1 137
refl 25
law 6117
subst 6116 25 5 308 6118
subst 3255 5 25 6119 3257
= 6114 1
+ 51 42
s 25
s 137
= 1 6124
= 6124 1
+ 42 51
+ 5 103
+ 6128 51
= 6129 1
+ 1 4350
= 6084 4011
spec 34 1 308
spec 33 51 6133
spec 6132 17 6134
+ 1 4378
+ 5 4020
= 6137 8
spec 3968 51 3969
refl 6136
law 6140
subst 6138 4378 4350 6139 6141
+ 6128 1
= 6143 3632
spec 22 17 1976
spec 6144 51 6145
subst 6130 6136 6131 6142 6146
subst 6130 6131 6122 6135 6147
s 42
= 1 6129
+ 42 0
s 6151
+ 6128 0
s 6153
= 6154 172
add0 42
law 6156
refl 6152
law 6158
subst 6155 6151 42 6157 6159
addS 42 0
law 6161
subst 6130 6152 6149 6160 6162
refl 6127
law 6164
subst 6150 6127 6149 6163 6165
= 6124 172
spec 3968 1 3969
refl 6123
law 6169
subst 6167 25 42 6168 6170
subst 6126 6149 6127 6166 6171
subst 6126 6127 6122 6148 6172
subst 6125 6123 6122 6173 6170
+ 4003 5
= 6175 1
+ 51 137
= 6177 3676
refl 6073
law 6179
subst 6178 25 42 6168 6180
= 4004 3690
spec 4013 17 4014
spec 6182 1 6183
subst 6176 6073 6122 6181 6184
= 6114 13
= 236 1
= 1 4020
= 4020 1
= 4026 172
refl 4382
law 6191
subst 6190 4381 17 5892 6192
addS 17 0
law 6194
subst 6189 4382 147 6193 6195
refl 4378
law 6197
subst 6188 4378 147 6196 6198
subst 6187 4378 4350 6139 6199
refl 148
law 6201
subst 6186 147 4350 6200 6202
subst 6121 6072 6122 6185 6203
subst 6121 6122 6123 6174 6204
subst 6115 25 5 6120 6205
mp 149 6113 6206
intro 6207
mp 6112 308 6208
intro 6209
gen 6210
mp 98 308 6211
intro 6212
dne 6213
intro 6214
gen 6215
gen 6216
mp 155 6108 6217
intro 6218
spec 121 1 308
+ 104 5
= 6221 18
= 3849 104
= 1077 103
imp 6223 6224
+ 4353 1
= 6226 8
= 4353 5
imp 6227 6228
all 6229
spec 40 104 308
spec 6230 17 6231
spec 6225 5 6232
+ 1077 17
= 6234 1
+ 1 6128
+ 5868 5
= 1 6237
= 6237 1
+ 17 118
+ 6240 5
= 6241 1
+ 5 2417
spec 3634 1 3635
spec 32 103 6244
+ 17 1077
= 6246 25
refl 3632
law 6248
subst 6247 104 2417 3696 6249
+ 6240 1
+ 17 119
= 6251 6252
spec 3600 103 3601
spec 6253 1 6254
subst 6242 3632 6243 6250 6255
subst 6242 6243 6236 6245 6256
= 6237 13
spec 3694 5 3695
refl 138
law 6260
subst 6258 137 6128 6259 6261
subst 6239 6143 6236 6257 6262
subst 6238 138 6236 6263 6261
+ 2417 5
+ 301 17
= 6266 1
+ 1 137
+ 5 5868
= 6269 8
refl 6268
law 6271
subst 6270 137 6128 6259 6272
+ 301 1
= 6274 3834
spec 22 103 1976
spec 6275 5 6276
subst 6267 6268 6236 6273 6277
= 6234 42
refl 6221
law 6280
subst 6279 104 2417 3696 6281
subst 6235 6265 6236 6278 6282
subst 6235 6236 138 6264 6283
subst 6235 138 18 308 6284
mp 6222 6233 6285
mp 105 6220 6286
intro 6287
mp 123 308 6288
intro 6289
gen 6290
mp 141 308 6291
intro 6292
dne 6293
intro 6294
gen 6295
gen 6296
gen 6297
mp 146 6219 6298
intro 6299
+ 292 1
= 6301 124
imp 6302 80
all 6303
imp 6304 80
+ 291 1
= 6306 292
imp 6307 80
all 6308
imp 6309 80
+ 223 1074
+ 292 6311
= 6312 124
spec 6308 6311 308
+ 242 61
+ 291 6315
= 6316 226
+ 285 17
= 1 6318
refl 4156
law 6320
subst 6319 4156 118 308 6321
subst 2463 118 4156 6322 2471
* 6318 5
+ 242 6324
+ 291 6325
* 6318 1
= 6326 6327
= 6326 1
+ 223 427
+ 3375 6330
+ 61 6331
* 4156 104
* 6318 1077
= 1 6334
= 6334 1
* 4855 2417
+ 17 285
* 6338 301
= 6339 1
+ 3375 427
+ 3627 6341
+ 227 242
+ 6343 1034
= 6344 1
+ 223 6341
+ 61 6346
+ 242 1034
+ 227 6348
= 6349 3592
+ 424 1
+ 242 6351
+ 424 3595
= 6352 6353
spec 4472 3375 4473
spec 6354 427 6355
refl 6347
law 6357
subst 6350 6346 6331 6356 6358
+ 6343 1
= 6360 4467
spec 3614 223 3615
spec 6361 6341 6362
subst 6345 6347 6332 6359 6363
* 283 2417
+ 3638 6365
* 285 301
+ 3641 6367
= 6368 1
+ 3627 6365
+ 6343 6367
= 6371 6360
= 6367 1
+ 1091 292
+ 335 291
= 6375 1
+ 3375 292
+ 424 291
= 6378 6351
refl 6377
law 6380
subst 6379 292 427 1659 6381
= 6375 1663
spec 1467 1 1468
refl 6374
law 6385
subst 6383 1091 3375 6384 6386
subst 6376 6377 6341 6382 6387
* 285 8
+ 335 1465
= 6389 6390
* 290 8
* 290 5
+ 6393 1475
= 6392 6394
all 6395
spec 71 283 308
spec 6396 1 6397
spec 6391 103 6398
subst 6373 6374 6341 6388 6399
refl 6370
law 6401
subst 6372 6365 6341 6400 6402
+ 1 6367
= 6368 6404
refl 6366
law 6406
subst 6405 3638 3627 3665 6407
subst 6369 6370 6342 6403 6408
* 6338 1
+ 67 1465
= 6410 6411
spec 1097 283 1098
spec 6412 2417 6413
subst 6340 6366 6342 6409 6414
subst 6340 6342 6332 6364 6415
* 4855 104
* 6338 1077
= 6418 6410
refl 6417
law 6420
subst 6419 104 2417 3696 6421
* 1 1077
= 6334 6423
spec 5277 5 5278
refl 6333
law 6426
subst 6424 4156 4855 6425 6427
subst 6336 6417 6337 6422 6428
subst 6336 6337 6332 6416 6429
subst 6335 6333 6332 6430 6427
+ 3375 223
+ 61 6432
+ 427 6433
+ 424 242
+ 227 6435
+ 430 6436
= 6437 1
+ 427 6432
+ 61 6439
+ 430 6435
+ 227 6441
= 6442 3592
= 6441 1
+ 427 223
+ 3375 6445
+ 430 242
+ 424 6447
= 6448 6351
spec 5208 223 5209
refl 6446
law 6451
subst 6449 6445 6330 6450 6452
+ 430 6351
+ 424 515
= 6454 6455
spec 522 3375 523
spec 6456 223 6457
subst 6444 6446 6331 6453 6458
refl 6440
law 6460
subst 6443 6439 6331 6459 6461
+ 430 3592
+ 227 515
= 6463 6464
spec 522 61 523
spec 6465 6432 6466
subst 6438 6440 6332 6462 6467
* 4156 1
+ 223 6469
+ 427 6470
+ 430 6325
= 6472 515
= 6325 1
+ 61 3375
+ 223 6475
+ 227 424
+ 242 6477
= 6478 1
+ 223 3375
+ 61 6480
+ 242 424
+ 227 6482
= 6483 3592
spec 5107 3375 5108
refl 6481
law 6486
subst 6484 6480 6432 6485 6487
spec 4468 3375 4474
subst 6479 6481 6433 6488 6489
= 6325 3595
= 6324 1
* 4855 1
* 6338 5
= 6494 1
+ 56 1091
+ 66 335
= 6497 1
+ 61 1091
+ 227 335
= 6500 3592
refl 6499
law 6502
subst 6501 1091 3375 6384 6503
+ 1 335
= 6497 6505
refl 6496
law 6507
subst 6506 56 61 3654 6508
subst 6498 6499 6475 6504 6509
spec 6412 1 6413
subst 6495 6496 6475 6510 6511
= 6324 61
refl 6469
law 6514
subst 6513 4156 4855 6425 6515
subst 6492 6493 6475 6512 6516
refl 6470
law 6518
subst 6491 6469 6475 6517 6519
subst 6474 6476 6433 6490 6520
refl 6471
law 6522
subst 6473 6470 6433 6521 6523
+ 1 6325
= 6326 6525
+ 292 6470
refl 6527
law 6528
subst 6526 292 427 1659 6529
subst 6329 6471 6434 6524 6530
subst 6329 6434 6332 6468 6531
subst 6329 6332 6333 6431 6532
subst 6328 104 17 4101 6533
subst 6317 4156 118 6323 6534
mp 6313 6314 6535
intro 6536
mp 6310 308 6537
intro 6538
gen 6539
mp 107 308 6540
intro 6541
dne 6542
mp 6305 308 6543
intro 6544
gen 6545
mp 122 308 6546
intro 6547
dne 6548
intro 6549
intro 6550
gen 6551
gen 6552
gen 6553
gen 6554
mp 136 6300 6555
intro 6556
= 3833 17
spec 5513 8 308
+ 283 18
= 6560 1
= 6560 13
= 1 4353
refl 1077
law 6564
subst 6563 1077 103 308 6565
subst 3455 103 1077 6566 3457
+ 1 301
+ 4353 5
= 1 6569
= 6569 1
+ 391 5
= 6572 1
+ 5 3693
spec 32 118 6244
+ 17 4156
= 6576 25
refl 3834
law 6578
subst 6577 119 3693 4898 6579
+ 391 1
+ 17 3498
= 6581 6582
spec 3600 118 3601
spec 6583 1 6584
subst 6573 3834 6574 6580 6585
subst 6573 6574 6568 6575 6586
= 6569 13
refl 3849
law 6589
subst 6588 1077 301 4359 6590
subst 6571 6274 6568 6587 6591
subst 6570 3849 6568 6592 6590
+ 118 13
+ 283 2436
= 6595 1
+ 1 1077
+ 5 4353
= 6598 8
refl 6597
law 6600
subst 6599 1077 301 4359 6601
spec 4370 1 4371
spec 3705 5 6603
subst 6596 6597 6568 6602 6604
= 6560 3498
refl 3833
law 6607
subst 6606 8 13 6068 6608
subst 6561 6594 6568 6605 6609
subst 6561 6568 3849 6593 6610
subst 6562 1077 103 6567 6611
subst 6561 104 17 4101 6612
mp 6558 6559 6613
intro 6614
mp 5515 308 6615
intro 6616
gen 6617
mp 107 308 6618
intro 6619
dne 6620
mp 3427 308 6621
intro 6622
gen 6623
mp 107 308 6624
intro 6625
dne 6626
intro 6627
intro 6628
gen 6629
gen 6630
gen 6631
mp 117 6557 6632
intro 6633
= 3721 1
spec 97 0 308
= 4381 1
subst 6637 5 1 308 4385
mp 6635 6636 6638
intro 6639
intro 6640
gen 6641
gen 6642
mp 102 6634 6643
intro 6644
= 3713 172
spec 91 51 308
subst 5056 172 3676 3735 5059
subst 3718 3676 172 6648 3715
mp 6646 6647 6649
intro 6650
gen 6651
mp 94 6645 6652
intro 6653
spec 86 1 308
spec 3 1 308
mp 3 6655 6656
intro 6657
gen 6658
mp 89 6654 6659
intro 6660
= 3719 1
spec 81 0 308
mp 6662 6663 3725
intro 6664
gen 6665
mp 84 6661 6666
intro 6667
+ 103 17
* 6669 5
= 6670 1
* 1 18
* 5 6669
= 6673 1
+ 224 61
+ 223 227
= 6676 1
+ 67 61
+ 126 227
+ 126 1
= 6679 6680
spec 63 1 308
spec 62 5 6682
refl 6678
law 6684
subst 6681 61 56 6683 6685
= 6676 4619
spec 62 17 6682
refl 6675
law 6689
subst 6687 224 67 6688 6690
subst 6677 6678 74 6686 6691
* 5 104
+ 223 56
= 6693 6694
spec 70 17 4319
spec 6695 5 6696
subst 6674 6675 74 6692 6697
* 6669 1
* 1 6669
= 6699 6700
spec 63 18 308
spec 6701 1 6702
subst 6671 6672 74 6698 6703
gen 6704
gen 6705
gen 6706
mp 78 6668 6707
intro 6708
* 17 5793
+ 66 199
= 6710 6711
imp 69 6712
all 6713
* 5 3719
* 5 0
+ 56 6716
= 6715 6717
ind 69
* 17 3721
= 6720 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6724 6725
* 17 0
= 1 6727
mul0 5
law 6729
refl 6716
law 6731
subst 6728 6716 0 6730 6732
refl 6723
law 6734
subst 6726 0 6716 6733 6735
= 1 6724
add0 56
law 6738
subst 6737 6723 56 6739 6735
subst 6722 6723 6717 6736 6740
= 6720 67
refl 6715
law 6743
subst 6742 3719 1 3725 6744
subst 6721 56 6717 6741 6745
mp 6718 6719 6746
* 103 5812
= 6748 1
* 17 9
* 103 5810
= 6751 1
+ 65 17
* 103 18
+ 6754 103
= 6755 1
+ 68 17
* 103 17
+ 6758 126
+ 6759 103
= 6760 1
+ 67 17
+ 66 6762
+ 126 103
+ 6758 6764
+ 6758 1
= 6765 6766
mulS 17 1
law 6768
subst 5569 199 6762 6769 3990
refl 6763
law 6771
subst 6767 6762 199 6770 6772
+ 6759 1
+ 6758 6680
= 6774 6775
* 118 103
+ 6777 5
+ 6778 1
+ 6777 8
= 6779 6780
all 6781
spec 23 66 308
spec 6782 67 6783
spec 6776 17 6784
subst 6761 6763 6711 6773 6785
= 6755 2417
refl 6753
law 6788
subst 6787 65 68 308 6789
subst 6756 6757 6711 6786 6790
mulS 17 8
law 6792
subst 6752 6753 6711 6791 6793
= 6748 1073
refl 6710
law 6796
subst 6795 5793 9 5815 6797
subst 6749 6750 6711 6794 6798
intro 6799
gen 6800
mp 6714 6747 6801
gen 6802
gen 6803
mp 72 6709 6804
intro 6805
* 172 5
= 200 6807
imp 62 6808
all 6809
= 1031 48
ind 62
= 6716 1
* 0 5
= 1 6814
spec 49 1 308
refl 48
law 6817
subst 6815 48 0 6816 6818
mul0 1
law 6820
subst 6813 0 48 6819 6821
mp 6811 6812 6822
+ 56 5
+ 66 17
= 6825 1
* 6 17
= 1 6827
spec 59 1 308
spec 58 5 6829
refl 6807
law 6831
subst 6828 6807 3747 6830 6832
= 6825 42
refl 6824
law 6835
subst 6834 56 61 308 6836
subst 6826 3747 6807 6833 6837
mulS 5 1
law 6839
subst 3766 6824 6807 6838 6840
intro 6841
gen 6842
mp 6810 6823 6843
gen 6844
mp 64 6806 6845
intro 6846
* 6 172
+ 200 172
= 6848 6849
imp 58 6850
all 6851
* 172 0
+ 1031 0
= 6853 6854
ind 58
* 6 0
= 6857 1
= 0 1
+ 6716 0
= 1 6860
add0 1031
law 6862
refl 6854
law 6864
subst 6861 6854 1031 6863 6865
= 1 6716
refl 1031
law 6868
subst 6867 1031 0 6821 6869
subst 6859 1031 6854 6866 6870
mul0 172
law 6872
subst 6858 0 6854 6871 6873
mp 6855 6856 6874
* 147 6
= 6876 1
+ 55 6
* 147 5
+ 6879 147
= 6880 1
+ 57 6
+ 66 5
+ 6883 147
= 6884 1
+ 57 5
s 6886
+ 6883 17
s 6888
= 6889 1
+ 6824 1
s 6891
+ 6825 5
s 6893
= 6894 1
+ 6824 172
+ 6825 6
= 6897 6042
= 1 212
subst 6899 200 6824 6840 3794
refl 6896
law 6901
subst 6898 6824 200 6900 6902
= 1 6897
addS 6824 1
law 6905
subst 6904 6896 6892 6906 6902
subst 6895 6896 6849 6903 6907
= 6889 172
+ 6883 1
+ 6725 5
= 6910 6911
+ 6758 5
+ 6913 1
+ 6766 5
= 6914 6915
all 6916
spec 29 56 308
spec 6917 1 6918
spec 6912 5 6919
refl 6887
law 6921
subst 6909 6886 6891 6920 6922
subst 6890 6892 6849 6908 6923
addS 57 5
law 6925
subst 6885 6887 6849 6924 6926
= 6880 6046
refl 6878
law 6929
subst 6928 55 57 308 6930
subst 6881 6882 6849 6927 6931
mulS 6 1
law 6933
subst 6877 6878 6849 6932 6934
intro 6935
gen 6936
mp 6852 6875 6937
gen 6938
mp 60 6847 6939
intro 6940
= 1121 1
+ 1031 1
+ 6716 5
= 6944 1
= 6944 13
refl 6943
law 6947
subst 6946 1031 0 6821 6948
subst 6945 2 1 6656 6949
mulS 1 0
law 6951
subst 6942 6943 1 6950 6952
gen 6953
mp 54 6941 6954
intro 6955
* 0 172
= 6957 0
imp 49 6958
all 6959
* 0 0
= 6961 0
ind 49
mul0 0
law 6964
mp 6962 6963 6965
* 0 6
= 6967 1
+ 48 0
+ 6814 0
= 6970 1
add0 48
law 6972
subst 6971 48 0 308 6973
mulS 0 1
law 6975
subst 6968 6969 0 6974 6976
intro 6977
gen 6978
mp 6960 6966 6979
mp 50 6956 6980
intro 6981
= 104 25
imp 6983 221
= 119 8
imp 6985 5147
all 6986
spec 40 17 308
spec 6987 5 6988
spec 6984 1 6989
= 137 1
= 6128 1
spec 14 5 3714
subst 6992 13 8 6993 308
subst 6991 42 8 6994 6168
mp 36 6990 6995
intro 6996
gen 6997
gen 6998
gen 6999
mp 47 6982 7000
intro 7001
+ 17 172
= 7003 5793
imp 7004 37
imp 38 7005
all 7006
= 3721 3719
imp 7008 95
ind 38
subst 6637 3719 1 3725 308
subst 3227 3721 1 7011 6060
intro 7012
mp 7009 7010 7013
= 6123 9
inj 25 8
law 7016
+ 103 6
= 7018 1
subst 7019 5793 9 5815 308
= 1 7018
addS 17 1
law 7022
refl 7003
law 7024
subst 7021 7003 6123 7023 7025
subst 6126 7003 9 7020 7026
mp 7015 7017 7027
mp 36 308 7028
intro 7029
intro 7030
gen 7031
mp 7007 7014 7032
gen 7033
gen 7034
mp 41 7002 7035
intro 7036
+ 103 18
= 7038 1
+ 6669 5
= 7040 1
+ 2436 1
+ 17 104
= 300 7043
spec 3600 17 3601
spec 7044 1 7045
= 7040 13
spec 3968 5 3969
refl 19
law 7049
subst 7047 18 2436 7048 7050
subst 7041 7042 31 7046 7051
= 1 7040
+ 6669 1
+ 103 25
= 7054 7055
spec 3851 5 3852
spec 7056 1 7057
subst 7053 19 20 7058 7050
subst 7039 19 31 7052 7059
gen 7060
gen 7061
gen 7062
mp 35 7037 7063
intro 7064
+ 17 13
+ 137 17
= 1 7067
spec 3851 1 3852
spec 3599 5 7069
refl 26
law 7071
subst 7068 26 7066 7070 7072
= 7038 104
refl 20
law 7075
subst 7074 8 13 6068 7076
subst 7039 7066 26 7073 7077
subst 7041 20 26 7078 7058
gen 7079
gen 7080
gen 7081
mp 30 7065 7082
intro 7083
+ 18 172
+ 17 5793
= 7085 7086
imp 21 7087
all 7088
+ 8 0
+ 5 3719
= 7090 7091
ind 21
+ 18 0
= 7094 1
= 18 25
= 1 3721
refl 3719
law 7098
subst 7097 3719 1 3725 7099
refl 8
law 7101
subst 7096 1 3719 7100 7102
add0 8
law 7104
subst 7095 8 7091 7103 7105
mp 7092 7093 7106
+ 6669 6
= 7108 1
s 19
s 7040
= 7111 1
s 20
s 7038
= 7114 1
+ 17 9
+ 103 5810
= 7117 104
refl 7116
law 7119
subst 7118 9 5793 5818 7120
= 1 7117
addS 17 8
law 7123
subst 7122 7116 7113 7124 7120
subst 7115 7116 7086 7121 7125
= 7111 172
refl 7110
law 7128
subst 7127 19 20 308 7129
subst 7112 7113 7086 7126 7130
addS 18 1
law 7132
subst 7109 7110 7086 7131 7133
intro 7134
gen 7135
mp 7089 7107 7136
gen 7137
gen 7138
mp 24 7084 7139
intro 7140
+ 172 5
= 5793 7142
imp 14 7143
all 7144
= 3719 2
ind 14
+ 0 5
= 1 7148
refl 2
law 7150
subst 7149 2 1 6656 7151
subst 6635 1 2 7152 3725
mp 7146 7147 7153
s 13
+ 6 17
= 1 7156
spec 11 1 308
spec 10 5 7158
refl 7142
law 7160
subst 7157 7142 7155 7159 7161
= 5810 172
refl 9
law 7164
subst 7163 8 13 308 7165
subst 5811 7155 7142 7162 7166
subst 6054 9 7142 7167 5815
intro 7168
gen 7169
mp 7145 7154 7170
gen 7171
mp 16 7141 7172
intro 7173
+ 6 172
s 5793
= 7175 7176
imp 10 7177
all 7178
+ 172 0
= 7180 3720
ind 10
+ 6 0
= 7183 1
subst 5998 1 3719 7100 5059
add0 172
law 7186
subst 7184 172 3720 7185 7187
mp 7181 7182 7188
+ 147 6
= 7190 1
s 7
s 6055
= 7193 1
s 9
s 5810
= 7196 172
refl 7195
law 7198
subst 7197 9 5793 5818 7199
= 7193 172
refl 7192
law 7202
subst 7201 7 9 308 7203
subst 7194 7195 7176 7200 7204
addS 6 1
law 7206
subst 7191 7192 7176 7205 7207
intro 7208
gen 7209
mp 7179 7189 7210
gen 7211
mp 12 7174 7212
intro 7213
+ 0 172
= 7215 172
imp 3 7216
all 7217
+ 0 0
= 7219 0
ind 3
add0 0
law 7222
mp 7220 7221 7223
+ 0 6
= 7225 1
s 2
s 7148
= 7228 172
refl 7227
law 7230
subst 7229 2 1 308 7231
addS 0 1
law 7233
subst 7226 7227 172 7232 7234
intro 7235
gen 7236
mp 7218 7224 7237
mp 4 7214 7238"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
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
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n3)) + n8) = (0 + n2)) → False)) → False) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((((∀ n8 : Nat, ((((n6 + n5) + n8) = (n7 + n4)) → False)) → False) → ((∀ n8 : Nat, ((((n0 + ((n3 * n4) + (n2 * n5))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))) → False)) → False)) → ((((∀ n8 : Nat, ((((n0 + ((n3 * n4) + (n2 * n5))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))) → False)) → False) → ((∀ n8 : Nat, ((((n6 + n5) + n8) = (n7 + n4)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n3)) + n8) = (0 + n2))) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((∃ n8 : Nat, (((n6 + n5) + n8) = (n7 + n4))) → (∃ n8 : Nat, (((n0 + ((n3 * n4) + (n2 * n5))) + n8) = (n1 + ((n2 * n4) + (n3 * n5)))))) ∧ ((∃ n8 : Nat, (((n0 + ((n3 * n4) + (n2 * n5))) + n8) = (n1 + ((n2 * n4) + (n3 * n5))))) → (∃ n8 : Nat, (((n6 + n5) + n8) = (n7 + n4))))))))))))))) :=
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
