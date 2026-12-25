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
v n9
+ 0 1
s 2
v n0
+ 3 4
v n10
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n5
+ 0 13
s 14
+ 15 4
v n6
+ 0 17
= 16 18
imp 19 9
all 20
imp 21 9
v n11
v n8
v n3
* 24 25
v n2
* 1 27
+ 26 28
+ 23 29
* 1 25
* 24 27
+ 31 32
+ 6 33
= 30 34
v n7
v n4
v n1
* 37 38
* 13 4
+ 39 40
+ 36 41
* 13 38
* 37 4
+ 43 44
+ 17 45
= 42 46
+ 37 38
+ 48 4
+ 25 27
= 49 50
imp 51 9
all 52
imp 53 9
v n12
* 17 55
* 13 23
+ 56 57
* 36 6
* 24 1
+ 59 60
+ 58 61
+ 62 4
* 13 55
* 17 23
+ 64 65
* 24 6
* 36 1
+ 67 68
+ 66 69
= 63 70
imp 71 9
all 72
imp 73 9
imp 54 74
imp 74 54
imp 76 9
imp 75 77
imp 78 9
imp 47 79
imp 35 80
imp 22 81
imp 12 82
all 83
all 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
+ 107 5
+ 141 1
= 142 18
imp 143 89
all 144
imp 145 89
imp 146 112
all 147
all 148
all 149
s 17
+ 151 1
= 152 6
imp 153 89
all 154
imp 155 89
imp 103 156
all 157
all 158
= 7 5
imp 160 89
all 161
imp 162 89
imp 163 89
all 164
= 1 0
imp 166 89
s 1
= 5 168
imp 169 89
all 170
imp 171 89
imp 167 172
all 173
imp 103 89
= 8 17
imp 176 89
all 177
imp 178 89
imp 175 179
all 180
all 181
imp 99 89
= 152 5
imp 184 89
all 185
imp 186 89
imp 183 187
imp 103 188
all 189
all 190
imp 179 99
imp 103 192
all 193
all 194
= 8 0
imp 196 166
all 197
all 198
* 17 168
* 5 168
= 200 201
imp 202 37
imp 112 203
all 204
all 205
all 206
all 203
all 208
all 209
* 107 6
+ 211 1
* 17 6
= 212 213
imp 214 89
all 215
imp 216 89
imp 217 112
all 218
all 219
all 220
s 107
+ 222 1
= 223 122
imp 224 89
all 225
imp 226 89
* 17 122
* 5 107
+ 228 229
+ 230 1
* 5 122
* 17 107
+ 232 233
= 231 234
imp 235 89
all 236
imp 237 89
imp 103 238
imp 227 239
all 240
all 241
all 242
all 243
imp 238 103
imp 227 245
all 246
all 247
all 248
all 249
= 7 17
imp 251 89
all 252
imp 253 89
* 107 17
* 122 5
+ 255 256
s 257
+ 258 1
+ 128 130
= 259 260
imp 261 89
all 262
imp 263 89
imp 254 264
imp 227 265
all 266
all 267
all 268
all 269
v n6
v n12
* 271 272
v n5
v n11
* 274 275
+ 273 276
v n7
v n10
* 278 279
v n8
v n9
* 281 282
+ 280 283
+ 277 284
+ 285 1
* 274 272
* 271 275
+ 287 288
* 281 279
* 278 282
+ 290 291
+ 289 292
= 286 293
imp 294 89
all 295
imp 296 89
+ 122 5
+ 298 1
+ 107 17
= 299 300
imp 301 89
all 302
imp 303 89
imp 297 304
imp 304 297
hyp
* 279 271
* 282 274
+ 308 309
* 298 310
* 282 271
* 279 274
+ 312 313
* 300 314
+ 311 315
+ 316 1
* 300 310
* 298 314
+ 318 319
= 317 320
imp 321 89
all 322
imp 323 89
v n13
* 278 325
+ 326 273
* 281 275
* 282 279
+ 328 329
+ 327 330
+ 331 1
* 271 325
* 278 272
+ 333 334
* 282 275
+ 336 290
+ 335 337
= 332 338
imp 339 89
all 340
imp 341 89
spec 340 1 307
* 282 122
* 279 107
+ 344 345
+ 272 346
* 347 271
* 279 122
* 282 107
+ 349 350
+ 275 351
* 352 274
+ 348 353
* 274 17
* 271 5
+ 355 356
+ 281 357
* 358 282
* 271 17
* 274 5
+ 360 361
+ 278 362
* 363 279
+ 359 364
+ 354 365
* 317 51
* 320 0
+ 367 368
+ 366 369
* 352 271
* 347 274
+ 371 372
* 363 282
* 358 279
+ 374 375
+ 373 376
* 320 51
* 317 0
+ 378 379
+ 377 380
= 370 381
+ 286 381
+ 293 381
= 383 384
+ 331 5
+ 386 1
+ 338 1
= 387 388
= 386 338
imp 389 390
v n14
* 281 392
+ 393 326
* 282 272
* 279 275
+ 395 396
+ 394 397
+ 398 17
+ 399 1
= 400 8
= 399 5
imp 401 402
all 403
spec 40 286 307
spec 404 293 405
spec 391 381 406
mp 385 407 307
intro 408
* 275 274
+ 410 349
+ 272 411
* 412 278
* 275 122
+ 313 414
+ 325 415
* 416 271
+ 413 417
* 278 107
+ 419 360
+ 281 420
* 421 279
* 271 107
* 278 17
+ 423 424
+ 282 425
* 426 275
+ 422 427
+ 418 428
+ 122 107
* 275 278
+ 431 308
* 430 432
+ 274 17
* 279 278
* 275 271
+ 435 436
* 434 437
+ 433 438
* 439 51
* 434 432
* 430 437
+ 441 442
+ 443 5
* 444 0
+ 440 445
+ 429 446
+ 386 447
= 448 1
+ 293 370
+ 338 447
= 388 451
* 416 278
* 412 271
+ 453 454
* 426 279
* 421 275
+ 456 457
+ 455 458
* 444 51
* 439 0
+ 460 461
+ 459 462
= 1 463
refl 370
law 465
subst 464 370 381 307 466
refl 384
law 468
subst 452 381 370 467 469
* 274 282
* 5 471
* 274 279
* 5 473
* 271 282
* 5 475
* 271 279
* 5 477
* 17 471
* 17 473
* 17 475
* 17 477
* 107 471
* 107 473
* 107 475
* 107 477
* 122 471
* 122 473
* 122 475
* 122 477
+ 283 290
+ 280 491
+ 291 492
+ 273 493
+ 288 494
+ 287 495
+ 276 496
+ 490 497
+ 489 498
+ 488 499
+ 487 500
+ 486 501
+ 485 502
+ 484 503
+ 483 504
+ 482 505
+ 481 506
+ 480 507
+ 479 508
+ 478 509
+ 476 510
+ 474 511
+ 472 512
+ 1 513
+ 338 463
= 1 515
= 515 1
+ 291 290
+ 288 518
+ 287 519
+ 273 284
+ 276 521
+ 490 522
+ 489 523
+ 488 524
+ 487 525
+ 486 526
+ 485 527
+ 484 528
+ 483 529
+ 482 530
+ 481 531
+ 480 532
+ 479 533
+ 478 534
+ 476 535
+ 474 536
+ 472 537
+ 1 538
+ 520 539
+ 290 336
+ 334 541
+ 333 542
* 17 288
* 17 280
* 278 275
* 17 546
* 107 288
* 107 280
* 107 546
* 122 288
* 122 280
* 122 546
* 274 477
* 274 288
* 274 280
* 274 546
+ 326 330
+ 273 558
+ 557 559
+ 556 560
+ 555 561
+ 554 562
+ 553 563
+ 552 564
+ 551 565
+ 490 566
+ 550 567
+ 549 568
+ 548 569
+ 486 570
+ 547 571
+ 545 572
+ 544 573
+ 482 574
+ 5 575
+ 543 576
= 577 1
+ 276 495
+ 490 579
+ 489 580
+ 488 581
+ 487 582
+ 486 583
+ 485 584
+ 484 585
+ 483 586
+ 482 587
+ 481 588
+ 480 589
+ 479 590
+ 478 591
+ 476 592
+ 474 593
+ 472 594
+ 1 595
+ 287 596
+ 329 336
+ 328 598
+ 290 599
+ 326 600
+ 334 601
+ 273 602
+ 557 603
+ 556 604
+ 555 605
+ 554 606
+ 553 607
+ 552 608
+ 551 609
+ 490 610
+ 550 611
+ 549 612
+ 548 613
+ 486 614
+ 547 615
+ 545 616
+ 544 617
+ 482 618
+ 5 619
+ 333 620
= 621 1
+ 287 595
+ 1 623
+ 333 619
+ 5 625
= 626 8
= 625 1
+ 287 594
+ 472 629
+ 333 618
+ 482 631
+ 482 1
= 632 633
= 631 1
+ 287 593
+ 474 636
+ 333 617
+ 544 638
+ 544 1
= 639 640
= 638 1
+ 287 592
+ 476 643
+ 333 616
+ 545 645
+ 545 1
= 646 647
= 645 1
+ 287 591
+ 478 650
+ 333 615
+ 547 652
+ 547 1
= 653 654
= 652 1
+ 287 590
+ 479 657
+ 333 614
+ 486 659
+ 486 1
= 660 661
= 659 1
+ 287 589
+ 480 664
+ 333 613
+ 548 666
+ 548 1
= 667 668
= 666 1
+ 287 588
+ 481 671
+ 333 612
+ 549 673
+ 549 1
= 674 675
= 673 1
+ 287 587
+ 482 678
+ 333 611
+ 550 680
+ 550 1
= 681 682
= 680 1
+ 287 586
+ 483 685
+ 333 610
+ 490 687
+ 490 1
= 688 689
= 687 1
+ 287 585
+ 484 692
+ 333 609
+ 551 694
+ 551 1
= 695 696
= 694 1
+ 287 584
+ 485 699
+ 333 608
+ 552 701
+ 552 1
= 702 703
= 701 1
+ 287 583
+ 486 706
+ 333 607
+ 553 708
+ 553 1
= 709 710
= 708 1
+ 287 582
+ 487 713
+ 333 606
+ 554 715
+ 554 1
= 716 717
= 715 1
+ 287 581
+ 488 720
+ 333 605
+ 555 722
+ 555 1
= 723 724
= 722 1
+ 287 580
+ 489 727
+ 333 604
+ 556 729
+ 556 1
= 730 731
= 729 1
+ 287 579
+ 490 734
+ 333 603
+ 557 736
+ 557 1
= 737 738
+ 273 1
+ 333 740
+ 333 1
+ 273 742
= 741 743
* 278 392
+ 745 8
+ 745 1
+ 5 747
= 746 748
all 749
spec 34 287 307
spec 750 276 751
spec 744 495 752
refl 735
law 754
subst 739 734 497 753 755
+ 333 738
+ 557 742
= 757 758
spec 750 490 751
spec 759 579 760
subst 733 735 498 756 761
refl 728
law 763
subst 732 727 498 762 764
+ 333 731
+ 556 742
= 766 767
spec 750 489 751
spec 768 580 769
subst 726 728 499 765 770
refl 721
law 772
subst 725 720 499 771 773
+ 333 724
+ 555 742
= 775 776
spec 750 488 751
spec 777 581 778
subst 719 721 500 774 779
refl 714
law 781
subst 718 713 500 780 782
+ 333 717
+ 554 742
= 784 785
spec 750 487 751
spec 786 582 787
subst 712 714 501 783 788
refl 707
law 790
subst 711 706 501 789 791
+ 333 710
+ 553 742
= 793 794
spec 750 486 751
spec 795 583 796
subst 705 707 502 792 797
refl 700
law 799
subst 704 699 502 798 800
+ 333 703
+ 552 742
= 802 803
spec 750 485 751
spec 804 584 805
subst 698 700 503 801 806
refl 693
law 808
subst 697 692 503 807 809
+ 333 696
+ 551 742
= 811 812
spec 750 484 751
spec 813 585 814
subst 691 693 504 810 815
refl 686
law 817
subst 690 685 504 816 818
+ 333 689
+ 490 742
= 820 821
spec 750 483 751
spec 822 586 823
subst 684 686 505 819 824
refl 679
law 826
subst 683 678 505 825 827
+ 333 682
+ 550 742
= 829 830
spec 750 482 751
spec 831 587 832
subst 677 679 506 828 833
refl 672
law 835
subst 676 671 506 834 836
+ 333 675
+ 549 742
= 838 839
spec 750 481 751
spec 840 588 841
subst 670 672 507 837 842
refl 665
law 844
subst 669 664 507 843 845
+ 333 668
+ 548 742
= 847 848
spec 750 480 751
spec 849 589 850
subst 663 665 508 846 851
refl 658
law 853
subst 662 657 508 852 854
+ 333 661
+ 486 742
= 856 857
spec 750 479 751
spec 858 590 859
subst 656 658 509 855 860
refl 651
law 862
subst 655 650 509 861 863
+ 333 654
+ 547 742
= 865 866
spec 750 478 751
spec 867 591 868
subst 649 651 510 864 869
refl 644
law 871
subst 648 643 510 870 872
+ 333 647
+ 545 742
= 874 875
spec 750 476 751
spec 876 592 877
subst 642 644 511 873 878
refl 637
law 880
subst 641 636 511 879 881
+ 333 640
+ 544 742
= 883 884
spec 750 474 751
spec 885 593 886
subst 635 637 512 882 887
refl 630
law 889
subst 634 629 512 888 890
+ 333 633
+ 482 742
= 892 893
spec 750 472 751
spec 894 594 895
subst 628 630 513 891 896
refl 624
law 898
subst 627 623 513 897 899
+ 333 8
+ 5 742
= 901 902
spec 750 1 751
spec 903 595 904
subst 622 624 514 900 905
+ 519 539
+ 287 907
+ 542 576
+ 333 909
= 910 742
= 909 1
+ 276 494
+ 490 913
+ 489 914
+ 488 915
+ 487 916
+ 486 917
+ 485 918
+ 484 919
+ 483 920
+ 482 921
+ 481 922
+ 480 923
+ 479 924
+ 478 925
+ 476 926
+ 474 927
+ 472 928
+ 1 929
+ 288 930
+ 273 601
+ 557 932
+ 556 933
+ 555 934
+ 554 935
+ 553 936
+ 552 937
+ 551 938
+ 490 939
+ 550 940
+ 549 941
+ 548 942
+ 486 943
+ 547 944
+ 545 945
+ 544 946
+ 482 947
+ 5 948
+ 334 949
= 950 1
+ 288 929
+ 1 952
+ 334 948
+ 5 954
= 955 8
= 954 1
+ 288 928
+ 472 958
+ 334 947
+ 482 960
= 961 633
= 960 1
+ 288 927
+ 474 964
+ 334 946
+ 544 966
= 967 640
= 966 1
+ 288 926
+ 476 970
+ 334 945
+ 545 972
= 973 647
= 972 1
+ 288 925
+ 478 976
+ 334 944
+ 547 978
= 979 654
= 978 1
+ 288 924
+ 479 982
+ 334 943
+ 486 984
= 985 661
= 984 1
+ 288 923
+ 480 988
+ 334 942
+ 548 990
= 991 668
= 990 1
+ 288 922
+ 481 994
+ 334 941
+ 549 996
= 997 675
= 996 1
+ 288 921
+ 482 1000
+ 334 940
+ 550 1002
= 1003 682
= 1002 1
+ 288 920
+ 483 1006
+ 334 939
+ 490 1008
= 1009 689
= 1008 1
+ 288 919
+ 484 1012
+ 334 938
+ 551 1014
= 1015 696
= 1014 1
+ 288 918
+ 485 1018
+ 334 937
+ 552 1020
= 1021 703
= 1020 1
+ 288 917
+ 486 1024
+ 334 936
+ 553 1026
= 1027 710
= 1026 1
+ 288 916
+ 487 1030
+ 334 935
+ 554 1032
= 1033 717
= 1032 1
+ 288 915
+ 488 1036
+ 334 934
+ 555 1038
= 1039 724
= 1038 1
+ 288 914
+ 489 1042
+ 334 933
+ 556 1044
= 1045 731
= 1044 1
+ 288 913
+ 490 1048
+ 334 932
+ 557 1050
= 1051 738
+ 334 740
+ 334 1
+ 273 1054
= 1053 1055
* 281 325
+ 1057 8
+ 1057 1
+ 5 1059
= 1058 1060
all 1061
spec 34 288 307
spec 1062 276 1063
spec 1056 494 1064
refl 1049
law 1066
subst 1052 1048 579 1065 1067
+ 334 738
+ 557 1054
= 1069 1070
spec 1062 490 1063
spec 1071 913 1072
subst 1047 1049 580 1068 1073
refl 1043
law 1075
subst 1046 1042 580 1074 1076
+ 334 731
+ 556 1054
= 1078 1079
spec 1062 489 1063
spec 1080 914 1081
subst 1041 1043 581 1077 1082
refl 1037
law 1084
subst 1040 1036 581 1083 1085
+ 334 724
+ 555 1054
= 1087 1088
spec 1062 488 1063
spec 1089 915 1090
subst 1035 1037 582 1086 1091
refl 1031
law 1093
subst 1034 1030 582 1092 1094
+ 334 717
+ 554 1054
= 1096 1097
spec 1062 487 1063
spec 1098 916 1099
subst 1029 1031 583 1095 1100
refl 1025
law 1102
subst 1028 1024 583 1101 1103
+ 334 710
+ 553 1054
= 1105 1106
spec 1062 486 1063
spec 1107 917 1108
subst 1023 1025 584 1104 1109
refl 1019
law 1111
subst 1022 1018 584 1110 1112
+ 334 703
+ 552 1054
= 1114 1115
spec 1062 485 1063
spec 1116 918 1117
subst 1017 1019 585 1113 1118
refl 1013
law 1120
subst 1016 1012 585 1119 1121
+ 334 696
+ 551 1054
= 1123 1124
spec 1062 484 1063
spec 1125 919 1126
subst 1011 1013 586 1122 1127
refl 1007
law 1129
subst 1010 1006 586 1128 1130
+ 334 689
+ 490 1054
= 1132 1133
spec 1062 483 1063
spec 1134 920 1135
subst 1005 1007 587 1131 1136
refl 1001
law 1138
subst 1004 1000 587 1137 1139
+ 334 682
+ 550 1054
= 1141 1142
spec 1062 482 1063
spec 1143 921 1144
subst 999 1001 588 1140 1145
refl 995
law 1147
subst 998 994 588 1146 1148
+ 334 675
+ 549 1054
= 1150 1151
spec 1062 481 1063
spec 1152 922 1153
subst 993 995 589 1149 1154
refl 989
law 1156
subst 992 988 589 1155 1157
+ 334 668
+ 548 1054
= 1159 1160
spec 1062 480 1063
spec 1161 923 1162
subst 987 989 590 1158 1163
refl 983
law 1165
subst 986 982 590 1164 1166
+ 334 661
+ 486 1054
= 1168 1169
spec 1062 479 1063
spec 1170 924 1171
subst 981 983 591 1167 1172
refl 977
law 1174
subst 980 976 591 1173 1175
+ 334 654
+ 547 1054
= 1177 1178
spec 1062 478 1063
spec 1179 925 1180
subst 975 977 592 1176 1181
refl 971
law 1183
subst 974 970 592 1182 1184
+ 334 647
+ 545 1054
= 1186 1187
spec 1062 476 1063
spec 1188 926 1189
subst 969 971 593 1185 1190
refl 965
law 1192
subst 968 964 593 1191 1193
+ 334 640
+ 544 1054
= 1195 1196
spec 1062 474 1063
spec 1197 927 1198
subst 963 965 594 1194 1199
refl 959
law 1201
subst 962 958 594 1200 1202
+ 334 633
+ 482 1054
= 1204 1205
spec 1062 472 1063
spec 1206 928 1207
subst 957 959 595 1203 1208
refl 953
law 1210
subst 956 952 595 1209 1211
+ 334 8
+ 5 1054
= 1213 1214
spec 1062 1 1063
spec 1215 929 1216
subst 951 953 596 1212 1217
+ 518 539
+ 288 1219
+ 541 576
+ 334 1221
= 1222 1054
= 1221 1
+ 273 492
+ 276 1225
+ 490 1226
+ 489 1227
+ 488 1228
+ 487 1229
+ 486 1230
+ 485 1231
+ 484 1232
+ 483 1233
+ 482 1234
+ 481 1235
+ 480 1236
+ 479 1237
+ 478 1238
+ 476 1239
+ 474 1240
+ 472 1241
+ 1 1242
+ 291 1243
+ 326 599
+ 273 1245
+ 557 1246
+ 556 1247
+ 555 1248
+ 554 1249
+ 553 1250
+ 552 1251
+ 551 1252
+ 490 1253
+ 550 1254
+ 549 1255
+ 548 1256
+ 486 1257
+ 547 1258
+ 545 1259
+ 544 1260
+ 482 1261
+ 5 1262
+ 290 1263
= 1264 1
+ 291 1242
+ 1 1266
+ 290 1262
+ 5 1268
= 1269 8
= 1268 1
+ 291 1241
+ 472 1272
+ 290 1261
+ 482 1274
= 1275 633
= 1274 1
+ 291 1240
+ 474 1278
+ 290 1260
+ 544 1280
= 1281 640
= 1280 1
+ 291 1239
+ 476 1284
+ 290 1259
+ 545 1286
= 1287 647
= 1286 1
+ 291 1238
+ 478 1290
+ 290 1258
+ 547 1292
= 1293 654
= 1292 1
+ 291 1237
+ 479 1296
+ 290 1257
+ 486 1298
= 1299 661
= 1298 1
+ 291 1236
+ 480 1302
+ 290 1256
+ 548 1304
= 1305 668
= 1304 1
+ 291 1235
+ 481 1308
+ 290 1255
+ 549 1310
= 1311 675
= 1310 1
+ 291 1234
+ 482 1314
+ 290 1254
+ 550 1316
= 1317 682
= 1316 1
+ 291 1233
+ 483 1320
+ 290 1253
+ 490 1322
= 1323 689
= 1322 1
+ 291 1232
+ 484 1326
+ 290 1252
+ 551 1328
= 1329 696
= 1328 1
+ 291 1231
+ 485 1332
+ 290 1251
+ 552 1334
= 1335 703
= 1334 1
+ 291 1230
+ 486 1338
+ 290 1250
+ 553 1340
= 1341 710
= 1340 1
+ 291 1229
+ 487 1344
+ 290 1249
+ 554 1346
= 1347 717
= 1346 1
+ 291 1228
+ 488 1350
+ 290 1248
+ 555 1352
= 1353 724
= 1352 1
+ 291 1227
+ 489 1356
+ 290 1247
+ 556 1358
= 1359 731
= 1358 1
+ 291 1226
+ 490 1362
+ 290 1246
+ 557 1364
= 1365 738
= 1364 1
+ 291 1225
+ 276 1368
+ 290 1245
+ 273 1370
= 1371 740
+ 326 1
+ 290 1373
+ 290 1
+ 326 1375
= 1374 1376
+ 336 8
+ 336 1
+ 5 1379
= 1378 1380
all 1381
spec 34 291 307
spec 1382 273 1383
spec 1377 492 1384
refl 1369
law 1386
subst 1372 1368 494 1385 1387
+ 290 740
+ 273 1375
= 1389 1390
spec 1382 276 1383
spec 1391 1225 1392
subst 1367 1369 913 1388 1393
refl 1363
law 1395
subst 1366 1362 913 1394 1396
+ 290 738
+ 557 1375
= 1398 1399
spec 1382 490 1383
spec 1400 1226 1401
subst 1361 1363 914 1397 1402
refl 1357
law 1404
subst 1360 1356 914 1403 1405
+ 290 731
+ 556 1375
= 1407 1408
spec 1382 489 1383
spec 1409 1227 1410
subst 1355 1357 915 1406 1411
refl 1351
law 1413
subst 1354 1350 915 1412 1414
+ 290 724
+ 555 1375
= 1416 1417
spec 1382 488 1383
spec 1418 1228 1419
subst 1349 1351 916 1415 1420
refl 1345
law 1422
subst 1348 1344 916 1421 1423
+ 290 717
+ 554 1375
= 1425 1426
spec 1382 487 1383
spec 1427 1229 1428
subst 1343 1345 917 1424 1429
refl 1339
law 1431
subst 1342 1338 917 1430 1432
+ 290 710
+ 553 1375
= 1434 1435
spec 1382 486 1383
spec 1436 1230 1437
subst 1337 1339 918 1433 1438
refl 1333
law 1440
subst 1336 1332 918 1439 1441
+ 290 703
+ 552 1375
= 1443 1444
spec 1382 485 1383
spec 1445 1231 1446
subst 1331 1333 919 1442 1447
refl 1327
law 1449
subst 1330 1326 919 1448 1450
+ 290 696
+ 551 1375
= 1452 1453
spec 1382 484 1383
spec 1454 1232 1455
subst 1325 1327 920 1451 1456
refl 1321
law 1458
subst 1324 1320 920 1457 1459
+ 290 689
+ 490 1375
= 1461 1462
spec 1382 483 1383
spec 1463 1233 1464
subst 1319 1321 921 1460 1465
refl 1315
law 1467
subst 1318 1314 921 1466 1468
+ 290 682
+ 550 1375
= 1470 1471
spec 1382 482 1383
spec 1472 1234 1473
subst 1313 1315 922 1469 1474
refl 1309
law 1476
subst 1312 1308 922 1475 1477
+ 290 675
+ 549 1375
= 1479 1480
spec 1382 481 1383
spec 1481 1235 1482
subst 1307 1309 923 1478 1483
refl 1303
law 1485
subst 1306 1302 923 1484 1486
+ 290 668
+ 548 1375
= 1488 1489
spec 1382 480 1383
spec 1490 1236 1491
subst 1301 1303 924 1487 1492
refl 1297
law 1494
subst 1300 1296 924 1493 1495
+ 290 661
+ 486 1375
= 1497 1498
spec 1382 479 1383
spec 1499 1237 1500
subst 1295 1297 925 1496 1501
refl 1291
law 1503
subst 1294 1290 925 1502 1504
+ 290 654
+ 547 1375
= 1506 1507
spec 1382 478 1383
spec 1508 1238 1509
subst 1289 1291 926 1505 1510
refl 1285
law 1512
subst 1288 1284 926 1511 1513
+ 290 647
+ 545 1375
= 1515 1516
spec 1382 476 1383
spec 1517 1239 1518
subst 1283 1285 927 1514 1519
refl 1279
law 1521
subst 1282 1278 927 1520 1522
+ 290 640
+ 544 1375
= 1524 1525
spec 1382 474 1383
spec 1526 1240 1527
subst 1277 1279 928 1523 1528
refl 1273
law 1530
subst 1276 1272 928 1529 1531
+ 290 633
+ 482 1375
= 1533 1534
spec 1382 472 1383
spec 1535 1241 1536
subst 1271 1273 929 1532 1537
refl 1267
law 1539
subst 1270 1266 929 1538 1540
+ 290 8
+ 5 1375
= 1542 1543
spec 1382 1 1383
spec 1544 1242 1545
subst 1265 1267 930 1541 1546
+ 290 539
+ 291 1548
+ 336 576
+ 290 1550
= 1551 1375
= 1550 1
+ 290 538
+ 1 1554
+ 336 575
+ 5 1556
= 1557 8
= 1556 1
+ 290 537
+ 472 1560
+ 336 574
+ 482 1562
= 1563 633
= 1562 1
+ 290 536
+ 474 1566
+ 336 573
+ 544 1568
= 1569 640
= 1568 1
+ 290 535
+ 476 1572
+ 336 572
+ 545 1574
= 1575 647
= 1574 1
+ 290 534
+ 478 1578
+ 336 571
+ 547 1580
= 1581 654
= 1580 1
+ 290 533
+ 479 1584
+ 336 570
+ 486 1586
= 1587 661
= 1586 1
+ 290 532
+ 480 1590
+ 336 569
+ 548 1592
= 1593 668
= 1592 1
+ 290 531
+ 481 1596
+ 336 568
+ 549 1598
= 1599 675
= 1598 1
+ 290 530
+ 482 1602
+ 336 567
+ 550 1604
= 1605 682
= 1604 1
+ 290 529
+ 483 1608
+ 336 566
+ 490 1610
= 1611 689
= 1610 1
+ 290 528
+ 484 1614
+ 336 565
+ 551 1616
= 1617 696
= 1616 1
+ 290 527
+ 485 1620
+ 336 564
+ 552 1622
= 1623 703
= 1622 1
+ 290 526
+ 486 1626
+ 336 563
+ 553 1628
= 1629 710
= 1628 1
+ 290 525
+ 487 1632
+ 336 562
+ 554 1634
= 1635 717
= 1634 1
+ 290 524
+ 488 1638
+ 336 561
+ 555 1640
= 1641 724
= 1640 1
+ 290 523
+ 489 1644
+ 336 560
+ 556 1646
= 1647 731
= 1646 1
+ 290 522
+ 490 1650
+ 336 559
+ 557 1652
= 1653 738
= 1652 1
+ 290 521
+ 276 1656
+ 336 558
+ 273 1658
= 1659 740
= 1658 1
+ 290 284
+ 273 1662
+ 336 330
+ 326 1664
= 1665 1373
= 1664 1
+ 290 283
+ 280 1668
+ 336 329
+ 328 1670
+ 328 1
= 1671 1672
+ 1 336
= 1379 1674
spec 15 290 307
spec 1675 283 1676
refl 1669
law 1678
subst 1673 1668 491 1677 1679
+ 336 1672
+ 328 1379
= 1681 1682
* 279 272
+ 1684 8
+ 1684 1
+ 5 1686
= 1685 1687
all 1688
spec 34 290 307
spec 1689 280 1690
spec 1683 283 1691
subst 1667 1669 492 1680 1692
refl 1663
law 1694
subst 1666 1662 492 1693 1695
+ 336 1373
+ 326 1379
= 1697 1698
spec 1689 273 1690
spec 1699 284 1700
subst 1661 1663 1225 1696 1701
refl 1657
law 1703
subst 1660 1656 1225 1702 1704
+ 336 740
+ 273 1379
= 1706 1707
spec 1689 276 1690
spec 1708 521 1709
subst 1655 1657 1226 1705 1710
refl 1651
law 1712
subst 1654 1650 1226 1711 1713
+ 336 738
+ 557 1379
= 1715 1716
spec 1689 490 1690
spec 1717 522 1718
subst 1649 1651 1227 1714 1719
refl 1645
law 1721
subst 1648 1644 1227 1720 1722
+ 336 731
+ 556 1379
= 1724 1725
spec 1689 489 1690
spec 1726 523 1727
subst 1643 1645 1228 1723 1728
refl 1639
law 1730
subst 1642 1638 1228 1729 1731
+ 336 724
+ 555 1379
= 1733 1734
spec 1689 488 1690
spec 1735 524 1736
subst 1637 1639 1229 1732 1737
refl 1633
law 1739
subst 1636 1632 1229 1738 1740
+ 336 717
+ 554 1379
= 1742 1743
spec 1689 487 1690
spec 1744 525 1745
subst 1631 1633 1230 1741 1746
refl 1627
law 1748
subst 1630 1626 1230 1747 1749
+ 336 710
+ 553 1379
= 1751 1752
spec 1689 486 1690
spec 1753 526 1754
subst 1625 1627 1231 1750 1755
refl 1621
law 1757
subst 1624 1620 1231 1756 1758
+ 336 703
+ 552 1379
= 1760 1761
spec 1689 485 1690
spec 1762 527 1763
subst 1619 1621 1232 1759 1764
refl 1615
law 1766
subst 1618 1614 1232 1765 1767
+ 336 696
+ 551 1379
= 1769 1770
spec 1689 484 1690
spec 1771 528 1772
subst 1613 1615 1233 1768 1773
refl 1609
law 1775
subst 1612 1608 1233 1774 1776
+ 336 689
+ 490 1379
= 1778 1779
spec 1689 483 1690
spec 1780 529 1781
subst 1607 1609 1234 1777 1782
refl 1603
law 1784
subst 1606 1602 1234 1783 1785
+ 336 682
+ 550 1379
= 1787 1788
spec 1689 482 1690
spec 1789 530 1790
subst 1601 1603 1235 1786 1791
refl 1597
law 1793
subst 1600 1596 1235 1792 1794
+ 336 675
+ 549 1379
= 1796 1797
spec 1689 481 1690
spec 1798 531 1799
subst 1595 1597 1236 1795 1800
refl 1591
law 1802
subst 1594 1590 1236 1801 1803
+ 336 668
+ 548 1379
= 1805 1806
spec 1689 480 1690
spec 1807 532 1808
subst 1589 1591 1237 1804 1809
refl 1585
law 1811
subst 1588 1584 1237 1810 1812
+ 336 661
+ 486 1379
= 1814 1815
spec 1689 479 1690
spec 1816 533 1817
subst 1583 1585 1238 1813 1818
refl 1579
law 1820
subst 1582 1578 1238 1819 1821
+ 336 654
+ 547 1379
= 1823 1824
spec 1689 478 1690
spec 1825 534 1826
subst 1577 1579 1239 1822 1827
refl 1573
law 1829
subst 1576 1572 1239 1828 1830
+ 336 647
+ 545 1379
= 1832 1833
spec 1689 476 1690
spec 1834 535 1835
subst 1571 1573 1240 1831 1836
refl 1567
law 1838
subst 1570 1566 1240 1837 1839
+ 336 640
+ 544 1379
= 1841 1842
spec 1689 474 1690
spec 1843 536 1844
subst 1565 1567 1241 1840 1845
refl 1561
law 1847
subst 1564 1560 1241 1846 1848
+ 336 633
+ 482 1379
= 1850 1851
spec 1689 472 1690
spec 1852 537 1853
subst 1559 1561 1242 1849 1854
refl 1555
law 1856
subst 1558 1554 1242 1855 1857
spec 1689 1 1690
spec 1381 538 1859
subst 1553 1555 1243 1858 1860
refl 1549
law 1862
subst 1552 1548 1243 1861 1863
+ 541 1
+ 290 1379
= 1865 1866
+ 336 5
+ 1868 1
= 1869 1378
all 1870
spec 23 291 307
spec 1871 290 1872
spec 1867 539 1873
subst 1224 1549 1244 1864 1874
subst 1224 1244 930 1547 1875
refl 1220
law 1877
subst 1223 1219 930 1876 1878
+ 542 1
+ 334 1865
= 1880 1881
+ 1057 5
+ 1883 1
= 1884 1058
all 1885
spec 23 288 307
spec 1886 518 1887
spec 1882 539 1888
subst 912 1220 931 1879 1889
subst 912 931 596 1218 1890
refl 908
law 1892
subst 911 907 596 1891 1893
+ 543 1
+ 333 1880
= 1895 1896
+ 745 5
+ 1898 1
= 1899 746
all 1900
spec 23 287 307
spec 1901 519 1902
spec 1897 539 1903
subst 578 908 597 1894 1904
subst 578 597 514 906 1905
+ 520 370
+ 543 463
= 1908 1895
= 463 1
+ 489 522
+ 488 1911
+ 486 1912
+ 483 1913
+ 482 1914
+ 479 1915
+ 476 1916
+ 474 1917
+ 487 490
+ 485 1919
+ 484 1920
+ 481 1921
+ 480 1922
+ 478 1923
+ 472 1924
+ 1 1925
+ 1918 1926
+ 556 559
+ 555 1928
+ 553 1929
+ 490 1930
+ 550 1931
+ 486 1932
+ 545 1933
+ 544 1934
+ 554 557
+ 552 1936
+ 551 1937
+ 549 1938
+ 548 1939
+ 547 1940
+ 482 1941
+ 5 1942
+ 1935 1943
= 1944 1
+ 472 536
+ 1 1946
+ 474 1947
+ 482 573
+ 5 1949
+ 544 1950
= 1951 1
+ 474 1946
+ 1 1953
+ 544 1949
+ 5 1955
= 1956 8
+ 544 633
+ 482 640
= 1958 1959
* 107 334
+ 1961 8
+ 1961 1
+ 5 1963
= 1962 1964
all 1965
spec 34 474 307
spec 1966 472 1967
spec 1960 536 1968
refl 1954
law 1970
subst 1957 1953 538 1969 1971
+ 544 8
+ 5 640
= 1973 1974
spec 1966 1 1967
spec 1975 1946 1976
subst 1952 1954 539 1972 1977
+ 1917 1926
+ 474 1979
+ 1934 1943
+ 544 1981
= 1982 640
= 1981 1
+ 472 535
+ 1 1985
+ 476 1986
+ 482 572
+ 5 1988
+ 545 1989
= 1990 1
+ 476 1985
+ 1 1992
+ 545 1988
+ 5 1994
= 1995 8
+ 545 633
+ 482 647
= 1997 1998
* 107 328
+ 2000 8
+ 2000 1
+ 5 2002
= 2001 2003
all 2004
spec 34 476 307
spec 2005 472 2006
spec 1999 535 2007
refl 1993
law 2009
subst 1996 1992 1946 2008 2010
+ 545 8
+ 5 647
= 2012 2013
spec 2005 1 2006
spec 2014 1985 2015
subst 1991 1993 1947 2011 2016
+ 1916 1926
+ 476 2018
+ 1933 1943
+ 545 2020
= 2021 647
= 2020 1
+ 478 533
+ 472 2024
+ 1 2025
+ 479 2026
+ 547 570
+ 482 2028
+ 5 2029
+ 486 2030
= 2031 1
+ 479 2025
+ 1 2033
+ 486 2029
+ 5 2035
= 2036 8
= 2035 1
+ 479 2024
+ 472 2039
+ 486 2028
+ 482 2041
= 2042 633
+ 486 654
+ 547 661
= 2044 2045
+ 553 8
+ 5 710
= 2047 2048
all 2049
spec 34 479 307
spec 2050 478 2051
spec 2046 533 2052
refl 2040
law 2054
subst 2043 2039 535 2053 2055
+ 486 633
+ 482 661
= 2057 2058
spec 2050 472 2051
spec 2059 2024 2060
subst 2038 2040 1985 2056 2061
refl 2034
law 2063
subst 2037 2033 1985 2062 2064
+ 486 8
+ 5 661
= 2066 2067
spec 2050 1 2051
spec 2068 2025 2069
subst 2032 2034 1986 2065 2070
+ 1915 1926
+ 479 2072
+ 1932 1943
+ 486 2074
= 2075 661
= 2074 1
+ 481 530
+ 480 2078
+ 478 2079
+ 472 2080
+ 1 2081
+ 482 2082
+ 549 567
+ 548 2084
+ 547 2085
+ 482 2086
+ 5 2087
+ 550 2088
= 2089 1
+ 482 2081
+ 1 2091
+ 550 2087
+ 5 2093
= 2094 8
= 2093 1
+ 482 2080
+ 472 2097
+ 550 2086
+ 482 2099
= 2100 633
= 2099 1
+ 482 2079
+ 478 2103
+ 550 2085
+ 547 2105
= 2106 654
= 2105 1
+ 482 2078
+ 480 2109
+ 550 2084
+ 548 2111
= 2112 668
+ 550 675
+ 549 682
= 2114 2115
* 281 272
* 122 2117
+ 2118 8
+ 2118 1
+ 5 2120
= 2119 2121
all 2122
spec 34 482 307
spec 2123 481 2124
spec 2116 530 2125
refl 2110
law 2127
subst 2113 2109 532 2126 2128
+ 550 668
+ 548 682
= 2130 2131
spec 2123 480 2124
spec 2132 2078 2133
subst 2108 2110 533 2129 2134
refl 2104
law 2136
subst 2107 2103 533 2135 2137
+ 550 654
+ 547 682
= 2139 2140
spec 2123 478 2124
spec 2141 2079 2142
subst 2102 2104 2024 2138 2143
refl 2098
law 2145
subst 2101 2097 2024 2144 2146
+ 550 633
+ 482 682
= 2148 2149
spec 2123 472 2124
spec 2150 2080 2151
subst 2096 2098 2025 2147 2152
refl 2092
law 2154
subst 2095 2091 2025 2153 2155
+ 550 8
+ 5 682
= 2157 2158
spec 2123 1 2124
spec 2159 2081 2160
subst 2090 2092 2026 2156 2161
+ 1914 1926
+ 482 2163
+ 1931 1943
+ 550 2165
= 2166 682
= 2165 1
+ 481 529
+ 480 2169
+ 478 2170
+ 472 2171
+ 1 2172
+ 483 2173
+ 549 566
+ 548 2175
+ 547 2176
+ 482 2177
+ 5 2178
+ 490 2179
= 2180 1
+ 483 2172
+ 1 2182
+ 490 2178
+ 5 2184
= 2185 8
= 2184 1
+ 483 2171
+ 472 2188
+ 490 2177
+ 482 2190
= 2191 633
= 2190 1
+ 483 2170
+ 478 2194
+ 490 2176
+ 547 2196
= 2197 654
= 2196 1
+ 483 2169
+ 480 2200
+ 490 2175
+ 548 2202
= 2203 668
+ 490 675
+ 549 689
= 2205 2206
+ 557 8
+ 5 738
= 2208 2209
all 2210
spec 34 483 307
spec 2211 481 2212
spec 2207 529 2213
refl 2201
law 2215
subst 2204 2200 2078 2214 2216
+ 490 668
+ 548 689
= 2218 2219
spec 2211 480 2212
spec 2220 2169 2221
subst 2199 2201 2079 2217 2222
refl 2195
law 2224
subst 2198 2194 2079 2223 2225
+ 490 654
+ 547 689
= 2227 2228
spec 2211 478 2212
spec 2229 2170 2230
subst 2193 2195 2080 2226 2231
refl 2189
law 2233
subst 2192 2188 2080 2232 2234
+ 490 633
+ 482 689
= 2236 2237
spec 2211 472 2212
spec 2238 2171 2239
subst 2187 2189 2081 2235 2240
refl 2183
law 2242
subst 2186 2182 2081 2241 2243
+ 490 8
+ 5 689
= 2245 2246
spec 2211 1 2212
spec 2247 2172 2248
subst 2181 2183 2082 2244 2249
+ 1913 1926
+ 483 2251
+ 1930 1943
+ 490 2253
= 2254 689
= 2253 1
+ 485 526
+ 484 2257
+ 481 2258
+ 480 2259
+ 478 2260
+ 472 2261
+ 1 2262
+ 486 2263
+ 552 563
+ 551 2265
+ 549 2266
+ 548 2267
+ 547 2268
+ 482 2269
+ 5 2270
+ 553 2271
= 2272 1
+ 486 2262
+ 1 2274
+ 553 2270
+ 5 2276
= 2277 8
= 2276 1
+ 486 2261
+ 472 2280
+ 553 2269
+ 482 2282
= 2283 633
= 2282 1
+ 486 2260
+ 478 2286
+ 553 2268
+ 547 2288
= 2289 654
= 2288 1
+ 486 2259
+ 480 2292
+ 553 2267
+ 548 2294
= 2295 668
= 2294 1
+ 486 2258
+ 481 2298
+ 553 2266
+ 549 2300
= 2301 675
= 2300 1
+ 486 2257
+ 484 2304
+ 553 2265
+ 551 2306
= 2307 696
+ 553 703
+ 552 710
= 2309 2310
* 274 2117
+ 2312 8
+ 2312 1
+ 5 2314
= 2313 2315
all 2316
spec 34 486 307
spec 2317 485 2318
spec 2311 526 2319
refl 2305
law 2321
subst 2308 2304 528 2320 2322
+ 553 696
+ 551 710
= 2324 2325
spec 2317 484 2318
spec 2326 2257 2327
subst 2303 2305 529 2323 2328
refl 2299
law 2330
subst 2302 2298 529 2329 2331
+ 553 675
+ 549 710
= 2333 2334
spec 2317 481 2318
spec 2335 2258 2336
subst 2297 2299 2169 2332 2337
refl 2293
law 2339
subst 2296 2292 2169 2338 2340
+ 553 668
+ 548 710
= 2342 2343
spec 2317 480 2318
spec 2344 2259 2345
subst 2291 2293 2170 2341 2346
refl 2287
law 2348
subst 2290 2286 2170 2347 2349
+ 553 654
+ 547 710
= 2351 2352
spec 2317 478 2318
spec 2353 2260 2354
subst 2285 2287 2171 2350 2355
refl 2281
law 2357
subst 2284 2280 2171 2356 2358
+ 553 633
+ 482 710
= 2360 2361
spec 2317 472 2318
spec 2362 2261 2363
subst 2279 2281 2172 2359 2364
refl 2275
law 2366
subst 2278 2274 2172 2365 2367
spec 2317 1 2318
spec 2049 2262 2369
subst 2273 2275 2173 2368 2370
+ 1912 1926
+ 486 2372
+ 1929 1943
+ 553 2374
= 2375 710
= 2374 1
+ 487 524
+ 485 2378
+ 484 2379
+ 481 2380
+ 480 2381
+ 478 2382
+ 472 2383
+ 1 2384
+ 488 2385
+ 554 561
+ 552 2387
+ 551 2388
+ 549 2389
+ 548 2390
+ 547 2391
+ 482 2392
+ 5 2393
+ 555 2394
= 2395 1
+ 488 2384
+ 1 2397
+ 555 2393
+ 5 2399
= 2400 8
= 2399 1
+ 488 2383
+ 472 2403
+ 555 2392
+ 482 2405
= 2406 633
= 2405 1
+ 488 2382
+ 478 2409
+ 555 2391
+ 547 2411
= 2412 654
= 2411 1
+ 488 2381
+ 480 2415
+ 555 2390
+ 548 2417
= 2418 668
= 2417 1
+ 488 2380
+ 481 2421
+ 555 2389
+ 549 2423
= 2424 675
= 2423 1
+ 488 2379
+ 484 2427
+ 555 2388
+ 551 2429
= 2430 696
= 2429 1
+ 488 2378
+ 485 2433
+ 555 2387
+ 552 2435
= 2436 703
+ 555 717
+ 554 724
= 2438 2439
* 271 334
+ 2441 8
+ 2441 1
+ 5 2443
= 2442 2444
all 2445
spec 34 488 307
spec 2446 487 2447
spec 2440 524 2448
refl 2434
law 2450
subst 2437 2433 526 2449 2451
+ 555 703
+ 552 724
= 2453 2454
spec 2446 485 2447
spec 2455 2378 2456
subst 2432 2434 2257 2452 2457
refl 2428
law 2459
subst 2431 2427 2257 2458 2460
+ 555 696
+ 551 724
= 2462 2463
spec 2446 484 2447
spec 2464 2379 2465
subst 2426 2428 2258 2461 2466
refl 2422
law 2468
subst 2425 2421 2258 2467 2469
+ 555 675
+ 549 724
= 2471 2472
spec 2446 481 2447
spec 2473 2380 2474
subst 2420 2422 2259 2470 2475
refl 2416
law 2477
subst 2419 2415 2259 2476 2478
+ 555 668
+ 548 724
= 2480 2481
spec 2446 480 2447
spec 2482 2381 2483
subst 2414 2416 2260 2479 2484
refl 2410
law 2486
subst 2413 2409 2260 2485 2487
+ 555 654
+ 547 724
= 2489 2490
spec 2446 478 2447
spec 2491 2382 2492
subst 2408 2410 2261 2488 2493
refl 2404
law 2495
subst 2407 2403 2261 2494 2496
+ 555 633
+ 482 724
= 2498 2499
spec 2446 472 2447
spec 2500 2383 2501
subst 2402 2404 2262 2497 2502
refl 2398
law 2504
subst 2401 2397 2262 2503 2505
+ 555 8
+ 5 724
= 2507 2508
spec 2446 1 2447
spec 2509 2384 2510
subst 2396 2398 2263 2506 2511
+ 1911 1926
+ 488 2513
+ 1928 1943
+ 555 2515
= 2516 724
= 2515 1
+ 487 523
+ 485 2519
+ 484 2520
+ 481 2521
+ 480 2522
+ 478 2523
+ 472 2524
+ 1 2525
+ 489 2526
+ 554 560
+ 552 2528
+ 551 2529
+ 549 2530
+ 548 2531
+ 547 2532
+ 482 2533
+ 5 2534
+ 556 2535
= 2536 1
+ 489 2525
+ 1 2538
+ 556 2534
+ 5 2540
= 2541 8
= 2540 1
+ 489 2524
+ 472 2544
+ 556 2533
+ 482 2546
= 2547 633
= 2546 1
+ 489 2523
+ 478 2550
+ 556 2532
+ 547 2552
= 2553 654
= 2552 1
+ 489 2522
+ 480 2556
+ 556 2531
+ 548 2558
= 2559 668
= 2558 1
+ 489 2521
+ 481 2562
+ 556 2530
+ 549 2564
= 2565 675
= 2564 1
+ 489 2520
+ 484 2568
+ 556 2529
+ 551 2570
= 2571 696
= 2570 1
+ 489 2519
+ 485 2574
+ 556 2528
+ 552 2576
= 2577 703
+ 556 717
+ 554 731
= 2579 2580
* 271 328
+ 2582 8
+ 2582 1
+ 5 2584
= 2583 2585
all 2586
spec 34 489 307
spec 2587 487 2588
spec 2581 523 2589
refl 2575
law 2591
subst 2578 2574 2378 2590 2592
+ 556 703
+ 552 731
= 2594 2595
spec 2587 485 2588
spec 2596 2519 2597
subst 2573 2575 2379 2593 2598
refl 2569
law 2600
subst 2572 2568 2379 2599 2601
+ 556 696
+ 551 731
= 2603 2604
spec 2587 484 2588
spec 2605 2520 2606
subst 2567 2569 2380 2602 2607
refl 2563
law 2609
subst 2566 2562 2380 2608 2610
+ 556 675
+ 549 731
= 2612 2613
spec 2587 481 2588
spec 2614 2521 2615
subst 2561 2563 2381 2611 2616
refl 2557
law 2618
subst 2560 2556 2381 2617 2619
+ 556 668
+ 548 731
= 2621 2622
spec 2587 480 2588
spec 2623 2522 2624
subst 2555 2557 2382 2620 2625
refl 2551
law 2627
subst 2554 2550 2382 2626 2628
+ 556 654
+ 547 731
= 2630 2631
spec 2587 478 2588
spec 2632 2523 2633
subst 2549 2551 2383 2629 2634
refl 2545
law 2636
subst 2548 2544 2383 2635 2637
+ 556 633
+ 482 731
= 2639 2640
spec 2587 472 2588
spec 2641 2524 2642
subst 2543 2545 2384 2638 2643
refl 2539
law 2645
subst 2542 2538 2384 2644 2646
+ 556 8
+ 5 731
= 2648 2649
spec 2587 1 2588
spec 2650 2525 2651
subst 2537 2539 2385 2647 2652
+ 522 1926
+ 489 2654
+ 559 1943
+ 556 2656
= 2657 731
= 2656 1
+ 490 521
+ 487 2660
+ 485 2661
+ 484 2662
+ 481 2663
+ 480 2664
+ 478 2665
+ 472 2666
+ 1 2667
+ 276 2668
+ 557 558
+ 554 2670
+ 552 2671
+ 551 2672
+ 549 2673
+ 548 2674
+ 547 2675
+ 482 2676
+ 5 2677
+ 273 2678
= 2679 1
+ 276 2667
+ 1 2681
+ 273 2677
+ 5 2683
= 2684 8
= 2683 1
+ 276 2666
+ 472 2687
+ 273 2676
+ 482 2689
= 2690 633
= 2689 1
+ 276 2665
+ 478 2693
+ 273 2675
+ 547 2695
= 2696 654
= 2695 1
+ 276 2664
+ 480 2699
+ 273 2674
+ 548 2701
= 2702 668
= 2701 1
+ 276 2663
+ 481 2705
+ 273 2673
+ 549 2707
= 2708 675
= 2707 1
+ 276 2662
+ 484 2711
+ 273 2672
+ 551 2713
= 2714 696
= 2713 1
+ 276 2661
+ 485 2717
+ 273 2671
+ 552 2719
= 2720 703
= 2719 1
+ 276 2660
+ 487 2723
+ 273 2670
+ 554 2725
= 2726 717
+ 273 738
+ 557 740
= 2728 2729
+ 326 8
+ 5 1373
= 2731 2732
all 2733
spec 34 276 307
spec 2734 490 2735
spec 2730 521 2736
refl 2724
law 2738
subst 2727 2723 523 2737 2739
+ 273 717
+ 554 740
= 2741 2742
spec 2734 487 2735
spec 2743 2660 2744
subst 2722 2724 2519 2740 2745
refl 2718
law 2747
subst 2721 2717 2519 2746 2748
+ 273 703
+ 552 740
= 2750 2751
spec 2734 485 2735
spec 2752 2661 2753
subst 2716 2718 2520 2749 2754
refl 2712
law 2756
subst 2715 2711 2520 2755 2757
+ 273 696
+ 551 740
= 2759 2760
spec 2734 484 2735
spec 2761 2662 2762
subst 2710 2712 2521 2758 2763
refl 2706
law 2765
subst 2709 2705 2521 2764 2766
+ 273 675
+ 549 740
= 2768 2769
spec 2734 481 2735
spec 2770 2663 2771
subst 2704 2706 2522 2767 2772
refl 2700
law 2774
subst 2703 2699 2522 2773 2775
+ 273 668
+ 548 740
= 2777 2778
spec 2734 480 2735
spec 2779 2664 2780
subst 2698 2700 2523 2776 2781
refl 2694
law 2783
subst 2697 2693 2523 2782 2784
+ 273 654
+ 547 740
= 2786 2787
spec 2734 478 2735
spec 2788 2665 2789
subst 2692 2694 2524 2785 2790
refl 2688
law 2792
subst 2691 2687 2524 2791 2793
+ 273 633
+ 482 740
= 2795 2796
spec 2734 472 2735
spec 2797 2666 2798
subst 2686 2688 2525 2794 2799
refl 2682
law 2801
subst 2685 2681 2525 2800 2802
+ 273 8
+ 5 740
= 2804 2805
spec 2734 1 2735
spec 2806 2667 2807
subst 2680 2682 2526 2803 2808
+ 521 1926
+ 276 2810
+ 558 1943
+ 273 2812
= 2813 740
= 2812 1
+ 490 284
+ 487 2816
+ 485 2817
+ 484 2818
+ 481 2819
+ 480 2820
+ 478 2821
+ 472 2822
+ 1 2823
+ 273 2824
+ 557 330
+ 554 2826
+ 552 2827
+ 551 2828
+ 549 2829
+ 548 2830
+ 547 2831
+ 482 2832
+ 5 2833
+ 326 2834
= 2835 1
+ 273 2823
+ 1 2837
+ 326 2833
+ 5 2839
= 2840 8
= 2839 1
+ 273 2822
+ 472 2843
+ 326 2832
+ 482 2845
= 2846 633
= 2845 1
+ 273 2821
+ 478 2849
+ 326 2831
+ 547 2851
= 2852 654
= 2851 1
+ 273 2820
+ 480 2855
+ 326 2830
+ 548 2857
= 2858 668
= 2857 1
+ 273 2819
+ 481 2861
+ 326 2829
+ 549 2863
= 2864 675
= 2863 1
+ 273 2818
+ 484 2867
+ 326 2828
+ 551 2869
= 2870 696
= 2869 1
+ 273 2817
+ 485 2873
+ 326 2827
+ 552 2875
= 2876 703
= 2875 1
+ 273 2816
+ 487 2879
+ 326 2826
+ 554 2881
= 2882 717
+ 326 738
+ 557 1373
= 2884 2885
+ 393 8
+ 393 1
+ 5 2888
= 2887 2889
all 2890
spec 34 273 307
spec 2891 490 2892
spec 2886 284 2893
refl 2880
law 2895
subst 2883 2879 2660 2894 2896
+ 326 717
+ 554 1373
= 2898 2899
spec 2891 487 2892
spec 2900 2816 2901
subst 2878 2880 2661 2897 2902
refl 2874
law 2904
subst 2877 2873 2661 2903 2905
+ 326 703
+ 552 1373
= 2907 2908
spec 2891 485 2892
spec 2909 2817 2910
subst 2872 2874 2662 2906 2911
refl 2868
law 2913
subst 2871 2867 2662 2912 2914
+ 326 696
+ 551 1373
= 2916 2917
spec 2891 484 2892
spec 2918 2818 2919
subst 2866 2868 2663 2915 2920
refl 2862
law 2922
subst 2865 2861 2663 2921 2923
+ 326 675
+ 549 1373
= 2925 2926
spec 2891 481 2892
spec 2927 2819 2928
subst 2860 2862 2664 2924 2929
refl 2856
law 2931
subst 2859 2855 2664 2930 2932
+ 326 668
+ 548 1373
= 2934 2935
spec 2891 480 2892
spec 2936 2820 2937
subst 2854 2856 2665 2933 2938
refl 2850
law 2940
subst 2853 2849 2665 2939 2941
+ 326 654
+ 547 1373
= 2943 2944
spec 2891 478 2892
spec 2945 2821 2946
subst 2848 2850 2666 2942 2947
refl 2844
law 2949
subst 2847 2843 2666 2948 2950
+ 326 633
+ 482 1373
= 2952 2953
spec 2891 472 2892
spec 2954 2822 2955
subst 2842 2844 2667 2951 2956
refl 2838
law 2958
subst 2841 2837 2667 2957 2959
spec 2891 1 2892
spec 2733 2823 2961
subst 2836 2838 2668 2960 2962
+ 284 1926
+ 273 2964
+ 330 1943
+ 326 2966
= 2967 1373
= 2966 1
+ 490 283
+ 487 2970
+ 485 2971
+ 484 2972
+ 481 2973
+ 480 2974
+ 478 2975
+ 472 2976
+ 1 2977
+ 280 2978
+ 557 329
+ 554 2980
+ 552 2981
+ 551 2982
+ 549 2983
+ 548 2984
+ 547 2985
+ 482 2986
+ 5 2987
+ 328 2988
= 2989 1
+ 280 2977
+ 1 2991
+ 328 2987
+ 5 2993
= 2994 8
= 2993 1
+ 280 2976
+ 472 2997
+ 328 2986
+ 482 2999
= 3000 633
= 2999 1
+ 280 2975
+ 478 3003
+ 328 2985
+ 547 3005
= 3006 654
= 3005 1
+ 280 2974
+ 480 3009
+ 328 2984
+ 548 3011
= 3012 668
= 3011 1
+ 280 2973
+ 481 3015
+ 328 2983
+ 549 3017
= 3018 675
= 3017 1
+ 280 2972
+ 484 3021
+ 328 2982
+ 551 3023
= 3024 696
= 3023 1
+ 280 2971
+ 485 3027
+ 328 2981
+ 552 3029
= 3030 703
= 3029 1
+ 280 2970
+ 487 3033
+ 328 2980
+ 554 3035
= 3036 717
+ 328 738
+ 557 1672
= 3038 3039
+ 395 8
+ 395 1
+ 5 3042
= 3041 3043
all 3044
spec 34 280 307
spec 3045 490 3046
spec 3040 283 3047
refl 3034
law 3049
subst 3037 3033 2816 3048 3050
+ 328 717
+ 554 1672
= 3052 3053
spec 3045 487 3046
spec 3054 2970 3055
subst 3032 3034 2817 3051 3056
refl 3028
law 3058
subst 3031 3027 2817 3057 3059
+ 328 703
+ 552 1672
= 3061 3062
spec 3045 485 3046
spec 3063 2971 3064
subst 3026 3028 2818 3060 3065
refl 3022
law 3067
subst 3025 3021 2818 3066 3068
+ 328 696
+ 551 1672
= 3070 3071
spec 3045 484 3046
spec 3072 2972 3073
subst 3020 3022 2819 3069 3074
refl 3016
law 3076
subst 3019 3015 2819 3075 3077
+ 328 675
+ 549 1672
= 3079 3080
spec 3045 481 3046
spec 3081 2973 3082
subst 3014 3016 2820 3078 3083
refl 3010
law 3085
subst 3013 3009 2820 3084 3086
+ 328 668
+ 548 1672
= 3088 3089
spec 3045 480 3046
spec 3090 2974 3091
subst 3008 3010 2821 3087 3092
refl 3004
law 3094
subst 3007 3003 2821 3093 3095
+ 328 654
+ 547 1672
= 3097 3098
spec 3045 478 3046
spec 3099 2975 3100
subst 3002 3004 2822 3096 3101
refl 2998
law 3103
subst 3001 2997 2822 3102 3104
+ 328 633
+ 482 1672
= 3106 3107
spec 3045 472 3046
spec 3108 2976 3109
subst 2996 2998 2823 3105 3110
refl 2992
law 3112
subst 2995 2991 2823 3111 3113
+ 328 8
+ 5 1672
= 3115 3116
spec 3045 1 3046
spec 3117 2977 3118
subst 2990 2992 2824 3114 3119
+ 283 1926
+ 280 3121
+ 329 1943
+ 328 3123
= 3124 1672
= 3123 1
+ 283 1925
+ 1 3127
+ 329 1942
+ 5 3129
= 3130 8
= 3129 1
+ 283 1924
+ 472 3133
+ 329 1941
+ 482 3135
= 3136 633
= 3135 1
+ 283 1923
+ 478 3139
+ 329 1940
+ 547 3141
= 3142 654
= 3141 1
+ 283 1922
+ 480 3145
+ 329 1939
+ 548 3147
= 3148 668
= 3147 1
+ 283 1921
+ 481 3151
+ 329 1938
+ 549 3153
= 3154 675
= 3153 1
+ 283 1920
+ 484 3157
+ 329 1937
+ 551 3159
= 3160 696
= 3159 1
+ 283 1919
+ 485 3163
+ 329 1936
+ 552 3165
= 3166 703
= 3165 1
+ 283 490
+ 487 3169
+ 329 557
+ 554 3171
= 3172 717
+ 329 1
+ 1 329
= 3174 3175
spec 15 283 307
spec 3176 490 3177
refl 3170
law 3179
subst 3173 3169 2970 3178 3180
+ 329 717
+ 554 3174
= 3182 3183
+ 396 8
+ 396 1
+ 5 3186
= 3185 3187
all 3188
spec 34 283 307
spec 3189 487 3190
spec 3184 490 3191
subst 3168 3170 2971 3181 3192
refl 3164
law 3194
subst 3167 3163 2971 3193 3195
+ 329 703
+ 552 3174
= 3197 3198
spec 3189 485 3190
spec 3199 1919 3200
subst 3162 3164 2972 3196 3201
refl 3158
law 3203
subst 3161 3157 2972 3202 3204
+ 329 696
+ 551 3174
= 3206 3207
spec 3189 484 3190
spec 3208 1920 3209
subst 3156 3158 2973 3205 3210
refl 3152
law 3212
subst 3155 3151 2973 3211 3213
+ 329 675
+ 549 3174
= 3215 3216
spec 3189 481 3190
spec 3217 1921 3218
subst 3150 3152 2974 3214 3219
refl 3146
law 3221
subst 3149 3145 2974 3220 3222
+ 329 668
+ 548 3174
= 3224 3225
spec 3189 480 3190
spec 3226 1922 3227
subst 3144 3146 2975 3223 3228
refl 3140
law 3230
subst 3143 3139 2975 3229 3231
+ 329 654
+ 547 3174
= 3233 3234
spec 3189 478 3190
spec 3235 1923 3236
subst 3138 3140 2976 3232 3237
refl 3134
law 3239
subst 3137 3133 2976 3238 3240
+ 329 633
+ 482 3174
= 3242 3243
spec 3189 472 3190
spec 3244 1924 3245
subst 3132 3134 2977 3241 3246
refl 3128
law 3248
subst 3131 3127 2977 3247 3249
+ 329 8
+ 5 3174
= 3251 3252
spec 3189 1 3190
spec 3253 1925 3254
subst 3126 3128 2978 3250 3255
refl 3122
law 3257
subst 3125 3121 2978 3256 3258
+ 330 1
+ 328 3174
= 3260 3261
+ 395 5
+ 3263 1
= 3264 3041
all 3265
spec 23 280 307
spec 3266 283 3267
spec 3262 1926 3268
subst 2969 3122 2979 3259 3269
subst 2969 2979 2824 3120 3270
refl 2965
law 3272
subst 2968 2964 2824 3271 3273
+ 558 1
+ 326 3260
= 3275 3276
+ 393 5
+ 3278 1
= 3279 2887
all 3280
spec 23 273 307
spec 3281 284 3282
spec 3277 1926 3283
subst 2815 2965 2825 3274 3284
subst 2815 2825 2668 2963 3285
refl 2811
law 3287
subst 2814 2810 2668 3286 3288
+ 559 1
+ 273 3275
= 3290 3291
+ 326 5
+ 3293 1
= 3294 2731
all 3295
spec 23 276 307
spec 3296 521 3297
spec 3292 1926 3298
subst 2659 2811 2669 3289 3299
subst 2659 2669 2526 2809 3300
refl 2655
law 3302
subst 2658 2654 2526 3301 3303
+ 1928 1
+ 556 3290
= 3305 3306
+ 2582 5
+ 3308 1
= 3309 2583
all 3310
spec 23 489 307
spec 3311 522 3312
spec 3307 1926 3313
subst 2518 2655 2527 3304 3314
subst 2518 2527 2385 2653 3315
refl 2514
law 3317
subst 2517 2513 2385 3316 3318
+ 1929 1
+ 555 3305
= 3320 3321
+ 2441 5
+ 3323 1
= 3324 2442
all 3325
spec 23 488 307
spec 3326 1911 3327
spec 3322 1926 3328
subst 2377 2514 2386 3319 3329
subst 2377 2386 2263 2512 3330
refl 2373
law 3332
subst 2376 2372 2263 3331 3333
+ 1930 1
+ 553 3320
= 3335 3336
+ 2312 5
+ 3338 1
= 3339 2313
all 3340
spec 23 486 307
spec 3341 1912 3342
spec 3337 1926 3343
subst 2256 2373 2264 3334 3344
subst 2256 2264 2173 2371 3345
refl 2252
law 3347
subst 2255 2251 2173 3346 3348
+ 1931 1
+ 490 3335
= 3350 3351
+ 557 5
+ 3353 1
= 3354 2208
all 3355
spec 23 483 307
spec 3356 1913 3357
spec 3352 1926 3358
subst 2168 2252 2174 3349 3359
subst 2168 2174 2082 2250 3360
refl 2164
law 3362
subst 2167 2163 2082 3361 3363
+ 1932 1
+ 550 3350
= 3365 3366
+ 2118 5
+ 3368 1
= 3369 2119
all 3370
spec 23 482 307
spec 3371 1914 3372
spec 3367 1926 3373
subst 2077 2164 2083 3364 3374
subst 2077 2083 2026 2162 3375
refl 2073
law 3377
subst 2076 2072 2026 3376 3378
+ 1933 1
+ 486 3365
= 3380 3381
+ 553 5
+ 3383 1
= 3384 2047
all 3385
spec 23 479 307
spec 3386 1915 3387
spec 3382 1926 3388
subst 2023 2073 2027 3379 3389
subst 2023 2027 1986 2071 3390
refl 2019
law 3392
subst 2022 2018 1986 3391 3393
+ 1934 1
+ 545 3380
= 3395 3396
+ 2000 5
+ 3398 1
= 3399 2001
all 3400
spec 23 476 307
spec 3401 1916 3402
spec 3397 1926 3403
subst 1984 2019 1987 3394 3404
subst 1984 1987 1947 2017 3405
refl 1980
law 3407
subst 1983 1979 1947 3406 3408
+ 1935 1
+ 544 3395
= 3410 3411
+ 1961 5
+ 3413 1
= 3414 1962
all 3415
spec 23 474 307
spec 3416 1917 3417
spec 3412 1926 3418
subst 1945 1980 1948 3409 3419
subst 1945 1948 539 1978 3420
+ 1918 369
+ 1935 462
= 3423 3410
= 462 1
+ 1926 0
add0 1926
law 3427
+ 1926 368
+ 1943 461
+ 1943 1
= 3430 3431
= 461 1
+ 488 489
+ 486 3434
+ 483 3435
+ 482 3436
+ 479 3437
+ 476 3438
+ 474 3439
* 3440 0
mul0 3440
law 3442
* 1 0
= 461 3444
= 439 1
+ 483 486
+ 482 3447
+ 479 3448
+ 476 3434
+ 474 3450
+ 3449 3451
+ 490 553
+ 550 3453
+ 486 3454
+ 555 556
+ 545 3456
+ 544 3457
+ 3455 3458
= 3459 1
+ 476 3437
+ 474 3461
+ 479 3462
+ 553 3456
+ 490 3464
+ 550 3465
+ 545 3466
+ 544 3467
+ 486 3468
= 3469 1
+ 479 3461
+ 474 3471
+ 486 3467
+ 544 3473
= 3474 640
+ 486 647
+ 545 661
= 3476 3477
spec 2050 476 2051
spec 3478 3437 3479
refl 3472
law 3481
subst 3475 3471 3439 3480 3482
+ 486 640
+ 544 661
= 3484 3485
spec 2050 474 2051
spec 3486 3461 3487
subst 3470 3472 3440 3483 3488
+ 3448 3451
+ 479 3490
+ 3454 3458
+ 486 3492
= 3493 661
= 3492 1
+ 476 3436
+ 474 3496
+ 482 3497
+ 545 3465
+ 544 3499
+ 550 3500
= 3501 1
+ 482 3496
+ 474 3503
+ 550 3499
+ 544 3505
= 3506 640
+ 550 647
+ 545 682
= 3508 3509
spec 2123 476 2124
spec 3510 3436 3511
refl 3504
law 3513
subst 3507 3503 3461 3512 3514
+ 550 640
+ 544 682
= 3516 3517
spec 2123 474 2124
spec 3518 3496 3519
subst 3502 3504 3462 3515 3520
+ 3447 3451
+ 482 3522
+ 3453 3458
+ 550 3524
= 3525 682
= 3524 1
+ 476 3435
+ 474 3528
+ 483 3529
+ 545 3464
+ 544 3531
+ 490 3532
= 3533 1
+ 483 3528
+ 474 3535
+ 490 3531
+ 544 3537
= 3538 640
+ 490 647
+ 545 689
= 3540 3541
spec 2211 476 2212
spec 3542 3435 3543
refl 3536
law 3545
subst 3539 3535 3496 3544 3546
+ 490 640
+ 544 689
= 3548 3549
spec 2211 474 2212
spec 3550 3528 3551
subst 3534 3536 3497 3547 3552
+ 486 3451
+ 483 3554
+ 553 3458
+ 490 3556
= 3557 689
= 3556 1
+ 486 3450
+ 474 3560
+ 553 3457
+ 544 3562
= 3563 640
+ 553 647
+ 545 710
= 3565 3566
spec 2317 476 2318
spec 3567 3434 3568
refl 3561
law 3570
subst 3564 3560 3528 3569 3571
+ 553 640
+ 544 710
= 3573 3574
spec 2317 474 2318
spec 3575 3450 3576
subst 3559 3561 3529 3572 3577
refl 3555
law 3579
subst 3558 3554 3529 3578 3580
+ 3453 1
+ 490 710
= 3582 3583
spec 3356 486 3357
spec 3584 3451 3585
subst 3527 3555 3530 3581 3586
subst 3527 3530 3497 3553 3587
refl 3523
law 3589
subst 3526 3522 3497 3588 3590
+ 3454 1
+ 550 3582
= 3592 3593
spec 3371 3447 3372
spec 3594 3451 3595
subst 3495 3523 3498 3591 3596
subst 3495 3498 3462 3521 3597
refl 3491
law 3599
subst 3494 3490 3462 3598 3600
+ 3455 1
+ 486 3592
= 3602 3603
spec 3386 3448 3387
spec 3604 3451 3605
subst 3460 3491 3463 3601 3606
subst 3460 3463 3440 3489 3607
+ 3449 319
+ 3455 438
= 3610 3602
= 438 1
+ 5 122
+ 473 475
* 3613 3614
+ 17 274
+ 288 280
* 3616 3617
= 3618 1
+ 474 476
+ 3620 3434
+ 544 545
+ 3622 1
+ 544 647
= 3623 3624
spec 3416 476 3417
spec 3625 3434 3626
* 5 3614
* 122 3614
+ 3628 3629
* 17 3617
* 274 3617
+ 3631 3632
= 3633 1
+ 3620 3629
+ 3622 3632
= 3636 3623
+ 288 1
* 274 3638
* 274 1
+ 555 3640
= 3639 3641
* 271 8
* 271 1
+ 356 3644
= 3643 3645
all 3646
spec 74 122 307
spec 3647 473 3648
spec 3642 475 3649
refl 3635
law 3651
subst 3637 3629 3434 3650 3652
+ 1 3632
= 3633 3654
* 17 3638
+ 544 70
= 3656 3657
* 107 8
* 107 1
+ 130 3660
= 3659 3661
all 3662
spec 74 5 307
spec 3663 473 3664
spec 3658 475 3665
refl 3630
law 3667
subst 3655 3628 3620 3666 3668
subst 3634 3635 3621 3653 3669
* 3616 1
+ 70 3640
= 3671 3672
* 141 1
+ 3660 59
= 3674 3675
all 3676
spec 80 5 307
spec 3677 122 3678
spec 3673 3614 3679
subst 3619 3630 3621 3670 3680
subst 3619 3621 3451 3627 3681
* 3613 314
* 3616 437
= 3684 3671
= 437 1
+ 475 473
+ 280 1
+ 1 280
= 3688 3689
spec 15 475 307
spec 3690 473 3691
+ 475 313
+ 280 436
= 3694 3688
* 275 1
* 1 275
= 3696 3697
spec 66 279 307
spec 3698 274 3699
refl 3693
law 3701
subst 3695 313 473 3700 3702
+ 1 436
= 437 3704
* 279 1
* 1 279
= 3706 3707
spec 66 282 307
spec 3708 271 3709
refl 314
law 3711
subst 3705 312 475 3710 3712
subst 3686 3693 3687 3703 3713
subst 3686 3687 3614 3692 3714
refl 3683
law 3716
subst 3685 314 3614 3715 3717
* 1 437
= 438 3719
+ 274 1
+ 1 274
= 3721 3722
spec 15 122 307
spec 3723 5 3724
refl 319
law 3726
subst 3720 298 3613 3725 3727
subst 3612 3683 3615 3718 3728
subst 3612 3615 3451 3682 3729
refl 3609
law 3731
subst 3611 319 3451 3730 3732
+ 1 438
= 439 3734
= 433 1
+ 17 107
+ 471 477
* 3737 3738
+ 107 122
+ 477 546
* 3740 3741
= 3742 1
+ 479 482
+ 3744 3447
+ 486 550
+ 3746 1
+ 486 682
= 3747 3748
spec 3386 482 3387
spec 3749 3447 3750
* 17 3738
* 107 3738
+ 3752 3753
* 107 3741
* 122 3741
+ 3755 3756
= 3757 1
+ 3744 3753
+ 3746 3756
= 3760 3747
+ 477 1
* 122 3762
* 122 1
+ 490 3764
= 3763 3765
* 274 8
+ 361 3640
= 3767 3768
all 3769
spec 74 107 307
spec 3770 471 3771
spec 3766 477 3772
refl 3759
law 3774
subst 3761 3753 3447 3773 3775
+ 1 3756
= 3757 3777
* 107 3762
+ 486 3660
= 3779 3780
* 122 8
+ 256 3764
= 3782 3783
all 3784
spec 74 17 307
spec 3785 471 3786
spec 3781 477 3787
refl 3754
law 3789
subst 3778 3752 3744 3788 3790
subst 3758 3759 3745 3776 3791
* 3740 1
+ 3660 3764
= 3793 3794
* 298 1
+ 3764 59
= 3796 3797
all 3798
spec 80 17 307
spec 3799 107 3800
spec 3795 3738 3801
subst 3743 3754 3745 3792 3802
subst 3743 3745 3449 3751 3803
* 3737 310
* 3740 432
= 3806 3793
= 432 1
+ 477 471
+ 546 1
+ 1 546
= 3810 3811
spec 15 477 307
spec 3812 471 3813
+ 477 309
+ 546 308
= 3816 3810
spec 3708 274 3709
refl 3815
law 3819
subst 3817 309 471 3818 3820
+ 1 308
= 432 3822
spec 3698 271 3699
refl 310
law 3825
subst 3823 308 477 3824 3826
subst 3808 3815 3809 3821 3827
subst 3808 3809 3738 3814 3828
refl 3805
law 3830
subst 3807 310 3738 3829 3831
* 1 432
= 433 3833
+ 1 122
= 123 3835
spec 15 107 307
spec 3836 17 3837
refl 318
law 3839
subst 3834 300 3737 3838 3840
subst 3736 3805 3739 3832 3841
subst 3736 3739 3449 3804 3842
refl 320
law 3844
subst 3735 318 3449 3843 3845
subst 3446 3609 3452 3733 3846
subst 3446 3452 3440 3608 3847
refl 368
law 3849
subst 3445 320 3440 3848 3850
subst 3433 3441 0 3443 3851
refl 3429
law 3853
subst 3432 368 0 3852 3854
+ 1 461
= 462 3856
= 460 1
* 1926 51
* 1943 51
= 3860 1
* 1925 51
+ 52 3862
* 5 51
* 1942 51
+ 3864 3865
= 3866 1
+ 1 3862
+ 5 3865
= 3869 8
= 3865 1
* 472 51
* 1924 51
+ 3872 3873
* 482 51
* 1941 51
+ 3875 3876
= 3877 1
+ 472 3873
+ 482 3876
= 3880 633
= 3876 1
* 478 51
* 1923 51
+ 3883 3884
* 547 51
* 1940 51
+ 3886 3887
= 3888 1
+ 478 3884
+ 547 3887
= 3891 654
= 3887 1
* 480 51
* 1922 51
+ 3894 3895
* 548 51
* 1939 51
+ 3897 3898
= 3899 1
+ 480 3895
+ 548 3898
= 3902 668
= 3898 1
* 481 51
* 1921 51
+ 3905 3906
* 549 51
* 1938 51
+ 3908 3909
= 3910 1
+ 481 3906
+ 549 3909
= 3913 675
= 3909 1
* 484 51
* 1920 51
+ 3916 3917
* 551 51
* 1937 51
+ 3919 3920
= 3921 1
+ 484 3917
+ 551 3920
= 3924 696
= 3920 1
* 485 51
* 1919 51
+ 3927 3928
* 552 51
* 1936 51
+ 3930 3931
= 3932 1
+ 485 3928
+ 552 3931
= 3935 703
= 3931 1
* 487 51
* 490 51
+ 3938 3939
* 554 51
* 557 51
+ 3941 3942
= 3943 1
+ 487 3939
+ 554 3942
= 3946 717
spec 53 490 307
refl 3945
law 3949
subst 3947 3939 490 3948 3950
+ 1 3942
= 3943 3952
spec 53 487 307
refl 3940
law 3955
subst 3953 3938 487 3954 3956
subst 3944 3945 1919 3951 3957
* 1936 1
* 554 1
* 557 1
+ 3960 3961
= 3959 3962
* 271 546
+ 3964 5
* 3965 1
* 3964 1
+ 3967 59
= 3966 3968
all 3969
spec 80 487 307
spec 3970 490 3971
spec 3963 51 3972
subst 3937 3940 1919 3958 3973
refl 3934
law 3975
subst 3936 3928 1919 3974 3976
+ 1 3931
= 3932 3978
spec 53 485 307
refl 3929
law 3981
subst 3979 3927 485 3980 3982
subst 3933 3934 1920 3977 3983
* 1937 1
* 552 1
+ 3986 3959
= 3985 3987
* 274 328
+ 3989 5
* 3990 1
* 3989 1
+ 3992 59
= 3991 3993
all 3994
spec 80 485 307
spec 3995 1919 3996
spec 3988 51 3997
subst 3926 3929 1920 3984 3998
refl 3923
law 4000
subst 3925 3917 1920 3999 4001
+ 1 3920
= 3921 4003
spec 53 484 307
refl 3918
law 4006
subst 4004 3916 484 4005 4007
subst 3922 3923 1921 4002 4008
* 1938 1
* 551 1
+ 4011 3985
= 4010 4012
* 274 334
+ 4014 5
* 4015 1
* 4014 1
+ 4017 59
= 4016 4018
all 4019
spec 80 484 307
spec 4020 1920 4021
spec 4013 51 4022
subst 3915 3918 1921 4009 4023
refl 3912
law 4025
subst 3914 3906 1921 4024 4026
+ 1 3909
= 3910 4028
spec 53 481 307
refl 3907
law 4031
subst 4029 3905 481 4030 4032
subst 3911 3912 1922 4027 4033
* 1939 1
* 549 1
+ 4036 4010
= 4035 4037
* 122 328
+ 4039 5
* 4040 1
* 4039 1
+ 4042 59
= 4041 4043
all 4044
spec 80 481 307
spec 4045 1921 4046
spec 4038 51 4047
subst 3904 3907 1922 4034 4048
refl 3901
law 4050
subst 3903 3895 1922 4049 4051
+ 1 3898
= 3899 4053
spec 53 480 307
refl 3896
law 4056
subst 4054 3894 480 4055 4057
subst 3900 3901 1923 4052 4058
* 1940 1
* 548 1
+ 4061 4035
= 4060 4062
* 122 334
+ 4064 5
* 4065 1
* 4064 1
+ 4067 59
= 4066 4068
all 4069
spec 80 480 307
spec 4070 1922 4071
spec 4063 51 4072
subst 3893 3896 1923 4059 4073
refl 3890
law 4075
subst 3892 3884 1923 4074 4076
+ 1 3887
= 3888 4078
spec 53 478 307
refl 3885
law 4081
subst 4079 3883 478 4080 4082
subst 3889 3890 1924 4077 4083
* 1941 1
* 547 1
+ 4086 4060
= 4085 4087
* 107 2117
+ 4089 5
* 4090 1
* 4089 1
+ 4092 59
= 4091 4093
all 4094
spec 80 478 307
spec 4095 1923 4096
spec 4088 51 4097
subst 3882 3885 1924 4084 4098
refl 3879
law 4100
subst 3881 3873 1924 4099 4101
+ 1 3876
= 3877 4103
spec 53 472 307
refl 3874
law 4106
subst 4104 3872 472 4105 4107
subst 3878 3879 1925 4102 4108
* 1942 1
* 482 1
+ 4111 4085
= 4110 4112
+ 550 5
* 4114 1
* 550 1
+ 4116 59
= 4115 4117
all 4118
spec 80 472 307
spec 4119 1924 4120
spec 4113 51 4121
subst 3871 3874 1925 4109 4122
refl 3868
law 4124
subst 3870 3862 1925 4123 4125
+ 1 3865
= 3866 4127
spec 53 1 307
refl 3863
law 4130
subst 4128 52 1 4129 4131
subst 3867 3868 1926 4126 4132
* 1943 1
+ 59 4110
= 4134 4135
spec 80 1 307
spec 79 1925 4137
spec 4136 51 4138
subst 3861 3863 1926 4133 4139
= 460 52
= 444 1
+ 1925 1
+ 1942 5
= 4144 1
+ 1 1924
+ 472 4146
+ 482 8
+ 5 633
= 4148 4149
all 2159
spec 34 472 307
spec 4151 1 4152
spec 4150 1924 4153
+ 1924 1
+ 472 4155
+ 1941 5
+ 482 4157
= 4158 633
= 4157 1
+ 1 1923
+ 478 4161
+ 547 8
+ 5 654
= 4163 4164
+ 4089 8
+ 4089 1
+ 5 4167
= 4166 4168
all 4169
spec 34 478 307
spec 4170 1 4171
spec 4165 1923 4172
+ 1923 1
+ 478 4174
+ 1940 5
+ 547 4176
= 4177 654
= 4176 1
+ 1 1922
+ 480 4180
+ 548 8
+ 5 668
= 4182 4183
+ 4064 8
+ 4064 1
+ 5 4186
= 4185 4187
all 4188
spec 34 480 307
spec 4189 1 4190
spec 4184 1922 4191
+ 1922 1
+ 480 4193
+ 1939 5
+ 548 4195
= 4196 668
= 4195 1
+ 1 1921
+ 481 4199
+ 549 8
+ 5 675
= 4201 4202
+ 4039 8
+ 4039 1
+ 5 4205
= 4204 4206
all 4207
spec 34 481 307
spec 4208 1 4209
spec 4203 1921 4210
+ 1921 1
+ 481 4212
+ 1938 5
+ 549 4214
= 4215 675
= 4214 1
+ 1 1920
+ 484 4218
+ 551 8
+ 5 696
= 4220 4221
+ 4014 8
+ 4014 1
+ 5 4224
= 4223 4225
all 4226
spec 34 484 307
spec 4227 1 4228
spec 4222 1920 4229
+ 1920 1
+ 484 4231
+ 1937 5
+ 551 4233
= 4234 696
= 4233 1
+ 1 1919
+ 485 4237
+ 552 8
+ 5 703
= 4239 4240
+ 3989 8
+ 3989 1
+ 5 4243
= 4242 4244
all 4245
spec 34 485 307
spec 4246 1 4247
spec 4241 1919 4248
+ 1919 1
+ 485 4250
+ 1936 5
+ 552 4252
= 4253 703
= 4252 1
+ 1 490
+ 487 4256
+ 554 8
+ 5 717
= 4258 4259
+ 3964 8
+ 3964 1
+ 5 4262
= 4261 4263
all 4264
spec 34 487 307
spec 4265 1 4266
spec 4260 490 4267
+ 487 689
+ 554 3353
= 4270 717
+ 1 557
= 738 4272
spec 15 490 307
spec 4273 1 4274
refl 4269
law 4276
subst 4271 689 4256 4275 4277
+ 1936 1
+ 554 738
= 4279 4280
+ 3965 1
= 4282 4261
all 4283
spec 23 487 307
spec 4284 490 4285
spec 4281 1 4286
subst 4255 4269 4257 4278 4287
subst 4255 4257 4237 4268 4288
refl 4251
law 4290
subst 4254 4250 4237 4289 4291
+ 1937 1
+ 552 4279
= 4293 4294
+ 3990 1
= 4296 4242
all 4297
spec 23 485 307
spec 4298 1919 4299
spec 4295 1 4300
subst 4236 4251 4238 4292 4301
subst 4236 4238 4218 4249 4302
refl 4232
law 4304
subst 4235 4231 4218 4303 4305
+ 1938 1
+ 551 4293
= 4307 4308
+ 4015 1
= 4310 4223
all 4311
spec 23 484 307
spec 4312 1920 4313
spec 4309 1 4314
subst 4217 4232 4219 4306 4315
subst 4217 4219 4199 4230 4316
refl 4213
law 4318
subst 4216 4212 4199 4317 4319
+ 1939 1
+ 549 4307
= 4321 4322
+ 4040 1
= 4324 4204
all 4325
spec 23 481 307
spec 4326 1921 4327
spec 4323 1 4328
subst 4198 4213 4200 4320 4329
subst 4198 4200 4180 4211 4330
refl 4194
law 4332
subst 4197 4193 4180 4331 4333
+ 1940 1
+ 548 4321
= 4335 4336
+ 4065 1
= 4338 4185
all 4339
spec 23 480 307
spec 4340 1922 4341
spec 4337 1 4342
subst 4179 4194 4181 4334 4343
subst 4179 4181 4161 4192 4344
refl 4175
law 4346
subst 4178 4174 4161 4345 4347
+ 1941 1
+ 547 4335
= 4349 4350
+ 4090 1
= 4352 4166
all 4353
spec 23 478 307
spec 4354 1923 4355
spec 4351 1 4356
subst 4160 4175 4162 4348 4357
subst 4160 4162 4146 4173 4358
refl 4156
law 4360
subst 4159 4155 4146 4359 4361
+ 1942 1
+ 482 4349
= 4363 4364
+ 4114 1
= 4366 2157
all 4367
spec 23 472 307
spec 4368 1924 4369
spec 4365 1 4370
subst 4145 4156 4147 4362 4371
subst 4145 4147 1926 4154 4372
= 444 13
= 443 1
+ 478 1919
+ 472 4376
+ 484 485
+ 481 4378
+ 480 4379
+ 4377 4380
+ 547 1936
+ 482 4382
+ 551 552
+ 549 4384
+ 548 4385
+ 4383 4386
= 4387 1
+ 4376 4380
+ 472 4389
+ 4382 4386
+ 482 4391
= 4392 633
= 4391 1
+ 1919 4380
+ 478 4395
+ 1936 4386
+ 547 4397
= 4398 654
= 4397 1
+ 485 490
+ 484 4401
+ 481 4402
+ 480 4403
+ 487 4404
+ 552 557
+ 551 4406
+ 549 4407
+ 548 4408
+ 554 4409
= 4410 1
+ 487 4403
+ 480 4412
+ 554 4408
+ 548 4414
= 4415 668
= 4414 1
+ 487 4402
+ 481 4418
+ 554 4407
+ 549 4420
= 4421 675
= 4420 1
+ 487 4401
+ 484 4424
+ 554 4406
+ 551 4426
= 4427 696
+ 554 703
+ 552 717
= 4429 4430
spec 4265 485 4266
spec 4431 490 4432
refl 4425
law 4434
subst 4428 4424 1920 4433 4435
+ 554 696
+ 551 717
= 4437 4438
spec 4265 484 4266
spec 4439 4401 4440
subst 4423 4425 1921 4436 4441
refl 4419
law 4443
subst 4422 4418 1921 4442 4444
+ 554 675
+ 549 717
= 4446 4447
spec 4265 481 4266
spec 4448 4402 4449
subst 4417 4419 1922 4445 4450
refl 4413
law 4452
subst 4416 4412 1922 4451 4453
+ 554 668
+ 548 717
= 4455 4456
spec 4265 480 4266
spec 4457 4403 4458
subst 4411 4413 1923 4454 4459
+ 490 4380
+ 487 4461
+ 557 4386
+ 554 4463
= 4464 717
= 4463 1
+ 490 4379
+ 480 4467
+ 557 4385
+ 548 4469
= 4470 668
= 4469 1
+ 490 4378
+ 481 4473
+ 557 4384
+ 549 4475
= 4476 675
= 4475 1
+ 490 485
+ 484 4479
+ 557 552
+ 551 4481
= 4482 696
spec 4273 485 4274
refl 4480
law 4485
subst 4483 4479 4401 4484 4486
+ 557 696
+ 551 738
= 4488 4489
* 271 2117
+ 4491 8
+ 4491 1
+ 5 4493
= 4492 4494
all 4495
spec 34 490 307
spec 4496 484 4497
spec 4490 485 4498
subst 4478 4480 4402 4487 4499
refl 4474
law 4501
subst 4477 4473 4402 4500 4502
+ 557 675
+ 549 738
= 4504 4505
spec 4496 481 4497
spec 4506 4378 4507
subst 4472 4474 4403 4503 4508
refl 4468
law 4510
subst 4471 4467 4403 4509 4511
+ 557 668
+ 548 738
= 4513 4514
spec 4496 480 4497
spec 4515 4379 4516
subst 4466 4468 4404 4512 4517
refl 4462
law 4519
subst 4465 4461 4404 4518 4520
spec 4281 4380 4286
subst 4400 4462 4405 4521 4522
subst 4400 4405 1923 4460 4523
refl 4396
law 4525
subst 4399 4395 1923 4524 4526
+ 4382 1
+ 547 4279
= 4528 4529
spec 4354 1919 4355
spec 4530 4380 4531
subst 4394 4396 1924 4527 4532
refl 4390
law 4534
subst 4393 4389 1924 4533 4535
+ 4383 1
+ 482 4528
= 4537 4538
spec 4368 4376 4369
spec 4539 4380 4540
subst 4388 4390 1925 4536 4541
+ 4377 315
+ 4383 442
= 4544 4537
= 442 1
* 3737 3614
* 3740 3617
= 4548 1
+ 480 481
+ 4550 4378
+ 548 549
+ 4552 1
+ 548 675
= 4553 4554
spec 4340 481 4341
spec 4555 4378 4556
* 17 3614
* 107 3614
+ 4558 4559
* 107 3617
* 122 3617
+ 4561 4562
= 4563 1
+ 4550 4559
+ 4552 4562
= 4566 4553
* 122 3638
+ 551 3764
= 4568 4569
spec 3770 473 3771
spec 4570 475 4571
refl 4565
law 4573
subst 4567 4559 4378 4572 4574
+ 1 4562
= 4563 4576
* 107 3638
+ 548 3660
= 4578 4579
spec 3785 473 3786
spec 4580 475 4581
refl 4560
law 4583
subst 4577 4558 4550 4582 4584
subst 4564 4565 4551 4575 4585
spec 3795 3614 3801
subst 4549 4560 4551 4586 4587
subst 4549 4551 4380 4557 4588
* 3737 314
* 3740 437
= 4591 3793
refl 4590
law 4593
subst 4592 314 3614 3715 4594
= 442 3719
refl 315
law 4597
subst 4596 300 3737 3838 4598
subst 4546 4590 4547 4595 4599
subst 4546 4547 4380 4589 4600
refl 4543
law 4602
subst 4545 315 4380 4601 4603
+ 1 442
= 443 4605
= 441 1
* 3613 3738
* 3616 3741
= 4609 1
+ 472 478
+ 4611 1919
+ 482 547
+ 4613 1
+ 482 654
= 4614 4615
spec 4368 478 4369
spec 4616 1919 4617
* 5 3738
* 122 3738
+ 4619 4620
* 17 3741
* 274 3741
+ 4622 4623
= 4624 1
+ 4611 4620
+ 4613 4623
= 4627 4614
* 274 3762
+ 554 3640
= 4629 4630
spec 3647 471 3648
spec 4631 477 4632
refl 4626
law 4634
subst 4628 4620 1919 4633 4635
+ 1 4623
= 4624 4637
* 17 3762
+ 482 70
= 4639 4640
spec 3663 471 3664
spec 4641 477 4642
refl 4621
law 4644
subst 4638 4619 4611 4643 4645
subst 4625 4626 4612 4636 4646
spec 3673 3738 3679
subst 4610 4621 4612 4647 4648
subst 4610 4612 4377 4618 4649
* 3613 310
* 3616 432
= 4652 3671
refl 4651
law 4654
subst 4653 310 3738 3829 4655
= 441 3833
refl 311
law 4658
subst 4657 298 3613 3725 4659
subst 4607 4651 4608 4656 4660
subst 4607 4608 4377 4650 4661
refl 316
law 4663
subst 4606 311 4377 4662 4664
subst 4375 4543 4381 4604 4665
subst 4375 4381 1925 4542 4666
refl 317
law 4668
subst 4374 316 1925 4667 4669
subst 4142 4143 1926 4373 4670
refl 367
law 4672
subst 4141 317 1926 4671 4673
subst 3858 3859 1926 4140 4674
refl 369
law 4676
subst 3857 367 1926 4675 4677
subst 3425 3429 3426 3855 4678
subst 3425 3426 1926 3428 4679
refl 3422
law 4681
subst 3424 369 1926 4680 4682
+ 1 462
= 463 4684
= 459 1
+ 276 273
+ 489 4687
+ 488 4688
+ 486 4689
+ 483 4690
+ 482 284
+ 479 4692
+ 476 4693
+ 474 4694
+ 4691 4695
+ 273 326
+ 556 4697
+ 555 4698
+ 553 4699
+ 490 4700
+ 550 330
+ 486 4702
+ 545 4703
+ 544 4704
+ 4701 4705
= 4706 1
+ 482 1913
+ 479 4708
+ 476 4709
+ 474 4710
+ 483 4711
+ 550 1930
+ 486 4713
+ 545 4714
+ 544 4715
+ 490 4716
= 4717 1
+ 483 4710
+ 474 4719
+ 490 4715
+ 544 4721
= 4722 640
= 4721 1
+ 483 4709
+ 476 4725
+ 490 4714
+ 545 4727
= 4728 647
= 4727 1
+ 483 4708
+ 479 4731
+ 490 4713
+ 486 4733
= 4734 661
+ 490 682
+ 550 689
= 4736 4737
spec 2211 482 2212
spec 4738 1913 4739
refl 4732
law 4741
subst 4735 4731 1915 4740 4742
+ 490 661
+ 486 689
= 4744 4745
spec 2211 479 2212
spec 4746 4708 4747
subst 4730 4732 1916 4743 4748
refl 4726
law 4750
subst 4729 4725 1916 4749 4751
spec 3542 4709 3543
subst 4724 4726 1917 4752 4753
refl 4720
law 4755
subst 4723 4719 1917 4754 4756
spec 3550 4710 3551
subst 4718 4720 1918 4757 4758
+ 4690 4695
+ 483 4760
+ 4700 4705
+ 490 4762
= 4763 689
= 4762 1
+ 482 1912
+ 479 4766
+ 476 4767
+ 474 4768
+ 486 4769
+ 550 1929
+ 486 4771
+ 545 4772
+ 544 4773
+ 553 4774
= 4775 1
+ 486 4768
+ 474 4777
+ 553 4773
+ 544 4779
= 4780 640
= 4779 1
+ 486 4767
+ 476 4783
+ 553 4772
+ 545 4785
= 4786 647
= 4785 1
+ 486 4766
+ 479 4789
+ 553 4771
+ 486 4791
= 4792 661
+ 553 682
+ 550 710
= 4794 4795
spec 2317 482 2318
spec 4796 1912 4797
refl 4790
law 4799
subst 4793 4789 4708 4798 4800
+ 553 661
+ 486 710
= 4802 4803
spec 2317 479 2318
spec 4804 4766 4805
subst 4788 4790 4709 4801 4806
refl 4784
law 4808
subst 4787 4783 4709 4807 4809
spec 3567 4767 3568
subst 4782 4784 4710 4810 4811
refl 4778
law 4813
subst 4781 4777 4710 4812 4814
spec 3575 4768 3576
subst 4776 4778 4711 4815 4816
+ 4689 4695
+ 486 4818
+ 4699 4705
+ 553 4820
= 4821 710
= 4820 1
+ 482 1911
+ 479 4824
+ 476 4825
+ 474 4826
+ 488 4827
+ 550 1928
+ 486 4829
+ 545 4830
+ 544 4831
+ 555 4832
= 4833 1
+ 488 4826
+ 474 4835
+ 555 4831
+ 544 4837
= 4838 640
= 4837 1
+ 488 4825
+ 476 4841
+ 555 4830
+ 545 4843
= 4844 647
= 4843 1
+ 488 4824
+ 479 4847
+ 555 4829
+ 486 4849
= 4850 661
+ 555 682
+ 550 724
= 4852 4853
spec 2446 482 2447
spec 4854 1911 4855
refl 4848
law 4857
subst 4851 4847 4766 4856 4858
+ 555 661
+ 486 724
= 4860 4861
spec 2446 479 2447
spec 4862 4824 4863
subst 4846 4848 4767 4859 4864
refl 4842
law 4866
subst 4845 4841 4767 4865 4867
+ 555 647
+ 545 724
= 4869 4870
spec 2446 476 2447
spec 4871 4825 4872
subst 4840 4842 4768 4868 4873
refl 4836
law 4875
subst 4839 4835 4768 4874 4876
+ 555 640
+ 544 724
= 4878 4879
spec 2446 474 2447
spec 4880 4826 4881
subst 4834 4836 4769 4877 4882
+ 4688 4695
+ 488 4884
+ 4698 4705
+ 555 4886
= 4887 724
= 4886 1
+ 482 522
+ 479 4890
+ 476 4891
+ 474 4892
+ 489 4893
+ 550 559
+ 486 4895
+ 545 4896
+ 544 4897
+ 556 4898
= 4899 1
+ 489 4892
+ 474 4901
+ 556 4897
+ 544 4903
= 4904 640
= 4903 1
+ 489 4891
+ 476 4907
+ 556 4896
+ 545 4909
= 4910 647
= 4909 1
+ 489 4890
+ 479 4913
+ 556 4895
+ 486 4915
= 4916 661
+ 556 682
+ 550 731
= 4918 4919
spec 2587 482 2588
spec 4920 522 4921
refl 4914
law 4923
subst 4917 4913 4824 4922 4924
+ 556 661
+ 486 731
= 4926 4927
spec 2587 479 2588
spec 4928 4890 4929
subst 4912 4914 4825 4925 4930
refl 4908
law 4932
subst 4911 4907 4825 4931 4933
+ 556 647
+ 545 731
= 4935 4936
spec 2587 476 2588
spec 4937 4891 4938
subst 4906 4908 4826 4934 4939
refl 4902
law 4941
subst 4905 4901 4826 4940 4942
+ 556 640
+ 544 731
= 4944 4945
spec 2587 474 2588
spec 4946 4892 4947
subst 4900 4902 4827 4943 4948
+ 4687 4695
+ 489 4950
+ 4697 4705
+ 556 4952
= 4953 731
= 4952 1
+ 482 521
+ 479 4956
+ 476 4957
+ 474 4958
+ 276 4959
+ 550 558
+ 486 4961
+ 545 4962
+ 544 4963
+ 273 4964
= 4965 1
+ 276 4958
+ 474 4967
+ 273 4963
+ 544 4969
= 4970 640
= 4969 1
+ 276 4957
+ 476 4973
+ 273 4962
+ 545 4975
= 4976 647
= 4975 1
+ 276 4956
+ 479 4979
+ 273 4961
+ 486 4981
= 4982 661
+ 273 682
+ 550 740
= 4984 4985
spec 2734 482 2735
spec 4986 521 4987
refl 4980
law 4989
subst 4983 4979 4890 4988 4990
+ 273 661
+ 486 740
= 4992 4993
spec 2734 479 2735
spec 4994 4956 4995
subst 4978 4980 4891 4991 4996
refl 4974
law 4998
subst 4977 4973 4891 4997 4999
+ 273 647
+ 545 740
= 5001 5002
spec 2734 476 2735
spec 5003 4957 5004
subst 4972 4974 4892 5000 5005
refl 4968
law 5007
subst 4971 4967 4892 5006 5008
+ 273 640
+ 544 740
= 5010 5011
spec 2734 474 2735
spec 5012 4958 5013
subst 4966 4968 4893 5009 5014
+ 273 4695
+ 276 5016
+ 326 4705
+ 273 5018
= 5019 740
= 5018 1
+ 273 4694
+ 474 5022
+ 326 4704
+ 544 5024
= 5025 640
= 5024 1
+ 273 4693
+ 476 5028
+ 326 4703
+ 545 5030
= 5031 647
= 5030 1
+ 273 4692
+ 479 5034
+ 326 4702
+ 486 5036
= 5037 661
+ 326 682
+ 550 1373
= 5039 5040
spec 2891 482 2892
spec 5041 284 5042
refl 5035
law 5044
subst 5038 5034 4956 5043 5045
+ 326 661
+ 486 1373
= 5047 5048
spec 2891 479 2892
spec 5049 4692 5050
subst 5033 5035 4957 5046 5051
refl 5029
law 5053
subst 5032 5028 4957 5052 5054
+ 326 647
+ 545 1373
= 5056 5057
spec 2891 476 2892
spec 5058 4693 5059
subst 5027 5029 4958 5055 5060
refl 5023
law 5062
subst 5026 5022 4958 5061 5063
+ 326 640
+ 544 1373
= 5065 5066
spec 2891 474 2892
spec 5067 4694 5068
subst 5021 5023 4959 5064 5069
refl 5017
law 5071
subst 5020 5016 4959 5070 5072
+ 4697 1
+ 273 1373
= 5074 5075
spec 3296 273 3297
spec 5076 4695 5077
subst 4955 5017 4960 5073 5078
subst 4955 4960 4893 5015 5079
refl 4951
law 5081
subst 4954 4950 4893 5080 5082
+ 4698 1
+ 556 5074
= 5084 5085
spec 3311 4687 3312
spec 5086 4695 5087
subst 4889 4951 4894 5083 5088
subst 4889 4894 4827 4949 5089
refl 4885
law 5091
subst 4888 4884 4827 5090 5092
+ 4699 1
+ 555 5084
= 5094 5095
spec 3326 4688 3327
spec 5096 4695 5097
subst 4823 4885 4828 5093 5098
subst 4823 4828 4769 4883 5099
refl 4819
law 5101
subst 4822 4818 4769 5100 5102
+ 4700 1
+ 553 5094
= 5104 5105
spec 3341 4689 3342
spec 5106 4695 5107
subst 4765 4819 4770 5103 5108
subst 4765 4770 4711 4817 5109
refl 4761
law 5111
subst 4764 4760 4711 5110 5112
+ 4701 1
+ 490 5104
= 5114 5115
spec 3356 4690 3357
spec 5116 4695 5117
subst 4707 4761 4712 5113 5118
subst 4707 4712 1918 4759 5119
+ 4691 365
+ 4701 458
= 5122 5114
= 458 1
+ 479 283
+ 476 5125
+ 482 280
+ 474 5127
+ 5126 5128
+ 486 329
+ 545 5130
+ 550 328
+ 544 5132
+ 5131 5133
= 5134 1
+ 474 4693
+ 476 5136
+ 545 640
= 5138 3624
spec 2005 474 2006
spec 5139 4693 5140
+ 5125 5128
+ 476 5142
+ 5130 5133
+ 545 5144
= 5145 647
= 5144 1
+ 474 4692
+ 479 5148
spec 3486 4692 3487
+ 283 5128
+ 479 5151
+ 329 5133
+ 486 5153
= 5154 661
= 5153 1
+ 283 5127
+ 474 5157
+ 329 5132
+ 544 5159
= 5160 640
= 5159 1
+ 283 280
+ 482 5163
+ 329 328
+ 550 5165
= 5166 682
spec 3176 280 3177
refl 5164
law 5169
subst 5167 5163 284 5168 5170
+ 329 682
+ 550 3174
= 5172 5173
spec 3189 482 3190
spec 5174 280 5175
subst 5162 5164 4692 5171 5176
refl 5158
law 5178
subst 5161 5157 4692 5177 5179
+ 329 640
+ 544 3174
= 5181 5182
spec 3189 474 3190
spec 5183 5127 5184
subst 5156 5158 5148 5180 5185
refl 5152
law 5187
subst 5155 5151 5148 5186 5188
+ 5130 1
+ 486 3174
= 5190 5191
spec 3386 283 3387
spec 5192 5128 5193
subst 5147 5152 5149 5189 5194
subst 5147 5149 5136 5150 5195
refl 5143
law 5197
subst 5146 5142 5136 5196 5198
+ 5131 1
+ 545 5190
= 5200 5201
spec 3401 5125 3402
spec 5202 5128 5203
subst 5135 5143 5137 5199 5204
subst 5135 5137 4695 5141 5205
+ 5126 364
+ 5131 457
= 5208 5200
= 457 1
* 5 274
* 17 271
+ 5212 278
+ 5211 5213
* 5214 279
* 107 278
+ 5216 281
+ 5212 5217
* 5218 275
= 5219 1
* 5211 279
* 5213 279
+ 5221 5222
* 5212 275
* 5217 275
+ 5224 5225
= 5226 1
+ 474 5222
+ 544 5225
= 5229 640
= 5225 1
* 5212 279
+ 5232 280
* 5216 275
+ 5234 328
+ 1 328
= 5235 5236
* 5216 1
* 278 1
* 107 5239
= 5238 5240
* 256 1
* 122 59
= 5242 5243
all 5244
spec 86 17 307
spec 5245 271 5246
spec 5241 279 5247
refl 5233
law 5249
subst 5237 5232 482 5248 5250
* 5217 1
* 281 1
+ 5238 5253
= 5252 5254
* 122 281
+ 5256 5
* 5257 1
* 5256 1
+ 5259 59
= 5258 5260
all 5261
spec 80 5212 307
spec 5262 278 5263
spec 5255 279 5264
subst 5231 5233 5127 5251 5265
refl 5228
law 5267
subst 5230 5222 5127 5266 5268
+ 1 5225
= 5226 5270
* 5212 1
* 17 3644
= 5272 5273
* 130 1
* 107 59
= 5275 5276
all 5277
spec 86 5 307
spec 5278 274 5279
spec 5274 279 5280
refl 5223
law 5282
subst 5271 5221 474 5281 5283
subst 5227 5228 5128 5269 5284
* 5218 1
+ 5272 5252
= 5286 5287
+ 5216 5
* 5289 1
+ 5238 59
= 5290 5291
all 5292
spec 80 5211 307
spec 5293 5213 5294
spec 5288 279 5295
subst 5220 5223 5128 5285 5296
= 457 3697
= 421 1
+ 5211 5212
+ 278 5300
+ 5212 5216
+ 281 5302
= 5303 1
+ 278 5212
+ 5211 5305
+ 281 5216
+ 5212 5307
+ 5212 1
= 5308 5309
+ 281 1
+ 1 281
= 5311 5312
spec 15 278 307
spec 5313 5212 5314
refl 5306
law 5316
subst 5310 5305 5213 5315 5317
+ 281 5309
+ 5212 5311
= 5319 5320
+ 282 8
+ 282 1
+ 5 5323
= 5322 5324
all 5325
spec 34 278 307
spec 5326 5211 5327
spec 5321 5212 5328
subst 5304 5306 5214 5318 5329
= 421 5311
= 420 1
+ 5212 5211
+ 5216 1
+ 1 5216
= 5334 5335
spec 15 5212 307
spec 5336 5211 5337
+ 5212 361
+ 5216 360
= 5340 5334
* 1 271
= 3644 5342
spec 66 274 307
spec 5343 5 5344
refl 5339
law 5346
subst 5341 361 5211 5345 5347
+ 1 360
= 420 5349
* 1 278
= 5239 5351
spec 66 271 307
spec 5352 17 5353
refl 362
law 5355
subst 5350 360 5212 5354 5356
subst 5332 5339 5333 5348 5357
subst 5332 5333 5300 5338 5358
refl 363
law 5360
subst 5331 362 5300 5359 5361
subst 5299 5301 5214 5330 5362
refl 364
law 5364
subst 5298 363 5214 5363 5365
subst 5210 5215 5128 5297 5366
refl 5207
law 5368
subst 5209 364 5128 5367 5369
+ 1 457
= 458 5371
= 456 1
* 5 271
* 17 274
+ 5375 281
+ 5374 5376
* 5377 282
* 17 278
* 107 271
+ 5380 282
+ 5379 5381
* 5382 279
= 5383 1
* 5374 282
* 5376 282
+ 5385 5386
* 5379 279
* 5381 279
+ 5388 5389
= 5390 1
+ 476 5386
+ 545 5389
= 5393 647
= 5389 1
* 5375 282
+ 5396 283
* 5380 279
+ 5398 329
= 5399 3175
* 5380 1
* 107 3644
= 5401 5402
spec 5245 274 5246
spec 5403 282 5404
refl 5397
law 5406
subst 5400 5396 479 5405 5407
* 5381 1
* 282 1
+ 5401 5410
= 5409 5411
* 122 278
+ 5413 5
* 5414 1
* 5413 1
+ 5416 59
= 5415 5417
all 5418
spec 80 5375 307
spec 5419 281 5420
spec 5412 282 5421
subst 5395 5397 5125 5408 5422
refl 5392
law 5424
subst 5394 5386 5125 5423 5425
+ 1 5389
= 5390 5427
* 5379 1
* 17 5239
= 5429 5430
spec 5278 271 5279
spec 5431 282 5432
refl 5387
law 5434
subst 5428 5385 476 5433 5435
subst 5391 5392 5126 5426 5436
* 5382 1
+ 5429 5409
= 5438 5439
* 107 281
+ 5441 5
* 5442 1
* 5441 1
+ 5444 59
= 5443 5445
all 5446
spec 80 5374 307
spec 5447 5376 5448
spec 5440 282 5449
subst 5384 5387 5126 5437 5450
= 456 3707
= 426 1
+ 5374 5375
+ 281 5454
+ 5379 5380
+ 282 5456
= 5457 1
+ 281 5375
+ 5374 5459
+ 282 5380
+ 5379 5461
+ 5379 1
= 5462 5463
+ 1 282
= 5323 5465
spec 15 281 307
spec 5466 5375 5467
refl 5460
law 5469
subst 5464 5459 5376 5468 5470
+ 282 5463
+ 5379 5323
= 5472 5473
+ 279 8
+ 279 1
+ 5 5476
= 5475 5477
all 5478
spec 34 281 307
spec 5479 5374 5480
spec 5474 5375 5481
subst 5458 5460 5377 5471 5482
= 426 5323
= 425 1
+ 5375 5374
+ 5380 1
+ 1 5380
= 5487 5488
spec 15 5375 307
spec 5489 5374 5490
+ 5375 356
+ 5380 424
= 5493 5487
spec 5352 5 5353
refl 5492
law 5496
subst 5494 356 5374 5495 5497
+ 1 424
= 425 5499
spec 5343 17 5344
refl 357
law 5502
subst 5500 355 5375 5501 5503
subst 5485 5492 5486 5498 5504
subst 5485 5486 5454 5491 5505
refl 358
law 5507
subst 5484 357 5454 5506 5508
subst 5453 5455 5377 5483 5509
refl 359
law 5511
subst 5452 358 5377 5510 5512
subst 5373 5378 5126 5451 5513
refl 365
law 5515
subst 5372 359 5126 5514 5516
subst 5124 5207 5129 5370 5517
subst 5124 5129 4695 5206 5518
refl 5121
law 5520
subst 5123 365 4695 5519 5521
+ 1 458
= 459 5523
= 455 1
+ 489 273
+ 486 5526
+ 488 276
+ 483 5528
+ 5527 5529
+ 556 326
+ 553 5531
+ 555 273
+ 490 5533
+ 5532 5534
= 5535 1
+ 483 4689
+ 486 5537
+ 553 689
= 5539 3583
spec 2317 483 2318
spec 5540 4689 5541
+ 5526 5529
+ 486 5543
+ 5531 5534
+ 553 5545
= 5546 710
= 5545 1
+ 488 4687
+ 483 5549
+ 489 5550
+ 555 4697
+ 490 5552
+ 556 5553
= 5554 1
+ 489 5549
+ 483 5556
+ 556 5552
+ 490 5558
= 5559 689
+ 556 724
+ 555 731
= 5561 5562
spec 2587 488 2588
spec 5563 4687 5564
refl 5557
law 5566
subst 5560 5556 4689 5565 5567
+ 556 689
+ 490 731
= 5569 5570
spec 2587 483 2588
spec 5571 5549 5572
subst 5555 5557 5537 5568 5573
+ 273 5529
+ 489 5575
+ 326 5534
+ 556 5577
= 5578 731
= 5577 1
+ 273 5528
+ 483 5581
+ 326 5533
+ 490 5583
= 5584 689
= 5583 1
+ 488 277
+ 555 327
= 5588 724
+ 1 326
= 1373 5590
spec 15 273 307
spec 5591 276 5592
refl 5587
law 5594
subst 5589 277 4687 5593 5595
+ 326 724
+ 555 1373
= 5597 5598
spec 2891 488 2892
spec 5599 276 5600
subst 5586 5587 5549 5596 5601
refl 5582
law 5603
subst 5585 5581 5549 5602 5604
+ 326 689
+ 490 1373
= 5606 5607
spec 2891 483 2892
spec 5608 5528 5609
subst 5580 5582 5550 5605 5610
refl 5576
law 5612
subst 5579 5575 5550 5611 5613
+ 5531 1
+ 556 1373
= 5615 5616
spec 3311 273 3312
spec 5617 5529 5618
subst 5548 5576 5551 5614 5619
subst 5548 5551 5537 5574 5620
refl 5544
law 5622
subst 5547 5543 5537 5621 5623
+ 5532 1
+ 553 5615
= 5625 5626
spec 3341 5526 3342
spec 5627 5529 5628
subst 5536 5544 5538 5624 5629
subst 5536 5538 4691 5542 5630
+ 5527 353
+ 5532 454
= 5633 5625
= 454 1
* 107 282
* 122 279
+ 5637 275
+ 5636 5638
* 5639 274
+ 276 272
+ 5637 5641
* 5642 271
= 5643 1
* 5636 274
* 5638 274
+ 5645 5646
* 5637 271
* 5641 271
+ 5648 5649
= 5650 1
+ 483 5646
+ 490 5649
= 5653 689
= 5649 1
* 5637 274
+ 5656 410
* 276 271
* 272 271
+ 5658 5659
= 5660 1
+ 488 410
+ 555 5659
= 5663 724
* 272 1
* 1 272
= 5665 5666
spec 66 275 307
spec 5667 274 5668
refl 5662
law 5670
subst 5664 410 276 5669 5671
+ 1 5659
= 5660 5673
= 5658 1
* 122 313
* 274 436
= 5677 3640
refl 5676
law 5679
subst 5678 313 473 3700 5680
* 276 1
* 274 3696
= 5682 5683
* 356 1
* 271 59
= 5685 5686
all 5687
spec 86 122 307
spec 5688 279 5689
spec 5684 274 5690
subst 5675 5676 488 5681 5691
refl 5657
law 5693
subst 5674 5656 488 5692 5694
subst 5661 5662 5528 5672 5695
* 5641 1
+ 5682 5665
= 5697 5698
+ 273 5
* 5700 1
* 273 1
+ 5702 59
= 5701 5703
all 5704
spec 80 5637 307
spec 5705 275 5706
spec 5699 274 5707
subst 5655 5657 5528 5696 5708
refl 5652
law 5710
subst 5654 5646 5528 5709 5711
+ 1 5649
= 5650 5713
= 5648 1
* 107 309
* 122 308
= 5717 3764
refl 5716
law 5719
subst 5718 309 471 3818 5720
* 5637 1
* 122 3706
= 5722 5723
* 361 1
* 274 59
= 5725 5726
all 5727
spec 86 107 307
spec 5728 282 5729
spec 5724 274 5730
subst 5715 5716 483 5721 5731
refl 5647
law 5733
subst 5714 5645 483 5732 5734
subst 5651 5652 5529 5712 5735
* 5642 1
+ 5722 5697
= 5737 5738
+ 276 5
* 5740 1
+ 5682 59
= 5741 5742
all 5743
spec 80 5636 307
spec 5744 5638 5745
spec 5739 274 5746
subst 5644 5647 5529 5736 5747
= 454 5342
= 412 1
+ 5636 5637
+ 275 5751
+ 5637 276
+ 272 5753
= 5754 1
+ 275 5637
+ 5636 5756
+ 272 276
+ 5637 5758
+ 5637 1
= 5759 5760
+ 272 1
+ 1 272
= 5762 5763
spec 15 275 307
spec 5764 5637 5765
refl 5757
law 5767
subst 5761 5756 5638 5766 5768
+ 272 5760
+ 5637 5762
= 5770 5771
+ 325 8
+ 325 1
+ 5 5774
= 5773 5775
all 5776
spec 34 275 307
spec 5777 5636 5778
spec 5772 5637 5779
subst 5755 5757 5639 5769 5780
= 412 5762
= 411 1
+ 5637 5636
+ 276 1
+ 1 276
= 5785 5786
spec 15 5637 307
spec 5787 5636 5788
+ 5637 350
+ 276 349
= 5791 5785
spec 3708 107 3709
refl 5790
law 5794
subst 5792 350 5636 5793 5795
+ 1 349
= 411 5797
spec 3698 122 3699
refl 351
law 5800
subst 5798 349 5637 5799 5801
subst 5783 5790 5784 5796 5802
subst 5783 5784 5751 5789 5803
refl 352
law 5805
subst 5782 351 5751 5804 5806
subst 5750 5752 5639 5781 5807
refl 353
law 5809
subst 5749 352 5639 5808 5810
subst 5635 5640 5529 5748 5811
refl 5632
law 5813
subst 5634 353 5529 5812 5814
+ 1 454
= 455 5816
= 453 1
* 107 279
* 122 282
+ 5820 272
+ 5819 5821
* 5822 271
* 122 275
+ 473 325
+ 5824 5825
* 5826 278
= 5827 1
* 5819 271
* 5821 271
+ 5829 5830
* 5824 278
* 5825 278
+ 5832 5833
= 5834 1
+ 486 5830
+ 553 5833
= 5837 710
= 5833 1
* 5820 271
+ 5840 5659
* 473 278
* 325 278
+ 5842 5843
= 5844 1
+ 489 5659
+ 556 5843
= 5847 731
* 325 1
* 1 325
= 5849 5850
spec 66 272 307
spec 5851 271 5852
refl 5846
law 5854
subst 5848 5659 273 5853 5855
+ 1 5843
= 5844 5857
= 5842 1
* 122 312
* 274 435
= 5861 3640
refl 5860
law 5863
subst 5862 312 475 3710 5864
* 473 1
* 274 3706
= 5866 5867
spec 5688 282 5689
spec 5868 271 5869
subst 5859 5860 489 5865 5870
refl 5841
law 5872
subst 5858 5840 489 5871 5873
subst 5845 5846 5526 5856 5874
* 5825 1
+ 5866 5849
= 5876 5877
+ 288 5
* 5879 1
* 288 1
+ 5881 59
= 5880 5882
all 5883
spec 80 5820 307
spec 5884 272 5885
spec 5878 271 5886
subst 5839 5841 5526 5875 5887
refl 5836
law 5889
subst 5838 5830 5526 5888 5890
+ 1 5833
= 5834 5892
= 5832 1
* 107 308
* 122 431
= 5896 3764
refl 5895
law 5898
subst 5897 308 477 3824 5899
* 5824 1
* 122 3696
= 5901 5902
spec 5728 279 5729
spec 5903 271 5904
subst 5894 5895 486 5900 5905
refl 5831
law 5907
subst 5893 5829 486 5906 5908
subst 5835 5836 5527 5891 5909
* 5826 1
+ 5901 5876
= 5911 5912
+ 287 5
* 5914 1
* 287 1
+ 5916 59
= 5915 5917
all 5918
spec 80 5819 307
spec 5919 5821 5920
spec 5913 271 5921
subst 5828 5831 5527 5910 5922
= 453 5351
= 416 1
+ 5819 5820
+ 272 5926
+ 5824 473
+ 325 5928
= 5929 1
+ 272 5820
+ 5819 5931
+ 325 473
+ 5824 5933
+ 5824 1
= 5934 5935
+ 1 325
= 5774 5937
spec 15 272 307
spec 5938 5820 5939
refl 5932
law 5941
subst 5936 5931 5821 5940 5942
+ 325 5935
+ 5824 5774
= 5944 5945
+ 392 8
+ 392 1
+ 5 5948
= 5947 5949
all 5950
spec 34 272 307
spec 5951 5819 5952
spec 5946 5820 5953
subst 5930 5932 5822 5943 5954
= 416 5774
= 415 1
+ 5820 5819
+ 473 1
+ 1 473
= 5959 5960
spec 15 5820 307
spec 5961 5819 5962
+ 5820 345
+ 473 414
= 5965 5959
spec 3698 107 3699
refl 5964
law 5968
subst 5966 345 5819 5967 5969
+ 1 414
= 415 5971
spec 3708 122 3709
refl 346
law 5974
subst 5972 344 5820 5973 5975
subst 5957 5964 5958 5970 5976
subst 5957 5958 5926 5963 5977
refl 347
law 5979
subst 5956 346 5926 5978 5980
subst 5925 5927 5822 5955 5981
refl 348
law 5983
subst 5924 347 5822 5982 5984
subst 5818 5823 5527 5923 5985
refl 354
law 5987
subst 5817 348 5527 5986 5988
subst 5525 5632 5530 5815 5989
subst 5525 5530 4691 5631 5990
refl 366
law 5992
subst 5524 354 4691 5991 5993
subst 4686 5121 4696 5522 5994
subst 4686 4696 1918 5120 5995
subst 4685 366 1918 5996 466
subst 1910 3422 1927 4683 5997
subst 1910 1927 539 3421 5998
refl 1907
law 6000
subst 1909 370 539 5999 6001
+ 1 463
= 515 6003
= 338 1
+ 289 518
+ 335 1
+ 333 1054
= 6007 6008
spec 1901 288 1902
spec 6009 518 6010
= 338 6007
spec 1675 291 1676
refl 293
law 6014
subst 6012 292 518 6013 6015
subst 6005 6006 520 6011 6016
refl 450
law 6018
subst 6004 293 520 6017 6019
subst 517 1907 540 6002 6020
subst 517 540 514 1906 6021
subst 516 450 514 6022 6019
+ 1 522
+ 490 520
+ 489 6025
+ 488 6026
+ 487 6027
+ 486 6028
+ 485 6029
+ 484 6030
+ 483 6031
+ 482 6032
+ 481 6033
+ 480 6034
+ 479 6035
+ 478 6036
+ 476 6037
+ 474 6038
+ 472 6039
+ 6024 6040
+ 5 559
+ 557 543
+ 556 6043
+ 555 6044
+ 554 6045
+ 553 6046
+ 552 6047
+ 551 6048
+ 490 6049
+ 550 6050
+ 549 6051
+ 548 6052
+ 486 6053
+ 547 6054
+ 545 6055
+ 544 6056
+ 482 6057
+ 6042 6058
= 6059 1
+ 522 6040
+ 1 6061
+ 559 6058
+ 5 6063
= 6064 8
= 6063 1
+ 490 496
+ 489 6067
+ 488 6068
+ 487 6069
+ 486 6070
+ 485 6071
+ 484 6072
+ 483 6073
+ 482 6074
+ 481 6075
+ 480 6076
+ 479 6077
+ 478 6078
+ 476 6079
+ 474 6080
+ 472 6081
+ 276 6082
+ 333 602
+ 557 6084
+ 556 6085
+ 555 6086
+ 554 6087
+ 553 6088
+ 552 6089
+ 551 6090
+ 490 6091
+ 550 6092
+ 549 6093
+ 548 6094
+ 486 6095
+ 547 6096
+ 545 6097
+ 544 6098
+ 482 6099
+ 273 6100
= 6101 1
+ 276 6081
+ 472 6103
+ 273 6099
+ 482 6105
= 6106 633
= 6105 1
+ 276 6080
+ 474 6109
+ 273 6098
+ 544 6111
= 6112 640
= 6111 1
+ 276 6079
+ 476 6115
+ 273 6097
+ 545 6117
= 6118 647
= 6117 1
+ 276 6078
+ 478 6121
+ 273 6096
+ 547 6123
= 6124 654
= 6123 1
+ 276 6077
+ 479 6127
+ 273 6095
+ 486 6129
= 6130 661
= 6129 1
+ 276 6076
+ 480 6133
+ 273 6094
+ 548 6135
= 6136 668
= 6135 1
+ 276 6075
+ 481 6139
+ 273 6093
+ 549 6141
= 6142 675
= 6141 1
+ 276 6074
+ 482 6145
+ 273 6092
+ 550 6147
= 6148 682
= 6147 1
+ 276 6073
+ 483 6151
+ 273 6091
+ 490 6153
= 6154 689
= 6153 1
+ 276 6072
+ 484 6157
+ 273 6090
+ 551 6159
= 6160 696
= 6159 1
+ 276 6071
+ 485 6163
+ 273 6089
+ 552 6165
= 6166 703
= 6165 1
+ 276 6070
+ 486 6169
+ 273 6088
+ 553 6171
= 6172 710
= 6171 1
+ 276 6069
+ 487 6175
+ 273 6087
+ 554 6177
= 6178 717
= 6177 1
+ 276 6068
+ 488 6181
+ 273 6086
+ 555 6183
= 6184 724
= 6183 1
+ 276 6067
+ 489 6187
+ 273 6085
+ 556 6189
= 6190 731
spec 2730 496 2736
refl 6188
law 6193
subst 6191 6187 498 6192 6194
+ 273 731
+ 556 740
= 6196 6197
spec 2734 489 2735
spec 6198 6067 6199
subst 6186 6188 499 6195 6200
refl 6182
law 6202
subst 6185 6181 499 6201 6203
+ 273 724
+ 555 740
= 6205 6206
spec 2734 488 2735
spec 6207 6068 6208
subst 6180 6182 500 6204 6209
refl 6176
law 6211
subst 6179 6175 500 6210 6212
spec 2743 6069 2744
subst 6174 6176 501 6213 6214
refl 6170
law 6216
subst 6173 6169 501 6215 6217
+ 273 710
+ 553 740
= 6219 6220
spec 2734 486 2735
spec 6221 6070 6222
subst 6168 6170 502 6218 6223
refl 6164
law 6225
subst 6167 6163 502 6224 6226
spec 2752 6071 2753
subst 6162 6164 503 6227 6228
refl 6158
law 6230
subst 6161 6157 503 6229 6231
spec 2761 6072 2762
subst 6156 6158 504 6232 6233
refl 6152
law 6235
subst 6155 6151 504 6234 6236
+ 273 689
+ 490 740
= 6238 6239
spec 2734 483 2735
spec 6240 6073 6241
subst 6150 6152 505 6237 6242
refl 6146
law 6244
subst 6149 6145 505 6243 6245
spec 4986 6074 4987
subst 6144 6146 506 6246 6247
refl 6140
law 6249
subst 6143 6139 506 6248 6250
spec 2770 6075 2771
subst 6138 6140 507 6251 6252
refl 6134
law 6254
subst 6137 6133 507 6253 6255
spec 2779 6076 2780
subst 6132 6134 508 6256 6257
refl 6128
law 6259
subst 6131 6127 508 6258 6260
spec 4994 6077 4995
subst 6126 6128 509 6261 6262
refl 6122
law 6264
subst 6125 6121 509 6263 6265
spec 2788 6078 2789
subst 6120 6122 510 6266 6267
refl 6116
law 6269
subst 6119 6115 510 6268 6270
spec 5003 6079 5004
subst 6114 6116 511 6271 6272
refl 6110
law 6274
subst 6113 6109 511 6273 6275
spec 5012 6080 5013
subst 6108 6110 512 6276 6277
refl 6104
law 6279
subst 6107 6103 512 6278 6280
spec 2797 6081 2798
subst 6102 6104 513 6281 6282
+ 521 6040
+ 276 6284
+ 558 6058
+ 273 6286
= 6287 740
= 6286 1
+ 288 493
+ 287 6290
+ 490 6291
+ 489 6292
+ 488 6293
+ 487 6294
+ 486 6295
+ 485 6296
+ 484 6297
+ 483 6298
+ 482 6299
+ 481 6300
+ 480 6301
+ 479 6302
+ 478 6303
+ 476 6304
+ 474 6305
+ 472 6306
+ 273 6307
+ 334 600
+ 333 6309
+ 557 6310
+ 556 6311
+ 555 6312
+ 554 6313
+ 553 6314
+ 552 6315
+ 551 6316
+ 490 6317
+ 550 6318
+ 549 6319
+ 548 6320
+ 486 6321
+ 547 6322
+ 545 6323
+ 544 6324
+ 482 6325
+ 326 6326
= 6327 1
+ 273 6306
+ 472 6329
+ 326 6325
+ 482 6331
= 6332 633
= 6331 1
+ 273 6305
+ 474 6335
+ 326 6324
+ 544 6337
= 6338 640
= 6337 1
+ 273 6304
+ 476 6341
+ 326 6323
+ 545 6343
= 6344 647
= 6343 1
+ 273 6303
+ 478 6347
+ 326 6322
+ 547 6349
= 6350 654
= 6349 1
+ 273 6302
+ 479 6353
+ 326 6321
+ 486 6355
= 6356 661
= 6355 1
+ 273 6301
+ 480 6359
+ 326 6320
+ 548 6361
= 6362 668
= 6361 1
+ 273 6300
+ 481 6365
+ 326 6319
+ 549 6367
= 6368 675
= 6367 1
+ 273 6299
+ 482 6371
+ 326 6318
+ 550 6373
= 6374 682
= 6373 1
+ 273 6298
+ 483 6377
+ 326 6317
+ 490 6379
= 6380 689
= 6379 1
+ 273 6297
+ 484 6383
+ 326 6316
+ 551 6385
= 6386 696
= 6385 1
+ 273 6296
+ 485 6389
+ 326 6315
+ 552 6391
= 6392 703
= 6391 1
+ 273 6295
+ 486 6395
+ 326 6314
+ 553 6397
= 6398 710
= 6397 1
+ 273 6294
+ 487 6401
+ 326 6313
+ 554 6403
= 6404 717
= 6403 1
+ 273 6293
+ 488 6407
+ 326 6312
+ 555 6409
= 6410 724
= 6409 1
+ 273 6292
+ 489 6413
+ 326 6311
+ 556 6415
= 6416 731
= 6415 1
+ 273 6291
+ 490 6419
+ 326 6310
+ 557 6421
= 6422 738
= 6421 1
+ 273 6290
+ 287 6425
+ 326 6309
+ 333 6427
= 6428 742
+ 326 1054
+ 334 1373
= 6430 6431
spec 2891 288 2892
spec 6432 493 6433
refl 6426
law 6435
subst 6429 6425 495 6434 6436
+ 326 742
+ 333 1373
= 6438 6439
spec 2891 287 2892
spec 6440 6290 6441
subst 6424 6426 496 6437 6442
refl 6420
law 6444
subst 6423 6419 496 6443 6445
spec 2886 6291 2893
subst 6418 6420 6067 6446 6447
refl 6414
law 6449
subst 6417 6413 6067 6448 6450
+ 326 731
= 6452 5616
spec 2891 489 2892
spec 6453 6292 6454
subst 6412 6414 6068 6451 6455
refl 6408
law 6457
subst 6411 6407 6068 6456 6458
spec 5599 6293 5600
subst 6406 6408 6069 6459 6460
refl 6402
law 6462
subst 6405 6401 6069 6461 6463
spec 2900 6294 2901
subst 6400 6402 6070 6464 6465
refl 6396
law 6467
subst 6399 6395 6070 6466 6468
+ 326 710
+ 553 1373
= 6470 6471
spec 2891 486 2892
spec 6472 6295 6473
subst 6394 6396 6071 6469 6474
refl 6390
law 6476
subst 6393 6389 6071 6475 6477
spec 2909 6296 2910
subst 6388 6390 6072 6478 6479
refl 6384
law 6481
subst 6387 6383 6072 6480 6482
spec 2918 6297 2919
subst 6382 6384 6073 6483 6484
refl 6378
law 6486
subst 6381 6377 6073 6485 6487
spec 5608 6298 5609
subst 6376 6378 6074 6488 6489
refl 6372
law 6491
subst 6375 6371 6074 6490 6492
spec 5041 6299 5042
subst 6370 6372 6075 6493 6494
refl 6366
law 6496
subst 6369 6365 6075 6495 6497
spec 2927 6300 2928
subst 6364 6366 6076 6498 6499
refl 6360
law 6501
subst 6363 6359 6076 6500 6502
spec 2936 6301 2937
subst 6358 6360 6077 6503 6504
refl 6354
law 6506
subst 6357 6353 6077 6505 6507
spec 5049 6302 5050
subst 6352 6354 6078 6508 6509
refl 6348
law 6511
subst 6351 6347 6078 6510 6512
spec 2945 6303 2946
subst 6346 6348 6079 6513 6514
refl 6342
law 6516
subst 6345 6341 6079 6515 6517
spec 5058 6304 5059
subst 6340 6342 6080 6518 6519
refl 6336
law 6521
subst 6339 6335 6080 6520 6522
spec 5067 6305 5068
subst 6334 6336 6081 6523 6524
refl 6330
law 6526
subst 6333 6329 6081 6525 6527
spec 2954 6306 2955
subst 6328 6330 6082 6528 6529
+ 284 6040
+ 273 6531
+ 330 6058
+ 326 6533
= 6534 1373
= 6533 1
+ 291 491
+ 288 6537
+ 287 6538
+ 490 6539
+ 489 6540
+ 488 6541
+ 487 6542
+ 486 6543
+ 485 6544
+ 484 6545
+ 483 6546
+ 482 6547
+ 481 6548
+ 480 6549
+ 479 6550
+ 478 6551
+ 476 6552
+ 474 6553
+ 472 6554
+ 280 6555
+ 290 598
+ 334 6557
+ 333 6558
+ 557 6559
+ 556 6560
+ 555 6561
+ 554 6562
+ 553 6563
+ 552 6564
+ 551 6565
+ 490 6566
+ 550 6567
+ 549 6568
+ 548 6569
+ 486 6570
+ 547 6571
+ 545 6572
+ 544 6573
+ 482 6574
+ 328 6575
= 6576 1
+ 280 6554
+ 472 6578
+ 328 6574
+ 482 6580
= 6581 633
= 6580 1
+ 280 6553
+ 474 6584
+ 328 6573
+ 544 6586
= 6587 640
= 6586 1
+ 280 6552
+ 476 6590
+ 328 6572
+ 545 6592
= 6593 647
= 6592 1
+ 280 6551
+ 478 6596
+ 328 6571
+ 547 6598
= 6599 654
= 6598 1
+ 280 6550
+ 479 6602
+ 328 6570
+ 486 6604
= 6605 661
= 6604 1
+ 280 6549
+ 480 6608
+ 328 6569
+ 548 6610
= 6611 668
= 6610 1
+ 280 6548
+ 481 6614
+ 328 6568
+ 549 6616
= 6617 675
= 6616 1
+ 280 6547
+ 482 6620
+ 328 6567
+ 550 6622
= 6623 682
= 6622 1
+ 280 6546
+ 483 6626
+ 328 6566
+ 490 6628
= 6629 689
= 6628 1
+ 280 6545
+ 484 6632
+ 328 6565
+ 551 6634
= 6635 696
= 6634 1
+ 280 6544
+ 485 6638
+ 328 6564
+ 552 6640
= 6641 703
= 6640 1
+ 280 6543
+ 486 6644
+ 328 6563
+ 553 6646
= 6647 710
= 6646 1
+ 280 6542
+ 487 6650
+ 328 6562
+ 554 6652
= 6653 717
= 6652 1
+ 280 6541
+ 488 6656
+ 328 6561
+ 555 6658
= 6659 724
= 6658 1
+ 280 6540
+ 489 6662
+ 328 6560
+ 556 6664
= 6665 731
= 6664 1
+ 280 6539
+ 490 6668
+ 328 6559
+ 557 6670
= 6671 738
= 6670 1
+ 280 6538
+ 287 6674
+ 328 6558
+ 333 6676
= 6677 742
= 6676 1
+ 280 6537
+ 288 6680
+ 328 6557
+ 334 6682
= 6683 1054
+ 328 1375
+ 290 1672
= 6685 6686
spec 3045 291 3046
spec 6687 491 6688
refl 6681
law 6690
subst 6684 6680 493 6689 6691
+ 328 1054
+ 334 1672
= 6693 6694
spec 3045 288 3046
spec 6695 6537 6696
subst 6679 6681 6290 6692 6697
refl 6675
law 6699
subst 6678 6674 6290 6698 6700
+ 328 742
+ 333 1672
= 6702 6703
spec 3045 287 3046
spec 6704 6538 6705
subst 6673 6675 6291 6701 6706
refl 6669
law 6708
subst 6672 6668 6291 6707 6709
spec 3040 6539 3047
subst 6667 6669 6292 6710 6711
refl 6663
law 6713
subst 6666 6662 6292 6712 6714
+ 328 731
+ 556 1672
= 6716 6717
spec 3045 489 3046
spec 6718 6540 6719
subst 6661 6663 6293 6715 6720
refl 6657
law 6722
subst 6660 6656 6293 6721 6723
+ 328 724
+ 555 1672
= 6725 6726
spec 3045 488 3046
spec 6727 6541 6728
subst 6655 6657 6294 6724 6729
refl 6651
law 6731
subst 6654 6650 6294 6730 6732
spec 3054 6542 3055
subst 6649 6651 6295 6733 6734
refl 6645
law 6736
subst 6648 6644 6295 6735 6737
+ 328 710
+ 553 1672
= 6739 6740
spec 3045 486 3046
spec 6741 6543 6742
subst 6643 6645 6296 6738 6743
refl 6639
law 6745
subst 6642 6638 6296 6744 6746
spec 3063 6544 3064
subst 6637 6639 6297 6747 6748
refl 6633
law 6750
subst 6636 6632 6297 6749 6751
spec 3072 6545 3073
subst 6631 6633 6298 6752 6753
refl 6627
law 6755
subst 6630 6626 6298 6754 6756
+ 328 689
+ 490 1672
= 6758 6759
spec 3045 483 3046
spec 6760 6546 6761
subst 6625 6627 6299 6757 6762
refl 6621
law 6764
subst 6624 6620 6299 6763 6765
+ 328 682
+ 550 1672
= 6767 6768
spec 3045 482 3046
spec 6769 6547 6770
subst 6619 6621 6300 6766 6771
refl 6615
law 6773
subst 6618 6614 6300 6772 6774
spec 3081 6548 3082
subst 6613 6615 6301 6775 6776
refl 6609
law 6778
subst 6612 6608 6301 6777 6779
spec 3090 6549 3091
subst 6607 6609 6302 6780 6781
refl 6603
law 6783
subst 6606 6602 6302 6782 6784
+ 328 661
+ 486 1672
= 6786 6787
spec 3045 479 3046
spec 6788 6550 6789
subst 6601 6603 6303 6785 6790
refl 6597
law 6792
subst 6600 6596 6303 6791 6793
spec 3099 6551 3100
subst 6595 6597 6304 6794 6795
refl 6591
law 6797
subst 6594 6590 6304 6796 6798
+ 328 647
+ 545 1672
= 6800 6801
spec 3045 476 3046
spec 6802 6552 6803
subst 6589 6591 6305 6799 6804
refl 6585
law 6806
subst 6588 6584 6305 6805 6807
+ 328 640
+ 544 1672
= 6809 6810
spec 3045 474 3046
spec 6811 6553 6812
subst 6583 6585 6306 6808 6813
refl 6579
law 6815
subst 6582 6578 6306 6814 6816
spec 3108 6554 3109
subst 6577 6579 6307 6817 6818
+ 283 6040
+ 280 6820
+ 329 6058
+ 328 6822
= 6823 1672
= 6822 1
+ 283 6039
+ 472 6826
+ 329 6057
+ 482 6828
= 6829 633
= 6828 1
+ 283 6038
+ 474 6832
+ 329 6056
+ 544 6834
= 6835 640
= 6834 1
+ 283 6037
+ 476 6838
+ 329 6055
+ 545 6840
= 6841 647
= 6840 1
+ 283 6036
+ 478 6844
+ 329 6054
+ 547 6846
= 6847 654
= 6846 1
+ 283 6035
+ 479 6850
+ 329 6053
+ 486 6852
= 6853 661
= 6852 1
+ 283 6034
+ 480 6856
+ 329 6052
+ 548 6858
= 6859 668
= 6858 1
+ 283 6033
+ 481 6862
+ 329 6051
+ 549 6864
= 6865 675
= 6864 1
+ 283 6032
+ 482 6868
+ 329 6050
+ 550 6870
= 6871 682
= 6870 1
+ 283 6031
+ 483 6874
+ 329 6049
+ 490 6876
= 6877 689
= 6876 1
+ 283 6030
+ 484 6880
+ 329 6048
+ 551 6882
= 6883 696
= 6882 1
+ 283 6029
+ 485 6886
+ 329 6047
+ 552 6888
= 6889 703
= 6888 1
+ 283 6028
+ 486 6892
+ 329 6046
+ 553 6894
= 6895 710
= 6894 1
+ 283 6027
+ 487 6898
+ 329 6045
+ 554 6900
= 6901 717
= 6900 1
+ 283 6026
+ 488 6904
+ 329 6044
+ 555 6906
= 6907 724
= 6906 1
+ 283 6025
+ 489 6910
+ 329 6043
+ 556 6912
= 6913 731
= 6912 1
+ 283 520
+ 490 6916
+ 329 543
+ 557 6918
= 6919 738
= 6918 1
+ 283 519
+ 287 6922
+ 329 542
+ 333 6924
= 6925 742
= 6924 1
+ 283 518
+ 288 6928
+ 329 541
+ 334 6930
= 6931 1054
+ 329 1375
+ 290 3174
= 6933 6934
spec 3189 291 3190
spec 6935 290 6936
refl 6929
law 6938
subst 6932 6928 6537 6937 6939
+ 329 1054
+ 334 3174
= 6941 6942
spec 3189 288 3190
spec 6943 518 6944
subst 6927 6929 6538 6940 6945
refl 6923
law 6947
subst 6926 6922 6538 6946 6948
+ 329 742
+ 333 3174
= 6950 6951
spec 3189 287 3190
spec 6952 519 6953
subst 6921 6923 6539 6949 6954
refl 6917
law 6956
subst 6920 6916 6539 6955 6957
+ 329 738
+ 557 3174
= 6959 6960
spec 3189 490 3190
spec 6961 520 6962
subst 6915 6917 6540 6958 6963
refl 6911
law 6965
subst 6914 6910 6540 6964 6966
+ 329 731
+ 556 3174
= 6968 6969
spec 3189 489 3190
spec 6970 6025 6971
subst 6909 6911 6541 6967 6972
refl 6905
law 6974
subst 6908 6904 6541 6973 6975
+ 329 724
+ 555 3174
= 6977 6978
spec 3189 488 3190
spec 6979 6026 6980
subst 6903 6905 6542 6976 6981
refl 6899
law 6983
subst 6902 6898 6542 6982 6984
spec 3184 6027 3191
subst 6897 6899 6543 6985 6986
refl 6893
law 6988
subst 6896 6892 6543 6987 6989
+ 329 710
+ 553 3174
= 6991 6992
spec 3189 486 3190
spec 6993 6028 6994
subst 6891 6893 6544 6990 6995
refl 6887
law 6997
subst 6890 6886 6544 6996 6998
spec 3199 6029 3200
subst 6885 6887 6545 6999 7000
refl 6881
law 7002
subst 6884 6880 6545 7001 7003
spec 3208 6030 3209
subst 6879 6881 6546 7004 7005
refl 6875
law 7007
subst 6878 6874 6546 7006 7008
+ 329 689
+ 490 3174
= 7010 7011
spec 3189 483 3190
spec 7012 6031 7013
subst 6873 6875 6547 7009 7014
refl 6869
law 7016
subst 6872 6868 6547 7015 7017
spec 5174 6032 5175
subst 6867 6869 6548 7018 7019
refl 6863
law 7021
subst 6866 6862 6548 7020 7022
spec 3217 6033 3218
subst 6861 6863 6549 7023 7024
refl 6857
law 7026
subst 6860 6856 6549 7025 7027
spec 3226 6034 3227
subst 6855 6857 6550 7028 7029
refl 6851
law 7031
subst 6854 6850 6550 7030 7032
+ 329 661
= 7034 5191
spec 3189 479 3190
spec 7035 6035 7036
subst 6849 6851 6551 7033 7037
refl 6845
law 7039
subst 6848 6844 6551 7038 7040
spec 3235 6036 3236
subst 6843 6845 6552 7041 7042
refl 6839
law 7044
subst 6842 6838 6552 7043 7045
+ 329 647
+ 545 3174
= 7047 7048
spec 3189 476 3190
spec 7049 6037 7050
subst 6837 6839 6553 7046 7051
refl 6833
law 7053
subst 6836 6832 6553 7052 7054
spec 5183 6038 5184
subst 6831 6833 6554 7055 7056
refl 6827
law 7058
subst 6830 6826 6554 7057 7059
spec 3244 6039 3245
subst 6825 6827 6555 7060 7061
refl 6821
law 7063
subst 6824 6820 6555 7062 7064
spec 3262 6040 3268
subst 6536 6821 6556 7065 7066
subst 6536 6556 6307 6819 7067
refl 6532
law 7069
subst 6535 6531 6307 7068 7070
spec 3277 6040 3283
subst 6289 6532 6308 7071 7072
subst 6289 6308 6082 6530 7073
refl 6285
law 7075
subst 6288 6284 6082 7074 7076
spec 3292 6040 3298
subst 6066 6285 6083 7077 7078
subst 6066 6083 513 6283 7079
refl 6062
law 7081
subst 6065 6061 513 7080 7082
+ 6042 1
+ 5 3290
= 7084 7085
spec 23 1 307
spec 22 522 7087
spec 7086 6040 7088
subst 6060 6062 514 7083 7089
+ 6024 381
+ 6042 447
= 7092 7084
= 447 1
+ 487 6025
+ 485 7095
+ 484 7096
+ 481 7097
+ 480 7098
+ 478 7099
+ 472 7100
+ 7101 3440
+ 554 6043
+ 552 7103
+ 551 7104
+ 549 7105
+ 548 7106
+ 547 7107
+ 482 7108
+ 486 3466
+ 545 7110
+ 544 7111
+ 7109 7112
= 7113 1
+ 7100 3440
+ 472 7115
+ 7108 7112
+ 482 7117
= 7118 633
= 7117 1
+ 476 6036
+ 474 7121
+ 478 7122
+ 545 6054
+ 544 7124
+ 547 7125
= 7126 1
+ 478 7121
+ 474 7128
+ 547 7124
+ 544 7130
= 7131 640
+ 547 647
+ 545 654
= 7133 7134
spec 4170 476 4171
spec 7135 6036 7136
refl 7129
law 7138
subst 7132 7128 6038 7137 7139
+ 547 640
+ 544 654
= 7141 7142
spec 4170 474 4171
spec 7143 7121 7144
subst 7127 7129 6039 7140 7145
+ 7099 3440
+ 478 7147
+ 7107 7112
+ 547 7149
= 7150 654
= 7149 1
+ 479 6034
+ 476 7153
+ 474 7154
+ 480 7155
+ 486 6052
+ 545 7157
+ 544 7158
+ 548 7159
= 7160 1
+ 480 7154
+ 474 7162
+ 548 7158
+ 544 7164
= 7165 640
= 7164 1
+ 480 7153
+ 476 7168
+ 548 7157
+ 545 7170
= 7171 647
+ 548 661
+ 486 668
= 7173 7174
spec 4189 479 4190
spec 7175 6034 7176
refl 7169
law 7178
subst 7172 7168 6036 7177 7179
+ 548 647
+ 545 668
= 7181 7182
spec 4189 476 4190
spec 7183 7153 7184
subst 7167 7169 7121 7180 7185
refl 7163
law 7187
subst 7166 7162 7121 7186 7188
+ 548 640
+ 544 668
= 7190 7191
spec 4189 474 4190
spec 7192 7154 7193
subst 7161 7163 7122 7189 7194
+ 7098 3440
+ 480 7196
+ 7106 7112
+ 548 7198
= 7199 668
= 7198 1
+ 479 6033
+ 476 7202
+ 474 7203
+ 481 7204
+ 486 6051
+ 545 7206
+ 544 7207
+ 549 7208
= 7209 1
+ 481 7203
+ 474 7211
+ 549 7207
+ 544 7213
= 7214 640
= 7213 1
+ 481 7202
+ 476 7217
+ 549 7206
+ 545 7219
= 7220 647
+ 549 661
+ 486 675
= 7222 7223
spec 4208 479 4209
spec 7224 6033 7225
refl 7218
law 7227
subst 7221 7217 7153 7226 7228
+ 549 647
+ 545 675
= 7230 7231
spec 4208 476 4209
spec 7232 7202 7233
subst 7216 7218 7154 7229 7234
refl 7212
law 7236
subst 7215 7211 7154 7235 7237
+ 549 640
+ 544 675
= 7239 7240
spec 4208 474 4209
spec 7241 7203 7242
subst 7210 7212 7155 7238 7243
+ 7097 3440
+ 481 7245
+ 7105 7112
+ 549 7247
= 7248 675
= 7247 1
+ 483 6030
+ 482 7251
+ 479 7252
+ 476 7253
+ 474 7254
+ 484 7255
+ 490 6048
+ 550 7257
+ 486 7258
+ 545 7259
+ 544 7260
+ 551 7261
= 7262 1
+ 484 7254
+ 474 7264
+ 551 7260
+ 544 7266
= 7267 640
= 7266 1
+ 484 7253
+ 476 7270
+ 551 7259
+ 545 7272
= 7273 647
= 7272 1
+ 484 7252
+ 479 7276
+ 551 7258
+ 486 7278
= 7279 661
= 7278 1
+ 484 7251
+ 482 7282
+ 551 7257
+ 550 7284
= 7285 682
+ 551 689
+ 490 696
= 7287 7288
spec 4227 483 4228
spec 7289 6030 7290
refl 7283
law 7292
subst 7286 7282 6032 7291 7293
+ 551 682
+ 550 696
= 7295 7296
spec 4227 482 4228
spec 7297 7251 7298
subst 7281 7283 6033 7294 7299
refl 7277
law 7301
subst 7280 7276 6033 7300 7302
+ 551 661
+ 486 696
= 7304 7305
spec 4227 479 4228
spec 7306 7252 7307
subst 7275 7277 7202 7303 7308
refl 7271
law 7310
subst 7274 7270 7202 7309 7311
+ 551 647
+ 545 696
= 7313 7314
spec 4227 476 4228
spec 7315 7253 7316
subst 7269 7271 7203 7312 7317
refl 7265
law 7319
subst 7268 7264 7203 7318 7320
+ 551 640
+ 544 696
= 7322 7323
spec 4227 474 4228
spec 7324 7254 7325
subst 7263 7265 7204 7321 7326
+ 7096 3440
+ 484 7328
+ 7104 7112
+ 551 7330
= 7331 696
= 7330 1
+ 483 6029
+ 482 7334
+ 479 7335
+ 476 7336
+ 474 7337
+ 485 7338
+ 490 6047
+ 550 7340
+ 486 7341
+ 545 7342
+ 544 7343
+ 552 7344
= 7345 1
+ 485 7337
+ 474 7347
+ 552 7343
+ 544 7349
= 7350 640
= 7349 1
+ 485 7336
+ 476 7353
+ 552 7342
+ 545 7355
= 7356 647
= 7355 1
+ 485 7335
+ 479 7359
+ 552 7341
+ 486 7361
= 7362 661
= 7361 1
+ 485 7334
+ 482 7365
+ 552 7340
+ 550 7367
= 7368 682
+ 552 689
+ 490 703
= 7370 7371
spec 4246 483 4247
spec 7372 6029 7373
refl 7366
law 7375
subst 7369 7365 7251 7374 7376
+ 552 682
+ 550 703
= 7378 7379
spec 4246 482 4247
spec 7380 7334 7381
subst 7364 7366 7252 7377 7382
refl 7360
law 7384
subst 7363 7359 7252 7383 7385
+ 552 661
+ 486 703
= 7387 7388
spec 4246 479 4247
spec 7389 7335 7390
subst 7358 7360 7253 7386 7391
refl 7354
law 7393
subst 7357 7353 7253 7392 7394
+ 552 647
+ 545 703
= 7396 7397
spec 4246 476 4247
spec 7398 7336 7399
subst 7352 7354 7254 7395 7400
refl 7348
law 7402
subst 7351 7347 7254 7401 7403
+ 552 640
+ 544 703
= 7405 7406
spec 4246 474 4247
spec 7407 7337 7408
subst 7346 7348 7255 7404 7409
+ 7095 3440
+ 485 7411
+ 7103 7112
+ 552 7413
= 7414 703
= 7413 1
+ 486 6027
+ 483 7417
+ 482 7418
+ 479 7419
+ 476 7420
+ 474 7421
+ 487 7422
+ 553 6045
+ 490 7424
+ 550 7425
+ 486 7426
+ 545 7427
+ 544 7428
+ 554 7429
= 7430 1
+ 487 7421
+ 474 7432
+ 554 7428
+ 544 7434
= 7435 640
= 7434 1
+ 487 7420
+ 476 7438
+ 554 7427
+ 545 7440
= 7441 647
= 7440 1
+ 487 7419
+ 479 7444
+ 554 7426
+ 486 7446
= 7447 661
= 7446 1
+ 487 7418
+ 482 7450
+ 554 7425
+ 550 7452
= 7453 682
= 7452 1
+ 487 7417
+ 483 7456
+ 554 7424
+ 490 7458
= 7459 689
+ 554 710
+ 553 717
= 7461 7462
spec 4265 486 4266
spec 7463 6027 7464
refl 7457
law 7466
subst 7460 7456 6029 7465 7467
+ 554 689
+ 490 717
= 7469 7470
spec 4265 483 4266
spec 7471 7417 7472
subst 7455 7457 7334 7468 7473
refl 7451
law 7475
subst 7454 7450 7334 7474 7476
+ 554 682
+ 550 717
= 7478 7479
spec 4265 482 4266
spec 7480 7418 7481
subst 7449 7451 7335 7477 7482
refl 7445
law 7484
subst 7448 7444 7335 7483 7485
+ 554 661
+ 486 717
= 7487 7488
spec 4265 479 4266
spec 7489 7419 7490
subst 7443 7445 7336 7486 7491
refl 7439
law 7493
subst 7442 7438 7336 7492 7494
+ 554 647
+ 545 717
= 7496 7497
spec 4265 476 4266
spec 7498 7420 7499
subst 7437 7439 7337 7495 7500
refl 7433
law 7502
subst 7436 7432 7337 7501 7503
+ 554 640
+ 544 717
= 7505 7506
spec 4265 474 4266
spec 7507 7421 7508
subst 7431 7433 7338 7504 7509
+ 6025 3440
+ 487 7511
+ 6043 7112
+ 554 7513
= 7514 717
= 7513 1
+ 489 520
+ 488 7517
+ 486 7518
+ 483 7519
+ 482 7520
+ 479 7521
+ 476 7522
+ 474 7523
+ 490 7524
+ 556 543
+ 555 7526
+ 553 7527
+ 490 7528
+ 550 7529
+ 486 7530
+ 545 7531
+ 544 7532
+ 557 7533
= 7534 1
+ 490 7523
+ 474 7536
+ 557 7532
+ 544 7538
= 7539 640
= 7538 1
+ 490 7522
+ 476 7542
+ 557 7531
+ 545 7544
= 7545 647
= 7544 1
+ 490 7521
+ 479 7548
+ 557 7530
+ 486 7550
= 7551 661
= 7550 1
+ 490 7520
+ 482 7554
+ 557 7529
+ 550 7556
= 7557 682
= 7556 1
+ 490 7519
+ 483 7560
+ 557 7528
+ 490 7562
= 7563 689
= 7562 1
+ 490 7518
+ 486 7566
+ 557 7527
+ 553 7568
= 7569 710
= 7568 1
+ 490 7517
+ 488 7572
+ 557 7526
+ 555 7574
= 7575 724
+ 557 731
+ 556 738
= 7577 7578
spec 4496 489 4497
spec 7579 520 7580
refl 7573
law 7582
subst 7576 7572 6026 7581 7583
+ 557 724
+ 555 738
= 7585 7586
spec 4496 488 4497
spec 7587 7517 7588
subst 7571 7573 6027 7584 7589
refl 7567
law 7591
subst 7570 7566 6027 7590 7592
+ 557 710
+ 553 738
= 7594 7595
spec 4496 486 4497
spec 7596 7518 7597
subst 7565 7567 7417 7593 7598
refl 7561
law 7600
subst 7564 7560 7417 7599 7601
+ 557 689
+ 490 738
= 7603 7604
spec 4496 483 4497
spec 7605 7519 7606
subst 7559 7561 7418 7602 7607
refl 7555
law 7609
subst 7558 7554 7418 7608 7610
+ 557 682
+ 550 738
= 7612 7613
spec 4496 482 4497
spec 7614 7520 7615
subst 7553 7555 7419 7611 7616
refl 7549
law 7618
subst 7552 7548 7419 7617 7619
+ 557 661
+ 486 738
= 7621 7622
spec 4496 479 4497
spec 7623 7521 7624
subst 7547 7549 7420 7620 7625
refl 7543
law 7627
subst 7546 7542 7420 7626 7628
+ 557 647
+ 545 738
= 7630 7631
spec 4496 476 4497
spec 7632 7522 7633
subst 7541 7543 7421 7629 7634
refl 7537
law 7636
subst 7540 7536 7421 7635 7637
+ 557 640
+ 544 738
= 7639 7640
spec 4496 474 4497
spec 7641 7523 7642
subst 7535 7537 7422 7638 7643
+ 520 3440
+ 490 7645
+ 543 7112
+ 557 7647
= 7648 738
= 7647 1
+ 489 519
+ 488 7651
+ 486 7652
+ 483 7653
+ 482 7654
+ 479 7655
+ 476 7656
+ 474 7657
+ 287 7658
+ 556 542
+ 555 7660
+ 553 7661
+ 490 7662
+ 550 7663
+ 486 7664
+ 545 7665
+ 544 7666
+ 333 7667
= 7668 1
+ 287 7657
+ 474 7670
+ 333 7666
+ 544 7672
= 7673 640
= 7672 1
+ 287 7656
+ 476 7676
+ 333 7665
+ 545 7678
= 7679 647
= 7678 1
+ 287 7655
+ 479 7682
+ 333 7664
+ 486 7684
= 7685 661
= 7684 1
+ 287 7654
+ 482 7688
+ 333 7663
+ 550 7690
= 7691 682
= 7690 1
+ 287 7653
+ 483 7694
+ 333 7662
+ 490 7696
= 7697 689
= 7696 1
+ 287 7652
+ 486 7700
+ 333 7661
+ 553 7702
= 7703 710
= 7702 1
+ 287 7651
+ 488 7706
+ 333 7660
+ 555 7708
= 7709 724
spec 768 519 769
refl 7707
law 7712
subst 7710 7706 7517 7711 7713
spec 777 7651 778
subst 7705 7707 7518 7714 7715
refl 7701
law 7717
subst 7704 7700 7518 7716 7718
spec 795 7652 796
subst 7699 7701 7519 7719 7720
refl 7695
law 7722
subst 7698 7694 7519 7721 7723
spec 822 7653 823
subst 7693 7695 7520 7724 7725
refl 7689
law 7727
subst 7692 7688 7520 7726 7728
spec 831 7654 832
subst 7687 7689 7521 7729 7730
refl 7683
law 7732
subst 7686 7682 7521 7731 7733
spec 858 7655 859
subst 7681 7683 7522 7734 7735
refl 7677
law 7737
subst 7680 7676 7522 7736 7738
spec 876 7656 877
subst 7675 7677 7523 7739 7740
refl 7671
law 7742
subst 7674 7670 7523 7741 7743
spec 885 7657 886
subst 7669 7671 7524 7744 7745
+ 519 3440
+ 287 7747
+ 542 7112
+ 333 7749
= 7750 742
= 7749 1
+ 489 518
+ 488 7753
+ 486 7754
+ 483 7755
+ 482 7756
+ 479 7757
+ 476 7758
+ 474 7759
+ 288 7760
+ 556 541
+ 555 7762
+ 553 7763
+ 490 7764
+ 550 7765
+ 486 7766
+ 545 7767
+ 544 7768
+ 334 7769
= 7770 1
+ 288 7759
+ 474 7772
+ 334 7768
+ 544 7774
= 7775 640
= 7774 1
+ 288 7758
+ 476 7778
+ 334 7767
+ 545 7780
= 7781 647
= 7780 1
+ 288 7757
+ 479 7784
+ 334 7766
+ 486 7786
= 7787 661
= 7786 1
+ 288 7756
+ 482 7790
+ 334 7765
+ 550 7792
= 7793 682
= 7792 1
+ 288 7755
+ 483 7796
+ 334 7764
+ 490 7798
= 7799 689
= 7798 1
+ 288 7754
+ 486 7802
+ 334 7763
+ 553 7804
= 7805 710
= 7804 1
+ 288 7753
+ 488 7808
+ 334 7762
+ 555 7810
= 7811 724
spec 1080 518 1081
refl 7809
law 7814
subst 7812 7808 7651 7813 7815
spec 1089 7753 1090
subst 7807 7809 7652 7816 7817
refl 7803
law 7819
subst 7806 7802 7652 7818 7820
spec 1107 7754 1108
subst 7801 7803 7653 7821 7822
refl 7797
law 7824
subst 7800 7796 7653 7823 7825
spec 1134 7755 1135
subst 7795 7797 7654 7826 7827
refl 7791
law 7829
subst 7794 7790 7654 7828 7830
spec 1143 7756 1144
subst 7789 7791 7655 7831 7832
refl 7785
law 7834
subst 7788 7784 7655 7833 7835
spec 1170 7757 1171
subst 7783 7785 7656 7836 7837
refl 7779
law 7839
subst 7782 7778 7656 7838 7840
spec 1188 7758 1189
subst 7777 7779 7657 7841 7842
refl 7773
law 7844
subst 7776 7772 7657 7843 7845
spec 1197 7759 1198
subst 7771 7773 7658 7846 7847
+ 518 3440
+ 288 7849
+ 541 7112
+ 334 7851
= 7852 1054
= 7851 1
+ 489 290
+ 488 7855
+ 486 7856
+ 483 7857
+ 482 7858
+ 479 7859
+ 476 7860
+ 474 7861
+ 291 7862
+ 556 336
+ 555 7864
+ 553 7865
+ 490 7866
+ 550 7867
+ 486 7868
+ 545 7869
+ 544 7870
+ 290 7871
= 7872 1
+ 291 7861
+ 474 7874
+ 290 7870
+ 544 7876
= 7877 640
= 7876 1
+ 291 7860
+ 476 7880
+ 290 7869
+ 545 7882
= 7883 647
= 7882 1
+ 291 7859
+ 479 7886
+ 290 7868
+ 486 7888
= 7889 661
= 7888 1
+ 291 7858
+ 482 7892
+ 290 7867
+ 550 7894
= 7895 682
= 7894 1
+ 291 7857
+ 483 7898
+ 290 7866
+ 490 7900
= 7901 689
= 7900 1
+ 291 7856
+ 486 7904
+ 290 7865
+ 553 7906
= 7907 710
= 7906 1
+ 291 7855
+ 488 7910
+ 290 7864
+ 555 7912
= 7913 724
spec 1409 290 1410
refl 7911
law 7916
subst 7914 7910 7753 7915 7917
spec 1418 7855 1419
subst 7909 7911 7754 7918 7919
refl 7905
law 7921
subst 7908 7904 7754 7920 7922
spec 1436 7856 1437
subst 7903 7905 7755 7923 7924
refl 7899
law 7926
subst 7902 7898 7755 7925 7927
spec 1463 7857 1464
subst 7897 7899 7756 7928 7929
refl 7893
law 7931
subst 7896 7892 7756 7930 7932
spec 1472 7858 1473
subst 7891 7893 7757 7933 7934
refl 7887
law 7936
subst 7890 7886 7757 7935 7937
spec 1499 7859 1500
subst 7885 7887 7758 7938 7939
refl 7881
law 7941
subst 7884 7880 7758 7940 7942
spec 1517 7860 1518
subst 7879 7881 7759 7943 7944
refl 7875
law 7946
subst 7878 7874 7759 7945 7947
spec 1526 7861 1527
subst 7873 7875 7760 7948 7949
+ 290 3440
+ 291 7951
+ 336 7112
+ 290 7953
= 7954 1375
= 7953 1
+ 290 3439
+ 474 7957
+ 336 7111
+ 544 7959
= 7960 640
= 7959 1
+ 290 3438
+ 476 7963
+ 336 7110
+ 545 7965
= 7966 647
= 7965 1
+ 290 3437
+ 479 7969
+ 336 3466
+ 486 7971
= 7972 661
= 7971 1
+ 290 3436
+ 482 7975
+ 336 3465
+ 550 7977
= 7978 682
= 7977 1
+ 290 3435
+ 483 7981
+ 336 3464
+ 490 7983
= 7984 689
= 7983 1
+ 290 3434
+ 486 7987
+ 336 3456
+ 553 7989
= 7990 710
= 7989 1
+ 290 489
+ 488 7993
+ 336 556
+ 555 7995
= 7996 724
spec 1675 489 1676
refl 7994
law 7999
subst 7997 7993 7855 7998 8000
spec 1735 489 1736
subst 7992 7994 7856 8001 8002
refl 7988
law 8004
subst 7991 7987 7856 8003 8005
spec 1753 3434 1754
subst 7986 7988 7857 8006 8007
refl 7982
law 8009
subst 7985 7981 7857 8008 8010
spec 1780 3435 1781
subst 7980 7982 7858 8011 8012
refl 7976
law 8014
subst 7979 7975 7858 8013 8015
spec 1789 3436 1790
subst 7974 7976 7859 8016 8017
refl 7970
law 8019
subst 7973 7969 7859 8018 8020
spec 1816 3437 1817
subst 7968 7970 7860 8021 8022
refl 7964
law 8024
subst 7967 7963 7860 8023 8025
spec 1834 3438 1835
subst 7962 7964 7861 8026 8027
refl 7958
law 8029
subst 7961 7957 7861 8028 8030
spec 1843 3439 1844
subst 7956 7958 7862 8031 8032
refl 7952
law 8034
subst 7955 7951 7862 8033 8035
spec 1867 3440 1873
subst 7854 7952 7863 8036 8037
subst 7854 7863 7760 7950 8038
refl 7850
law 8040
subst 7853 7849 7760 8039 8041
spec 1882 3440 1888
subst 7752 7850 7761 8042 8043
subst 7752 7761 7658 7848 8044
refl 7748
law 8046
subst 7751 7747 7658 8045 8047
spec 1897 3440 1903
subst 7650 7748 7659 8048 8049
subst 7650 7659 7524 7746 8050
refl 7646
law 8052
subst 7649 7645 7524 8051 8053
+ 6043 1
+ 557 1895
= 8055 8056
+ 4491 5
+ 8058 1
= 8059 4492
all 8060
spec 23 490 307
spec 8061 520 8062
spec 8057 3440 8063
subst 7516 7646 7525 8054 8064
subst 7516 7525 7422 7644 8065
refl 7512
law 8067
subst 7515 7511 7422 8066 8068
+ 7103 1
+ 554 8055
= 8070 8071
spec 4284 6025 4285
spec 8072 3440 8073
subst 7416 7512 7423 8069 8074
subst 7416 7423 7338 7510 8075
refl 7412
law 8077
subst 7415 7411 7338 8076 8078
+ 7104 1
+ 552 8070
= 8080 8081
spec 4298 7095 4299
spec 8082 3440 8083
subst 7333 7412 7339 8079 8084
subst 7333 7339 7255 7410 8085
refl 7329
law 8087
subst 7332 7328 7255 8086 8088
+ 7105 1
+ 551 8080
= 8090 8091
spec 4312 7096 4313
spec 8092 3440 8093
subst 7250 7329 7256 8089 8094
subst 7250 7256 7204 7327 8095
refl 7246
law 8097
subst 7249 7245 7204 8096 8098
+ 7106 1
+ 549 8090
= 8100 8101
spec 4326 7097 4327
spec 8102 3440 8103
subst 7201 7246 7205 8099 8104
subst 7201 7205 7155 7244 8105
refl 7197
law 8107
subst 7200 7196 7155 8106 8108
+ 7107 1
+ 548 8100
= 8110 8111
spec 4340 7098 4341
spec 8112 3440 8113
subst 7152 7197 7156 8109 8114
subst 7152 7156 7122 7195 8115
refl 7148
law 8117
subst 7151 7147 7122 8116 8118
+ 7108 1
+ 547 8110
= 8120 8121
spec 4354 7099 4355
spec 8122 3440 8123
subst 7120 7148 7123 8119 8124
subst 7120 7123 6039 7146 8125
refl 7116
law 8127
subst 7119 7115 6039 8126 8128
+ 7109 1
+ 482 8120
= 8130 8131
spec 4368 7100 4369
spec 8132 3440 8133
subst 7114 7116 6040 8129 8134
+ 7101 380
+ 7109 446
= 8137 8130
= 446 1
+ 3440 0
add0 3440
law 8141
+ 3440 379
+ 7112 445
+ 7112 1
= 8144 8145
= 445 1
* 1926 0
mul0 1926
law 8149
= 445 3444
refl 379
law 8152
subst 8151 317 1926 4671 8153
subst 8147 8148 0 8150 8154
refl 8143
law 8156
subst 8146 379 0 8155 8157
+ 1 445
= 446 8159
= 440 1
* 3440 51
* 7112 51
= 8163 1
* 474 51
* 3439 51
+ 8165 8166
* 544 51
* 7111 51
+ 8168 8169
= 8170 1
+ 474 8166
+ 544 8169
= 8173 640
= 8169 1
* 476 51
* 3438 51
+ 8176 8177
* 545 51
* 7110 51
+ 8179 8180
= 8181 1
+ 476 8177
+ 545 8180
= 8184 647
= 8180 1
* 479 51
* 3437 51
+ 8187 8188
* 486 51
* 3466 51
+ 8190 8191
= 8192 1
+ 479 8188
+ 486 8191
= 8195 661
= 8191 1
* 3436 51
+ 3875 8198
* 550 51
* 3465 51
+ 8200 8201
= 8202 1
+ 482 8198
+ 550 8201
= 8205 682
= 8201 1
* 483 51
* 3435 51
+ 8208 8209
* 3464 51
+ 3939 8211
= 8212 1
+ 483 8209
+ 490 8211
= 8215 689
= 8211 1
* 3434 51
+ 8190 8218
* 553 51
* 3456 51
+ 8220 8221
= 8222 1
+ 486 8218
+ 553 8221
= 8225 710
= 8221 1
* 488 51
* 489 51
+ 8228 8229
* 555 51
* 556 51
+ 8231 8232
= 8233 1
+ 488 8229
+ 555 8232
= 8236 724
spec 53 489 307
refl 8235
law 8239
subst 8237 8229 489 8238 8240
+ 1 8232
= 8233 8242
spec 53 488 307
refl 8230
law 8245
subst 8243 8228 488 8244 8246
subst 8234 8235 3434 8241 8247
* 3456 1
* 555 1
* 556 1
+ 8250 8251
= 8249 8252
* 3323 1
* 2441 1
+ 8255 59
= 8254 8256
all 8257
spec 80 488 307
spec 8258 489 8259
spec 8253 51 8260
subst 8227 8230 3434 8248 8261
refl 8224
law 8263
subst 8226 8218 3434 8262 8264
+ 1 8221
= 8222 8266
spec 53 486 307
refl 8219
law 8269
subst 8267 8190 486 8268 8270
subst 8223 8224 3435 8265 8271
* 3464 1
* 553 1
+ 8274 8249
= 8273 8275
* 3338 1
* 2312 1
+ 8278 59
= 8277 8279
all 8280
spec 80 486 307
spec 8281 3434 8282
spec 8276 51 8283
subst 8217 8219 3435 8272 8284
refl 8214
law 8286
subst 8216 8209 3435 8285 8287
+ 1 8211
= 8212 8289
spec 53 483 307
refl 8210
law 8292
subst 8290 8208 483 8291 8293
subst 8213 8214 3436 8288 8294
* 3465 1
* 490 1
+ 8297 8273
= 8296 8298
* 3353 1
+ 3961 59
= 8300 8301
all 8302
spec 80 483 307
spec 8303 3435 8304
spec 8299 51 8305
subst 8207 8210 3436 8295 8306
refl 8204
law 8308
subst 8206 8198 3436 8307 8309
+ 1 8201
= 8202 8311
spec 53 482 307
refl 8199
law 8314
subst 8312 3875 482 8313 8315
subst 8203 8204 3437 8310 8316
* 3466 1
+ 4116 8296
= 8318 8319
* 3368 1
* 2118 1
+ 8322 59
= 8321 8323
all 8324
spec 80 482 307
spec 8325 3436 8326
spec 8320 51 8327
subst 8197 8199 3437 8317 8328
refl 8194
law 8330
subst 8196 8188 3437 8329 8331
+ 1 8191
= 8192 8333
spec 53 479 307
refl 8189
law 8336
subst 8334 8187 479 8335 8337
subst 8193 8194 3438 8332 8338
* 7110 1
* 486 1
+ 8341 8318
= 8340 8342
* 3383 1
+ 8274 59
= 8344 8345
all 8346
spec 80 479 307
spec 8347 3437 8348
spec 8343 51 8349
subst 8186 8189 3438 8339 8350
refl 8183
law 8352
subst 8185 8177 3438 8351 8353
+ 1 8180
= 8181 8355
spec 53 476 307
refl 8178
law 8358
subst 8356 8176 476 8357 8359
subst 8182 8183 3439 8354 8360
* 7111 1
* 545 1
+ 8363 8340
= 8362 8364
* 3398 1
* 2000 1
+ 8367 59
= 8366 8368
all 8369
spec 80 476 307
spec 8370 3438 8371
spec 8365 51 8372
subst 8175 8178 3439 8361 8373
refl 8172
law 8375
subst 8174 8166 3439 8374 8376
+ 1 8169
= 8170 8378
spec 53 474 307
refl 8167
law 8381
subst 8379 8165 474 8380 8382
subst 8171 8172 3440 8377 8383
* 7112 1
* 544 1
+ 8386 8362
= 8385 8387
* 3413 1
* 1961 1
+ 8390 59
= 8389 8391
all 8392
spec 80 474 307
spec 8393 3439 8394
spec 8388 51 8395
subst 8164 8167 3440 8384 8396
= 440 52
refl 378
law 8399
subst 8398 320 3440 3848 8400
subst 8161 8162 3440 8397 8401
refl 380
law 8403
subst 8160 378 3440 8402 8404
subst 8139 8143 8140 8158 8405
subst 8139 8140 3440 8142 8406
refl 8136
law 8408
subst 8138 380 3440 8407 8409
+ 1 446
= 447 8411
= 429 1
+ 490 289
+ 487 8414
+ 485 8415
+ 484 8416
+ 481 518
+ 480 8418
+ 478 8419
+ 472 8420
+ 8417 8421
+ 557 335
+ 554 8423
+ 552 8424
+ 551 8425
+ 549 541
+ 548 8427
+ 547 8428
+ 482 8429
+ 8426 8430
= 8431 1
+ 481 7096
+ 480 8433
+ 478 8434
+ 472 8435
+ 484 8436
+ 549 7104
+ 548 8438
+ 547 8439
+ 482 8440
+ 551 8441
= 8442 1
+ 484 8435
+ 472 8444
+ 551 8440
+ 482 8446
= 8447 633
= 8446 1
+ 484 8434
+ 478 8450
+ 551 8439
+ 547 8452
= 8453 654
= 8452 1
+ 484 8433
+ 480 8456
+ 551 8438
+ 548 8458
= 8459 668
+ 551 675
+ 549 696
= 8461 8462
spec 4227 481 4228
spec 8463 7096 8464
refl 8457
law 8466
subst 8460 8456 7098 8465 8467
+ 551 668
+ 548 696
= 8469 8470
spec 4227 480 4228
spec 8471 8433 8472
subst 8455 8457 7099 8468 8473
refl 8451
law 8475
subst 8454 8450 7099 8474 8476
+ 551 654
+ 547 696
= 8478 8479
spec 4227 478 4228
spec 8480 8434 8481
subst 8449 8451 7100 8477 8482
refl 8445
law 8484
subst 8448 8444 7100 8483 8485
+ 551 633
+ 482 696
= 8487 8488
spec 4227 472 4228
spec 8489 8435 8490
subst 8443 8445 7101 8486 8491
+ 8416 8421
+ 484 8493
+ 8425 8430
+ 551 8495
= 8496 696
= 8495 1
+ 481 7095
+ 480 8499
+ 478 8500
+ 472 8501
+ 485 8502
+ 549 7103
+ 548 8504
+ 547 8505
+ 482 8506
+ 552 8507
= 8508 1
+ 485 8501
+ 472 8510
+ 552 8506
+ 482 8512
= 8513 633
= 8512 1
+ 485 8500
+ 478 8516
+ 552 8505
+ 547 8518
= 8519 654
= 8518 1
+ 485 8499
+ 480 8522
+ 552 8504
+ 548 8524
= 8525 668
+ 552 675
+ 549 703
= 8527 8528
spec 4246 481 4247
spec 8529 7095 8530
refl 8523
law 8532
subst 8526 8522 8433 8531 8533
+ 552 668
+ 548 703
= 8535 8536
spec 4246 480 4247
spec 8537 8499 8538
subst 8521 8523 8434 8534 8539
refl 8517
law 8541
subst 8520 8516 8434 8540 8542
+ 552 654
+ 547 703
= 8544 8545
spec 4246 478 4247
spec 8546 8500 8547
subst 8515 8517 8435 8543 8548
refl 8511
law 8550
subst 8514 8510 8435 8549 8551
+ 552 633
+ 482 703
= 8553 8554
spec 4246 472 4247
spec 8555 8501 8556
subst 8509 8511 8436 8552 8557
+ 8415 8421
+ 485 8559
+ 8424 8430
+ 552 8561
= 8562 703
= 8561 1
+ 481 6025
+ 480 8565
+ 478 8566
+ 472 8567
+ 487 8568
+ 549 6043
+ 548 8570
+ 547 8571
+ 482 8572
+ 554 8573
= 8574 1
+ 487 8567
+ 472 8576
+ 554 8572
+ 482 8578
= 8579 633
= 8578 1
+ 487 8566
+ 478 8582
+ 554 8571
+ 547 8584
= 8585 654
= 8584 1
+ 487 8565
+ 480 8588
+ 554 8570
+ 548 8590
= 8591 668
spec 4448 6025 4449
refl 8589
law 8594
subst 8592 8588 8499 8593 8595
spec 4457 8565 4458
subst 8587 8589 8500 8596 8597
refl 8583
law 8599
subst 8586 8582 8500 8598 8600
+ 554 654
+ 547 717
= 8602 8603
spec 4265 478 4266
spec 8604 8566 8605
subst 8581 8583 8501 8601 8606
refl 8577
law 8608
subst 8580 8576 8501 8607 8609
+ 554 633
+ 482 717
= 8611 8612
spec 4265 472 4266
spec 8613 8567 8614
subst 8575 8577 8502 8610 8615
+ 8414 8421
+ 487 8617
+ 8423 8430
+ 554 8619
= 8620 717
= 8619 1
+ 481 520
+ 480 8623
+ 478 8624
+ 472 8625
+ 490 8626
+ 549 543
+ 548 8628
+ 547 8629
+ 482 8630
+ 557 8631
= 8632 1
+ 490 8625
+ 472 8634
+ 557 8630
+ 482 8636
= 8637 633
= 8636 1
+ 490 8624
+ 478 8640
+ 557 8629
+ 547 8642
= 8643 654
= 8642 1
+ 490 8623
+ 480 8646
+ 557 8628
+ 548 8648
= 8649 668
spec 4506 520 4507
refl 8647
law 8652
subst 8650 8646 8565 8651 8653
spec 4515 8623 4516
subst 8645 8647 8566 8654 8655
refl 8641
law 8657
subst 8644 8640 8566 8656 8658
+ 557 654
+ 547 738
= 8660 8661
spec 4496 478 4497
spec 8662 8624 8663
subst 8639 8641 8567 8659 8664
refl 8635
law 8666
subst 8638 8634 8567 8665 8667
+ 557 633
+ 482 738
= 8669 8670
spec 4496 472 4497
spec 8671 8625 8672
subst 8633 8635 8568 8668 8673
+ 289 8421
+ 490 8675
+ 335 8430
+ 557 8677
= 8678 738
= 8677 1
+ 481 519
+ 480 8681
+ 478 8682
+ 472 8683
+ 287 8684
+ 549 542
+ 548 8686
+ 547 8687
+ 482 8688
+ 333 8689
= 8690 1
+ 287 8683
+ 472 8692
+ 333 8688
+ 482 8694
= 8695 633
= 8694 1
+ 287 8682
+ 478 8698
+ 333 8687
+ 547 8700
= 8701 654
= 8700 1
+ 287 8681
+ 480 8704
+ 333 8686
+ 548 8706
= 8707 668
spec 840 519 841
refl 8705
law 8710
subst 8708 8704 8623 8709 8711
spec 849 8681 850
subst 8703 8705 8624 8712 8713
refl 8699
law 8715
subst 8702 8698 8624 8714 8716
spec 867 8682 868
subst 8697 8699 8625 8717 8718
refl 8693
law 8720
subst 8696 8692 8625 8719 8721
spec 894 8683 895
subst 8691 8693 8626 8722 8723
+ 288 8421
+ 287 8725
+ 334 8430
+ 333 8727
= 8728 742
= 8727 1
+ 288 8420
+ 472 8731
+ 334 8429
+ 482 8733
= 8734 633
= 8733 1
+ 288 8419
+ 478 8737
+ 334 8428
+ 547 8739
= 8740 654
= 8739 1
+ 288 8418
+ 480 8743
+ 334 8427
+ 548 8745
= 8746 668
spec 1152 518 1153
refl 8744
law 8749
subst 8747 8743 8681 8748 8750
spec 1161 8418 1162
subst 8742 8744 8682 8751 8752
refl 8738
law 8754
subst 8741 8737 8682 8753 8755
spec 1179 8419 1180
subst 8736 8738 8683 8756 8757
refl 8732
law 8759
subst 8735 8731 8683 8758 8760
spec 1206 8420 1207
subst 8730 8732 8684 8761 8762
refl 8726
law 8764
subst 8729 8725 8684 8763 8765
spec 6009 8421 6010
subst 8680 8726 8685 8766 8767
subst 8680 8685 8626 8724 8768
refl 8676
law 8770
subst 8679 8675 8626 8769 8771
+ 8423 1
+ 557 6007
= 8773 8774
spec 8061 289 8062
spec 8775 8421 8776
subst 8622 8676 8627 8772 8777
subst 8622 8627 8568 8674 8778
refl 8618
law 8780
subst 8621 8617 8568 8779 8781
+ 8424 1
+ 554 8773
= 8783 8784
spec 4284 8414 4285
spec 8785 8421 8786
subst 8564 8618 8569 8782 8787
subst 8564 8569 8502 8616 8788
refl 8560
law 8790
subst 8563 8559 8502 8789 8791
+ 8425 1
+ 552 8783
= 8793 8794
spec 4298 8415 4299
spec 8795 8421 8796
subst 8498 8560 8503 8792 8797
subst 8498 8503 8436 8558 8798
refl 8494
law 8800
subst 8497 8493 8436 8799 8801
+ 8426 1
+ 551 8793
= 8803 8804
spec 4312 8416 4313
spec 8805 8421 8806
subst 8432 8494 8437 8802 8807
subst 8432 8437 7101 8492 8808
+ 8417 376
+ 8426 428
= 8811 8803
= 428 1
+ 481 291
+ 472 8814
+ 480 290
+ 478 8816
+ 8815 8817
+ 549 290
+ 482 8819
+ 548 336
+ 547 8821
+ 8820 8822
= 8823 1
+ 8814 8817
+ 472 8825
+ 8819 8822
+ 482 8827
= 8828 633
= 8827 1
+ 480 518
+ 478 8831
+ 481 8832
+ 548 541
+ 547 8834
+ 549 8835
= 8836 1
+ 481 8831
+ 478 8838
+ 549 8834
+ 547 8840
= 8841 654
+ 549 668
= 8843 4554
spec 4208 480 4209
spec 8844 518 8845
refl 8839
law 8847
subst 8842 8838 8419 8846 8848
+ 549 654
+ 547 675
= 8850 8851
spec 4208 478 4209
spec 8852 8831 8853
subst 8837 8839 8420 8849 8854
+ 291 8817
+ 481 8856
+ 290 8822
+ 549 8858
= 8859 675
= 8858 1
+ 291 8816
+ 478 8862
+ 290 8821
+ 547 8864
= 8865 654
spec 1490 290 1491
refl 8863
law 8868
subst 8866 8862 8831 8867 8869
spec 1508 8816 1509
subst 8861 8863 8832 8870 8871
refl 8857
law 8873
subst 8860 8856 8832 8872 8874
+ 8819 1
= 8876 1480
spec 4326 291 4327
spec 8877 8817 8878
subst 8830 8857 8833 8875 8879
subst 8830 8833 8420 8855 8880
refl 8826
law 8882
subst 8829 8825 8420 8881 8883
+ 8820 1
+ 482 8876
= 8885 8886
spec 4368 8814 4369
spec 8887 8817 8888
subst 8824 8826 8421 8884 8889
+ 8815 375
+ 8820 427
= 8892 8885
= 427 1
* 5377 279
* 5382 275
= 8896 1
* 5374 279
* 5376 279
+ 8898 8899
* 5379 275
* 5381 275
+ 8901 8902
= 8903 1
+ 478 8899
+ 547 8902
= 8906 654
= 8902 1
* 5375 279
+ 8909 290
* 5380 275
+ 8911 336
= 8912 1674
spec 5403 279 5404
refl 8910
law 8915
subst 8913 8909 480 8914 8916
spec 5412 279 5421
subst 8908 8910 8816 8917 8918
refl 8905
law 8920
subst 8907 8899 8816 8919 8921
+ 1 8902
= 8903 8923
spec 5431 279 5432
refl 8900
law 8926
subst 8924 8898 478 8925 8927
subst 8904 8905 8817 8922 8928
spec 5440 279 5449
subst 8897 8900 8817 8929 8930
= 427 3697
refl 375
law 8933
subst 8932 358 5377 5510 8934
subst 8894 8895 8817 8931 8935
refl 8891
law 8937
subst 8893 375 8817 8936 8938
+ 1 427
= 428 8940
= 422 1
* 5214 282
* 5218 279
= 8944 1
* 5211 282
* 5213 282
+ 8946 8947
* 5217 279
+ 5232 8949
= 8950 1
+ 472 8947
+ 482 8949
= 8953 633
= 8949 1
* 5212 282
+ 8956 291
* 5216 279
+ 8958 290
+ 1 290
= 8959 8960
spec 5241 282 5247
refl 8957
law 8963
subst 8961 8956 481 8962 8964
spec 5255 282 5264
subst 8955 8957 8814 8965 8966
refl 8952
law 8968
subst 8954 8947 8814 8967 8969
+ 1 8949
= 8950 8971
spec 5274 282 5280
refl 8948
law 8974
subst 8972 8946 472 8973 8975
subst 8951 8952 8815 8970 8976
spec 5288 282 5295
subst 8945 8948 8815 8977 8978
= 422 3707
refl 374
law 8981
subst 8980 363 5214 5363 8982
subst 8942 8943 8815 8979 8983
refl 376
law 8985
subst 8941 374 8815 8984 8986
subst 8813 8891 8818 8939 8987
subst 8813 8818 8421 8890 8988
refl 8810
law 8990
subst 8812 376 8421 8989 8991
+ 1 428
= 429 8993
= 418 1
+ 490 288
+ 485 8996
+ 487 287
+ 484 8998
+ 8997 8999
+ 557 334
+ 552 9001
+ 554 333
+ 551 9003
+ 9002 9004
= 9005 1
+ 484 8415
+ 485 9007
+ 552 696
+ 551 703
= 9009 9010
spec 4246 484 4247
spec 9011 8415 9012
+ 8996 8999
+ 485 9014
+ 9001 9004
+ 552 9016
= 9017 703
= 9016 1
+ 487 289
+ 484 9020
+ 490 9021
+ 554 335
+ 551 9023
+ 557 9024
= 9025 1
+ 490 9020
+ 484 9027
+ 557 9023
+ 551 9029
= 9030 696
+ 557 717
= 9032 4280
spec 4496 487 4497
spec 9033 289 9034
refl 9028
law 9036
subst 9031 9027 8415 9035 9037
spec 4490 9020 4498
subst 9026 9028 9007 9038 9039
+ 288 8999
+ 490 9041
+ 334 9004
+ 557 9043
= 9044 738
= 9043 1
+ 288 8998
+ 484 9047
+ 334 9003
+ 551 9049
= 9050 696
= 9049 1
+ 288 287
+ 487 9053
+ 334 333
+ 554 9055
= 9056 717
+ 1 334
= 1054 9058
spec 15 288 307
spec 9059 287 9060
refl 9054
law 9062
subst 9057 9053 289 9061 9063
spec 1098 287 1099
subst 9052 9054 9020 9064 9065
refl 9048
law 9067
subst 9051 9047 9020 9066 9068
spec 1125 8998 1126
subst 9046 9048 9021 9069 9070
refl 9042
law 9072
subst 9045 9041 9021 9071 9073
+ 9001 1
= 9075 1070
spec 8061 288 8062
spec 9076 8999 9077
subst 9019 9042 9022 9074 9078
subst 9019 9022 9007 9040 9079
refl 9015
law 9081
subst 9018 9014 9007 9080 9082
+ 9002 1
+ 552 9075
= 9084 9085
spec 4298 8996 4299
spec 9086 8999 9087
subst 9006 9015 9008 9083 9088
subst 9006 9008 8417 9013 9089
+ 8997 372
+ 9002 417
= 9092 9084
= 417 1
* 5822 274
* 5826 271
= 9096 1
* 5819 274
* 5821 274
+ 9098 9099
* 5824 271
* 5825 271
+ 9101 9102
= 9103 1
+ 484 9099
+ 551 9102
= 9106 696
= 9102 1
* 5820 274
* 272 274
+ 9109 9110
* 473 271
* 325 271
+ 9112 9113
= 9114 1
+ 487 9110
+ 554 9113
= 9117 717
spec 5851 274 5852
refl 9116
law 9120
subst 9118 9110 287 9119 9121
+ 1 9113
= 9114 9123
= 9112 1
* 122 309
* 274 308
= 9127 3640
refl 9126
law 9129
subst 9128 309 471 3818 9130
spec 5868 274 5869
subst 9125 9126 487 9131 9132
refl 9111
law 9134
subst 9124 9109 487 9133 9135
subst 9115 9116 8998 9122 9136
spec 5878 274 5886
subst 9108 9111 8998 9137 9138
refl 9105
law 9140
subst 9107 9099 8998 9139 9141
+ 1 9102
= 9103 9143
= 9101 1
* 107 313
* 122 436
= 9147 3764
refl 9146
law 9149
subst 9148 313 473 3700 9150
spec 5903 274 5904
subst 9145 9146 484 9151 9152
refl 9100
law 9154
subst 9144 9098 484 9153 9155
subst 9104 9105 8999 9142 9156
spec 5913 274 5921
subst 9097 9100 8999 9157 9158
= 417 5342
refl 372
law 9161
subst 9160 347 5822 5982 9162
subst 9094 9095 8999 9159 9163
refl 9091
law 9165
subst 9093 372 8999 9164 9166
+ 1 417
= 418 9168
= 413 1
* 5639 271
* 5642 278
= 9172 1
* 5636 271
* 5638 271
+ 9174 9175
* 5637 278
* 5641 278
+ 9177 9178
= 9179 1
+ 485 9175
+ 552 9178
= 9182 703
= 9178 1
+ 5648 436
* 276 278
* 272 278
+ 9186 9187
= 9188 1
+ 490 436
+ 557 9187
= 9191 738
spec 5667 271 5668
refl 9190
law 9194
subst 9192 436 288 9193 9195
+ 1 9187
= 9188 9197
= 9186 1
* 274 431
= 9200 3640
refl 5717
law 9202
subst 9201 308 477 3824 9203
spec 5684 271 5690
subst 9199 5717 490 9204 9205
refl 9185
law 9207
subst 9198 5648 490 9206 9208
subst 9189 9190 8996 9196 9209
spec 5699 271 5707
subst 9184 9185 8996 9210 9211
refl 9181
law 9213
subst 9183 9175 8996 9212 9214
+ 1 9178
= 9179 9216
= 9177 1
* 107 312
* 122 435
= 9220 3764
refl 9219
law 9222
subst 9221 312 475 3710 9223
spec 5724 271 5730
subst 9218 9219 485 9224 9225
refl 9176
law 9227
subst 9217 9174 485 9226 9228
subst 9180 9181 8997 9215 9229
spec 5739 271 5746
subst 9173 9176 8997 9230 9231
= 413 5351
refl 371
law 9234
subst 9233 352 5639 5808 9235
subst 9170 9171 8997 9232 9236
refl 373
law 9238
subst 9169 371 8997 9237 9239
subst 8995 9091 9000 9167 9240
subst 8995 9000 8417 9090 9241
refl 377
law 9243
subst 8994 373 8417 9242 9244
subst 8413 8810 8422 8992 9245
subst 8413 8422 7101 8809 9246
refl 381
law 9248
subst 8412 377 7101 9247 9249
subst 7094 8136 7102 8410 9250
subst 7094 7102 6040 8135 9251
refl 7091
law 9253
subst 7093 381 6040 9252 9254
+ 1 447
= 448 9256
= 386 1
+ 522 1
+ 559 5
= 9260 1
+ 1 521
+ 276 9262
spec 2806 521 2807
+ 521 1
+ 276 9265
+ 558 5
+ 273 9267
= 9268 740
= 9267 1
+ 1 284
+ 273 9271
spec 2733 284 2961
+ 284 1
+ 273 9274
+ 330 5
+ 326 9276
= 9277 1373
= 9276 1
+ 1 283
+ 280 9280
spec 3117 283 3118
+ 283 1
+ 280 9283
+ 329 5
+ 328 9285
= 9286 1672
spec 3176 1 3177
refl 9284
law 9289
subst 9287 9283 9280 9288 9290
spec 3262 1 3268
subst 9279 9284 9281 9291 9292
subst 9279 9281 9271 9282 9293
refl 9275
law 9295
subst 9278 9274 9271 9294 9296
spec 3277 1 3283
subst 9270 9275 9272 9297 9298
subst 9270 9272 9262 9273 9299
refl 9266
law 9301
subst 9269 9265 9262 9300 9302
spec 3292 1 3298
subst 9261 9266 9263 9303 9304
subst 9261 9263 6024 9264 9305
= 386 13
= 331 1
+ 4687 284
spec 5076 284 5077
+ 1 330
= 331 9311
refl 285
law 9313
subst 9312 277 4687 5593 9314
subst 9308 9309 522 9310 9315
refl 286
law 9317
subst 9307 285 522 9316 9318
subst 9258 9259 6024 9306 9319
refl 383
law 9321
subst 9257 286 6024 9320 9322
subst 449 7091 6041 9255 9323
subst 449 6041 514 7090 9324
subst 449 514 450 6023 9325
subst 449 450 384 470 9326
mp 385 409 9327
intro 9328
+ 52 461
+ 459 9330
+ 440 3444
+ 429 9332
= 9331 9333
= 1 444
subst 9335 317 320 307 4669
+ 3707 457
+ 455 9337
+ 440 461
+ 9338 9339
+ 422 3697
+ 418 9341
+ 9342 9339
= 9340 9343
= 1 426
subst 9345 358 363 307 5508
+ 5351 454
+ 422 457
+ 9347 9348
+ 9349 9339
+ 413 5342
+ 9351 9348
+ 9352 9339
= 9350 9353
= 1 416
subst 9355 347 352 307 5980
+ 371 353
+ 374 364
+ 9357 9358
+ 378 368
+ 9359 9360
refl 9361
law 9362
subst 9354 352 347 9356 9363
subst 9344 363 358 9346 9364
subst 9334 320 317 9336 9365
mp 382 9329 9366
mp 294 343 9367
intro 9368
mp 342 307 9369
intro 9370
gen 9371
mp 323 307 9372
intro 9373
dne 9374
intro 9375
s 314
+ 9377 1
= 9378 310
imp 9379 89
all 9380
imp 9381 89
s 437
+ 9383 1
= 9384 432
imp 9385 89
all 9386
imp 9387 89
+ 434 1
= 9389 5
imp 9390 89
all 9391
imp 9392 89
* 5 437
+ 441 9394
+ 9395 1
* 5 432
+ 9397 438
= 9396 9398
imp 9399 89
all 9400
imp 9401 89
imp 9393 9402
imp 9388 9403
* 275 281
+ 9405 9187
s 9406
+ 9407 1
* 272 281
+ 9409 431
= 9408 9410
imp 9411 89
all 9412
imp 9413 89
* 17 9410
* 5 9406
+ 9415 9416
+ 9417 1
* 5 9410
* 17 9406
+ 9419 9420
= 9418 9421
imp 9422 89
all 9423
imp 9424 89
imp 103 9425
imp 9414 9426
all 9427
* 325 282
+ 9429 9409
= 223 9430
imp 9431 89
all 9432
imp 9433 89
* 17 9430
+ 9435 229
+ 9436 1
* 5 9430
+ 9438 233
= 9437 9439
imp 9440 89
all 9441
imp 9442 89
imp 103 9443
imp 9434 9444
all 9445
all 9446
* 281 274
+ 9448 344
* 281 122
+ 309 9450
spec 243 9451 307
spec 9447 9449 9452
spec 9428 108 9453
spec 9404 18 9454
s 274
+ 9456 1
= 9457 271
imp 9458 89
all 9459
imp 9460 89
s 282
+ 9462 1
= 9463 279
imp 9464 89
all 9465
imp 9466 89
s 279
+ 9468 1
= 9469 275
imp 9470 89
all 9471
imp 9472 89
= 7 278
imp 9474 89
all 9475
imp 9476 89
* 275 5
+ 435 9478
s 9479
+ 9480 1
* 279 5
+ 431 9482
= 9481 9483
imp 9484 89
all 9485
imp 9486 89
imp 9477 9487
imp 9473 9488
s 275
+ 9490 1
= 9491 272
imp 9492 89
all 9493
imp 9494 89
* 275 17
* 272 5
+ 9496 9497
s 9498
+ 9499 1
* 272 17
+ 9501 9478
= 9500 9502
imp 9503 89
all 9504
imp 9505 89
imp 254 9506
imp 9495 9507
all 9508
= 223 325
imp 9510 89
all 9511
imp 9512 89
* 325 5
+ 255 9514
s 9515
+ 9516 1
* 325 17
+ 9518 130
= 9517 9519
imp 9520 89
all 9521
imp 9522 89
imp 254 9523
imp 9513 9524
all 9525
all 9526
spec 269 282 307
spec 9527 281 9528
spec 9509 274 9529
spec 9489 122 9530
= 7 275
imp 9532 89
all 9533
imp 9534 89
+ 0 281
= 1 282
+ 0 282
= 1 9538
spec 3 281 307
refl 9536
law 9541
subst 9539 9536 281 9540 9542
refl 281
law 9544
subst 9537 281 9536 9543 9545
+ 0 279
s 9547
+ 9548 1
= 9549 5
imp 9550 89
all 9551
imp 9552 89
= 1 279
= 1 9547
spec 3 282 307
refl 9538
law 9557
subst 9555 9538 282 9556 9558
refl 282
law 9560
subst 9554 282 9538 9559 9561
subst 9553 9538 282 9562 307
subst 9535 9536 281 9546 9563
mp 9467 9531 9564
+ 0 122
= 1 274
+ 0 274
= 1 9568
spec 3 122 307
refl 9566
law 9571
subst 9569 9566 122 9570 9572
refl 122
law 9574
subst 9567 122 9566 9573 9575
+ 0 271
s 9577
+ 9578 1
= 9579 5
imp 9580 89
all 9581
imp 9582 89
= 1 271
= 1 9577
spec 3 274 307
refl 9568
law 9587
subst 9585 9568 274 9586 9588
refl 274
law 9590
subst 9584 274 9568 9589 9591
subst 9583 9568 274 9592 307
subst 9477 9566 122 9576 9593
mp 9461 9565 9594
mp 9382 9455 9595
mp 304 9596 307
mp 324 9376 9597
intro 9598
mp 306 307 9599
intro 307
imp 9402 9393
imp 9388 9602
imp 9425 103
imp 9414 9604
all 9605
imp 9443 103
imp 9434 9607
all 9608
all 9609
spec 249 9451 307
spec 9610 9449 9611
spec 9606 108 9612
spec 9603 18 9613
mp 9382 9614 9595
mp 324 9615 307
mp 304 9601 9616
intro 9617
+ 443 1
= 9619 439
imp 9620 89
all 9621
imp 9622 89
spec 9621 1 307
+ 372 371
+ 375 374
+ 9625 9626
* 286 51
* 293 0
+ 9628 9629
+ 9627 9630
+ 353 348
+ 364 359
+ 9632 9633
* 293 51
* 286 0
+ 9635 9636
+ 9634 9637
= 9631 9638
+ 317 9638
+ 320 9638
= 9640 9641
+ 444 1
+ 439 1
= 9643 9644
= 444 439
imp 9645 9646
+ 271 107
* 9648 9410
+ 274 122
* 9650 9406
+ 9649 9651
+ 9652 17
+ 9653 1
= 9654 8
= 9653 5
imp 9655 9656
all 9657
spec 40 317 307
spec 9658 320 9659
spec 9647 9638 9660
mp 9642 9661 307
intro 9662
+ 454 453
+ 457 456
+ 9664 9665
* 338 51
* 386 0
+ 9667 9668
+ 9666 9669
+ 444 9670
= 9671 1
+ 320 9631
+ 439 9670
= 9644 9674
+ 417 413
+ 427 422
+ 9676 9677
* 386 51
* 338 0
+ 9679 9680
+ 9678 9681
= 1 9682
refl 9631
law 9684
subst 9683 9631 9638 307 9685
refl 9641
law 9687
subst 9675 9638 9631 9686 9688
+ 439 9682
= 1 9690
= 9690 1
+ 487 498
+ 485 9693
+ 484 9694
+ 481 9695
+ 480 9696
+ 478 9697
+ 472 9698
+ 1 9699
+ 3440 9700
+ 273 6084
+ 557 9702
+ 554 9703
+ 552 9704
+ 551 9705
+ 549 9706
+ 548 9707
+ 547 9708
+ 482 9709
+ 5 9710
+ 7112 9711
= 9712 1
+ 472 511
+ 1 9714
+ 474 9715
+ 556 9703
+ 555 9717
+ 554 9718
+ 553 9719
+ 552 9720
+ 551 9721
+ 490 9722
+ 550 9723
+ 549 9724
+ 548 9725
+ 486 9726
+ 547 9727
+ 545 9728
+ 482 9729
+ 5 9730
+ 544 9731
= 9732 1
+ 474 9714
+ 1 9734
+ 544 9730
+ 5 9736
= 9737 8
spec 1960 511 1968
refl 9735
law 9740
subst 9738 9734 513 9739 9741
spec 1975 9714 1976
subst 9733 9735 514 9742 9743
+ 3439 9700
+ 474 9745
+ 7111 9711
+ 544 9747
= 9748 640
= 9747 1
+ 472 510
+ 1 9751
+ 476 9752
+ 482 9728
+ 5 9754
+ 545 9755
= 9756 1
+ 476 9751
+ 1 9758
+ 545 9754
+ 5 9760
= 9761 8
spec 1999 510 2007
refl 9759
law 9764
subst 9762 9758 9714 9763 9765
spec 2014 9751 2015
subst 9757 9759 9715 9766 9767
+ 3438 9700
+ 476 9769
+ 7110 9711
+ 545 9771
= 9772 647
= 9771 1
+ 478 508
+ 472 9775
+ 1 9776
+ 479 9777
+ 547 9726
+ 482 9779
+ 5 9780
+ 486 9781
= 9782 1
+ 479 9776
+ 1 9784
+ 486 9780
+ 5 9786
= 9787 8
= 9786 1
+ 479 9775
+ 472 9790
+ 486 9779
+ 482 9792
= 9793 633
spec 2046 508 2052
refl 9791
law 9796
subst 9794 9790 510 9795 9797
spec 2059 9775 2060
subst 9789 9791 9751 9798 9799
refl 9785
law 9801
subst 9788 9784 9751 9800 9802
spec 2068 9776 2069
subst 9783 9785 9752 9803 9804
+ 3437 9700
+ 479 9806
+ 3466 9711
+ 486 9808
= 9809 661
= 9808 1
+ 481 505
+ 480 9812
+ 478 9813
+ 472 9814
+ 1 9815
+ 482 9816
+ 549 9723
+ 548 9818
+ 547 9819
+ 482 9820
+ 5 9821
+ 550 9822
= 9823 1
+ 482 9815
+ 1 9825
+ 550 9821
+ 5 9827
= 9828 8
= 9827 1
+ 482 9814
+ 472 9831
+ 550 9820
+ 482 9833
= 9834 633
= 9833 1
+ 482 9813
+ 478 9837
+ 550 9819
+ 547 9839
= 9840 654
= 9839 1
+ 482 9812
+ 480 9843
+ 550 9818
+ 548 9845
= 9846 668
spec 2116 505 2125
refl 9844
law 9849
subst 9847 9843 507 9848 9850
spec 2132 9812 2133
subst 9842 9844 508 9851 9852
refl 9838
law 9854
subst 9841 9837 508 9853 9855
spec 2141 9813 2142
subst 9836 9838 9775 9856 9857
refl 9832
law 9859
subst 9835 9831 9775 9858 9860
spec 2150 9814 2151
subst 9830 9832 9776 9861 9862
refl 9826
law 9864
subst 9829 9825 9776 9863 9865
spec 2159 9815 2160
subst 9824 9826 9777 9866 9867
+ 3436 9700
+ 482 9869
+ 3465 9711
+ 550 9871
= 9872 682
= 9871 1
+ 481 504
+ 480 9875
+ 478 9876
+ 472 9877
+ 1 9878
+ 483 9879
+ 549 9722
+ 548 9881
+ 547 9882
+ 482 9883
+ 5 9884
+ 490 9885
= 9886 1
+ 483 9878
+ 1 9888
+ 490 9884
+ 5 9890
= 9891 8
= 9890 1
+ 483 9877
+ 472 9894
+ 490 9883
+ 482 9896
= 9897 633
= 9896 1
+ 483 9876
+ 478 9900
+ 490 9882
+ 547 9902
= 9903 654
= 9902 1
+ 483 9875
+ 480 9906
+ 490 9881
+ 548 9908
= 9909 668
spec 2207 504 2213
refl 9907
law 9912
subst 9910 9906 9812 9911 9913
spec 2220 9875 2221
subst 9905 9907 9813 9914 9915
refl 9901
law 9917
subst 9904 9900 9813 9916 9918
spec 2229 9876 2230
subst 9899 9901 9814 9919 9920
refl 9895
law 9922
subst 9898 9894 9814 9921 9923
spec 2238 9877 2239
subst 9893 9895 9815 9924 9925
refl 9889
law 9927
subst 9892 9888 9815 9926 9928
spec 2247 9878 2248
subst 9887 9889 9816 9929 9930
+ 3435 9700
+ 483 9932
+ 3464 9711
+ 490 9934
= 9935 689
= 9934 1
+ 485 501
+ 484 9938
+ 481 9939
+ 480 9940
+ 478 9941
+ 472 9942
+ 1 9943
+ 486 9944
+ 552 9719
+ 551 9946
+ 549 9947
+ 548 9948
+ 547 9949
+ 482 9950
+ 5 9951
+ 553 9952
= 9953 1
+ 486 9943
+ 1 9955
+ 553 9951
+ 5 9957
= 9958 8
= 9957 1
+ 486 9942
+ 472 9961
+ 553 9950
+ 482 9963
= 9964 633
= 9963 1
+ 486 9941
+ 478 9967
+ 553 9949
+ 547 9969
= 9970 654
= 9969 1
+ 486 9940
+ 480 9973
+ 553 9948
+ 548 9975
= 9976 668
= 9975 1
+ 486 9939
+ 481 9979
+ 553 9947
+ 549 9981
= 9982 675
= 9981 1
+ 486 9938
+ 484 9985
+ 553 9946
+ 551 9987
= 9988 696
spec 2311 501 2319
refl 9986
law 9991
subst 9989 9985 503 9990 9992
spec 2326 9938 2327
subst 9984 9986 504 9993 9994
refl 9980
law 9996
subst 9983 9979 504 9995 9997
spec 2335 9939 2336
subst 9978 9980 9875 9998 9999
refl 9974
law 10001
subst 9977 9973 9875 10000 10002
spec 2344 9940 2345
subst 9972 9974 9876 10003 10004
refl 9968
law 10006
subst 9971 9967 9876 10005 10007
spec 2353 9941 2354
subst 9966 9968 9877 10008 10009
refl 9962
law 10011
subst 9965 9961 9877 10010 10012
spec 2362 9942 2363
subst 9960 9962 9878 10013 10014
refl 9956
law 10016
subst 9959 9955 9878 10015 10017
spec 2049 9943 2369
subst 9954 9956 9879 10018 10019
+ 3434 9700
+ 486 10021
+ 3456 9711
+ 553 10023
= 10024 710
= 10023 1
+ 487 499
+ 485 10027
+ 484 10028
+ 481 10029
+ 480 10030
+ 478 10031
+ 472 10032
+ 1 10033
+ 488 10034
+ 554 9717
+ 552 10036
+ 551 10037
+ 549 10038
+ 548 10039
+ 547 10040
+ 482 10041
+ 5 10042
+ 555 10043
= 10044 1
+ 488 10033
+ 1 10046
+ 555 10042
+ 5 10048
= 10049 8
= 10048 1
+ 488 10032
+ 472 10052
+ 555 10041
+ 482 10054
= 10055 633
= 10054 1
+ 488 10031
+ 478 10058
+ 555 10040
+ 547 10060
= 10061 654
= 10060 1
+ 488 10030
+ 480 10064
+ 555 10039
+ 548 10066
= 10067 668
= 10066 1
+ 488 10029
+ 481 10070
+ 555 10038
+ 549 10072
= 10073 675
= 10072 1
+ 488 10028
+ 484 10076
+ 555 10037
+ 551 10078
= 10079 696
= 10078 1
+ 488 10027
+ 485 10082
+ 555 10036
+ 552 10084
= 10085 703
spec 2440 499 2448
refl 10083
law 10088
subst 10086 10082 501 10087 10089
spec 2455 10027 2456
subst 10081 10083 9938 10090 10091
refl 10077
law 10093
subst 10080 10076 9938 10092 10094
spec 2464 10028 2465
subst 10075 10077 9939 10095 10096
refl 10071
law 10098
subst 10074 10070 9939 10097 10099
spec 2473 10029 2474
subst 10069 10071 9940 10100 10101
refl 10065
law 10103
subst 10068 10064 9940 10102 10104
spec 2482 10030 2483
subst 10063 10065 9941 10105 10106
refl 10059
law 10108
subst 10062 10058 9941 10107 10109
spec 2491 10031 2492
subst 10057 10059 9942 10110 10111
refl 10053
law 10113
subst 10056 10052 9942 10112 10114
spec 2500 10032 2501
subst 10051 10053 9943 10115 10116
refl 10047
law 10118
subst 10050 10046 9943 10117 10119
spec 2509 10033 2510
subst 10045 10047 9944 10120 10121
+ 489 9700
+ 488 10123
+ 556 9711
+ 555 10125
= 10126 724
= 10125 1
+ 489 9699
+ 1 10129
+ 556 9710
+ 5 10131
= 10132 8
= 10131 1
+ 489 9698
+ 472 10135
+ 556 9709
+ 482 10137
= 10138 633
= 10137 1
+ 489 9697
+ 478 10141
+ 556 9708
+ 547 10143
= 10144 654
= 10143 1
+ 489 9696
+ 480 10147
+ 556 9707
+ 548 10149
= 10150 668
= 10149 1
+ 489 9695
+ 481 10153
+ 556 9706
+ 549 10155
= 10156 675
= 10155 1
+ 489 9694
+ 484 10159
+ 556 9705
+ 551 10161
= 10162 696
= 10161 1
+ 489 9693
+ 485 10165
+ 556 9704
+ 552 10167
= 10168 703
spec 2581 498 2589
refl 10166
law 10171
subst 10169 10165 10027 10170 10172
spec 2596 9693 2597
subst 10164 10166 10028 10173 10174
refl 10160
law 10176
subst 10163 10159 10028 10175 10177
spec 2605 9694 2606
subst 10158 10160 10029 10178 10179
refl 10154
law 10181
subst 10157 10153 10029 10180 10182
spec 2614 9695 2615
subst 10152 10154 10030 10183 10184
refl 10148
law 10186
subst 10151 10147 10030 10185 10187
spec 2623 9696 2624
subst 10146 10148 10031 10188 10189
refl 10142
law 10191
subst 10145 10141 10031 10190 10192
spec 2632 9697 2633
subst 10140 10142 10032 10193 10194
refl 10136
law 10196
subst 10139 10135 10032 10195 10197
spec 2641 9698 2642
subst 10134 10136 10033 10198 10199
refl 10130
law 10201
subst 10133 10129 10033 10200 10202
spec 2650 9699 2651
subst 10128 10130 10034 10203 10204
refl 10124
law 10206
subst 10127 10123 10034 10205 10207
+ 3456 1
= 10209 5562
spec 3326 489 3327
spec 10210 9700 10211
subst 10026 10124 10035 10208 10212
subst 10026 10035 9944 10122 10213
refl 10022
law 10215
subst 10025 10021 9944 10214 10216
+ 3464 1
+ 553 10209
= 10218 10219
spec 3341 3434 3342
spec 10220 9700 10221
subst 9937 10022 9945 10217 10222
subst 9937 9945 9879 10020 10223
refl 9933
law 10225
subst 9936 9932 9879 10224 10226
+ 3465 1
+ 490 10218
= 10228 10229
spec 3356 3435 3357
spec 10230 9700 10231
subst 9874 9933 9880 10227 10232
subst 9874 9880 9816 9931 10233
refl 9870
law 10235
subst 9873 9869 9816 10234 10236
+ 3466 1
+ 550 10228
= 10238 10239
spec 3371 3436 3372
spec 10240 9700 10241
subst 9811 9870 9817 10237 10242
subst 9811 9817 9777 9868 10243
refl 9807
law 10245
subst 9810 9806 9777 10244 10246
+ 7110 1
+ 486 10238
= 10248 10249
spec 3386 3437 3387
spec 10250 9700 10251
subst 9774 9807 9778 10247 10252
subst 9774 9778 9752 9805 10253
refl 9770
law 10255
subst 9773 9769 9752 10254 10256
+ 7111 1
+ 545 10248
= 10258 10259
spec 3401 3438 3402
spec 10260 9700 10261
subst 9750 9770 9753 10257 10262
subst 9750 9753 9715 9768 10263
refl 9746
law 10265
subst 9749 9745 9715 10264 10266
+ 544 10258
= 8145 10268
spec 3416 3439 3417
spec 10269 9700 10270
subst 9713 9746 9716 10267 10271
subst 9713 9716 514 9744 10272
+ 3440 9631
+ 7112 9682
= 10275 8145
= 9682 1
+ 7101 6024
+ 7109 6042
= 10279 1
+ 1 9698
+ 472 10281
spec 4150 9698 4153
+ 7100 6024
+ 472 10284
+ 7108 6042
+ 482 10286
= 10287 633
= 10286 1
+ 1 9697
+ 478 10290
spec 4165 9697 4172
+ 7099 6024
+ 478 10293
+ 7107 6042
+ 547 10295
= 10296 654
= 10295 1
+ 1 9696
+ 480 10299
spec 4184 9696 4191
+ 7098 6024
+ 480 10302
+ 7106 6042
+ 548 10304
= 10305 668
= 10304 1
+ 1 9695
+ 481 10308
spec 4203 9695 4210
+ 7097 6024
+ 481 10311
+ 7105 6042
+ 549 10313
= 10314 675
= 10313 1
+ 1 9694
+ 484 10317
spec 4222 9694 4229
+ 7096 6024
+ 484 10320
+ 7104 6042
+ 551 10322
= 10323 696
= 10322 1
+ 1 9693
+ 485 10326
spec 4241 9693 4248
+ 7095 6024
+ 485 10329
+ 7103 6042
+ 552 10331
= 10332 703
= 10331 1
+ 1 498
+ 487 10335
spec 4260 498 4267
+ 6025 6024
+ 487 10338
+ 6043 6042
+ 554 10340
= 10341 717
= 10340 1
+ 1 497
+ 490 10344
spec 4496 1 4497
spec 2210 497 10346
+ 520 6024
+ 490 10348
+ 543 6042
+ 557 10350
= 10351 738
= 10350 1
+ 1 579
+ 287 10354
+ 5 603
+ 333 10356
= 10357 1
+ 1 734
+ 5 736
= 10360 8
refl 10359
law 10362
subst 10361 734 497 753 10363
spec 903 579 904
subst 10358 10359 10344 10364 10365
+ 519 6024
+ 287 10367
+ 542 6042
+ 333 10369
= 10370 742
= 10369 1
+ 1 913
+ 288 10373
+ 5 932
+ 334 10375
= 10376 1
+ 1 1048
+ 5 1050
= 10379 8
refl 10378
law 10381
subst 10380 1048 579 1065 10382
spec 1215 913 1216
subst 10377 10378 10354 10383 10384
+ 518 6024
+ 288 10386
+ 541 6042
+ 334 10388
= 10389 1054
= 10388 1
+ 1 1226
+ 291 10392
+ 5 1246
+ 290 10394
= 10395 1
+ 1 1362
+ 5 1364
= 10398 8
refl 10397
law 10400
subst 10399 1362 913 1394 10401
spec 1544 1226 1545
subst 10396 10397 10373 10402 10403
+ 290 6024
+ 291 10405
+ 336 6042
+ 290 10407
= 10408 1375
= 10407 1
+ 1 1650
+ 5 1652
= 10412 8
refl 10411
law 10414
subst 10413 1650 1226 1711 10415
spec 1381 522 1859
subst 10410 10411 10392 10416 10417
refl 10406
law 10419
subst 10409 10405 10392 10418 10420
spec 1867 6024 1873
subst 10391 10406 10393 10421 10422
subst 10391 10393 10373 10404 10423
refl 10387
law 10425
subst 10390 10386 10373 10424 10426
spec 1882 6024 1888
subst 10372 10387 10374 10427 10428
subst 10372 10374 10354 10385 10429
refl 10368
law 10431
subst 10371 10367 10354 10430 10432
spec 1897 6024 1903
subst 10353 10368 10355 10433 10434
subst 10353 10355 10344 10366 10435
refl 10349
law 10437
subst 10352 10348 10344 10436 10438
spec 8057 6024 8063
subst 10343 10349 10345 10439 10440
subst 10343 10345 10335 10347 10441
refl 10339
law 10443
subst 10342 10338 10335 10442 10444
spec 8072 6024 8073
subst 10334 10339 10336 10445 10446
subst 10334 10336 10326 10337 10447
refl 10330
law 10449
subst 10333 10329 10326 10448 10450
spec 8082 6024 8083
subst 10325 10330 10327 10451 10452
subst 10325 10327 10317 10328 10453
refl 10321
law 10455
subst 10324 10320 10317 10454 10456
spec 8092 6024 8093
subst 10316 10321 10318 10457 10458
subst 10316 10318 10308 10319 10459
refl 10312
law 10461
subst 10315 10311 10308 10460 10462
spec 8102 6024 8103
subst 10307 10312 10309 10463 10464
subst 10307 10309 10299 10310 10465
refl 10303
law 10467
subst 10306 10302 10299 10466 10468
spec 8112 6024 8113
subst 10298 10303 10300 10469 10470
subst 10298 10300 10290 10301 10471
refl 10294
law 10473
subst 10297 10293 10290 10472 10474
spec 8122 6024 8123
subst 10289 10294 10291 10475 10476
subst 10289 10291 10281 10292 10477
refl 10285
law 10479
subst 10288 10284 10281 10478 10480
spec 8132 6024 8133
subst 10280 10285 10282 10481 10482
subst 10280 10282 9700 10283 10483
+ 7101 9630
+ 7109 9681
= 10486 8130
= 9681 1
+ 6024 0
add0 6024
law 10490
+ 6024 9629
+ 6042 9680
= 10493 7084
= 9680 1
* 520 0
mul0 520
law 10497
= 9680 3444
refl 9629
law 10500
subst 10499 293 520 6017 10501
subst 10495 10496 0 10498 10502
refl 10492
law 10504
subst 10494 9629 0 10503 10505
+ 1 9680
= 9681 10507
= 9679 1
* 6024 51
* 6042 51
= 10511 1
* 522 51
+ 52 10513
* 559 51
+ 3864 10515
= 10516 1
+ 1 10513
+ 5 10515
= 10519 8
= 10515 1
* 276 51
* 521 51
+ 10522 10523
* 273 51
* 558 51
+ 10525 10526
= 10527 1
+ 276 10523
+ 273 10526
= 10530 740
= 10526 1
* 284 51
+ 10525 10533
* 326 51
* 330 51
+ 10535 10536
= 10537 1
+ 273 10533
+ 326 10536
= 10540 1373
= 10536 1
* 280 51
* 283 51
+ 10543 10544
* 328 51
* 329 51
+ 10546 10547
= 10548 1
+ 280 10544
+ 328 10547
= 10551 1672
spec 53 283 307
refl 10550
law 10554
subst 10552 10544 283 10553 10555
+ 1 10547
= 10548 10557
spec 53 280 307
refl 10545
law 10560
subst 10558 10543 280 10559 10561
subst 10549 10550 284 10556 10562
* 330 1
* 328 1
* 329 1
+ 10565 10566
= 10564 10567
* 3263 1
* 395 1
+ 10570 59
= 10569 10571
all 10572
spec 80 280 307
spec 10573 283 10574
spec 10568 51 10575
subst 10542 10545 284 10563 10576
refl 10539
law 10578
subst 10541 10533 284 10577 10579
+ 1 10536
= 10537 10581
spec 53 273 307
refl 10534
law 10584
subst 10582 10525 273 10583 10585
subst 10538 10539 521 10580 10586
* 558 1
* 326 1
+ 10589 10564
= 10588 10590
* 3278 1
* 393 1
+ 10593 59
= 10592 10594
all 10595
spec 80 273 307
spec 10596 284 10597
spec 10591 51 10598
subst 10532 10534 521 10587 10599
refl 10529
law 10601
subst 10531 10523 521 10600 10602
+ 1 10526
= 10527 10604
spec 53 276 307
refl 10524
law 10607
subst 10605 10522 276 10606 10608
subst 10528 10529 522 10603 10609
* 559 1
+ 5702 10588
= 10611 10612
* 3293 1
+ 10589 59
= 10614 10615
all 10616
spec 80 276 307
spec 10617 521 10618
spec 10613 51 10619
subst 10521 10524 522 10610 10620
refl 10518
law 10622
subst 10520 10513 522 10621 10623
+ 1 10515
= 10516 10625
refl 10514
law 10627
subst 10626 52 1 4129 10628
subst 10517 10518 6024 10624 10629
* 6042 1
+ 59 10611
= 10631 10632
spec 79 522 4137
spec 10633 51 10634
subst 10512 10514 6024 10630 10635
= 9679 52
refl 9628
law 10638
subst 10637 286 6024 9320 10639
subst 10509 10510 6024 10636 10640
refl 9630
law 10642
subst 10508 9628 6024 10641 10643
subst 10488 10492 10489 10506 10644
subst 10488 10489 6024 10491 10645
refl 10485
law 10647
subst 10487 9630 6024 10646 10648
+ 1 9681
= 9682 10650
= 9678 1
+ 8417 9626
+ 8426 9677
= 10654 8803
= 9677 1
+ 8817 8815
+ 8822 8820
= 10658 1
+ 472 8419
+ 478 10660
+ 547 633
= 10662 4615
spec 4170 472 4171
spec 10663 8419 10664
+ 8816 8815
+ 478 10666
+ 8821 8820
+ 547 10668
= 10669 654
= 10668 1
+ 472 8418
+ 480 10672
+ 548 633
+ 482 668
= 10674 10675
spec 4189 472 4190
spec 10676 8418 10677
+ 290 8815
+ 480 10679
+ 336 8820
+ 548 10681
= 10682 668
= 10681 1
+ 290 8814
+ 472 10685
+ 336 8819
+ 482 10687
= 10688 633
= 10687 1
+ 481 292
+ 549 337
= 10692 675
refl 10691
law 10694
subst 10693 292 518 6013 10695
spec 1798 291 1799
subst 10690 10691 8418 10696 10697
refl 10686
law 10699
subst 10689 10685 8418 10698 10700
spec 1852 8814 1853
subst 10684 10686 10672 10701 10702
refl 10680
law 10704
subst 10683 10679 10672 10703 10705
+ 8821 1
= 10707 1806
spec 4340 290 4341
spec 10708 8815 10709
subst 10671 10680 10673 10706 10710
subst 10671 10673 10660 10678 10711
refl 10667
law 10713
subst 10670 10666 10660 10712 10714
+ 8822 1
+ 547 10707
= 10716 10717
spec 4354 8816 4355
spec 10718 8815 10719
subst 10659 10667 10661 10715 10720
subst 10659 10661 8421 10665 10721
+ 8817 374
+ 8822 422
= 10724 10716
refl 10723
law 10726
subst 10725 374 8815 8984 10727
+ 1 422
= 9677 10729
refl 9626
law 10731
subst 10730 375 8817 8936 10732
subst 10656 10723 10657 10728 10733
subst 10656 10657 8421 10722 10734
refl 10653
law 10736
subst 10655 9626 8421 10735 10737
+ 1 9677
= 9678 10739
= 9676 1
+ 8999 8997
+ 9004 9002
= 10743 1
+ 8998 8997
+ 484 10745
+ 9003 9002
+ 551 10747
= 10748 696
= 10747 1
+ 485 8414
+ 487 10751
spec 4431 8414 4432
+ 287 8997
+ 487 10754
+ 333 9002
+ 554 10756
= 10757 717
= 10756 1
+ 287 8996
+ 485 10760
+ 333 9001
+ 552 10762
= 10763 703
spec 759 288 760
refl 10761
law 10766
subst 10764 10760 8414 10765 10767
spec 804 8996 805
subst 10759 10761 10751 10768 10769
refl 10755
law 10771
subst 10758 10754 10751 10770 10772
+ 9003 1
= 10774 785
spec 4284 287 4285
spec 10775 8997 10776
subst 10750 10755 10752 10773 10777
subst 10750 10752 8416 10753 10778
refl 10746
law 10780
subst 10749 10745 8416 10779 10781
+ 9004 1
+ 551 10774
= 10783 10784
spec 4312 8998 4313
spec 10785 8997 10786
subst 10744 10746 8417 10782 10787
+ 8999 371
+ 9004 413
= 10790 10783
refl 10789
law 10792
subst 10791 371 8997 9237 10793
+ 1 413
= 9676 10795
refl 9625
law 10797
subst 10796 372 8999 9164 10798
subst 10741 10789 10742 10794 10799
subst 10741 10742 8417 10788 10800
refl 9627
law 10802
subst 10740 9625 8417 10801 10803
subst 10652 10653 8422 10738 10804
subst 10652 8422 7101 8809 10805
subst 10651 9627 7101 10806 9685
subst 10277 10485 10278 10649 10807
subst 10277 10278 9700 10484 10808
refl 10274
law 10810
subst 10276 9631 9700 10809 10811
+ 1 9682
= 9690 10813
refl 9673
law 10815
subst 10814 320 3440 3848 10816
subst 9692 10274 9701 10812 10817
subst 9692 9701 514 10273 10818
subst 9691 9673 514 10819 10816
+ 489 497
+ 488 10821
+ 486 10822
+ 483 10823
+ 482 10824
+ 479 10825
+ 476 10826
+ 474 10827
+ 1926 10828
+ 556 9702
+ 555 10830
+ 553 10831
+ 490 10832
+ 550 10833
+ 486 10834
+ 545 10835
+ 544 10836
+ 1943 10837
= 10838 1
+ 1925 10828
+ 1 10840
+ 1942 10837
+ 5 10842
= 10843 8
= 10842 1
+ 1924 10828
+ 472 10846
+ 1941 10837
+ 482 10848
= 10849 633
= 10848 1
+ 476 509
+ 474 10852
+ 478 10853
+ 545 9727
+ 544 10855
+ 547 10856
= 10857 1
+ 478 10852
+ 474 10859
+ 547 10855
+ 544 10861
= 10862 640
spec 7135 509 7136
refl 10860
law 10865
subst 10863 10859 511 10864 10866
spec 7143 10852 7144
subst 10858 10860 512 10867 10868
+ 1923 10828
+ 478 10870
+ 1940 10837
+ 547 10872
= 10873 654
= 10872 1
+ 479 507
+ 476 10876
+ 474 10877
+ 480 10878
+ 486 9725
+ 545 10880
+ 544 10881
+ 548 10882
= 10883 1
+ 480 10877
+ 474 10885
+ 548 10881
+ 544 10887
= 10888 640
= 10887 1
+ 480 10876
+ 476 10891
+ 548 10880
+ 545 10893
= 10894 647
spec 7175 507 7176
refl 10892
law 10897
subst 10895 10891 509 10896 10898
spec 7183 10876 7184
subst 10890 10892 10852 10899 10900
refl 10886
law 10902
subst 10889 10885 10852 10901 10903
spec 7192 10877 7193
subst 10884 10886 10853 10904 10905
+ 1922 10828
+ 480 10907
+ 1939 10837
+ 548 10909
= 10910 668
= 10909 1
+ 479 506
+ 476 10913
+ 474 10914
+ 481 10915
+ 486 9724
+ 545 10917
+ 544 10918
+ 549 10919
= 10920 1
+ 481 10914
+ 474 10922
+ 549 10918
+ 544 10924
= 10925 640
= 10924 1
+ 481 10913
+ 476 10928
+ 549 10917
+ 545 10930
= 10931 647
spec 7224 506 7225
refl 10929
law 10934
subst 10932 10928 10876 10933 10935
spec 7232 10913 7233
subst 10927 10929 10877 10936 10937
refl 10923
law 10939
subst 10926 10922 10877 10938 10940
spec 7241 10914 7242
subst 10921 10923 10878 10941 10942
+ 1921 10828
+ 481 10944
+ 1938 10837
+ 549 10946
= 10947 675
= 10946 1
+ 483 503
+ 482 10950
+ 479 10951
+ 476 10952
+ 474 10953
+ 484 10954
+ 490 9721
+ 550 10956
+ 486 10957
+ 545 10958
+ 544 10959
+ 551 10960
= 10961 1
+ 484 10953
+ 474 10963
+ 551 10959
+ 544 10965
= 10966 640
= 10965 1
+ 484 10952
+ 476 10969
+ 551 10958
+ 545 10971
= 10972 647
= 10971 1
+ 484 10951
+ 479 10975
+ 551 10957
+ 486 10977
= 10978 661
= 10977 1
+ 484 10950
+ 482 10981
+ 551 10956
+ 550 10983
= 10984 682
spec 7289 503 7290
refl 10982
law 10987
subst 10985 10981 505 10986 10988
spec 7297 10950 7298
subst 10980 10982 506 10989 10990
refl 10976
law 10992
subst 10979 10975 506 10991 10993
spec 7306 10951 7307
subst 10974 10976 10913 10994 10995
refl 10970
law 10997
subst 10973 10969 10913 10996 10998
spec 7315 10952 7316
subst 10968 10970 10914 10999 11000
refl 10964
law 11002
subst 10967 10963 10914 11001 11003
spec 7324 10953 7325
subst 10962 10964 10915 11004 11005
+ 1920 10828
+ 484 11007
+ 1937 10837
+ 551 11009
= 11010 696
= 11009 1
+ 483 502
+ 482 11013
+ 479 11014
+ 476 11015
+ 474 11016
+ 485 11017
+ 490 9720
+ 550 11019
+ 486 11020
+ 545 11021
+ 544 11022
+ 552 11023
= 11024 1
+ 485 11016
+ 474 11026
+ 552 11022
+ 544 11028
= 11029 640
= 11028 1
+ 485 11015
+ 476 11032
+ 552 11021
+ 545 11034
= 11035 647
= 11034 1
+ 485 11014
+ 479 11038
+ 552 11020
+ 486 11040
= 11041 661
= 11040 1
+ 485 11013
+ 482 11044
+ 552 11019
+ 550 11046
= 11047 682
spec 7372 502 7373
refl 11045
law 11050
subst 11048 11044 10950 11049 11051
spec 7380 11013 7381
subst 11043 11045 10951 11052 11053
refl 11039
law 11055
subst 11042 11038 10951 11054 11056
spec 7389 11014 7390
subst 11037 11039 10952 11057 11058
refl 11033
law 11060
subst 11036 11032 10952 11059 11061
spec 7398 11015 7399
subst 11031 11033 10953 11062 11063
refl 11027
law 11065
subst 11030 11026 10953 11064 11066
spec 7407 11016 7408
subst 11025 11027 10954 11067 11068
+ 1919 10828
+ 485 11070
+ 1936 10837
+ 552 11072
= 11073 703
= 11072 1
+ 486 500
+ 483 11076
+ 482 11077
+ 479 11078
+ 476 11079
+ 474 11080
+ 487 11081
+ 553 9718
+ 490 11083
+ 550 11084
+ 486 11085
+ 545 11086
+ 544 11087
+ 554 11088
= 11089 1
+ 487 11080
+ 474 11091
+ 554 11087
+ 544 11093
= 11094 640
= 11093 1
+ 487 11079
+ 476 11097
+ 554 11086
+ 545 11099
= 11100 647
= 11099 1
+ 487 11078
+ 479 11103
+ 554 11085
+ 486 11105
= 11106 661
= 11105 1
+ 487 11077
+ 482 11109
+ 554 11084
+ 550 11111
= 11112 682
= 11111 1
+ 487 11076
+ 483 11115
+ 554 11083
+ 490 11117
= 11118 689
spec 7463 500 7464
refl 11116
law 11121
subst 11119 11115 502 11120 11122
spec 7471 11076 7472
subst 11114 11116 11013 11123 11124
refl 11110
law 11126
subst 11113 11109 11013 11125 11127
spec 7480 11077 7481
subst 11108 11110 11014 11128 11129
refl 11104
law 11131
subst 11107 11103 11014 11130 11132
spec 7489 11078 7490
subst 11102 11104 11015 11133 11134
refl 11098
law 11136
subst 11101 11097 11015 11135 11137
spec 7498 11079 7499
subst 11096 11098 11016 11138 11139
refl 11092
law 11141
subst 11095 11091 11016 11140 11142
spec 7507 11080 7508
subst 11090 11092 11017 11143 11144
+ 490 10828
+ 487 11146
+ 557 10837
+ 554 11148
= 11149 717
= 11148 1
+ 490 10827
+ 474 11152
+ 557 10836
+ 544 11154
= 11155 640
= 11154 1
+ 490 10826
+ 476 11158
+ 557 10835
+ 545 11160
= 11161 647
= 11160 1
+ 490 10825
+ 479 11164
+ 557 10834
+ 486 11166
= 11167 661
= 11166 1
+ 490 10824
+ 482 11170
+ 557 10833
+ 550 11172
= 11173 682
= 11172 1
+ 490 10823
+ 483 11176
+ 557 10832
+ 490 11178
= 11179 689
= 11178 1
+ 490 10822
+ 486 11182
+ 557 10831
+ 553 11184
= 11185 710
= 11184 1
+ 490 10821
+ 488 11188
+ 557 10830
+ 555 11190
= 11191 724
spec 7579 497 7580
refl 11189
law 11194
subst 11192 11188 499 11193 11195
spec 7587 10821 7588
subst 11187 11189 500 11196 11197
refl 11183
law 11199
subst 11186 11182 500 11198 11200
spec 7596 10822 7597
subst 11181 11183 11076 11201 11202
refl 11177
law 11204
subst 11180 11176 11076 11203 11205
spec 7605 10823 7606
subst 11175 11177 11077 11206 11207
refl 11171
law 11209
subst 11174 11170 11077 11208 11210
spec 7614 10824 7615
subst 11169 11171 11078 11211 11212
refl 11165
law 11214
subst 11168 11164 11078 11213 11215
spec 7623 10825 7624
subst 11163 11165 11079 11216 11217
refl 11159
law 11219
subst 11162 11158 11079 11218 11220
spec 7632 10826 7633
subst 11157 11159 11080 11221 11222
refl 11153
law 11224
subst 11156 11152 11080 11223 11225
spec 7641 10827 7642
subst 11151 11153 11081 11226 11227
refl 11147
law 11229
subst 11150 11146 11081 11228 11230
spec 4281 10828 4286
subst 11075 11147 11082 11231 11232
subst 11075 11082 11017 11145 11233
refl 11071
law 11235
subst 11074 11070 11017 11234 11236
spec 4295 10828 4300
subst 11012 11071 11018 11237 11238
subst 11012 11018 10954 11069 11239
refl 11008
law 11241
subst 11011 11007 10954 11240 11242
spec 4309 10828 4314
subst 10949 11008 10955 11243 11244
subst 10949 10955 10915 11006 11245
refl 10945
law 11247
subst 10948 10944 10915 11246 11248
spec 4323 10828 4328
subst 10912 10945 10916 11249 11250
subst 10912 10916 10878 10943 11251
refl 10908
law 11253
subst 10911 10907 10878 11252 11254
spec 4337 10828 4342
subst 10875 10908 10879 11255 11256
subst 10875 10879 10853 10906 11257
refl 10871
law 11259
subst 10874 10870 10853 11258 11260
spec 4351 10828 4356
subst 10851 10871 10854 11261 11262
subst 10851 10854 512 10869 11263
refl 10847
law 11265
subst 10850 10846 512 11264 11266
spec 4365 10828 4370
subst 10845 10847 513 11267 11268
refl 10841
law 11270
subst 10844 10840 513 11269 11271
+ 5 4363
= 3431 11273
spec 22 1925 7087
spec 11274 10828 11275
subst 10839 10841 514 11272 11276
+ 1926 9638
+ 1943 9670
= 11279 3431
= 9670 1
+ 1918 520
+ 1935 543
= 11283 1
+ 1917 520
+ 474 11285
+ 1934 543
+ 544 11287
= 11288 640
= 11287 1
+ 1916 520
+ 476 11291
+ 1933 543
+ 545 11293
= 11294 647
= 11293 1
+ 1915 520
+ 479 11297
+ 1932 543
+ 486 11299
= 11300 661
= 11299 1
+ 1914 520
+ 482 11303
+ 1931 543
+ 550 11305
= 11306 682
= 11305 1
+ 1913 520
+ 483 11309
+ 1930 543
+ 490 11311
= 11312 689
= 11311 1
+ 1912 520
+ 486 11315
+ 1929 543
+ 553 11317
= 11318 710
= 11317 1
+ 1911 520
+ 488 11321
+ 1928 543
+ 555 11323
= 11324 724
= 11323 1
+ 522 520
+ 489 11327
+ 559 543
+ 556 11329
= 11330 731
= 11329 1
+ 521 520
+ 276 11333
+ 558 543
+ 273 11335
= 11336 740
= 11335 1
+ 284 520
+ 273 11339
+ 330 543
+ 326 11341
= 11342 1373
= 11341 1
+ 280 6916
+ 328 6918
= 11346 1672
refl 11345
law 11348
subst 11347 6916 6539 6955 11349
spec 3262 520 3268
subst 11344 11345 6668 11350 11351
subst 11344 6668 6291 6707 11352
refl 11340
law 11354
subst 11343 11339 6291 11353 11355
spec 3277 520 3283
subst 11338 11340 6419 11356 11357
subst 11338 6419 496 6443 11358
refl 11334
law 11360
subst 11337 11333 496 11359 11361
spec 3292 520 3298
subst 11332 11334 497 11362 11363
refl 11328
law 11365
subst 11331 11327 497 11364 11366
spec 3307 520 3313
subst 11326 11328 10821 11367 11368
refl 11322
law 11370
subst 11325 11321 10821 11369 11371
spec 3322 520 3328
subst 11320 11322 10822 11372 11373
refl 11316
law 11375
subst 11319 11315 10822 11374 11376
spec 3337 520 3343
subst 11314 11316 10823 11377 11378
refl 11310
law 11380
subst 11313 11309 10823 11379 11381
spec 3352 520 3358
subst 11308 11310 10824 11382 11383
refl 11304
law 11385
subst 11307 11303 10824 11384 11386
spec 3367 520 3373
subst 11302 11304 10825 11387 11388
refl 11298
law 11390
subst 11301 11297 10825 11389 11391
spec 3382 520 3388
subst 11296 11298 10826 11392 11393
refl 11292
law 11395
subst 11295 11291 10826 11394 11396
spec 3397 520 3403
subst 11290 11292 10827 11397 11398
refl 11286
law 11400
subst 11289 11285 10827 11399 11401
spec 3412 520 3418
subst 11284 11286 10828 11402 11403
+ 1918 9637
+ 1935 9669
= 11406 3410
= 9669 1
+ 520 0
add0 520
law 11410
+ 520 9636
+ 543 9668
= 11413 1895
= 9668 1
* 6024 0
mul0 6024
law 11417
= 9668 3444
refl 9636
law 11420
subst 11419 286 6024 9320 11421
subst 11415 11416 0 11418 11422
refl 11412
law 11424
subst 11414 9636 0 11423 11425
+ 1 9668
= 9669 11427
= 9667 1
* 520 51
* 543 51
= 11431 1
* 287 51
* 519 51
+ 11433 11434
* 333 51
* 542 51
+ 11436 11437
= 11438 1
+ 287 11434
+ 333 11437
= 11441 742
= 11437 1
* 288 51
* 518 51
+ 11444 11445
* 334 51
* 541 51
+ 11447 11448
= 11449 1
+ 288 11445
+ 334 11448
= 11452 1054
= 11448 1
* 291 51
* 290 51
+ 11455 11456
* 336 51
+ 11456 11458
= 11459 1
+ 291 11456
+ 290 11458
= 11462 1375
spec 53 290 307
refl 11461
law 11465
subst 11463 11456 290 11464 11466
+ 1 11458
= 11459 11468
spec 53 291 307
refl 11457
law 11471
subst 11469 11455 291 11470 11472
subst 11460 11461 518 11467 11473
* 541 1
* 290 1
* 336 1
+ 11476 11477
= 11475 11478
* 1868 1
+ 11477 59
= 11480 11481
all 11482
spec 80 291 307
spec 11483 290 11484
spec 11479 51 11485
subst 11454 11457 518 11474 11486
refl 11451
law 11488
subst 11453 11445 518 11487 11489
+ 1 11448
= 11449 11491
spec 53 288 307
refl 11446
law 11494
subst 11492 11444 288 11493 11495
subst 11450 11451 519 11490 11496
* 542 1
* 334 1
+ 11499 11475
= 11498 11500
* 1883 1
* 1057 1
+ 11503 59
= 11502 11504
all 11505
spec 80 288 307
spec 11506 518 11507
spec 11501 51 11508
subst 11443 11446 519 11497 11509
refl 11440
law 11511
subst 11442 11434 519 11510 11512
+ 1 11437
= 11438 11514
spec 53 287 307
refl 11435
law 11517
subst 11515 11433 287 11516 11518
subst 11439 11440 520 11513 11519
* 543 1
* 333 1
+ 11522 11498
= 11521 11523
* 1898 1
* 745 1
+ 11526 59
= 11525 11527
all 11528
spec 80 287 307
spec 11529 519 11530
spec 11524 51 11531
subst 11432 11435 520 11520 11532
= 9667 52
refl 9635
law 11535
subst 11534 293 520 6017 11536
subst 11429 11430 520 11533 11537
refl 9637
law 11539
subst 11428 9635 520 11538 11540
subst 11408 11412 11409 11426 11541
subst 11408 11409 520 11411 11542
refl 11405
law 11544
subst 11407 9637 520 11543 11545
+ 1 9669
= 9670 11547
= 9666 1
+ 4691 9633
+ 4701 9665
= 11551 5114
= 9665 1
+ 5128 5126
+ 5133 5131
= 11555 1
+ 5127 5126
+ 474 11557
+ 5132 5131
+ 544 11559
= 11560 640
= 11559 1
+ 479 284
+ 476 11563
+ 482 11564
+ 486 330
+ 545 11566
+ 550 11567
= 11568 1
+ 482 11563
+ 476 11570
+ 550 11566
+ 545 11572
= 11573 647
+ 550 661
= 11575 3748
spec 2123 479 2124
spec 11576 284 11577
refl 11571
law 11579
subst 11574 11570 4693 11578 11580
spec 3510 11563 3511
subst 11569 11571 4694 11581 11582
+ 280 5126
+ 482 11584
+ 328 5131
+ 550 11586
= 11587 682
= 11586 1
+ 280 5125
+ 476 11590
+ 328 5130
+ 545 11592
= 11593 647
spec 6788 283 6789
refl 11591
law 11596
subst 11594 11590 11563 11595 11597
spec 6802 5125 6803
subst 11589 11591 11564 11598 11599
refl 11585
law 11601
subst 11588 11584 11564 11600 11602
+ 5132 1
= 11604 6768
spec 3371 280 3372
spec 11605 5126 11606
subst 11562 11585 11565 11603 11607
subst 11562 11565 4694 11583 11608
refl 11558
law 11610
subst 11561 11557 4694 11609 11611
+ 5133 1
+ 544 11604
= 11613 11614
spec 3416 5127 3417
spec 11615 5126 11616
subst 11556 11558 4695 11612 11617
+ 5128 359
+ 5133 456
= 11620 11613
refl 11619
law 11622
subst 11621 359 5126 5514 11623
+ 1 456
= 9665 11625
refl 9633
law 11627
subst 11626 364 5128 5367 11628
subst 11553 11619 11554 11624 11629
subst 11553 11554 4695 11618 11630
refl 11550
law 11632
subst 11552 9633 4695 11631 11633
+ 1 9665
= 9666 11635
= 9664 1
+ 5529 5527
+ 5534 5532
= 11639 1
+ 5528 5527
+ 483 11641
+ 5533 5532
+ 490 11643
= 11644 689
= 11643 1
+ 486 4688
+ 488 11647
+ 555 710
+ 553 724
= 11649 11650
spec 2446 486 2447
spec 11651 4688 11652
+ 276 5527
+ 488 11654
+ 273 5532
+ 555 11656
= 11657 724
= 11656 1
+ 276 5526
+ 486 11660
+ 273 5531
+ 553 11662
= 11663 710
spec 6198 273 6199
refl 11661
law 11666
subst 11664 11660 4688 11665 11667
spec 6221 5526 6222
subst 11659 11661 11647 11668 11669
refl 11655
law 11671
subst 11658 11654 11647 11670 11672
+ 5533 1
= 11674 6206
spec 3326 276 3327
spec 11675 5527 11676
subst 11646 11655 11648 11673 11677
subst 11646 11648 4690 11653 11678
refl 11642
law 11680
subst 11645 11641 4690 11679 11681
+ 5534 1
+ 490 11674
= 11683 11684
spec 3356 5528 3357
spec 11685 5527 11686
subst 11640 11642 4691 11682 11687
+ 5529 348
+ 5534 453
= 11690 11683
refl 11689
law 11692
subst 11691 348 5527 5986 11693
+ 1 453
= 9664 11695
refl 9632
law 11697
subst 11696 353 5529 5812 11698
subst 11637 11689 11638 11694 11699
subst 11637 11638 4691 11688 11700
refl 9634
law 11702
subst 11636 9632 4691 11701 11703
subst 11549 11550 4696 11634 11704
subst 11549 4696 1918 5120 11705
refl 9638
law 11707
subst 11548 9634 1918 11706 11708
subst 11281 11405 11282 11546 11709
subst 11281 11282 10828 11404 11710
refl 11278
law 11712
subst 11280 9638 10828 11711 11713
+ 1 9670
= 9671 11715
refl 9640
law 11717
subst 11716 317 1926 4671 11718
subst 9672 11278 10829 11714 11719
subst 9672 10829 514 11277 11720
subst 9672 514 9673 10820 11721
subst 9672 9673 9641 9689 11722
mp 9642 9663 11723
intro 11724
+ 52 9680
+ 9678 11726
+ 9667 3444
+ 9666 11728
= 11727 11729
= 1 386
subst 11731 286 293 307 9318
+ 3697 422
+ 9676 11733
+ 9667 9680
+ 11734 11735
+ 457 3707
+ 9664 11737
+ 11738 11735
= 11736 11739
+ 5342 413
+ 457 422
+ 11741 11742
+ 11743 11735
+ 454 5351
+ 11745 11742
+ 11746 11735
= 11744 11747
+ 353 371
+ 364 374
+ 11749 11750
+ 9635 9629
+ 11751 11752
refl 11753
law 11754
subst 11748 352 347 9356 11755
subst 11740 363 358 9346 11756
subst 11730 293 286 11732 11757
mp 9639 11725 11758
mp 321 9624 11759
intro 11760
mp 9623 307 11761
intro 11762
gen 11763
mp 296 307 11764
intro 11765
dne 11766
mp 324 9618 11767
intro 11768
mp 305 9600 11769
intro 11770
intro 11771
intro 11772
intro 11773
intro 11774
gen 11775
gen 11776
gen 11777
gen 11778
gen 11779
gen 11780
gen 11781
gen 11782
gen 11783
gen 11784
gen 11785
gen 11786
intro 11787
* 122 107
+ 11789 355
s 11790
+ 11791 1
* 274 107
+ 11793 128
= 11792 11794
imp 11795 89
all 11796
imp 11797 89
= 152 107
imp 11799 89
all 11800
* 274 122
+ 11802 423
s 11803
+ 11804 1
* 271 122
+ 11806 11793
= 11805 11807
imp 11808 89
all 11809
imp 11810 89
+ 8 59
+ 11791 11812
= 11813 11794
spec 11809 11812 307
* 1 107
+ 11802 11816
s 11817
+ 18 69
+ 11818 11819
* 1 122
+ 11821 11793
= 11820 11822
s 122
+ 11824 5
+ 9456 17
= 1 11826
refl 11825
law 11828
subst 11827 11825 274 307 11829
subst 9584 274 11825 11830 9591
* 11826 107
+ 3640 11832
s 11833
+ 11834 11819
* 11826 1
+ 11836 11793
= 11835 11837
= 1 122
+ 222 5
= 1 11840
refl 152
law 11842
subst 11841 152 107 307 11843
refl 107
law 11845
subst 11839 107 152 11844 11846
* 274 11840
+ 11848 11832
s 11849
+ 11850 11819
= 11851 1
* 5 17
+ 228 122
+ 228 11854
+ 17 11855
+ 11853 11856
+ 5 11857
+ 11821 11858
+ 64 11859
+ 1 11860
+ 51 11861
* 11825 152
+ 11863 128
* 11826 11840
+ 11865 11793
= 1 11866
= 11866 1
+ 17 11854
+ 11853 11869
+ 5 11870
+ 11821 11871
+ 64 11872
+ 1 11873
+ 51 11874
+ 11875 228
* 107 274
+ 11877 274
+ 107 11878
+ 233 11879
+ 17 11880
+ 5211 11881
+ 11853 11882
+ 5 11883
+ 51 11884
+ 11885 11877
= 11886 1
+ 11874 228
+ 51 11888
+ 11884 11877
+ 51 11890
+ 51 1
= 11891 11892
= 11890 1
+ 11873 228
+ 1 11895
+ 11883 11877
+ 5 11897
= 11898 8
= 11897 1
+ 11872 228
+ 64 11901
+ 11882 11877
+ 11853 11903
+ 11853 1
= 11904 11905
= 11903 1
+ 11871 228
+ 11821 11908
+ 11881 11877
+ 5211 11910
+ 5211 1
= 11911 11912
= 11910 1
+ 11870 228
+ 5 11915
+ 11880 11877
+ 17 11917
= 11918 25
= 11917 1
+ 11869 228
+ 11853 11921
+ 11879 11877
+ 233 11923
+ 233 1
= 11924 11925
= 11923 1
+ 11854 228
+ 17 11928
+ 11878 11877
+ 107 11930
= 11931 108
= 11930 1
+ 122 228
+ 228 11934
+ 274 11877
+ 11877 11936
+ 11877 1
= 11937 11938
spec 3723 228 3724
refl 11935
law 11941
subst 11939 11934 11854 11940 11942
+ 11878 1
+ 11877 3721
= 11944 11945
* 122 271
+ 11947 5
+ 11948 1
+ 11947 8
= 11949 11950
all 11951
spec 23 228 307
spec 11952 122 11953
spec 11946 228 11954
subst 11933 11935 11855 11943 11955
refl 11929
law 11957
subst 11932 11928 11855 11956 11958
+ 11879 1
+ 107 11944
= 11960 11961
+ 122 8
= 299 11963
all 11964
spec 23 17 307
spec 11965 11854 11966
spec 11962 228 11967
subst 11927 11929 11856 11959 11968
refl 11922
law 11970
subst 11926 11921 11856 11969 11971
+ 11880 1
+ 233 11960
= 11973 11974
* 107 122
+ 11976 5
+ 11977 1
+ 11976 8
= 11978 11979
all 11980
spec 23 11853 307
spec 11981 11869 11982
spec 11975 228 11983
subst 11920 11922 11857 11972 11984
refl 11916
law 11986
subst 11919 11915 11857 11985 11987
+ 11881 1
+ 17 11973
= 11989 11990
+ 107 8
= 142 11992
all 11993
spec 23 5 307
spec 11994 11870 11995
spec 11991 228 11996
subst 11914 11916 11858 11988 11997
refl 11909
law 11999
subst 11913 11908 11858 11998 12000
+ 11882 1
+ 5211 11989
= 12002 12003
+ 5212 5
+ 12005 1
+ 5212 8
= 12006 12007
all 12008
spec 23 11821 307
spec 12009 11871 12010
spec 12004 228 12011
subst 11907 11909 11859 12001 12012
refl 11902
law 12014
subst 11906 11901 11859 12013 12015
+ 11883 1
+ 11853 12002
= 12017 12018
+ 233 5
+ 12020 1
+ 233 8
= 12021 12022
all 12023
spec 23 64 307
spec 12024 11872 12025
spec 12019 228 12026
subst 11900 11902 11860 12016 12027
refl 11896
law 12029
subst 11899 11895 11860 12028 12030
+ 11884 1
+ 5 12017
= 12032 12033
spec 22 11873 7087
spec 12034 228 12035
subst 11894 11896 11861 12031 12036
refl 11889
law 12038
subst 11893 11888 11861 12037 12039
+ 11885 1
+ 51 12032
= 12041 12042
+ 51 5
+ 12044 1
+ 51 8
= 12045 12046
all 12047
spec 23 51 307
spec 12048 11874 12049
spec 12043 228 12050
subst 11887 11889 11862 12040 12051
+ 11875 128
+ 11885 11793
= 12054 12041
* 1 274
= 3640 12056
spec 66 122 307
spec 12057 17 12058
refl 12053
law 12060
subst 12055 128 228 12059 12061
+ 1 11793
= 11866 12063
= 11865 1
+ 51 3613
+ 51 42
* 12066 12067
+ 51 3616
+ 5 107
+ 51 12070
* 12069 12071
= 12072 1
+ 11853 11854
+ 5 12074
+ 11821 12075
+ 64 12076
+ 12067 12077
+ 233 11878
+ 17 12079
+ 5211 12080
+ 11853 12081
+ 12071 12082
= 12083 1
+ 42 12077
+ 51 12085
+ 12070 12082
+ 51 12087
= 12088 11892
= 12087 1
+ 17 12077
+ 1 12091
+ 107 12082
+ 5 12093
= 12094 8
= 12093 1
+ 17 12076
+ 64 12097
+ 107 12081
+ 11853 12099
= 12100 11905
= 12099 1
+ 17 12075
+ 11821 12103
+ 107 12080
+ 5211 12105
= 12106 11912
= 12105 1
+ 17 12074
+ 5 12109
+ 107 12079
+ 17 12111
= 12112 25
+ 107 11925
+ 233 108
= 12114 12115
+ 5 123
= 11963 12117
all 12118
spec 34 17 307
spec 12119 11853 12120
spec 12116 11854 12121
refl 12110
law 12123
subst 12113 12109 11870 12122 12124
+ 107 25
+ 17 108
= 12126 12127
spec 12119 5 12120
spec 12128 12074 12129
subst 12108 12110 11871 12125 12130
refl 12104
law 12132
subst 12107 12103 11871 12131 12133
+ 107 11912
+ 5211 108
= 12135 12136
spec 12119 11821 12120
spec 12137 12075 12138
subst 12102 12104 11872 12134 12139
refl 12098
law 12141
subst 12101 12097 11872 12140 12142
+ 107 11905
+ 11853 108
= 12144 12145
spec 12119 64 12120
spec 12146 12076 12147
subst 12096 12098 11873 12143 12148
refl 12092
law 12150
subst 12095 12091 11873 12149 12151
+ 12070 1
+ 5 108
= 12153 12154
spec 22 17 7087
spec 12155 12077 12156
subst 12090 12092 11874 12152 12157
refl 12086
law 12159
subst 12089 12085 11874 12158 12160
+ 12071 1
+ 51 12153
= 12162 12163
spec 12048 42 12049
spec 12164 12077 12165
subst 12084 12086 11875 12161 12166
* 51 12067
* 3613 12067
+ 12168 12169
* 51 12071
* 3616 12071
+ 12171 12172
= 12173 1
+ 12067 12169
+ 12071 12172
= 12176 12162
= 12172 1
+ 5 11853
+ 64 12179
+ 11821 11854
+ 12180 12181
+ 17 233
+ 11853 12183
+ 5211 11878
+ 12184 12185
= 12186 1
+ 12179 12181
+ 64 12188
+ 12183 12185
+ 11853 12190
= 12191 11905
= 12190 1
+ 11821 12074
+ 5 12194
+ 17 11912
+ 5211 25
= 12196 12197
= 11992 12154
all 12199
spec 34 5 307
spec 12200 11821 12201
spec 12198 12074 12202
+ 11853 12181
+ 5 12204
+ 233 12185
+ 17 12206
= 12207 25
+ 233 11912
+ 5211 11925
= 12209 12210
+ 11976 1
+ 5 12212
= 11979 12213
all 12214
spec 34 11853 307
spec 12215 11821 12216
spec 12211 11854 12217
refl 12205
law 12219
subst 12208 12204 12194 12218 12220
+ 12183 1
+ 17 11925
= 12222 12223
spec 11994 11853 11995
spec 12224 12181 12225
subst 12193 12205 12195 12221 12226
subst 12193 12195 12076 12203 12227
refl 12189
law 12229
subst 12192 12188 12076 12228 12230
+ 12184 1
+ 11853 12222
= 12232 12233
spec 12024 12179 12025
spec 12234 12181 12235
subst 12187 12189 12077 12231 12236
* 5 12067
* 122 12067
+ 12238 12239
* 17 12071
* 274 12071
+ 12241 12242
= 12243 1
+ 12180 12239
+ 12184 12242
= 12246 12232
= 12242 1
+ 11821 228
+ 122 12249
+ 5211 11877
+ 274 12251
= 12252 1
+ 11821 11934
+ 5211 11936
= 12255 11912
refl 12254
law 12257
subst 12256 11934 11854 11940 12258
+ 274 11912
+ 5211 3721
= 12260 12261
+ 271 8
+ 271 1
+ 5 12264
= 12263 12265
all 12266
spec 34 122 307
spec 12267 11821 12268
spec 12262 228 12269
subst 12253 12254 12181 12259 12270
* 122 51
* 122 42
+ 12272 12273
* 274 51
* 274 12070
+ 12275 12276
= 12277 1
+ 122 12273
+ 274 12276
= 12280 3721
= 12276 1
+ 3764 128
+ 361 11793
= 12284 1
+ 11821 128
+ 5211 11793
= 12287 11912
refl 12286
law 12289
subst 12288 128 228 12059 12290
= 12284 12063
spec 12057 1 12058
refl 12283
law 12294
subst 12292 3764 11821 12293 12295
subst 12285 12286 12249 12291 12296
spec 3647 1 3648
spec 3769 17 12298
subst 12282 12283 12249 12297 12299
refl 12279
law 12301
subst 12281 12273 12249 12300 12302
+ 1 12276
= 12277 12304
spec 53 122 307
refl 12274
law 12307
subst 12305 12272 122 12306 12308
subst 12278 12279 12250 12303 12309
* 274 11892
+ 12275 3640
= 12311 12312
spec 3647 51 3648
spec 12313 42 12314
subst 12248 12274 12250 12310 12315
subst 12248 12250 12181 12271 12316
refl 12245
law 12318
subst 12247 12239 12181 12317 12319
+ 1 12242
= 12243 12321
= 12241 1
+ 64 11853
+ 5 12324
+ 17 11905
+ 11853 25
= 12326 12327
spec 12200 64 12201
spec 12328 11853 12329
* 5 42
+ 3864 12331
* 17 51
* 17 12070
+ 12333 12334
= 12335 1
+ 5 12331
+ 17 12334
= 12338 25
= 12334 1
+ 59 11853
+ 69 233
+ 1 233
= 12342 12343
* 1 17
= 70 12345
spec 66 5 307
spec 12346 1 12347
refl 12341
law 12349
subst 12344 59 64 12348 12350
spec 3663 1 3664
spec 72 17 12352
subst 12340 12341 12324 12351 12353
refl 12337
law 12355
subst 12339 12331 12324 12354 12356
+ 1 12334
= 12335 12358
spec 53 5 307
refl 12332
law 12361
subst 12359 3864 5 12360 12362
subst 12336 12337 12325 12357 12363
* 17 11892
+ 12333 70
= 12365 12366
spec 3663 51 3664
spec 12367 42 12368
subst 12323 12332 12325 12364 12369
subst 12323 12325 12180 12330 12370
refl 12240
law 12372
subst 12322 12238 12180 12371 12373
subst 12244 12245 12182 12320 12374
spec 3673 12067 3679
subst 12178 12240 12182 12375 12376
subst 12178 12182 12077 12237 12377
refl 12175
law 12379
subst 12177 12169 12077 12378 12380
+ 1 12172
= 12173 12382
= 12171 1
* 51 51
* 51 42
+ 12385 12386
* 51 12070
+ 12385 12388
= 12389 1
+ 51 12386
+ 51 12388
= 12392 11892
= 12388 1
* 51 17
+ 55 12395
* 51 5
* 51 107
+ 12397 12398
= 12399 1
+ 1 12395
+ 5 12398
= 12402 8
spec 56 17 307
refl 12401
law 12405
subst 12403 12395 17 12404 12406
+ 1 12398
= 12399 12408
spec 56 1 307
refl 12396
law 12411
subst 12409 55 1 12410 12412
subst 12400 12401 42 12407 12413
* 51 8
+ 12397 55
= 12415 12416
all 12417
spec 74 51 307
spec 12418 1 12419
spec 12417 17 12420
subst 12394 12396 42 12414 12421
refl 12391
law 12423
subst 12393 12386 42 12422 12424
+ 1 12388
= 12389 12426
spec 56 51 307
refl 12387
law 12429
subst 12427 12385 51 12428 12430
subst 12390 12391 12067 12425 12431
* 51 11892
+ 12385 55
= 12433 12434
spec 12418 51 12419
spec 12435 42 12436
subst 12384 12387 12067 12432 12437
refl 12170
law 12439
subst 12383 12168 12067 12438 12440
subst 12174 12175 12078 12381 12441
* 12069 1
+ 55 3671
= 12443 12444
* 12044 1
+ 55 59
= 12446 12447
all 12448
spec 80 51 307
spec 12449 3613 12450
spec 12445 12067 12451
subst 12073 12170 12078 12442 12452
subst 12073 12078 11875 12167 12453
* 12066 152
* 12069 11840
= 12456 12443
= 11840 1
+ 51 17
+ 12459 1
+ 51 107
+ 12461 5
= 12462 1
+ 51 25
+ 51 141
= 12465 11892
+ 1 107
= 108 12467
spec 15 17 307
spec 12468 1 12469
refl 12464
law 12471
subst 12466 25 42 12470 12472
+ 12461 1
+ 51 108
= 12474 12475
spec 12048 17 12049
spec 12476 1 12477
subst 12463 12464 12067 12473 12478
= 11840 13
= 222 1
+ 17 51
spec 12468 51 12469
+ 107 51
= 1 12484
= 12484 1
+ 17 0
s 12487
+ 107 0
s 12489
= 12490 168
add0 17
law 12492
refl 12488
law 12494
subst 12491 12487 17 12493 12495
addS 17 0
law 12497
subst 12486 12488 151 12496 12498
refl 12482
law 12500
subst 12485 12482 151 12499 12501
subst 12481 12482 12459 12483 12502
subst 12480 151 12459 12503 11843
subst 12458 12460 12067 12479 12504
refl 12455
law 12506
subst 12457 152 12067 12505 12507
* 1 11840
= 11865 12509
= 11826 1
+ 51 122
+ 12512 5
+ 51 274
+ 12514 17
= 12515 1
+ 51 298
+ 51 434
= 12518 11892
refl 12517
law 12520
subst 12519 298 3613 3725 12521
+ 12514 1
+ 51 3721
= 12523 12524
spec 12048 122 12049
spec 12525 5 12526
subst 12516 12517 12066 12522 12527
= 11826 42
= 9456 1
+ 122 51
spec 3723 51 3724
+ 274 51
= 1 12533
= 12533 1
+ 122 0
s 12536
+ 274 0
s 12538
= 12539 168
add0 122
law 12541
refl 12537
law 12543
subst 12540 12536 122 12542 12544
addS 122 0
law 12546
subst 12535 12537 11824 12545 12547
refl 12531
law 12549
subst 12534 12531 11824 12548 12550
subst 12530 12531 12512 12532 12551
subst 12529 11824 12512 12552 11829
subst 12511 12513 12066 12528 12553
refl 11863
law 12555
subst 12510 11825 12066 12554 12556
subst 12065 12455 12068 12508 12557
subst 12065 12068 11875 12454 12558
refl 11864
law 12560
subst 12064 11863 11875 12559 12561
subst 11868 12053 11876 12062 12562
subst 11868 11876 11862 12052 12563
subst 11867 11864 11862 12564 12561
+ 11821 11857
+ 51 12566
+ 64 5
+ 1 12568
+ 12567 12569
+ 11877 11878
+ 107 12571
+ 233 12572
+ 5211 12573
+ 51 12574
+ 11853 17
+ 5 12576
+ 12575 12577
= 12578 1
+ 12566 12569
+ 51 12580
+ 12574 12577
+ 51 12582
= 12583 11892
= 12582 1
+ 64 11858
+ 1 12586
+ 11821 12587
+ 17 12573
+ 11853 12589
+ 5 12590
+ 5211 12591
= 12592 1
+ 11821 12586
+ 1 12594
+ 5211 12590
+ 5 12596
= 12597 8
+ 5211 11905
+ 11853 11912
= 12599 12600
+ 5 5309
= 12007 12602
all 12603
spec 34 11821 307
spec 12604 64 12605
spec 12601 11858 12606
refl 12595
law 12608
subst 12598 12594 11860 12607 12609
+ 5211 8
+ 5 11912
= 12611 12612
spec 12604 1 12605
spec 12613 12586 12614
subst 12593 12595 11861 12610 12615
+ 11857 12569
+ 11821 12617
+ 12573 12577
+ 5211 12619
= 12620 11912
= 12619 1
+ 5 11856
+ 64 12623
+ 1 12624
+ 11853 12625
+ 17 12572
+ 11853 12627
+ 5 12628
+ 233 12629
= 12630 1
+ 11853 12624
+ 1 12632
+ 233 12628
+ 5 12634
= 12635 8
= 12634 1
+ 11853 12623
+ 64 12638
+ 233 12627
+ 11853 12640
= 12641 11905
+ 233 25
= 12643 12223
spec 12215 5 12216
spec 12644 11856 12645
refl 12639
law 12647
subst 12642 12638 11858 12646 12648
+ 233 11905
+ 11853 11925
= 12650 12651
spec 12215 64 12216
spec 12652 12623 12653
subst 12637 12639 12586 12649 12654
refl 12633
law 12656
subst 12636 12632 12586 12655 12657
+ 5 11925
= 12022 12659
spec 12215 1 12216
spec 12660 12624 12661
subst 12631 12633 12587 12658 12662
+ 11856 12569
+ 11853 12664
+ 12572 12577
+ 233 12666
= 12667 11925
= 12666 1
+ 5 11855
+ 64 12670
+ 1 12671
+ 17 12672
+ 17 12571
+ 11853 12674
+ 5 12675
+ 107 12676
= 12677 1
+ 17 12671
+ 1 12679
+ 107 12675
+ 5 12681
= 12682 8
= 12681 1
+ 17 12670
+ 64 12685
+ 107 12674
+ 11853 12687
= 12688 11905
spec 12128 11855 12129
refl 12686
law 12691
subst 12689 12685 12623 12690 12692
spec 12146 12670 12147
subst 12684 12686 12624 12693 12694
refl 12680
law 12696
subst 12683 12679 12624 12695 12697
spec 12119 1 12120
spec 12199 12671 12699
subst 12678 12680 12625 12698 12700
+ 11855 12569
+ 17 12702
+ 12571 12577
+ 107 12704
= 12705 108
= 12704 1
+ 5 11854
+ 64 12708
+ 1 12709
+ 228 12710
+ 17 11878
+ 11853 12712
+ 5 12713
+ 11877 12714
= 12715 1
+ 228 12709
+ 1 12717
+ 11877 12713
+ 5 12719
= 12720 8
= 12719 1
+ 228 12708
+ 64 12723
+ 11877 12712
+ 11853 12725
= 12726 11905
+ 11877 25
+ 17 11938
= 12728 12729
+ 11947 1
+ 5 12731
= 11950 12732
all 12733
spec 34 228 307
spec 12734 5 12735
spec 12730 11854 12736
refl 12724
law 12738
subst 12727 12723 12670 12737 12739
+ 11877 11905
+ 11853 11938
= 12741 12742
spec 12734 64 12735
spec 12743 12708 12744
subst 12722 12724 12671 12740 12745
refl 12718
law 12747
subst 12721 12717 12671 12746 12748
+ 11877 8
+ 5 11938
= 12750 12751
spec 12734 1 12735
spec 12752 12709 12753
subst 12716 12718 12672 12749 12754
+ 11854 12569
+ 228 12756
+ 11878 12577
+ 11877 12758
= 12759 11938
= 12758 1
+ 64 3613
+ 1 12762
+ 228 12763
+ 11853 3616
+ 5 12765
+ 11877 12766
= 12767 1
+ 228 12762
+ 1 12769
+ 11877 12765
+ 5 12771
= 12772 8
= 12771 1
+ 228 3613
+ 64 12775
+ 11877 3616
+ 11853 12777
= 12778 11905
spec 12730 122 12736
refl 12776
law 12781
subst 12779 12775 12708 12780 12782
spec 12743 3613 12744
subst 12774 12776 12709 12783 12784
refl 12770
law 12786
subst 12773 12769 12709 12785 12787
spec 12752 12762 12753
subst 12768 12770 12710 12788 12789
+ 122 12569
+ 228 12791
+ 274 12577
+ 11877 12793
= 12794 11938
= 12793 1
+ 122 12568
+ 1 12797
+ 274 12576
+ 5 12799
= 12800 8
= 12799 1
+ 64 298
+ 11853 434
= 12804 11905
refl 12803
law 12806
subst 12805 298 3613 3725 12807
+ 274 11905
+ 11853 3721
= 12809 12810
spec 12267 64 12268
spec 12811 5 12812
subst 12802 12803 12762 12808 12813
refl 12798
law 12815
subst 12801 12797 12762 12814 12816
+ 274 8
+ 5 3721
= 12818 12819
spec 12267 1 12268
spec 12820 12568 12821
subst 12796 12798 12763 12817 12822
refl 12792
law 12824
subst 12795 12791 12763 12823 12825
spec 11946 12569 11954
subst 12761 12792 12764 12826 12827
subst 12761 12764 12710 12790 12828
refl 12757
law 12830
subst 12760 12756 12710 12829 12831
+ 12571 1
+ 11877 11944
= 12833 12834
spec 11952 11854 11953
spec 12835 12569 12836
subst 12707 12757 12711 12832 12837
subst 12707 12711 12672 12755 12838
refl 12703
law 12840
subst 12706 12702 12672 12839 12841
+ 12572 1
+ 107 12833
= 12843 12844
spec 11965 11855 11966
spec 12845 12569 12846
subst 12669 12703 12673 12842 12847
subst 12669 12673 12625 12701 12848
refl 12665
law 12850
subst 12668 12664 12625 12849 12851
+ 12573 1
+ 233 12843
= 12853 12854
spec 11981 11856 11982
spec 12855 12569 12856
subst 12622 12665 12626 12852 12857
subst 12622 12626 12587 12663 12858
refl 12618
law 12860
subst 12621 12617 12587 12859 12861
+ 12574 1
+ 5211 12853
= 12863 12864
spec 12009 11857 12010
spec 12865 12569 12866
subst 12585 12618 12588 12862 12867
subst 12585 12588 11861 12616 12868
refl 12581
law 12870
subst 12584 12580 11861 12869 12871
+ 12575 1
+ 51 12863
= 12873 12874
spec 12048 12566 12049
spec 12875 12569 12876
subst 12579 12581 11862 12872 12877
+ 12567 11812
+ 12575 11819
= 12880 12873
= 11819 1
+ 13 64
+ 5 17
+ 12884 11853
= 12885 1
+ 5 64
+ 1 12887
+ 17 11853
+ 5 12889
= 12890 8
= 25 42
spec 15 5 307
spec 12892 64 12893
refl 12888
law 12895
subst 12891 12887 12568 12894 12896
+ 12884 1
= 12898 31
spec 22 5 7087
spec 12899 64 12900
subst 12886 12888 12569 12897 12901
+ 13 59
+ 12884 69
= 12904 12898
refl 12903
law 12906
subst 12905 59 64 12348 12907
+ 1 69
= 11819 12909
spec 12892 1 12893
refl 11812
law 12912
subst 12910 8 13 12911 12913
subst 12882 12903 12883 12908 12914
subst 12882 12883 12569 12902 12915
refl 12879
law 12917
subst 12881 11812 12569 12916 12918
+ 1 11819
= 11851 12920
* 122 152
* 11825 17
+ 12922 12923
s 12924
= 11850 1
+ 12566 51
+ 12574 51
= 12928 1
+ 51 11857
+ 11821 12930
+ 5211 11892
+ 51 11912
= 12932 12933
spec 12604 51 12605
spec 12934 11857 12935
+ 11857 51
+ 11821 12937
+ 12573 51
+ 5211 12939
= 12940 11912
= 12939 1
+ 51 11856
+ 11853 12943
+ 233 11892
+ 51 11925
= 12945 12946
spec 12215 51 12216
spec 12947 11856 12948
+ 11856 51
+ 11853 12950
+ 12572 51
+ 233 12952
= 12953 11925
= 12952 1
+ 51 11855
+ 17 12956
+ 107 11892
= 12958 12475
spec 12119 51 12120
spec 12959 11855 12960
+ 11855 51
+ 17 12962
+ 12571 51
+ 107 12964
= 12965 108
= 12964 1
+ 51 11854
+ 228 12968
+ 11877 11892
+ 51 11938
= 12970 12971
spec 12734 51 12735
spec 12972 11854 12973
+ 11854 51
+ 228 12975
+ 11878 51
+ 11877 12977
= 12978 11938
= 12977 1
+ 228 12512
spec 12972 122 12973
+ 228 12531
+ 11877 12533
= 12984 11938
refl 12983
law 12986
subst 12985 12531 12512 12532 12987
spec 11946 51 11954
subst 12980 12983 12981 12988 12989
subst 12980 12981 12968 12982 12990
refl 12976
law 12992
subst 12979 12975 12968 12991 12993
spec 12835 51 12836
subst 12967 12976 12969 12994 12995
subst 12967 12969 12956 12974 12996
refl 12963
law 12998
subst 12966 12962 12956 12997 12999
spec 12845 51 12846
subst 12955 12963 12957 13000 13001
subst 12955 12957 12943 12961 13002
refl 12951
law 13004
subst 12954 12950 12943 13003 13005
spec 12855 51 12856
subst 12942 12951 12944 13006 13007
subst 12942 12944 12930 12949 13008
refl 12938
law 13010
subst 12941 12937 12930 13009 13011
spec 12865 51 12866
subst 12929 12938 12931 13012 13013
subst 12929 12931 12567 12936 13014
s 12566
= 1 12928
+ 12566 0
s 13018
+ 12574 0
s 13020
= 13021 168
add0 12566
law 13023
refl 13019
law 13025
subst 13022 13018 12566 13024 13026
addS 12566 0
law 13028
subst 12929 13019 13016 13027 13029
refl 12927
law 13031
subst 13017 12927 13016 13030 13032
= 11850 168
= 11849 1
+ 17 228
+ 11853 13036
+ 12181 13037
+ 107 11877
+ 233 13039
+ 12185 13040
= 13041 1
+ 11854 13037
+ 11821 13043
+ 11878 13040
+ 5211 13045
= 13046 11912
= 13045 1
+ 228 11870
+ 11877 11880
= 13050 1
+ 228 11869
+ 11853 13052
+ 11877 11879
+ 233 13054
= 13055 11925
+ 11877 108
+ 107 11938
= 13057 13058
spec 12734 17 12735
spec 13059 11854 13060
refl 13053
law 13062
subst 13056 13052 11856 13061 13063
+ 11877 11925
+ 233 11938
= 13065 13066
spec 12734 11853 12735
spec 13067 11869 13068
subst 13051 13053 11857 13064 13069
+ 122 13037
+ 228 13071
+ 274 13040
+ 11877 13073
= 13074 11938
= 13073 1
+ 122 13036
+ 11853 13077
+ 274 13039
+ 233 13079
= 13080 11925
= 13079 1
+ 17 11934
+ 107 11936
= 13084 108
refl 13083
law 13086
subst 13085 11934 11854 11940 13087
+ 274 108
+ 107 3721
= 13089 13090
spec 12267 17 12268
spec 13091 228 13092
subst 13082 13083 11869 13088 13093
refl 13078
law 13095
subst 13081 13077 11869 13094 13096
+ 274 11925
+ 233 3721
= 13098 13099
spec 12267 11853 12268
spec 13100 13036 13101
subst 13076 13078 11870 13097 13102
refl 13072
law 13104
subst 13075 13071 11870 13103 13105
spec 11946 13037 11954
subst 13048 13072 13049 13106 13107
subst 13048 13049 11857 13070 13108
refl 13044
law 13110
subst 13047 13043 11857 13109 13111
+ 12185 1
+ 5211 11944
= 13113 13114
spec 12009 11854 12010
spec 13115 13037 13116
subst 13042 13044 12566 13112 13117
+ 12181 12923
+ 12185 11832
= 13120 13113
= 11832 1
* 12066 17
* 12069 107
= 13124 1
+ 11853 228
+ 17 13126
spec 12116 228 12121
* 3613 17
+ 12395 13129
* 3616 107
+ 12398 13131
= 13132 1
+ 17 13129
+ 107 13131
= 13135 108
= 13131 1
+ 11853 128
+ 233 11793
= 13139 11925
refl 13138
law 13141
subst 13140 128 228 12059 13142
spec 3673 17 3679
subst 13137 13138 13126 13143 13144
refl 13134
law 13146
subst 13136 13129 13126 13145 13147
+ 1 13131
= 13132 13149
refl 13130
law 13151
subst 13150 12395 17 12404 13152
subst 13133 13134 13127 13148 13153
spec 12445 17 12451
subst 13125 13130 13127 13154 13155
subst 13125 13127 13037 13128 13156
= 11832 11816
refl 12923
law 13159
subst 13158 11825 12066 12554 13160
subst 13122 13123 13037 13157 13161
refl 13119
law 13163
subst 13121 12923 13037 13162 13164
+ 1 11832
= 11849 13166
= 11848 1
= 11848 3640
refl 12922
law 13170
subst 13169 152 12067 12505 13171
subst 13168 12239 12181 12317 13172
refl 12924
law 13174
subst 13167 12922 12181 13173 13175
subst 13035 13119 13038 13165 13176
subst 13035 13038 12566 13118 13177
refl 12925
law 13179
subst 13034 12924 12566 13178 13180
subst 12926 13016 12927 13033 13181
subst 12926 12927 12567 13015 13182
+ 12925 11812
refl 13184
law 13185
subst 12921 12925 12567 13183 13186
subst 11852 12879 12570 12919 13187
subst 11852 12570 11862 12878 13188
subst 11852 11862 11864 12565 13189
subst 11838 152 107 11847 13190
subst 11823 11825 274 11831 13191
mp 11814 11815 13192
intro 13193
mp 11811 307 13194
intro 13195
gen 13196
mp 11801 307 13197
intro 13198
dne 13199
mp 11798 307 13200
intro 13201
gen 13202
mp 226 307 13203
intro 13204
dne 13205
intro 13206
intro 13207
gen 13208
gen 13209
gen 13210
gen 13211
mp 270 11788 13212
intro 13213
+ 107 168
= 13215 122
+ 233 229
+ 200 13217
= 13218 230
+ 201 13217
= 13220 234
+ 11976 228
+ 211 13222
+ 13223 1
+ 213 13222
= 13224 13225
imp 13226 89
all 13227
imp 13228 89
* 122 6
+ 13230 1
= 13231 211
imp 13232 89
all 13233
imp 13234 89
imp 13235 127
* 274 6
+ 13237 1
= 13238 213
imp 13239 89
all 13240
imp 13241 89
= 3721 17
imp 13243 89
all 13244
imp 13245 89
imp 13242 13246
all 13247
spec 220 17 307
spec 13248 5 13249
spec 13236 1 13250
mp 217 13251 307
intro 13252
* 122 151
+ 13254 5
+ 13255 1
* 107 151
+ 13257 5
= 13256 13258
imp 13259 89
all 13260
imp 13261 89
+ 13254 1
= 13263 13257
imp 13264 89
all 13265
imp 13266 89
imp 13262 13267
* 274 222
+ 13269 5
+ 13270 1
= 13271 18
imp 13272 89
all 13273
imp 13274 89
+ 13269 1
= 13276 17
imp 13277 89
all 13278
imp 13279 89
imp 13275 13280
all 13281
spec 149 200 307
spec 13282 201 13283
spec 13268 13217 13284
mp 13229 13285 307
mp 217 13253 13286
intro 13287
* 122 274
+ 13289 11877
+ 13257 13290
= 8 13291
imp 13292 89
all 13293
imp 13294 89
= 1 13223
refl 13218
law 13297
subst 13296 13218 230 307 13298
+ 11947 11877
+ 13300 1
= 13301 5
imp 13302 89
all 13303
imp 13304 89
= 1 13225
refl 13220
law 13307
subst 13306 13220 234 307 13308
subst 13305 234 13220 13309 307
subst 13295 230 13218 13299 13310
mp 13229 13288 13311
intro 13312
+ 70 11976
= 13225 13314
+ 122 6
= 1 13316
refl 13215
law 13318
subst 13317 13215 122 307 13319
subst 9567 122 13215 13320 9575
= 13225 1
+ 229 233
+ 5 13323
+ 64 13324
* 5 13215
+ 13326 233
* 17 13316
+ 13328 11976
= 1 13329
= 13329 1
+ 5 229
+ 64 13332
+ 13333 233
+ 13037 11976
= 13335 1
+ 13332 233
+ 64 13337
+ 13036 11976
+ 11853 13339
= 13340 11905
+ 13036 1
+ 228 1
+ 17 13343
= 13342 13344
spec 11994 229 11995
spec 13345 233 13346
refl 13338
law 13348
subst 13341 13337 13324 13347 13349
+ 13037 1
+ 11853 13342
= 13351 13352
spec 12024 13332 12025
spec 13353 233 13354
subst 13336 13338 13325 13350 13355
+ 1 11976
= 13329 13357
= 13328 1
+ 51 12467
* 5 13360
* 17 12066
= 13362 1
+ 64 229
+ 5 13364
spec 12328 229 12329
* 5 12467
+ 3864 13367
* 17 3613
+ 12333 13369
= 13370 1
+ 5 13367
+ 17 13369
= 13373 25
= 13369 1
+ 59 229
+ 69 228
+ 1 228
= 13377 13378
refl 13376
law 13380
subst 13379 59 64 12348 13381
spec 72 107 12352
subst 13375 13376 13364 13382 13383
refl 13372
law 13385
subst 13374 13367 13364 13384 13386
+ 1 13369
= 13370 13388
refl 13368
law 13390
subst 13389 3864 5 12360 13391
subst 13371 13372 13365 13387 13392
spec 12367 12467 12368
subst 13363 13368 13365 13393 13394
subst 13363 13365 13333 13366 13395
= 13328 70
= 13316 1
+ 122 12044
= 13399 1
= 12517 11892
spec 3836 1 3837
refl 12475
law 13403
subst 13401 108 12467 13402 13404
+ 122 11892
+ 51 123
= 13406 13407
all 12820
spec 34 107 307
spec 13409 51 13410
spec 13408 1 13411
subst 13400 12475 13360 13405 13412
= 13316 123
= 6 1
+ 1 51
spec 15 1 307
spec 14 51 13417
+ 5 51
= 1 13419
= 13419 1
+ 1 0
s 13422
+ 5 0
s 13424
= 13425 168
add0 1
law 13427
refl 13423
law 13429
subst 13426 13422 1 13428 13430
addS 1 0
law 13432
subst 13421 13423 168 13431 13433
refl 13416
law 13435
subst 13420 13416 168 13434 13436
subst 13415 13416 11892 13418 13437
subst 13414 168 11892 13438 13319
subst 13398 12958 13360 13413 13439
refl 13326
law 13441
subst 13397 13215 13360 13440 13442
subst 13359 13361 13333 13396 13443
refl 13327
law 13445
subst 13358 13326 13333 13444 13446
subst 13331 13334 13325 13356 13447
subst 13330 13327 13325 13448 13446
+ 12568 13323
+ 12576 1
= 13451 12327
spec 12024 5 12025
spec 13452 13323 13453
+ 12568 13217
+ 12576 13222
= 13456 13451
= 12212 13357
spec 15 233 307
spec 13458 229 13459
refl 13455
law 13461
subst 13457 13217 13323 13460 13462
+ 1 13222
= 13225 13464
= 213 1
* 5 11892
* 17 12044
= 13468 1
+ 3864 59
+ 12333 69
= 13471 1
+ 5 59
+ 17 69
= 13474 25
refl 13473
law 13476
subst 13475 59 64 12348 13477
= 13471 12909
refl 13470
law 13480
subst 13479 3864 5 12360 13481
subst 13472 13473 12887 13478 13482
spec 12367 1 12368
subst 13469 13470 12887 13483 13484
subst 13469 12887 12568 12894 13485
= 213 70
refl 201
law 13488
subst 13487 168 11892 13438 13489
subst 13466 13467 12568 13486 13490
subst 13465 201 12568 13491 13308
subst 13322 13455 13450 13463 13492
subst 13322 13450 13325 13454 13493
subst 13322 13325 13327 13449 13494
subst 13315 13215 122 13321 13495
mp 13221 13313 13496
intro 13497
+ 3660 228
= 13223 13499
= 13223 1
+ 229 12183
+ 12345 13502
* 17 13215
+ 13504 229
* 107 13316
+ 13506 228
= 1 13507
= 13507 1
+ 12345 12183
+ 13510 229
+ 107 11976
+ 229 13512
+ 13513 228
= 13514 1
+ 12183 229
+ 12345 13516
+ 13512 228
+ 229 13518
+ 229 1
= 13519 13520
= 13518 1
+ 17 13323
+ 107 13343
+ 228 108
= 13524 13525
spec 12119 229 12120
spec 13526 233 13527
+ 17 13217
+ 107 13222
= 13530 108
refl 13529
law 13532
subst 13531 13217 13323 13460 13533
+ 13512 1
+ 107 12212
= 13535 13536
spec 11965 233 11966
spec 13537 229 13538
subst 13522 13529 13523 13534 13539
subst 13522 13523 13502 13528 13540
refl 13517
law 13542
subst 13521 13516 13502 13541 13543
+ 13513 1
+ 229 13535
= 13545 13546
+ 228 5
+ 13548 1
+ 228 8
= 13549 13550
all 13551
spec 23 12345 307
spec 13552 12183 13553
spec 13547 229 13554
subst 13515 13517 13503 13544 13555
= 13507 13378
= 13506 1
* 17 13360
* 107 12066
= 13560 1
+ 12345 233
+ 17 13562
+ 107 13520
+ 229 108
= 13564 13565
spec 12119 12345 12120
spec 13566 233 13567
* 17 12467
+ 12333 13569
* 107 51
* 107 3613
+ 13571 13572
= 13573 1
+ 17 13569
+ 107 13572
= 13576 108
= 13572 1
+ 70 233
+ 130 11976
= 13580 13357
= 3660 11816
spec 66 17 307
spec 13582 1 13583
refl 13579
law 13585
subst 13581 70 12345 13584 13586
spec 3785 1 3786
spec 3662 107 13588
subst 13578 13579 13562 13587 13589
refl 13575
law 13591
subst 13577 13569 13562 13590 13592
+ 1 13572
= 13573 13594
spec 53 17 307
refl 13570
law 13597
subst 13595 12333 17 13596 13598
subst 13574 13575 13563 13593 13599
* 107 11892
+ 13571 3660
= 13601 13602
spec 3785 51 3786
spec 13603 12467 13604
subst 13561 13570 13563 13600 13605
subst 13561 13563 13510 13568 13606
= 13506 3660
refl 13504
law 13609
subst 13608 13215 13360 13440 13610
subst 13558 13559 13510 13607 13611
refl 13505
law 13613
subst 13557 13504 13510 13612 13614
subst 13509 13511 13503 13556 13615
subst 13508 13505 13503 13616 13614
+ 12345 17
+ 13618 13323
+ 229 107
+ 228 11976
+ 13620 13621
= 13622 1
+ 12345 13523
+ 107 13621
+ 229 13625
= 13626 13520
refl 13624
law 13628
subst 13627 13523 13502 13528 13629
+ 13620 1
= 13631 13565
spec 13552 17 13553
spec 13632 13323 13633
subst 13623 13624 13503 13630 13634
+ 13618 13217
+ 13620 13222
= 13637 13631
refl 13636
law 13639
subst 13638 13217 13323 13460 13640
= 13223 13464
= 211 1
* 107 12044
= 13644 1
+ 17 12345
spec 12468 12345 12469
+ 13571 130
= 13648 1
+ 17 70
+ 107 130
= 13651 108
refl 13650
law 13653
subst 13652 70 12345 13584 13654
+ 1 130
= 13648 13656
refl 12366
law 13658
subst 13657 12333 17 13596 13659
subst 13649 13650 13646 13655 13660
spec 13603 1 13604
subst 13645 12366 13646 13661 13662
subst 13645 13646 13618 13647 13663
= 211 3660
refl 200
law 13666
subst 13665 168 11892 13438 13667
subst 13643 12365 13618 13664 13668
subst 13642 200 13618 13669 13298
subst 13501 13636 13619 13641 13670
subst 13501 13619 13503 13635 13671
subst 13501 13503 13505 13617 13672
subst 13500 13215 122 13321 13673
mp 13219 13498 13674
intro 13675
= 1 11825
= 11825 1
= 12513 1
+ 12512 1
= 13680 13407
spec 12048 107 12049
spec 13681 1 13682
subst 13679 12475 13360 13405 13683
= 11825 13
= 11824 1
spec 3836 51 3837
= 1 12531
= 12531 1
= 12537 168
add0 107
law 13691
refl 12490
law 13693
subst 13690 12489 107 13692 13694
addS 107 0
law 13696
subst 13689 12490 222 13695 13697
refl 12484
law 13699
subst 13688 12484 222 13698 13700
subst 13686 12484 12461 13687 13701
refl 223
law 13703
subst 13685 222 12461 13702 13704
subst 13678 12474 13360 13684 13705
subst 13677 223 13360 13706 13704
subst 13398 13360 223 13707 13440
subst 13398 223 122 307 13708
mp 13216 13676 13709
mp 112 307 13710
intro 13711
gen 13712
mp 226 307 13713
intro 13714
dne 13715
intro 13716
intro 13717
gen 13718
gen 13719
gen 13720
gen 13721
mp 250 13214 13722
intro 13723
+ 11877 228
+ 13725 1
+ 5375 11976
= 13726 13727
imp 13728 89
all 13729
imp 13730 89
+ 5380 13289
= 13301 13732
imp 13733 89
all 13734
imp 13735 89
* 1 6
+ 13725 13737
= 13738 13727
spec 13734 13737 307
+ 3764 11877
* 5 151
+ 13741 13742
+ 3660 13289
= 13743 13744
+ 274 151
= 1 13746
refl 13316
law 13748
subst 13747 13316 274 307 13749
subst 9584 274 13316 13750 9591
* 122 13746
+ 13752 12056
+ 13753 13742
* 1 13746
+ 13755 13289
= 13754 13756
= 1 107
= 1 298
refl 108
law 13760
subst 13759 108 17 307 13761
refl 17
law 13763
subst 13758 17 108 13762 13764
* 298 274
+ 13752 13766
+ 13767 13742
= 13768 1
+ 11976 11976
+ 107 13770
+ 229 13771
+ 11821 13772
+ 64 13773
+ 1 13774
* 108 13316
+ 13776 11976
* 298 13746
+ 13778 13289
= 1 13779
= 13779 1
+ 11821 13513
+ 64 13782
+ 1 13783
+ 13784 11976
+ 122 13289
+ 228 13786
+ 5211 13787
+ 11853 13788
+ 5 13789
+ 13790 13289
= 13791 1
+ 13783 11976
+ 1 13793
+ 13789 13289
+ 5 13795
= 13796 8
= 13795 1
+ 13782 11976
+ 64 13799
+ 13788 13289
+ 11853 13801
= 13802 11905
= 13801 1
+ 13513 11976
+ 11821 13805
+ 13787 13289
+ 5211 13807
= 13808 11912
= 13807 1
+ 13512 11976
+ 229 13811
+ 13786 13289
+ 228 13813
= 13814 13343
+ 13786 1
+ 13289 1
+ 122 13817
= 13816 13818
+ 274 5
+ 13820 1
= 13821 12818
all 13822
spec 23 107 307
spec 13823 11976 13824
spec 13819 11976 13825
refl 13812
law 13827
subst 13815 13811 13771 13826 13828
+ 13787 1
+ 228 13816
= 13830 13831
+ 11877 5
+ 13833 1
= 13834 12750
all 13835
spec 23 229 307
spec 13836 13512 13837
spec 13832 11976 13838
subst 13810 13812 13772 13829 13839
refl 13806
law 13841
subst 13809 13805 13772 13840 13842
+ 13788 1
+ 5211 13830
= 13844 13845
spec 12009 13513 12010
spec 13846 11976 13847
subst 13804 13806 13773 13843 13848
refl 13800
law 13850
subst 13803 13799 13773 13849 13851
+ 13789 1
+ 11853 13844
= 13853 13854
spec 12024 13782 12025
spec 13855 11976 13856
subst 13798 13800 13774 13852 13857
refl 13794
law 13859
subst 13797 13793 13774 13858 13860
+ 13790 1
+ 5 13853
= 13862 13863
spec 22 13783 7087
spec 13864 11976 13865
subst 13792 13794 13775 13861 13866
+ 1 13289
= 13779 13868
= 13778 1
* 12467 12066
* 3613 12069
= 13872 1
+ 64 11821
+ 1 13874
+ 13875 13513
+ 11853 5211
+ 5 13877
+ 13878 13787
= 13879 1
+ 13874 13513
+ 1 13881
+ 13877 13787
+ 5 13883
= 13884 8
+ 13877 1
= 13886 12600
spec 12024 11821 12025
spec 13887 13513 13888
refl 13882
law 13890
subst 13885 13881 13783 13889 13891
+ 13878 1
+ 5 13886
= 13893 13894
spec 22 13874 7087
spec 13895 13513 13896
subst 13880 13882 13784 13892 13897
* 1 12066
+ 13899 13560
* 5 12069
* 122 12069
+ 13901 13902
= 13903 1
+ 13875 13560
+ 13878 13902
= 13906 13893
= 13902 1
+ 229 11976
+ 107 13909
+ 122 13343
+ 228 123
= 13911 13912
spec 13409 229 13410
spec 13913 11976 13914
* 122 3616
+ 12272 13916
= 13917 1
+ 122 13916
= 13919 123
= 13916 1
+ 128 13289
= 13922 13868
= 3764 11821
spec 66 107 307
spec 13924 5 13925
refl 13580
law 13927
subst 13923 130 229 13926 13928
* 122 25
+ 128 3764
= 13930 13931
spec 3770 5 3771
spec 13932 122 13933
subst 13921 13580 13909 13929 13934
refl 13576
law 13936
subst 13920 13572 13909 13935 13937
+ 1 13916
= 13917 13939
spec 53 107 307
refl 13573
law 13942
subst 13940 13571 107 13941 13943
subst 13918 13576 13910 13938 13944
* 122 11892
+ 12272 3764
= 13946 13947
spec 3770 51 3771
spec 13948 3613 13949
subst 13908 13573 13910 13945 13950
subst 13908 13910 13513 13915 13951
refl 13905
law 13953
subst 13907 13560 13513 13952 13954
+ 1 13902
= 13903 13956
= 13901 1
* 1 3613
+ 52 13959
* 5 3616
+ 3864 13961
= 13962 1
+ 1 13959
+ 5 13961
= 13965 8
* 5 25
+ 11853 59
= 13967 13968
spec 74 1 307
spec 73 5 13970
spec 13969 122 13971
refl 13964
law 13973
subst 13966 13959 13874 13972 13974
+ 1 13961
= 13962 13976
refl 13960
law 13978
subst 13977 52 1 4129 13979
subst 13963 13964 13875 13975 13980
= 13467 13470
spec 73 51 13970
spec 13982 3613 13983
subst 13958 13960 13875 13981 13984
refl 13900
law 13986
subst 13957 13899 13875 13985 13987
subst 13904 13905 13876 13955 13988
* 3613 1
+ 59 3764
= 13990 13991
spec 79 107 4137
spec 13992 12066 13993
subst 13873 13900 13876 13989 13994
subst 13873 13876 13784 13898 13995
* 12467 13316
* 3613 13746
= 13998 13990
= 13746 1
+ 274 12459
= 14001 1
+ 274 11892
= 14003 12524
spec 12267 51 12268
spec 14004 5 14005
subst 14002 12517 12066 12522 14006
= 13746 3721
= 151 1
spec 12892 51 12893
= 1 12482
= 12482 1
= 12488 168
add0 5
law 14014
refl 13425
law 14016
subst 14013 13424 5 14015 14017
addS 5 0
law 14019
subst 14012 13425 6 14018 14020
refl 13419
law 14022
subst 14011 13419 6 14021 14023
subst 14009 13419 12044 14010 14024
subst 14008 6 12044 14025 13749
subst 14000 13399 12066 14007 14026
refl 13997
law 14028
subst 13999 13316 12066 14027 14029
= 13778 13755
refl 13776
law 14032
subst 14031 108 12467 13402 14033
subst 13870 13997 13871 14030 14034
subst 13870 13871 13784 13996 14035
refl 13777
law 14037
subst 13869 13776 13784 14036 14038
subst 13781 13785 13775 13867 14039
subst 13780 13777 13775 14040 14038
+ 1 64
+ 13773 14042
+ 13289 13289
+ 122 14044
+ 228 14045
+ 5211 14046
+ 14047 12179
= 14048 1
+ 64 13772
+ 1 14050
+ 11821 14051
+ 11853 14046
+ 5 14053
+ 5211 14054
= 14055 1
+ 11821 14050
+ 1 14057
+ 5211 14053
+ 5 14059
= 14060 8
spec 12601 13772 12606
refl 14058
law 14063
subst 14061 14057 13774 14062 14064
spec 12613 14050 12614
subst 14056 14058 13775 14065 14066
+ 13772 14042
+ 11821 14068
+ 14046 12179
+ 5211 14070
= 14071 11912
= 14070 1
+ 64 13771
+ 1 14074
+ 229 14075
+ 11853 14045
+ 5 14077
+ 228 14078
= 14079 1
+ 229 14074
+ 1 14081
+ 228 14077
+ 5 14083
= 14084 8
+ 228 11905
+ 11853 13343
= 14086 14087
all 12752
spec 34 229 307
spec 14089 64 14090
spec 14088 13771 14091
refl 14082
law 14093
subst 14085 14081 14050 14092 14094
+ 5 13343
= 13550 14096
spec 14089 1 14090
spec 14097 14074 14098
subst 14080 14082 14051 14095 14099
+ 13771 14042
+ 229 14101
+ 14045 12179
+ 228 14103
= 14104 13343
= 14103 1
+ 64 13770
+ 1 14107
+ 107 14108
+ 11853 14044
+ 5 14110
+ 122 14111
= 14112 1
+ 107 14107
+ 1 14114
+ 122 14110
+ 5 14116
= 14117 8
+ 122 11905
+ 11853 123
= 14119 14120
spec 13409 64 13410
spec 14121 13770 14122
refl 14115
law 14124
subst 14118 14114 14074 14123 14125
spec 13409 1 13410
spec 12118 14107 14127
subst 14113 14115 14075 14126 14128
+ 13770 14042
+ 107 14130
+ 14044 12179
+ 122 14132
= 14133 123
= 14132 1
+ 64 11976
+ 1 14136
+ 11976 14137
+ 11853 13289
+ 5 14139
+ 13289 14140
= 14141 1
+ 11976 14136
+ 1 14143
+ 13289 14139
+ 5 14145
= 14146 8
+ 13289 11905
+ 11853 13817
= 14148 14149
* 274 271
+ 14151 8
+ 14151 1
+ 5 14153
= 14152 14154
all 14155
spec 34 11976 307
spec 14156 64 14157
spec 14150 11976 14158
refl 14144
law 14160
subst 14147 14143 14107 14159 14161
+ 13289 8
+ 5 13817
= 14163 14164
spec 14156 1 14157
spec 14165 14136 14166
subst 14142 14144 14108 14162 14167
+ 11976 14042
+ 11976 14169
+ 13289 12179
+ 13289 14171
= 14172 13817
= 14171 1
+ 11976 64
+ 1 14175
+ 13289 11853
+ 5 14177
= 14178 8
= 13817 13868
spec 15 11976 307
spec 14180 64 14181
refl 14176
law 14183
subst 14179 14175 14136 14182 14184
spec 14165 64 14166
subst 14174 14176 14137 14185 14186
refl 14170
law 14188
subst 14173 14169 14137 14187 14189
+ 14044 1
+ 13289 13817
= 14191 14192
+ 14151 5
+ 14194 1
= 14195 14152
all 14196
spec 23 11976 307
spec 14197 11976 14198
spec 14193 14042 14199
subst 14135 14170 14138 14190 14200
subst 14135 14138 14108 14168 14201
refl 14131
law 14203
subst 14134 14130 14108 14202 14204
+ 14045 1
+ 122 14191
= 14206 14207
spec 13823 13770 13824
spec 14208 14042 14209
subst 14106 14131 14109 14205 14210
subst 14106 14109 14075 14129 14211
refl 14102
law 14213
subst 14105 14101 14075 14212 14214
+ 14046 1
+ 228 14206
= 14216 14217
spec 13836 13771 13837
spec 14218 14042 14219
subst 14073 14102 14076 14215 14220
subst 14073 14076 14051 14100 14221
refl 14069
law 14223
subst 14072 14068 14051 14222 14224
+ 14047 1
+ 5211 14216
= 14226 14227
spec 12009 13772 12010
spec 14228 14042 14229
subst 14049 14069 14052 14225 14230
subst 14049 14052 13775 14067 14231
+ 13773 13737
+ 14047 13742
= 14234 14226
= 13742 1
* 1 12044
* 5 12459
= 14238 1
+ 52 64
+ 3864 11853
+ 1 11853
= 14241 14242
refl 14240
law 14244
subst 14243 52 1 4129 14245
spec 13982 5 13983
subst 14239 14240 14042 14246 14247
= 13742 59
refl 13737
law 14250
subst 14249 6 12044 14025 14251
subst 14236 14237 14042 14248 14252
refl 14233
law 14254
subst 14235 13737 14042 14253 14255
+ 1 13742
= 13768 14257
* 108 122
+ 13506 14259
= 13767 1
+ 11821 11976
+ 13513 14262
+ 5211 13289
+ 13787 14264
= 14265 1
+ 11821 13771
+ 229 14267
+ 228 11912
+ 5211 13343
= 14269 14270
spec 14089 11821 14090
spec 14271 13771 14272
+ 13512 14262
+ 229 14274
+ 13786 14264
+ 228 14276
= 14277 13343
= 14276 1
+ 11821 13770
+ 107 14280
+ 122 11912
+ 5211 123
= 14282 14283
spec 13409 11821 13410
spec 14284 13770 14285
+ 11976 14262
+ 107 14287
+ 13289 14264
+ 122 14289
= 14290 123
+ 13289 11912
+ 5211 13817
= 14292 14293
spec 14156 11821 14157
spec 14294 11976 14295
refl 14288
law 14297
subst 14291 14287 14280 14296 14298
spec 13819 14262 13825
subst 14279 14288 14281 14299 14300
subst 14279 14281 14267 14286 14301
refl 14275
law 14303
subst 14278 14274 14267 14302 14304
spec 13832 14262 13838
subst 14266 14275 14268 14305 14306
subst 14266 14268 13773 14273 14307
+ 13513 14259
+ 13787 13766
= 14310 13830
= 13766 1
* 12467 122
spec 13992 122 13993
= 13766 12056
refl 14259
law 14316
subst 14315 108 12467 13402 14317
subst 14312 14313 14262 14314 14318
refl 14309
law 14320
subst 14311 14259 14262 14319 14321
+ 1 13766
= 13767 14323
= 13752 1
= 13752 3764
refl 13506
law 14327
subst 14326 13316 12066 14027 14328
subst 14325 13560 13513 13952 14329
refl 14260
law 14331
subst 14324 13506 13513 14330 14332
subst 14261 14309 14263 14322 14333
subst 14261 14263 13773 14308 14334
+ 14260 13737
refl 14336
law 14337
subst 14258 14260 13773 14335 14338
subst 13769 14233 14043 14256 14339
subst 13769 14043 13775 14232 14340
subst 13769 13775 13777 14041 14341
subst 13757 108 17 13765 14342
subst 13745 13316 274 13751 14343
mp 13739 13740 14344
intro 14345
mp 13736 307 14346
intro 14347
gen 14348
mp 111 307 14349
intro 14350
dne 14351
intro 14352
mp 13216 14353 13709
mp 13731 307 14354
intro 14355
gen 14356
mp 226 307 14357
intro 14358
dne 14359
intro 14360
intro 14361
gen 14362
gen 14363
gen 14364
gen 14365
mp 244 13724 14366
intro 14367
imp 112 89
= 107 1
= 123 5
imp 14371 89
all 14372
imp 14373 89
imp 14370 14374
spec 105 17 307
spec 14375 5 14376
* 107 168
= 14378 200
= 107 17
imp 14379 14380
* 122 168
= 14382 201
= 122 5
imp 14383 14384
all 14385
spec 209 17 307
spec 14386 5 14387
spec 14381 1 14388
+ 213 1
= 14390 211
imp 14391 89
all 14392
imp 14393 89
= 13263 5
imp 14395 89
all 14396
imp 14397 89
= 8 13254
imp 14399 89
all 14400
imp 14401 89
imp 14402 13643
imp 14398 14403
spec 194 200 307
spec 14404 201 14405
mp 217 14406 307
= 7 6
imp 14408 89
all 14409
imp 14410 89
= 25 107
imp 14412 89
all 14413
imp 14414 89
= 108 122
imp 14416 89
all 14417
imp 14418 89
+ 13257 1
= 14420 256
imp 14421 89
all 14422
imp 14423 89
imp 187 14424
imp 14419 14425
= 123 274
imp 14427 89
all 14428
imp 14429 89
= 129 361
imp 14431 89
all 14432
imp 14433 89
imp 103 14434
imp 14430 14435
all 14436
= 3721 107
imp 14438 89
all 14439
imp 14440 89
+ 355 1
= 14442 130
imp 14443 89
all 14444
imp 14445 89
imp 103 14446
imp 14441 14447
all 14448
all 14449
spec 139 5 307
spec 14450 17 14451
spec 14437 168 14452
spec 14426 168 14453
imp 14374 89
= 8 122
imp 14456 89
all 14457
imp 14458 89
imp 14455 14459
spec 181 17 307
spec 14460 5 14461
mp 14369 14462 307
mp 14415 14454 14463
spec 92 168 307
mp 14411 14464 14465
mp 14394 14407 14466
mp 202 14389 14467
mp 37 14377 14468
mp 112 307 14469
intro 14470
mp 112 307 307
intro 14472
mp 14369 14471 14473
intro 14474
dne 14475
intro 14476
gen 14477
gen 14478
gen 14479
mp 221 14368 14480
intro 14481
= 1 17
= 201 200
= 200 14378
= 17 107
imp 14485 14486
imp 14419 14487
= 123 17
imp 14489 89
all 14490
imp 14491 89
= 14378 201
= 107 5
imp 14493 14494
imp 14492 14495
all 14496
spec 206 5 307
spec 14497 17 14498
spec 14488 1 14499
mp 14415 14500 14463
= 1 211
subst 14502 200 201 307 13667
mp 14484 14501 14503
refl 5
law 14505
subst 14483 5 17 14504 14506
mp 37 307 14507
intro 14508
imp 127 14381
imp 13246 14385
all 14511
spec 206 17 307
spec 14512 5 14513
spec 14510 1 14514
mp 112 14515 307
mp 202 14516 307
mp 37 307 14517
intro 14518
mp 14369 14509 14519
intro 14520
dne 14521
intro 14522
gen 14523
gen 14524
gen 14525
mp 210 14482 14526
intro 14527
= 13737 0
= 122 1
= 122 123
= 1 5
refl 1
law 14533
subst 14532 1 0 307 14534
= 1 12536
refl 12489
law 14537
subst 14536 12489 107 13692 14538
subst 14531 0 1 14535 14539
subst 14530 108 17 307 14540
intro 14541
+ 64 1
= 14543 0
= 11905 0
imp 14545 166
spec 198 64 307
spec 14546 1 14547
+ 11853 5
= 14549 1
= 1 13742
mulS 1 5
law 14552
subst 14551 13737 14543 14553 14251
subst 14550 13737 0 307 14554
mp 14544 14548 14555
mp 166 14542 14556
intro 14557
+ 211 13737
+ 211 0
= 14559 14560
= 14257 13422
= 13742 0
imp 14562 14563
* 17 222
+ 1 14565
= 14566 13
= 14565 5
imp 14567 14568
all 14569
spec 46 13737 307
spec 14570 0 14571
spec 14564 211 14572
+ 13254 13742
= 14574 1
* 108 6
* 298 151
= 14577 1
= 13257 1
+ 13254 0
= 1 14580
add0 211
law 14582
refl 14560
law 14584
subst 14581 14560 211 14583 14585
= 1 13254
refl 211
law 14588
subst 14587 211 213 307 14589
subst 14579 211 14560 14586 14590
* 1 151
= 14577 14592
refl 14576
law 14594
subst 14593 108 17 307 14595
subst 14578 213 14560 14591 14596
+ 64 13620
+ 1 14598
= 1 14577
* 12467 12044
* 3613 12459
= 14602 1
+ 14042 13620
+ 12179 1
+ 5 11905
= 14605 14606
spec 22 64 7087
spec 14607 13620 14608
+ 14237 13644
* 122 12459
+ 14238 14611
= 14612 1
+ 14042 13644
+ 12179 14611
= 14615 14605
= 14611 1
+ 107 229
spec 3836 229 3837
+ 12272 128
= 14620 1
+ 122 128
= 14622 123
refl 13651
law 14624
subst 14623 130 229 13926 14625
+ 1 128
= 14620 14627
refl 13648
law 14629
subst 14628 13571 107 13941 14630
subst 14621 13651 14618 14626 14631
spec 13948 5 13949
subst 14617 13648 14618 14632 14633
subst 14617 14618 13620 14619 14634
refl 14614
law 14636
subst 14616 13644 13620 14635 14637
+ 1 14611
= 14612 14639
refl 14610
law 14641
subst 14640 14237 14042 14248 14642
subst 14613 14614 14604 14638 14643
spec 13992 12044 13993
subst 14603 14610 14604 14644 14645
subst 14603 14604 14599 14609 14646
* 12467 6
* 3613 151
= 14649 13990
refl 14648
law 14651
subst 14650 6 12044 14025 14652
subst 14593 108 12467 13402 14595
subst 14578 14648 14601 14653 14654
subst 14578 14601 14599 14647 14655
subst 14600 14576 14599 14656 14595
+ 13620 14042
+ 11854 12179
= 14659 1
+ 64 107
+ 1 14661
+ 229 14662
+ 11853 122
+ 5 14664
+ 228 14665
= 14666 1
+ 229 14661
+ 1 14668
+ 228 14664
+ 5 14670
= 14671 8
spec 14088 107 14091
refl 14669
law 14674
subst 14672 14668 14598 14673 14675
spec 14097 14661 14098
subst 14667 14669 14599 14676 14677
+ 107 14042
+ 229 14679
+ 122 12179
+ 228 14681
= 14682 13343
= 14681 1
+ 107 64
+ 1 14685
+ 122 11853
+ 5 14687
= 14688 8
spec 3836 64 3837
refl 14686
law 14691
subst 14689 14685 14661 14690 14692
spec 12118 64 14127
subst 14684 14686 14662 14693 14694
refl 14680
law 14696
subst 14683 14679 14662 14695 14697
+ 11854 1
= 14699 13912
spec 13836 107 13837
spec 14700 14042 14701
subst 14660 14680 14663 14698 14702
subst 14660 14663 14599 14678 14703
+ 13620 13737
+ 11854 13742
= 14706 14699
refl 14705
law 14708
subst 14707 13737 14042 14253 14709
= 14574 14257
= 13254 1
= 13254 3764
subst 14713 6 12044 14025 14589
subst 14712 13644 13620 14635 14714
refl 14559
law 14716
subst 14711 211 13620 14715 14717
subst 14575 14705 14658 14710 14718
subst 14575 14658 14599 14704 14719
subst 14575 14599 14576 14657 14720
subst 14575 14576 14560 14597 14721
mp 14561 14573 14722
mp 14529 14558 14723
mp 14380 307 14724
intro 14725
gen 14726
mp 111 307 14727
intro 14728
dne 14729
intro 14730
intro 14731
gen 14732
gen 14733
gen 14734
mp 207 14528 14735
intro 14736
+ 5 168
= 14738 0
= 168 0
imp 14739 14740
imp 197 14741
all 14742
= 13422 0
= 0 0
imp 14744 14745
ind 197
refl 0
law 14748
intro 14749
mp 14746 14747 14750
= 9 0
nz 8
law 14753
s 18
= 14755 1
+ 17 6
= 1 14757
addS 5 1
law 14759
refl 14738
law 14761
subst 14758 14738 9 14760 14762
subst 14756 14738 0 307 14763
mp 14752 14754 14764
intro 14765
dne 14766
intro 14767
intro 14768
gen 14769
mp 14743 14751 14770
gen 14771
mp 199 14737 14772
intro 14773
= 152 17
imp 14775 89
all 14776
imp 14777 89
spec 164 5 307
= 223 17
imp 14780 89
all 14781
imp 14782 89
= 223 5
imp 14784 89
all 14785
imp 14786 89
imp 103 14787
imp 14783 14788
+ 11824 1
= 14790 17
imp 14791 89
all 14792
imp 14793 89
= 14790 5
imp 14795 89
all 14796
imp 14797 89
imp 103 14798
imp 14794 14799
all 14800
spec 120 6 307
spec 14801 1 14802
spec 14789 5 14803
= 17 1
imp 14805 89
imp 14806 14787
imp 116 14807
spec 190 5 307
spec 14808 1 14809
mp 103 14810 307
mp 183 14811 307
mp 187 14804 14812
mp 179 14813 307
mp 14778 14779 14814
intro 14815
dne 14816
intro 14817
intro 14818
gen 14819
gen 14820
mp 195 14774 14821
intro 14822
spec 173 1 307
mp 167 14824 307
= 14790 107
imp 14826 89
all 14827
imp 14828 89
spec 14827 1 307
+ 122 17
= 1 14831
refl 141
law 14833
subst 14832 141 17 307 14834
subst 13758 17 141 14835 13764
= 11825 123
subst 14483 5 168 307 14506
subst 13317 13215 13360 13440 13319
subst 13678 13360 13215 14839 13706
subst 14837 168 5 14838 14840
subst 13678 141 17 14836 14841
mp 14780 14830 14842
intro 14843
mp 14829 307 14844
intro 14845
gen 14846
mp 171 14825 14847
intro 14848
dne 14849
mp 14783 307 14850
intro 14851
= 107 108
= 1 12489
refl 12487
law 14855
subst 14854 12487 17 12493 14856
subst 14853 0 1 14535 14857
subst 14370 25 5 307 14858
mp 37 307 14859
intro 14860
dne 14861
mp 14783 307 14862
intro 14863
mp 167 14852 14864
intro 14865
dne 14866
mp 14783 307 14867
intro 14868
gen 14869
mp 102 307 14870
intro 14871
dne 14872
intro 14873
intro 14874
gen 14875
gen 14876
mp 191 14823 14877
intro 14878
imp 187 89
= 8 151
imp 14881 89
all 14882
imp 14883 89
imp 14880 14884
all 14885
imp 181 14886
all 14887
imp 97 89
imp 196 89
all 14890
imp 14891 89
imp 14889 14892
all 14893
ind 181
spec 97 1 307
mp 97 307 14896
intro 14897
dne 14898
intro 14899
gen 14900
mp 14894 14895 14901
= 25 222
imp 14903 89
all 14904
imp 14905 89
= 8 11824
imp 14907 89
all 14908
imp 14909 89
= 8 107
imp 14911 89
all 14912
imp 14913 89
spec 158 1 307
spec 157 17 14915
imp 116 89
spec 14460 1 307
= 14790 6
imp 14919 89
all 14920
imp 14921 89
imp 14374 14922
spec 158 17 307
spec 14923 1 14924
mp 116 14925 307
subst 14798 168 5 14838 14926
mp 14783 307 14927
intro 14928
mp 14917 14918 14929
mp 14914 14916 14930
subst 14910 168 5 14838 14931
mp 14906 307 14932
intro 14933
gen 14934
mp 171 14825 14935
intro 14936
dne 14937
mp 14884 307 14938
intro 14939
= 8 222
imp 14941 89
all 14942
imp 14943 89
spec 97 6 307
subst 14944 0 1 14535 14945
mp 14884 307 14946
intro 14947
mp 167 14940 14948
intro 14949
dne 14950
intro 14951
gen 14952
intro 14953
gen 14954
mp 14888 14902 14955
mp 182 14879 14956
intro 14957
imp 14740 89
= 6 168
imp 14960 89
all 14961
imp 14962 89
imp 14959 14963
imp 173 14964
all 14965
imp 14745 89
= 0 168
imp 14968 89
all 14969
imp 14970 89
imp 14967 14971
ind 173
mp 14745 307 14749
intro 14974
dne 14975
intro 14976
mp 14972 14973 14977
= 168 168
spec 14961 1 307
refl 168
law 14981
mp 14979 14980 14982
intro 14983
intro 14984
intro 14985
gen 14986
mp 14966 14978 14987
mp 174 14958 14988
intro 14989
nz 1
law 14991
= 14738 13424
+ 1 6
= 14994 13422
= 6 0
imp 14995 14996
+ 1 151
= 14998 13
= 151 5
imp 14999 15000
all 15001
spec 46 168 307
spec 15002 0 15003
spec 14997 5 15004
= 14757 1
+ 151 5
= 15007 1
= 1 12487
refl 13424
law 15010
subst 15009 13424 5 14015 15011
subst 15008 5 13424 15012 307
+ 51 13
= 1 15007
+ 12459 5
= 15016 1
+ 51 18
= 15018 11892
refl 12046
law 15020
subst 15019 8 13 12911 15021
= 12460 12464
spec 12048 5 12049
spec 15023 1 15024
subst 15017 12046 15014 15022 15025
= 15007 13
refl 7
law 15028
subst 15027 6 12044 14025 15029
subst 15008 12045 15014 15026 15030
subst 15015 7 15014 15031 15029
+ 5 11892
+ 17 12044
= 15034 1
+ 17 11892
= 15036 12464
spec 12200 51 12201
spec 15037 1 15038
subst 15035 12046 15014 15022 15039
= 14757 25
subst 15041 168 11892 13438 14762
subst 15006 15033 15014 15040 15042
subst 15006 15014 7 15032 15043
subst 15006 7 13424 15013 15044
mp 14993 15005 15045
mp 14740 14992 15046
mp 89 307 15047
intro 15048
gen 15049
mp 162 307 15050
intro 15051
dne 15052
intro 15053
gen 15054
mp 165 14990 15055
intro 15056
= 223 151
imp 15058 89
all 15059
imp 15060 89
spec 15059 1 307
= 11840 168
= 1 141
refl 25
law 15065
subst 15064 25 5 307 15066
subst 14483 5 25 15067 14506
s 25
s 141
= 1 15070
= 15070 1
+ 42 51
+ 12070 51
= 15074 1
+ 1 12459
= 15033 12046
spec 34 1 307
spec 33 51 15078
spec 15077 17 15079
+ 1 12482
+ 5 12484
= 15082 8
refl 15081
law 15084
subst 15083 12482 12459 12483 15085
spec 12155 51 12156
subst 15075 15081 15076 15086 15087
subst 15075 15076 12067 15080 15088
s 42
= 1 15074
+ 42 0
s 15092
+ 12070 0
s 15094
= 15095 168
add0 42
law 15097
refl 15093
law 15099
subst 15096 15092 42 15098 15100
addS 42 0
law 15102
subst 15075 15093 15090 15101 15103
refl 15073
law 15105
subst 15091 15073 15090 15104 15106
= 15070 168
refl 15069
law 15109
subst 15108 25 42 12470 15110
subst 15072 15090 15073 15107 15111
subst 15072 15073 12067 15089 15112
subst 15071 15069 12067 15113 15110
subst 12458 12067 15069 15114 12505
subst 15063 25 5 15068 15115
mp 153 15062 15116
intro 15117
mp 15061 307 15118
intro 15119
gen 15120
mp 102 307 15121
intro 15122
dne 15123
intro 15124
gen 15125
gen 15126
mp 159 15057 15127
intro 15128
spec 125 1 307
+ 108 5
= 15131 18
= 299 108
= 298 107
imp 15133 15134
= 9389 8
= 434 5
imp 15136 15137
all 15138
spec 40 108 307
spec 15139 17 15140
spec 15135 5 15141
+ 298 17
= 15143 1
+ 1 12070
+ 14831 5
= 1 15146
= 15146 1
+ 17 122
+ 15149 5
= 15150 1
+ 5 12467
spec 12200 1 12201
spec 32 107 15153
+ 17 298
= 15155 25
refl 12154
law 15157
subst 15156 108 12467 13402 15158
+ 15149 1
+ 17 123
= 15160 15161
spec 11994 107 11995
spec 15162 1 15163
subst 15151 12154 15152 15159 15164
subst 15151 15152 15145 15154 15165
= 15146 13
spec 3836 5 3837
refl 142
law 15169
subst 15167 141 12070 15168 15170
subst 15148 12153 15145 15166 15171
subst 15147 142 15145 15172 15170
+ 12467 5
+ 3613 17
= 15175 1
+ 1 141
+ 5 14831
= 15178 8
refl 15177
law 15180
subst 15179 141 12070 15168 15181
+ 3613 1
= 15183 12117
spec 22 107 7087
spec 15184 5 15185
subst 15176 15177 15145 15182 15186
= 15143 42
refl 15131
law 15189
subst 15188 108 12467 13402 15190
subst 15144 15174 15145 15187 15191
subst 15144 15145 142 15173 15192
subst 15144 142 18 307 15193
mp 15132 15142 15194
mp 109 15130 15195
intro 15196
mp 127 307 15197
intro 15198
gen 15199
mp 145 307 15200
intro 15201
dne 15202
intro 15203
gen 15204
gen 15205
gen 15206
mp 150 15129 15207
intro 15208
+ 11793 1
= 15210 128
imp 15211 89
all 15212
imp 15213 89
+ 11806 1
= 15215 11793
imp 15216 89
all 15217
imp 15218 89
+ 229 3764
+ 11793 15220
= 15221 128
spec 15217 15220 307
+ 228 64
+ 11806 15224
= 15225 11816
+ 271 17
= 1 15227
refl 13820
law 15229
subst 15228 13820 122 307 15230
subst 9567 122 13820 15231 9575
* 15227 5
+ 228 15233
+ 11806 15234
* 15227 1
= 15235 15236
= 15235 1
+ 229 11877
+ 12056 15239
+ 64 15240
* 13820 108
* 15227 298
= 1 15243
= 15243 1
+ 5 274
* 15246 12467
+ 17 271
* 15248 3613
= 15249 1
+ 12056 11877
+ 13364 15251
+ 5374 11947
+ 13126 15253
= 15254 1
+ 229 15251
+ 64 15256
+ 228 15253
+ 11853 15258
= 15259 11905
+ 5374 1
+ 228 15261
+ 5374 13343
= 15262 15263
spec 14089 12056 14090
spec 15264 11877 15265
refl 15257
law 15267
subst 15260 15256 15240 15266 15268
+ 13126 1
= 15270 14087
spec 12024 229 12025
spec 15271 15251 15272
subst 15255 15257 15241 15269 15273
* 274 12467
+ 13367 15275
* 271 3613
+ 13369 15277
= 15278 1
+ 13364 15275
+ 13126 15277
= 15281 15270
= 15277 1
+ 3640 11793
+ 356 11806
= 15285 1
+ 12056 11793
+ 5374 11806
= 15288 15261
spec 5343 107 5344
refl 15287
law 15291
subst 15289 11793 11877 15290 15292
+ 1 11806
= 15285 15294
spec 5343 1 5344
refl 15284
law 15297
subst 15295 3640 12056 15296 15298
subst 15286 15287 15251 15293 15299
* 278 8
* 278 5
+ 15302 5239
= 15301 15303
all 15304
spec 74 274 307
spec 15305 1 15306
spec 3646 107 15307
subst 15283 15284 15251 15300 15308
refl 15280
law 15310
subst 15282 15275 15251 15309 15311
+ 1 15277
= 15278 15313
refl 15276
law 15315
subst 15314 13367 13364 13384 15316
subst 15279 15280 15252 15312 15317
* 15248 1
+ 70 3644
= 15319 15320
spec 3677 274 3678
spec 15321 12467 15322
subst 15250 15276 15252 15318 15323
subst 15250 15252 15241 15274 15324
* 15246 108
* 15248 298
= 15327 15319
refl 15326
law 15329
subst 15328 108 12467 13402 15330
* 1 298
= 15243 15332
+ 1 271
= 12264 15334
spec 15 274 307
spec 15335 5 15336
refl 15242
law 15338
subst 15333 13820 15246 15337 15339
subst 15245 15326 15247 15331 15340
subst 15245 15247 15241 15325 15341
subst 15244 15242 15241 15342 15339
+ 12056 229
+ 64 15344
+ 11877 15345
+ 5374 228
+ 11853 15347
+ 11947 15348
= 15349 1
+ 11877 15344
+ 64 15351
+ 11947 15347
+ 11853 15353
= 15354 11905
= 15353 1
+ 11877 229
+ 12056 15357
+ 11947 228
+ 5374 15359
= 15360 15261
+ 1 11947
= 12731 15362
spec 15 11877 307
spec 15363 229 15364
refl 15358
law 15366
subst 15361 15357 15239 15365 15367
+ 11947 15261
+ 5374 12731
= 15369 15370
* 274 278
+ 15372 8
+ 15372 1
+ 5 15374
= 15373 15375
all 15376
spec 34 11877 307
spec 15377 12056 15378
spec 15371 229 15379
subst 15356 15358 15240 15368 15380
refl 15352
law 15382
subst 15355 15351 15240 15381 15383
+ 11947 11905
+ 11853 12731
= 15385 15386
spec 15377 64 15378
spec 15387 15344 15388
subst 15350 15352 15241 15384 15389
* 13820 1
+ 229 15391
+ 11877 15392
+ 11947 15234
= 15394 12731
= 15234 1
+ 64 12056
+ 229 15397
+ 11853 5374
+ 228 15399
= 15400 1
+ 229 12056
+ 64 15402
+ 228 5374
+ 11853 15404
= 15405 11905
= 13343 13378
spec 15 229 307
spec 15407 12056 15408
refl 15403
law 15410
subst 15406 15402 15344 15409 15411
spec 14088 12056 14091
subst 15401 15403 15345 15412 15413
= 15234 13343
= 15233 1
* 15246 1
* 15248 5
= 15418 1
+ 59 3640
+ 69 356
= 15421 1
+ 64 3640
+ 11853 356
= 15424 11905
refl 15423
law 15426
subst 15425 3640 12056 15296 15427
+ 1 356
= 15421 15429
refl 15420
law 15431
subst 15430 59 64 12348 15432
subst 15422 15423 15397 15428 15433
spec 15321 1 15322
subst 15419 15420 15397 15434 15435
= 15233 64
refl 15391
law 15438
subst 15437 13820 15246 15337 15439
subst 15416 15417 15397 15436 15440
refl 15392
law 15442
subst 15415 15391 15397 15441 15443
subst 15396 15398 15345 15414 15444
refl 15393
law 15446
subst 15395 15392 15345 15445 15447
+ 1 15234
= 15235 15449
+ 11793 15392
refl 15451
law 15452
subst 15450 11793 11877 15290 15453
subst 15238 15393 15346 15448 15454
subst 15238 15346 15241 15390 15455
subst 15238 15241 15242 15343 15456
subst 15237 108 17 13765 15457
subst 15226 13820 122 15232 15458
mp 15222 15223 15459
intro 15460
mp 15219 307 15461
intro 15462
gen 15463
mp 111 307 15464
intro 15465
dne 15466
mp 15214 307 15467
intro 15468
gen 15469
mp 126 307 15470
intro 15471
dne 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 140 15209 15479
intro 15480
= 11963 17
spec 14439 8 307
+ 274 18
= 15484 1
= 15484 13
= 1 434
refl 298
law 15488
subst 15487 298 107 307 15489
subst 11839 107 298 15490 11846
+ 1 3613
+ 434 5
= 1 15493
= 15493 1
+ 3616 5
= 15496 1
+ 5 3835
spec 32 122 15153
+ 17 13820
= 15500 25
spec 3723 1 3724
refl 12117
law 15503
subst 15501 123 3835 15502 15504
+ 3616 1
+ 17 3721
= 15506 15507
spec 11994 122 11995
spec 15508 1 15509
subst 15497 12117 15498 15505 15510
subst 15497 15498 15492 15499 15511
= 15493 13
refl 299
law 15514
subst 15513 298 3613 3725 15515
subst 15495 15183 15492 15512 15516
subst 15494 299 15492 15517 15515
+ 122 13
+ 274 12884
= 15520 1
+ 1 298
+ 5 434
= 15523 8
refl 15522
law 15525
subst 15524 298 3613 3725 15526
spec 12820 5 12821
subst 15521 15522 15492 15527 15528
= 15484 3721
refl 11963
law 15531
subst 15530 8 13 12911 15532
subst 15485 15519 15492 15529 15533
subst 15485 15492 299 15518 15534
subst 15486 298 107 15491 15535
subst 15485 108 17 13765 15536
mp 15482 15483 15537
intro 15538
mp 14441 307 15539
intro 15540
gen 15541
mp 111 307 15542
intro 15543
dne 15544
mp 14492 307 15545
intro 15546
gen 15547
mp 111 307 15548
intro 15549
dne 15550
intro 15551
intro 15552
gen 15553
gen 15554
gen 15555
mp 121 15481 15556
intro 15557
= 13424 1
spec 101 0 307
= 12487 1
subst 15561 5 1 307 14015
mp 15559 15560 15562
intro 15563
intro 15564
gen 15565
gen 15566
mp 106 15558 15567
intro 15568
spec 95 1 307
spec 3 1 307
mp 3 15570 15571
intro 15572
gen 15573
mp 98 15569 15574
intro 15575
= 13422 1
spec 90 0 307
mp 15577 15578 13428
intro 15579
gen 15580
mp 93 15576 15581
intro 15582
* 69 168
* 17 201
= 15584 15585
imp 84 15586
all 15587
* 59 0
* 5 3444
= 15589 15590
ind 84
* 69 0
= 15593 1
= 0 1
* 5 0
* 17 0
= 15597 70
= 1 15596
mul0 1
law 15600
refl 3444
law 15602
subst 15599 3444 0 15601 15603
refl 15596
law 15605
subst 15598 0 3444 15604 15606
= 1 15597
mul0 5
law 15609
subst 15608 15596 0 15610 15606
subst 15595 15596 15590 15607 15611
mul0 59
law 15613
subst 15594 0 15590 15612 15614
mp 15591 15592 15615
* 255 6
= 15617 1
+ 82 69
* 255 5
+ 15620 255
= 15621 1
+ 83 69
* 107 69
+ 15624 255
= 15625 1
+ 59 5
* 17 15627
+ 69 17
* 107 15629
= 15630 3660
= 1 213
mulS 5 1
law 15633
subst 15632 201 15627 15634 13489
refl 15628
law 15636
subst 15631 15627 201 15635 15637
= 1 15630
+ 69 1
* 107 15640
+ 15624 3660
= 15641 15642
spec 3785 59 3786
spec 15643 5 15644
subst 15639 15628 15623 15645 15637
subst 15626 15628 15585 15638 15646
+ 1 255
= 15621 15648
refl 15619
law 15650
subst 15649 82 83 307 15651
subst 15622 15623 15585 15647 15652
mulS 69 1
law 15654
subst 15618 15619 15585 15653 15655
intro 15656
gen 15657
mp 15588 15616 15658
gen 15659
gen 15660
mp 87 15583 15661
intro 15662
* 300 5
= 15664 1
* 1 18
* 5 300
= 15667 1
+ 12345 64
+ 229 11853
= 15670 1
+ 70 64
+ 130 11853
+ 130 1
= 15673 15674
spec 66 1 307
spec 65 5 15676
refl 15672
law 15678
subst 15675 64 59 15677 15679
= 15670 14242
spec 65 17 15676
refl 15669
law 15683
subst 15681 12345 70 15682 15684
subst 15671 15672 77 15680 15685
* 5 108
+ 229 59
= 15687 15688
spec 73 17 13970
spec 15689 5 15690
subst 15668 15669 77 15686 15691
* 300 1
* 1 300
= 15693 15694
spec 66 18 307
spec 15695 1 15696
subst 15665 15666 77 15692 15697
gen 15698
gen 15699
gen 15700
mp 81 15663 15701
intro 15702
* 17 14738
+ 69 200
= 15704 15705
imp 72 15706
all 15707
* 5 13422
+ 59 15596
= 15709 15710
ind 72
* 17 13424
= 15713 1
= 69 1
+ 59 0
+ 69 0
= 15717 15640
refl 15716
law 15719
subst 15718 0 15596 15611 15720
= 1 15717
add0 59
law 15723
subst 15722 15716 59 15724 15720
subst 15715 15716 15710 15721 15725
= 15713 70
refl 15709
law 15728
subst 15727 13422 1 13428 15729
subst 15714 59 15710 15726 15730
mp 15711 15712 15731
* 107 14757
= 15733 1
* 17 9
* 107 14755
= 15736 1
+ 68 17
* 107 18
+ 15739 107
= 15740 1
+ 71 17
+ 255 130
+ 15743 107
= 15744 1
+ 70 17
+ 69 15746
+ 130 107
+ 255 15748
+ 255 1
= 15749 15750
mulS 17 1
law 15752
subst 14502 200 15746 15753 13667
refl 15747
law 15755
subst 15751 15746 200 15754 15756
+ 15743 1
+ 255 15674
= 15758 15759
+ 11789 5
+ 15761 1
+ 11789 8
= 15762 15763
all 15764
spec 23 69 307
spec 15765 70 15766
spec 15760 17 15767
subst 15745 15747 15705 15757 15768
= 15740 12467
refl 15738
law 15771
subst 15770 68 71 307 15772
subst 15741 15742 15705 15769 15773
mulS 17 8
law 15775
subst 15737 15738 15705 15774 15776
= 15733 3660
refl 15704
law 15779
subst 15778 14738 9 14760 15780
subst 15734 15735 15705 15777 15781
intro 15782
gen 15783
mp 15708 15732 15784
gen 15785
gen 15786
mp 75 15703 15787
intro 15788
* 168 5
= 201 15790
imp 65 15791
all 15792
= 3444 48
ind 65
= 15596 1
* 0 5
= 1 15797
spec 49 1 307
refl 48
law 15800
subst 15798 48 0 15799 15801
subst 15796 0 48 15802 15601
mp 15794 15795 15803
= 15629 1
* 6 17
= 1 15806
spec 62 1 307
spec 61 5 15808
refl 15790
law 15810
subst 15807 15790 12568 15809 15811
= 15629 42
refl 15627
law 15814
subst 15813 59 64 307 15815
subst 15805 12568 15790 15812 15816
subst 13466 15627 15790 15817 15634
intro 15818
gen 15819
mp 15793 15804 15820
gen 15821
mp 67 15789 15822
intro 15823
* 6 168
+ 201 168
= 15825 15826
imp 61 15827
all 15828
* 168 0
+ 3444 0
= 15830 15831
ind 61
* 6 0
= 15834 1
+ 15596 0
= 1 15836
add0 3444
law 15838
refl 15831
law 15840
subst 15837 15831 3444 15839 15841
subst 15595 3444 15831 15842 15604
mul0 168
law 15844
subst 15835 0 15831 15843 15845
mp 15832 15833 15846
* 151 6
= 15848 1
+ 58 6
* 151 5
+ 15851 151
= 15852 1
+ 60 6
+ 69 5
+ 15855 151
= 15856 1
+ 60 5
s 15858
+ 15855 17
s 15860
= 15861 1
+ 15627 1
s 15863
+ 15629 5
s 15865
= 15866 1
+ 15627 168
+ 15629 6
= 15869 14994
refl 15868
law 15871
subst 15870 15627 201 15635 15872
= 1 15869
addS 15627 1
law 15875
subst 15874 15868 15864 15876 15872
subst 15867 15868 15826 15873 15877
= 15861 168
+ 15855 1
+ 15640 5
= 15880 15881
+ 255 5
+ 15883 1
+ 15750 5
= 15884 15885
all 15886
spec 29 59 307
spec 15887 1 15888
spec 15882 5 15889
refl 15859
law 15891
subst 15879 15858 15863 15890 15892
subst 15862 15864 15826 15878 15893
addS 60 5
law 15895
subst 15857 15859 15826 15894 15896
= 15852 14998
refl 15850
law 15899
subst 15898 58 60 307 15900
subst 15853 15854 15826 15897 15901
mulS 6 1
law 15903
subst 15849 15850 15826 15902 15904
intro 15905
gen 15906
mp 15829 15847 15907
gen 15908
mp 63 15824 15909
intro 15910
* 51 168
= 15912 168
imp 56 15913
all 15914
* 51 0
= 15916 0
ind 56
mul0 51
law 15919
mp 15917 15918 15920
* 51 6
= 15922 1
+ 55 51
+ 12397 51
= 15925 1
+ 55 0
s 15927
+ 12397 0
s 15929
= 15930 1
s 55
s 12397
= 15933 168
refl 15932
law 15935
subst 15934 55 1 307 15936
= 15930 168
add0 55
law 15939
refl 15928
law 15941
subst 15938 15927 55 15940 15942
subst 15931 15932 168 15937 15943
addS 55 0
law 15945
subst 15926 15928 168 15944 15946
mulS 51 1
law 15948
subst 15923 15924 168 15947 15949
intro 15950
gen 15951
mp 15915 15921 15952
mp 57 15911 15953
intro 15954
= 3864 1
+ 3444 1
+ 15596 5
= 15958 1
= 15958 13
refl 15957
law 15961
subst 15960 3444 0 15601 15962
subst 15959 2 1 15571 15963
mulS 1 0
law 15965
subst 15956 15957 1 15964 15966
gen 15967
mp 54 15955 15968
intro 15969
* 0 168
= 15971 0
imp 49 15972
all 15973
* 0 0
= 15975 0
ind 49
mul0 0
law 15978
mp 15976 15977 15979
* 0 6
= 15981 1
+ 48 0
+ 15797 0
= 15984 1
add0 48
law 15986
subst 15985 48 0 307 15987
mulS 0 1
law 15989
subst 15982 15983 0 15988 15990
intro 15991
gen 15992
mp 15974 15980 15993
mp 50 15970 15994
intro 15995
= 108 25
imp 15997 14380
= 123 8
imp 15999 14384
all 16000
spec 40 17 307
spec 16001 5 16002
spec 15998 1 16003
= 141 1
= 12070 1
spec 14 5 13417
subst 16006 13 8 16007 307
subst 16005 42 8 16008 12470
mp 36 16004 16009
intro 16010
gen 16011
gen 16012
gen 16013
mp 47 15996 16014
intro 16015
+ 17 168
= 16017 14738
imp 16018 37
imp 38 16019
all 16020
= 13424 13422
imp 16022 99
ind 38
subst 15561 13422 1 13428 307
subst 14805 13424 1 16025 15012
intro 16026
mp 16023 16024 16027
= 15069 9
inj 25 8
law 16030
+ 107 6
= 16032 1
subst 16033 14738 9 14760 307
= 1 16032
addS 17 1
law 16036
refl 16017
law 16038
subst 16035 16017 15069 16037 16039
subst 15072 16017 9 16034 16040
mp 16029 16031 16041
mp 36 307 16042
intro 16043
intro 16044
gen 16045
mp 16021 16028 16046
gen 16047
gen 16048
mp 41 16016 16049
intro 16050
+ 107 18
= 16052 1
+ 300 5
= 16054 1
+ 3737 1
= 16056 12127
spec 11994 17 11995
spec 16057 1 16058
= 16054 13
spec 12468 5 12469
refl 19
law 16062
subst 16060 18 12884 16061 16063
subst 16055 12898 31 16059 16064
= 1 16054
+ 300 1
= 16067 12126
spec 11965 5 11966
spec 16068 1 16069
subst 16066 19 20 16070 16063
subst 16053 19 31 16065 16071
gen 16072
gen 16073
gen 16074
mp 35 16051 16075
intro 16076
+ 17 13
+ 141 17
= 1 16079
spec 11965 1 11966
spec 11993 5 16081
refl 26
law 16083
subst 16080 26 16078 16082 16084
= 16052 108
refl 20
law 16087
subst 16086 8 13 12911 16088
subst 16053 16078 26 16085 16089
subst 16055 20 26 16090 16070
gen 16091
gen 16092
gen 16093
mp 30 16077 16094
intro 16095
+ 18 168
+ 17 14738
= 16097 16098
imp 21 16099
all 16100
+ 8 0
+ 5 13422
= 16102 16103
ind 21
+ 18 0
= 16106 1
= 18 25
= 1 13424
refl 13422
law 16110
subst 16109 13422 1 13428 16111
refl 8
law 16113
subst 16108 1 13422 16112 16114
add0 8
law 16116
subst 16107 8 16103 16115 16117
mp 16104 16105 16118
+ 300 6
= 16120 1
s 19
s 16054
= 16123 1
s 20
s 16052
= 16126 1
+ 17 9
+ 107 14755
= 16129 108
refl 16128
law 16131
subst 16130 9 14738 14763 16132
= 1 16129
addS 17 8
law 16135
subst 16134 16128 16125 16136 16132
subst 16127 16128 16098 16133 16137
= 16123 168
refl 16122
law 16140
subst 16139 19 20 307 16141
subst 16124 16125 16098 16138 16142
addS 18 1
law 16144
subst 16121 16122 16098 16143 16145
intro 16146
gen 16147
mp 16101 16119 16148
gen 16149
gen 16150
mp 24 16096 16151
intro 16152
+ 168 5
= 14738 16154
imp 14 16155
all 16156
= 13422 2
ind 14
+ 0 5
= 1 16160
refl 2
law 16162
subst 16161 2 1 15571 16163
subst 15559 1 2 16164 13428
mp 16158 16159 16165
s 13
+ 6 17
= 1 16168
spec 11 1 307
spec 10 5 16170
refl 16154
law 16172
subst 16169 16154 16167 16171 16173
= 14755 168
refl 9
law 16176
subst 16175 8 13 307 16177
subst 14756 16167 16154 16174 16178
subst 15006 9 16154 16179 14760
intro 16180
gen 16181
mp 16157 16166 16182
gen 16183
mp 16 16153 16184
intro 16185
+ 6 168
s 14738
= 16187 16188
imp 10 16189
all 16190
+ 168 0
= 16192 13423
ind 10
+ 6 0
= 16195 1
subst 14960 1 13422 16112 14982
add0 168
law 16198
subst 16196 168 13423 16197 16199
mp 16193 16194 16200
+ 151 6
= 16202 1
s 7
s 15007
= 16205 1
s 9
s 14755
= 16208 168
refl 16207
law 16210
subst 16209 9 14738 14763 16211
= 16205 168
refl 16204
law 16214
subst 16213 7 9 307 16215
subst 16206 16207 16188 16212 16216
addS 6 1
law 16218
subst 16203 16204 16188 16217 16219
intro 16220
gen 16221
mp 16191 16201 16222
gen 16223
mp 12 16186 16224
intro 16225
+ 0 168
= 16227 168
imp 3 16228
all 16229
+ 0 0
= 16231 0
ind 3
add0 0
law 16234
mp 16232 16233 16235
+ 0 6
= 16237 1
s 2
s 16160
= 16240 168
refl 16239
law 16242
subst 16241 2 1 307 16243
addS 0 1
law 16245
subst 16238 16239 168 16244 16246
intro 16247
gen 16248
mp 16230 16236 16249
mp 4 16226 16250"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (0 + n3)) + n12) = (0 + n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (0 + n7)) + n12) = (0 + n6)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False)) → ((((∀ n12 : Nat, ((((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False) → ((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (0 + n3)) + n12) = (0 + n2))) → ((∃ n12 : Nat, (((Nat.succ (0 + n7)) + n12) = (0 + n6))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))))) ∧ ((∃ n12 : Nat, (((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3))))) → (∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))))))))))))))))))))) :=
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
