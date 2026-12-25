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
  peanis_table% "v n4
z
+ 0 1
s 2
v n0
+ 3 4
v n3
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n5
v n2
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
v n8
+ 25 15
+ 26 4
v n7
+ 28 14
= 27 29
imp 30 9
all 31
imp 32 9
v n6
* 6 25
* 0 28
+ 35 36
+ 34 37
+ 38 4
* 0 25
* 6 28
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
v n6
v n8
* 103 283
v n7
* 118 285
+ 284 286
+ 282 287
+ 288 1
v n5
* 118 283
* 103 285
+ 291 292
+ 290 293
= 289 294
imp 295 80
all 296
imp 297 80
+ 283 5
+ 299 1
+ 285 17
= 300 301
imp 302 80
all 303
imp 304 80
imp 298 305
imp 305 298
hyp
* 299 103
* 301 118
+ 309 310
+ 311 1
* 301 103
* 299 118
+ 313 314
= 312 315
imp 316 80
all 317
imp 318 80
v n9
* 118 320
* 290 283
+ 321 322
+ 285 323
+ 324 1
* 290 320
+ 326 291
+ 282 327
= 325 328
imp 329 80
all 330
imp 331 80
spec 330 1 308
* 103 17
* 118 5
+ 334 335
+ 282 336
* 337 51
+ 124 126
+ 290 339
* 340 0
+ 338 341
* 312 51
* 315 0
+ 343 344
+ 342 345
* 340 51
* 337 0
+ 347 348
* 315 51
* 312 0
+ 350 351
+ 349 352
= 346 353
+ 289 353
+ 294 353
= 355 356
+ 324 5
+ 358 1
+ 328 1
= 359 360
= 358 328
imp 361 362
v n10
* 290 364
* 282 320
+ 365 366
+ 283 367
+ 368 17
+ 369 1
= 370 8
= 369 5
imp 371 372
all 373
spec 40 289 308
spec 374 294 375
spec 363 353 376
mp 357 377 308
intro 378
* 290 103
+ 380 124
+ 282 381
* 382 51
* 118 103
* 290 17
+ 384 385
+ 285 386
* 387 0
+ 383 388
+ 283 103
* 390 118
+ 320 17
* 392 290
+ 391 393
* 394 51
* 392 118
* 390 290
+ 396 397
+ 398 5
* 399 0
+ 395 400
+ 389 401
+ 358 402
= 403 1
+ 294 346
+ 328 402
= 360 406
* 387 51
* 382 0
+ 408 409
* 399 51
* 394 0
+ 411 412
+ 410 413
= 1 414
refl 346
law 416
subst 415 346 353 308 417
refl 356
law 419
subst 407 353 346 418 420
+ 290 282
+ 291 422
+ 286 423
+ 284 424
+ 292 425
+ 242 426
+ 246 427
+ 245 428
+ 223 429
+ 1 430
+ 328 414
= 1 432
= 432 1
+ 291 290
+ 292 435
+ 286 282
+ 284 437
+ 242 438
+ 246 439
+ 245 440
+ 223 441
+ 1 442
+ 436 443
+ 326 282
+ 291 445
* 17 290
* 103 118
* 103 290
+ 322 285
+ 321 450
+ 449 451
+ 448 452
+ 447 453
+ 242 454
+ 5 455
+ 446 456
= 457 1
+ 242 425
+ 246 459
+ 245 460
+ 223 461
+ 1 462
+ 292 463
+ 282 285
+ 326 465
+ 322 466
+ 321 467
+ 449 468
+ 448 469
+ 447 470
+ 242 471
+ 5 472
+ 291 473
= 474 1
+ 292 462
+ 1 476
+ 291 472
+ 5 478
= 479 8
= 478 1
+ 292 461
+ 223 482
+ 291 471
+ 242 484
+ 242 1
= 485 486
= 484 1
+ 292 460
+ 245 489
+ 291 470
+ 447 491
+ 447 1
= 492 493
= 491 1
+ 292 459
+ 246 496
+ 291 469
+ 448 498
+ 448 1
= 499 500
+ 449 1
+ 291 502
+ 291 1
+ 449 504
= 503 505
+ 326 8
+ 326 1
+ 5 508
= 507 509
all 510
spec 34 292 308
spec 511 242 512
spec 506 425 513
refl 497
law 515
subst 501 496 427 514 516
+ 291 500
+ 448 504
= 518 519
spec 511 246 512
spec 520 459 521
subst 495 497 428 517 522
refl 490
law 524
subst 494 489 428 523 525
+ 291 493
+ 447 504
= 527 528
spec 511 245 512
spec 529 460 530
subst 488 490 429 526 531
refl 483
law 533
subst 487 482 429 532 534
+ 291 486
+ 242 504
= 536 537
spec 511 223 512
spec 538 461 539
subst 481 483 430 535 540
refl 477
law 542
subst 480 476 430 541 543
+ 291 8
+ 5 504
= 545 546
spec 511 1 512
spec 547 462 548
subst 475 477 431 544 549
+ 435 443
+ 292 551
+ 445 456
+ 291 553
= 554 504
= 553 1
+ 286 422
+ 284 557
+ 242 558
+ 246 559
+ 245 560
+ 223 561
+ 1 562
+ 291 563
+ 322 465
+ 321 565
+ 449 566
+ 448 567
+ 447 568
+ 242 569
+ 5 570
+ 326 571
= 572 1
+ 291 562
+ 1 574
+ 326 570
+ 5 576
= 577 8
= 576 1
+ 291 561
+ 223 580
+ 326 569
+ 242 582
= 583 486
= 582 1
+ 291 560
+ 245 586
+ 326 568
+ 447 588
= 589 493
= 588 1
+ 291 559
+ 246 592
+ 326 567
+ 448 594
= 595 500
= 594 1
+ 291 558
+ 242 598
+ 326 566
+ 449 600
= 601 502
= 600 1
+ 291 557
+ 284 604
+ 326 565
+ 321 606
+ 321 1
= 607 608
+ 322 1
+ 326 610
+ 322 508
= 611 612
* 282 364
+ 614 8
+ 614 1
+ 5 616
= 615 617
all 618
spec 34 291 308
spec 619 286 620
spec 613 422 621
refl 605
law 623
subst 609 604 424 622 624
+ 326 608
+ 321 508
= 626 627
spec 619 284 620
spec 628 557 629
subst 603 605 425 625 630
refl 599
law 632
subst 602 598 425 631 633
+ 326 502
+ 449 508
= 635 636
spec 619 242 620
spec 637 558 638
subst 597 599 459 634 639
refl 593
law 641
subst 596 592 459 640 642
+ 326 500
+ 448 508
= 644 645
spec 619 246 620
spec 646 559 647
subst 591 593 460 643 648
refl 587
law 650
subst 590 586 460 649 651
+ 326 493
+ 447 508
= 653 654
spec 619 245 620
spec 655 560 656
subst 585 587 461 652 657
refl 581
law 659
subst 584 580 461 658 660
+ 326 486
+ 242 508
= 662 663
spec 619 223 620
spec 664 561 665
subst 579 581 462 661 666
refl 575
law 668
subst 578 574 462 667 669
spec 619 1 620
spec 510 562 671
subst 573 575 463 670 672
+ 290 443
+ 291 674
+ 282 456
+ 326 676
= 677 508
= 676 1
+ 290 442
+ 1 680
+ 282 455
+ 5 682
= 683 8
= 682 1
+ 290 441
+ 223 686
+ 282 454
+ 242 688
= 689 486
= 688 1
+ 290 440
+ 245 692
+ 282 453
+ 447 694
= 695 493
= 694 1
+ 290 439
+ 246 698
+ 282 452
+ 448 700
= 701 500
= 700 1
+ 290 438
+ 242 704
+ 282 451
+ 449 706
= 707 502
= 706 1
+ 290 437
+ 284 710
+ 282 450
+ 321 712
= 713 608
+ 282 610
+ 282 1
+ 322 716
= 715 717
+ 285 8
+ 285 1
+ 5 720
= 719 721
all 722
spec 34 290 308
spec 723 286 724
spec 718 282 725
refl 711
law 727
subst 714 710 557 726 728
+ 282 608
+ 321 716
= 730 731
spec 723 284 724
spec 732 437 733
subst 709 711 558 729 734
refl 705
law 736
subst 708 704 558 735 737
+ 282 502
+ 449 716
= 739 740
spec 723 242 724
spec 741 438 742
subst 703 705 559 738 743
refl 699
law 745
subst 702 698 559 744 746
+ 282 500
+ 448 716
= 748 749
spec 723 246 724
spec 750 439 751
subst 697 699 560 747 752
refl 693
law 754
subst 696 692 560 753 755
+ 282 493
+ 447 716
= 757 758
spec 723 245 724
spec 759 440 760
subst 691 693 561 756 761
refl 687
law 763
subst 690 686 561 762 764
+ 282 486
+ 242 716
= 766 767
spec 723 223 724
spec 768 441 769
subst 685 687 562 765 770
refl 681
law 772
subst 684 680 562 771 773
+ 282 8
+ 5 716
= 775 776
spec 723 1 724
spec 777 442 778
subst 679 681 563 774 779
refl 675
law 781
subst 678 674 563 780 782
+ 445 1
+ 326 716
= 784 785
+ 614 5
+ 787 1
= 788 615
all 789
spec 23 291 308
spec 790 290 791
spec 786 443 792
subst 556 675 564 783 793
subst 556 564 463 673 794
refl 552
law 796
subst 555 551 463 795 797
+ 446 1
+ 291 784
= 799 800
+ 326 5
+ 802 1
= 803 507
all 804
spec 23 292 308
spec 805 435 806
spec 801 443 807
subst 458 552 464 798 808
subst 458 464 431 550 809
+ 436 346
+ 446 414
= 812 799
= 414 1
+ 246 282
+ 245 815
+ 242 287
+ 223 817
+ 1 818
+ 816 819
+ 448 285
+ 447 821
+ 449 323
+ 242 823
+ 5 824
+ 822 825
= 826 1
+ 223 440
+ 1 828
+ 245 829
+ 242 453
+ 5 831
+ 447 832
= 833 1
+ 245 828
+ 1 835
+ 447 831
+ 5 837
= 838 8
+ 447 486
+ 242 493
= 840 841
* 103 282
+ 843 8
+ 843 1
+ 5 845
= 844 846
all 847
spec 34 245 308
spec 848 223 849
spec 842 440 850
refl 836
law 852
subst 839 835 442 851 853
+ 447 8
+ 5 493
= 855 856
spec 848 1 849
spec 857 828 858
subst 834 836 443 854 859
+ 815 819
+ 245 861
+ 821 825
+ 447 863
= 864 493
= 863 1
+ 223 439
+ 1 867
+ 246 868
+ 242 452
+ 5 870
+ 448 871
= 872 1
+ 246 867
+ 1 874
+ 448 870
+ 5 876
= 877 8
+ 448 486
+ 242 500
= 879 880
* 118 290
+ 882 8
+ 882 1
+ 5 884
= 883 885
all 886
spec 34 246 308
spec 887 223 888
spec 881 439 889
refl 875
law 891
subst 878 874 828 890 892
+ 448 8
+ 5 500
= 894 895
spec 887 1 888
spec 896 867 897
subst 873 875 829 893 898
+ 282 819
+ 246 900
+ 285 825
+ 448 902
= 903 500
= 902 1
+ 282 818
+ 1 906
+ 285 824
+ 5 908
= 909 8
= 908 1
+ 282 817
+ 223 912
+ 285 823
+ 242 914
= 915 486
= 914 1
+ 242 288
+ 449 324
= 919 502
= 324 1
+ 282 286
+ 284 922
+ 285 322
+ 321 924
= 925 608
+ 1 285
= 720 927
spec 15 282 308
spec 928 286 929
refl 923
law 931
subst 926 922 437 930 932
+ 285 608
+ 321 720
= 934 935
+ 283 8
+ 283 1
+ 5 938
= 937 939
all 940
spec 34 282 308
spec 941 284 942
spec 936 286 943
subst 921 923 438 933 944
refl 918
law 946
subst 920 288 438 945 947
+ 285 502
+ 449 720
= 949 950
spec 941 242 942
spec 951 287 952
subst 917 918 439 948 953
refl 913
law 955
subst 916 912 439 954 956
+ 285 486
+ 242 720
= 958 959
spec 941 223 942
spec 960 817 961
subst 911 913 867 957 962
refl 907
law 964
subst 910 906 867 963 965
spec 941 1 942
spec 722 818 967
subst 905 907 868 966 968
refl 901
law 970
subst 904 900 868 969 971
+ 821 1
+ 448 720
= 973 974
+ 882 5
+ 976 1
= 977 883
all 978
spec 23 246 308
spec 979 282 980
spec 975 819 981
subst 866 901 869 972 982
subst 866 869 829 899 983
refl 862
law 985
subst 865 861 829 984 986
+ 822 1
+ 447 973
= 988 989
+ 843 5
+ 991 1
= 992 844
all 993
spec 23 245 308
spec 994 815 995
spec 990 819 996
subst 827 862 830 987 997
subst 827 830 443 860 998
+ 816 345
+ 822 413
= 1001 988
= 413 1
+ 819 0
add0 819
law 1005
+ 819 344
+ 825 412
+ 825 1
= 1008 1009
= 412 1
+ 292 291
+ 246 1012
+ 245 1013
* 1014 0
mul0 1014
law 1016
* 1 0
= 412 1018
= 394 1
+ 246 292
+ 245 291
+ 1021 1022
+ 448 291
+ 447 326
+ 1024 1025
= 1026 1
+ 245 1012
+ 246 1028
+ 448 493
+ 447 500
= 1030 1031
spec 887 245 888
spec 1032 1012 1033
+ 292 1022
+ 246 1035
+ 291 1025
+ 448 1037
= 1038 500
spec 529 291 530
refl 1036
law 1041
subst 1039 1035 1028 1040 1042
+ 1024 1
= 1044 519
spec 979 292 980
spec 1045 1022 1046
subst 1027 1036 1029 1043 1047
subst 1027 1029 1014 1034 1048
+ 1021 314
+ 1024 393
= 1051 1044
= 393 1
+ 5 283
* 1054 118
+ 17 320
* 1056 290
= 1057 1
* 283 118
+ 245 1059
* 320 290
+ 447 1061
= 1062 493
* 320 1
* 1 320
= 1064 1065
spec 63 283 308
spec 1066 118 1067
refl 1060
law 1069
subst 1063 1059 291 1068 1070
* 1056 1
+ 67 1064
= 1072 1073
* 137 1
* 103 1
+ 1076 56
= 1075 1077
all 1078
spec 77 5 308
spec 1079 283 1080
spec 1074 118 1081
subst 1058 1060 1022 1071 1082
* 1 290
= 393 1084
+ 320 1
+ 1 320
= 1086 1087
spec 15 283 308
spec 1088 5 1089
refl 314
law 1091
subst 1085 299 1054 1090 1092
subst 1053 1055 1022 1083 1093
refl 1050
law 1095
subst 1052 314 1022 1094 1096
+ 1 393
= 394 1098
= 391 1
+ 17 285
* 1101 103
+ 103 283
* 1103 118
= 1104 1
* 285 103
+ 246 1106
+ 448 1059
= 1108 500
* 283 1
* 1 283
= 1110 1111
spec 63 285 308
spec 1112 103 1113
refl 1107
law 1115
subst 1109 1106 292 1114 1116
* 1103 1
+ 1076 1110
= 1118 1119
+ 118 5
* 1121 1
* 118 1
+ 1123 56
= 1122 1124
all 1125
spec 77 17 308
spec 1126 285 1127
spec 1120 103 1128
subst 1105 1107 1021 1117 1129
* 1 118
= 391 1131
+ 1 283
= 938 1133
spec 15 285 308
spec 1134 17 1135
refl 313
law 1137
subst 1132 301 1101 1136 1138
subst 1100 1102 1021 1130 1139
refl 315
law 1141
subst 1099 313 1021 1140 1142
subst 1020 1050 1023 1097 1143
subst 1020 1023 1014 1049 1144
refl 344
law 1146
subst 1019 315 1014 1145 1147
subst 1011 1015 0 1017 1148
refl 1007
law 1150
subst 1010 344 0 1149 1151
+ 1 412
= 413 1153
= 411 1
* 819 51
* 825 51
= 1157 1
* 818 51
+ 52 1159
* 5 51
* 824 51
+ 1161 1162
= 1163 1
+ 1 1159
+ 5 1162
= 1166 8
= 1162 1
* 223 51
* 817 51
+ 1169 1170
* 242 51
* 823 51
+ 1172 1173
= 1174 1
+ 223 1170
+ 242 1173
= 1177 486
= 1173 1
* 287 51
+ 1172 1180
* 449 51
* 323 51
+ 1182 1183
= 1184 1
+ 242 1180
+ 449 1183
= 1187 502
= 1183 1
* 284 51
* 286 51
+ 1190 1191
* 321 51
* 322 51
+ 1193 1194
= 1195 1
+ 284 1191
+ 321 1194
= 1198 608
spec 53 286 308
refl 1197
law 1201
subst 1199 1191 286 1200 1202
+ 1 1194
= 1195 1204
spec 53 284 308
refl 1192
law 1207
subst 1205 1190 284 1206 1208
subst 1196 1197 287 1203 1209
* 323 1
* 321 1
* 322 1
+ 1212 1213
= 1211 1214
+ 365 5
* 1216 1
* 365 1
+ 1218 56
= 1217 1219
all 1220
spec 77 284 308
spec 1221 286 1222
spec 1215 51 1223
subst 1189 1192 287 1210 1224
refl 1186
law 1226
subst 1188 1180 287 1225 1227
+ 1 1183
= 1184 1229
spec 53 242 308
refl 1181
law 1232
subst 1230 1172 242 1231 1233
subst 1185 1186 817 1228 1234
* 823 1
* 449 1
+ 1237 1211
= 1236 1238
* 118 282
+ 1240 5
* 1241 1
* 1240 1
+ 1243 56
= 1242 1244
all 1245
spec 77 242 308
spec 1246 287 1247
spec 1239 51 1248
subst 1179 1181 817 1235 1249
refl 1176
law 1251
subst 1178 1170 817 1250 1252
+ 1 1173
= 1174 1254
spec 53 223 308
refl 1171
law 1257
subst 1255 1169 223 1256 1258
subst 1175 1176 818 1253 1259
* 824 1
* 242 1
+ 1262 1236
= 1261 1263
+ 449 5
* 1265 1
+ 1237 56
= 1266 1267
all 1268
spec 77 223 308
spec 1269 817 1270
spec 1264 51 1271
subst 1168 1171 818 1260 1272
refl 1165
law 1274
subst 1167 1159 818 1273 1275
+ 1 1162
= 1163 1277
spec 53 1 308
refl 1160
law 1280
subst 1278 52 1 1279 1281
subst 1164 1165 819 1276 1282
* 825 1
+ 56 1261
= 1284 1285
spec 77 1 308
spec 76 818 1287
spec 1286 51 1288
subst 1158 1160 819 1283 1289
= 411 52
= 399 1
+ 818 1
+ 824 5
= 1294 1
+ 1 817
+ 223 1296
+ 242 8
+ 5 486
= 1298 1299
+ 449 8
+ 5 502
= 1301 1302
all 1303
spec 34 223 308
spec 1304 1 1305
spec 1300 817 1306
+ 817 1
+ 223 1308
+ 823 5
+ 242 1310
= 1311 486
= 1310 1
+ 1 287
+ 242 1314
+ 1240 8
+ 1240 1
+ 5 1317
= 1316 1318
all 1319
spec 34 242 308
spec 1320 1 1321
spec 1303 287 1322
+ 287 1
+ 242 1324
+ 323 5
+ 449 1326
= 1327 502
= 1326 1
+ 1 286
+ 284 1330
+ 321 8
+ 5 608
= 1332 1333
+ 365 8
+ 365 1
+ 5 1336
= 1335 1337
all 1338
spec 34 284 308
spec 1339 1 1340
spec 1334 286 1341
+ 286 1
+ 284 1343
+ 322 5
+ 321 1345
= 1346 608
+ 1 322
= 610 1348
spec 15 286 308
spec 1349 1 1350
refl 1344
law 1352
subst 1347 1343 1330 1351 1353
+ 323 1
+ 321 610
= 1355 1356
+ 1216 1
= 1358 1335
all 1359
spec 23 284 308
spec 1360 286 1361
spec 1357 1 1362
subst 1329 1344 1331 1354 1363
subst 1329 1331 1314 1342 1364
refl 1325
law 1366
subst 1328 1324 1314 1365 1367
+ 823 1
+ 449 1355
= 1369 1370
+ 1241 1
= 1372 1316
all 1373
spec 23 242 308
spec 1374 287 1375
spec 1371 1 1376
subst 1313 1325 1315 1368 1377
subst 1313 1315 1296 1323 1378
refl 1309
law 1380
subst 1312 1308 1296 1379 1381
+ 824 1
+ 242 1369
= 1383 1384
+ 1265 1
= 1386 1301
all 1387
spec 23 223 308
spec 1388 817 1389
spec 1385 1 1390
subst 1295 1309 1297 1382 1391
subst 1295 1297 819 1307 1392
= 399 13
= 398 1
+ 223 284
+ 242 286
+ 1396 1397
+ 242 321
+ 449 322
+ 1399 1400
= 1401 1
+ 284 1397
+ 223 1403
+ 321 1400
+ 242 1405
= 1406 486
+ 321 502
+ 449 608
= 1408 1409
spec 1339 242 1340
spec 1410 286 1411
refl 1404
law 1413
subst 1407 1403 817 1412 1414
+ 1399 1
+ 242 608
= 1416 1417
spec 1388 284 1389
spec 1418 1397 1419
subst 1402 1404 818 1415 1420
+ 1396 310
+ 1399 397
= 1423 1416
= 397 1
* 1101 118
* 1103 290
= 1427 1
* 285 118
+ 242 1429
* 283 290
+ 449 1431
= 1432 502
spec 1112 118 1113
refl 1430
law 1435
subst 1433 1429 286 1434 1436
spec 1120 118 1128
subst 1428 1430 1397 1437 1438
= 397 1084
refl 310
law 1441
subst 1440 301 1101 1136 1442
subst 1425 1426 1397 1439 1443
refl 1422
law 1445
subst 1424 310 1397 1444 1446
+ 1 397
= 398 1448
= 396 1
* 1054 103
* 1056 118
= 1452 1
* 283 103
+ 223 1454
* 320 118
+ 242 1456
= 1457 486
spec 1066 103 1067
refl 1455
law 1460
subst 1458 1454 284 1459 1461
spec 1074 103 1081
subst 1453 1455 1396 1462 1463
= 396 1131
refl 309
law 1466
subst 1465 299 1054 1090 1467
subst 1450 1451 1396 1464 1468
refl 311
law 1470
subst 1449 309 1396 1469 1471
subst 1395 1422 1398 1447 1472
subst 1395 1398 818 1421 1473
refl 312
law 1475
subst 1394 311 818 1474 1476
subst 1292 1293 819 1393 1477
refl 343
law 1479
subst 1291 312 819 1478 1480
subst 1155 1156 819 1290 1481
refl 345
law 1483
subst 1154 343 819 1482 1484
subst 1003 1007 1004 1152 1485
subst 1003 1004 819 1006 1486
refl 1000
law 1488
subst 1002 345 819 1487 1489
+ 1 413
= 414 1491
= 410 1
+ 816 0
add0 816
law 1495
+ 816 341
+ 822 409
= 1498 988
= 409 1
+ 242 290
+ 223 1501
* 1502 0
mul0 1502
law 1504
= 409 1018
= 382 1
+ 223 242
+ 290 1508
+ 242 449
+ 282 1510
= 1511 1
+ 290 242
+ 223 1513
+ 282 449
+ 242 1515
= 1516 486
+ 1 282
= 716 1518
spec 15 290 308
spec 1519 242 1520
refl 1514
law 1522
subst 1517 1513 1501 1521 1523
spec 768 242 769
subst 1512 1514 1502 1524 1525
= 382 716
= 381 1
+ 1 449
= 502 1529
spec 15 242 308
spec 1530 223 1531
+ 242 126
+ 449 124
= 1534 502
= 1123 1131
spec 63 103 308
spec 1536 5 1537
refl 1533
law 1539
subst 1535 126 223 1538 1540
+ 1 124
= 381 1542
* 290 1
= 1544 1084
spec 63 118 308
spec 1545 17 1546
refl 339
law 1548
subst 1543 124 242 1547 1549
subst 1528 1533 243 1541 1550
subst 1528 243 1508 1532 1551
refl 340
law 1553
subst 1527 339 1508 1552 1554
subst 1507 1509 1502 1526 1555
refl 341
law 1557
subst 1506 340 1502 1556 1558
subst 1500 1503 0 1505 1559
refl 1497
law 1561
subst 1499 341 0 1560 1562
+ 1 409
= 410 1564
= 408 1
* 816 51
* 822 51
= 1568 1
* 245 51
* 815 51
+ 1570 1571
* 447 51
* 821 51
+ 1573 1574
= 1575 1
+ 245 1571
+ 447 1574
= 1578 493
= 1574 1
* 246 51
* 282 51
+ 1581 1582
* 448 51
* 285 51
+ 1584 1585
= 1586 1
+ 246 1582
+ 448 1585
= 1589 500
spec 53 282 308
refl 1588
law 1592
subst 1590 1582 282 1591 1593
+ 1 1585
= 1586 1595
spec 53 246 308
refl 1583
law 1598
subst 1596 1581 246 1597 1599
subst 1587 1588 815 1594 1600
* 821 1
* 448 1
* 285 1
+ 1603 1604
= 1602 1605
* 976 1
* 882 1
+ 1608 56
= 1607 1609
all 1610
spec 77 246 308
spec 1611 282 1612
spec 1606 51 1613
subst 1580 1583 815 1601 1614
refl 1577
law 1616
subst 1579 1571 815 1615 1617
+ 1 1574
= 1575 1619
spec 53 245 308
refl 1572
law 1622
subst 1620 1570 245 1621 1623
subst 1576 1577 816 1618 1624
* 822 1
* 447 1
+ 1627 1602
= 1626 1628
* 991 1
* 843 1
+ 1631 56
= 1630 1632
all 1633
spec 77 245 308
spec 1634 815 1635
spec 1629 51 1636
subst 1569 1572 816 1625 1637
= 408 52
= 387 1
+ 282 247
+ 447 448
+ 285 1642
= 1643 1
+ 282 246
+ 245 1645
+ 285 448
+ 447 1647
= 1648 493
spec 928 246 929
refl 1646
law 1651
subst 1649 1645 815 1650 1652
+ 285 493
+ 447 720
= 1654 1655
spec 941 245 942
spec 1656 246 1657
subst 1644 1646 816 1653 1658
= 387 720
= 386 1
+ 246 245
+ 1 448
= 500 1663
spec 15 246 308
spec 1664 245 1665
+ 246 335
+ 448 385
= 1668 500
spec 1545 5 1546
refl 1667
law 1671
subst 1669 335 245 1670 1672
+ 1 385
= 386 1674
spec 1536 17 1537
refl 336
law 1677
subst 1675 334 246 1676 1678
subst 1661 1667 1662 1673 1679
subst 1661 1662 247 1666 1680
refl 337
law 1682
subst 1660 336 247 1681 1683
subst 1640 1641 816 1659 1684
refl 338
law 1686
subst 1639 337 816 1685 1687
subst 1566 1567 816 1638 1688
refl 342
law 1690
subst 1565 338 816 1689 1691
subst 1493 1497 1494 1563 1692
subst 1493 1494 816 1496 1693
subst 1492 342 816 1694 417
subst 814 1000 820 1490 1695
subst 814 820 443 999 1696
refl 811
law 1698
subst 813 346 443 1697 1699
+ 1 414
= 432 1701
= 328 1
+ 290 1012
+ 291 326
+ 282 1705
= 1706 1
+ 290 291
+ 292 1708
+ 282 326
+ 291 1710
= 1711 504
spec 1519 291 1520
refl 1709
law 1714
subst 1712 1708 435 1713 1715
+ 282 504
+ 291 716
= 1717 1718
spec 723 292 724
spec 1719 291 1720
subst 1707 1709 436 1716 1721
= 328 716
+ 1 326
= 508 1724
spec 15 291 308
spec 1725 292 1726
refl 294
law 1728
subst 1723 293 1012 1727 1729
subst 1703 1704 436 1722 1730
refl 405
law 1732
subst 1702 294 436 1731 1733
subst 434 811 444 1700 1734
subst 434 444 431 810 1735
subst 433 405 431 1736 1733
+ 1 438
+ 242 436
+ 246 1739
+ 245 1740
+ 223 1741
+ 1738 1742
+ 5 451
+ 449 446
+ 448 1745
+ 447 1746
+ 242 1747
+ 1744 1748
= 1749 1
+ 438 1742
+ 1 1751
+ 451 1748
+ 5 1753
= 1754 8
= 1753 1
+ 292 424
+ 242 1757
+ 246 1758
+ 245 1759
+ 223 1760
+ 284 1761
+ 291 467
+ 449 1763
+ 448 1764
+ 447 1765
+ 242 1766
+ 321 1767
= 1768 1
+ 284 1760
+ 223 1770
+ 321 1766
+ 242 1772
= 1773 486
= 1772 1
+ 284 1759
+ 245 1776
+ 321 1765
+ 447 1778
= 1779 493
= 1778 1
+ 284 1758
+ 246 1782
+ 321 1764
+ 448 1784
= 1785 500
= 1784 1
+ 284 1757
+ 242 1788
+ 321 1763
+ 449 1790
= 1791 502
+ 321 504
+ 291 608
= 1793 1794
spec 1339 292 1340
spec 1795 424 1796
refl 1789
law 1798
subst 1792 1788 426 1797 1799
spec 1410 1757 1411
subst 1787 1789 427 1800 1801
refl 1783
law 1803
subst 1786 1782 427 1802 1804
+ 321 500
+ 448 608
= 1806 1807
spec 1339 246 1340
spec 1808 1758 1809
subst 1781 1783 428 1805 1810
refl 1777
law 1812
subst 1780 1776 428 1811 1813
+ 321 493
+ 447 608
= 1815 1816
spec 1339 245 1340
spec 1817 1759 1818
subst 1775 1777 429 1814 1819
refl 1771
law 1821
subst 1774 1770 429 1820 1822
+ 321 486
= 1824 1417
spec 1339 223 1340
spec 1825 1760 1826
subst 1769 1771 430 1823 1827
+ 437 1742
+ 284 1829
+ 450 1748
+ 321 1831
= 1832 608
= 1831 1
+ 292 423
+ 242 1835
+ 246 1836
+ 245 1837
+ 223 1838
+ 286 1839
+ 291 466
+ 449 1841
+ 448 1842
+ 447 1843
+ 242 1844
+ 322 1845
= 1846 1
+ 286 1838
+ 223 1848
+ 322 1844
+ 242 1850
= 1851 486
= 1850 1
+ 286 1837
+ 245 1854
+ 322 1843
+ 447 1856
= 1857 493
= 1856 1
+ 286 1836
+ 246 1860
+ 322 1842
+ 448 1862
= 1863 500
= 1862 1
+ 286 1835
+ 242 1866
+ 322 1841
+ 449 1868
= 1869 502
+ 322 504
+ 291 610
= 1871 1872
+ 366 8
+ 366 1
+ 5 1875
= 1874 1876
all 1877
spec 34 286 308
spec 1878 292 1879
spec 1873 423 1880
refl 1867
law 1882
subst 1870 1866 1757 1881 1883
+ 322 502
+ 449 610
= 1885 1886
spec 1878 242 1879
spec 1887 1835 1888
subst 1865 1867 1758 1884 1889
refl 1861
law 1891
subst 1864 1860 1758 1890 1892
+ 322 500
+ 448 610
= 1894 1895
spec 1878 246 1879
spec 1896 1836 1897
subst 1859 1861 1759 1893 1898
refl 1855
law 1900
subst 1858 1854 1759 1899 1901
+ 322 493
+ 447 610
= 1903 1904
spec 1878 245 1879
spec 1905 1837 1906
subst 1853 1855 1760 1902 1907
refl 1849
law 1909
subst 1852 1848 1760 1908 1910
+ 322 486
+ 242 610
= 1912 1913
spec 1878 223 1879
spec 1914 1838 1915
subst 1847 1849 1761 1911 1916
+ 282 1742
+ 286 1918
+ 285 1748
+ 322 1920
= 1921 610
= 1920 1
+ 282 1741
+ 223 1924
+ 285 1747
+ 242 1926
= 1927 486
= 1926 1
+ 282 1740
+ 245 1930
+ 285 1746
+ 447 1932
= 1933 493
= 1932 1
+ 282 1739
+ 246 1936
+ 285 1745
+ 448 1938
= 1939 500
= 1938 1
+ 282 436
+ 242 1942
+ 285 446
+ 449 1944
= 1945 502
= 1944 1
+ 282 435
+ 292 1948
+ 285 445
+ 291 1950
= 1951 504
= 1950 1
+ 282 290
+ 291 1954
+ 285 282
+ 326 1956
= 1957 508
spec 928 290 929
refl 1955
law 1960
subst 1958 1954 422 1959 1961
+ 285 508
+ 326 720
= 1963 1964
spec 941 291 942
spec 1965 290 1966
subst 1953 1955 423 1962 1967
refl 1949
law 1969
subst 1952 1948 423 1968 1970
+ 285 504
+ 291 720
= 1972 1973
spec 941 292 942
spec 1974 435 1975
subst 1947 1949 1835 1971 1976
refl 1943
law 1978
subst 1946 1942 1835 1977 1979
spec 951 436 952
subst 1941 1943 1836 1980 1981
refl 1937
law 1983
subst 1940 1936 1836 1982 1984
+ 285 500
= 1986 974
spec 941 246 942
spec 1987 1739 1988
subst 1935 1937 1837 1985 1989
refl 1931
law 1991
subst 1934 1930 1837 1990 1992
spec 1656 1740 1657
subst 1929 1931 1838 1993 1994
refl 1925
law 1996
subst 1928 1924 1838 1995 1997
spec 960 1741 961
subst 1923 1925 1839 1998 1999
refl 1919
law 2001
subst 1922 1918 1839 2000 2002
+ 450 1
+ 322 720
= 2004 2005
+ 366 5
+ 2007 1
= 2008 1874
all 2009
spec 23 286 308
spec 2010 282 2011
spec 2006 1742 2012
subst 1834 1919 1840 2003 2013
subst 1834 1840 1761 1917 2014
refl 1830
law 2016
subst 1833 1829 1761 2015 2017
+ 451 1
+ 321 2004
= 2019 2020
spec 1360 437 1361
spec 2021 1742 2022
subst 1756 1830 1762 2018 2023
subst 1756 1762 430 1828 2024
refl 1752
law 2026
subst 1755 1751 430 2025 2027
+ 1744 1
+ 5 2019
= 2029 2030
spec 23 1 308
spec 22 438 2032
spec 2031 1742 2033
subst 1750 1752 431 2028 2034
+ 1738 353
+ 1744 402
= 2037 2029
= 402 1
+ 1502 1014
+ 449 282
+ 242 2041
+ 448 1705
+ 447 2043
+ 2042 2044
= 2045 1
+ 1501 1014
+ 223 2047
+ 2041 2044
+ 242 2049
= 2050 486
= 2049 1
+ 246 436
+ 245 2053
+ 242 2054
+ 448 446
+ 447 2056
+ 449 2057
= 2058 1
+ 242 2053
+ 245 2060
+ 449 2056
+ 447 2062
= 2063 493
+ 449 500
+ 448 502
= 2065 2066
spec 1320 246 1321
spec 2067 436 2068
refl 2061
law 2070
subst 2064 2060 1740 2069 2071
+ 449 493
+ 447 502
= 2073 2074
spec 1320 245 1321
spec 2075 2053 2076
subst 2059 2061 1741 2072 2077
+ 290 1014
+ 242 2079
+ 282 2044
+ 449 2081
= 2082 502
= 2081 1
+ 290 1013
+ 245 2085
+ 282 2043
+ 447 2087
= 2088 493
= 2087 1
+ 246 1704
+ 448 1706
= 2092 500
refl 2091
law 2094
subst 2093 1704 436 1722 2095
spec 750 1012 751
subst 2090 2091 2053 2096 2097
refl 2086
law 2099
subst 2089 2085 2053 2098 2100
spec 759 1013 760
subst 2084 2086 2054 2101 2102
refl 2080
law 2104
subst 2083 2079 2054 2103 2105
+ 2041 1
= 2107 740
spec 1374 290 1375
spec 2108 1014 2109
subst 2052 2080 2055 2106 2110
subst 2052 2055 1741 2078 2111
refl 2048
law 2113
subst 2051 2047 1741 2112 2114
+ 2042 1
+ 242 2107
= 2116 2117
spec 1388 1501 1389
spec 2118 1014 2119
subst 2046 2048 1742 2115 2120
+ 1502 352
+ 2042 401
= 2123 2116
= 401 1
+ 1014 0
add0 1014
law 2127
+ 1014 351
+ 2044 400
+ 2044 1
= 2130 2131
= 400 1
* 819 0
mul0 819
law 2135
= 400 1018
refl 351
law 2138
subst 2137 312 819 1478 2139
subst 2133 2134 0 2136 2140
refl 2129
law 2142
subst 2132 351 0 2141 2143
+ 1 400
= 401 2145
= 395 1
* 1014 51
* 2044 51
= 2149 1
* 1013 51
+ 1570 2151
* 2043 51
+ 1573 2153
= 2154 1
+ 245 2151
+ 447 2153
= 2157 493
= 2153 1
* 1012 51
+ 1581 2160
* 1705 51
+ 1584 2162
= 2163 1
+ 246 2160
+ 448 2162
= 2166 500
= 2162 1
* 292 51
* 291 51
+ 2169 2170
* 326 51
+ 2170 2172
= 2173 1
+ 292 2170
+ 291 2172
= 2176 504
spec 53 291 308
refl 2175
law 2179
subst 2177 2170 291 2178 2180
+ 1 2172
= 2173 2182
spec 53 292 308
refl 2171
law 2185
subst 2183 2169 292 2184 2186
subst 2174 2175 1012 2181 2187
* 1705 1
* 291 1
* 326 1
+ 2190 2191
= 2189 2192
* 802 1
+ 2191 56
= 2194 2195
all 2196
spec 77 292 308
spec 2197 291 2198
spec 2193 51 2199
subst 2168 2171 1012 2188 2200
refl 2165
law 2202
subst 2167 2160 1012 2201 2203
+ 1 2162
= 2163 2205
refl 2161
law 2207
subst 2206 1581 246 1597 2208
subst 2164 2165 1013 2204 2209
* 2043 1
+ 1603 2189
= 2211 2212
spec 1611 1012 1612
spec 2213 51 2214
subst 2159 2161 1013 2210 2215
refl 2156
law 2217
subst 2158 2151 1013 2216 2218
+ 1 2153
= 2154 2220
refl 2152
law 2222
subst 2221 1570 245 1621 2223
subst 2155 2156 1014 2219 2224
* 2044 1
+ 1627 2211
= 2226 2227
spec 1634 1013 1635
spec 2228 51 2229
subst 2150 2152 1014 2225 2230
= 395 52
refl 350
law 2233
subst 2232 315 1014 1145 2234
subst 2147 2148 1014 2231 2235
refl 352
law 2237
subst 2146 350 1014 2236 2238
subst 2125 2129 2126 2144 2239
subst 2125 2126 1014 2128 2240
refl 2122
law 2242
subst 2124 352 1014 2241 2243
+ 1 401
= 402 2245
= 389 1
+ 1502 0
add0 1502
law 2249
+ 1502 348
+ 2042 388
= 2252 2116
= 388 1
* 816 0
mul0 816
law 2256
= 388 1018
refl 348
law 2259
subst 2258 337 816 1685 2260
subst 2254 2255 0 2257 2261
refl 2251
law 2263
subst 2253 348 0 2262 2264
+ 1 388
= 389 2266
= 383 1
* 1502 51
* 2042 51
= 2270 1
* 1501 51
+ 1169 2272
* 2041 51
+ 1172 2274
= 2275 1
+ 223 2272
+ 242 2274
= 2278 486
= 2274 1
* 290 51
+ 1172 2281
+ 1182 1582
= 2283 1
+ 242 2281
+ 449 1582
= 2286 502
spec 53 290 308
refl 2285
law 2289
subst 2287 2281 290 2288 2290
+ 1 1582
= 2283 2292
refl 2282
law 2294
subst 2293 1172 242 1231 2295
subst 2284 2285 1501 2291 2296
* 2041 1
* 282 1
+ 1237 2299
= 2298 2300
spec 1246 290 1247
spec 2301 51 2302
subst 2280 2282 1501 2297 2303
refl 2277
law 2305
subst 2279 2272 1501 2304 2306
+ 1 2274
= 2275 2308
refl 2273
law 2310
subst 2309 1169 223 1256 2311
subst 2276 2277 1502 2307 2312
* 2042 1
+ 1262 2298
= 2314 2315
spec 1269 1501 1270
spec 2316 51 2317
subst 2271 2273 1502 2313 2318
= 383 52
refl 347
law 2321
subst 2320 340 1502 1556 2322
subst 2268 2269 1502 2319 2323
refl 349
law 2325
subst 2267 347 1502 2324 2326
subst 2247 2251 2248 2265 2327
subst 2247 2248 1502 2250 2328
refl 353
law 2330
subst 2246 349 1502 2329 2331
subst 2039 2122 2040 2244 2332
subst 2039 2040 1742 2121 2333
refl 2036
law 2335
subst 2038 353 1742 2334 2336
+ 1 402
= 403 2338
= 358 1
+ 438 1
+ 451 5
= 2342 1
+ 1 437
+ 284 2344
spec 1334 437 1341
+ 437 1
+ 284 2347
+ 450 5
+ 321 2349
= 2350 608
= 2349 1
+ 286 1518
+ 322 8
+ 5 610
= 2354 2355
spec 1878 1 1879
spec 2356 282 2357
+ 286 716
+ 285 5
+ 322 2360
= 2361 610
spec 928 1 929
refl 2359
law 2364
subst 2362 716 1518 2363 2365
spec 2006 1 2012
subst 2352 2359 2353 2366 2367
subst 2352 2353 2344 2358 2368
refl 2348
law 2370
subst 2351 2347 2344 2369 2371
spec 2021 1 2022
subst 2343 2348 2345 2372 2373
subst 2343 2345 1738 2346 2374
= 358 13
refl 289
law 2377
subst 2376 288 438 945 2378
subst 2340 2341 1738 2375 2379
refl 355
law 2381
subst 2339 289 1738 2380 2382
subst 404 2036 1743 2337 2383
subst 404 1743 431 2035 2384
subst 404 431 405 1737 2385
subst 404 405 356 421 2386
mp 357 379 2387
intro 2388
+ 52 412
+ 410 2390
+ 395 1018
+ 389 2392
= 2391 2393
= 1 399
subst 2395 312 315 308 1476
+ 52 409
+ 395 412
+ 2397 2398
+ 383 1018
+ 2400 2398
= 2399 2401
= 1 387
subst 2403 337 340 308 1683
+ 347 341
+ 350 344
+ 2405 2406
refl 2407
law 2408
subst 2402 340 337 2404 2409
subst 2394 315 312 2396 2410
mp 354 2389 2411
mp 295 333 2412
intro 2413
mp 332 308 2414
intro 2415
gen 2416
mp 318 308 2417
intro 2418
dne 2419
intro 2420
s 118
+ 2422 1
= 2423 103
imp 2424 80
all 2425
imp 2426 80
s 290
+ 2428 1
= 2429 118
imp 2430 80
all 2431
imp 2432 80
+ 392 1
= 2434 5
imp 2435 80
all 2436
imp 2437 80
* 5 290
+ 396 2439
+ 2440 1
+ 245 393
= 2441 2442
imp 2443 80
all 2444
imp 2445 80
imp 2438 2446
imp 2433 2447
+ 282 5
s 282
+ 2450 1
= 2451 290
imp 2452 80
all 2453
imp 2454 80
* 5 282
+ 447 2456
+ 2457 1
* 17 282
+ 2439 2459
= 2458 2460
imp 2461 80
all 2462
imp 2463 80
imp 99 2464
imp 2455 2465
all 2466
= 237 282
imp 2468 80
all 2469
imp 2470 80
+ 2459 223
+ 2472 1
+ 2456 246
= 2473 2474
imp 2475 80
all 2476
imp 2477 80
imp 99 2478
imp 2471 2479
all 2480
all 2481
spec 256 17 308
spec 2482 103 2483
spec 2467 720 2484
spec 2448 2449 2485
= 7 118
imp 2487 80
all 2488
imp 2489 80
+ 103 0
= 1 118
+ 118 0
= 1 2493
add0 103
law 2495
refl 2491
law 2497
subst 2494 2491 103 2496 2498
refl 103
law 2500
subst 2492 103 2491 2499 2501
+ 290 0
s 2503
+ 2504 1
= 2505 5
imp 2506 80
all 2507
imp 2508 80
+ 17 0
= 1 103
= 1 2491
add0 17
law 2513
refl 2510
law 2515
subst 2512 2510 17 2514 2516
refl 17
law 2518
subst 2511 17 2510 2517 2519
subst 2509 2510 17 2520 308
subst 2490 2491 103 2502 2521
mp 2427 2486 2522
mp 305 2523 308
mp 319 2421 2524
intro 2525
mp 307 308 2526
intro 308
imp 2446 2438
imp 2433 2529
imp 2464 99
imp 2455 2531
all 2532
imp 2478 99
imp 2471 2534
all 2535
all 2536
spec 262 17 308
spec 2537 103 2538
spec 2533 720 2539
spec 2530 2449 2540
mp 2427 2541 2522
mp 319 2542 308
mp 305 2528 2543
intro 2544
+ 398 1
= 2546 394
imp 2547 80
all 2548
imp 2549 80
spec 2548 1 308
+ 348 347
* 289 51
* 294 0
+ 2553 2554
+ 2552 2555
+ 341 338
* 294 51
* 289 0
+ 2558 2559
+ 2557 2560
= 2556 2561
+ 312 2561
+ 315 2561
= 2563 2564
+ 399 1
+ 394 1
= 2566 2567
= 399 394
imp 2568 2569
+ 364 103
* 2571 290
+ 320 118
* 2573 282
+ 2572 2574
+ 2575 17
+ 2576 1
= 2577 8
= 2576 5
imp 2578 2579
all 2580
spec 40 312 308
spec 2581 315 2582
spec 2570 2561 2583
mp 2565 2584 308
intro 2585
+ 409 408
* 328 51
* 358 0
+ 2588 2589
+ 2587 2590
+ 399 2591
= 2592 1
+ 315 2556
+ 394 2591
= 2567 2595
+ 388 383
* 358 51
* 328 0
+ 2598 2599
+ 2597 2600
= 1 2601
refl 2556
law 2603
subst 2602 2556 2561 308 2604
refl 2564
law 2606
subst 2596 2561 2556 2605 2607
+ 394 2601
= 1 2609
= 2609 1
+ 223 559
+ 1 2612
+ 1014 2613
+ 242 567
+ 5 2615
+ 2044 2616
= 2617 1
+ 223 428
+ 1 2619
+ 245 2620
+ 291 468
+ 449 2622
+ 448 2623
+ 242 2624
+ 5 2625
+ 447 2626
= 2627 1
+ 245 2619
+ 1 2629
+ 447 2625
+ 5 2631
= 2632 8
spec 842 428 850
refl 2630
law 2635
subst 2633 2629 430 2634 2636
spec 857 2619 858
subst 2628 2630 431 2637 2638
+ 1013 2613
+ 245 2640
+ 2043 2616
+ 447 2642
= 2643 493
= 2642 1
+ 223 427
+ 1 2646
+ 246 2647
+ 242 2623
+ 5 2649
+ 448 2650
= 2651 1
+ 246 2646
+ 1 2653
+ 448 2649
+ 5 2655
= 2656 8
spec 881 427 889
refl 2654
law 2659
subst 2657 2653 2619 2658 2660
spec 896 2646 897
subst 2652 2654 2620 2661 2662
+ 1012 2613
+ 246 2664
+ 1705 2616
+ 448 2666
= 2667 500
= 2666 1
+ 223 459
+ 1 2670
+ 292 2671
+ 242 469
+ 5 2673
+ 291 2674
= 2675 1
+ 292 2670
+ 1 2677
+ 291 2673
+ 5 2679
= 2680 8
= 2679 1
+ 223 496
+ 242 498
= 2684 486
refl 2683
law 2686
subst 2685 496 427 514 2687
spec 538 459 539
subst 2682 2683 2646 2688 2689
refl 2678
law 2691
subst 2681 2677 2646 2690 2692
spec 547 2670 548
subst 2676 2678 2647 2693 2694
+ 291 2613
+ 292 2696
+ 326 2616
+ 291 2698
= 2699 504
= 2698 1
+ 291 2612
+ 1 2702
+ 326 2615
+ 5 2704
= 2705 8
= 2704 1
+ 223 592
+ 242 594
= 2709 486
refl 2708
law 2711
subst 2710 592 459 640 2712
spec 664 559 665
subst 2707 2708 2670 2713 2714
refl 2703
law 2716
subst 2706 2702 2670 2715 2717
spec 510 2612 671
subst 2701 2703 2671 2718 2719
refl 2697
law 2721
subst 2700 2696 2671 2720 2722
+ 1705 1
+ 291 508
= 2724 2725
spec 805 291 806
spec 2726 2613 2727
subst 2669 2697 2672 2723 2728
subst 2669 2672 2647 2695 2729
refl 2665
law 2731
subst 2668 2664 2647 2730 2732
+ 2043 1
+ 448 2724
= 2734 2735
spec 979 1012 980
spec 2736 2613 2737
subst 2645 2665 2648 2733 2738
subst 2645 2648 2620 2663 2739
refl 2641
law 2741
subst 2644 2640 2620 2740 2742
+ 447 2734
= 2131 2744
spec 994 1013 995
spec 2745 2613 2746
subst 2618 2641 2621 2743 2747
subst 2618 2621 431 2639 2748
+ 1014 2556
+ 2044 2601
= 2751 2131
= 2601 1
+ 1502 1738
+ 2042 1744
= 2755 1
+ 1 559
+ 223 2757
spec 1300 559 1306
+ 1501 1738
+ 223 2760
+ 2041 1744
+ 242 2762
= 2763 486
= 2762 1
+ 1 558
+ 242 2766
spec 1303 558 1322
+ 290 1738
+ 242 2769
+ 282 1744
+ 449 2771
= 2772 502
= 2771 1
+ 1 704
+ 5 706
= 2776 8
refl 2775
law 2778
subst 2777 704 558 735 2779
spec 777 438 778
subst 2774 2775 2766 2780 2781
refl 2770
law 2783
subst 2773 2769 2766 2782 2784
spec 2108 1738 2109
subst 2765 2770 2767 2785 2786
subst 2765 2767 2757 2768 2787
refl 2761
law 2789
subst 2764 2760 2757 2788 2790
spec 2118 1738 2119
subst 2756 2761 2758 2791 2792
subst 2756 2758 2613 2759 2793
+ 1502 2555
+ 2042 2600
= 2796 2116
= 2600 1
+ 1738 0
add0 1738
law 2800
+ 1738 2554
+ 1744 2599
= 2803 2029
= 2599 1
* 436 0
mul0 436
law 2807
= 2599 1018
refl 2554
law 2810
subst 2809 294 436 1731 2811
subst 2805 2806 0 2808 2812
refl 2802
law 2814
subst 2804 2554 0 2813 2815
+ 1 2599
= 2600 2817
= 2598 1
* 1738 51
* 1744 51
= 2821 1
* 438 51
+ 52 2823
* 451 51
+ 1161 2825
= 2826 1
+ 1 2823
+ 5 2825
= 2829 8
= 2825 1
* 437 51
+ 1190 2832
* 450 51
+ 1193 2834
= 2835 1
+ 284 2832
+ 321 2834
= 2838 608
= 2834 1
+ 1191 1582
+ 1194 1585
= 2842 1
+ 286 1582
+ 322 1585
= 2845 610
refl 2844
law 2847
subst 2846 1582 282 1591 2848
= 2842 1595
refl 2841
law 2851
subst 2850 1191 286 1200 2852
subst 2843 2844 437 2849 2853
* 450 1
+ 1213 1604
= 2855 2856
* 2007 1
* 366 1
+ 2859 56
= 2858 2860
all 2861
spec 77 286 308
spec 2862 282 2863
spec 2857 51 2864
subst 2840 2841 437 2854 2865
refl 2837
law 2867
subst 2839 2832 437 2866 2868
+ 1 2834
= 2835 2870
refl 2833
law 2872
subst 2871 1190 284 1206 2873
subst 2836 2837 438 2869 2874
* 451 1
+ 1212 2855
= 2876 2877
spec 1221 437 1222
spec 2878 51 2879
subst 2831 2833 438 2875 2880
refl 2828
law 2882
subst 2830 2823 438 2881 2883
+ 1 2825
= 2826 2885
refl 2824
law 2887
subst 2886 52 1 1279 2888
subst 2827 2828 1738 2884 2889
* 1744 1
+ 56 2876
= 2891 2892
spec 76 438 1287
spec 2893 51 2894
subst 2822 2824 1738 2890 2895
= 2598 52
refl 2553
law 2898
subst 2897 289 1738 2380 2899
subst 2819 2820 1738 2896 2900
refl 2555
law 2902
subst 2818 2553 1738 2901 2903
subst 2798 2802 2799 2816 2904
subst 2798 2799 1738 2801 2905
refl 2795
law 2907
subst 2797 2555 1738 2906 2908
+ 1 2600
= 2601 2910
= 2597 1
+ 0 1502
spec 3 1502 308
+ 0 347
+ 0 383
= 2916 2
refl 2915
law 2918
subst 2917 347 1502 2324 2919
+ 1 383
= 2597 2921
refl 2552
law 2923
subst 2922 348 0 2262 2924
subst 2912 2915 2913 2920 2925
subst 2912 2913 1502 2914 2926
subst 2911 2552 1502 2927 2604
subst 2753 2795 2754 2909 2928
subst 2753 2754 2613 2794 2929
refl 2750
law 2931
subst 2752 2556 2613 2930 2932
+ 1 2601
= 2609 2934
refl 2594
law 2936
subst 2935 315 1014 1145 2937
subst 2611 2750 2614 2933 2938
subst 2611 2614 431 2749 2939
subst 2610 2594 431 2940 2937
+ 246 1835
+ 245 2942
+ 819 2943
+ 448 1841
+ 447 2945
+ 825 2946
= 2947 1
+ 818 2943
+ 1 2949
+ 824 2946
+ 5 2951
= 2952 8
= 2951 1
+ 817 2943
+ 223 2955
+ 823 2946
+ 242 2957
= 2958 486
= 2957 1
+ 246 426
+ 245 2961
+ 242 2962
+ 448 2622
+ 447 2964
+ 449 2965
= 2966 1
+ 242 2961
+ 245 2968
+ 449 2964
+ 447 2970
= 2971 493
spec 2067 426 2068
refl 2969
law 2974
subst 2972 2968 428 2973 2975
spec 2075 2961 2076
subst 2967 2969 429 2976 2977
+ 287 2943
+ 242 2979
+ 323 2946
+ 449 2981
= 2982 502
= 2981 1
+ 246 1757
+ 245 2985
+ 284 2986
+ 448 1763
+ 447 2988
+ 321 2989
= 2990 1
+ 284 2985
+ 245 2992
+ 321 2988
+ 447 2994
= 2995 493
= 2994 1
+ 246 1788
+ 448 1790
= 2999 500
refl 2998
law 3001
subst 3000 1788 426 1797 3002
spec 1808 1757 1809
subst 2997 2998 2961 3003 3004
refl 2993
law 3006
subst 2996 2992 2961 3005 3007
spec 1817 2985 1818
subst 2991 2993 2962 3008 3009
+ 286 2943
+ 284 3011
+ 322 2946
+ 321 3013
= 3014 608
= 3013 1
+ 286 2942
+ 245 3017
+ 322 2945
+ 447 3019
= 3020 493
= 3019 1
+ 246 1866
+ 448 1868
= 3024 500
refl 3023
law 3026
subst 3025 1866 1757 1881 3027
spec 1896 1835 1897
subst 3022 3023 2985 3028 3029
refl 3018
law 3031
subst 3021 3017 2985 3030 3032
spec 1905 2942 1906
subst 3016 3018 2986 3033 3034
refl 3012
law 3036
subst 3015 3011 2986 3035 3037
spec 1357 2943 1362
subst 2984 3012 2987 3038 3039
subst 2984 2987 2962 3010 3040
refl 2980
law 3042
subst 2983 2979 2962 3041 3043
spec 1371 2943 1376
subst 2960 2980 2963 3044 3045
subst 2960 2963 429 2978 3046
refl 2956
law 3048
subst 2959 2955 429 3047 3049
spec 1385 2943 1390
subst 2954 2956 430 3050 3051
refl 2950
law 3053
subst 2953 2949 430 3052 3054
+ 5 1383
= 1009 3056
spec 22 818 2032
spec 3057 2943 3058
subst 2948 2950 431 3055 3059
+ 819 2561
+ 825 2591
= 3062 1009
= 2591 1
+ 816 436
+ 822 446
= 3066 1
+ 815 436
+ 245 3068
+ 821 446
+ 447 3070
= 3071 493
= 3070 1
+ 246 1942
+ 448 1944
= 3075 500
refl 3074
law 3077
subst 3076 1942 1835 1977 3078
spec 975 436 981
subst 3073 3074 2942 3079 3080
refl 3069
law 3082
subst 3072 3068 2942 3081 3083
spec 990 436 996
subst 3067 3069 2943 3084 3085
+ 816 2560
+ 822 2590
= 3088 988
= 2590 1
+ 436 0
add0 436
law 3092
+ 436 2559
+ 446 2589
= 3095 799
= 2589 1
* 1738 0
mul0 1738
law 3099
= 2589 1018
refl 2559
law 3102
subst 3101 289 1738 2380 3103
subst 3097 3098 0 3100 3104
refl 3094
law 3106
subst 3096 2559 0 3105 3107
+ 1 2589
= 2590 3109
= 2588 1
* 436 51
* 446 51
= 3113 1
* 435 51
+ 2169 3115
* 445 51
+ 2170 3117
= 3118 1
+ 292 3115
+ 291 3117
= 3121 504
= 3117 1
+ 2170 2281
+ 2172 1582
= 3125 1
+ 291 2281
+ 326 1582
= 3128 508
refl 3127
law 3130
subst 3129 2281 290 2288 3131
= 3125 2292
refl 3124
law 3134
subst 3133 2170 291 2178 3135
subst 3126 3127 435 3132 3136
* 445 1
+ 2191 2299
= 3138 3139
* 787 1
* 614 1
+ 3142 56
= 3141 3143
all 3144
spec 77 291 308
spec 3145 290 3146
spec 3140 51 3147
subst 3123 3124 435 3137 3148
refl 3120
law 3150
subst 3122 3115 435 3149 3151
+ 1 3117
= 3118 3153
refl 3116
law 3155
subst 3154 2169 292 2184 3156
subst 3119 3120 436 3152 3157
* 446 1
+ 2190 3138
= 3159 3160
spec 2197 435 2198
spec 3161 51 3162
subst 3114 3116 436 3158 3163
= 2588 52
refl 2558
law 3166
subst 3165 294 436 1731 3167
subst 3111 3112 436 3164 3168
refl 2560
law 3170
subst 3110 2558 436 3169 3171
subst 3090 3094 3091 3108 3172
subst 3090 3091 436 3093 3173
refl 3087
law 3175
subst 3089 2560 436 3174 3176
+ 1 2590
= 2591 3178
= 2587 1
+ 0 816
spec 3 816 308
+ 0 338
+ 0 408
= 3184 2
refl 3183
law 3186
subst 3185 338 816 1689 3187
+ 1 408
= 2587 3189
refl 2557
law 3191
subst 3190 341 0 1560 3192
subst 3180 3183 3181 3188 3193
subst 3180 3181 816 3182 3194
refl 2561
law 3196
subst 3179 2557 816 3195 3197
subst 3064 3087 3065 3177 3198
subst 3064 3065 2943 3086 3199
refl 3061
law 3201
subst 3063 2561 2943 3200 3202
+ 1 2591
= 2592 3204
refl 2563
law 3206
subst 3205 312 819 1478 3207
subst 2593 3061 2944 3203 3208
subst 2593 2944 431 3060 3209
subst 2593 431 2594 2941 3210
subst 2593 2594 2564 2608 3211
mp 2565 2586 3212
intro 3213
+ 52 2599
+ 2597 3215
+ 2588 1018
+ 2587 3217
= 3216 3218
= 1 358
subst 3220 289 294 308 2378
+ 1018 383
+ 2588 2599
+ 3222 3223
+ 409 52
+ 3225 3223
= 3224 3226
+ 341 347
+ 2558 2554
+ 3228 3229
refl 3230
law 3231
subst 3227 340 337 2404 3232
subst 3219 294 289 3221 3233
mp 2562 3214 3234
mp 316 2551 3235
intro 3236
mp 2550 308 3237
intro 3238
gen 3239
mp 297 308 3240
intro 3241
dne 3242
mp 319 2545 3243
intro 3244
mp 306 2527 3245
intro 3246
intro 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
gen 3256
intro 3257
= 17 1
imp 3259 80
= 237 5
imp 3261 80
all 3262
imp 3263 80
imp 3260 3264
imp 112 3265
spec 189 5 308
spec 3266 1 3267
mp 99 3268 308
+ 449 242
s 3270
+ 3271 1
= 3272 5
imp 3273 80
all 3274
imp 3275 80
= 243 1
imp 3277 80
imp 3276 3278
spec 168 225 308
spec 3279 228 3280
mp 269 3281 308
+ 1131 223
+ 245 226
= 3283 3284
= 1 17
refl 5
law 3287
subst 3286 5 1 308 3288
+ 226 224
refl 3290
law 3291
subst 3285 1 5 3289 3292
mp 229 3282 3293
intro 3294
mp 166 3269 3295
intro 3296
= 2423 290
imp 3298 80
all 3299
imp 3300 80
+ 449 245
+ 3302 1
+ 2439 448
= 3303 3304
imp 3305 80
all 3306
imp 3307 80
imp 3308 112
imp 3301 3309
= 2429 282
imp 3311 80
all 3312
imp 3313 80
+ 2459 2439
+ 3315 1
+ 2456 447
= 3316 3317
imp 3318 80
all 3319
imp 3320 80
imp 3321 99
imp 3314 3322
all 3323
= 237 285
imp 3325 80
all 3326
imp 3327 80
* 17 285
+ 3329 223
+ 3330 1
* 5 285
+ 3332 246
= 3331 3333
imp 3334 80
all 3335
imp 3336 80
imp 3337 99
imp 3328 3338
all 3339
all 3340
spec 262 103 308
spec 3341 17 3342
spec 3324 5 3343
spec 3310 1 3344
mp 241 3345 308
= 244 264
imp 3347 80
all 3348
imp 3349 80
+ 3270 1
= 3351 3271
imp 3352 80
all 3353
imp 3354 80
= 3351 5
imp 3356 80
all 3357
imp 3358 80
imp 3276 3359
imp 3355 3360
+ 1240 449
+ 3362 1
= 3363 17
imp 3364 80
all 3365
imp 3366 80
= 3363 5
imp 3368 80
all 3369
imp 3370 80
imp 99 3371
imp 3367 3372
all 3373
s 225
spec 116 225 308
spec 3374 3375 3376
spec 3361 228 3377
spec 93 225 308
mp 3350 3378 3379
mp 269 3380 308
mp 251 3346 3381
mp 99 3297 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
gen 3388
mp 281 3258 3389
intro 3390
imp 229 80
imp 3278 3276
imp 3359 3393
spec 189 225 308
spec 3394 228 3395
mp 251 3396 308
imp 3264 3260
spec 168 5 308
spec 3398 1 3399
mp 165 3400 308
= 118 103
imp 3402 80
+ 242 226
+ 1131 246
= 3404 3405
imp 3406 3259
imp 3403 3407
= 290 118
imp 3409 80
+ 2439 1131
+ 1084 245
= 3411 3412
imp 3413 95
imp 3410 3414
all 3415
= 282 17
imp 3417 80
+ 2456 224
* 1 282
+ 3420 227
= 3419 3421
imp 3422 95
imp 3418 3423
all 3424
all 3425
spec 234 103 308
spec 3426 17 3427
spec 3416 5 3428
spec 3408 1 3429
mp 222 3430 308
mp 229 3431 308
mp 95 3401 3432
intro 3433
mp 3392 3397 3434
intro 3435
imp 112 3308
imp 3301 3437
imp 99 3321
imp 3314 3439
all 3440
imp 99 3337
imp 3328 3442
all 3443
all 3444
spec 256 103 308
spec 3445 17 3446
spec 3441 5 3447
spec 3438 1 3448
mp 241 3449 308
= 25 147
imp 3451 80
all 3452
imp 3453 80
= 104 236
imp 3455 80
all 3456
imp 3457 80
imp 3264 112
imp 3458 3459
= 119 17
imp 3461 80
all 3462
imp 3463 80
= 119 5
imp 3465 80
all 3466
imp 3467 80
imp 99 3468
imp 3464 3469
all 3470
spec 116 5 308
spec 3471 6 3472
spec 3460 1 3473
spec 93 5 308
mp 3454 3474 3475
mp 165 3476 308
mp 99 3450 3477
mp 251 3436 3478
intro 3479
= 17 103
= 2423 5
imp 3482 80
all 3483
imp 3484 80
= 103 1
imp 3486 80
imp 3485 3487
spec 168 17 308
spec 3488 103 3489
mp 241 3490 308
subst 2492 103 17 308 2501
mp 3481 3491 3492
intro 3493
mp 222 3480 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 275 3391 3501
intro 3502
+ 103 172
= 3504 118
+ 246 223
+ 199 3506
= 3507 243
+ 200 3506
= 3509 247
+ 448 242
+ 210 3511
+ 3512 1
+ 212 3511
= 3513 3514
imp 3515 80
all 3516
imp 3517 80
* 118 6
+ 3519 1
= 3520 210
imp 3521 80
all 3522
imp 3523 80
imp 3524 123
* 290 6
+ 3526 1
= 3527 212
imp 3528 80
all 3529
imp 3530 80
+ 290 1
= 3532 17
imp 3533 80
all 3534
imp 3535 80
imp 3531 3536
all 3537
spec 219 17 308
spec 3538 5 3539
spec 3525 1 3540
mp 216 3541 308
intro 3542
* 118 147
+ 3544 5
+ 3545 1
* 103 147
+ 3547 5
= 3546 3548
imp 3549 80
all 3550
imp 3551 80
+ 3544 1
= 3553 3547
imp 3554 80
all 3555
imp 3556 80
imp 3552 3557
* 290 236
+ 3559 5
+ 3560 1
= 3561 18
imp 3562 80
all 3563
imp 3564 80
+ 3559 1
= 3566 17
imp 3567 80
all 3568
imp 3569 80
imp 3565 3570
all 3571
spec 145 199 308
spec 3572 200 3573
spec 3558 3506 3574
mp 3518 3575 308
mp 216 3543 3576
intro 3577
+ 882 449
+ 3547 3579
= 8 3580
imp 3581 80
all 3582
imp 3583 80
= 1 3512
refl 3507
law 3586
subst 3585 3507 243 308 3587
= 1 3514
refl 3509
law 3590
subst 3589 3509 247 308 3591
subst 3371 247 3509 3592 308
subst 3584 243 3507 3588 3593
mp 3518 3578 3594
intro 3595
+ 67 448
= 3514 3597
= 1 290
+ 118 6
= 1 3600
refl 3504
law 3602
subst 3601 3504 118 308 3603
refl 118
law 3605
subst 3599 118 3504 3604 3606
= 3514 1
+ 223 246
+ 5 3609
+ 61 3610
* 5 3504
+ 3612 246
* 17 3600
+ 3614 448
= 1 3615
= 3615 1
+ 5 223
+ 61 3618
+ 3619 246
+ 17 242
+ 227 3621
+ 3622 448
= 3623 1
+ 3618 246
+ 61 3625
+ 3621 448
+ 227 3627
+ 227 1
= 3628 3629
+ 3621 1
+ 17 486
= 3631 3632
+ 103 8
= 138 3634
all 3635
spec 23 5 308
spec 3636 223 3637
spec 3633 246 3638
refl 3626
law 3640
subst 3630 3625 3610 3639 3641
+ 3622 1
+ 227 3631
= 3643 3644
+ 246 5
+ 3646 1
+ 246 8
= 3647 3648
all 3649
spec 23 61 308
spec 3650 3618 3651
spec 3645 246 3652
subst 3624 3626 3611 3642 3653
= 3615 1663
= 3614 1
+ 1 103
+ 51 3657
* 5 3658
+ 5 118
+ 51 3660
* 17 3661
= 3662 1
+ 61 223
+ 5 3664
+ 17 3629
+ 227 25
= 3666 3667
+ 5 104
= 3634 3669
all 3670
spec 34 5 308
spec 3671 61 3672
spec 3668 223 3673
* 5 3657
+ 1161 3675
* 17 51
* 17 3660
+ 3677 3678
= 3679 1
+ 5 3675
+ 17 3678
= 3682 25
= 3678 1
+ 56 223
+ 66 242
+ 1 242
= 3686 3687
= 67 224
spec 63 5 308
spec 3689 1 3690
refl 3685
law 3692
subst 3688 56 61 3691 3693
* 103 8
+ 126 1076
= 3695 3696
all 3697
spec 71 5 308
spec 3698 1 3699
spec 69 103 3700
subst 3684 3685 3664 3694 3701
refl 3681
law 3703
subst 3683 3675 3664 3702 3704
+ 1 3678
= 3679 3706
spec 53 5 308
refl 3676
law 3709
subst 3707 1161 5 3708 3710
subst 3680 3681 3665 3705 3711
+ 51 1
* 17 3713
+ 3677 67
= 3714 3715
spec 3698 51 3699
spec 3716 3657 3717
subst 3663 3676 3665 3712 3718
subst 3663 3665 3619 3674 3719
= 3614 67
= 3600 1
+ 103 3713
+ 51 5
+ 118 3724
= 3725 1
+ 51 104
+ 51 1121
= 3728 3713
+ 1 118
= 119 3730
spec 15 103 308
spec 3731 1 3732
refl 3727
law 3734
subst 3729 104 3657 3733 3735
+ 118 3713
+ 51 119
= 3737 3738
+ 290 8
+ 5 3532
= 3740 3741
all 3742
spec 34 103 308
spec 3743 51 3744
spec 3739 1 3745
subst 3726 3727 3658 3736 3746
= 3600 119
= 6 1
+ 1 51
spec 15 1 308
spec 14 51 3751
+ 5 51
= 1 3753
= 3753 1
+ 1 0
s 3756
+ 5 0
s 3758
= 3759 172
add0 1
law 3761
refl 3757
law 3763
subst 3760 3756 1 3762 3764
addS 1 0
law 3766
subst 3755 3757 172 3765 3767
refl 3750
law 3769
subst 3754 3750 172 3768 3770
subst 3749 3750 3713 3752 3771
subst 3748 172 3713 3772 3603
subst 3722 3723 3658 3747 3773
refl 3612
law 3775
subst 3721 3504 3658 3774 3776
subst 3656 3659 3619 3720 3777
refl 3613
law 3779
subst 3655 3612 3619 3778 3780
subst 3617 3620 3611 3654 3781
subst 3616 3613 3611 3782 3780
+ 61 5
+ 3784 3609
+ 227 17
+ 3786 1
= 3787 3667
spec 3650 5 3651
spec 3788 3609 3789
+ 3784 3506
+ 3786 3511
= 3792 3787
spec 1664 223 1665
refl 3791
law 3795
subst 3793 3506 3609 3794 3796
+ 1 3511
= 3514 3798
= 212 1
* 5 3713
* 17 3724
= 3802 1
+ 5 61
= 25 42
spec 15 5 308
spec 3805 61 3806
+ 1161 56
+ 3677 66
= 3809 1
+ 5 56
+ 17 66
= 3812 25
refl 3811
law 3814
subst 3813 56 61 3691 3815
+ 1 66
= 3809 3817
refl 3808
law 3819
subst 3818 1161 5 3708 3820
subst 3810 3811 3804 3816 3821
spec 3716 1 3717
subst 3803 3808 3804 3822 3823
subst 3803 3804 3784 3807 3824
= 212 67
refl 200
law 3827
subst 3826 172 3713 3772 3828
subst 3800 3801 3784 3825 3829
subst 3799 200 3784 3830 3591
subst 3608 3791 3785 3797 3831
subst 3608 3785 3611 3790 3832
subst 3608 3611 3613 3783 3833
subst 3598 3504 118 3607 3834
mp 3510 3596 3835
intro 3836
+ 1076 242
= 3512 3838
= 3512 1
+ 17 246
+ 223 3841
+ 224 3842
* 17 3504
+ 3844 223
* 103 3600
+ 3846 242
= 1 3847
= 3847 1
+ 224 3841
+ 3850 223
+ 103 448
+ 223 3852
+ 3853 242
= 3854 1
+ 3841 223
+ 224 3856
+ 3852 242
+ 223 3858
+ 223 1
= 3859 3860
= 3858 1
+ 17 3609
+ 103 486
+ 242 104
= 3864 3865
+ 118 8
+ 5 119
= 3867 3868
all 3869
spec 34 17 308
spec 3870 223 3871
spec 3866 246 3872
+ 17 3506
+ 103 3511
= 3875 104
refl 3874
law 3877
subst 3876 3506 3609 3794 3878
+ 3852 1
+ 103 500
= 3880 3881
+ 1121 1
= 3883 3867
all 3884
spec 23 17 308
spec 3885 246 3886
spec 3882 223 3887
subst 3862 3874 3863 3879 3888
subst 3862 3863 3842 3873 3889
refl 3857
law 3891
subst 3861 3856 3842 3890 3892
+ 3853 1
+ 223 3880
= 3894 3895
+ 242 5
+ 3897 1
= 3898 1298
all 3899
spec 23 224 308
spec 3900 3841 3901
spec 3896 223 3902
subst 3855 3857 3843 3893 3903
= 3847 3687
= 3846 1
* 17 3658
* 103 3661
= 3908 1
+ 224 246
+ 17 3910
+ 103 3860
+ 223 104
= 3912 3913
spec 3870 224 3871
spec 3914 246 3915
* 17 3657
+ 3677 3917
* 103 51
* 103 3660
+ 3919 3920
= 3921 1
+ 17 3917
+ 103 3920
= 3924 104
= 3920 1
+ 67 246
+ 126 448
= 3928 1663
= 1076 226
spec 63 17 308
spec 3930 1 3931
refl 3927
law 3933
subst 3929 67 224 3932 3934
* 118 8
+ 335 1123
= 3936 3937
all 3938
spec 71 17 308
spec 3939 1 3940
spec 3697 103 3941
subst 3926 3927 3910 3935 3942
refl 3923
law 3944
subst 3925 3917 3910 3943 3945
+ 1 3920
= 3921 3947
spec 53 17 308
refl 3918
law 3950
subst 3948 3677 17 3949 3951
subst 3922 3923 3911 3946 3952
* 103 3713
+ 3919 1076
= 3954 3955
spec 3939 51 3940
spec 3956 3657 3957
subst 3909 3918 3911 3953 3958
subst 3909 3911 3850 3916 3959
= 3846 1076
refl 3844
law 3962
subst 3961 3504 3658 3774 3963
subst 3906 3907 3850 3960 3964
refl 3845
law 3966
subst 3905 3844 3850 3965 3967
subst 3849 3851 3843 3904 3968
subst 3848 3845 3843 3969 3967
+ 224 17
+ 3971 3609
+ 223 103
+ 242 448
+ 3973 3974
= 3975 1
+ 224 3863
+ 103 3974
+ 223 3978
= 3979 3860
refl 3977
law 3981
subst 3980 3863 3842 3873 3982
+ 3973 1
= 3984 3913
spec 3900 17 3901
spec 3985 3609 3986
subst 3976 3977 3843 3983 3987
+ 3971 3506
+ 3973 3511
= 3990 3984
refl 3989
law 3992
subst 3991 3506 3609 3794 3993
= 3512 3798
= 210 1
* 103 3724
= 3997 1
+ 17 224
= 104 3657
spec 15 17 308
spec 4000 224 4001
+ 3919 126
= 4003 1
+ 17 67
+ 103 126
= 4006 104
refl 4005
law 4008
subst 4007 67 224 3932 4009
+ 1 126
= 4003 4011
refl 3715
law 4013
subst 4012 3677 17 3949 4014
subst 4004 4005 3999 4010 4015
spec 3956 1 3957
subst 3998 3715 3999 4016 4017
subst 3998 3999 3971 4002 4018
= 210 1076
refl 199
law 4021
subst 4020 172 3713 3772 4022
subst 3996 3714 3971 4019 4023
subst 3995 199 3971 4024 3587
subst 3840 3989 3972 3994 4025
subst 3840 3972 3843 3988 4026
subst 3840 3843 3845 3970 4027
subst 3839 3504 118 3607 4028
mp 3508 3837 4029
intro 4030
+ 2422 5
= 1 4032
= 4032 1
+ 51 103
+ 4035 1
+ 51 118
+ 4037 5
= 4038 1
+ 4037 1
= 4040 3738
+ 3724 1
+ 51 8
= 4042 4043
all 4044
spec 23 51 308
spec 4045 103 4046
spec 4041 1 4047
subst 4039 3727 3658 3736 4048
= 4032 13
= 2422 1
+ 103 51
spec 3731 51 3732
+ 118 51
= 1 4054
= 4054 1
s 2491
s 2493
= 4058 172
refl 4057
law 4060
subst 4059 2491 103 2496 4061
addS 103 0
law 4063
subst 4056 4057 236 4062 4064
refl 4052
law 4066
subst 4055 4052 236 4065 4067
subst 4051 4052 4035 4053 4068
refl 237
law 4070
subst 4050 236 4035 4069 4071
subst 4034 4036 3658 4049 4072
subst 4033 237 3658 4073 4071
subst 3722 3658 237 4074 3774
subst 3722 237 118 308 4075
mp 3505 4031 4076
mp 108 308 4077
intro 4078
gen 4079
mp 240 308 4080
intro 4081
dne 4082
intro 4083
intro 4084
gen 4085
gen 4086
gen 4087
gen 4088
mp 263 3503 4089
intro 4090
= 3351 1642
imp 4092 80
all 4093
imp 4094 80
+ 843 882
= 3363 4096
imp 4097 80
all 4098
imp 4099 80
* 1 6
+ 3270 4101
= 4102 1642
spec 4098 4101 308
+ 1123 449
* 5 147
+ 4105 4106
+ 1076 882
= 4107 4108
= 1 282
+ 290 147
= 1 4111
refl 3600
law 4113
subst 4112 3600 290 308 4114
refl 290
law 4116
subst 4110 290 3600 4115 4117
* 118 4111
+ 4119 1084
+ 4120 4106
* 1 4111
+ 4122 882
= 4121 4123
= 1 1121
refl 104
law 4126
subst 4125 104 17 308 4127
subst 2511 17 104 4128 2519
* 1121 290
+ 4119 4130
+ 4131 4106
= 4132 1
+ 448 448
+ 103 4134
+ 223 4135
+ 1131 4136
+ 61 4137
+ 1 4138
* 104 3600
+ 4140 448
* 1121 4111
+ 4142 882
= 1 4143
= 4143 1
+ 1131 3853
+ 61 4146
+ 1 4147
+ 4148 448
+ 118 882
+ 242 4150
+ 2439 4151
+ 227 4152
+ 5 4153
+ 4154 882
= 4155 1
+ 4147 448
+ 1 4157
+ 4153 882
+ 5 4159
= 4160 8
= 4159 1
+ 4146 448
+ 61 4163
+ 4152 882
+ 227 4165
= 4166 3629
= 4165 1
+ 3853 448
+ 1131 4169
+ 4151 882
+ 2439 4171
+ 2439 1
= 4172 4173
= 4171 1
+ 3852 448
+ 223 4176
+ 4150 882
+ 242 4178
= 4179 486
+ 4150 1
+ 118 884
= 4181 4182
+ 290 5
+ 4184 1
= 4185 3740
all 4186
spec 23 103 308
spec 4187 448 4188
spec 4183 448 4189
refl 4177
law 4191
subst 4180 4176 4135 4190 4192
+ 4151 1
+ 242 4181
= 4194 4195
spec 1388 3852 1389
spec 4196 448 4197
subst 4175 4177 4136 4193 4198
refl 4170
law 4200
subst 4174 4169 4136 4199 4201
+ 4152 1
+ 2439 4194
= 4203 4204
+ 2459 5
+ 4206 1
+ 2459 8
= 4207 4208
all 4209
spec 23 1131 308
spec 4210 3853 4211
spec 4205 448 4212
subst 4168 4170 4137 4202 4213
refl 4164
law 4215
subst 4167 4163 4137 4214 4216
+ 4153 1
+ 227 4203
= 4218 4219
spec 3650 4146 3651
spec 4220 448 4221
subst 4162 4164 4138 4217 4222
refl 4158
law 4224
subst 4161 4157 4138 4223 4225
+ 4154 1
+ 5 4218
= 4227 4228
spec 22 4147 2032
spec 4229 448 4230
subst 4156 4158 4139 4226 4231
+ 1 882
= 4143 4233
= 4142 1
* 3657 3661
+ 17 290
+ 51 4237
* 3660 4238
= 4239 1
+ 61 1131
+ 1 4241
+ 4242 3853
+ 227 2439
+ 5 4244
+ 4245 4151
= 4246 1
+ 4241 3853
+ 1 4248
+ 4244 4151
+ 5 4250
= 4251 8
+ 4244 1
+ 227 4173
= 4253 4254
spec 3650 1131 3651
spec 4255 3853 4256
refl 4249
law 4258
subst 4252 4248 4147 4257 4259
+ 4245 1
+ 5 4253
= 4261 4262
spec 22 4241 2032
spec 4263 3853 4264
subst 4247 4249 4148 4260 4265
* 1 3661
+ 4267 3908
* 5 4238
* 118 4238
+ 4269 4270
= 4271 1
+ 4242 3908
+ 4245 4270
= 4274 4261
= 4270 1
+ 223 448
+ 103 4277
+ 118 486
+ 242 119
= 4279 4280
spec 3743 223 3744
spec 4281 448 4282
* 118 51
* 118 4237
+ 4284 4285
= 4286 1
+ 118 4285
= 4288 119
= 4285 1
+ 124 882
= 4291 4233
refl 3928
law 4293
subst 4292 126 223 1538 4294
* 118 25
+ 124 1123
= 4296 4297
* 290 8
* 290 5
+ 4300 1544
= 4299 4301
all 4302
spec 71 103 308
spec 4303 5 4304
spec 4298 118 4305
subst 4290 3928 4277 4295 4306
refl 3924
law 4308
subst 4289 3920 4277 4307 4309
+ 1 4285
= 4286 4311
spec 53 103 308
refl 3921
law 4314
subst 4312 3919 103 4313 4315
subst 4287 3924 4278 4310 4316
* 118 3713
+ 4284 1123
= 4318 4319
spec 4303 51 4304
spec 4320 3660 4321
subst 4276 3921 4278 4317 4322
subst 4276 4278 3853 4283 4323
refl 4273
law 4325
subst 4275 3908 3853 4324 4326
+ 1 4270
= 4271 4328
= 4269 1
* 1 3660
+ 52 4331
* 5 4237
+ 1161 4333
= 4334 1
+ 1 4331
+ 5 4333
= 4337 8
* 5 25
+ 227 56
= 4339 4340
spec 71 1 308
spec 70 5 4342
spec 4341 118 4343
refl 4336
law 4345
subst 4338 4331 4241 4344 4346
+ 1 4333
= 4334 4348
refl 4332
law 4350
subst 4349 52 1 1279 4351
subst 4335 4336 4242 4347 4352
= 3801 3808
spec 70 51 4342
spec 4354 3660 4355
subst 4330 4332 4242 4353 4356
refl 4268
law 4358
subst 4329 4267 4242 4357 4359
subst 4272 4273 4243 4327 4360
* 3660 1
+ 56 1123
= 4362 4363
spec 76 103 1287
spec 4364 3661 4365
subst 4240 4268 4243 4361 4366
subst 4240 4243 4148 4266 4367
* 3657 3600
* 3660 4111
= 4370 4362
= 4111 1
+ 51 17
+ 290 4373
= 4374 1
+ 290 17
+ 51 4376
= 4377 3713
+ 1 290
= 3532 4379
spec 15 118 308
spec 4380 5 4381
refl 3728
law 4383
subst 4378 1121 3660 4382 4384
+ 290 3713
+ 51 3532
= 4386 4387
all 777
spec 34 118 308
spec 4389 51 4390
spec 4388 5 4391
subst 4375 3728 3661 4385 4392
= 4111 3532
= 147 1
spec 3805 51 3806
+ 17 51
= 1 4397
= 4397 1
s 2510
= 4400 172
add0 5
law 4402
refl 3759
law 4404
subst 4401 3758 5 4403 4405
addS 5 0
law 4407
subst 4399 3759 6 4406 4408
refl 3753
law 4410
subst 4398 3753 6 4409 4411
subst 4395 3753 3724 4396 4412
subst 4394 6 3724 4413 4114
subst 4372 3725 3661 4393 4414
refl 4369
law 4416
subst 4371 3600 3661 4415 4417
= 4142 4122
refl 4140
law 4420
subst 4419 104 3657 3733 4421
subst 4235 4369 4236 4418 4422
subst 4235 4236 4148 4368 4423
refl 4141
law 4425
subst 4234 4140 4148 4424 4426
subst 4145 4149 4139 4232 4427
subst 4144 4141 4139 4428 4426
+ 1 61
+ 4137 4430
+ 882 882
+ 118 4432
+ 242 4433
+ 2439 4434
+ 5 227
+ 4435 4436
= 4437 1
+ 61 4136
+ 1 4439
+ 1131 4440
+ 227 4434
+ 5 4442
+ 2439 4443
= 4444 1
+ 1131 4439
+ 1 4446
+ 2439 4442
+ 5 4448
= 4449 8
+ 2439 3629
= 4451 4254
+ 2459 1
+ 5 4453
= 4208 4454
all 4455
spec 34 1131 308
spec 4456 61 4457
spec 4452 4136 4458
refl 4447
law 4460
subst 4450 4446 4138 4459 4461
+ 2439 8
+ 5 4173
= 4463 4464
spec 4456 1 4457
spec 4465 4439 4466
subst 4445 4447 4139 4462 4467
+ 4136 4430
+ 1131 4469
+ 4434 4436
+ 2439 4471
= 4472 4173
= 4471 1
+ 61 4135
+ 1 4475
+ 223 4476
+ 227 4433
+ 5 4478
+ 242 4479
= 4480 1
+ 223 4475
+ 1 4482
+ 242 4478
+ 5 4484
= 4485 8
+ 242 3629
+ 227 486
= 4487 4488
spec 1304 61 1305
spec 4489 4135 4490
refl 4483
law 4492
subst 4486 4482 4439 4491 4493
spec 1300 4475 1306
subst 4481 4483 4440 4494 4495
+ 4135 4430
+ 223 4497
+ 4433 4436
+ 242 4499
= 4500 486
= 4499 1
+ 61 4134
+ 1 4503
+ 103 4504
+ 227 4432
+ 5 4506
+ 118 4507
= 4508 1
+ 103 4503
+ 1 4510
+ 118 4506
+ 5 4512
= 4513 8
+ 118 3629
+ 227 119
= 4515 4516
spec 3743 61 3744
spec 4517 4134 4518
refl 4511
law 4520
subst 4514 4510 4475 4519 4521
spec 3743 1 3744
spec 3869 4503 4523
subst 4509 4511 4476 4522 4524
+ 4134 4430
+ 103 4526
+ 4432 4436
+ 118 4528
= 4529 119
= 4528 1
+ 61 448
+ 1 4532
+ 448 4533
+ 227 882
+ 5 4535
+ 882 4536
= 4537 1
+ 448 4532
+ 1 4539
+ 882 4535
+ 5 4541
= 4542 8
+ 882 3629
+ 227 884
= 4544 4545
* 290 282
+ 4547 8
+ 4547 1
+ 5 4549
= 4548 4550
all 4551
spec 34 448 308
spec 4552 61 4553
spec 4546 448 4554
refl 4540
law 4556
subst 4543 4539 4503 4555 4557
spec 4552 1 4553
spec 886 4532 4559
subst 4538 4540 4504 4558 4560
+ 448 4430
+ 448 4562
+ 882 4436
+ 882 4564
= 4565 884
= 4564 1
+ 448 61
+ 1 4568
+ 882 227
+ 5 4570
= 4571 8
= 884 4233
spec 15 448 308
spec 4573 61 4574
refl 4569
law 4576
subst 4572 4568 4532 4575 4577
spec 886 61 4559
subst 4567 4569 4533 4578 4579
refl 4563
law 4581
subst 4566 4562 4533 4580 4582
+ 4432 1
+ 882 884
= 4584 4585
+ 4547 5
+ 4587 1
= 4588 4548
all 4589
spec 23 448 308
spec 4590 448 4591
spec 4586 4430 4592
subst 4531 4563 4534 4583 4593
subst 4531 4534 4504 4561 4594
refl 4527
law 4596
subst 4530 4526 4504 4595 4597
+ 4433 1
+ 118 4584
= 4599 4600
spec 4187 4134 4188
spec 4601 4430 4602
subst 4502 4527 4505 4598 4603
subst 4502 4505 4476 4525 4604
refl 4498
law 4606
subst 4501 4497 4476 4605 4607
+ 4434 1
+ 242 4599
= 4609 4610
spec 1388 4135 1389
spec 4611 4430 4612
subst 4474 4498 4477 4608 4613
subst 4474 4477 4440 4496 4614
refl 4470
law 4616
subst 4473 4469 4440 4615 4617
+ 4435 1
+ 2439 4609
= 4619 4620
spec 4210 4136 4211
spec 4621 4430 4622
subst 4438 4470 4441 4618 4623
subst 4438 4441 4139 4468 4624
+ 4137 4101
+ 4435 4106
= 4627 4619
= 4106 1
* 1 3724
* 5 4373
= 4631 1
+ 52 61
+ 1161 227
+ 1 227
= 4634 4635
refl 4633
law 4637
subst 4636 52 1 1279 4638
spec 4354 5 4355
subst 4632 4633 4430 4639 4640
= 4106 56
refl 4101
law 4643
subst 4642 6 3724 4413 4644
subst 4629 4630 4430 4641 4645
refl 4626
law 4647
subst 4628 4101 4430 4646 4648
+ 1 4106
= 4132 4650
* 104 118
+ 3846 4652
= 4131 1
+ 1131 448
+ 3853 4655
+ 2439 882
+ 4151 4657
= 4658 1
+ 1131 4135
+ 223 4660
+ 242 4173
+ 2439 486
= 4662 4663
spec 1304 1131 1305
spec 4664 4135 4665
+ 3852 4655
+ 223 4667
+ 4150 4657
+ 242 4669
= 4670 486
= 4669 1
+ 1131 4134
+ 103 4673
+ 118 4173
+ 2439 119
= 4675 4676
spec 3743 1131 3744
spec 4677 4134 4678
+ 448 4655
+ 103 4680
+ 882 4657
+ 118 4682
= 4683 119
+ 882 4173
+ 2439 884
= 4685 4686
spec 4552 1131 4553
spec 4687 448 4688
refl 4681
law 4690
subst 4684 4680 4673 4689 4691
spec 4183 4655 4189
subst 4672 4681 4674 4692 4693
subst 4672 4674 4660 4679 4694
refl 4668
law 4696
subst 4671 4667 4660 4695 4697
spec 4196 4655 4197
subst 4659 4668 4661 4698 4699
subst 4659 4661 4137 4666 4700
+ 3853 4652
+ 4151 4130
= 4703 4194
= 4130 1
* 3657 118
spec 4364 118 4365
= 4130 1084
refl 4652
law 4709
subst 4708 104 3657 3733 4710
subst 4705 4706 4655 4707 4711
refl 4702
law 4713
subst 4704 4652 4655 4712 4714
+ 1 4130
= 4131 4716
= 4119 1
= 4119 1123
refl 3846
law 4720
subst 4719 3600 3661 4415 4721
subst 4718 3908 3853 4324 4722
refl 4653
law 4724
subst 4717 3846 3853 4723 4725
subst 4654 4702 4656 4715 4726
subst 4654 4656 4137 4701 4727
+ 4653 4101
refl 4729
law 4730
subst 4651 4653 4137 4728 4731
subst 4133 4626 4431 4649 4732
subst 4133 4431 4139 4625 4733
subst 4133 4139 4141 4429 4734
subst 4124 104 17 4129 4735
subst 4109 3600 290 4118 4736
mp 4103 4104 4737
intro 4738
mp 4100 308 4739
intro 4740
gen 4741
mp 107 308 4742
intro 4743
dne 4744
intro 4745
mp 3505 4746 4076
mp 4095 308 4747
intro 4748
gen 4749
mp 240 308 4750
intro 4751
dne 4752
intro 4753
intro 4754
gen 4755
gen 4756
gen 4757
gen 4758
mp 257 4091 4759
intro 4760
imp 123 80
= 104 118
imp 4763 80
all 4764
imp 4765 80
imp 3481 80
+ 224 223
+ 227 226
= 4768 4769
spec 177 1 308
mp 171 4771 308
+ 118 172
= 4773 290
* 103 172
+ 4775 3974
+ 199 3974
= 4776 4777
= 4775 199
* 118 172
= 4780 4775
imp 4781 3402
* 290 172
= 4783 200
= 290 5
imp 4784 4785
all 4786
spec 208 103 308
spec 4787 17 4788
spec 4782 1 4789
= 3520 211
= 3519 210
imp 4791 4792
* 290 147
+ 4794 1
= 4795 8
= 4794 5
imp 4796 4797
all 4798
spec 40 4775 308
spec 4799 199 4800
spec 4793 3974 4801
mp 4778 4802 308
mp 4779 4790 4803
intro 4804
+ 449 882
+ 3519 4806
= 4807 1
* 103 4773
+ 242 4809
+ 290 6
* 118 4811
+ 449 4812
= 4813 1
* 17 4773
+ 448 4815
* 103 4811
+ 882 4817
= 4818 1
+ 17 3974
+ 224 4820
+ 210 4806
= 1 4822
= 4822 1
+ 3971 3974
spec 3985 3974 3986
+ 1 4806
= 4822 4827
refl 4777
law 4829
subst 4828 199 3971 4024 4830
subst 4824 4825 4821 4826 4831
subst 4823 4777 4821 4832 4830
+ 224 3621
+ 448 4834
+ 103 449
+ 223 4836
+ 882 4837
= 4838 1
+ 448 3621
+ 224 4840
+ 882 4836
+ 223 4842
= 4843 3860
= 4842 1
+ 17 3511
+ 103 3579
= 4847 104
spec 4573 242 4574
refl 4846
law 4850
subst 4848 3511 3974 4849 4851
+ 882 104
+ 103 884
= 4853 4854
spec 4552 17 4553
spec 4855 242 4856
subst 4845 4846 4820 4852 4857
refl 4841
law 4859
subst 4844 4840 4820 4858 4860
+ 882 3860
+ 223 884
= 4862 4863
spec 4552 224 4553
spec 4864 3621 4865
subst 4839 4841 4821 4861 4866
= 4818 884
= 4817 1
+ 51 3730
* 17 4870
+ 5 290
+ 51 4872
* 103 4873
= 4874 1
+ 224 242
+ 17 4876
spec 3914 242 3915
* 17 3730
+ 3677 4879
* 103 4872
+ 3919 4881
= 4882 1
+ 17 4879
+ 103 4881
= 4885 104
= 4881 1
+ 67 242
+ 126 449
= 4889 1529
refl 4888
law 4891
subst 4890 67 224 3932 4892
spec 3697 118 3941
subst 4887 4888 4876 4893 4894
refl 4884
law 4896
subst 4886 4879 4876 4895 4897
+ 1 4881
= 4882 4899
refl 4880
law 4901
subst 4900 3677 17 3949 4902
subst 4883 4884 4877 4898 4903
spec 3956 3730 3957
subst 4875 4880 4877 4904 4905
subst 4875 4877 4834 4878 4906
= 4817 1076
= 4811 1
+ 290 3724
= 4910 1
+ 51 4184
= 4912 3713
spec 4380 1 4381
refl 3738
law 4915
subst 4913 119 3730 4914 4916
spec 4388 1 4391
subst 4911 3738 4870 4917 4918
= 4811 3532
refl 4773
law 4921
subst 4920 172 3713 3772 4922
subst 4909 3737 4870 4919 4923
refl 4815
law 4925
subst 4908 4773 4870 4924 4926
subst 4869 4871 4834 4907 4927
refl 4816
law 4929
subst 4868 4815 4834 4928 4930
subst 4819 4835 4821 4867 4931
subst 4819 4821 4777 4833 4932
+ 449 1123
+ 882 1076
= 4934 4935
= 1 4811
subst 4937 4773 290 308 4922
subst 4936 290 4773 4938 308
subst 4814 4816 4777 4933 4939
+ 242 3852
+ 226 4941
= 1 4813
+ 226 3852
+ 242 4944
+ 245 1
+ 449 4946
+ 245 502
= 4947 4948
spec 1320 226 1321
spec 4949 3852 4950
= 4813 502
= 4812 1
* 103 4870
* 118 4873
= 4955 1
+ 226 448
+ 103 4957
+ 118 4946
+ 245 119
= 4959 4960
spec 3743 226 3744
spec 4961 448 4962
* 103 3730
+ 3919 4964
* 118 4872
+ 4284 4966
= 4967 1
+ 103 4964
+ 118 4966
= 4970 119
= 4966 1
+ 1076 448
+ 335 882
= 4974 4233
spec 1536 1 1537
refl 4973
law 4977
subst 4975 1076 226 4976 4978
spec 4303 1 4304
spec 3938 118 4980
subst 4972 4973 4957 4979 4981
refl 4969
law 4983
subst 4971 4964 4957 4982 4984
+ 1 4966
= 4967 4986
refl 4965
law 4988
subst 4987 3919 103 4313 4989
subst 4968 4969 4958 4985 4990
spec 4320 3730 4321
subst 4956 4965 4958 4991 4992
subst 4956 4958 4944 4963 4993
= 4812 1123
refl 4809
law 4996
subst 4995 4773 4870 4924 4997
subst 4953 4954 4944 4994 4998
refl 4810
law 5000
subst 4952 4809 4944 4999 5001
subst 4814 4945 4942 4951 5002
subst 4943 4810 4942 5003 5001
+ 226 103
+ 5005 3974
+ 245 118
+ 5007 4806
= 5008 1
+ 226 3978
+ 118 4806
+ 245 5011
= 5012 4946
+ 118 502
+ 449 119
= 5014 5015
spec 3743 242 3744
spec 5016 448 5017
refl 5010
law 5019
subst 5013 3978 4941 5018 5020
+ 5007 1
= 5022 4960
+ 447 5
+ 5024 1
= 5025 855
all 5026
spec 23 226 308
spec 5027 103 5028
spec 5023 3974 5029
subst 5009 5010 4942 5021 5030
= 4807 4827
= 3519 1
* 118 3724
= 5034 1
+ 103 226
spec 3731 226 3732
+ 4284 335
= 5038 1
+ 103 1076
+ 118 335
= 5041 119
refl 5040
law 5043
subst 5042 1076 226 4976 5044
+ 1 335
= 5038 5046
refl 3955
law 5048
subst 5047 3919 103 4313 5049
subst 5039 5040 5036 5045 5050
spec 4320 1 4321
subst 5035 3955 5036 5051 5052
subst 5035 5036 5005 5037 5053
= 3519 1123
refl 4775
law 5056
subst 5055 172 3713 3772 5057
subst 5033 3954 5005 5054 5058
refl 4776
law 5060
subst 5032 4775 5005 5059 5061
subst 4808 5006 4942 5031 5062
subst 4808 4942 4810 5004 5063
subst 4808 4810 4777 4940 5064
mp 4778 4805 5065
intro 5066
= 3532 282
= 1 6
subst 3286 5 172 308 3288
refl 172
law 5071
subst 5069 172 5 5070 5072
subst 5068 5 172 5073 308
mp 4774 5067 5074
mp 221 308 5075
intro 5076
gen 5077
mp 175 4772 5078
intro 5079
dne 5080
intro 5081
= 103 118
= 118 1
= 118 119
= 1 5
refl 1
law 5087
subst 5086 1 0 308 5088
subst 5085 0 1 5089 2499
subst 5084 104 118 308 5090
mp 5083 308 5091
intro 5092
mp 171 5082 5093
mp 37 308 5094
intro 5095
gen 5096
mp 4765 308 5097
intro 5098
dne 5099
intro 5100
= 1508 1
= 1 1662
+ 246 1
+ 1 246
= 5104 5105
spec 15 227 308
spec 5106 226 5107
refl 4769
law 5109
subst 5103 4769 228 5108 5110
subst 3277 228 4769 5111 308
= 1 243
= 486 3687
spec 15 223 308
spec 5114 224 5115
refl 225
law 5117
subst 5113 225 4768 5116 5118
subst 5102 225 4769 5112 5119
mp 4770 5101 5120
intro 5121
subst 2511 17 103 308 2519
mp 221 308 5123
intro 5124
mp 4767 5122 5125
intro 5126
= 3532 5
imp 5128 80
all 5129
imp 5130 80
imp 5131 80
= 8 290
imp 5133 80
all 5134
imp 5135 80
imp 5132 5136
spec 185 103 308
spec 5137 17 5138
mp 4762 5139 308
mp 4766 5127 5140
mp 95 308 5141
intro 5142
+ 290 172
= 5144 118
+ 449 447
+ 199 5146
+ 4775 5146
= 5147 5148
= 199 4775
= 4775 4780
imp 5151 5083
= 4780 200
= 118 5
imp 5153 5154
all 5155
spec 208 17 308
spec 5156 103 5157
spec 5152 1 5158
= 211 3520
= 210 3519
imp 5160 5161
= 3553 8
= 3544 5
imp 5163 5164
all 5165
spec 40 199 308
spec 5166 4775 5167
spec 5162 5146 5168
mp 5149 5169 308
mp 5150 5159 5170
subst 2511 17 103 5171 2519
intro 5172
+ 1240 843
+ 210 5174
= 5175 1
* 17 5144
+ 449 5177
+ 282 6
* 103 5179
+ 1240 5180
= 5181 1
* 103 5144
+ 447 5183
* 118 5179
+ 843 5185
= 5186 1
+ 447 4836
+ 226 5188
+ 3519 5174
= 1 5190
= 5190 1
+ 447 449
+ 5005 5193
+ 843 1240
+ 5007 5195
= 5196 1
+ 103 5193
+ 226 5198
+ 118 5195
+ 245 5200
= 5201 4946
+ 118 845
+ 843 119
= 5203 5204
spec 3743 447 3744
spec 5205 449 5206
refl 5199
law 5208
subst 5202 5198 5188 5207 5209
spec 5023 5193 5029
subst 5197 5199 5189 5210 5211
+ 5005 5146
+ 5007 5174
= 5214 5022
+ 1 1240
= 1317 5216
spec 15 449 308
spec 5217 447 5218
refl 5213
law 5220
subst 5215 5146 5193 5219 5221
+ 1 5174
= 5190 5223
refl 5148
law 5225
subst 5224 4775 5005 5059 5226
subst 5192 5213 5194 5222 5227
subst 5192 5194 5189 5212 5228
subst 5191 5148 5189 5229 5226
+ 226 4836
+ 447 5231
+ 843 4946
+ 245 845
= 5233 5234
+ 286 8
+ 5 1343
= 5236 5237
all 5238
spec 34 447 308
spec 5239 226 5240
spec 5235 4836 5241
= 5186 845
= 5185 1
+ 51 4379
* 103 5245
+ 5 282
+ 51 5247
* 118 5248
= 5249 1
+ 226 449
+ 103 5251
spec 4961 449 4962
* 103 4379
+ 3919 5254
* 118 5247
+ 4284 5256
= 5257 1
+ 103 5254
+ 118 5256
= 5260 119
= 5256 1
+ 1076 449
+ 335 1240
= 5264 5216
refl 5263
law 5266
subst 5265 1076 226 4976 5267
spec 3938 290 4980
subst 5262 5263 5251 5268 5269
refl 5259
law 5271
subst 5261 5254 5251 5270 5272
+ 1 5256
= 5257 5274
refl 5255
law 5276
subst 5275 3919 103 4313 5277
subst 5258 5259 5252 5273 5278
spec 4320 4379 4321
subst 5250 5255 5252 5279 5280
subst 5250 5252 5231 5253 5281
= 5185 1123
= 5179 1
+ 282 3724
= 5285 1
+ 51 2449
= 5287 3713
spec 1519 1 1520
refl 4387
law 5290
subst 5288 3532 4379 5289 5291
+ 282 3713
+ 51 716
= 5293 5294
spec 723 51 724
spec 5295 1 5296
subst 5286 4387 5245 5292 5297
= 5179 716
refl 5144
law 5300
subst 5299 172 3713 3772 5301
subst 5284 4386 5245 5298 5302
refl 5183
law 5304
subst 5283 5144 5245 5303 5305
subst 5244 5246 5231 5282 5306
refl 5184
law 5308
subst 5243 5183 5231 5307 5309
subst 5187 5232 5189 5242 5310
subst 5187 5189 5148 5230 5311
+ 1240 1076
+ 843 1123
= 5313 5314
= 1 5179
subst 5316 5144 118 308 5301
subst 5315 118 5144 5317 308
subst 5182 5184 5148 5312 5318
+ 17 5193
+ 224 5320
= 1 5181
+ 17 447
+ 224 5323
+ 449 5324
+ 103 843
+ 223 5326
+ 1240 5327
= 5328 1
+ 449 5323
+ 224 5330
+ 1240 5326
+ 223 5332
= 5333 3860
= 5332 1
+ 17 5146
+ 103 5174
= 5337 104
refl 5336
law 5339
subst 5338 5146 5193 5219 5340
+ 1240 104
+ 103 1317
= 5342 5343
* 290 285
+ 5345 8
+ 5345 1
+ 5 5347
= 5346 5348
all 5349
spec 34 449 308
spec 5350 17 5351
spec 5344 447 5352
subst 5335 5336 5320 5341 5353
refl 5331
law 5355
subst 5334 5330 5320 5354 5356
+ 1240 3860
+ 223 1317
= 5358 5359
spec 5350 224 5351
spec 5360 5323 5361
subst 5329 5331 5321 5357 5362
= 5181 1317
= 5180 1
* 17 5245
* 103 5248
= 5367 1
+ 224 447
+ 17 5369
spec 3914 447 3915
* 17 4379
+ 3677 5372
* 103 5247
+ 3919 5374
= 5375 1
+ 17 5372
+ 103 5374
= 5378 104
= 5374 1
+ 67 447
+ 126 843
+ 1 843
= 5382 5383
refl 5381
law 5385
subst 5384 67 224 3932 5386
spec 3697 290 3941
subst 5380 5381 5369 5387 5388
refl 5377
law 5390
subst 5379 5372 5369 5389 5391
+ 1 5374
= 5375 5393
refl 5373
law 5395
subst 5394 3677 17 3949 5396
subst 5376 5377 5370 5392 5397
spec 3956 4379 3957
subst 5368 5373 5370 5398 5399
subst 5368 5370 5324 5371 5400
= 5180 1076
refl 5177
law 5403
subst 5402 5144 5245 5303 5404
subst 5365 5366 5324 5401 5405
refl 5178
law 5407
subst 5364 5177 5324 5406 5408
subst 5182 5325 5321 5363 5409
subst 5322 5178 5321 5410 5408
+ 3971 5193
spec 3985 5193 3986
+ 3971 5146
+ 3973 5174
= 5415 3984
refl 5414
law 5417
subst 5416 5146 5193 5219 5418
= 5175 5223
refl 5147
law 5421
subst 5420 199 3971 4024 5422
subst 5176 5414 5412 5419 5423
subst 5176 5412 5321 5413 5424
subst 5176 5321 5178 5411 5425
subst 5176 5178 5148 5319 5426
mp 5149 5173 5427
intro 5428
= 716 290
subst 5430 5 172 5073 308
mp 5145 5429 5431
mp 221 308 5432
intro 5433
gen 5434
mp 175 4772 5435
intro 5436
dne 5437
intro 5438
= 290 1
= 290 3532
= 1 2503
add0 118
law 5443
refl 2493
law 5445
subst 5442 2493 118 5444 5446
subst 5441 0 1 5089 5447
subst 5440 119 103 308 5448
mp 3402 308 5449
intro 5450
mp 171 5439 5451
mp 37 308 5452
intro 5453
gen 5454
mp 122 308 5455
intro 5456
dne 5457
mp 95 308 5458
intro 5459
mp 4762 5143 5460
intro 5461
dne 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 235 4761 5469
intro 5470
imp 108 80
imp 3486 3468
spec 101 17 308
spec 5473 5 5474
imp 4779 221
spec 5156 5 5157
spec 5476 1 5477
+ 212 1
= 5479 210
imp 5480 80
all 5481
imp 5482 80
= 3553 5
imp 5484 80
all 5485
imp 5486 80
= 8 3544
imp 5488 80
all 5489
imp 5490 80
imp 5491 3996
imp 5487 5492
spec 193 199 308
spec 5493 200 5494
mp 216 5495 308
= 7 6
imp 5497 80
all 5498
imp 5499 80
= 25 103
imp 5501 80
all 5502
imp 5503 80
+ 3547 1
= 5505 335
imp 5506 80
all 5507
imp 5508 80
imp 165 5509
imp 4766 5510
= 119 290
imp 5512 80
all 5513
imp 5514 80
= 125 4300
imp 5516 80
all 5517
imp 5518 80
imp 99 5519
imp 5515 5520
all 5521
= 3532 103
imp 5523 80
all 5524
imp 5525 80
+ 385 1
= 5527 126
imp 5528 80
all 5529
imp 5530 80
imp 99 5531
imp 5526 5532
all 5533
all 5534
spec 135 5 308
spec 5535 17 5536
spec 5522 172 5537
spec 5511 172 5538
imp 3468 80
= 8 118
imp 5541 80
all 5542
imp 5543 80
imp 5540 5544
spec 185 17 308
spec 5545 5 5546
mp 5472 5547 308
mp 5504 5539 5548
spec 83 172 308
mp 5500 5549 5550
mp 5483 5496 5551
mp 201 5478 5552
mp 37 5475 5553
mp 108 308 5554
intro 5555
mp 108 308 308
intro 5557
mp 5472 5556 5558
intro 5559
dne 5560
intro 5561
gen 5562
gen 5563
gen 5564
mp 220 5471 5565
intro 5566
= 200 199
imp 5150 3481
imp 4766 5569
= 4775 200
= 103 5
imp 5571 5572
imp 3464 5573
all 5574
spec 205 5 308
spec 5575 17 5576
spec 5570 1 5577
mp 5504 5578 5548
= 1 210
subst 5580 199 200 308 4022
mp 5568 5579 5581
subst 3286 5 17 5582 3288
mp 37 308 5583
intro 5584
imp 123 5476
imp 3536 5155
all 5587
spec 205 17 308
spec 5588 5 5589
spec 5586 1 5590
mp 108 5591 308
mp 201 5592 308
mp 37 308 5593
intro 5594
mp 5472 5585 5595
intro 5596
dne 5597
intro 5598
gen 5599
gen 5600
gen 5601
mp 209 5567 5602
intro 5603
= 4101 0
subst 5084 104 17 308 5090
intro 5606
+ 61 1
= 5608 0
= 3629 0
imp 5610 170
spec 197 61 308
spec 5611 1 5612
+ 227 5
= 5614 1
= 1 4106
mulS 1 5
law 5617
subst 5616 4101 5608 5618 4644
subst 5615 4101 0 308 5619
mp 5609 5613 5620
mp 170 5607 5621
intro 5622
+ 210 4101
+ 210 0
= 5624 5625
= 4650 3756
= 4106 0
imp 5627 5628
* 17 236
+ 1 5630
= 5631 13
= 5630 5
imp 5632 5633
all 5634
spec 46 4101 308
spec 5635 0 5636
spec 5629 210 5637
+ 3544 4106
= 5639 1
* 104 6
* 1121 147
= 5642 1
= 3547 1
+ 3544 0
= 1 5645
add0 210
law 5647
refl 5625
law 5649
subst 5646 5625 210 5648 5650
= 1 3544
refl 210
law 5653
subst 5652 210 212 308 5654
subst 5644 210 5625 5651 5655
* 1 147
= 5642 5657
refl 5641
law 5659
subst 5658 104 17 308 5660
subst 5643 212 5625 5656 5661
+ 61 3973
+ 1 5663
= 1 5642
* 3657 3724
* 3660 4373
= 5667 1
+ 4430 3973
+ 4436 1
+ 5 3629
= 5670 5671
spec 22 61 2032
spec 5672 3973 5673
+ 4630 3997
* 118 4373
+ 4631 5676
= 5677 1
+ 4430 3997
+ 4436 5676
= 5680 5670
= 5676 1
+ 103 223
spec 3731 223 3732
+ 4284 124
= 5685 1
+ 118 124
= 5687 119
refl 4006
law 5689
subst 5688 126 223 1538 5690
= 5685 1542
refl 4003
law 5693
subst 5692 3919 103 4313 5694
subst 5686 4006 5683 5691 5695
spec 4320 5 4321
subst 5682 4003 5683 5696 5697
subst 5682 5683 3973 5684 5698
refl 5679
law 5700
subst 5681 3997 3973 5699 5701
+ 1 5676
= 5677 5703
refl 5675
law 5705
subst 5704 4630 4430 4641 5706
subst 5678 5679 5669 5702 5707
spec 4364 3724 4365
subst 5668 5675 5669 5708 5709
subst 5668 5669 5664 5674 5710
* 3657 6
* 3660 147
= 5713 4362
refl 5712
law 5715
subst 5714 6 3724 4413 5716
subst 5658 104 3657 3733 5660
subst 5643 5712 5666 5717 5718
subst 5643 5666 5664 5711 5719
subst 5665 5641 5664 5720 5660
+ 3973 4430
+ 242 118
+ 5723 4436
= 5724 1
+ 61 103
+ 1 5726
+ 223 5727
+ 227 118
+ 5 5729
+ 242 5730
= 5731 1
+ 223 5726
+ 1 5733
+ 242 5729
+ 5 5735
= 5736 8
spec 4489 103 4490
refl 5734
law 5739
subst 5737 5733 5663 5738 5740
spec 1300 5726 1306
subst 5732 5734 5664 5741 5742
+ 103 4430
+ 223 5744
+ 118 4436
+ 242 5746
= 5747 486
= 5746 1
+ 103 61
+ 1 5750
+ 118 227
+ 5 5752
= 5753 8
spec 3731 61 3732
refl 5751
law 5756
subst 5754 5750 5726 5755 5757
spec 3869 61 4523
subst 5749 5751 5727 5758 5759
refl 5745
law 5761
subst 5748 5744 5727 5760 5762
+ 5723 1
= 5764 4280
spec 1388 103 1389
spec 5765 4430 5766
subst 5725 5745 5728 5763 5767
subst 5725 5728 5664 5743 5768
+ 3973 4101
+ 5723 4106
= 5771 5764
refl 5770
law 5773
subst 5772 4101 4430 4646 5774
= 5639 4650
= 3544 1
= 3544 1123
subst 5778 6 3724 4413 5654
subst 5777 3997 3973 5699 5779
refl 5624
law 5781
subst 5776 210 3973 5780 5782
subst 5640 5770 5722 5775 5783
subst 5640 5722 5664 5769 5784
subst 5640 5664 5641 5721 5785
subst 5640 5641 5625 5662 5786
mp 5626 5638 5787
mp 5605 5623 5788
mp 221 308 5789
intro 5790
gen 5791
mp 107 308 5792
intro 5793
dne 5794
intro 5795
intro 5796
gen 5797
gen 5798
gen 5799
mp 206 5604 5800
intro 5801
+ 5 172
= 5803 0
= 172 0
imp 5804 5805
imp 196 5806
all 5807
= 3756 0
= 0 0
imp 5809 5810
ind 196
refl 0
law 5813
intro 5814
mp 5811 5812 5815
= 9 0
nz 8
law 5818
s 18
= 5820 1
+ 17 6
= 1 5822
addS 5 1
law 5824
refl 5803
law 5826
subst 5823 5803 9 5825 5827
subst 5821 5803 0 308 5828
mp 5817 5819 5829
intro 5830
dne 5831
intro 5832
intro 5833
gen 5834
mp 5808 5816 5835
gen 5836
mp 198 5802 5837
intro 5838
= 148 17
imp 5840 80
all 5841
imp 5842 80
spec 160 5 308
= 237 17
imp 5845 80
all 5846
imp 5847 80
imp 99 3264
imp 5848 5849
= 2423 17
imp 5851 80
all 5852
imp 5853 80
imp 99 3485
imp 5854 5855
all 5856
spec 116 6 308
spec 5857 1 5858
spec 5850 5 5859
mp 166 3269 308
mp 165 5860 5861
mp 183 5862 308
mp 5843 5844 5863
intro 5864
dne 5865
intro 5866
intro 5867
gen 5868
gen 5869
mp 194 5839 5870
intro 5871
spec 2425 1 308
+ 118 17
= 1 5874
refl 137
law 5876
subst 5875 137 17 308 5877
subst 2511 17 137 5878 2519
= 4032 119
subst 3601 3504 3658 3774 3603
subst 4034 3658 3504 5881 4073
subst 5880 172 5 5070 5882
subst 4034 137 17 5879 5883
mp 5845 5873 5884
intro 5885
mp 2427 308 5886
intro 5887
gen 5888
mp 175 4772 5889
intro 5890
dne 5891
mp 5848 308 5892
intro 5893
= 103 104
subst 5895 0 1 5089 2517
subst 3486 25 5 308 5896
mp 37 308 5897
intro 5898
dne 5899
mp 5848 308 5900
intro 5901
mp 171 5894 5902
intro 5903
dne 5904
mp 5848 308 5905
intro 5906
gen 5907
mp 98 308 5908
intro 5909
dne 5910
intro 5911
intro 5912
gen 5913
gen 5914
mp 190 5872 5915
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
= 8 2422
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
spec 5545 1 308
= 2423 6
imp 5957 80
all 5958
imp 5959 80
imp 3468 5960
spec 154 17 308
spec 5961 1 5962
mp 112 5963 308
subst 3485 172 5 5070 5964
mp 5848 308 5965
intro 5966
mp 5955 5956 5967
mp 5952 5954 5968
subst 5948 172 5 5070 5969
mp 5944 308 5970
intro 5971
gen 5972
mp 175 4772 5973
intro 5974
dne 5975
mp 5922 308 5976
intro 5977
= 8 236
imp 5979 80
all 5980
imp 5981 80
spec 88 6 308
subst 5982 0 1 5089 5983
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
imp 5805 80
= 6 172
imp 5998 80
all 5999
imp 6000 80
imp 5997 6001
imp 177 6002
all 6003
imp 5810 80
= 0 172
imp 6006 80
all 6007
imp 6008 80
imp 6005 6009
ind 177
mp 5810 308 5814
intro 6012
dne 6013
intro 6014
mp 6010 6011 6015
= 172 172
spec 5999 1 308
mp 6017 6018 5072
intro 6019
intro 6020
intro 6021
gen 6022
mp 6004 6016 6023
mp 178 5996 6024
intro 6025
mp 165 5860 308
spec 101 1 308
spec 100 5 6028
mp 5086 6029 3289
mp 183 6027 6030
mp 5843 5844 6031
intro 6032
intro 6033
gen 6034
gen 6035
mp 169 6026 6036
intro 6037
nz 1
law 6039
= 5803 3758
+ 1 6
= 6042 3756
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
= 5822 1
+ 147 5
= 6055 1
= 1 2510
refl 3758
law 6058
subst 6057 3758 5 4403 6059
subst 6056 5 3758 6060 308
+ 51 13
= 1 6055
+ 4373 5
= 6064 1
+ 51 18
= 6066 3713
spec 3805 1 3806
refl 4043
law 6069
subst 6067 8 13 6068 6070
+ 4373 1
+ 51 25
= 6072 6073
spec 4045 5 4046
spec 6074 1 6075
subst 6065 4043 6062 6071 6076
= 6055 13
refl 7
law 6079
subst 6078 6 3724 4413 6080
subst 6056 4042 6062 6077 6081
subst 6063 7 6062 6082 6080
+ 5 3713
+ 17 3724
= 6085 1
+ 17 3713
= 6087 6073
spec 3671 51 3672
spec 6088 1 6089
subst 6086 4043 6062 6071 6090
= 5822 25
subst 6092 172 3713 3772 5827
subst 6054 6084 6062 6091 6093
subst 6054 6062 7 6083 6094
subst 6054 7 3758 6061 6095
mp 6041 6053 6096
mp 5805 6040 6097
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
subst 3286 5 25 6119 3288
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
+ 1 4373
= 6084 4043
spec 34 1 308
spec 33 51 6133
spec 6132 17 6134
+ 1 4397
+ 5 4052
= 6137 8
spec 4000 51 4001
refl 6136
law 6140
subst 6138 4397 4373 6139 6141
+ 6128 1
= 6143 3669
spec 22 17 2032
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
spec 4000 1 4001
refl 6123
law 6169
subst 6167 25 42 6168 6170
subst 6126 6149 6127 6166 6171
subst 6126 6127 6122 6148 6172
subst 6125 6123 6122 6173 6170
+ 4035 5
= 6175 1
+ 51 137
= 6177 3713
refl 6073
law 6179
subst 6178 25 42 6168 6180
= 4036 3727
spec 4045 17 4046
spec 6182 1 6183
subst 6176 6073 6122 6181 6184
= 6114 13
= 236 1
= 1 4052
= 4052 1
= 4057 172
refl 4400
law 6191
subst 6190 2510 17 2514 6192
addS 17 0
law 6194
subst 6189 4400 147 6193 6195
refl 4397
law 6197
subst 6188 4397 147 6196 6198
subst 6187 4397 4373 6139 6199
refl 148
law 6201
subst 6186 147 4373 6200 6202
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
= 3883 104
= 1121 103
imp 6223 6224
+ 4376 1
= 6226 8
= 4376 5
imp 6227 6228
all 6229
spec 40 104 308
spec 6230 17 6231
spec 6225 5 6232
+ 1121 17
= 6234 1
+ 1 6128
+ 5874 5
= 1 6237
= 6237 1
+ 17 118
+ 6240 5
= 6241 1
+ 5 3657
spec 3671 1 3672
spec 32 103 6244
+ 17 1121
= 6246 25
refl 3669
law 6248
subst 6247 104 3657 3733 6249
+ 6240 1
+ 17 119
= 6251 6252
spec 3636 103 3637
spec 6253 1 6254
subst 6242 3669 6243 6250 6255
subst 6242 6243 6236 6245 6256
= 6237 13
spec 3731 5 3732
refl 138
law 6260
subst 6258 137 6128 6259 6261
subst 6239 6143 6236 6257 6262
subst 6238 138 6236 6263 6261
+ 3657 5
+ 3660 17
= 6266 1
+ 1 137
+ 5 5874
= 6269 8
refl 6268
law 6271
subst 6270 137 6128 6259 6272
+ 3660 1
= 6274 3868
spec 22 103 2032
spec 6275 5 6276
subst 6267 6268 6236 6273 6277
= 6234 42
refl 6221
law 6280
subst 6279 104 3657 3733 6281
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
+ 380 1
= 6301 124
imp 6302 80
all 6303
imp 6304 80
* 282 118
+ 6306 1
= 6307 380
imp 6308 80
all 6309
imp 6310 80
+ 223 1123
+ 380 6312
= 6313 124
spec 6309 6312 308
+ 242 61
+ 6306 6316
= 6317 226
+ 282 17
= 1 6319
refl 4184
law 6321
subst 6320 4184 118 308 6322
subst 3599 118 4184 6323 3606
* 6319 5
+ 242 6325
+ 6306 6326
* 6319 1
= 6327 6328
= 6327 1
+ 223 449
+ 1084 6331
+ 61 6332
* 4184 104
* 6319 1121
= 1 6335
= 6335 1
* 4872 3657
+ 17 282
* 6339 3660
= 6340 1
+ 1084 449
+ 3664 6342
+ 227 242
+ 2456 1240
+ 6344 6345
= 6346 1
+ 223 6342
+ 61 6348
+ 242 6345
+ 227 6350
= 6351 3629
+ 2456 1
+ 242 6353
+ 2456 486
= 6354 6355
spec 1304 1084 1305
spec 6356 449 6357
refl 6349
law 6359
subst 6352 6348 6332 6358 6360
+ 6344 1
= 6362 4488
spec 3650 223 3651
spec 6363 6342 6364
subst 6347 6349 6333 6361 6365
* 290 3657
+ 3675 6367
* 282 3660
+ 3678 6369
= 6370 1
+ 3664 6367
+ 6344 6369
= 6373 6362
= 6369 1
+ 1544 380
* 282 5
+ 6377 6306
= 6378 1
+ 1084 380
+ 2456 6306
= 6381 6353
= 2299 3420
spec 63 290 308
spec 6383 103 6384
refl 6380
law 6386
subst 6382 380 449 6385 6387
+ 1 6306
= 6378 6389
spec 6383 1 6384
refl 6376
law 6392
subst 6390 1544 1084 6391 6393
subst 6379 6380 6342 6388 6394
* 282 8
+ 6377 2299
= 6396 6397
* 285 8
* 285 5
+ 6400 1604
= 6399 6401
all 6402
spec 71 290 308
spec 6403 1 6404
spec 6398 103 6405
subst 6375 6376 6342 6395 6406
refl 6372
law 6408
subst 6374 6367 6342 6407 6409
+ 1 6369
= 6370 6411
refl 6368
law 6413
subst 6412 3675 3664 3702 6414
subst 6371 6372 6343 6410 6415
* 6339 1
+ 67 2299
= 6417 6418
spec 1079 290 1080
spec 6419 3657 6420
subst 6341 6368 6343 6416 6421
subst 6341 6343 6333 6366 6422
* 4872 104
* 6339 1121
= 6425 6417
refl 6424
law 6427
subst 6426 104 3657 3733 6428
* 1 1121
= 6335 6430
spec 1519 5 1520
refl 6334
law 6433
subst 6431 4184 4872 6432 6434
subst 6337 6424 6338 6429 6435
subst 6337 6338 6333 6423 6436
subst 6336 6334 6333 6437 6434
+ 1084 223
+ 61 6439
+ 449 6440
+ 2456 242
+ 227 6442
+ 1240 6443
= 6444 1
+ 449 6439
+ 61 6446
+ 1240 6442
+ 227 6448
= 6449 3629
= 6448 1
+ 449 223
+ 1084 6452
+ 1240 242
+ 2456 6454
= 6455 6353
spec 5217 223 5218
refl 6453
law 6458
subst 6456 6452 6331 6457 6459
+ 1240 6353
+ 2456 1317
= 6461 6462
spec 5350 1084 5351
spec 6463 223 6464
subst 6451 6453 6332 6460 6465
refl 6447
law 6467
subst 6450 6446 6332 6466 6468
+ 1240 3629
+ 227 1317
= 6470 6471
spec 5350 61 5351
spec 6472 6439 6473
subst 6445 6447 6333 6469 6474
* 4184 1
+ 223 6476
+ 449 6477
+ 1240 6326
= 6479 1317
= 6326 1
+ 61 1084
+ 223 6482
+ 227 2456
+ 242 6484
= 6485 1
+ 223 1084
+ 61 6487
+ 242 2456
+ 227 6489
= 6490 3629
spec 5114 1084 5115
refl 6488
law 6493
subst 6491 6487 6439 6492 6494
spec 4489 1084 4490
subst 6486 6488 6440 6495 6496
= 6326 486
= 6325 1
* 4872 1
* 6339 5
= 6501 1
+ 56 1544
+ 66 6377
= 6504 1
+ 61 1544
+ 227 6377
= 6507 3629
refl 6506
law 6509
subst 6508 1544 1084 6391 6510
+ 1 6377
= 6504 6512
refl 6503
law 6514
subst 6513 56 61 3691 6515
subst 6505 6506 6482 6511 6516
spec 6419 1 6420
subst 6502 6503 6482 6517 6518
= 6325 61
refl 6476
law 6521
subst 6520 4184 4872 6432 6522
subst 6499 6500 6482 6519 6523
refl 6477
law 6525
subst 6498 6476 6482 6524 6526
subst 6481 6483 6440 6497 6527
refl 6478
law 6529
subst 6480 6477 6440 6528 6530
+ 1 6326
= 6327 6532
+ 380 6477
refl 6534
law 6535
subst 6533 380 449 6385 6536
subst 6330 6478 6441 6531 6537
subst 6330 6441 6333 6475 6538
subst 6330 6333 6334 6438 6539
subst 6329 104 17 4129 6540
subst 6318 4184 118 6324 6541
mp 6314 6315 6542
intro 6543
mp 6311 308 6544
intro 6545
gen 6546
mp 107 308 6547
intro 6548
dne 6549
mp 6305 308 6550
intro 6551
gen 6552
mp 122 308 6553
intro 6554
dne 6555
intro 6556
intro 6557
gen 6558
gen 6559
gen 6560
gen 6561
mp 136 6300 6562
intro 6563
= 3867 17
spec 5524 8 308
+ 290 18
= 6567 1
= 6567 13
= 1 4376
refl 1121
law 6571
subst 6570 1121 103 308 6572
subst 2492 103 1121 6573 2501
+ 1 3660
+ 4376 5
= 1 6576
= 6576 1
+ 4237 5
= 6579 1
+ 5 3730
spec 32 118 6244
+ 17 4184
= 6583 25
refl 3868
law 6585
subst 6584 119 3730 4914 6586
+ 4237 1
+ 17 3532
= 6588 6589
spec 3636 118 3637
spec 6590 1 6591
subst 6580 3868 6581 6587 6592
subst 6580 6581 6575 6582 6593
= 6576 13
refl 3883
law 6596
subst 6595 1121 3660 4382 6597
subst 6578 6274 6575 6594 6598
subst 6577 3883 6575 6599 6597
+ 118 13
+ 5 17
+ 290 6602
= 6603 1
+ 1 1121
+ 5 4376
= 6606 8
refl 6605
law 6608
subst 6607 1121 3660 4382 6609
spec 4389 1 4390
spec 3742 5 6611
subst 6604 6605 6575 6610 6612
= 6567 3532
refl 3867
law 6615
subst 6614 8 13 6068 6616
subst 6568 6601 6575 6613 6617
subst 6568 6575 3883 6600 6618
subst 6569 1121 103 6574 6619
subst 6568 104 17 4129 6620
mp 6565 6566 6621
intro 6622
mp 5526 308 6623
intro 6624
gen 6625
mp 107 308 6626
intro 6627
dne 6628
mp 3464 308 6629
intro 6630
gen 6631
mp 107 308 6632
intro 6633
dne 6634
intro 6635
intro 6636
gen 6637
gen 6638
gen 6639
mp 117 6564 6640
intro 6641
= 3758 1
spec 97 0 308
= 2510 1
subst 6645 5 1 308 4403
mp 6643 6644 6646
intro 6647
intro 6648
gen 6649
gen 6650
mp 102 6642 6651
intro 6652
= 3750 172
spec 91 51 308
subst 5069 172 3713 3772 5072
subst 3755 3713 172 6656 3752
mp 6654 6655 6657
intro 6658
gen 6659
mp 94 6653 6660
intro 6661
spec 86 1 308
spec 3 1 308
mp 3 6663 6664
intro 6665
gen 6666
mp 89 6662 6667
intro 6668
= 3756 1
spec 81 0 308
mp 6670 6671 3762
intro 6672
gen 6673
mp 84 6669 6674
intro 6675
+ 103 17
* 6677 5
= 6678 1
* 1 18
* 5 6677
= 6681 1
+ 224 61
+ 223 227
= 6684 1
+ 67 61
+ 126 227
+ 126 1
= 6687 6688
spec 63 1 308
spec 62 5 6690
refl 6686
law 6692
subst 6689 61 56 6691 6693
= 6684 4635
spec 62 17 6690
refl 6683
law 6697
subst 6695 224 67 6696 6698
subst 6685 6686 74 6694 6699
* 5 104
+ 223 56
= 6701 6702
spec 70 17 4342
spec 6703 5 6704
subst 6682 6683 74 6700 6705
* 6677 1
* 1 6677
= 6707 6708
spec 63 18 308
spec 6709 1 6710
subst 6679 6680 74 6706 6711
gen 6712
gen 6713
gen 6714
mp 78 6676 6715
intro 6716
* 17 5803
+ 66 199
= 6718 6719
imp 69 6720
all 6721
* 5 3756
* 5 0
+ 56 6724
= 6723 6725
ind 69
* 17 3758
= 6728 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6732 6733
* 17 0
= 1 6735
mul0 5
law 6737
refl 6724
law 6739
subst 6736 6724 0 6738 6740
refl 6731
law 6742
subst 6734 0 6724 6741 6743
= 1 6732
add0 56
law 6746
subst 6745 6731 56 6747 6743
subst 6730 6731 6725 6744 6748
= 6728 67
refl 6723
law 6751
subst 6750 3756 1 3762 6752
subst 6729 56 6725 6749 6753
mp 6726 6727 6754
* 103 5822
= 6756 1
* 17 9
* 103 5820
= 6759 1
+ 65 17
* 103 18
+ 6762 103
= 6763 1
+ 68 17
+ 334 126
+ 6766 103
= 6767 1
+ 67 17
+ 66 6769
+ 126 103
+ 334 6771
+ 334 1
= 6772 6773
mulS 17 1
law 6775
subst 5580 199 6769 6776 4022
refl 6770
law 6778
subst 6774 6769 199 6777 6779
+ 6766 1
+ 334 6688
= 6781 6782
+ 384 5
+ 6784 1
+ 384 8
= 6785 6786
all 6787
spec 23 66 308
spec 6788 67 6789
spec 6783 17 6790
subst 6768 6770 6719 6780 6791
= 6763 3657
refl 6761
law 6794
subst 6793 65 68 308 6795
subst 6764 6765 6719 6792 6796
mulS 17 8
law 6798
subst 6760 6761 6719 6797 6799
= 6756 1076
refl 6718
law 6802
subst 6801 5803 9 5825 6803
subst 6757 6758 6719 6800 6804
intro 6805
gen 6806
mp 6722 6755 6807
gen 6808
gen 6809
mp 72 6717 6810
intro 6811
* 172 5
= 200 6813
imp 62 6814
all 6815
= 1018 48
ind 62
= 6724 1
* 0 5
= 1 6820
spec 49 1 308
refl 48
law 6823
subst 6821 48 0 6822 6824
mul0 1
law 6826
subst 6819 0 48 6825 6827
mp 6817 6818 6828
+ 56 5
+ 66 17
= 6831 1
* 6 17
= 1 6833
spec 59 1 308
spec 58 5 6835
refl 6813
law 6837
subst 6834 6813 3784 6836 6838
= 6831 42
refl 6830
law 6841
subst 6840 56 61 308 6842
subst 6832 3784 6813 6839 6843
mulS 5 1
law 6845
subst 3800 6830 6813 6844 6846
intro 6847
gen 6848
mp 6816 6829 6849
gen 6850
mp 64 6812 6851
intro 6852
* 6 172
+ 200 172
= 6854 6855
imp 58 6856
all 6857
* 172 0
+ 1018 0
= 6859 6860
ind 58
* 6 0
= 6863 1
= 0 1
+ 6724 0
= 1 6866
add0 1018
law 6868
refl 6860
law 6870
subst 6867 6860 1018 6869 6871
= 1 6724
refl 1018
law 6874
subst 6873 1018 0 6827 6875
subst 6865 1018 6860 6872 6876
mul0 172
law 6878
subst 6864 0 6860 6877 6879
mp 6861 6862 6880
* 147 6
= 6882 1
+ 55 6
* 147 5
+ 6885 147
= 6886 1
+ 57 6
+ 66 5
+ 6889 147
= 6890 1
+ 57 5
s 6892
+ 6889 17
s 6894
= 6895 1
+ 6830 1
s 6897
+ 6831 5
s 6899
= 6900 1
+ 6830 172
+ 6831 6
= 6903 6042
= 1 212
subst 6905 200 6830 6846 3828
refl 6902
law 6907
subst 6904 6830 200 6906 6908
= 1 6903
addS 6830 1
law 6911
subst 6910 6902 6898 6912 6908
subst 6901 6902 6855 6909 6913
= 6895 172
+ 6889 1
+ 6733 5
= 6916 6917
+ 334 5
+ 6919 1
+ 6773 5
= 6920 6921
all 6922
spec 29 56 308
spec 6923 1 6924
spec 6918 5 6925
refl 6893
law 6927
subst 6915 6892 6897 6926 6928
subst 6896 6898 6855 6914 6929
addS 57 5
law 6931
subst 6891 6893 6855 6930 6932
= 6886 6046
refl 6884
law 6935
subst 6934 55 57 308 6936
subst 6887 6888 6855 6933 6937
mulS 6 1
law 6939
subst 6883 6884 6855 6938 6940
intro 6941
gen 6942
mp 6858 6881 6943
gen 6944
mp 60 6853 6945
intro 6946
= 1161 1
+ 1018 1
+ 6724 5
= 6950 1
= 6950 13
refl 6949
law 6953
subst 6952 1018 0 6827 6954
subst 6951 2 1 6664 6955
mulS 1 0
law 6957
subst 6948 6949 1 6956 6958
gen 6959
mp 54 6947 6960
intro 6961
* 0 172
= 6963 0
imp 49 6964
all 6965
* 0 0
= 6967 0
ind 49
mul0 0
law 6970
mp 6968 6969 6971
* 0 6
= 6973 1
+ 48 0
+ 6820 0
= 6976 1
add0 48
law 6978
subst 6977 48 0 308 6979
mulS 0 1
law 6981
subst 6974 6975 0 6980 6982
intro 6983
gen 6984
mp 6966 6972 6985
mp 50 6962 6986
intro 6987
= 104 25
imp 6989 221
= 119 8
imp 6991 5154
all 6992
spec 40 17 308
spec 6993 5 6994
spec 6990 1 6995
= 137 1
= 6128 1
spec 14 5 3751
subst 6998 13 8 6999 308
subst 6997 42 8 7000 6168
mp 36 6996 7001
intro 7002
gen 7003
gen 7004
gen 7005
mp 47 6988 7006
intro 7007
+ 17 172
= 7009 5803
imp 7010 37
imp 38 7011
all 7012
= 3758 3756
imp 7014 95
ind 38
subst 6645 3756 1 3762 308
subst 3259 3758 1 7017 6060
intro 7018
mp 7015 7016 7019
= 6123 9
inj 25 8
law 7022
+ 103 6
= 7024 1
subst 7025 5803 9 5825 308
= 1 7024
addS 17 1
law 7028
refl 7009
law 7030
subst 7027 7009 6123 7029 7031
subst 6126 7009 9 7026 7032
mp 7021 7023 7033
mp 36 308 7034
intro 7035
intro 7036
gen 7037
mp 7013 7020 7038
gen 7039
gen 7040
mp 41 7008 7041
intro 7042
+ 103 18
= 7044 1
+ 6677 5
= 7046 1
+ 6602 1
+ 17 103
+ 7049 1
+ 17 104
= 7050 7051
spec 3636 17 3637
spec 7052 1 7053
= 7046 13
spec 4000 5 4001
refl 19
law 7057
subst 7055 18 6602 7056 7058
subst 7047 7048 31 7054 7059
= 1 7046
+ 6677 1
+ 103 25
= 7062 7063
spec 3885 5 3886
spec 7064 1 7065
subst 7061 19 20 7066 7058
subst 7045 19 31 7060 7067
gen 7068
gen 7069
gen 7070
mp 35 7043 7071
intro 7072
+ 17 13
+ 137 17
= 1 7075
spec 3885 1 3886
spec 3635 5 7077
refl 26
law 7079
subst 7076 26 7074 7078 7080
= 7044 104
refl 20
law 7083
subst 7082 8 13 6068 7084
subst 7045 7074 26 7081 7085
subst 7047 20 26 7086 7066
gen 7087
gen 7088
gen 7089
mp 30 7073 7090
intro 7091
+ 18 172
+ 17 5803
= 7093 7094
imp 21 7095
all 7096
+ 8 0
+ 5 3756
= 7098 7099
ind 21
+ 18 0
= 7102 1
= 18 25
= 1 3758
refl 3756
law 7106
subst 7105 3756 1 3762 7107
refl 8
law 7109
subst 7104 1 3756 7108 7110
add0 8
law 7112
subst 7103 8 7099 7111 7113
mp 7100 7101 7114
+ 6677 6
= 7116 1
s 19
s 7046
= 7119 1
s 20
s 7044
= 7122 1
+ 17 9
+ 103 5820
= 7125 104
refl 7124
law 7127
subst 7126 9 5803 5828 7128
= 1 7125
addS 17 8
law 7131
subst 7130 7124 7121 7132 7128
subst 7123 7124 7094 7129 7133
= 7119 172
refl 7118
law 7136
subst 7135 19 20 308 7137
subst 7120 7121 7094 7134 7138
addS 18 1
law 7140
subst 7117 7118 7094 7139 7141
intro 7142
gen 7143
mp 7097 7115 7144
gen 7145
gen 7146
mp 24 7092 7147
intro 7148
+ 172 5
= 5803 7150
imp 14 7151
all 7152
= 3756 2
ind 14
+ 0 5
= 1 7156
refl 2
law 7158
subst 7157 2 1 6664 7159
subst 6643 1 2 7160 3762
mp 7154 7155 7161
s 13
+ 6 17
= 1 7164
spec 11 1 308
spec 10 5 7166
refl 7150
law 7168
subst 7165 7150 7163 7167 7169
= 5820 172
refl 9
law 7172
subst 7171 8 13 308 7173
subst 5821 7163 7150 7170 7174
subst 6054 9 7150 7175 5825
intro 7176
gen 7177
mp 7153 7162 7178
gen 7179
mp 16 7149 7180
intro 7181
+ 6 172
s 5803
= 7183 7184
imp 10 7185
all 7186
+ 172 0
= 7188 3757
ind 10
+ 6 0
= 7191 1
subst 5998 1 3756 7108 5072
add0 172
law 7194
subst 7192 172 3757 7193 7195
mp 7189 7190 7196
+ 147 6
= 7198 1
s 7
s 6055
= 7201 1
s 9
s 5820
= 7204 172
refl 7203
law 7206
subst 7205 9 5803 5828 7207
= 7201 172
refl 7200
law 7210
subst 7209 7 9 308 7211
subst 7202 7203 7184 7208 7212
addS 6 1
law 7214
subst 7199 7200 7184 7213 7215
intro 7216
gen 7217
mp 7187 7197 7218
gen 7219
mp 12 7182 7220
intro 7221
+ 0 172
= 7223 172
imp 3 7224
all 7225
+ 0 0
= 7227 0
ind 3
add0 0
law 7230
mp 7228 7229 7231
+ 0 6
= 7233 1
s 2
s 7156
= 7236 172
refl 7235
law 7238
subst 7237 2 1 308 7239
addS 0 1
law 7241
subst 7234 7235 172 7240 7242
intro 7243
gen 7244
mp 7226 7232 7245
mp 4 7222 7246"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (n4 + 0)) + n8) = (n5 + 0)) → False)) → False) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False) → ((∀ n8 : Nat, ((((n2 + ((n5 * n0) + (n4 * n1))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))) → False)) → False)) → ((((∀ n8 : Nat, ((((n2 + ((n5 * n0) + (n4 * n1))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))) → False)) → False) → ((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (n4 + 0)) + n8) = (n5 + 0))) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))) → (∃ n8 : Nat, (((n2 + ((n5 * n0) + (n4 * n1))) + n8) = (n3 + ((n4 * n0) + (n5 * n1)))))) ∧ ((∃ n8 : Nat, (((n2 + ((n5 * n0) + (n4 * n1))) + n8) = (n3 + ((n4 * n0) + (n5 * n1))))) → (∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))))))))))))))) :=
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
