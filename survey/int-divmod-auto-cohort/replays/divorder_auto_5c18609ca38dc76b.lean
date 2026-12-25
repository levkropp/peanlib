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
v n6
+ 13 0
s 14
+ 15 4
v n5
+ 17 0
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
* 17 4
+ 39 40
+ 36 41
* 17 38
* 37 4
+ 43 44
+ 13 45
= 42 46
+ 37 38
s 48
+ 49 4
+ 25 27
= 50 51
imp 52 9
all 53
imp 54 9
* 24 6
* 36 1
+ 56 57
v n12
* 17 59
* 13 23
+ 60 61
+ 58 62
s 63
+ 64 4
* 36 6
* 24 1
+ 66 67
* 13 59
* 17 23
+ 69 70
+ 68 71
= 65 72
imp 73 9
all 74
imp 75 9
imp 55 76
imp 76 55
imp 78 9
imp 77 79
imp 80 9
imp 47 81
imp 35 82
imp 22 83
imp 12 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94
all 95
all 96"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
+ 112 5
+ 146 1
= 147 18
imp 148 89
all 149
imp 150 89
imp 151 117
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 89
all 159
imp 160 89
imp 108 161
all 162
all 163
= 7 5
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
= 157 5
imp 171 89
all 172
imp 173 89
imp 104 89
imp 174 175
all 176
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 108 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 175 174
imp 108 196
all 197
all 198
imp 192 104
imp 108 200
all 201
all 202
= 8 0
imp 204 179
all 205
all 206
* 17 181
* 5 181
= 208 209
imp 210 37
imp 117 211
all 212
all 213
all 214
all 211
all 216
all 217
* 112 6
+ 219 1
* 17 6
= 220 221
imp 222 89
all 223
imp 224 89
imp 225 117
all 226
all 227
all 228
= 112 17
imp 230 89
* 5 112
* 1 17
+ 232 233
* 1 112
* 5 17
+ 235 236
= 234 237
imp 238 104
imp 231 239
all 240
all 241
all 242
all 243
s 112
+ 245 1
= 246 127
imp 247 89
all 248
imp 249 89
* 17 127
+ 251 232
+ 252 1
* 5 127
* 17 112
+ 254 255
= 253 256
imp 257 89
all 258
imp 259 89
imp 108 260
imp 250 261
all 262
all 263
all 264
all 265
imp 260 108
imp 250 267
all 268
all 269
all 270
all 271
s 252
+ 273 1
= 274 256
imp 275 89
all 276
imp 277 89
imp 174 278
imp 250 279
all 280
all 281
all 282
all 283
imp 278 174
imp 250 285
all 286
all 287
all 288
all 289
= 7 17
imp 291 89
all 292
imp 293 89
* 112 17
* 127 5
+ 295 296
s 297
+ 298 1
+ 133 135
= 299 300
imp 301 89
all 302
imp 303 89
imp 294 304
imp 250 305
all 306
all 307
all 308
all 309
v n8
v n10
* 311 312
v n7
v n9
* 314 315
+ 313 316
v n5
v n12
* 318 319
v n6
v n11
* 321 322
+ 320 323
+ 317 324
s 325
+ 326 1
* 314 312
* 311 315
+ 328 329
* 321 319
* 318 322
+ 331 332
+ 330 333
= 327 334
imp 335 89
all 336
imp 337 89
+ 127 5
s 339
+ 340 1
+ 112 17
= 341 342
imp 343 89
all 344
imp 345 89
imp 338 346
imp 346 338
hyp
* 312 318
* 315 321
+ 350 351
* 339 352
* 315 318
* 312 321
+ 354 355
* 342 356
+ 353 357
s 358
+ 359 1
* 342 352
* 339 356
+ 361 362
= 360 363
imp 364 89
all 365
imp 366 89
* 315 322
+ 368 313
v n13
* 321 370
* 314 319
+ 371 372
+ 369 373
s 374
+ 375 1
* 311 322
* 315 312
+ 377 378
* 314 370
+ 380 331
+ 379 381
= 376 382
imp 383 89
all 384
imp 385 89
spec 384 1 349
* 315 127
* 312 112
+ 388 389
+ 319 390
* 391 318
* 312 127
* 315 112
+ 393 394
+ 322 395
* 396 321
+ 392 397
* 318 17
* 321 5
+ 399 400
+ 311 401
* 402 312
* 321 17
* 318 5
+ 404 405
+ 314 406
* 407 315
+ 403 408
+ 398 409
* 360 51
* 363 0
+ 411 412
+ 410 413
* 396 318
* 391 321
+ 415 416
* 407 312
* 402 315
+ 418 419
+ 417 420
* 363 51
* 360 0
+ 422 423
+ 421 424
= 414 425
+ 327 425
+ 334 425
= 427 428
+ 375 5
+ 430 1
+ 382 1
= 431 432
= 430 382
imp 433 434
* 312 319
+ 436 368
v n14
* 314 438
* 311 370
+ 439 440
+ 437 441
s 442
+ 443 17
+ 444 1
= 445 8
= 444 5
imp 446 447
all 448
spec 40 327 349
spec 449 334 450
spec 435 425 451
mp 429 452 349
intro 453
* 322 318
+ 455 393
+ 319 456
* 457 321
* 322 127
+ 350 459
+ 370 460
* 461 314
+ 458 462
* 314 112
+ 464 404
+ 311 465
* 466 322
* 321 112
* 314 17
+ 468 469
+ 315 470
* 471 312
+ 467 472
+ 463 473
+ 127 112
* 322 321
* 312 314
+ 476 477
* 475 478
+ 318 17
* 322 314
+ 355 481
* 480 482
+ 479 483
* 484 51
* 480 478
* 475 482
+ 486 487
s 488
+ 489 5
* 490 0
+ 485 491
+ 474 492
+ 430 493
= 494 1
+ 334 414
+ 382 493
= 432 497
* 461 321
* 457 314
+ 499 500
* 471 322
* 466 312
+ 502 503
+ 501 504
* 490 51
* 484 0
+ 506 507
+ 505 508
= 1 509
refl 414
law 511
subst 510 414 425 349 512
refl 428
law 514
subst 498 425 414 513 515
* 318 315
* 5 517
* 318 312
* 5 519
* 321 315
* 5 521
* 321 312
* 5 523
* 17 517
* 17 519
* 17 521
* 17 523
* 112 517
* 112 519
* 112 521
* 112 523
* 127 517
* 127 519
* 127 521
* 127 523
+ 329 313
+ 328 537
+ 316 538
+ 331 539
+ 323 540
+ 320 541
+ 332 542
+ 536 543
+ 535 544
+ 534 545
+ 533 546
+ 532 547
+ 531 548
+ 530 549
+ 529 550
+ 528 551
+ 527 552
+ 526 553
+ 525 554
+ 524 555
+ 522 556
+ 520 557
+ 518 558
+ 1 559
+ 51 560
+ 382 509
= 1 562
= 562 1
+ 331 330
+ 332 565
+ 316 313
+ 323 567
+ 320 568
+ 536 569
+ 535 570
+ 534 571
+ 533 572
+ 532 573
+ 531 574
+ 530 575
+ 529 576
+ 528 577
+ 527 578
+ 526 579
+ 525 580
+ 524 581
+ 522 582
+ 520 583
+ 518 584
+ 1 585
+ 51 586
+ 566 587
+ 380 379
+ 331 589
* 17 323
* 17 328
* 314 322
* 17 593
* 112 323
* 112 328
* 112 593
* 127 323
* 127 328
* 127 593
* 318 523
* 318 323
* 318 328
* 318 593
+ 313 368
+ 372 605
+ 371 606
+ 604 607
+ 603 608
+ 602 609
+ 601 610
+ 600 611
+ 599 612
+ 598 613
+ 536 614
+ 597 615
+ 596 616
+ 595 617
+ 532 618
+ 594 619
+ 592 620
+ 591 621
+ 528 622
+ 5 623
+ 51 624
+ 590 625
= 626 1
+ 536 542
+ 535 628
+ 534 629
+ 533 630
+ 532 631
+ 531 632
+ 530 633
+ 529 634
+ 528 635
+ 527 636
+ 526 637
+ 525 638
+ 524 639
+ 522 640
+ 520 641
+ 518 642
+ 1 643
+ 51 644
+ 332 645
+ 378 368
+ 377 647
+ 313 648
+ 380 649
+ 372 650
+ 371 651
+ 604 652
+ 603 653
+ 602 654
+ 601 655
+ 600 656
+ 599 657
+ 598 658
+ 536 659
+ 597 660
+ 596 661
+ 595 662
+ 532 663
+ 594 664
+ 592 665
+ 591 666
+ 528 667
+ 5 668
+ 51 669
+ 331 670
= 671 1
+ 332 644
+ 51 673
+ 331 669
+ 51 675
+ 51 1
= 676 677
= 675 1
+ 332 643
+ 1 680
+ 331 668
+ 5 682
= 683 8
= 682 1
+ 332 642
+ 518 686
+ 331 667
+ 528 688
+ 528 1
= 689 690
= 688 1
+ 332 641
+ 520 693
+ 331 666
+ 591 695
+ 591 1
= 696 697
= 695 1
+ 332 640
+ 522 700
+ 331 665
+ 592 702
+ 592 1
= 703 704
= 702 1
+ 332 639
+ 524 707
+ 331 664
+ 594 709
+ 594 1
= 710 711
= 709 1
+ 332 638
+ 525 714
+ 331 663
+ 532 716
+ 532 1
= 717 718
= 716 1
+ 332 637
+ 526 721
+ 331 662
+ 595 723
+ 595 1
= 724 725
= 723 1
+ 332 636
+ 527 728
+ 331 661
+ 596 730
+ 596 1
= 731 732
= 730 1
+ 332 635
+ 528 735
+ 331 660
+ 597 737
+ 597 1
= 738 739
= 737 1
+ 332 634
+ 529 742
+ 331 659
+ 536 744
+ 536 1
= 745 746
= 744 1
+ 332 633
+ 530 749
+ 331 658
+ 598 751
+ 598 1
= 752 753
= 751 1
+ 332 632
+ 531 756
+ 331 657
+ 599 758
+ 599 1
= 759 760
= 758 1
+ 332 631
+ 532 763
+ 331 656
+ 600 765
+ 600 1
= 766 767
= 765 1
+ 332 630
+ 533 770
+ 331 655
+ 601 772
+ 601 1
= 773 774
= 772 1
+ 332 629
+ 534 777
+ 331 654
+ 602 779
+ 602 1
= 780 781
= 779 1
+ 332 628
+ 535 784
+ 331 653
+ 603 786
+ 603 1
= 787 788
+ 604 1
+ 331 790
+ 331 1
+ 604 792
= 791 793
+ 380 8
+ 380 1
+ 5 796
= 795 797
all 798
spec 34 332 349
spec 799 536 800
spec 794 542 801
refl 785
law 803
subst 789 784 544 802 804
+ 331 788
+ 603 792
= 806 807
spec 799 535 800
spec 808 628 809
subst 783 785 545 805 810
refl 778
law 812
subst 782 777 545 811 813
+ 331 781
+ 602 792
= 815 816
spec 799 534 800
spec 817 629 818
subst 776 778 546 814 819
refl 771
law 821
subst 775 770 546 820 822
+ 331 774
+ 601 792
= 824 825
spec 799 533 800
spec 826 630 827
subst 769 771 547 823 828
refl 764
law 830
subst 768 763 547 829 831
+ 331 767
+ 600 792
= 833 834
spec 799 532 800
spec 835 631 836
subst 762 764 548 832 837
refl 757
law 839
subst 761 756 548 838 840
+ 331 760
+ 599 792
= 842 843
spec 799 531 800
spec 844 632 845
subst 755 757 549 841 846
refl 750
law 848
subst 754 749 549 847 849
+ 331 753
+ 598 792
= 851 852
spec 799 530 800
spec 853 633 854
subst 748 750 550 850 855
refl 743
law 857
subst 747 742 550 856 858
+ 331 746
+ 536 792
= 860 861
spec 799 529 800
spec 862 634 863
subst 741 743 551 859 864
refl 736
law 866
subst 740 735 551 865 867
+ 331 739
+ 597 792
= 869 870
spec 799 528 800
spec 871 635 872
subst 734 736 552 868 873
refl 729
law 875
subst 733 728 552 874 876
+ 331 732
+ 596 792
= 878 879
spec 799 527 800
spec 880 636 881
subst 727 729 553 877 882
refl 722
law 884
subst 726 721 553 883 885
+ 331 725
+ 595 792
= 887 888
spec 799 526 800
spec 889 637 890
subst 720 722 554 886 891
refl 715
law 893
subst 719 714 554 892 894
+ 331 718
+ 532 792
= 896 897
spec 799 525 800
spec 898 638 899
subst 713 715 555 895 900
refl 708
law 902
subst 712 707 555 901 903
+ 331 711
+ 594 792
= 905 906
spec 799 524 800
spec 907 639 908
subst 706 708 556 904 909
refl 701
law 911
subst 705 700 556 910 912
+ 331 704
+ 592 792
= 914 915
spec 799 522 800
spec 916 640 917
subst 699 701 557 913 918
refl 694
law 920
subst 698 693 557 919 921
+ 331 697
+ 591 792
= 923 924
spec 799 520 800
spec 925 641 926
subst 692 694 558 922 927
refl 687
law 929
subst 691 686 558 928 930
+ 331 690
+ 528 792
= 932 933
spec 799 518 800
spec 934 642 935
subst 685 687 559 931 936
refl 681
law 938
subst 684 680 559 937 939
+ 331 8
+ 5 792
= 941 942
spec 799 1 800
spec 943 643 944
subst 679 681 560 940 945
refl 674
law 947
subst 678 673 560 946 948
+ 331 677
+ 51 792
= 950 951
spec 799 51 800
spec 952 644 953
subst 672 674 561 949 954
+ 565 587
+ 332 956
+ 589 625
+ 331 958
= 959 792
= 958 1
+ 323 539
+ 320 962
+ 536 963
+ 535 964
+ 534 965
+ 533 966
+ 532 967
+ 531 968
+ 530 969
+ 529 970
+ 528 971
+ 527 972
+ 526 973
+ 525 974
+ 524 975
+ 522 976
+ 520 977
+ 518 978
+ 1 979
+ 51 980
+ 331 981
+ 372 649
+ 371 983
+ 604 984
+ 603 985
+ 602 986
+ 601 987
+ 600 988
+ 599 989
+ 598 990
+ 536 991
+ 597 992
+ 596 993
+ 595 994
+ 532 995
+ 594 996
+ 592 997
+ 591 998
+ 528 999
+ 5 1000
+ 51 1001
+ 380 1002
= 1003 1
+ 331 980
+ 51 1005
+ 380 1001
+ 51 1007
= 1008 677
= 1007 1
+ 331 979
+ 1 1011
+ 380 1000
+ 5 1013
= 1014 8
= 1013 1
+ 331 978
+ 518 1017
+ 380 999
+ 528 1019
= 1020 690
= 1019 1
+ 331 977
+ 520 1023
+ 380 998
+ 591 1025
= 1026 697
= 1025 1
+ 331 976
+ 522 1029
+ 380 997
+ 592 1031
= 1032 704
= 1031 1
+ 331 975
+ 524 1035
+ 380 996
+ 594 1037
= 1038 711
= 1037 1
+ 331 974
+ 525 1041
+ 380 995
+ 532 1043
= 1044 718
= 1043 1
+ 331 973
+ 526 1047
+ 380 994
+ 595 1049
= 1050 725
= 1049 1
+ 331 972
+ 527 1053
+ 380 993
+ 596 1055
= 1056 732
= 1055 1
+ 331 971
+ 528 1059
+ 380 992
+ 597 1061
= 1062 739
= 1061 1
+ 331 970
+ 529 1065
+ 380 991
+ 536 1067
= 1068 746
= 1067 1
+ 331 969
+ 530 1071
+ 380 990
+ 598 1073
= 1074 753
= 1073 1
+ 331 968
+ 531 1077
+ 380 989
+ 599 1079
= 1080 760
= 1079 1
+ 331 967
+ 532 1083
+ 380 988
+ 600 1085
= 1086 767
= 1085 1
+ 331 966
+ 533 1089
+ 380 987
+ 601 1091
= 1092 774
= 1091 1
+ 331 965
+ 534 1095
+ 380 986
+ 602 1097
= 1098 781
= 1097 1
+ 331 964
+ 535 1101
+ 380 985
+ 603 1103
= 1104 788
= 1103 1
+ 331 963
+ 536 1107
+ 380 984
+ 604 1109
= 1110 790
= 1109 1
+ 331 962
+ 320 1113
+ 380 983
+ 371 1115
+ 371 1
= 1116 1117
+ 372 1
+ 380 1119
+ 372 796
= 1120 1121
* 311 438
+ 1123 8
+ 1123 1
+ 5 1125
= 1124 1126
all 1127
spec 34 331 349
spec 1128 323 1129
spec 1122 539 1130
refl 1114
law 1132
subst 1118 1113 541 1131 1133
+ 380 1117
+ 371 796
= 1135 1136
spec 1128 320 1129
spec 1137 962 1138
subst 1112 1114 542 1134 1139
refl 1108
law 1141
subst 1111 1107 542 1140 1142
+ 380 790
+ 604 796
= 1144 1145
spec 1128 536 1129
spec 1146 963 1147
subst 1106 1108 628 1143 1148
refl 1102
law 1150
subst 1105 1101 628 1149 1151
+ 380 788
+ 603 796
= 1153 1154
spec 1128 535 1129
spec 1155 964 1156
subst 1100 1102 629 1152 1157
refl 1096
law 1159
subst 1099 1095 629 1158 1160
+ 380 781
+ 602 796
= 1162 1163
spec 1128 534 1129
spec 1164 965 1165
subst 1094 1096 630 1161 1166
refl 1090
law 1168
subst 1093 1089 630 1167 1169
+ 380 774
+ 601 796
= 1171 1172
spec 1128 533 1129
spec 1173 966 1174
subst 1088 1090 631 1170 1175
refl 1084
law 1177
subst 1087 1083 631 1176 1178
+ 380 767
+ 600 796
= 1180 1181
spec 1128 532 1129
spec 1182 967 1183
subst 1082 1084 632 1179 1184
refl 1078
law 1186
subst 1081 1077 632 1185 1187
+ 380 760
+ 599 796
= 1189 1190
spec 1128 531 1129
spec 1191 968 1192
subst 1076 1078 633 1188 1193
refl 1072
law 1195
subst 1075 1071 633 1194 1196
+ 380 753
+ 598 796
= 1198 1199
spec 1128 530 1129
spec 1200 969 1201
subst 1070 1072 634 1197 1202
refl 1066
law 1204
subst 1069 1065 634 1203 1205
+ 380 746
+ 536 796
= 1207 1208
spec 1128 529 1129
spec 1209 970 1210
subst 1064 1066 635 1206 1211
refl 1060
law 1213
subst 1063 1059 635 1212 1214
+ 380 739
+ 597 796
= 1216 1217
spec 1128 528 1129
spec 1218 971 1219
subst 1058 1060 636 1215 1220
refl 1054
law 1222
subst 1057 1053 636 1221 1223
+ 380 732
+ 596 796
= 1225 1226
spec 1128 527 1129
spec 1227 972 1228
subst 1052 1054 637 1224 1229
refl 1048
law 1231
subst 1051 1047 637 1230 1232
+ 380 725
+ 595 796
= 1234 1235
spec 1128 526 1129
spec 1236 973 1237
subst 1046 1048 638 1233 1238
refl 1042
law 1240
subst 1045 1041 638 1239 1241
+ 380 718
+ 532 796
= 1243 1244
spec 1128 525 1129
spec 1245 974 1246
subst 1040 1042 639 1242 1247
refl 1036
law 1249
subst 1039 1035 639 1248 1250
+ 380 711
+ 594 796
= 1252 1253
spec 1128 524 1129
spec 1254 975 1255
subst 1034 1036 640 1251 1256
refl 1030
law 1258
subst 1033 1029 640 1257 1259
+ 380 704
+ 592 796
= 1261 1262
spec 1128 522 1129
spec 1263 976 1264
subst 1028 1030 641 1260 1265
refl 1024
law 1267
subst 1027 1023 641 1266 1268
+ 380 697
+ 591 796
= 1270 1271
spec 1128 520 1129
spec 1272 977 1273
subst 1022 1024 642 1269 1274
refl 1018
law 1276
subst 1021 1017 642 1275 1277
+ 380 690
+ 528 796
= 1279 1280
spec 1128 518 1129
spec 1281 978 1282
subst 1016 1018 643 1278 1283
refl 1012
law 1285
subst 1015 1011 643 1284 1286
spec 1128 1 1129
spec 798 979 1288
subst 1010 1012 644 1287 1289
refl 1006
law 1291
subst 1009 1005 644 1290 1292
+ 380 677
+ 51 796
= 1294 1295
spec 1128 51 1129
spec 1296 980 1297
subst 1004 1006 645 1293 1298
+ 330 587
+ 331 1300
+ 379 625
+ 380 1302
= 1303 796
= 1302 1
+ 316 537
+ 323 1306
+ 320 1307
+ 536 1308
+ 535 1309
+ 534 1310
+ 533 1311
+ 532 1312
+ 531 1313
+ 530 1314
+ 529 1315
+ 528 1316
+ 527 1317
+ 526 1318
+ 525 1319
+ 524 1320
+ 522 1321
+ 520 1322
+ 518 1323
+ 1 1324
+ 51 1325
+ 328 1326
+ 313 647
+ 372 1328
+ 371 1329
+ 604 1330
+ 603 1331
+ 602 1332
+ 601 1333
+ 600 1334
+ 599 1335
+ 598 1336
+ 536 1337
+ 597 1338
+ 596 1339
+ 595 1340
+ 532 1341
+ 594 1342
+ 592 1343
+ 591 1344
+ 528 1345
+ 5 1346
+ 51 1347
+ 377 1348
= 1349 1
+ 328 1325
+ 51 1351
+ 377 1347
+ 51 1353
= 1354 677
= 1353 1
+ 328 1324
+ 1 1357
+ 377 1346
+ 5 1359
= 1360 8
= 1359 1
+ 328 1323
+ 518 1363
+ 377 1345
+ 528 1365
= 1366 690
= 1365 1
+ 328 1322
+ 520 1369
+ 377 1344
+ 591 1371
= 1372 697
= 1371 1
+ 328 1321
+ 522 1375
+ 377 1343
+ 592 1377
= 1378 704
= 1377 1
+ 328 1320
+ 524 1381
+ 377 1342
+ 594 1383
= 1384 711
= 1383 1
+ 328 1319
+ 525 1387
+ 377 1341
+ 532 1389
= 1390 718
= 1389 1
+ 328 1318
+ 526 1393
+ 377 1340
+ 595 1395
= 1396 725
= 1395 1
+ 328 1317
+ 527 1399
+ 377 1339
+ 596 1401
= 1402 732
= 1401 1
+ 328 1316
+ 528 1405
+ 377 1338
+ 597 1407
= 1408 739
= 1407 1
+ 328 1315
+ 529 1411
+ 377 1337
+ 536 1413
= 1414 746
= 1413 1
+ 328 1314
+ 530 1417
+ 377 1336
+ 598 1419
= 1420 753
= 1419 1
+ 328 1313
+ 531 1423
+ 377 1335
+ 599 1425
= 1426 760
= 1425 1
+ 328 1312
+ 532 1429
+ 377 1334
+ 600 1431
= 1432 767
= 1431 1
+ 328 1311
+ 533 1435
+ 377 1333
+ 601 1437
= 1438 774
= 1437 1
+ 328 1310
+ 534 1441
+ 377 1332
+ 602 1443
= 1444 781
= 1443 1
+ 328 1309
+ 535 1447
+ 377 1331
+ 603 1449
= 1450 788
= 1449 1
+ 328 1308
+ 536 1453
+ 377 1330
+ 604 1455
= 1456 790
= 1455 1
+ 328 1307
+ 320 1459
+ 377 1329
+ 371 1461
= 1462 1117
= 1461 1
+ 328 1306
+ 323 1465
+ 377 1328
+ 372 1467
= 1468 1119
+ 313 1
+ 377 1470
+ 377 1
+ 313 1472
= 1471 1473
* 315 319
+ 1475 8
+ 1475 1
+ 5 1477
= 1476 1478
all 1479
spec 34 328 349
spec 1480 316 1481
spec 1474 537 1482
refl 1466
law 1484
subst 1469 1465 539 1483 1485
+ 377 1119
+ 372 1472
= 1487 1488
spec 1480 323 1481
spec 1489 1306 1490
subst 1464 1466 962 1486 1491
refl 1460
law 1493
subst 1463 1459 962 1492 1494
+ 377 1117
+ 371 1472
= 1496 1497
spec 1480 320 1481
spec 1498 1307 1499
subst 1458 1460 963 1495 1500
refl 1454
law 1502
subst 1457 1453 963 1501 1503
+ 377 790
+ 604 1472
= 1505 1506
spec 1480 536 1481
spec 1507 1308 1508
subst 1452 1454 964 1504 1509
refl 1448
law 1511
subst 1451 1447 964 1510 1512
+ 377 788
+ 603 1472
= 1514 1515
spec 1480 535 1481
spec 1516 1309 1517
subst 1446 1448 965 1513 1518
refl 1442
law 1520
subst 1445 1441 965 1519 1521
+ 377 781
+ 602 1472
= 1523 1524
spec 1480 534 1481
spec 1525 1310 1526
subst 1440 1442 966 1522 1527
refl 1436
law 1529
subst 1439 1435 966 1528 1530
+ 377 774
+ 601 1472
= 1532 1533
spec 1480 533 1481
spec 1534 1311 1535
subst 1434 1436 967 1531 1536
refl 1430
law 1538
subst 1433 1429 967 1537 1539
+ 377 767
+ 600 1472
= 1541 1542
spec 1480 532 1481
spec 1543 1312 1544
subst 1428 1430 968 1540 1545
refl 1424
law 1547
subst 1427 1423 968 1546 1548
+ 377 760
+ 599 1472
= 1550 1551
spec 1480 531 1481
spec 1552 1313 1553
subst 1422 1424 969 1549 1554
refl 1418
law 1556
subst 1421 1417 969 1555 1557
+ 377 753
+ 598 1472
= 1559 1560
spec 1480 530 1481
spec 1561 1314 1562
subst 1416 1418 970 1558 1563
refl 1412
law 1565
subst 1415 1411 970 1564 1566
+ 377 746
+ 536 1472
= 1568 1569
spec 1480 529 1481
spec 1570 1315 1571
subst 1410 1412 971 1567 1572
refl 1406
law 1574
subst 1409 1405 971 1573 1575
+ 377 739
+ 597 1472
= 1577 1578
spec 1480 528 1481
spec 1579 1316 1580
subst 1404 1406 972 1576 1581
refl 1400
law 1583
subst 1403 1399 972 1582 1584
+ 377 732
+ 596 1472
= 1586 1587
spec 1480 527 1481
spec 1588 1317 1589
subst 1398 1400 973 1585 1590
refl 1394
law 1592
subst 1397 1393 973 1591 1593
+ 377 725
+ 595 1472
= 1595 1596
spec 1480 526 1481
spec 1597 1318 1598
subst 1392 1394 974 1594 1599
refl 1388
law 1601
subst 1391 1387 974 1600 1602
+ 377 718
+ 532 1472
= 1604 1605
spec 1480 525 1481
spec 1606 1319 1607
subst 1386 1388 975 1603 1608
refl 1382
law 1610
subst 1385 1381 975 1609 1611
+ 377 711
+ 594 1472
= 1613 1614
spec 1480 524 1481
spec 1615 1320 1616
subst 1380 1382 976 1612 1617
refl 1376
law 1619
subst 1379 1375 976 1618 1620
+ 377 704
+ 592 1472
= 1622 1623
spec 1480 522 1481
spec 1624 1321 1625
subst 1374 1376 977 1621 1626
refl 1370
law 1628
subst 1373 1369 977 1627 1629
+ 377 697
+ 591 1472
= 1631 1632
spec 1480 520 1481
spec 1633 1322 1634
subst 1368 1370 978 1630 1635
refl 1364
law 1637
subst 1367 1363 978 1636 1638
+ 377 690
+ 528 1472
= 1640 1641
spec 1480 518 1481
spec 1642 1323 1643
subst 1362 1364 979 1639 1644
refl 1358
law 1646
subst 1361 1357 979 1645 1647
+ 377 8
+ 5 1472
= 1649 1650
spec 1480 1 1481
spec 1651 1324 1652
subst 1356 1358 980 1648 1653
refl 1352
law 1655
subst 1355 1351 980 1654 1656
+ 377 677
+ 51 1472
= 1658 1659
spec 1480 51 1481
spec 1660 1325 1661
subst 1350 1352 981 1657 1662
+ 329 587
+ 328 1664
+ 378 625
+ 377 1666
= 1667 1472
= 1666 1
+ 329 586
+ 51 1670
+ 378 624
+ 51 1672
= 1673 677
= 1672 1
+ 329 585
+ 1 1676
+ 378 623
+ 5 1678
= 1679 8
= 1678 1
+ 329 584
+ 518 1682
+ 378 622
+ 528 1684
= 1685 690
= 1684 1
+ 329 583
+ 520 1688
+ 378 621
+ 591 1690
= 1691 697
= 1690 1
+ 329 582
+ 522 1694
+ 378 620
+ 592 1696
= 1697 704
= 1696 1
+ 329 581
+ 524 1700
+ 378 619
+ 594 1702
= 1703 711
= 1702 1
+ 329 580
+ 525 1706
+ 378 618
+ 532 1708
= 1709 718
= 1708 1
+ 329 579
+ 526 1712
+ 378 617
+ 595 1714
= 1715 725
= 1714 1
+ 329 578
+ 527 1718
+ 378 616
+ 596 1720
= 1721 732
= 1720 1
+ 329 577
+ 528 1724
+ 378 615
+ 597 1726
= 1727 739
= 1726 1
+ 329 576
+ 529 1730
+ 378 614
+ 536 1732
= 1733 746
= 1732 1
+ 329 575
+ 530 1736
+ 378 613
+ 598 1738
= 1739 753
= 1738 1
+ 329 574
+ 531 1742
+ 378 612
+ 599 1744
= 1745 760
= 1744 1
+ 329 573
+ 532 1748
+ 378 611
+ 600 1750
= 1751 767
= 1750 1
+ 329 572
+ 533 1754
+ 378 610
+ 601 1756
= 1757 774
= 1756 1
+ 329 571
+ 534 1760
+ 378 609
+ 602 1762
= 1763 781
= 1762 1
+ 329 570
+ 535 1766
+ 378 608
+ 603 1768
= 1769 788
= 1768 1
+ 329 569
+ 536 1772
+ 378 607
+ 604 1774
= 1775 790
= 1774 1
+ 329 568
+ 320 1778
+ 378 606
+ 371 1780
= 1781 1117
= 1780 1
+ 329 567
+ 323 1784
+ 378 605
+ 372 1786
= 1787 1119
+ 378 1470
+ 378 1
+ 313 1790
= 1789 1791
* 312 322
+ 1793 8
+ 1793 1
+ 5 1795
= 1794 1796
all 1797
spec 34 329 349
spec 1798 316 1799
spec 1792 313 1800
refl 1785
law 1802
subst 1788 1784 1306 1801 1803
+ 378 1119
+ 372 1790
= 1805 1806
spec 1798 323 1799
spec 1807 567 1808
subst 1783 1785 1307 1804 1809
refl 1779
law 1811
subst 1782 1778 1307 1810 1812
+ 378 1117
+ 371 1790
= 1814 1815
spec 1798 320 1799
spec 1816 568 1817
subst 1777 1779 1308 1813 1818
refl 1773
law 1820
subst 1776 1772 1308 1819 1821
+ 378 790
+ 604 1790
= 1823 1824
spec 1798 536 1799
spec 1825 569 1826
subst 1771 1773 1309 1822 1827
refl 1767
law 1829
subst 1770 1766 1309 1828 1830
+ 378 788
+ 603 1790
= 1832 1833
spec 1798 535 1799
spec 1834 570 1835
subst 1765 1767 1310 1831 1836
refl 1761
law 1838
subst 1764 1760 1310 1837 1839
+ 378 781
+ 602 1790
= 1841 1842
spec 1798 534 1799
spec 1843 571 1844
subst 1759 1761 1311 1840 1845
refl 1755
law 1847
subst 1758 1754 1311 1846 1848
+ 378 774
+ 601 1790
= 1850 1851
spec 1798 533 1799
spec 1852 572 1853
subst 1753 1755 1312 1849 1854
refl 1749
law 1856
subst 1752 1748 1312 1855 1857
+ 378 767
+ 600 1790
= 1859 1860
spec 1798 532 1799
spec 1861 573 1862
subst 1747 1749 1313 1858 1863
refl 1743
law 1865
subst 1746 1742 1313 1864 1866
+ 378 760
+ 599 1790
= 1868 1869
spec 1798 531 1799
spec 1870 574 1871
subst 1741 1743 1314 1867 1872
refl 1737
law 1874
subst 1740 1736 1314 1873 1875
+ 378 753
+ 598 1790
= 1877 1878
spec 1798 530 1799
spec 1879 575 1880
subst 1735 1737 1315 1876 1881
refl 1731
law 1883
subst 1734 1730 1315 1882 1884
+ 378 746
+ 536 1790
= 1886 1887
spec 1798 529 1799
spec 1888 576 1889
subst 1729 1731 1316 1885 1890
refl 1725
law 1892
subst 1728 1724 1316 1891 1893
+ 378 739
+ 597 1790
= 1895 1896
spec 1798 528 1799
spec 1897 577 1898
subst 1723 1725 1317 1894 1899
refl 1719
law 1901
subst 1722 1718 1317 1900 1902
+ 378 732
+ 596 1790
= 1904 1905
spec 1798 527 1799
spec 1906 578 1907
subst 1717 1719 1318 1903 1908
refl 1713
law 1910
subst 1716 1712 1318 1909 1911
+ 378 725
+ 595 1790
= 1913 1914
spec 1798 526 1799
spec 1915 579 1916
subst 1711 1713 1319 1912 1917
refl 1707
law 1919
subst 1710 1706 1319 1918 1920
+ 378 718
+ 532 1790
= 1922 1923
spec 1798 525 1799
spec 1924 580 1925
subst 1705 1707 1320 1921 1926
refl 1701
law 1928
subst 1704 1700 1320 1927 1929
+ 378 711
+ 594 1790
= 1931 1932
spec 1798 524 1799
spec 1933 581 1934
subst 1699 1701 1321 1930 1935
refl 1695
law 1937
subst 1698 1694 1321 1936 1938
+ 378 704
+ 592 1790
= 1940 1941
spec 1798 522 1799
spec 1942 582 1943
subst 1693 1695 1322 1939 1944
refl 1689
law 1946
subst 1692 1688 1322 1945 1947
+ 378 697
+ 591 1790
= 1949 1950
spec 1798 520 1799
spec 1951 583 1952
subst 1687 1689 1323 1948 1953
refl 1683
law 1955
subst 1686 1682 1323 1954 1956
+ 378 690
+ 528 1790
= 1958 1959
spec 1798 518 1799
spec 1960 584 1961
subst 1681 1683 1324 1957 1962
refl 1677
law 1964
subst 1680 1676 1324 1963 1965
+ 378 8
+ 5 1790
= 1967 1968
spec 1798 1 1799
spec 1969 585 1970
subst 1675 1677 1325 1966 1971
refl 1671
law 1973
subst 1674 1670 1325 1972 1974
+ 378 677
+ 51 1790
= 1976 1977
spec 1798 51 1799
spec 1978 586 1979
subst 1669 1671 1326 1975 1980
refl 1665
law 1982
subst 1668 1664 1326 1981 1983
+ 379 1
+ 377 1790
= 1985 1986
+ 1475 5
+ 1988 1
= 1989 1476
all 1990
spec 23 328 349
spec 1991 329 1992
spec 1987 587 1993
subst 1305 1665 1327 1984 1994
subst 1305 1327 981 1663 1995
refl 1301
law 1997
subst 1304 1300 981 1996 1998
+ 589 1
+ 380 1985
= 2000 2001
+ 1123 5
+ 2003 1
= 2004 1124
all 2005
spec 23 331 349
spec 2006 330 2007
spec 2002 587 2008
subst 961 1301 982 1999 2009
subst 961 982 645 1299 2010
refl 957
law 2012
subst 960 956 645 2011 2013
+ 590 1
+ 331 2000
= 2015 2016
+ 380 5
+ 2018 1
= 2019 795
all 2020
spec 23 332 349
spec 2021 565 2022
spec 2017 587 2023
subst 627 957 646 2014 2024
subst 627 646 561 955 2025
+ 566 414
+ 590 509
= 2028 2015
= 509 1
+ 533 570
+ 531 2031
+ 530 2032
+ 527 2033
+ 526 2034
+ 524 2035
+ 518 2036
+ 534 535
+ 532 2038
+ 529 2039
+ 528 2040
+ 525 2041
+ 522 2042
+ 520 2043
+ 1 2044
+ 51 2045
+ 2037 2046
+ 601 608
+ 599 2048
+ 598 2049
+ 596 2050
+ 595 2051
+ 594 2052
+ 528 2053
+ 602 603
+ 600 2055
+ 536 2056
+ 597 2057
+ 532 2058
+ 592 2059
+ 591 2060
+ 5 2061
+ 51 2062
+ 2054 2063
= 2064 1
+ 1 584
+ 51 2066
+ 518 2067
+ 5 622
+ 51 2069
+ 528 2070
= 2071 1
+ 518 2066
+ 51 2073
+ 528 2069
+ 51 2075
= 2076 677
+ 528 8
+ 5 690
= 2078 2079
+ 597 8
+ 5 739
= 2081 2082
all 2083
spec 34 518 349
spec 2084 1 2085
spec 2080 584 2086
refl 2074
law 2088
subst 2077 2073 586 2087 2089
+ 528 677
+ 51 690
= 2091 2092
spec 2084 51 2085
spec 2093 2066 2094
subst 2072 2074 587 2090 2095
+ 2036 2046
+ 518 2097
+ 2053 2063
+ 528 2099
= 2100 690
= 2099 1
+ 522 581
+ 520 2103
+ 1 2104
+ 51 2105
+ 524 2106
+ 592 619
+ 591 2108
+ 5 2109
+ 51 2110
+ 594 2111
= 2112 1
+ 524 2105
+ 51 2114
+ 594 2110
+ 51 2116
= 2117 677
= 2116 1
+ 524 2104
+ 1 2120
+ 594 2109
+ 5 2122
= 2123 8
= 2122 1
+ 524 2103
+ 520 2126
+ 594 2108
+ 591 2128
= 2129 697
+ 594 704
+ 592 711
= 2131 2132
* 311 319
* 112 2134
+ 2135 8
+ 2135 1
+ 5 2137
= 2136 2138
all 2139
spec 34 524 349
spec 2140 522 2141
spec 2133 581 2142
refl 2127
law 2144
subst 2130 2126 583 2143 2145
+ 594 697
+ 591 711
= 2147 2148
spec 2140 520 2141
spec 2149 2103 2150
subst 2125 2127 584 2146 2151
refl 2121
law 2153
subst 2124 2120 584 2152 2154
+ 594 8
+ 5 711
= 2156 2157
spec 2140 1 2141
spec 2158 2104 2159
subst 2119 2121 2066 2155 2160
refl 2115
law 2162
subst 2118 2114 2066 2161 2163
+ 594 677
+ 51 711
= 2165 2166
spec 2140 51 2141
spec 2167 2105 2168
subst 2113 2115 2067 2164 2169
+ 2035 2046
+ 524 2171
+ 2052 2063
+ 594 2173
= 2174 711
= 2173 1
+ 525 579
+ 522 2177
+ 520 2178
+ 1 2179
+ 51 2180
+ 526 2181
+ 532 617
+ 592 2183
+ 591 2184
+ 5 2185
+ 51 2186
+ 595 2187
= 2188 1
+ 526 2180
+ 51 2190
+ 595 2186
+ 51 2192
= 2193 677
= 2192 1
+ 526 2179
+ 1 2196
+ 595 2185
+ 5 2198
= 2199 8
= 2198 1
+ 526 2178
+ 520 2202
+ 595 2184
+ 591 2204
= 2205 697
= 2204 1
+ 526 2177
+ 522 2208
+ 595 2183
+ 592 2210
= 2211 704
+ 595 718
+ 532 725
= 2213 2214
* 127 372
+ 2216 8
+ 2216 1
+ 5 2218
= 2217 2219
all 2220
spec 34 526 349
spec 2221 525 2222
spec 2215 579 2223
refl 2209
law 2225
subst 2212 2208 581 2224 2226
+ 595 704
+ 592 725
= 2228 2229
spec 2221 522 2222
spec 2230 2177 2231
subst 2207 2209 2103 2227 2232
refl 2203
law 2234
subst 2206 2202 2103 2233 2235
+ 595 697
+ 591 725
= 2237 2238
spec 2221 520 2222
spec 2239 2178 2240
subst 2201 2203 2104 2236 2241
refl 2197
law 2243
subst 2200 2196 2104 2242 2244
+ 595 8
+ 5 725
= 2246 2247
spec 2221 1 2222
spec 2248 2179 2249
subst 2195 2197 2105 2245 2250
refl 2191
law 2252
subst 2194 2190 2105 2251 2253
+ 595 677
+ 51 725
= 2255 2256
spec 2221 51 2222
spec 2257 2180 2258
subst 2189 2191 2106 2254 2259
+ 2034 2046
+ 526 2261
+ 2051 2063
+ 595 2263
= 2264 725
= 2263 1
+ 525 578
+ 522 2267
+ 520 2268
+ 1 2269
+ 51 2270
+ 527 2271
+ 532 616
+ 592 2273
+ 591 2274
+ 5 2275
+ 51 2276
+ 596 2277
= 2278 1
+ 527 2270
+ 51 2280
+ 596 2276
+ 51 2282
= 2283 677
= 2282 1
+ 527 2269
+ 1 2286
+ 596 2275
+ 5 2288
= 2289 8
= 2288 1
+ 527 2268
+ 520 2292
+ 596 2274
+ 591 2294
= 2295 697
= 2294 1
+ 527 2267
+ 522 2298
+ 596 2273
+ 592 2300
= 2301 704
+ 596 718
+ 532 732
= 2303 2304
* 127 377
+ 2306 8
+ 2306 1
+ 5 2308
= 2307 2309
all 2310
spec 34 527 349
spec 2311 525 2312
spec 2305 578 2313
refl 2299
law 2315
subst 2302 2298 2177 2314 2316
+ 596 704
+ 592 732
= 2318 2319
spec 2311 522 2312
spec 2320 2267 2321
subst 2297 2299 2178 2317 2322
refl 2293
law 2324
subst 2296 2292 2178 2323 2325
+ 596 697
+ 591 732
= 2327 2328
spec 2311 520 2312
spec 2329 2268 2330
subst 2291 2293 2179 2326 2331
refl 2287
law 2333
subst 2290 2286 2179 2332 2334
+ 596 8
+ 5 732
= 2336 2337
spec 2311 1 2312
spec 2338 2269 2339
subst 2285 2287 2180 2335 2340
refl 2281
law 2342
subst 2284 2280 2180 2341 2343
+ 596 677
+ 51 732
= 2345 2346
spec 2311 51 2312
spec 2347 2270 2348
subst 2279 2281 2181 2344 2349
+ 2033 2046
+ 527 2351
+ 2050 2063
+ 596 2353
= 2354 732
= 2353 1
+ 529 575
+ 528 2357
+ 525 2358
+ 522 2359
+ 520 2360
+ 1 2361
+ 51 2362
+ 530 2363
+ 536 613
+ 597 2365
+ 532 2366
+ 592 2367
+ 591 2368
+ 5 2369
+ 51 2370
+ 598 2371
= 2372 1
+ 530 2362
+ 51 2374
+ 598 2370
+ 51 2376
= 2377 677
= 2376 1
+ 530 2361
+ 1 2380
+ 598 2369
+ 5 2382
= 2383 8
= 2382 1
+ 530 2360
+ 520 2386
+ 598 2368
+ 591 2388
= 2389 697
= 2388 1
+ 530 2359
+ 522 2392
+ 598 2367
+ 592 2394
= 2395 704
= 2394 1
+ 530 2358
+ 525 2398
+ 598 2366
+ 532 2400
= 2401 718
= 2400 1
+ 530 2357
+ 528 2404
+ 598 2365
+ 597 2406
= 2407 739
+ 598 746
+ 536 753
= 2409 2410
* 318 372
+ 2412 8
+ 2412 1
+ 5 2414
= 2413 2415
all 2416
spec 34 530 349
spec 2417 529 2418
spec 2411 575 2419
refl 2405
law 2421
subst 2408 2404 577 2420 2422
+ 598 739
+ 597 753
= 2424 2425
spec 2417 528 2418
spec 2426 2357 2427
subst 2403 2405 578 2423 2428
refl 2399
law 2430
subst 2402 2398 578 2429 2431
+ 598 718
+ 532 753
= 2433 2434
spec 2417 525 2418
spec 2435 2358 2436
subst 2397 2399 2267 2432 2437
refl 2393
law 2439
subst 2396 2392 2267 2438 2440
+ 598 704
+ 592 753
= 2442 2443
spec 2417 522 2418
spec 2444 2359 2445
subst 2391 2393 2268 2441 2446
refl 2387
law 2448
subst 2390 2386 2268 2447 2449
+ 598 697
+ 591 753
= 2451 2452
spec 2417 520 2418
spec 2453 2360 2454
subst 2385 2387 2269 2450 2455
refl 2381
law 2457
subst 2384 2380 2269 2456 2458
+ 598 8
+ 5 753
= 2460 2461
spec 2417 1 2418
spec 2462 2361 2463
subst 2379 2381 2270 2459 2464
refl 2375
law 2466
subst 2378 2374 2270 2465 2467
+ 598 677
+ 51 753
= 2469 2470
spec 2417 51 2418
spec 2471 2362 2472
subst 2373 2375 2271 2468 2473
+ 2032 2046
+ 530 2475
+ 2049 2063
+ 598 2477
= 2478 753
= 2477 1
+ 529 574
+ 528 2481
+ 525 2482
+ 522 2483
+ 520 2484
+ 1 2485
+ 51 2486
+ 531 2487
+ 536 612
+ 597 2489
+ 532 2490
+ 592 2491
+ 591 2492
+ 5 2493
+ 51 2494
+ 599 2495
= 2496 1
+ 531 2486
+ 51 2498
+ 599 2494
+ 51 2500
= 2501 677
= 2500 1
+ 531 2485
+ 1 2504
+ 599 2493
+ 5 2506
= 2507 8
= 2506 1
+ 531 2484
+ 520 2510
+ 599 2492
+ 591 2512
= 2513 697
= 2512 1
+ 531 2483
+ 522 2516
+ 599 2491
+ 592 2518
= 2519 704
= 2518 1
+ 531 2482
+ 525 2522
+ 599 2490
+ 532 2524
= 2525 718
= 2524 1
+ 531 2481
+ 528 2528
+ 599 2489
+ 597 2530
= 2531 739
+ 599 746
+ 536 760
= 2533 2534
* 318 377
+ 2536 8
+ 2536 1
+ 5 2538
= 2537 2539
all 2540
spec 34 531 349
spec 2541 529 2542
spec 2535 574 2543
refl 2529
law 2545
subst 2532 2528 2357 2544 2546
+ 599 739
+ 597 760
= 2548 2549
spec 2541 528 2542
spec 2550 2481 2551
subst 2527 2529 2358 2547 2552
refl 2523
law 2554
subst 2526 2522 2358 2553 2555
+ 599 718
+ 532 760
= 2557 2558
spec 2541 525 2542
spec 2559 2482 2560
subst 2521 2523 2359 2556 2561
refl 2517
law 2563
subst 2520 2516 2359 2562 2564
+ 599 704
+ 592 760
= 2566 2567
spec 2541 522 2542
spec 2568 2483 2569
subst 2515 2517 2360 2565 2570
refl 2511
law 2572
subst 2514 2510 2360 2571 2573
+ 599 697
+ 591 760
= 2575 2576
spec 2541 520 2542
spec 2577 2484 2578
subst 2509 2511 2361 2574 2579
refl 2505
law 2581
subst 2508 2504 2361 2580 2582
+ 599 8
+ 5 760
= 2584 2585
spec 2541 1 2542
spec 2586 2485 2587
subst 2503 2505 2362 2583 2588
refl 2499
law 2590
subst 2502 2498 2362 2589 2591
+ 599 677
+ 51 760
= 2593 2594
spec 2541 51 2542
spec 2595 2486 2596
subst 2497 2499 2363 2592 2597
+ 2031 2046
+ 531 2599
+ 2048 2063
+ 599 2601
= 2602 760
= 2601 1
+ 532 572
+ 529 2605
+ 528 2606
+ 525 2607
+ 522 2608
+ 520 2609
+ 1 2610
+ 51 2611
+ 533 2612
+ 600 610
+ 536 2614
+ 597 2615
+ 532 2616
+ 592 2617
+ 591 2618
+ 5 2619
+ 51 2620
+ 601 2621
= 2622 1
+ 533 2611
+ 51 2624
+ 601 2620
+ 51 2626
= 2627 677
= 2626 1
+ 533 2610
+ 1 2630
+ 601 2619
+ 5 2632
= 2633 8
= 2632 1
+ 533 2609
+ 520 2636
+ 601 2618
+ 591 2638
= 2639 697
= 2638 1
+ 533 2608
+ 522 2642
+ 601 2617
+ 592 2644
= 2645 704
= 2644 1
+ 533 2607
+ 525 2648
+ 601 2616
+ 532 2650
= 2651 718
= 2650 1
+ 533 2606
+ 528 2654
+ 601 2615
+ 597 2656
= 2657 739
= 2656 1
+ 533 2605
+ 529 2660
+ 601 2614
+ 536 2662
= 2663 746
+ 601 767
+ 600 774
= 2665 2666
* 321 593
+ 2668 8
+ 2668 1
+ 5 2670
= 2669 2671
all 2672
spec 34 533 349
spec 2673 532 2674
spec 2667 572 2675
refl 2661
law 2677
subst 2664 2660 574 2676 2678
+ 601 746
+ 536 774
= 2680 2681
spec 2673 529 2674
spec 2682 2605 2683
subst 2659 2661 2481 2679 2684
refl 2655
law 2686
subst 2658 2654 2481 2685 2687
+ 601 739
+ 597 774
= 2689 2690
spec 2673 528 2674
spec 2691 2606 2692
subst 2653 2655 2482 2688 2693
refl 2649
law 2695
subst 2652 2648 2482 2694 2696
+ 601 718
+ 532 774
= 2698 2699
spec 2673 525 2674
spec 2700 2607 2701
subst 2647 2649 2483 2697 2702
refl 2643
law 2704
subst 2646 2642 2483 2703 2705
+ 601 704
+ 592 774
= 2707 2708
spec 2673 522 2674
spec 2709 2608 2710
subst 2641 2643 2484 2706 2711
refl 2637
law 2713
subst 2640 2636 2484 2712 2714
+ 601 697
+ 591 774
= 2716 2717
spec 2673 520 2674
spec 2718 2609 2719
subst 2635 2637 2485 2715 2720
refl 2631
law 2722
subst 2634 2630 2485 2721 2723
+ 601 8
+ 5 774
= 2725 2726
spec 2673 1 2674
spec 2727 2610 2728
subst 2629 2631 2486 2724 2729
refl 2625
law 2731
subst 2628 2624 2486 2730 2732
+ 601 677
+ 51 774
= 2734 2735
spec 2673 51 2674
spec 2736 2611 2737
subst 2623 2625 2487 2733 2738
+ 570 2046
+ 533 2740
+ 608 2063
+ 601 2742
= 2743 774
= 2742 1
+ 535 569
+ 534 2746
+ 532 2747
+ 529 2748
+ 528 2749
+ 525 2750
+ 522 2751
+ 520 2752
+ 1 2753
+ 51 2754
+ 536 2755
+ 603 607
+ 602 2757
+ 600 2758
+ 536 2759
+ 597 2760
+ 532 2761
+ 592 2762
+ 591 2763
+ 5 2764
+ 51 2765
+ 604 2766
= 2767 1
+ 536 2754
+ 51 2769
+ 604 2765
+ 51 2771
= 2772 677
= 2771 1
+ 536 2753
+ 1 2775
+ 604 2764
+ 5 2777
= 2778 8
= 2777 1
+ 536 2752
+ 520 2781
+ 604 2763
+ 591 2783
= 2784 697
= 2783 1
+ 536 2751
+ 522 2787
+ 604 2762
+ 592 2789
= 2790 704
= 2789 1
+ 536 2750
+ 525 2793
+ 604 2761
+ 532 2795
= 2796 718
= 2795 1
+ 536 2749
+ 528 2799
+ 604 2760
+ 597 2801
= 2802 739
= 2801 1
+ 536 2748
+ 529 2805
+ 604 2759
+ 536 2807
= 2808 746
= 2807 1
+ 536 2747
+ 532 2811
+ 604 2758
+ 600 2813
= 2814 767
= 2813 1
+ 536 2746
+ 534 2817
+ 604 2757
+ 602 2819
= 2820 781
+ 604 788
+ 603 790
= 2822 2823
* 321 2134
+ 2825 8
+ 2825 1
+ 5 2827
= 2826 2828
all 2829
spec 34 536 349
spec 2830 535 2831
spec 2824 569 2832
refl 2818
law 2834
subst 2821 2817 571 2833 2835
+ 604 781
+ 602 790
= 2837 2838
spec 2830 534 2831
spec 2839 2746 2840
subst 2816 2818 572 2836 2841
refl 2812
law 2843
subst 2815 2811 572 2842 2844
+ 604 767
+ 600 790
= 2846 2847
spec 2830 532 2831
spec 2848 2747 2849
subst 2810 2812 2605 2845 2850
refl 2806
law 2852
subst 2809 2805 2605 2851 2853
+ 604 746
+ 536 790
= 2855 2856
spec 2830 529 2831
spec 2857 2748 2858
subst 2804 2806 2606 2854 2859
refl 2800
law 2861
subst 2803 2799 2606 2860 2862
+ 604 739
+ 597 790
= 2864 2865
spec 2830 528 2831
spec 2866 2749 2867
subst 2798 2800 2607 2863 2868
refl 2794
law 2870
subst 2797 2793 2607 2869 2871
+ 604 718
+ 532 790
= 2873 2874
spec 2830 525 2831
spec 2875 2750 2876
subst 2792 2794 2608 2872 2877
refl 2788
law 2879
subst 2791 2787 2608 2878 2880
+ 604 704
+ 592 790
= 2882 2883
spec 2830 522 2831
spec 2884 2751 2885
subst 2786 2788 2609 2881 2886
refl 2782
law 2888
subst 2785 2781 2609 2887 2889
+ 604 697
+ 591 790
= 2891 2892
spec 2830 520 2831
spec 2893 2752 2894
subst 2780 2782 2610 2890 2895
refl 2776
law 2897
subst 2779 2775 2610 2896 2898
+ 604 8
+ 5 790
= 2900 2901
spec 2830 1 2831
spec 2902 2753 2903
subst 2774 2776 2611 2899 2904
refl 2770
law 2906
subst 2773 2769 2611 2905 2907
+ 604 677
+ 51 790
= 2909 2910
spec 2830 51 2831
spec 2911 2754 2912
subst 2768 2770 2612 2908 2913
+ 569 2046
+ 536 2915
+ 607 2063
+ 604 2917
= 2918 790
= 2917 1
+ 535 568
+ 534 2921
+ 532 2922
+ 529 2923
+ 528 2924
+ 525 2925
+ 522 2926
+ 520 2927
+ 1 2928
+ 51 2929
+ 320 2930
+ 603 606
+ 602 2932
+ 600 2933
+ 536 2934
+ 597 2935
+ 532 2936
+ 592 2937
+ 591 2938
+ 5 2939
+ 51 2940
+ 371 2941
= 2942 1
+ 320 2929
+ 51 2944
+ 371 2940
+ 51 2946
= 2947 677
= 2946 1
+ 320 2928
+ 1 2950
+ 371 2939
+ 5 2952
= 2953 8
= 2952 1
+ 320 2927
+ 520 2956
+ 371 2938
+ 591 2958
= 2959 697
= 2958 1
+ 320 2926
+ 522 2962
+ 371 2937
+ 592 2964
= 2965 704
= 2964 1
+ 320 2925
+ 525 2968
+ 371 2936
+ 532 2970
= 2971 718
= 2970 1
+ 320 2924
+ 528 2974
+ 371 2935
+ 597 2976
= 2977 739
= 2976 1
+ 320 2923
+ 529 2980
+ 371 2934
+ 536 2982
= 2983 746
= 2982 1
+ 320 2922
+ 532 2986
+ 371 2933
+ 600 2988
= 2989 767
= 2988 1
+ 320 2921
+ 534 2992
+ 371 2932
+ 602 2994
= 2995 781
+ 371 788
+ 603 1117
= 2997 2998
+ 439 8
+ 439 1
+ 5 3001
= 3000 3002
all 3003
spec 34 320 349
spec 3004 535 3005
spec 2999 568 3006
refl 2993
law 3008
subst 2996 2992 2746 3007 3009
+ 371 781
+ 602 1117
= 3011 3012
spec 3004 534 3005
spec 3013 2921 3014
subst 2991 2993 2747 3010 3015
refl 2987
law 3017
subst 2990 2986 2747 3016 3018
+ 371 767
+ 600 1117
= 3020 3021
spec 3004 532 3005
spec 3022 2922 3023
subst 2985 2987 2748 3019 3024
refl 2981
law 3026
subst 2984 2980 2748 3025 3027
+ 371 746
+ 536 1117
= 3029 3030
spec 3004 529 3005
spec 3031 2923 3032
subst 2979 2981 2749 3028 3033
refl 2975
law 3035
subst 2978 2974 2749 3034 3036
+ 371 739
+ 597 1117
= 3038 3039
spec 3004 528 3005
spec 3040 2924 3041
subst 2973 2975 2750 3037 3042
refl 2969
law 3044
subst 2972 2968 2750 3043 3045
+ 371 718
+ 532 1117
= 3047 3048
spec 3004 525 3005
spec 3049 2925 3050
subst 2967 2969 2751 3046 3051
refl 2963
law 3053
subst 2966 2962 2751 3052 3054
+ 371 704
+ 592 1117
= 3056 3057
spec 3004 522 3005
spec 3058 2926 3059
subst 2961 2963 2752 3055 3060
refl 2957
law 3062
subst 2960 2956 2752 3061 3063
+ 371 697
+ 591 1117
= 3065 3066
spec 3004 520 3005
spec 3067 2927 3068
subst 2955 2957 2753 3064 3069
refl 2951
law 3071
subst 2954 2950 2753 3070 3072
+ 371 8
+ 5 1117
= 3074 3075
spec 3004 1 3005
spec 3076 2928 3077
subst 2949 2951 2754 3073 3078
refl 2945
law 3080
subst 2948 2944 2754 3079 3081
+ 371 677
+ 51 1117
= 3083 3084
spec 3004 51 3005
spec 3085 2929 3086
subst 2943 2945 2755 3082 3087
+ 568 2046
+ 320 3089
+ 606 2063
+ 371 3091
= 3092 1117
= 3091 1
+ 535 567
+ 534 3095
+ 532 3096
+ 529 3097
+ 528 3098
+ 525 3099
+ 522 3100
+ 520 3101
+ 1 3102
+ 51 3103
+ 323 3104
+ 603 605
+ 602 3106
+ 600 3107
+ 536 3108
+ 597 3109
+ 532 3110
+ 592 3111
+ 591 3112
+ 5 3113
+ 51 3114
+ 372 3115
= 3116 1
+ 323 3103
+ 51 3118
+ 372 3114
+ 51 3120
= 3121 677
= 3120 1
+ 323 3102
+ 1 3124
+ 372 3113
+ 5 3126
= 3127 8
= 3126 1
+ 323 3101
+ 520 3130
+ 372 3112
+ 591 3132
= 3133 697
= 3132 1
+ 323 3100
+ 522 3136
+ 372 3111
+ 592 3138
= 3139 704
= 3138 1
+ 323 3099
+ 525 3142
+ 372 3110
+ 532 3144
= 3145 718
= 3144 1
+ 323 3098
+ 528 3148
+ 372 3109
+ 597 3150
= 3151 739
= 3150 1
+ 323 3097
+ 529 3154
+ 372 3108
+ 536 3156
= 3157 746
= 3156 1
+ 323 3096
+ 532 3160
+ 372 3107
+ 600 3162
= 3163 767
= 3162 1
+ 323 3095
+ 534 3166
+ 372 3106
+ 602 3168
= 3169 781
+ 372 788
+ 603 1119
= 3171 3172
+ 440 8
+ 440 1
+ 5 3175
= 3174 3176
all 3177
spec 34 323 349
spec 3178 535 3179
spec 3173 567 3180
refl 3167
law 3182
subst 3170 3166 2921 3181 3183
+ 372 781
+ 602 1119
= 3185 3186
spec 3178 534 3179
spec 3187 3095 3188
subst 3165 3167 2922 3184 3189
refl 3161
law 3191
subst 3164 3160 2922 3190 3192
+ 372 767
+ 600 1119
= 3194 3195
spec 3178 532 3179
spec 3196 3096 3197
subst 3159 3161 2923 3193 3198
refl 3155
law 3200
subst 3158 3154 2923 3199 3201
+ 372 746
+ 536 1119
= 3203 3204
spec 3178 529 3179
spec 3205 3097 3206
subst 3153 3155 2924 3202 3207
refl 3149
law 3209
subst 3152 3148 2924 3208 3210
+ 372 739
+ 597 1119
= 3212 3213
spec 3178 528 3179
spec 3214 3098 3215
subst 3147 3149 2925 3211 3216
refl 3143
law 3218
subst 3146 3142 2925 3217 3219
+ 372 718
+ 532 1119
= 3221 3222
spec 3178 525 3179
spec 3223 3099 3224
subst 3141 3143 2926 3220 3225
refl 3137
law 3227
subst 3140 3136 2926 3226 3228
+ 372 704
+ 592 1119
= 3230 3231
spec 3178 522 3179
spec 3232 3100 3233
subst 3135 3137 2927 3229 3234
refl 3131
law 3236
subst 3134 3130 2927 3235 3237
+ 372 697
+ 591 1119
= 3239 3240
spec 3178 520 3179
spec 3241 3101 3242
subst 3129 3131 2928 3238 3243
refl 3125
law 3245
subst 3128 3124 2928 3244 3246
+ 372 8
+ 5 1119
= 3248 3249
spec 3178 1 3179
spec 3250 3102 3251
subst 3123 3125 2929 3247 3252
refl 3119
law 3254
subst 3122 3118 2929 3253 3255
+ 372 677
+ 51 1119
= 3257 3258
spec 3178 51 3179
spec 3259 3103 3260
subst 3117 3119 2930 3256 3261
+ 567 2046
+ 323 3263
+ 605 2063
+ 372 3265
= 3266 1119
= 3265 1
+ 535 313
+ 534 3269
+ 532 3270
+ 529 3271
+ 528 3272
+ 525 3273
+ 522 3274
+ 520 3275
+ 1 3276
+ 51 3277
+ 316 3278
+ 603 368
+ 602 3280
+ 600 3281
+ 536 3282
+ 597 3283
+ 532 3284
+ 592 3285
+ 591 3286
+ 5 3287
+ 51 3288
+ 313 3289
= 3290 1
+ 316 3277
+ 51 3292
+ 313 3288
+ 51 3294
= 3295 677
= 3294 1
+ 316 3276
+ 1 3298
+ 313 3287
+ 5 3300
= 3301 8
= 3300 1
+ 316 3275
+ 520 3304
+ 313 3286
+ 591 3306
= 3307 697
= 3306 1
+ 316 3274
+ 522 3310
+ 313 3285
+ 592 3312
= 3313 704
= 3312 1
+ 316 3273
+ 525 3316
+ 313 3284
+ 532 3318
= 3319 718
= 3318 1
+ 316 3272
+ 528 3322
+ 313 3283
+ 597 3324
= 3325 739
= 3324 1
+ 316 3271
+ 529 3328
+ 313 3282
+ 536 3330
= 3331 746
= 3330 1
+ 316 3270
+ 532 3334
+ 313 3281
+ 600 3336
= 3337 767
= 3336 1
+ 316 3269
+ 534 3340
+ 313 3280
+ 602 3342
= 3343 781
+ 313 788
+ 603 1470
= 3345 3346
+ 368 8
+ 368 1
+ 5 3349
= 3348 3350
all 3351
spec 34 316 349
spec 3352 535 3353
spec 3347 313 3354
refl 3341
law 3356
subst 3344 3340 3095 3355 3357
+ 313 781
+ 602 1470
= 3359 3360
spec 3352 534 3353
spec 3361 3269 3362
subst 3339 3341 3096 3358 3363
refl 3335
law 3365
subst 3338 3334 3096 3364 3366
+ 313 767
+ 600 1470
= 3368 3369
spec 3352 532 3353
spec 3370 3270 3371
subst 3333 3335 3097 3367 3372
refl 3329
law 3374
subst 3332 3328 3097 3373 3375
+ 313 746
+ 536 1470
= 3377 3378
spec 3352 529 3353
spec 3379 3271 3380
subst 3327 3329 3098 3376 3381
refl 3323
law 3383
subst 3326 3322 3098 3382 3384
+ 313 739
+ 597 1470
= 3386 3387
spec 3352 528 3353
spec 3388 3272 3389
subst 3321 3323 3099 3385 3390
refl 3317
law 3392
subst 3320 3316 3099 3391 3393
+ 313 718
+ 532 1470
= 3395 3396
spec 3352 525 3353
spec 3397 3273 3398
subst 3315 3317 3100 3394 3399
refl 3311
law 3401
subst 3314 3310 3100 3400 3402
+ 313 704
+ 592 1470
= 3404 3405
spec 3352 522 3353
spec 3406 3274 3407
subst 3309 3311 3101 3403 3408
refl 3305
law 3410
subst 3308 3304 3101 3409 3411
+ 313 697
+ 591 1470
= 3413 3414
spec 3352 520 3353
spec 3415 3275 3416
subst 3303 3305 3102 3412 3417
refl 3299
law 3419
subst 3302 3298 3102 3418 3420
+ 313 8
+ 5 1470
= 3422 3423
spec 3352 1 3353
spec 3424 3276 3425
subst 3297 3299 3103 3421 3426
refl 3293
law 3428
subst 3296 3292 3103 3427 3429
+ 313 677
+ 51 1470
= 3431 3432
spec 3352 51 3353
spec 3433 3277 3434
subst 3291 3293 3104 3430 3435
+ 313 2046
+ 316 3437
+ 368 2063
+ 313 3439
= 3440 1470
= 3439 1
+ 313 2045
+ 51 3443
+ 368 2062
+ 51 3445
= 3446 677
= 3445 1
+ 313 2044
+ 1 3449
+ 368 2061
+ 5 3451
= 3452 8
= 3451 1
+ 313 2043
+ 520 3455
+ 368 2060
+ 591 3457
= 3458 697
= 3457 1
+ 313 2042
+ 522 3461
+ 368 2059
+ 592 3463
= 3464 704
= 3463 1
+ 313 2041
+ 525 3467
+ 368 2058
+ 532 3469
= 3470 718
= 3469 1
+ 313 2040
+ 528 3473
+ 368 2057
+ 597 3475
= 3476 739
= 3475 1
+ 313 2039
+ 529 3479
+ 368 2056
+ 536 3481
= 3482 746
= 3481 1
+ 313 2038
+ 532 3485
+ 368 2055
+ 600 3487
= 3488 767
= 3487 1
+ 313 535
+ 534 3491
+ 368 603
+ 602 3493
= 3494 781
+ 1 368
= 3349 3496
spec 15 313 349
spec 3497 535 3498
refl 3492
law 3500
subst 3495 3491 3269 3499 3501
+ 368 781
+ 602 3349
= 3503 3504
+ 436 8
+ 436 1
+ 5 3507
= 3506 3508
all 3509
spec 34 313 349
spec 3510 534 3511
spec 3505 535 3512
subst 3490 3492 3270 3502 3513
refl 3486
law 3515
subst 3489 3485 3270 3514 3516
+ 368 767
+ 600 3349
= 3518 3519
spec 3510 532 3511
spec 3520 2038 3521
subst 3484 3486 3271 3517 3522
refl 3480
law 3524
subst 3483 3479 3271 3523 3525
+ 368 746
+ 536 3349
= 3527 3528
spec 3510 529 3511
spec 3529 2039 3530
subst 3478 3480 3272 3526 3531
refl 3474
law 3533
subst 3477 3473 3272 3532 3534
+ 368 739
+ 597 3349
= 3536 3537
spec 3510 528 3511
spec 3538 2040 3539
subst 3472 3474 3273 3535 3540
refl 3468
law 3542
subst 3471 3467 3273 3541 3543
+ 368 718
+ 532 3349
= 3545 3546
spec 3510 525 3511
spec 3547 2041 3548
subst 3466 3468 3274 3544 3549
refl 3462
law 3551
subst 3465 3461 3274 3550 3552
+ 368 704
+ 592 3349
= 3554 3555
spec 3510 522 3511
spec 3556 2042 3557
subst 3460 3462 3275 3553 3558
refl 3456
law 3560
subst 3459 3455 3275 3559 3561
+ 368 697
+ 591 3349
= 3563 3564
spec 3510 520 3511
spec 3565 2043 3566
subst 3454 3456 3276 3562 3567
refl 3450
law 3569
subst 3453 3449 3276 3568 3570
spec 3510 1 3511
spec 3351 2044 3572
subst 3448 3450 3277 3571 3573
refl 3444
law 3575
subst 3447 3443 3277 3574 3576
+ 368 677
+ 51 3349
= 3578 3579
spec 3510 51 3511
spec 3580 2045 3581
subst 3442 3444 3278 3577 3582
refl 3438
law 3584
subst 3441 3437 3278 3583 3585
+ 605 1
+ 313 3349
= 3587 3588
+ 368 5
+ 3590 1
= 3591 3348
all 3592
spec 23 316 349
spec 3593 313 3594
spec 3589 2046 3595
subst 3268 3438 3279 3586 3596
subst 3268 3279 3104 3436 3597
refl 3264
law 3599
subst 3267 3263 3104 3598 3600
+ 606 1
+ 372 3587
= 3602 3603
+ 440 5
+ 3605 1
= 3606 3174
all 3607
spec 23 323 349
spec 3608 567 3609
spec 3604 2046 3610
subst 3094 3264 3105 3601 3611
subst 3094 3105 2930 3262 3612
refl 3090
law 3614
subst 3093 3089 2930 3613 3615
+ 607 1
+ 371 3602
= 3617 3618
+ 439 5
+ 3620 1
= 3621 3000
all 3622
spec 23 320 349
spec 3623 568 3624
spec 3619 2046 3625
subst 2920 3090 2931 3616 3626
subst 2920 2931 2755 3088 3627
refl 2916
law 3629
subst 2919 2915 2755 3628 3630
+ 608 1
+ 604 3617
= 3632 3633
+ 2825 5
+ 3635 1
= 3636 2826
all 3637
spec 23 536 349
spec 3638 569 3639
spec 3634 2046 3640
subst 2745 2916 2756 3631 3641
subst 2745 2756 2612 2914 3642
refl 2741
law 3644
subst 2744 2740 2612 3643 3645
+ 2048 1
+ 601 3632
= 3647 3648
+ 2668 5
+ 3650 1
= 3651 2669
all 3652
spec 23 533 349
spec 3653 570 3654
spec 3649 2046 3655
subst 2604 2741 2613 3646 3656
subst 2604 2613 2487 2739 3657
refl 2600
law 3659
subst 2603 2599 2487 3658 3660
+ 2049 1
+ 599 3647
= 3662 3663
+ 2536 5
+ 3665 1
= 3666 2537
all 3667
spec 23 531 349
spec 3668 2031 3669
spec 3664 2046 3670
subst 2480 2600 2488 3661 3671
subst 2480 2488 2363 2598 3672
refl 2476
law 3674
subst 2479 2475 2363 3673 3675
+ 2050 1
+ 598 3662
= 3677 3678
+ 2412 5
+ 3680 1
= 3681 2413
all 3682
spec 23 530 349
spec 3683 2032 3684
spec 3679 2046 3685
subst 2356 2476 2364 3676 3686
subst 2356 2364 2271 2474 3687
refl 2352
law 3689
subst 2355 2351 2271 3688 3690
+ 2051 1
+ 596 3677
= 3692 3693
+ 2306 5
+ 3695 1
= 3696 2307
all 3697
spec 23 527 349
spec 3698 2033 3699
spec 3694 2046 3700
subst 2266 2352 2272 3691 3701
subst 2266 2272 2181 2350 3702
refl 2262
law 3704
subst 2265 2261 2181 3703 3705
+ 2052 1
+ 595 3692
= 3707 3708
+ 2216 5
+ 3710 1
= 3711 2217
all 3712
spec 23 526 349
spec 3713 2034 3714
spec 3709 2046 3715
subst 2176 2262 2182 3706 3716
subst 2176 2182 2106 2260 3717
refl 2172
law 3719
subst 2175 2171 2106 3718 3720
+ 2053 1
+ 594 3707
= 3722 3723
+ 2135 5
+ 3725 1
= 3726 2136
all 3727
spec 23 524 349
spec 3728 2035 3729
spec 3724 2046 3730
subst 2102 2172 2107 3721 3731
subst 2102 2107 2067 2170 3732
refl 2098
law 3734
subst 2101 2097 2067 3733 3735
+ 2054 1
+ 528 3722
= 3737 3738
+ 597 5
+ 3740 1
= 3741 2081
all 3742
spec 23 518 349
spec 3743 2036 3744
spec 3739 2046 3745
subst 2065 2098 2068 3736 3746
subst 2065 2068 587 2096 3747
+ 2037 413
+ 2054 508
= 3750 3737
= 508 1
+ 2046 0
add0 2046
law 3754
+ 2046 412
+ 2063 507
+ 2063 1
= 3757 3758
= 507 1
+ 533 536
+ 531 3761
+ 530 3762
+ 527 3763
+ 526 3764
+ 524 3765
+ 518 3766
* 3767 0
mul0 3767
law 3769
* 1 0
= 507 3771
= 484 1
+ 530 531
+ 527 3774
+ 526 3775
+ 524 3761
+ 518 3777
+ 3776 3778
+ 598 599
+ 596 3780
+ 595 3781
+ 601 604
+ 594 3783
+ 528 3784
+ 3782 3785
= 3786 1
+ 524 3764
+ 518 3788
+ 526 3789
+ 599 3783
+ 598 3791
+ 596 3792
+ 594 3793
+ 528 3794
+ 595 3795
= 3796 1
+ 526 3788
+ 518 3798
+ 595 3794
+ 528 3800
= 3801 690
+ 595 711
+ 594 725
= 3803 3804
spec 2221 524 2222
spec 3805 3764 3806
refl 3799
law 3808
subst 3802 3798 3766 3807 3809
+ 595 690
+ 528 725
= 3811 3812
spec 2221 518 2222
spec 3813 3788 3814
subst 3797 3799 3767 3810 3815
+ 3775 3778
+ 526 3817
+ 3781 3785
+ 595 3819
= 3820 725
= 3819 1
+ 524 3763
+ 518 3823
+ 527 3824
+ 594 3792
+ 528 3826
+ 596 3827
= 3828 1
+ 527 3823
+ 518 3830
+ 596 3826
+ 528 3832
= 3833 690
+ 596 711
+ 594 732
= 3835 3836
spec 2311 524 2312
spec 3837 3763 3838
refl 3831
law 3840
subst 3834 3830 3788 3839 3841
+ 596 690
+ 528 732
= 3843 3844
spec 2311 518 2312
spec 3845 3823 3846
subst 3829 3831 3789 3842 3847
+ 3774 3778
+ 527 3849
+ 3780 3785
+ 596 3851
= 3852 732
= 3851 1
+ 524 3762
+ 518 3855
+ 530 3856
+ 594 3791
+ 528 3858
+ 598 3859
= 3860 1
+ 530 3855
+ 518 3862
+ 598 3858
+ 528 3864
= 3865 690
+ 598 711
+ 594 753
= 3867 3868
spec 2417 524 2418
spec 3869 3762 3870
refl 3863
law 3872
subst 3866 3862 3823 3871 3873
+ 598 690
+ 528 753
= 3875 3876
spec 2417 518 2418
spec 3877 3855 3878
subst 3861 3863 3824 3874 3879
+ 531 3778
+ 530 3881
+ 599 3785
+ 598 3883
= 3884 753
= 3883 1
+ 531 3777
+ 518 3887
+ 599 3784
+ 528 3889
= 3890 690
+ 599 711
+ 594 760
= 3892 3893
spec 2541 524 2542
spec 3894 3761 3895
refl 3888
law 3897
subst 3891 3887 3855 3896 3898
+ 599 690
+ 528 760
= 3900 3901
spec 2541 518 2542
spec 3902 3777 3903
subst 3886 3888 3856 3899 3904
refl 3882
law 3906
subst 3885 3881 3856 3905 3907
+ 3780 1
+ 598 760
= 3909 3910
spec 3683 531 3684
spec 3911 3778 3912
subst 3854 3882 3857 3908 3913
subst 3854 3857 3824 3880 3914
refl 3850
law 3916
subst 3853 3849 3824 3915 3917
+ 3781 1
+ 596 3909
= 3919 3920
spec 3698 3774 3699
spec 3921 3778 3922
subst 3822 3850 3825 3918 3923
subst 3822 3825 3789 3848 3924
refl 3818
law 3926
subst 3821 3817 3789 3925 3927
+ 3782 1
+ 595 3919
= 3929 3930
spec 3713 3775 3714
spec 3931 3778 3932
subst 3787 3818 3790 3928 3933
subst 3787 3790 3767 3816 3934
+ 3776 362
+ 3782 483
= 3937 3929
= 483 1
+ 5 127
+ 517 523
* 3940 3941
+ 17 318
+ 523 593
* 3943 3944
= 3945 1
+ 518 524
+ 3947 3761
+ 528 594
+ 3949 1
+ 528 711
= 3950 3951
spec 3743 524 3744
spec 3952 3761 3953
* 5 3941
* 127 3941
+ 3955 3956
* 17 3944
* 318 3944
+ 3958 3959
= 3960 1
+ 3947 3956
+ 3949 3959
= 3963 3950
+ 523 1
* 318 3965
* 318 1
+ 601 3967
= 3966 3968
* 321 8
* 321 1
+ 400 3971
= 3970 3972
all 3973
spec 74 127 349
spec 3974 517 3975
spec 3969 523 3976
refl 3962
law 3978
subst 3964 3956 3761 3977 3979
+ 1 3959
= 3960 3981
* 17 3965
+ 528 70
= 3983 3984
* 112 8
* 112 1
+ 135 3987
= 3986 3988
all 3989
spec 74 5 349
spec 3990 517 3991
spec 3985 523 3992
refl 3957
law 3994
subst 3982 3955 3947 3993 3995
subst 3961 3962 3948 3980 3996
* 3943 1
+ 70 3967
= 3998 3999
* 146 1
+ 3987 59
= 4001 4002
all 4003
spec 80 5 349
spec 4004 127 4005
spec 4000 3941 4006
subst 3946 3957 3948 3997 4007
subst 3946 3948 3778 3954 4008
* 3940 356
* 3943 482
= 4011 3998
= 482 1
+ 517 355
+ 523 481
= 4015 3965
* 322 1
* 1 322
= 4017 4018
spec 66 312 349
spec 4019 321 4020
refl 4014
law 4022
subst 4016 355 523 4021 4023
+ 1 481
= 482 4025
* 312 1
* 1 312
= 4027 4028
spec 66 315 349
spec 4029 318 4030
refl 356
law 4032
subst 4026 354 517 4031 4033
subst 4013 4014 3941 4024 4034
refl 4010
law 4036
subst 4012 356 3941 4035 4037
* 1 482
= 483 4039
+ 318 1
+ 1 318
= 4041 4042
spec 15 127 349
spec 4043 5 4044
refl 362
law 4046
subst 4040 339 3940 4045 4047
subst 3939 4010 3942 4038 4048
subst 3939 3942 3778 4009 4049
refl 3936
law 4051
subst 3938 362 3778 4050 4052
+ 1 483
= 484 4054
= 479 1
+ 17 112
+ 519 521
* 4057 4058
+ 112 127
+ 323 328
* 4060 4061
= 4062 1
+ 526 527
+ 4064 3774
+ 595 596
+ 4066 1
+ 595 732
= 4067 4068
spec 3713 527 3714
spec 4069 3774 4070
* 17 4058
* 112 4058
+ 4072 4073
* 112 4061
* 127 4061
+ 4075 4076
= 4077 1
+ 4064 4073
+ 4066 4076
= 4080 4067
+ 323 1
* 127 4082
* 127 1
+ 598 4084
= 4083 4085
* 318 8
+ 405 3967
= 4087 4088
all 4089
spec 74 112 349
spec 4090 519 4091
spec 4086 521 4092
refl 4079
law 4094
subst 4081 4073 3774 4093 4095
+ 1 4076
= 4077 4097
* 112 4082
+ 595 3987
= 4099 4100
* 127 8
+ 296 4084
= 4102 4103
all 4104
spec 74 17 349
spec 4105 519 4106
spec 4101 521 4107
refl 4074
law 4109
subst 4098 4072 4064 4108 4110
subst 4078 4079 4065 4096 4111
* 4060 1
+ 3987 4084
= 4113 4114
* 339 1
+ 4084 59
= 4116 4117
all 4118
spec 80 17 349
spec 4119 112 4120
spec 4115 4058 4121
subst 4063 4074 4065 4112 4122
subst 4063 4065 3776 4071 4123
* 4057 352
* 4060 478
= 4126 4113
= 478 1
+ 519 351
+ 323 477
= 4130 4082
spec 4029 321 4030
refl 4129
law 4133
subst 4131 351 521 4132 4134
+ 1 477
= 478 4136
spec 4019 318 4020
refl 352
law 4139
subst 4137 350 519 4138 4140
subst 4128 4129 4058 4135 4141
refl 4125
law 4143
subst 4127 352 4058 4142 4144
* 1 478
= 479 4146
+ 1 127
= 128 4148
spec 15 112 349
spec 4149 17 4150
refl 361
law 4152
subst 4147 342 4057 4151 4153
subst 4056 4125 4059 4145 4154
subst 4056 4059 3776 4124 4155
refl 363
law 4157
subst 4055 361 3776 4156 4158
subst 3773 3936 3779 4053 4159
subst 3773 3779 3767 3935 4160
refl 412
law 4162
subst 3772 363 3767 4161 4163
subst 3760 3768 0 3770 4164
refl 3756
law 4166
subst 3759 412 0 4165 4167
+ 1 507
= 508 4169
= 506 1
* 2046 51
* 2063 51
= 4173 1
* 51 51
* 2045 51
+ 4175 4176
* 2062 51
+ 4175 4178
= 4179 1
+ 51 4176
+ 51 4178
= 4182 677
= 4178 1
* 2044 51
+ 52 4185
* 5 51
* 2061 51
+ 4187 4188
= 4189 1
+ 1 4185
+ 5 4188
= 4192 8
= 4188 1
* 520 51
* 2043 51
+ 4195 4196
* 591 51
* 2060 51
+ 4198 4199
= 4200 1
+ 520 4196
+ 591 4199
= 4203 697
= 4199 1
* 522 51
* 2042 51
+ 4206 4207
* 592 51
* 2059 51
+ 4209 4210
= 4211 1
+ 522 4207
+ 592 4210
= 4214 704
= 4210 1
* 525 51
* 2041 51
+ 4217 4218
* 532 51
* 2058 51
+ 4220 4221
= 4222 1
+ 525 4218
+ 532 4221
= 4225 718
= 4221 1
* 528 51
* 2040 51
+ 4228 4229
* 597 51
* 2057 51
+ 4231 4232
= 4233 1
+ 528 4229
+ 597 4232
= 4236 739
= 4232 1
* 529 51
* 2039 51
+ 4239 4240
* 536 51
* 2056 51
+ 4242 4243
= 4244 1
+ 529 4240
+ 536 4243
= 4247 746
= 4243 1
* 2038 51
+ 4220 4250
* 600 51
* 2055 51
+ 4252 4253
= 4254 1
+ 532 4250
+ 600 4253
= 4257 767
= 4253 1
* 534 51
* 535 51
+ 4260 4261
* 602 51
* 603 51
+ 4263 4264
= 4265 1
+ 534 4261
+ 602 4264
= 4268 781
spec 53 535 349
refl 4267
law 4271
subst 4269 4261 535 4270 4272
+ 1 4264
= 4265 4274
spec 53 534 349
refl 4262
law 4277
subst 4275 4260 534 4276 4278
subst 4266 4267 2038 4273 4279
* 2055 1
* 602 1
* 603 1
+ 4282 4283
= 4281 4284
* 321 372
+ 4286 5
* 4287 1
* 4286 1
+ 4289 59
= 4288 4290
all 4291
spec 80 534 349
spec 4292 535 4293
spec 4285 51 4294
subst 4259 4262 2038 4280 4295
refl 4256
law 4297
subst 4258 4250 2038 4296 4298
+ 1 4253
= 4254 4300
spec 53 532 349
refl 4251
law 4303
subst 4301 4220 532 4302 4304
subst 4255 4256 2039 4299 4305
* 2056 1
* 600 1
+ 4308 4281
= 4307 4309
* 318 2134
+ 4311 5
* 4312 1
* 4311 1
+ 4314 59
= 4313 4315
all 4316
spec 80 532 349
spec 4317 2038 4318
spec 4310 51 4319
subst 4249 4251 2039 4306 4320
refl 4246
law 4322
subst 4248 4240 2039 4321 4323
+ 1 4243
= 4244 4325
spec 53 529 349
refl 4241
law 4328
subst 4326 4239 529 4327 4329
subst 4245 4246 2040 4324 4330
* 2057 1
* 536 1
+ 4333 4307
= 4332 4334
+ 604 5
* 4336 1
* 604 1
+ 4338 59
= 4337 4339
all 4340
spec 80 529 349
spec 4341 2039 4342
spec 4335 51 4343
subst 4238 4241 2040 4331 4344
refl 4235
law 4346
subst 4237 4229 2040 4345 4347
+ 1 4232
= 4233 4349
spec 53 528 349
refl 4230
law 4352
subst 4350 4228 528 4351 4353
subst 4234 4235 2041 4348 4354
* 2058 1
* 597 1
+ 4357 4332
= 4356 4358
* 127 2134
+ 4360 5
* 4361 1
* 4360 1
+ 4363 59
= 4362 4364
all 4365
spec 80 528 349
spec 4366 2040 4367
spec 4359 51 4368
subst 4227 4230 2041 4355 4369
refl 4224
law 4371
subst 4226 4218 2041 4370 4372
+ 1 4221
= 4222 4374
spec 53 525 349
refl 4219
law 4377
subst 4375 4217 525 4376 4378
subst 4223 4224 2042 4373 4379
* 2059 1
* 532 1
+ 4382 4356
= 4381 4383
+ 600 5
* 4385 1
+ 4308 59
= 4386 4387
all 4388
spec 80 525 349
spec 4389 2041 4390
spec 4384 51 4391
subst 4216 4219 2042 4380 4392
refl 4213
law 4394
subst 4215 4207 2042 4393 4395
+ 1 4210
= 4211 4397
spec 53 522 349
refl 4208
law 4400
subst 4398 4206 522 4399 4401
subst 4212 4213 2043 4396 4402
* 2060 1
* 592 1
+ 4405 4381
= 4404 4406
* 112 377
+ 4408 5
* 4409 1
* 4408 1
+ 4411 59
= 4410 4412
all 4413
spec 80 522 349
spec 4414 2042 4415
spec 4407 51 4416
subst 4205 4208 2043 4403 4417
refl 4202
law 4419
subst 4204 4196 2043 4418 4420
+ 1 4199
= 4200 4422
spec 53 520 349
refl 4197
law 4425
subst 4423 4195 520 4424 4426
subst 4201 4202 2044 4421 4427
* 2061 1
* 591 1
+ 4430 4404
= 4429 4431
* 112 372
+ 4433 5
* 4434 1
* 4433 1
+ 4436 59
= 4435 4437
all 4438
spec 80 520 349
spec 4439 2043 4440
spec 4432 51 4441
subst 4194 4197 2044 4428 4442
refl 4191
law 4444
subst 4193 4185 2044 4443 4445
+ 1 4188
= 4189 4447
spec 53 1 349
refl 4186
law 4450
subst 4448 52 1 4449 4451
subst 4190 4191 2045 4446 4452
* 2062 1
+ 59 4429
= 4454 4455
spec 80 1 349
spec 79 2044 4457
spec 4456 51 4458
subst 4184 4186 2045 4453 4459
refl 4181
law 4461
subst 4183 4176 2045 4460 4462
+ 1 4178
= 4179 4464
spec 56 51 349
refl 4177
law 4467
subst 4465 4175 51 4466 4468
subst 4180 4181 2046 4463 4469
* 2063 1
+ 55 4454
= 4471 4472
+ 51 5
* 4474 1
+ 55 59
= 4475 4476
all 4477
spec 80 51 349
spec 4478 2045 4479
spec 4473 51 4480
subst 4174 4177 2046 4470 4481
= 506 52
= 490 1
+ 51 2044
+ 4485 1
+ 51 2061
+ 4487 5
= 4488 1
+ 2044 1
+ 51 4490
+ 2061 5
+ 51 4492
= 4493 677
= 4492 1
+ 1 2043
+ 520 4496
+ 591 8
+ 5 697
= 4498 4499
+ 4433 8
+ 4433 1
+ 5 4502
= 4501 4503
all 4504
spec 34 520 349
spec 4505 1 4506
spec 4500 2043 4507
+ 2043 1
+ 520 4509
+ 2060 5
+ 591 4511
= 4512 697
= 4511 1
+ 1 2042
+ 522 4515
+ 592 8
+ 5 704
= 4517 4518
+ 4408 8
+ 4408 1
+ 5 4521
= 4520 4522
all 4523
spec 34 522 349
spec 4524 1 4525
spec 4519 2042 4526
+ 2042 1
+ 522 4528
+ 2059 5
+ 592 4530
= 4531 704
= 4530 1
+ 1 2041
+ 525 4534
+ 532 8
+ 5 718
= 4536 4537
+ 600 8
+ 5 767
= 4539 4540
all 4541
spec 34 525 349
spec 4542 1 4543
spec 4538 2041 4544
+ 2041 1
+ 525 4546
+ 2058 5
+ 532 4548
= 4549 718
= 4548 1
+ 1 2040
+ 528 4552
+ 4360 8
+ 4360 1
+ 5 4555
= 4554 4556
all 4557
spec 34 528 349
spec 4558 1 4559
spec 2083 2040 4560
+ 2040 1
+ 528 4562
+ 2057 5
+ 597 4564
= 4565 739
= 4564 1
+ 1 2039
+ 529 4568
+ 536 8
+ 5 746
= 4570 4571
all 2902
spec 34 529 349
spec 4573 1 4574
spec 4572 2039 4575
+ 2039 1
+ 529 4577
+ 2056 5
+ 536 4579
= 4580 746
= 4579 1
+ 1 2038
+ 532 4583
+ 4311 8
+ 4311 1
+ 5 4586
= 4585 4587
all 4588
spec 34 532 349
spec 4589 1 4590
spec 4541 2038 4591
+ 2038 1
+ 532 4593
+ 2055 5
+ 600 4595
= 4596 767
= 4595 1
+ 1 535
+ 534 4599
+ 602 8
+ 5 781
= 4601 4602
+ 4286 8
+ 4286 1
+ 5 4605
= 4604 4606
all 4607
spec 34 534 349
spec 4608 1 4609
spec 4603 535 4610
+ 535 1
+ 534 4612
+ 603 5
+ 602 4614
= 4615 781
+ 1 603
= 788 4617
spec 15 535 349
spec 4618 1 4619
refl 4613
law 4621
subst 4616 4612 4599 4620 4622
+ 2055 1
+ 602 788
= 4624 4625
+ 4287 1
= 4627 4604
all 4628
spec 23 534 349
spec 4629 535 4630
spec 4626 1 4631
subst 4598 4613 4600 4623 4632
subst 4598 4600 4583 4611 4633
refl 4594
law 4635
subst 4597 4593 4583 4634 4636
+ 2056 1
+ 600 4624
= 4638 4639
+ 4312 1
= 4641 4585
all 4642
spec 23 532 349
spec 4643 2038 4644
spec 4640 1 4645
subst 4582 4594 4584 4637 4646
subst 4582 4584 4568 4592 4647
refl 4578
law 4649
subst 4581 4577 4568 4648 4650
+ 2057 1
+ 536 4638
= 4652 4653
+ 4336 1
= 4655 2900
all 4656
spec 23 529 349
spec 4657 2039 4658
spec 4654 1 4659
subst 4567 4578 4569 4651 4660
subst 4567 4569 4552 4576 4661
refl 4563
law 4663
subst 4566 4562 4552 4662 4664
+ 2058 1
+ 597 4652
= 4666 4667
+ 4361 1
= 4669 4554
all 4670
spec 23 528 349
spec 4671 2040 4672
spec 4668 1 4673
subst 4551 4563 4553 4665 4674
subst 4551 4553 4534 4561 4675
refl 4547
law 4677
subst 4550 4546 4534 4676 4678
+ 2059 1
+ 532 4666
= 4680 4681
+ 4385 1
= 4683 4539
all 4684
spec 23 525 349
spec 4685 2041 4686
spec 4682 1 4687
subst 4533 4547 4535 4679 4688
subst 4533 4535 4515 4545 4689
refl 4529
law 4691
subst 4532 4528 4515 4690 4692
+ 2060 1
+ 592 4680
= 4694 4695
+ 4409 1
= 4697 4520
all 4698
spec 23 522 349
spec 4699 2042 4700
spec 4696 1 4701
subst 4514 4529 4516 4693 4702
subst 4514 4516 4496 4527 4703
refl 4510
law 4705
subst 4513 4509 4496 4704 4706
+ 2061 1
+ 591 4694
= 4708 4709
+ 4434 1
= 4711 4501
all 4712
spec 23 520 349
spec 4713 2043 4714
spec 4710 1 4715
subst 4495 4510 4497 4707 4716
subst 4495 4497 2045 4508 4717
refl 4491
law 4719
subst 4494 4490 2045 4718 4720
+ 4487 1
+ 51 4708
= 4722 4723
+ 4474 1
+ 51 8
= 4725 4726
all 4727
spec 23 51 349
spec 4728 2044 4729
spec 4724 1 4730
subst 4489 4491 2046 4721 4731
= 490 13
= 489 1
+ 2044 51
+ 2061 51
= 4736 1
+ 51 2043
+ 520 4738
+ 591 677
+ 51 697
= 4740 4741
spec 4505 51 4506
spec 4742 2043 4743
+ 2043 51
+ 520 4745
+ 2060 51
+ 591 4747
= 4748 697
= 4747 1
+ 51 2042
+ 522 4751
+ 592 677
+ 51 704
= 4753 4754
spec 4524 51 4525
spec 4755 2042 4756
+ 2042 51
+ 522 4758
+ 2059 51
+ 592 4760
= 4761 704
= 4760 1
+ 51 2041
+ 525 4764
+ 532 677
+ 51 718
= 4766 4767
spec 4542 51 4543
spec 4768 2041 4769
+ 2041 51
+ 525 4771
+ 2058 51
+ 532 4773
= 4774 718
= 4773 1
+ 51 2040
+ 528 4777
+ 597 677
+ 51 739
= 4779 4780
spec 4558 51 4559
spec 4781 2040 4782
+ 2040 51
+ 528 4784
+ 2057 51
+ 597 4786
= 4787 739
= 4786 1
+ 51 2039
+ 529 4790
+ 536 677
+ 51 746
= 4792 4793
spec 4573 51 4574
spec 4794 2039 4795
+ 2039 51
+ 529 4797
+ 2056 51
+ 536 4799
= 4800 746
= 4799 1
+ 51 2038
+ 532 4803
+ 600 677
+ 51 767
= 4805 4806
spec 4589 51 4590
spec 4807 2038 4808
+ 2038 51
+ 532 4810
+ 2055 51
+ 600 4812
= 4813 767
= 4812 1
+ 51 535
+ 534 4816
+ 602 677
+ 51 781
= 4818 4819
spec 4608 51 4609
spec 4820 535 4821
+ 535 51
+ 534 4823
+ 603 51
+ 602 4825
= 4826 781
spec 4618 51 4619
refl 4824
law 4829
subst 4827 4823 4816 4828 4830
spec 4626 51 4631
subst 4815 4824 4817 4831 4832
subst 4815 4817 4803 4822 4833
refl 4811
law 4835
subst 4814 4810 4803 4834 4836
spec 4640 51 4645
subst 4802 4811 4804 4837 4838
subst 4802 4804 4790 4809 4839
refl 4798
law 4841
subst 4801 4797 4790 4840 4842
spec 4654 51 4659
subst 4789 4798 4791 4843 4844
subst 4789 4791 4777 4796 4845
refl 4785
law 4847
subst 4788 4784 4777 4846 4848
spec 4668 51 4673
subst 4776 4785 4778 4849 4850
subst 4776 4778 4764 4783 4851
refl 4772
law 4853
subst 4775 4771 4764 4852 4854
spec 4682 51 4687
subst 4763 4772 4765 4855 4856
subst 4763 4765 4751 4770 4857
refl 4759
law 4859
subst 4762 4758 4751 4858 4860
spec 4696 51 4701
subst 4750 4759 4752 4861 4862
subst 4750 4752 4738 4757 4863
refl 4746
law 4865
subst 4749 4745 4738 4864 4866
spec 4710 51 4715
subst 4737 4746 4739 4867 4868
subst 4737 4739 4485 4744 4869
s 2044
= 1 4736
+ 2044 0
s 4873
+ 2061 0
s 4875
= 4876 181
add0 2044
law 4878
refl 4874
law 4880
subst 4877 4873 2044 4879 4881
addS 2044 0
law 4883
subst 4737 4874 4871 4882 4884
refl 4735
law 4886
subst 4872 4735 4871 4885 4887
= 489 181
= 488 1
+ 522 2038
+ 520 4891
+ 529 532
+ 528 4893
+ 525 4894
+ 4892 4895
+ 592 2055
+ 591 4897
+ 536 600
+ 597 4899
+ 532 4900
+ 4898 4901
= 4902 1
+ 4891 4895
+ 520 4904
+ 4897 4901
+ 591 4906
= 4907 697
= 4906 1
+ 2038 4895
+ 522 4910
+ 2055 4901
+ 592 4912
= 4913 704
= 4912 1
+ 532 535
+ 529 4916
+ 528 4917
+ 525 4918
+ 534 4919
+ 600 603
+ 536 4921
+ 597 4922
+ 532 4923
+ 602 4924
= 4925 1
+ 534 4918
+ 525 4927
+ 602 4923
+ 532 4929
= 4930 718
= 4929 1
+ 534 4917
+ 528 4933
+ 602 4922
+ 597 4935
= 4936 739
= 4935 1
+ 534 4916
+ 529 4939
+ 602 4921
+ 536 4941
= 4942 746
+ 602 767
+ 600 781
= 4944 4945
spec 4608 532 4609
spec 4946 535 4947
refl 4940
law 4949
subst 4943 4939 2039 4948 4950
+ 602 746
+ 536 781
= 4952 4953
spec 4608 529 4609
spec 4954 4916 4955
subst 4938 4940 2040 4951 4956
refl 4934
law 4958
subst 4937 4933 2040 4957 4959
+ 602 739
+ 597 781
= 4961 4962
spec 4608 528 4609
spec 4963 4917 4964
subst 4932 4934 2041 4960 4965
refl 4928
law 4967
subst 4931 4927 2041 4966 4968
+ 602 718
+ 532 781
= 4970 4971
spec 4608 525 4609
spec 4972 4918 4973
subst 4926 4928 2042 4969 4974
+ 535 4895
+ 534 4976
+ 603 4901
+ 602 4978
= 4979 781
= 4978 1
+ 535 4894
+ 525 4982
+ 603 4900
+ 532 4984
= 4985 718
= 4984 1
+ 535 4893
+ 528 4988
+ 603 4899
+ 597 4990
= 4991 739
= 4990 1
+ 535 532
+ 529 4994
+ 603 600
+ 536 4996
= 4997 746
spec 4618 532 4619
refl 4995
law 5000
subst 4998 4994 4916 4999 5001
+ 603 746
+ 536 788
= 5003 5004
* 321 377
+ 5006 8
+ 5006 1
+ 5 5008
= 5007 5009
all 5010
spec 34 535 349
spec 5011 529 5012
spec 5005 532 5013
subst 4993 4995 4917 5002 5014
refl 4989
law 5016
subst 4992 4988 4917 5015 5017
+ 603 739
+ 597 788
= 5019 5020
spec 5011 528 5012
spec 5021 4893 5022
subst 4987 4989 4918 5018 5023
refl 4983
law 5025
subst 4986 4982 4918 5024 5026
+ 603 718
+ 532 788
= 5028 5029
spec 5011 525 5012
spec 5030 4894 5031
subst 4981 4983 4919 5027 5032
refl 4977
law 5034
subst 4980 4976 4919 5033 5035
spec 4626 4895 4631
subst 4915 4977 4920 5036 5037
subst 4915 4920 2042 4975 5038
refl 4911
law 5040
subst 4914 4910 2042 5039 5041
+ 4897 1
+ 592 4624
= 5043 5044
spec 4699 2038 4700
spec 5045 4895 5046
subst 4909 4911 2043 5042 5047
refl 4905
law 5049
subst 4908 4904 2043 5048 5050
+ 4898 1
+ 591 5043
= 5052 5053
spec 4713 4891 4714
spec 5054 4895 5055
subst 4903 4905 2044 5051 5056
+ 4892 357
+ 4898 487
= 5059 5052
= 487 1
* 4057 3941
* 4060 3944
= 5063 1
+ 525 528
+ 5065 4893
+ 532 597
+ 5067 1
+ 532 739
= 5068 5069
spec 4685 528 4686
spec 5070 4893 5071
* 17 3941
* 112 3941
+ 5073 5074
* 112 3944
* 127 3944
+ 5076 5077
= 5078 1
+ 5065 5074
+ 5067 5077
= 5081 5068
* 127 3965
+ 536 4084
= 5083 5084
spec 4090 517 4091
spec 5085 523 5086
refl 5080
law 5088
subst 5082 5074 4893 5087 5089
+ 1 5077
= 5078 5091
* 112 3965
+ 532 3987
= 5093 5094
spec 4105 517 4106
spec 5095 523 5096
refl 5075
law 5098
subst 5092 5073 5065 5097 5099
subst 5079 5080 5066 5090 5100
spec 4115 3941 4121
subst 5064 5075 5066 5101 5102
subst 5064 5066 4895 5072 5103
* 4057 356
* 4060 482
= 5106 4113
refl 5105
law 5108
subst 5107 356 3941 4035 5109
= 487 4039
refl 357
law 5112
subst 5111 342 4057 4151 5113
subst 5061 5105 5062 5110 5114
subst 5061 5062 4895 5104 5115
refl 5058
law 5117
subst 5060 357 4895 5116 5118
+ 1 487
= 488 5120
= 486 1
* 3940 4058
* 3943 4061
= 5124 1
+ 520 522
+ 5126 2038
+ 591 592
+ 5128 1
+ 591 704
= 5129 5130
spec 4713 522 4714
spec 5131 2038 5132
* 5 4058
* 127 4058
+ 5134 5135
* 17 4061
* 318 4061
+ 5137 5138
= 5139 1
+ 5126 5135
+ 5128 5138
= 5142 5129
* 318 4082
+ 602 3967
= 5144 5145
spec 3974 519 3975
spec 5146 521 5147
refl 5141
law 5149
subst 5143 5135 2038 5148 5150
+ 1 5138
= 5139 5152
* 17 4082
+ 591 70
= 5154 5155
spec 3990 519 3991
spec 5156 521 5157
refl 5136
law 5159
subst 5153 5134 5126 5158 5160
subst 5140 5141 5127 5151 5161
spec 4000 4058 4006
subst 5125 5136 5127 5162 5163
subst 5125 5127 4892 5133 5164
* 3940 352
* 3943 478
= 5167 3998
refl 5166
law 5169
subst 5168 352 4058 4142 5170
= 486 4146
refl 353
law 5173
subst 5172 339 3940 4045 5174
subst 5122 5166 5123 5171 5175
subst 5122 5123 4892 5165 5176
refl 358
law 5178
subst 5121 353 4892 5177 5179
subst 4890 5058 4896 5119 5180
subst 4890 4896 2044 5057 5181
refl 359
law 5183
subst 4889 358 2044 5182 5184
subst 4734 4871 4735 4888 5185
subst 4734 4735 4485 4870 5186
refl 360
law 5188
subst 4733 359 4485 5187 5189
subst 4484 4486 2046 4732 5190
refl 411
law 5192
subst 4483 360 2046 5191 5193
subst 4171 4172 2046 4482 5194
refl 413
law 5196
subst 4170 411 2046 5195 5197
subst 3752 3756 3753 4168 5198
subst 3752 3753 2046 3755 5199
refl 3749
law 5201
subst 3751 413 2046 5200 5202
+ 1 508
= 509 5204
= 505 1
+ 536 324
+ 533 5207
+ 531 5208
+ 530 5209
+ 527 567
+ 526 5211
+ 524 5212
+ 518 5213
+ 5210 5214
+ 604 373
+ 601 5216
+ 599 5217
+ 598 5218
+ 596 605
+ 595 5220
+ 594 5221
+ 528 5222
+ 5219 5223
= 5224 1
+ 527 2032
+ 526 5226
+ 524 5227
+ 518 5228
+ 530 5229
+ 596 2049
+ 595 5231
+ 594 5232
+ 528 5233
+ 598 5234
= 5235 1
+ 530 5228
+ 518 5237
+ 598 5233
+ 528 5239
= 5240 690
= 5239 1
+ 530 5227
+ 524 5243
+ 598 5232
+ 594 5245
= 5246 711
= 5245 1
+ 530 5226
+ 526 5249
+ 598 5231
+ 595 5251
= 5252 725
+ 598 732
+ 596 753
= 5254 5255
spec 2417 527 2418
spec 5256 2032 5257
refl 5250
law 5259
subst 5253 5249 2034 5258 5260
+ 598 725
+ 595 753
= 5262 5263
spec 2417 526 2418
spec 5264 5226 5265
subst 5248 5250 2035 5261 5266
refl 5244
law 5268
subst 5247 5243 2035 5267 5269
spec 3869 5227 3870
subst 5242 5244 2036 5270 5271
refl 5238
law 5273
subst 5241 5237 2036 5272 5274
spec 3877 5228 3878
subst 5236 5238 2037 5275 5276
+ 5209 5214
+ 530 5278
+ 5218 5223
+ 598 5280
= 5281 753
= 5280 1
+ 527 2031
+ 526 5284
+ 524 5285
+ 518 5286
+ 531 5287
+ 596 2048
+ 595 5289
+ 594 5290
+ 528 5291
+ 599 5292
= 5293 1
+ 531 5286
+ 518 5295
+ 599 5291
+ 528 5297
= 5298 690
= 5297 1
+ 531 5285
+ 524 5301
+ 599 5290
+ 594 5303
= 5304 711
= 5303 1
+ 531 5284
+ 526 5307
+ 599 5289
+ 595 5309
= 5310 725
+ 599 732
+ 596 760
= 5312 5313
spec 2541 527 2542
spec 5314 2031 5315
refl 5308
law 5317
subst 5311 5307 5226 5316 5318
+ 599 725
+ 595 760
= 5320 5321
spec 2541 526 2542
spec 5322 5284 5323
subst 5306 5308 5227 5319 5324
refl 5302
law 5326
subst 5305 5301 5227 5325 5327
spec 3894 5285 3895
subst 5300 5302 5228 5328 5329
refl 5296
law 5331
subst 5299 5295 5228 5330 5332
spec 3902 5286 3903
subst 5294 5296 5229 5333 5334
+ 5208 5214
+ 531 5336
+ 5217 5223
+ 599 5338
= 5339 760
= 5338 1
+ 527 570
+ 526 5342
+ 524 5343
+ 518 5344
+ 533 5345
+ 596 608
+ 595 5347
+ 594 5348
+ 528 5349
+ 601 5350
= 5351 1
+ 533 5344
+ 518 5353
+ 601 5349
+ 528 5355
= 5356 690
= 5355 1
+ 533 5343
+ 524 5359
+ 601 5348
+ 594 5361
= 5362 711
= 5361 1
+ 533 5342
+ 526 5365
+ 601 5347
+ 595 5367
= 5368 725
+ 601 732
+ 596 774
= 5370 5371
spec 2673 527 2674
spec 5372 570 5373
refl 5366
law 5375
subst 5369 5365 5284 5374 5376
+ 601 725
+ 595 774
= 5378 5379
spec 2673 526 2674
spec 5380 5342 5381
subst 5364 5366 5285 5377 5382
refl 5360
law 5384
subst 5363 5359 5285 5383 5385
+ 601 711
+ 594 774
= 5387 5388
spec 2673 524 2674
spec 5389 5343 5390
subst 5358 5360 5286 5386 5391
refl 5354
law 5393
subst 5357 5353 5286 5392 5394
+ 601 690
+ 528 774
= 5396 5397
spec 2673 518 2674
spec 5398 5344 5399
subst 5352 5354 5287 5395 5400
+ 5207 5214
+ 533 5402
+ 5216 5223
+ 601 5404
= 5405 774
= 5404 1
+ 527 569
+ 526 5408
+ 524 5409
+ 518 5410
+ 536 5411
+ 596 607
+ 595 5413
+ 594 5414
+ 528 5415
+ 604 5416
= 5417 1
+ 536 5410
+ 518 5419
+ 604 5415
+ 528 5421
= 5422 690
= 5421 1
+ 536 5409
+ 524 5425
+ 604 5414
+ 594 5427
= 5428 711
= 5427 1
+ 536 5408
+ 526 5431
+ 604 5413
+ 595 5433
= 5434 725
+ 604 732
+ 596 790
= 5436 5437
spec 2830 527 2831
spec 5438 569 5439
refl 5432
law 5441
subst 5435 5431 5342 5440 5442
+ 604 725
+ 595 790
= 5444 5445
spec 2830 526 2831
spec 5446 5408 5447
subst 5430 5432 5343 5443 5448
refl 5426
law 5450
subst 5429 5425 5343 5449 5451
+ 604 711
+ 594 790
= 5453 5454
spec 2830 524 2831
spec 5455 5409 5456
subst 5424 5426 5344 5452 5457
refl 5420
law 5459
subst 5423 5419 5344 5458 5460
+ 604 690
+ 528 790
= 5462 5463
spec 2830 518 2831
spec 5464 5410 5465
subst 5418 5420 5345 5461 5466
+ 324 5214
+ 536 5468
+ 373 5223
+ 604 5470
= 5471 790
= 5470 1
+ 527 568
+ 526 5474
+ 524 5475
+ 518 5476
+ 320 5477
+ 596 606
+ 595 5479
+ 594 5480
+ 528 5481
+ 371 5482
= 5483 1
+ 320 5476
+ 518 5485
+ 371 5481
+ 528 5487
= 5488 690
= 5487 1
+ 320 5475
+ 524 5491
+ 371 5480
+ 594 5493
= 5494 711
= 5493 1
+ 320 5474
+ 526 5497
+ 371 5479
+ 595 5499
= 5500 725
+ 371 732
+ 596 1117
= 5502 5503
spec 3004 527 3005
spec 5504 568 5505
refl 5498
law 5507
subst 5501 5497 5408 5506 5508
+ 371 725
+ 595 1117
= 5510 5511
spec 3004 526 3005
spec 5512 5474 5513
subst 5496 5498 5409 5509 5514
refl 5492
law 5516
subst 5495 5491 5409 5515 5517
+ 371 711
+ 594 1117
= 5519 5520
spec 3004 524 3005
spec 5521 5475 5522
subst 5490 5492 5410 5518 5523
refl 5486
law 5525
subst 5489 5485 5410 5524 5526
+ 371 690
+ 528 1117
= 5528 5529
spec 3004 518 3005
spec 5530 5476 5531
subst 5484 5486 5411 5527 5532
+ 323 5214
+ 320 5534
+ 372 5223
+ 371 5536
= 5537 1117
= 5536 1
+ 323 5213
+ 518 5540
+ 372 5222
+ 528 5542
= 5543 690
= 5542 1
+ 323 5212
+ 524 5546
+ 372 5221
+ 594 5548
= 5549 711
= 5548 1
+ 323 5211
+ 526 5552
+ 372 5220
+ 595 5554
= 5555 725
+ 372 732
+ 596 1119
= 5557 5558
spec 3178 527 3179
spec 5559 567 5560
refl 5553
law 5562
subst 5556 5552 5474 5561 5563
+ 372 725
+ 595 1119
= 5565 5566
spec 3178 526 3179
spec 5567 5211 5568
subst 5551 5553 5475 5564 5569
refl 5547
law 5571
subst 5550 5546 5475 5570 5572
+ 372 711
+ 594 1119
= 5574 5575
spec 3178 524 3179
spec 5576 5212 5577
subst 5545 5547 5476 5573 5578
refl 5541
law 5580
subst 5544 5540 5476 5579 5581
+ 372 690
+ 528 1119
= 5583 5584
spec 3178 518 3179
spec 5585 5213 5586
subst 5539 5541 5477 5582 5587
refl 5535
law 5589
subst 5538 5534 5477 5588 5590
+ 373 1
+ 371 1119
= 5592 5593
spec 3623 323 3624
spec 5594 5214 5595
subst 5473 5535 5478 5591 5596
subst 5473 5478 5411 5533 5597
refl 5469
law 5599
subst 5472 5468 5411 5598 5600
+ 5216 1
+ 604 5592
= 5602 5603
spec 3638 324 3639
spec 5604 5214 5605
subst 5407 5469 5412 5601 5606
subst 5407 5412 5345 5467 5607
refl 5403
law 5609
subst 5406 5402 5345 5608 5610
+ 5217 1
+ 601 5602
= 5612 5613
spec 3653 5207 3654
spec 5614 5214 5615
subst 5341 5403 5346 5611 5616
subst 5341 5346 5287 5401 5617
refl 5337
law 5619
subst 5340 5336 5287 5618 5620
+ 5218 1
+ 599 5612
= 5622 5623
spec 3668 5208 3669
spec 5624 5214 5625
subst 5283 5337 5288 5621 5626
subst 5283 5288 5229 5335 5627
refl 5279
law 5629
subst 5282 5278 5229 5628 5630
+ 5219 1
+ 598 5622
= 5632 5633
spec 3683 5209 3684
spec 5634 5214 5635
subst 5225 5279 5230 5631 5636
subst 5225 5230 2037 5277 5637
+ 5210 409
+ 5219 504
= 5640 5632
= 504 1
+ 526 313
+ 524 5643
+ 527 316
+ 518 5645
+ 5644 5646
+ 595 368
+ 594 5648
+ 596 313
+ 528 5650
+ 5649 5651
= 5652 1
+ 518 5212
+ 524 5654
+ 594 690
= 5656 3951
spec 2140 518 2141
spec 5657 5212 5658
+ 5643 5646
+ 524 5660
+ 5648 5651
+ 594 5662
= 5663 711
= 5662 1
+ 518 5211
+ 526 5666
spec 3813 5211 3814
+ 313 5646
+ 526 5669
+ 368 5651
+ 595 5671
= 5672 725
= 5671 1
+ 313 5645
+ 518 5675
+ 368 5650
+ 528 5677
= 5678 690
= 5677 1
+ 527 317
+ 596 369
= 5682 732
spec 3497 316 3498
refl 5681
law 5685
subst 5683 317 567 5684 5686
+ 368 732
+ 596 3349
= 5688 5689
spec 3510 527 3511
spec 5690 316 5691
subst 5680 5681 5211 5687 5692
refl 5676
law 5694
subst 5679 5675 5211 5693 5695
+ 368 690
+ 528 3349
= 5697 5698
spec 3510 518 3511
spec 5699 5645 5700
subst 5674 5676 5666 5696 5701
refl 5670
law 5703
subst 5673 5669 5666 5702 5704
+ 5648 1
+ 595 3349
= 5706 5707
spec 3713 313 3714
spec 5708 5646 5709
subst 5665 5670 5667 5705 5710
subst 5665 5667 5654 5668 5711
refl 5661
law 5713
subst 5664 5660 5654 5712 5714
+ 5649 1
+ 594 5706
= 5716 5717
spec 3728 5643 3729
spec 5718 5646 5719
subst 5653 5661 5655 5715 5720
subst 5653 5655 5214 5659 5721
+ 5644 408
+ 5649 503
= 5724 5716
= 503 1
* 5 318
* 17 321
+ 5728 314
+ 5727 5729
* 5730 315
* 112 314
+ 5732 311
+ 5728 5733
* 5734 312
= 5735 1
* 5727 315
* 5729 315
+ 5737 5738
* 5728 312
* 5733 312
+ 5740 5741
= 5742 1
+ 518 5738
+ 528 5741
= 5745 690
= 5741 1
* 5728 315
+ 5748 316
* 5732 312
+ 5750 313
+ 1 313
= 5751 5752
* 5732 1
* 314 1
* 112 5755
= 5754 5756
* 296 1
* 127 59
= 5758 5759
all 5760
spec 86 17 349
spec 5761 321 5762
spec 5757 315 5763
refl 5749
law 5765
subst 5753 5748 527 5764 5766
* 5733 1
* 311 1
+ 5754 5769
= 5768 5770
* 127 311
+ 5772 5
* 5773 1
* 5772 1
+ 5775 59
= 5774 5776
all 5777
spec 80 5728 349
spec 5778 314 5779
spec 5771 315 5780
subst 5747 5749 5645 5767 5781
refl 5744
law 5783
subst 5746 5738 5645 5782 5784
+ 1 5741
= 5742 5786
* 5728 1
* 17 3971
= 5788 5789
* 135 1
* 112 59
= 5791 5792
all 5793
spec 86 5 349
spec 5794 318 5795
spec 5790 315 5796
refl 5739
law 5798
subst 5787 5737 518 5797 5799
subst 5743 5744 5646 5785 5800
* 5734 1
+ 5788 5768
= 5802 5803
+ 5732 5
* 5805 1
+ 5754 59
= 5806 5807
all 5808
spec 80 5727 349
spec 5809 5729 5810
spec 5804 315 5811
subst 5736 5739 5646 5801 5812
= 503 4028
= 466 1
+ 5727 5728
+ 314 5816
+ 5728 5732
+ 311 5818
= 5819 1
+ 314 5728
+ 5727 5821
+ 311 5732
+ 5728 5823
+ 5728 1
= 5824 5825
+ 311 1
+ 1 311
= 5827 5828
spec 15 314 349
spec 5829 5728 5830
refl 5822
law 5832
subst 5826 5821 5729 5831 5833
+ 311 5825
+ 5728 5827
= 5835 5836
+ 315 8
+ 315 1
+ 5 5839
= 5838 5840
all 5841
spec 34 314 349
spec 5842 5727 5843
spec 5837 5728 5844
subst 5820 5822 5730 5834 5845
= 466 5827
= 465 1
+ 5728 5727
+ 5732 1
+ 1 5732
= 5850 5851
spec 15 5728 349
spec 5852 5727 5853
+ 5728 405
+ 5732 404
= 5856 5850
* 1 321
= 3971 5858
spec 66 318 349
spec 5859 5 5860
refl 5855
law 5862
subst 5857 405 5727 5861 5863
+ 1 404
= 465 5865
* 1 314
= 5755 5867
spec 66 321 349
spec 5868 17 5869
refl 406
law 5871
subst 5866 404 5728 5870 5872
subst 5848 5855 5849 5864 5873
subst 5848 5849 5816 5854 5874
refl 407
law 5876
subst 5847 406 5816 5875 5877
subst 5815 5817 5730 5846 5878
refl 408
law 5880
subst 5814 407 5730 5879 5881
subst 5726 5731 5646 5813 5882
refl 5723
law 5884
subst 5725 408 5646 5883 5885
+ 1 503
= 504 5887
= 502 1
* 5 321
* 17 318
+ 5891 311
+ 5890 5892
* 5893 312
* 17 314
* 112 321
+ 5896 315
+ 5895 5897
* 5898 322
= 5899 1
* 5890 312
* 5892 312
+ 5901 5902
* 5895 322
* 5897 322
+ 5904 5905
= 5906 1
+ 524 5902
+ 594 5905
= 5909 711
= 5905 1
* 5891 312
+ 5912 313
* 5896 322
+ 5914 368
= 5915 3496
* 5896 1
* 112 3971
= 5917 5918
spec 5761 318 5762
spec 5919 312 5920
refl 5913
law 5922
subst 5916 5912 526 5921 5923
* 5897 1
* 315 1
+ 5917 5926
= 5925 5927
* 127 314
+ 5929 5
* 5930 1
* 5929 1
+ 5932 59
= 5931 5933
all 5934
spec 80 5891 349
spec 5935 311 5936
spec 5928 312 5937
subst 5911 5913 5643 5924 5938
refl 5908
law 5940
subst 5910 5902 5643 5939 5941
+ 1 5905
= 5906 5943
* 5895 1
* 17 5755
= 5945 5946
spec 5794 321 5795
spec 5947 312 5948
refl 5903
law 5950
subst 5944 5901 524 5949 5951
subst 5907 5908 5644 5942 5952
* 5898 1
+ 5945 5925
= 5954 5955
* 112 311
+ 5957 5
* 5958 1
* 5957 1
+ 5960 59
= 5959 5961
all 5962
spec 80 5890 349
spec 5963 5892 5964
spec 5956 312 5965
subst 5900 5903 5644 5953 5966
= 502 4018
= 471 1
+ 5890 5891
+ 311 5970
+ 5895 5896
+ 315 5972
= 5973 1
+ 311 5891
+ 5890 5975
+ 315 5896
+ 5895 5977
+ 5895 1
= 5978 5979
+ 1 315
= 5839 5981
spec 15 311 349
spec 5982 5891 5983
refl 5976
law 5985
subst 5980 5975 5892 5984 5986
+ 315 5979
+ 5895 5839
= 5988 5989
+ 312 8
+ 312 1
+ 5 5992
= 5991 5993
all 5994
spec 34 311 349
spec 5995 5890 5996
spec 5990 5891 5997
subst 5974 5976 5893 5987 5998
= 471 5839
= 470 1
+ 5891 5890
+ 5896 1
+ 1 5896
= 6003 6004
spec 15 5891 349
spec 6005 5890 6006
+ 5891 400
+ 5896 469
= 6009 6003
spec 5868 5 5869
refl 6008
law 6012
subst 6010 400 5890 6011 6013
+ 1 469
= 470 6015
spec 5859 17 5860
refl 401
law 6018
subst 6016 399 5891 6017 6019
subst 6001 6008 6002 6014 6020
subst 6001 6002 5970 6007 6021
refl 402
law 6023
subst 6000 401 5970 6022 6024
subst 5969 5971 5893 5999 6025
refl 403
law 6027
subst 5968 402 5893 6026 6028
subst 5889 5894 5644 5967 6029
refl 409
law 6031
subst 5888 403 5644 6030 6032
subst 5642 5723 5647 5886 6033
subst 5642 5647 5214 5722 6034
refl 5639
law 6036
subst 5641 409 5214 6035 6037
+ 1 504
= 505 6039
= 501 1
+ 533 320
+ 530 6042
+ 536 323
+ 531 6044
+ 6043 6045
+ 601 371
+ 598 6047
+ 604 372
+ 599 6049
+ 6048 6050
= 6051 1
+ 6042 6045
+ 530 6053
+ 6047 6050
+ 598 6055
= 6056 753
= 6055 1
+ 531 5207
+ 533 6059
+ 601 760
+ 599 774
= 6061 6062
spec 2673 531 2674
spec 6063 5207 6064
+ 320 6045
+ 533 6066
+ 371 6050
+ 601 6068
= 6069 774
= 6068 1
+ 320 6044
+ 531 6072
+ 371 6049
+ 599 6074
= 6075 760
+ 371 790
+ 604 1117
= 6077 6078
spec 3004 536 3005
spec 6079 323 6080
refl 6073
law 6082
subst 6076 6072 5207 6081 6083
+ 371 760
+ 599 1117
= 6085 6086
spec 3004 531 3005
spec 6087 6044 6088
subst 6071 6073 6059 6084 6089
refl 6067
law 6091
subst 6070 6066 6059 6090 6092
+ 6047 1
+ 601 1117
= 6094 6095
spec 3653 320 3654
spec 6096 6045 6097
subst 6058 6067 6060 6093 6098
subst 6058 6060 5209 6065 6099
refl 6054
law 6101
subst 6057 6053 5209 6100 6102
+ 6048 1
+ 598 6094
= 6104 6105
spec 3683 6042 3684
spec 6106 6045 6107
subst 6052 6054 5210 6103 6108
+ 6043 397
+ 6048 500
= 6111 6104
= 500 1
* 112 315
* 127 312
+ 6115 322
+ 6114 6116
* 6117 321
+ 332 319
+ 6115 6119
* 6120 314
= 6121 1
* 6114 321
* 6116 321
+ 6123 6124
* 6115 314
* 6119 314
+ 6126 6127
= 6128 1
+ 531 6124
+ 599 6127
= 6131 760
= 6127 1
* 6115 321
+ 6134 476
* 332 314
* 319 314
+ 6136 6137
= 6138 1
+ 536 476
+ 604 6137
= 6141 790
* 319 1
* 1 319
= 6143 6144
spec 66 322 349
spec 6145 321 6146
refl 6140
law 6148
subst 6142 476 323 6147 6149
+ 1 6137
= 6138 6151
= 6136 1
* 127 355
* 318 481
= 6155 3967
refl 6154
law 6157
subst 6156 355 523 4021 6158
* 332 1
* 318 4017
= 6160 6161
* 400 1
* 321 59
= 6163 6164
all 6165
spec 86 127 349
spec 6166 312 6167
spec 6162 321 6168
subst 6153 6154 536 6159 6169
refl 6135
law 6171
subst 6152 6134 536 6170 6172
subst 6139 6140 6044 6150 6173
* 6119 1
+ 6160 6143
= 6175 6176
+ 331 5
* 6178 1
* 331 1
+ 6180 59
= 6179 6181
all 6182
spec 80 6115 349
spec 6183 322 6184
spec 6177 321 6185
subst 6133 6135 6044 6174 6186
refl 6130
law 6188
subst 6132 6124 6044 6187 6189
+ 1 6127
= 6128 6191
= 6126 1
* 112 351
* 127 477
= 6195 4084
refl 6194
law 6197
subst 6196 351 521 4132 6198
* 6115 1
* 127 4027
= 6200 6201
* 405 1
* 318 59
= 6203 6204
all 6205
spec 86 112 349
spec 6206 315 6207
spec 6202 321 6208
subst 6193 6194 531 6199 6209
refl 6125
law 6211
subst 6192 6123 531 6210 6212
subst 6129 6130 6045 6190 6213
* 6120 1
+ 6200 6175
= 6215 6216
+ 332 5
* 6218 1
+ 6160 59
= 6219 6220
all 6221
spec 80 6114 349
spec 6222 6116 6223
spec 6217 321 6224
subst 6122 6125 6045 6214 6225
= 500 5867
= 457 1
+ 6114 6115
+ 322 6229
+ 6115 332
+ 319 6231
= 6232 1
+ 322 6115
+ 6114 6234
+ 319 332
+ 6115 6236
+ 6115 1
= 6237 6238
+ 319 1
+ 1 319
= 6240 6241
spec 15 322 349
spec 6242 6115 6243
refl 6235
law 6245
subst 6239 6234 6116 6244 6246
+ 319 6238
+ 6115 6240
= 6248 6249
+ 370 8
+ 370 1
+ 5 6252
= 6251 6253
all 6254
spec 34 322 349
spec 6255 6114 6256
spec 6250 6115 6257
subst 6233 6235 6117 6247 6258
= 457 6240
= 456 1
+ 6115 6114
+ 332 1
+ 1 332
= 6263 6264
spec 15 6115 349
spec 6265 6114 6266
+ 6115 394
+ 332 393
= 6269 6263
spec 4029 112 4030
refl 6268
law 6272
subst 6270 394 6114 6271 6273
+ 1 393
= 456 6275
spec 4019 127 4020
refl 395
law 6278
subst 6276 393 6115 6277 6279
subst 6261 6268 6262 6274 6280
subst 6261 6262 6229 6267 6281
refl 396
law 6283
subst 6260 395 6229 6282 6284
subst 6228 6230 6117 6259 6285
refl 397
law 6287
subst 6227 396 6117 6286 6288
subst 6113 6118 6045 6226 6289
refl 6110
law 6291
subst 6112 397 6045 6290 6292
+ 1 500
= 501 6294
= 499 1
* 112 312
* 127 315
+ 6298 319
+ 6297 6299
* 6300 318
* 127 322
+ 519 370
+ 6302 6303
* 6304 321
= 6305 1
* 6297 318
* 6299 318
+ 6307 6308
* 6302 321
* 6303 321
+ 6310 6311
= 6312 1
+ 530 6308
+ 598 6311
= 6315 753
= 6311 1
* 6298 318
* 319 318
+ 6318 6319
* 519 321
* 370 321
+ 6321 6322
= 6323 1
+ 533 6319
+ 601 6322
= 6326 774
* 370 1
* 1 370
= 6328 6329
spec 66 319 349
spec 6330 318 6331
refl 6325
law 6333
subst 6327 6319 320 6332 6334
+ 1 6322
= 6323 6336
= 6321 1
* 127 354
* 318 355
= 6340 3967
refl 6339
law 6342
subst 6341 354 517 4031 6343
* 519 1
* 318 4027
= 6345 6346
spec 6166 315 6167
spec 6347 318 6348
subst 6338 6339 533 6344 6349
refl 6320
law 6351
subst 6337 6318 533 6350 6352
subst 6324 6325 6042 6335 6353
* 6303 1
+ 6345 6328
= 6355 6356
+ 323 5
* 6358 1
* 323 1
+ 6360 59
= 6359 6361
all 6362
spec 80 6298 349
spec 6363 319 6364
spec 6357 318 6365
subst 6317 6320 6042 6354 6366
refl 6314
law 6368
subst 6316 6308 6042 6367 6369
+ 1 6311
= 6312 6371
= 6310 1
* 112 350
* 127 476
= 6375 4084
refl 6374
law 6377
subst 6376 350 519 4138 6378
* 6302 1
* 127 4017
= 6380 6381
spec 6206 312 6207
spec 6382 318 6383
subst 6373 6374 530 6379 6384
refl 6309
law 6386
subst 6372 6307 530 6385 6387
subst 6313 6314 6043 6370 6388
* 6304 1
+ 6380 6355
= 6390 6391
+ 320 5
* 6393 1
* 320 1
+ 6395 59
= 6394 6396
all 6397
spec 80 6297 349
spec 6398 6299 6399
spec 6392 318 6400
subst 6306 6309 6043 6389 6401
= 499 5858
= 461 1
+ 6297 6298
+ 319 6405
+ 6302 519
+ 370 6407
= 6408 1
+ 319 6298
+ 6297 6410
+ 370 519
+ 6302 6412
+ 6302 1
= 6413 6414
+ 1 370
= 6252 6416
spec 15 319 349
spec 6417 6298 6418
refl 6411
law 6420
subst 6415 6410 6299 6419 6421
+ 370 6414
+ 6302 6252
= 6423 6424
+ 438 8
+ 438 1
+ 5 6427
= 6426 6428
all 6429
spec 34 319 349
spec 6430 6297 6431
spec 6425 6298 6432
subst 6409 6411 6300 6422 6433
= 461 6252
= 460 1
+ 6298 6297
+ 519 1
+ 1 519
= 6438 6439
spec 15 6298 349
spec 6440 6297 6441
+ 6298 389
+ 519 459
= 6444 6438
spec 4019 112 4020
refl 6443
law 6447
subst 6445 389 6297 6446 6448
+ 1 459
= 460 6450
spec 4029 127 4030
refl 390
law 6453
subst 6451 388 6298 6452 6454
subst 6436 6443 6437 6449 6455
subst 6436 6437 6405 6442 6456
refl 391
law 6458
subst 6435 390 6405 6457 6459
subst 6404 6406 6300 6434 6460
refl 392
law 6462
subst 6403 391 6300 6461 6463
subst 6296 6301 6043 6402 6464
refl 398
law 6466
subst 6295 392 6043 6465 6467
subst 6041 6110 6046 6293 6468
subst 6041 6046 5210 6109 6469
refl 410
law 6471
subst 6040 398 5210 6470 6472
subst 5206 5639 5215 6038 6473
subst 5206 5215 2037 5638 6474
subst 5205 410 2037 6475 512
subst 2030 3749 2047 5203 6476
subst 2030 2047 587 3748 6477
refl 2027
law 6479
subst 2029 414 587 6478 6480
+ 1 509
= 562 6482
= 382 1
+ 332 331
+ 330 6485
+ 331 380
+ 379 6487
= 6488 1
+ 331 329
+ 332 6490
+ 328 6491
+ 380 378
+ 331 6493
+ 377 6494
= 6495 1
+ 328 6490
+ 332 6497
+ 377 6493
+ 331 6499
= 6500 792
+ 377 796
+ 380 1472
= 6502 6503
spec 1480 331 1481
spec 6504 329 6505
refl 6498
law 6507
subst 6501 6497 565 6506 6508
+ 377 792
+ 331 1472
= 6510 6511
spec 1480 332 1481
spec 6512 6490 6513
subst 6496 6498 566 6509 6514
+ 329 6485
+ 328 6516
+ 378 6487
+ 377 6518
= 6519 1472
= 6518 1
+ 329 331
+ 332 6522
+ 378 380
+ 331 6524
= 6525 792
+ 1 378
= 1790 6527
spec 15 329 349
spec 6528 331 6529
refl 6523
law 6531
subst 6526 6522 6490 6530 6532
+ 378 792
+ 331 1790
= 6534 6535
spec 1798 332 1799
spec 6536 331 6537
subst 6521 6523 6491 6533 6538
refl 6517
law 6540
subst 6520 6516 6491 6539 6541
spec 1987 6485 1993
subst 6489 6517 6492 6542 6543
subst 6489 6492 566 6515 6544
= 382 1985
+ 1 380
= 796 6547
spec 15 331 349
spec 6548 332 6549
refl 334
law 6551
subst 6546 333 6485 6550 6552
subst 6484 6486 566 6545 6553
refl 496
law 6555
subst 6483 334 566 6554 6556
subst 564 2027 588 6481 6557
subst 564 588 561 2026 6558
subst 563 496 561 6559 6556
+ 1 569
+ 51 6561
+ 536 566
+ 535 6563
+ 534 6564
+ 533 6565
+ 532 6566
+ 531 6567
+ 530 6568
+ 529 6569
+ 528 6570
+ 527 6571
+ 526 6572
+ 525 6573
+ 524 6574
+ 522 6575
+ 520 6576
+ 518 6577
+ 6562 6578
+ 5 607
+ 51 6580
+ 604 590
+ 603 6582
+ 602 6583
+ 601 6584
+ 600 6585
+ 599 6586
+ 598 6587
+ 536 6588
+ 597 6589
+ 596 6590
+ 595 6591
+ 532 6592
+ 594 6593
+ 592 6594
+ 591 6595
+ 528 6596
+ 6581 6597
= 6598 1
+ 6561 6578
+ 51 6600
+ 6580 6597
+ 51 6602
= 6603 677
= 6602 1
+ 569 6578
+ 1 6606
+ 607 6597
+ 5 6608
= 6609 8
= 6608 1
+ 332 541
+ 536 6612
+ 535 6613
+ 534 6614
+ 533 6615
+ 532 6616
+ 531 6617
+ 530 6618
+ 529 6619
+ 528 6620
+ 527 6621
+ 526 6622
+ 525 6623
+ 524 6624
+ 522 6625
+ 520 6626
+ 518 6627
+ 320 6628
+ 331 651
+ 604 6630
+ 603 6631
+ 602 6632
+ 601 6633
+ 600 6634
+ 599 6635
+ 598 6636
+ 536 6637
+ 597 6638
+ 596 6639
+ 595 6640
+ 532 6641
+ 594 6642
+ 592 6643
+ 591 6644
+ 528 6645
+ 371 6646
= 6647 1
+ 320 6627
+ 518 6649
+ 371 6645
+ 528 6651
= 6652 690
= 6651 1
+ 320 6626
+ 520 6655
+ 371 6644
+ 591 6657
= 6658 697
= 6657 1
+ 320 6625
+ 522 6661
+ 371 6643
+ 592 6663
= 6664 704
= 6663 1
+ 320 6624
+ 524 6667
+ 371 6642
+ 594 6669
= 6670 711
= 6669 1
+ 320 6623
+ 525 6673
+ 371 6641
+ 532 6675
= 6676 718
= 6675 1
+ 320 6622
+ 526 6679
+ 371 6640
+ 595 6681
= 6682 725
= 6681 1
+ 320 6621
+ 527 6685
+ 371 6639
+ 596 6687
= 6688 732
= 6687 1
+ 320 6620
+ 528 6691
+ 371 6638
+ 597 6693
= 6694 739
= 6693 1
+ 320 6619
+ 529 6697
+ 371 6637
+ 536 6699
= 6700 746
= 6699 1
+ 320 6618
+ 530 6703
+ 371 6636
+ 598 6705
= 6706 753
= 6705 1
+ 320 6617
+ 531 6709
+ 371 6635
+ 599 6711
= 6712 760
= 6711 1
+ 320 6616
+ 532 6715
+ 371 6634
+ 600 6717
= 6718 767
= 6717 1
+ 320 6615
+ 533 6721
+ 371 6633
+ 601 6723
= 6724 774
= 6723 1
+ 320 6614
+ 534 6727
+ 371 6632
+ 602 6729
= 6730 781
= 6729 1
+ 320 6613
+ 535 6733
+ 371 6631
+ 603 6735
= 6736 788
= 6735 1
+ 320 6612
+ 536 6739
+ 371 6630
+ 604 6741
= 6742 790
+ 371 792
+ 331 1117
= 6744 6745
spec 3004 332 3005
spec 6746 541 6747
refl 6740
law 6749
subst 6743 6739 543 6748 6750
spec 6079 6612 6080
subst 6738 6740 544 6751 6752
refl 6734
law 6754
subst 6737 6733 544 6753 6755
spec 2999 6613 3006
subst 6732 6734 545 6756 6757
refl 6728
law 6759
subst 6731 6727 545 6758 6760
spec 3013 6614 3014
subst 6726 6728 546 6761 6762
refl 6722
law 6764
subst 6725 6721 546 6763 6765
+ 371 774
= 6767 6095
spec 3004 533 3005
spec 6768 6615 6769
subst 6720 6722 547 6766 6770
refl 6716
law 6772
subst 6719 6715 547 6771 6773
spec 3022 6616 3023
subst 6714 6716 548 6774 6775
refl 6710
law 6777
subst 6713 6709 548 6776 6778
spec 6087 6617 6088
subst 6708 6710 549 6779 6780
refl 6704
law 6782
subst 6707 6703 549 6781 6783
+ 371 753
+ 598 1117
= 6785 6786
spec 3004 530 3005
spec 6787 6618 6788
subst 6702 6704 550 6784 6789
refl 6698
law 6791
subst 6701 6697 550 6790 6792
spec 3031 6619 3032
subst 6696 6698 551 6793 6794
refl 6692
law 6796
subst 6695 6691 551 6795 6797
spec 3040 6620 3041
subst 6690 6692 552 6798 6799
refl 6686
law 6801
subst 6689 6685 552 6800 6802
spec 5504 6621 5505
subst 6684 6686 553 6803 6804
refl 6680
law 6806
subst 6683 6679 553 6805 6807
spec 5512 6622 5513
subst 6678 6680 554 6808 6809
refl 6674
law 6811
subst 6677 6673 554 6810 6812
spec 3049 6623 3050
subst 6672 6674 555 6813 6814
refl 6668
law 6816
subst 6671 6667 555 6815 6817
spec 5521 6624 5522
subst 6666 6668 556 6818 6819
refl 6662
law 6821
subst 6665 6661 556 6820 6822
spec 3058 6625 3059
subst 6660 6662 557 6823 6824
refl 6656
law 6826
subst 6659 6655 557 6825 6827
spec 3067 6626 3068
subst 6654 6656 558 6828 6829
refl 6650
law 6831
subst 6653 6649 558 6830 6832
spec 5530 6627 5531
subst 6648 6650 559 6833 6834
+ 568 6578
+ 320 6836
+ 606 6597
+ 371 6838
= 6839 1117
= 6838 1
+ 332 540
+ 536 6842
+ 535 6843
+ 534 6844
+ 533 6845
+ 532 6846
+ 531 6847
+ 530 6848
+ 529 6849
+ 528 6850
+ 527 6851
+ 526 6852
+ 525 6853
+ 524 6854
+ 522 6855
+ 520 6856
+ 518 6857
+ 323 6858
+ 331 650
+ 604 6860
+ 603 6861
+ 602 6862
+ 601 6863
+ 600 6864
+ 599 6865
+ 598 6866
+ 536 6867
+ 597 6868
+ 596 6869
+ 595 6870
+ 532 6871
+ 594 6872
+ 592 6873
+ 591 6874
+ 528 6875
+ 372 6876
= 6877 1
+ 323 6857
+ 518 6879
+ 372 6875
+ 528 6881
= 6882 690
= 6881 1
+ 323 6856
+ 520 6885
+ 372 6874
+ 591 6887
= 6888 697
= 6887 1
+ 323 6855
+ 522 6891
+ 372 6873
+ 592 6893
= 6894 704
= 6893 1
+ 323 6854
+ 524 6897
+ 372 6872
+ 594 6899
= 6900 711
= 6899 1
+ 323 6853
+ 525 6903
+ 372 6871
+ 532 6905
= 6906 718
= 6905 1
+ 323 6852
+ 526 6909
+ 372 6870
+ 595 6911
= 6912 725
= 6911 1
+ 323 6851
+ 527 6915
+ 372 6869
+ 596 6917
= 6918 732
= 6917 1
+ 323 6850
+ 528 6921
+ 372 6868
+ 597 6923
= 6924 739
= 6923 1
+ 323 6849
+ 529 6927
+ 372 6867
+ 536 6929
= 6930 746
= 6929 1
+ 323 6848
+ 530 6933
+ 372 6866
+ 598 6935
= 6936 753
= 6935 1
+ 323 6847
+ 531 6939
+ 372 6865
+ 599 6941
= 6942 760
= 6941 1
+ 323 6846
+ 532 6945
+ 372 6864
+ 600 6947
= 6948 767
= 6947 1
+ 323 6845
+ 533 6951
+ 372 6863
+ 601 6953
= 6954 774
= 6953 1
+ 323 6844
+ 534 6957
+ 372 6862
+ 602 6959
= 6960 781
= 6959 1
+ 323 6843
+ 535 6963
+ 372 6861
+ 603 6965
= 6966 788
= 6965 1
+ 323 6842
+ 536 6969
+ 372 6860
+ 604 6971
= 6972 790
+ 372 792
+ 331 1119
= 6974 6975
spec 3178 332 3179
spec 6976 540 6977
refl 6970
law 6979
subst 6973 6969 6612 6978 6980
+ 372 790
+ 604 1119
= 6982 6983
spec 3178 536 3179
spec 6984 6842 6985
subst 6968 6970 6613 6981 6986
refl 6964
law 6988
subst 6967 6963 6613 6987 6989
spec 3173 6843 3180
subst 6962 6964 6614 6990 6991
refl 6958
law 6993
subst 6961 6957 6614 6992 6994
spec 3187 6844 3188
subst 6956 6958 6615 6995 6996
refl 6952
law 6998
subst 6955 6951 6615 6997 6999
+ 372 774
+ 601 1119
= 7001 7002
spec 3178 533 3179
spec 7003 6845 7004
subst 6950 6952 6616 7000 7005
refl 6946
law 7007
subst 6949 6945 6616 7006 7008
spec 3196 6846 3197
subst 6944 6946 6617 7009 7010
refl 6940
law 7012
subst 6943 6939 6617 7011 7013
+ 372 760
+ 599 1119
= 7015 7016
spec 3178 531 3179
spec 7017 6847 7018
subst 6938 6940 6618 7014 7019
refl 6934
law 7021
subst 6937 6933 6618 7020 7022
+ 372 753
+ 598 1119
= 7024 7025
spec 3178 530 3179
spec 7026 6848 7027
subst 6932 6934 6619 7023 7028
refl 6928
law 7030
subst 6931 6927 6619 7029 7031
spec 3205 6849 3206
subst 6926 6928 6620 7032 7033
refl 6922
law 7035
subst 6925 6921 6620 7034 7036
spec 3214 6850 3215
subst 6920 6922 6621 7037 7038
refl 6916
law 7040
subst 6919 6915 6621 7039 7041
spec 5559 6851 5560
subst 6914 6916 6622 7042 7043
refl 6910
law 7045
subst 6913 6909 6622 7044 7046
spec 5567 6852 5568
subst 6908 6910 6623 7047 7048
refl 6904
law 7050
subst 6907 6903 6623 7049 7051
spec 3223 6853 3224
subst 6902 6904 6624 7052 7053
refl 6898
law 7055
subst 6901 6897 6624 7054 7056
spec 5576 6854 5577
subst 6896 6898 6625 7057 7058
refl 6892
law 7060
subst 6895 6891 6625 7059 7061
spec 3232 6855 3233
subst 6890 6892 6626 7062 7063
refl 6886
law 7065
subst 6889 6885 6626 7064 7066
spec 3241 6856 3242
subst 6884 6886 6627 7067 7068
refl 6880
law 7070
subst 6883 6879 6627 7069 7071
spec 5585 6857 5586
subst 6878 6880 6628 7072 7073
+ 567 6578
+ 323 7075
+ 605 6597
+ 372 7077
= 7078 1119
= 7077 1
+ 331 538
+ 332 7081
+ 536 7082
+ 535 7083
+ 534 7084
+ 533 7085
+ 532 7086
+ 531 7087
+ 530 7088
+ 529 7089
+ 528 7090
+ 527 7091
+ 526 7092
+ 525 7093
+ 524 7094
+ 522 7095
+ 520 7096
+ 518 7097
+ 316 7098
+ 380 648
+ 331 7100
+ 604 7101
+ 603 7102
+ 602 7103
+ 601 7104
+ 600 7105
+ 599 7106
+ 598 7107
+ 536 7108
+ 597 7109
+ 596 7110
+ 595 7111
+ 532 7112
+ 594 7113
+ 592 7114
+ 591 7115
+ 528 7116
+ 313 7117
= 7118 1
+ 316 7097
+ 518 7120
+ 313 7116
+ 528 7122
= 7123 690
= 7122 1
+ 316 7096
+ 520 7126
+ 313 7115
+ 591 7128
= 7129 697
= 7128 1
+ 316 7095
+ 522 7132
+ 313 7114
+ 592 7134
= 7135 704
= 7134 1
+ 316 7094
+ 524 7138
+ 313 7113
+ 594 7140
= 7141 711
= 7140 1
+ 316 7093
+ 525 7144
+ 313 7112
+ 532 7146
= 7147 718
= 7146 1
+ 316 7092
+ 526 7150
+ 313 7111
+ 595 7152
= 7153 725
= 7152 1
+ 316 7091
+ 527 7156
+ 313 7110
+ 596 7158
= 7159 732
= 7158 1
+ 316 7090
+ 528 7162
+ 313 7109
+ 597 7164
= 7165 739
= 7164 1
+ 316 7089
+ 529 7168
+ 313 7108
+ 536 7170
= 7171 746
= 7170 1
+ 316 7088
+ 530 7174
+ 313 7107
+ 598 7176
= 7177 753
= 7176 1
+ 316 7087
+ 531 7180
+ 313 7106
+ 599 7182
= 7183 760
= 7182 1
+ 316 7086
+ 532 7186
+ 313 7105
+ 600 7188
= 7189 767
= 7188 1
+ 316 7085
+ 533 7192
+ 313 7104
+ 601 7194
= 7195 774
= 7194 1
+ 316 7084
+ 534 7198
+ 313 7103
+ 602 7200
= 7201 781
= 7200 1
+ 316 7083
+ 535 7204
+ 313 7102
+ 603 7206
= 7207 788
= 7206 1
+ 316 7082
+ 536 7210
+ 313 7101
+ 604 7212
= 7213 790
= 7212 1
+ 316 7081
+ 332 7216
+ 313 7100
+ 331 7218
= 7219 792
+ 313 796
+ 380 1470
= 7221 7222
spec 3352 331 3353
spec 7223 538 7224
refl 7217
law 7226
subst 7220 7216 540 7225 7227
+ 313 792
+ 331 1470
= 7229 7230
spec 3352 332 3353
spec 7231 7081 7232
subst 7215 7217 6842 7228 7233
refl 7211
law 7235
subst 7214 7210 6842 7234 7236
+ 313 790
+ 604 1470
= 7238 7239
spec 3352 536 3353
spec 7240 7082 7241
subst 7209 7211 6843 7237 7242
refl 7205
law 7244
subst 7208 7204 6843 7243 7245
spec 3347 7083 3354
subst 7203 7205 6844 7246 7247
refl 7199
law 7249
subst 7202 7198 6844 7248 7250
spec 3361 7084 3362
subst 7197 7199 6845 7251 7252
refl 7193
law 7254
subst 7196 7192 6845 7253 7255
+ 313 774
+ 601 1470
= 7257 7258
spec 3352 533 3353
spec 7259 7085 7260
subst 7191 7193 6846 7256 7261
refl 7187
law 7263
subst 7190 7186 6846 7262 7264
spec 3370 7086 3371
subst 7185 7187 6847 7265 7266
refl 7181
law 7268
subst 7184 7180 6847 7267 7269
+ 313 760
+ 599 1470
= 7271 7272
spec 3352 531 3353
spec 7273 7087 7274
subst 7179 7181 6848 7270 7275
refl 7175
law 7277
subst 7178 7174 6848 7276 7278
+ 313 753
+ 598 1470
= 7280 7281
spec 3352 530 3353
spec 7282 7088 7283
subst 7173 7175 6849 7279 7284
refl 7169
law 7286
subst 7172 7168 6849 7285 7287
spec 3379 7089 3380
subst 7167 7169 6850 7288 7289
refl 7163
law 7291
subst 7166 7162 6850 7290 7292
spec 3388 7090 3389
subst 7161 7163 6851 7293 7294
refl 7157
law 7296
subst 7160 7156 6851 7295 7297
+ 313 732
+ 596 1470
= 7299 7300
spec 3352 527 3353
spec 7301 7091 7302
subst 7155 7157 6852 7298 7303
refl 7151
law 7305
subst 7154 7150 6852 7304 7306
+ 313 725
+ 595 1470
= 7308 7309
spec 3352 526 3353
spec 7310 7092 7311
subst 7149 7151 6853 7307 7312
refl 7145
law 7314
subst 7148 7144 6853 7313 7315
spec 3397 7093 3398
subst 7143 7145 6854 7316 7317
refl 7139
law 7319
subst 7142 7138 6854 7318 7320
+ 313 711
+ 594 1470
= 7322 7323
spec 3352 524 3353
spec 7324 7094 7325
subst 7137 7139 6855 7321 7326
refl 7133
law 7328
subst 7136 7132 6855 7327 7329
spec 3406 7095 3407
subst 7131 7133 6856 7330 7331
refl 7127
law 7333
subst 7130 7126 6856 7332 7334
spec 3415 7096 3416
subst 7125 7127 6857 7335 7336
refl 7121
law 7338
subst 7124 7120 6857 7337 7339
+ 313 690
+ 528 1470
= 7341 7342
spec 3352 518 3353
spec 7343 7097 7344
subst 7119 7121 6858 7340 7345
+ 313 6578
+ 316 7347
+ 368 6597
+ 313 7349
= 7350 1470
= 7349 1
+ 313 6577
+ 518 7353
+ 368 6596
+ 528 7355
= 7356 690
= 7355 1
+ 313 6576
+ 520 7359
+ 368 6595
+ 591 7361
= 7362 697
= 7361 1
+ 313 6575
+ 522 7365
+ 368 6594
+ 592 7367
= 7368 704
= 7367 1
+ 313 6574
+ 524 7371
+ 368 6593
+ 594 7373
= 7374 711
= 7373 1
+ 313 6573
+ 525 7377
+ 368 6592
+ 532 7379
= 7380 718
= 7379 1
+ 313 6572
+ 526 7383
+ 368 6591
+ 595 7385
= 7386 725
= 7385 1
+ 313 6571
+ 527 7389
+ 368 6590
+ 596 7391
= 7392 732
= 7391 1
+ 313 6570
+ 528 7395
+ 368 6589
+ 597 7397
= 7398 739
= 7397 1
+ 313 6569
+ 529 7401
+ 368 6588
+ 536 7403
= 7404 746
= 7403 1
+ 313 6568
+ 530 7407
+ 368 6587
+ 598 7409
= 7410 753
= 7409 1
+ 313 6567
+ 531 7413
+ 368 6586
+ 599 7415
= 7416 760
= 7415 1
+ 313 6566
+ 532 7419
+ 368 6585
+ 600 7421
= 7422 767
= 7421 1
+ 313 6565
+ 533 7425
+ 368 6584
+ 601 7427
= 7428 774
= 7427 1
+ 313 6564
+ 534 7431
+ 368 6583
+ 602 7433
= 7434 781
= 7433 1
+ 313 6563
+ 535 7437
+ 368 6582
+ 603 7439
= 7440 788
= 7439 1
+ 313 566
+ 536 7443
+ 368 590
+ 604 7445
= 7446 790
= 7445 1
+ 313 565
+ 332 7449
+ 368 589
+ 331 7451
= 7452 792
= 7451 1
+ 313 330
+ 331 7455
+ 368 379
+ 380 7457
= 7458 796
= 7457 1
+ 313 329
+ 328 7461
+ 368 378
+ 377 7463
= 7464 1472
spec 3497 329 3498
refl 7462
law 7467
subst 7465 7461 537 7466 7468
+ 368 1472
+ 377 3349
= 7470 7471
spec 3510 328 3511
spec 7472 329 7473
subst 7460 7462 538 7469 7474
refl 7456
law 7476
subst 7459 7455 538 7475 7477
+ 368 796
+ 380 3349
= 7479 7480
spec 3510 331 3511
spec 7481 330 7482
subst 7454 7456 7081 7478 7483
refl 7450
law 7485
subst 7453 7449 7081 7484 7486
+ 368 792
+ 331 3349
= 7488 7489
spec 3510 332 3511
spec 7490 565 7491
subst 7448 7450 7082 7487 7492
refl 7444
law 7494
subst 7447 7443 7082 7493 7495
+ 368 790
+ 604 3349
= 7497 7498
spec 3510 536 3511
spec 7499 566 7500
subst 7442 7444 7083 7496 7501
refl 7438
law 7503
subst 7441 7437 7083 7502 7504
+ 368 788
+ 603 3349
= 7506 7507
spec 3510 535 3511
spec 7508 6563 7509
subst 7436 7438 7084 7505 7510
refl 7432
law 7512
subst 7435 7431 7084 7511 7513
spec 3505 6564 3512
subst 7430 7432 7085 7514 7515
refl 7426
law 7517
subst 7429 7425 7085 7516 7518
+ 368 774
+ 601 3349
= 7520 7521
spec 3510 533 3511
spec 7522 6565 7523
subst 7424 7426 7086 7519 7524
refl 7420
law 7526
subst 7423 7419 7086 7525 7527
spec 3520 6566 3521
subst 7418 7420 7087 7528 7529
refl 7414
law 7531
subst 7417 7413 7087 7530 7532
+ 368 760
+ 599 3349
= 7534 7535
spec 3510 531 3511
spec 7536 6567 7537
subst 7412 7414 7088 7533 7538
refl 7408
law 7540
subst 7411 7407 7088 7539 7541
+ 368 753
+ 598 3349
= 7543 7544
spec 3510 530 3511
spec 7545 6568 7546
subst 7406 7408 7089 7542 7547
refl 7402
law 7549
subst 7405 7401 7089 7548 7550
spec 3529 6569 3530
subst 7400 7402 7090 7551 7552
refl 7396
law 7554
subst 7399 7395 7090 7553 7555
spec 3538 6570 3539
subst 7394 7396 7091 7556 7557
refl 7390
law 7559
subst 7393 7389 7091 7558 7560
spec 5690 6571 5691
subst 7388 7390 7092 7561 7562
refl 7384
law 7564
subst 7387 7383 7092 7563 7565
+ 368 725
= 7567 5707
spec 3510 526 3511
spec 7568 6572 7569
subst 7382 7384 7093 7566 7570
refl 7378
law 7572
subst 7381 7377 7093 7571 7573
spec 3547 6573 3548
subst 7376 7378 7094 7574 7575
refl 7372
law 7577
subst 7375 7371 7094 7576 7578
+ 368 711
+ 594 3349
= 7580 7581
spec 3510 524 3511
spec 7582 6574 7583
subst 7370 7372 7095 7579 7584
refl 7366
law 7586
subst 7369 7365 7095 7585 7587
spec 3556 6575 3557
subst 7364 7366 7096 7588 7589
refl 7360
law 7591
subst 7363 7359 7096 7590 7592
spec 3565 6576 3566
subst 7358 7360 7097 7593 7594
refl 7354
law 7596
subst 7357 7353 7097 7595 7597
spec 5699 6577 5700
subst 7352 7354 7098 7598 7599
refl 7348
law 7601
subst 7351 7347 7098 7600 7602
spec 3589 6578 3595
subst 7080 7348 7099 7603 7604
subst 7080 7099 6858 7346 7605
refl 7076
law 7607
subst 7079 7075 6858 7606 7608
spec 3604 6578 3610
subst 6841 7076 6859 7609 7610
subst 6841 6859 6628 7074 7611
refl 6837
law 7613
subst 6840 6836 6628 7612 7614
spec 3619 6578 3625
subst 6611 6837 6629 7615 7616
subst 6611 6629 559 6835 7617
refl 6607
law 7619
subst 6610 6606 559 7618 7620
+ 6580 1
+ 5 3617
= 7622 7623
spec 23 1 349
spec 22 569 7625
spec 7624 6578 7626
subst 6605 6607 560 7621 7627
refl 6601
law 7629
subst 6604 6600 560 7628 7630
+ 6581 1
+ 51 7622
= 7632 7633
spec 4728 6561 4729
spec 7634 6578 7635
subst 6599 6601 561 7631 7636
+ 6562 425
+ 6581 493
= 7639 7632
= 493 1
+ 535 566
+ 534 7642
+ 532 7643
+ 529 7644
+ 528 7645
+ 525 7646
+ 522 7647
+ 520 7648
+ 7649 3767
+ 603 590
+ 602 7651
+ 600 7652
+ 536 7653
+ 597 7654
+ 532 7655
+ 592 7656
+ 591 7657
+ 595 3793
+ 594 7659
+ 528 7660
+ 7658 7661
= 7662 1
+ 518 6576
+ 520 7664
+ 591 690
+ 528 697
= 7666 7667
spec 4505 518 4506
spec 7668 6576 7669
+ 7648 3767
+ 520 7671
+ 7657 7661
+ 591 7673
= 7674 697
= 7673 1
+ 518 6575
+ 522 7677
+ 592 690
+ 528 704
= 7679 7680
spec 4524 518 4525
spec 7681 6575 7682
+ 7647 3767
+ 522 7684
+ 7656 7661
+ 592 7686
= 7687 704
= 7686 1
+ 524 6573
+ 518 7690
+ 525 7691
+ 594 6592
+ 528 7693
+ 532 7694
= 7695 1
+ 525 7690
+ 518 7697
+ 532 7693
+ 528 7699
= 7700 690
+ 532 711
+ 594 718
= 7702 7703
spec 4542 524 4543
spec 7704 6573 7705
refl 7698
law 7707
subst 7701 7697 6575 7706 7708
+ 532 690
+ 528 718
= 7710 7711
spec 4542 518 4543
spec 7712 7690 7713
subst 7696 7698 7677 7709 7714
+ 7646 3767
+ 525 7716
+ 7655 7661
+ 532 7718
= 7719 718
= 7718 1
+ 527 6570
+ 526 7722
+ 524 7723
+ 518 7724
+ 528 7725
+ 596 6589
+ 595 7727
+ 594 7728
+ 528 7729
+ 597 7730
= 7731 1
+ 528 7724
+ 518 7733
+ 597 7729
+ 528 7735
= 7736 690
= 7735 1
+ 528 7723
+ 524 7739
+ 597 7728
+ 594 7741
= 7742 711
= 7741 1
+ 528 7722
+ 526 7745
+ 597 7727
+ 595 7747
= 7748 725
+ 597 732
+ 596 739
= 7750 7751
spec 4558 527 4559
spec 7752 6570 7753
refl 7746
law 7755
subst 7749 7745 6572 7754 7756
+ 597 725
+ 595 739
= 7758 7759
spec 4558 526 4559
spec 7760 7722 7761
subst 7744 7746 6573 7757 7762
refl 7740
law 7764
subst 7743 7739 6573 7763 7765
+ 597 711
+ 594 739
= 7767 7768
spec 4558 524 4559
spec 7769 7723 7770
subst 7738 7740 7690 7766 7771
refl 7734
law 7773
subst 7737 7733 7690 7772 7774
+ 597 690
+ 528 739
= 7776 7777
spec 4558 518 4559
spec 7778 7724 7779
subst 7732 7734 7691 7775 7780
+ 7645 3767
+ 528 7782
+ 7654 7661
+ 597 7784
= 7785 739
= 7784 1
+ 527 6569
+ 526 7788
+ 524 7789
+ 518 7790
+ 529 7791
+ 596 6588
+ 595 7793
+ 594 7794
+ 528 7795
+ 536 7796
= 7797 1
+ 529 7790
+ 518 7799
+ 536 7795
+ 528 7801
= 7802 690
= 7801 1
+ 529 7789
+ 524 7805
+ 536 7794
+ 594 7807
= 7808 711
= 7807 1
+ 529 7788
+ 526 7811
+ 536 7793
+ 595 7813
= 7814 725
+ 536 732
+ 596 746
= 7816 7817
spec 4573 527 4574
spec 7818 6569 7819
refl 7812
law 7821
subst 7815 7811 7722 7820 7822
+ 536 725
+ 595 746
= 7824 7825
spec 4573 526 4574
spec 7826 7788 7827
subst 7810 7812 7723 7823 7828
refl 7806
law 7830
subst 7809 7805 7723 7829 7831
+ 536 711
+ 594 746
= 7833 7834
spec 4573 524 4574
spec 7835 7789 7836
subst 7804 7806 7724 7832 7837
refl 7800
law 7839
subst 7803 7799 7724 7838 7840
+ 536 690
+ 528 746
= 7842 7843
spec 4573 518 4574
spec 7844 7790 7845
subst 7798 7800 7725 7841 7846
+ 7644 3767
+ 529 7848
+ 7653 7661
+ 536 7850
= 7851 746
= 7850 1
+ 531 6566
+ 530 7854
+ 527 7855
+ 526 7856
+ 524 7857
+ 518 7858
+ 532 7859
+ 599 6585
+ 598 7861
+ 596 7862
+ 595 7863
+ 594 7864
+ 528 7865
+ 600 7866
= 7867 1
+ 532 7858
+ 518 7869
+ 600 7865
+ 528 7871
= 7872 690
= 7871 1
+ 532 7857
+ 524 7875
+ 600 7864
+ 594 7877
= 7878 711
= 7877 1
+ 532 7856
+ 526 7881
+ 600 7863
+ 595 7883
= 7884 725
= 7883 1
+ 532 7855
+ 527 7887
+ 600 7862
+ 596 7889
= 7890 732
= 7889 1
+ 532 7854
+ 530 7893
+ 600 7861
+ 598 7895
= 7896 753
+ 600 760
+ 599 767
= 7898 7899
spec 4589 531 4590
spec 7900 6566 7901
refl 7894
law 7903
subst 7897 7893 6568 7902 7904
+ 600 753
+ 598 767
= 7906 7907
spec 4589 530 4590
spec 7908 7854 7909
subst 7892 7894 6569 7905 7910
refl 7888
law 7912
subst 7891 7887 6569 7911 7913
+ 600 732
+ 596 767
= 7915 7916
spec 4589 527 4590
spec 7917 7855 7918
subst 7886 7888 7788 7914 7919
refl 7882
law 7921
subst 7885 7881 7788 7920 7922
+ 600 725
+ 595 767
= 7924 7925
spec 4589 526 4590
spec 7926 7856 7927
subst 7880 7882 7789 7923 7928
refl 7876
law 7930
subst 7879 7875 7789 7929 7931
+ 600 711
+ 594 767
= 7933 7934
spec 4589 524 4590
spec 7935 7857 7936
subst 7874 7876 7790 7932 7937
refl 7870
law 7939
subst 7873 7869 7790 7938 7940
+ 600 690
+ 528 767
= 7942 7943
spec 4589 518 4590
spec 7944 7858 7945
subst 7868 7870 7791 7941 7946
+ 7643 3767
+ 532 7948
+ 7652 7661
+ 600 7950
= 7951 767
= 7950 1
+ 533 6564
+ 531 7954
+ 530 7955
+ 527 7956
+ 526 7957
+ 524 7958
+ 518 7959
+ 534 7960
+ 601 6583
+ 599 7962
+ 598 7963
+ 596 7964
+ 595 7965
+ 594 7966
+ 528 7967
+ 602 7968
= 7969 1
+ 534 7959
+ 518 7971
+ 602 7967
+ 528 7973
= 7974 690
= 7973 1
+ 534 7958
+ 524 7977
+ 602 7966
+ 594 7979
= 7980 711
= 7979 1
+ 534 7957
+ 526 7983
+ 602 7965
+ 595 7985
= 7986 725
= 7985 1
+ 534 7956
+ 527 7989
+ 602 7964
+ 596 7991
= 7992 732
= 7991 1
+ 534 7955
+ 530 7995
+ 602 7963
+ 598 7997
= 7998 753
= 7997 1
+ 534 7954
+ 531 8001
+ 602 7962
+ 599 8003
= 8004 760
+ 602 774
+ 601 781
= 8006 8007
spec 4608 533 4609
spec 8008 6564 8009
refl 8002
law 8011
subst 8005 8001 6566 8010 8012
+ 602 760
+ 599 781
= 8014 8015
spec 4608 531 4609
spec 8016 7954 8017
subst 8000 8002 7854 8013 8018
refl 7996
law 8020
subst 7999 7995 7854 8019 8021
+ 602 753
+ 598 781
= 8023 8024
spec 4608 530 4609
spec 8025 7955 8026
subst 7994 7996 7855 8022 8027
refl 7990
law 8029
subst 7993 7989 7855 8028 8030
+ 602 732
+ 596 781
= 8032 8033
spec 4608 527 4609
spec 8034 7956 8035
subst 7988 7990 7856 8031 8036
refl 7984
law 8038
subst 7987 7983 7856 8037 8039
+ 602 725
+ 595 781
= 8041 8042
spec 4608 526 4609
spec 8043 7957 8044
subst 7982 7984 7857 8040 8045
refl 7978
law 8047
subst 7981 7977 7857 8046 8048
+ 602 711
+ 594 781
= 8050 8051
spec 4608 524 4609
spec 8052 7958 8053
subst 7976 7978 7858 8049 8054
refl 7972
law 8056
subst 7975 7971 7858 8055 8057
+ 602 690
+ 528 781
= 8059 8060
spec 4608 518 4609
spec 8061 7959 8062
subst 7970 7972 7859 8058 8063
+ 7642 3767
+ 534 8065
+ 7651 7661
+ 602 8067
= 8068 781
= 8067 1
+ 533 6563
+ 531 8071
+ 530 8072
+ 527 8073
+ 526 8074
+ 524 8075
+ 518 8076
+ 535 8077
+ 601 6582
+ 599 8079
+ 598 8080
+ 596 8081
+ 595 8082
+ 594 8083
+ 528 8084
+ 603 8085
= 8086 1
+ 535 8076
+ 518 8088
+ 603 8084
+ 528 8090
= 8091 690
= 8090 1
+ 535 8075
+ 524 8094
+ 603 8083
+ 594 8096
= 8097 711
= 8096 1
+ 535 8074
+ 526 8100
+ 603 8082
+ 595 8102
= 8103 725
= 8102 1
+ 535 8073
+ 527 8106
+ 603 8081
+ 596 8108
= 8109 732
= 8108 1
+ 535 8072
+ 530 8112
+ 603 8080
+ 598 8114
= 8115 753
= 8114 1
+ 535 8071
+ 531 8118
+ 603 8079
+ 599 8120
= 8121 760
+ 603 774
+ 601 788
= 8123 8124
spec 5011 533 5012
spec 8125 6563 8126
refl 8119
law 8128
subst 8122 8118 7954 8127 8129
+ 603 760
+ 599 788
= 8131 8132
spec 5011 531 5012
spec 8133 8071 8134
subst 8117 8119 7955 8130 8135
refl 8113
law 8137
subst 8116 8112 7955 8136 8138
+ 603 753
+ 598 788
= 8140 8141
spec 5011 530 5012
spec 8142 8072 8143
subst 8111 8113 7956 8139 8144
refl 8107
law 8146
subst 8110 8106 7956 8145 8147
+ 603 732
+ 596 788
= 8149 8150
spec 5011 527 5012
spec 8151 8073 8152
subst 8105 8107 7957 8148 8153
refl 8101
law 8155
subst 8104 8100 7957 8154 8156
+ 603 725
+ 595 788
= 8158 8159
spec 5011 526 5012
spec 8160 8074 8161
subst 8099 8101 7958 8157 8162
refl 8095
law 8164
subst 8098 8094 7958 8163 8165
+ 603 711
+ 594 788
= 8167 8168
spec 5011 524 5012
spec 8169 8075 8170
subst 8093 8095 7959 8166 8171
refl 8089
law 8173
subst 8092 8088 7959 8172 8174
+ 603 690
+ 528 788
= 8176 8177
spec 5011 518 5012
spec 8178 8076 8179
subst 8087 8089 7960 8175 8180
+ 566 3767
+ 535 8182
+ 590 7661
+ 603 8184
= 8185 788
= 8184 1
+ 536 565
+ 533 8188
+ 531 8189
+ 530 8190
+ 527 8191
+ 526 8192
+ 524 8193
+ 518 8194
+ 332 8195
+ 604 589
+ 601 8197
+ 599 8198
+ 598 8199
+ 596 8200
+ 595 8201
+ 594 8202
+ 528 8203
+ 331 8204
= 8205 1
+ 332 8194
+ 518 8207
+ 331 8203
+ 528 8209
= 8210 690
= 8209 1
+ 332 8193
+ 524 8213
+ 331 8202
+ 594 8215
= 8216 711
= 8215 1
+ 332 8192
+ 526 8219
+ 331 8201
+ 595 8221
= 8222 725
= 8221 1
+ 332 8191
+ 527 8225
+ 331 8200
+ 596 8227
= 8228 732
= 8227 1
+ 332 8190
+ 530 8231
+ 331 8199
+ 598 8233
= 8234 753
= 8233 1
+ 332 8189
+ 531 8237
+ 331 8198
+ 599 8239
= 8240 760
= 8239 1
+ 332 8188
+ 533 8243
+ 331 8197
+ 601 8245
= 8246 774
spec 794 565 801
refl 8244
law 8249
subst 8247 8243 6563 8248 8250
spec 826 8188 827
subst 8242 8244 8071 8251 8252
refl 8238
law 8254
subst 8241 8237 8071 8253 8255
spec 844 8189 845
subst 8236 8238 8072 8256 8257
refl 8232
law 8259
subst 8235 8231 8072 8258 8260
spec 853 8190 854
subst 8230 8232 8073 8261 8262
refl 8226
law 8264
subst 8229 8225 8073 8263 8265
spec 880 8191 881
subst 8224 8226 8074 8266 8267
refl 8220
law 8269
subst 8223 8219 8074 8268 8270
spec 889 8192 890
subst 8218 8220 8075 8271 8272
refl 8214
law 8274
subst 8217 8213 8075 8273 8275
spec 907 8193 908
subst 8212 8214 8076 8276 8277
refl 8208
law 8279
subst 8211 8207 8076 8278 8280
spec 934 8194 935
subst 8206 8208 8077 8281 8282
+ 565 3767
+ 332 8284
+ 589 7661
+ 331 8286
= 8287 792
= 8286 1
+ 536 330
+ 533 8290
+ 531 8291
+ 530 8292
+ 527 8293
+ 526 8294
+ 524 8295
+ 518 8296
+ 331 8297
+ 604 379
+ 601 8299
+ 599 8300
+ 598 8301
+ 596 8302
+ 595 8303
+ 594 8304
+ 528 8305
+ 380 8306
= 8307 1
+ 331 8296
+ 518 8309
+ 380 8305
+ 528 8311
= 8312 690
= 8311 1
+ 331 8295
+ 524 8315
+ 380 8304
+ 594 8317
= 8318 711
= 8317 1
+ 331 8294
+ 526 8321
+ 380 8303
+ 595 8323
= 8324 725
= 8323 1
+ 331 8293
+ 527 8327
+ 380 8302
+ 596 8329
= 8330 732
= 8329 1
+ 331 8292
+ 530 8333
+ 380 8301
+ 598 8335
= 8336 753
= 8335 1
+ 331 8291
+ 531 8339
+ 380 8300
+ 599 8341
= 8342 760
= 8341 1
+ 331 8290
+ 533 8345
+ 380 8299
+ 601 8347
= 8348 774
spec 1146 330 1147
refl 8346
law 8351
subst 8349 8345 8188 8350 8352
spec 1173 8290 1174
subst 8344 8346 8189 8353 8354
refl 8340
law 8356
subst 8343 8339 8189 8355 8357
spec 1191 8291 1192
subst 8338 8340 8190 8358 8359
refl 8334
law 8361
subst 8337 8333 8190 8360 8362
spec 1200 8292 1201
subst 8332 8334 8191 8363 8364
refl 8328
law 8366
subst 8331 8327 8191 8365 8367
spec 1227 8293 1228
subst 8326 8328 8192 8368 8369
refl 8322
law 8371
subst 8325 8321 8192 8370 8372
spec 1236 8294 1237
subst 8320 8322 8193 8373 8374
refl 8316
law 8376
subst 8319 8315 8193 8375 8377
spec 1254 8295 1255
subst 8314 8316 8194 8378 8379
refl 8310
law 8381
subst 8313 8309 8194 8380 8382
spec 1281 8296 1282
subst 8308 8310 8195 8383 8384
+ 330 3767
+ 331 8386
+ 379 7661
+ 380 8388
= 8389 796
= 8388 1
+ 536 329
+ 533 8392
+ 531 8393
+ 530 8394
+ 527 8395
+ 526 8396
+ 524 8397
+ 518 8398
+ 328 8399
+ 604 378
+ 601 8401
+ 599 8402
+ 598 8403
+ 596 8404
+ 595 8405
+ 594 8406
+ 528 8407
+ 377 8408
= 8409 1
+ 328 8398
+ 518 8411
+ 377 8407
+ 528 8413
= 8414 690
= 8413 1
+ 328 8397
+ 524 8417
+ 377 8406
+ 594 8419
= 8420 711
= 8419 1
+ 328 8396
+ 526 8423
+ 377 8405
+ 595 8425
= 8426 725
= 8425 1
+ 328 8395
+ 527 8429
+ 377 8404
+ 596 8431
= 8432 732
= 8431 1
+ 328 8394
+ 530 8435
+ 377 8403
+ 598 8437
= 8438 753
= 8437 1
+ 328 8393
+ 531 8441
+ 377 8402
+ 599 8443
= 8444 760
= 8443 1
+ 328 8392
+ 533 8447
+ 377 8401
+ 601 8449
= 8450 774
spec 1507 329 1508
refl 8448
law 8453
subst 8451 8447 8290 8452 8454
spec 1534 8392 1535
subst 8446 8448 8291 8455 8456
refl 8442
law 8458
subst 8445 8441 8291 8457 8459
spec 1552 8393 1553
subst 8440 8442 8292 8460 8461
refl 8436
law 8463
subst 8439 8435 8292 8462 8464
spec 1561 8394 1562
subst 8434 8436 8293 8465 8466
refl 8430
law 8468
subst 8433 8429 8293 8467 8469
spec 1588 8395 1589
subst 8428 8430 8294 8470 8471
refl 8424
law 8473
subst 8427 8423 8294 8472 8474
spec 1597 8396 1598
subst 8422 8424 8295 8475 8476
refl 8418
law 8478
subst 8421 8417 8295 8477 8479
spec 1615 8397 1616
subst 8416 8418 8296 8480 8481
refl 8412
law 8483
subst 8415 8411 8296 8482 8484
spec 1642 8398 1643
subst 8410 8412 8297 8485 8486
+ 329 3767
+ 328 8488
+ 378 7661
+ 377 8490
= 8491 1472
= 8490 1
+ 329 3766
+ 518 8494
+ 378 7660
+ 528 8496
= 8497 690
= 8496 1
+ 329 3765
+ 524 8500
+ 378 7659
+ 594 8502
= 8503 711
= 8502 1
+ 329 3764
+ 526 8506
+ 378 3793
+ 595 8508
= 8509 725
= 8508 1
+ 329 3763
+ 527 8512
+ 378 3792
+ 596 8514
= 8515 732
= 8514 1
+ 329 3762
+ 530 8518
+ 378 3791
+ 598 8520
= 8521 753
= 8520 1
+ 329 3761
+ 531 8524
+ 378 3783
+ 599 8526
= 8527 760
= 8526 1
+ 329 536
+ 533 8530
+ 378 604
+ 601 8532
= 8533 774
spec 6528 536 6529
refl 8531
law 8536
subst 8534 8530 8392 8535 8537
spec 1852 536 1853
subst 8529 8531 8393 8538 8539
refl 8525
law 8541
subst 8528 8524 8393 8540 8542
spec 1870 3761 1871
subst 8523 8525 8394 8543 8544
refl 8519
law 8546
subst 8522 8518 8394 8545 8547
spec 1879 3762 1880
subst 8517 8519 8395 8548 8549
refl 8513
law 8551
subst 8516 8512 8395 8550 8552
spec 1906 3763 1907
subst 8511 8513 8396 8553 8554
refl 8507
law 8556
subst 8510 8506 8396 8555 8557
spec 1915 3764 1916
subst 8505 8507 8397 8558 8559
refl 8501
law 8561
subst 8504 8500 8397 8560 8562
spec 1933 3765 1934
subst 8499 8501 8398 8563 8564
refl 8495
law 8566
subst 8498 8494 8398 8565 8567
spec 1960 3766 1961
subst 8493 8495 8399 8568 8569
refl 8489
law 8571
subst 8492 8488 8399 8570 8572
spec 1987 3767 1993
subst 8391 8489 8400 8573 8574
subst 8391 8400 8297 8487 8575
refl 8387
law 8577
subst 8390 8386 8297 8576 8578
spec 2002 3767 2008
subst 8289 8387 8298 8579 8580
subst 8289 8298 8195 8385 8581
refl 8285
law 8583
subst 8288 8284 8195 8582 8584
spec 2017 3767 2023
subst 8187 8285 8196 8585 8586
subst 8187 8196 8077 8283 8587
refl 8183
law 8589
subst 8186 8182 8077 8588 8590
+ 7651 1
+ 603 2015
= 8592 8593
+ 5006 5
+ 8595 1
= 8596 5007
all 8597
spec 23 535 349
spec 8598 566 8599
spec 8594 3767 8600
subst 8070 8183 8078 8591 8601
subst 8070 8078 7960 8181 8602
refl 8066
law 8604
subst 8069 8065 7960 8603 8605
+ 7652 1
+ 602 8592
= 8607 8608
spec 4629 7642 4630
spec 8609 3767 8610
subst 7953 8066 7961 8606 8611
subst 7953 7961 7859 8064 8612
refl 7949
law 8614
subst 7952 7948 7859 8613 8615
+ 7653 1
+ 600 8607
= 8617 8618
spec 4643 7643 4644
spec 8619 3767 8620
subst 7853 7949 7860 8616 8621
subst 7853 7860 7791 7947 8622
refl 7849
law 8624
subst 7852 7848 7791 8623 8625
+ 7654 1
+ 536 8617
= 8627 8628
spec 4657 7644 4658
spec 8629 3767 8630
subst 7787 7849 7792 8626 8631
subst 7787 7792 7725 7847 8632
refl 7783
law 8634
subst 7786 7782 7725 8633 8635
+ 7655 1
+ 597 8627
= 8637 8638
spec 4671 7645 4672
spec 8639 3767 8640
subst 7721 7783 7726 8636 8641
subst 7721 7726 7691 7781 8642
refl 7717
law 8644
subst 7720 7716 7691 8643 8645
+ 7656 1
+ 532 8637
= 8647 8648
spec 4685 7646 4686
spec 8649 3767 8650
subst 7689 7717 7692 8646 8651
subst 7689 7692 7677 7715 8652
refl 7685
law 8654
subst 7688 7684 7677 8653 8655
+ 7657 1
+ 592 8647
= 8657 8658
spec 4699 7647 4700
spec 8659 3767 8660
subst 7676 7685 7678 8656 8661
subst 7676 7678 7664 7683 8662
refl 7672
law 8664
subst 7675 7671 7664 8663 8665
+ 7658 1
+ 591 8657
= 8667 8668
spec 4713 7648 4714
spec 8669 3767 8670
subst 7663 7672 7665 8666 8671
subst 7663 7665 6578 7670 8672
+ 7649 424
+ 7658 492
= 8675 8667
= 492 1
+ 3767 0
add0 3767
law 8679
+ 3767 423
+ 7661 491
+ 7661 1
= 8682 8683
= 491 1
* 2046 0
mul0 2046
law 8687
= 491 3771
refl 423
law 8690
subst 8689 360 2046 5191 8691
subst 8685 8686 0 8688 8692
refl 8681
law 8694
subst 8684 423 0 8693 8695
+ 1 491
= 492 8697
= 485 1
* 3767 51
* 7661 51
= 8701 1
* 518 51
* 3766 51
+ 8703 8704
* 7660 51
+ 4228 8706
= 8707 1
+ 518 8704
+ 528 8706
= 8710 690
= 8706 1
* 524 51
* 3765 51
+ 8713 8714
* 594 51
* 7659 51
+ 8716 8717
= 8718 1
+ 524 8714
+ 594 8717
= 8721 711
= 8717 1
* 526 51
* 3764 51
+ 8724 8725
* 595 51
* 3793 51
+ 8727 8728
= 8729 1
+ 526 8725
+ 595 8728
= 8732 725
= 8728 1
* 527 51
* 3763 51
+ 8735 8736
* 596 51
* 3792 51
+ 8738 8739
= 8740 1
+ 527 8736
+ 596 8739
= 8743 732
= 8739 1
* 530 51
* 3762 51
+ 8746 8747
* 598 51
* 3791 51
+ 8749 8750
= 8751 1
+ 530 8747
+ 598 8750
= 8754 753
= 8750 1
* 531 51
* 3761 51
+ 8757 8758
* 599 51
* 3783 51
+ 8760 8761
= 8762 1
+ 531 8758
+ 599 8761
= 8765 760
= 8761 1
* 533 51
+ 8768 4242
* 601 51
* 604 51
+ 8770 8771
= 8772 1
+ 533 4242
+ 601 8771
= 8775 774
spec 53 536 349
refl 8774
law 8778
subst 8776 4242 536 8777 8779
+ 1 8771
= 8772 8781
spec 53 533 349
refl 8769
law 8784
subst 8782 8768 533 8783 8785
subst 8773 8774 3761 8780 8786
* 3783 1
* 601 1
+ 8789 4338
= 8788 8790
* 3650 1
* 2668 1
+ 8793 59
= 8792 8794
all 8795
spec 80 533 349
spec 8796 536 8797
spec 8791 51 8798
subst 8767 8769 3761 8787 8799
refl 8764
law 8801
subst 8766 8758 3761 8800 8802
+ 1 8761
= 8762 8804
spec 53 531 349
refl 8759
law 8807
subst 8805 8757 531 8806 8808
subst 8763 8764 3762 8803 8809
* 3791 1
* 599 1
+ 8812 8788
= 8811 8813
* 3665 1
* 2536 1
+ 8816 59
= 8815 8817
all 8818
spec 80 531 349
spec 8819 3761 8820
spec 8814 51 8821
subst 8756 8759 3762 8810 8822
refl 8753
law 8824
subst 8755 8747 3762 8823 8825
+ 1 8750
= 8751 8827
spec 53 530 349
refl 8748
law 8830
subst 8828 8746 530 8829 8831
subst 8752 8753 3763 8826 8832
* 3792 1
* 598 1
+ 8835 8811
= 8834 8836
* 3680 1
* 2412 1
+ 8839 59
= 8838 8840
all 8841
spec 80 530 349
spec 8842 3762 8843
spec 8837 51 8844
subst 8745 8748 3763 8833 8845
refl 8742
law 8847
subst 8744 8736 3763 8846 8848
+ 1 8739
= 8740 8850
spec 53 527 349
refl 8737
law 8853
subst 8851 8735 527 8852 8854
subst 8741 8742 3764 8849 8855
* 3793 1
* 596 1
+ 8858 8834
= 8857 8859
* 3695 1
* 2306 1
+ 8862 59
= 8861 8863
all 8864
spec 80 527 349
spec 8865 3763 8866
spec 8860 51 8867
subst 8734 8737 3764 8856 8868
refl 8731
law 8870
subst 8733 8725 3764 8869 8871
+ 1 8728
= 8729 8873
spec 53 526 349
refl 8726
law 8876
subst 8874 8724 526 8875 8877
subst 8730 8731 3765 8872 8878
* 7659 1
* 595 1
+ 8881 8857
= 8880 8882
* 3710 1
* 2216 1
+ 8885 59
= 8884 8886
all 8887
spec 80 526 349
spec 8888 3764 8889
spec 8883 51 8890
subst 8723 8726 3765 8879 8891
refl 8720
law 8893
subst 8722 8714 3765 8892 8894
+ 1 8717
= 8718 8896
spec 53 524 349
refl 8715
law 8899
subst 8897 8713 524 8898 8900
subst 8719 8720 3766 8895 8901
* 7660 1
* 594 1
+ 8904 8880
= 8903 8905
* 3725 1
* 2135 1
+ 8908 59
= 8907 8909
all 8910
spec 80 524 349
spec 8911 3765 8912
spec 8906 51 8913
subst 8712 8715 3766 8902 8914
refl 8709
law 8916
subst 8711 8704 3766 8915 8917
+ 1 8706
= 8707 8919
spec 53 518 349
refl 8705
law 8922
subst 8920 8703 518 8921 8923
subst 8708 8709 3767 8918 8924
* 7661 1
* 528 1
+ 8927 8903
= 8926 8928
* 3740 1
+ 4357 59
= 8930 8931
all 8932
spec 80 518 349
spec 8933 3766 8934
spec 8929 51 8935
subst 8702 8705 3767 8925 8936
= 485 52
refl 422
law 8939
subst 8938 363 3767 4161 8940
subst 8699 8700 3767 8937 8941
refl 424
law 8943
subst 8698 422 3767 8942 8944
subst 8677 8681 8678 8696 8945
subst 8677 8678 3767 8680 8946
refl 8674
law 8948
subst 8676 424 3767 8947 8949
+ 1 492
= 493 8951
= 474 1
+ 535 6485
+ 534 8954
+ 532 8955
+ 529 8956
+ 528 330
+ 525 8958
+ 522 8959
+ 520 8960
+ 8957 8961
+ 603 6487
+ 602 8963
+ 600 8964
+ 536 8965
+ 597 379
+ 532 8967
+ 592 8968
+ 591 8969
+ 8966 8970
= 8971 1
+ 528 7644
+ 525 8973
+ 522 8974
+ 520 8975
+ 529 8976
+ 597 7653
+ 532 8978
+ 592 8979
+ 591 8980
+ 536 8981
= 8982 1
+ 529 8975
+ 520 8984
+ 536 8980
+ 591 8986
= 8987 697
= 8986 1
+ 529 8974
+ 522 8990
+ 536 8979
+ 592 8992
= 8993 704
= 8992 1
+ 529 8973
+ 525 8996
+ 536 8978
+ 532 8998
= 8999 718
+ 536 739
+ 597 746
= 9001 9002
spec 4573 528 4574
spec 9003 7644 9004
refl 8997
law 9006
subst 9000 8996 7646 9005 9007
+ 536 718
+ 532 746
= 9009 9010
spec 4573 525 4574
spec 9011 8973 9012
subst 8995 8997 7647 9008 9013
refl 8991
law 9015
subst 8994 8990 7647 9014 9016
+ 536 704
+ 592 746
= 9018 9019
spec 4573 522 4574
spec 9020 8974 9021
subst 8989 8991 7648 9017 9022
refl 8985
law 9024
subst 8988 8984 7648 9023 9025
+ 536 697
+ 591 746
= 9027 9028
spec 4573 520 4574
spec 9029 8975 9030
subst 8983 8985 7649 9026 9031
+ 8956 8961
+ 529 9033
+ 8965 8970
+ 536 9035
= 9036 746
= 9035 1
+ 528 7643
+ 525 9039
+ 522 9040
+ 520 9041
+ 532 9042
+ 597 7652
+ 532 9044
+ 592 9045
+ 591 9046
+ 600 9047
= 9048 1
+ 532 9041
+ 520 9050
+ 600 9046
+ 591 9052
= 9053 697
= 9052 1
+ 532 9040
+ 522 9056
+ 600 9045
+ 592 9058
= 9059 704
= 9058 1
+ 532 9039
+ 525 9062
+ 600 9044
+ 532 9064
= 9065 718
+ 600 739
+ 597 767
= 9067 9068
spec 4589 528 4590
spec 9069 7643 9070
refl 9063
law 9072
subst 9066 9062 8973 9071 9073
+ 600 718
+ 532 767
= 9075 9076
spec 4589 525 4590
spec 9077 9039 9078
subst 9061 9063 8974 9074 9079
refl 9057
law 9081
subst 9060 9056 8974 9080 9082
+ 600 704
+ 592 767
= 9084 9085
spec 4589 522 4590
spec 9086 9040 9087
subst 9055 9057 8975 9083 9088
refl 9051
law 9090
subst 9054 9050 8975 9089 9091
+ 600 697
+ 591 767
= 9093 9094
spec 4589 520 4590
spec 9095 9041 9096
subst 9049 9051 8976 9092 9097
+ 8955 8961
+ 532 9099
+ 8964 8970
+ 600 9101
= 9102 767
= 9101 1
+ 528 7642
+ 525 9105
+ 522 9106
+ 520 9107
+ 534 9108
+ 597 7651
+ 532 9110
+ 592 9111
+ 591 9112
+ 602 9113
= 9114 1
+ 534 9107
+ 520 9116
+ 602 9112
+ 591 9118
= 9119 697
= 9118 1
+ 534 9106
+ 522 9122
+ 602 9111
+ 592 9124
= 9125 704
= 9124 1
+ 534 9105
+ 525 9128
+ 602 9110
+ 532 9130
= 9131 718
spec 4963 7642 4964
refl 9129
law 9134
subst 9132 9128 9039 9133 9135
spec 4972 9105 4973
subst 9127 9129 9040 9136 9137
refl 9123
law 9139
subst 9126 9122 9040 9138 9140
+ 602 704
+ 592 781
= 9142 9143
spec 4608 522 4609
spec 9144 9106 9145
subst 9121 9123 9041 9141 9146
refl 9117
law 9148
subst 9120 9116 9041 9147 9149
+ 602 697
+ 591 781
= 9151 9152
spec 4608 520 4609
spec 9153 9107 9154
subst 9115 9117 9042 9150 9155
+ 8954 8961
+ 534 9157
+ 8963 8970
+ 602 9159
= 9160 781
= 9159 1
+ 528 566
+ 525 9163
+ 522 9164
+ 520 9165
+ 535 9166
+ 597 590
+ 532 9168
+ 592 9169
+ 591 9170
+ 603 9171
= 9172 1
+ 535 9165
+ 520 9174
+ 603 9170
+ 591 9176
= 9177 697
= 9176 1
+ 535 9164
+ 522 9180
+ 603 9169
+ 592 9182
= 9183 704
= 9182 1
+ 535 9163
+ 525 9186
+ 603 9168
+ 532 9188
= 9189 718
spec 5021 566 5022
refl 9187
law 9192
subst 9190 9186 9105 9191 9193
spec 5030 9163 5031
subst 9185 9187 9106 9194 9195
refl 9181
law 9197
subst 9184 9180 9106 9196 9198
+ 603 704
+ 592 788
= 9200 9201
spec 5011 522 5012
spec 9202 9164 9203
subst 9179 9181 9107 9199 9204
refl 9175
law 9206
subst 9178 9174 9107 9205 9207
+ 603 697
+ 591 788
= 9209 9210
spec 5011 520 5012
spec 9211 9165 9212
subst 9173 9175 9108 9208 9213
+ 6485 8961
+ 535 9215
+ 6487 8970
+ 603 9217
= 9218 788
= 9217 1
+ 528 565
+ 525 9221
+ 522 9222
+ 520 9223
+ 332 9224
+ 597 589
+ 532 9226
+ 592 9227
+ 591 9228
+ 331 9229
= 9230 1
+ 332 9223
+ 520 9232
+ 331 9228
+ 591 9234
= 9235 697
= 9234 1
+ 332 9222
+ 522 9238
+ 331 9227
+ 592 9240
= 9241 704
= 9240 1
+ 332 9221
+ 525 9244
+ 331 9226
+ 532 9246
= 9247 718
spec 871 565 872
refl 9245
law 9250
subst 9248 9244 9163 9249 9251
spec 898 9221 899
subst 9243 9245 9164 9252 9253
refl 9239
law 9255
subst 9242 9238 9164 9254 9256
spec 916 9222 917
subst 9237 9239 9165 9257 9258
refl 9233
law 9260
subst 9236 9232 9165 9259 9261
spec 925 9223 926
subst 9231 9233 9166 9262 9263
+ 331 8961
+ 332 9265
+ 380 8970
+ 331 9267
= 9268 792
= 9267 1
+ 331 8960
+ 520 9271
+ 380 8969
+ 591 9273
= 9274 697
= 9273 1
+ 331 8959
+ 522 9277
+ 380 8968
+ 592 9279
= 9280 704
= 9279 1
+ 331 8958
+ 525 9283
+ 380 8967
+ 532 9285
= 9286 718
spec 1218 330 1219
refl 9284
law 9289
subst 9287 9283 9221 9288 9290
spec 1245 8958 1246
subst 9282 9284 9222 9291 9292
refl 9278
law 9294
subst 9281 9277 9222 9293 9295
spec 1263 8959 1264
subst 9276 9278 9223 9296 9297
refl 9272
law 9299
subst 9275 9271 9223 9298 9300
spec 1272 8960 1273
subst 9270 9272 9224 9301 9302
refl 9266
law 9304
subst 9269 9265 9224 9303 9305
+ 6487 1
+ 331 796
= 9307 9308
spec 2021 331 2022
spec 9309 8961 9310
subst 9220 9266 9225 9306 9311
subst 9220 9225 9166 9264 9312
refl 9216
law 9314
subst 9219 9215 9166 9313 9315
+ 8963 1
+ 603 9307
= 9317 9318
spec 8598 6485 8599
spec 9319 8961 9320
subst 9162 9216 9167 9316 9321
subst 9162 9167 9108 9214 9322
refl 9158
law 9324
subst 9161 9157 9108 9323 9325
+ 8964 1
+ 602 9317
= 9327 9328
spec 4629 8954 4630
spec 9329 8961 9330
subst 9104 9158 9109 9326 9331
subst 9104 9109 9042 9156 9332
refl 9100
law 9334
subst 9103 9099 9042 9333 9335
+ 8965 1
+ 600 9327
= 9337 9338
spec 4643 8955 4644
spec 9339 8961 9340
subst 9038 9100 9043 9336 9341
subst 9038 9043 8976 9098 9342
refl 9034
law 9344
subst 9037 9033 8976 9343 9345
+ 8966 1
+ 536 9337
= 9347 9348
spec 4657 8956 4658
spec 9349 8961 9350
subst 8972 9034 8977 9346 9351
subst 8972 8977 7649 9032 9352
+ 8957 420
+ 8966 473
= 9355 9347
= 473 1
+ 528 328
+ 520 9358
+ 525 329
+ 522 9360
+ 9359 9361
+ 597 377
+ 591 9363
+ 532 378
+ 592 9365
+ 9364 9366
= 9367 1
+ 9358 9361
+ 520 9369
+ 9363 9366
+ 591 9371
= 9372 697
= 9371 1
+ 525 330
+ 522 9375
+ 528 9376
+ 532 379
+ 592 9378
+ 597 9379
= 9380 1
+ 528 9375
+ 522 9382
+ 597 9378
+ 592 9384
= 9385 704
+ 597 718
= 9387 5069
spec 4558 525 4559
spec 9388 330 9389
refl 9383
law 9391
subst 9386 9382 8959 9390 9392
+ 597 704
+ 592 739
= 9394 9395
spec 4558 522 4559
spec 9396 9375 9397
subst 9381 9383 8960 9393 9398
+ 328 9361
+ 528 9400
+ 377 9366
+ 597 9402
= 9403 739
= 9402 1
+ 328 9360
+ 522 9406
+ 377 9365
+ 592 9408
= 9409 704
spec 1606 329 1607
refl 9407
law 9412
subst 9410 9406 9375 9411 9413
spec 1624 9360 1625
subst 9405 9407 9376 9414 9415
refl 9401
law 9417
subst 9404 9400 9376 9416 9418
+ 9363 1
= 9420 1578
spec 4671 328 4672
spec 9421 9361 9422
subst 9374 9401 9377 9419 9423
subst 9374 9377 8960 9399 9424
refl 9370
law 9426
subst 9373 9369 8960 9425 9427
+ 9364 1
+ 591 9420
= 9429 9430
spec 4713 9358 4714
spec 9431 9361 9432
subst 9368 9370 8961 9428 9433
+ 9359 419
+ 9364 472
= 9436 9429
= 472 1
* 5893 315
* 5898 312
= 9440 1
* 5890 315
* 5892 315
+ 9442 9443
* 5895 312
* 5897 312
+ 9445 9446
= 9447 1
+ 522 9443
+ 592 9446
= 9450 704
= 9446 1
* 5891 315
+ 9453 329
* 5896 312
+ 9455 378
= 9456 6527
spec 5919 315 5920
refl 9454
law 9459
subst 9457 9453 525 9458 9460
spec 5928 315 5937
subst 9452 9454 9360 9461 9462
refl 9449
law 9464
subst 9451 9443 9360 9463 9465
+ 1 9446
= 9447 9467
spec 5947 315 5948
refl 9444
law 9470
subst 9468 9442 522 9469 9471
subst 9448 9449 9361 9466 9472
spec 5956 315 5965
subst 9441 9444 9361 9473 9474
= 472 4028
refl 419
law 9477
subst 9476 402 5893 6026 9478
subst 9438 9439 9361 9475 9479
refl 9435
law 9481
subst 9437 419 9361 9480 9482
+ 1 472
= 473 9484
= 467 1
* 5730 312
* 5734 322
= 9488 1
* 5727 312
* 5729 312
+ 9490 9491
* 5728 322
* 5733 322
+ 9493 9494
= 9495 1
+ 520 9491
+ 591 9494
= 9498 697
= 9494 1
+ 5740 328
* 5732 322
+ 9502 377
+ 1 377
= 9503 9504
spec 5757 312 5763
refl 9501
law 9507
subst 9505 5740 528 9506 9508
spec 5771 312 5780
subst 9500 9501 9358 9509 9510
refl 9497
law 9512
subst 9499 9491 9358 9511 9513
+ 1 9494
= 9495 9515
spec 5790 312 5796
refl 9492
law 9518
subst 9516 9490 520 9517 9519
subst 9496 9497 9359 9514 9520
spec 5804 312 5811
subst 9489 9492 9359 9521 9522
= 467 4018
refl 418
law 9525
subst 9524 407 5730 5879 9526
subst 9486 9487 9359 9523 9527
refl 420
law 9529
subst 9485 418 9359 9528 9530
subst 9357 9435 9362 9483 9531
subst 9357 9362 8961 9434 9532
refl 9354
law 9534
subst 9356 420 8961 9533 9535
+ 1 473
= 474 9537
= 463 1
+ 534 332
+ 529 9540
+ 535 331
+ 532 9542
+ 9541 9543
+ 602 331
+ 536 9545
+ 603 380
+ 600 9547
+ 9546 9548
= 9549 1
+ 9540 9543
+ 529 9551
+ 9545 9548
+ 536 9553
= 9554 746
= 9553 1
+ 532 8954
+ 534 9557
spec 4946 8954 4947
+ 332 9543
+ 534 9560
+ 331 9548
+ 602 9562
= 9563 781
= 9562 1
+ 332 9542
+ 532 9566
+ 331 9547
+ 600 9568
= 9569 767
spec 808 331 809
refl 9567
law 9572
subst 9570 9566 8954 9571 9573
spec 835 9542 836
subst 9565 9567 9557 9574 9575
refl 9561
law 9577
subst 9564 9560 9557 9576 9578
+ 9545 1
= 9580 816
spec 4629 332 4630
spec 9581 9543 9582
subst 9556 9561 9558 9579 9583
subst 9556 9558 8956 9559 9584
refl 9552
law 9586
subst 9555 9551 8956 9585 9587
+ 9546 1
+ 536 9580
= 9589 9590
spec 4657 9540 4658
spec 9591 9543 9592
subst 9550 9552 8957 9588 9593
+ 9541 416
+ 9546 462
= 9596 9589
= 462 1
* 6300 321
* 6304 314
= 9600 1
* 6297 321
* 6299 321
+ 9602 9603
* 6302 314
* 6303 314
+ 9605 9606
= 9607 1
+ 532 9603
+ 600 9606
= 9610 767
= 9606 1
* 6298 321
* 319 321
+ 9613 9614
* 519 314
* 370 314
+ 9616 9617
= 9618 1
+ 535 9614
+ 603 9617
= 9621 788
spec 6330 321 6331
refl 9620
law 9624
subst 9622 9614 331 9623 9625
+ 1 9617
= 9618 9627
= 9616 1
* 127 351
* 318 477
= 9631 3967
refl 9630
law 9633
subst 9632 351 521 4132 9634
spec 6347 321 6348
subst 9629 9630 535 9635 9636
refl 9615
law 9638
subst 9628 9613 535 9637 9639
subst 9619 9620 9542 9626 9640
spec 6357 321 6365
subst 9612 9615 9542 9641 9642
refl 9609
law 9644
subst 9611 9603 9542 9643 9645
+ 1 9606
= 9607 9647
= 9605 1
* 112 355
* 127 481
= 9651 4084
refl 9650
law 9653
subst 9652 355 523 4021 9654
spec 6382 321 6383
subst 9649 9650 532 9655 9656
refl 9604
law 9658
subst 9648 9602 532 9657 9659
subst 9608 9609 9543 9646 9660
spec 6392 321 6400
subst 9601 9604 9543 9661 9662
= 462 5867
refl 416
law 9665
subst 9664 391 6300 6461 9666
subst 9598 9599 9543 9663 9667
refl 9595
law 9669
subst 9597 416 9543 9668 9670
+ 1 462
= 463 9672
= 458 1
* 6117 318
* 6120 321
= 9676 1
* 6114 318
* 6116 318
+ 9678 9679
* 6119 321
+ 6134 9681
= 9682 1
+ 529 9679
+ 536 9681
= 9685 746
= 9681 1
* 6115 318
+ 9688 455
* 332 321
+ 9690 9614
= 9691 1
+ 534 455
+ 602 9614
= 9694 781
spec 6145 318 6146
refl 9693
law 9697
subst 9695 455 332 9696 9698
+ 1 9614
= 9691 9700
= 9690 1
* 127 350
* 318 476
= 9704 3967
refl 9703
law 9706
subst 9705 350 519 4138 9707
spec 6162 318 6168
subst 9702 9703 534 9708 9709
refl 9689
law 9711
subst 9701 9688 534 9710 9712
subst 9692 9693 9540 9699 9713
spec 6177 318 6185
subst 9687 9689 9540 9714 9715
refl 9684
law 9717
subst 9686 9679 9540 9716 9718
+ 1 9681
= 9682 9720
= 6134 1
* 112 354
= 6154 4084
refl 9723
law 9725
subst 9724 354 517 4031 9726
spec 6202 318 6208
subst 9722 9723 529 9727 9728
refl 9680
law 9730
subst 9721 9678 529 9729 9731
subst 9683 9684 9541 9719 9732
spec 6217 318 6224
subst 9677 9680 9541 9733 9734
= 458 5858
refl 415
law 9737
subst 9736 396 6117 6286 9738
subst 9674 9675 9541 9735 9739
refl 417
law 9741
subst 9673 415 9541 9740 9742
subst 9539 9595 9544 9671 9743
subst 9539 9544 8957 9594 9744
refl 421
law 9746
subst 9538 417 8957 9745 9747
subst 8953 9354 8962 9536 9748
subst 8953 8962 7649 9353 9749
refl 425
law 9751
subst 8952 421 7649 9750 9752
subst 7641 8674 7650 8950 9753
subst 7641 7650 6578 8673 9754
refl 7638
law 9756
subst 7640 425 6578 9755 9757
+ 1 493
= 494 9759
= 430 1
+ 51 569
+ 9762 1
+ 51 607
+ 9764 5
= 9765 1
+ 569 1
+ 51 9767
+ 607 5
+ 51 9769
= 9770 677
= 9769 1
+ 1 568
+ 320 9773
spec 3076 568 3077
+ 568 1
+ 320 9776
+ 606 5
+ 371 9778
= 9779 1117
= 9778 1
+ 1 567
+ 323 9782
spec 3250 567 3251
+ 567 1
+ 323 9785
+ 605 5
+ 372 9787
= 9788 1119
= 9787 1
+ 316 5752
spec 3424 313 3425
+ 316 1470
+ 313 3590
= 9794 1470
spec 3497 1 3498
refl 9793
law 9797
subst 9795 1470 5752 9796 9798
spec 3589 1 3595
subst 9790 9793 9791 9799 9800
subst 9790 9791 9782 9792 9801
refl 9786
law 9803
subst 9789 9785 9782 9802 9804
spec 3604 1 3610
subst 9781 9786 9783 9805 9806
subst 9781 9783 9773 9784 9807
refl 9777
law 9809
subst 9780 9776 9773 9808 9810
spec 3619 1 3625
subst 9772 9777 9774 9811 9812
subst 9772 9774 6561 9775 9813
refl 9768
law 9815
subst 9771 9767 6561 9814 9816
+ 9764 1
+ 51 3617
= 9818 9819
spec 4728 569 4729
spec 9820 1 9821
subst 9766 9768 6562 9817 9822
= 430 13
= 375 1
+ 569 51
+ 607 51
= 9827 1
+ 51 568
+ 320 9829
spec 3085 568 3086
+ 568 51
+ 320 9832
+ 606 51
+ 371 9834
= 9835 1117
= 9834 1
+ 51 567
+ 323 9838
spec 3259 567 3260
+ 567 51
+ 323 9841
+ 605 51
+ 372 9843
= 9844 1119
= 9843 1
+ 51 313
+ 316 9847
spec 3433 313 3434
+ 313 51
+ 316 9850
+ 368 51
+ 313 9852
= 9853 1470
spec 3497 51 3498
refl 9851
law 9856
subst 9854 9850 9847 9855 9857
spec 3589 51 3595
subst 9846 9851 9848 9858 9859
subst 9846 9848 9838 9849 9860
refl 9842
law 9862
subst 9845 9841 9838 9861 9863
spec 3604 51 3610
subst 9837 9842 9839 9864 9865
subst 9837 9839 9829 9840 9866
refl 9833
law 9868
subst 9836 9832 9829 9867 9869
spec 3619 51 3625
subst 9828 9833 9830 9870 9871
subst 9828 9830 9762 9831 9872
s 569
= 1 9827
+ 569 0
s 9876
+ 607 0
s 9878
= 9879 181
add0 569
law 9881
refl 9877
law 9883
subst 9880 9876 569 9882 9884
addS 569 0
law 9886
subst 9828 9877 9874 9885 9887
refl 9826
law 9889
subst 9875 9826 9874 9888 9890
= 375 181
= 374 1
+ 567 324
+ 605 373
= 9895 1
+ 323 313
+ 320 9897
+ 316 9898
+ 372 368
+ 371 9900
+ 313 9901
= 9902 1
+ 316 9897
+ 320 9904
+ 313 9900
+ 371 9906
= 9907 1117
+ 313 1119
+ 372 1470
= 9909 9910
spec 3352 323 3353
spec 9911 313 9912
refl 9905
law 9914
subst 9908 9904 568 9913 9915
+ 313 1117
+ 371 1470
= 9917 9918
spec 3352 320 3353
spec 9919 9897 9920
subst 9903 9905 569 9916 9921
+ 313 324
+ 316 9923
+ 368 373
+ 313 9925
= 9926 1470
= 9925 1
+ 313 323
+ 320 9929
+ 368 372
+ 371 9931
= 9932 1117
spec 3497 323 3498
refl 9930
law 9935
subst 9933 9929 9897 9934 9936
+ 368 1117
+ 371 3349
= 9938 9939
spec 3510 320 3511
spec 9940 323 9941
subst 9928 9930 9898 9937 9942
refl 9924
law 9944
subst 9927 9923 9898 9943 9945
spec 3589 324 3595
subst 9896 9924 9899 9946 9947
subst 9896 9899 569 9922 9948
+ 1 373
= 374 9950
refl 325
law 9952
subst 9951 317 567 5684 9953
subst 9893 9894 569 9949 9954
refl 326
law 9956
subst 9892 325 569 9955 9957
subst 9825 9874 9826 9891 9958
subst 9825 9826 9762 9873 9959
refl 327
law 9961
subst 9824 326 9762 9960 9962
subst 9761 9763 6562 9823 9963
refl 427
law 9965
subst 9760 327 6562 9964 9966
subst 495 7638 6579 9758 9967
subst 495 6579 561 7637 9968
subst 495 561 496 6560 9969
subst 495 496 428 516 9970
mp 429 454 9971
intro 9972
+ 52 507
+ 505 9974
+ 485 3771
+ 474 9976
= 9975 9977
= 1 490
subst 9979 360 363 349 5189
+ 4018 503
+ 501 9981
+ 485 507
+ 9982 9983
+ 467 4028
+ 463 9985
+ 9986 9983
= 9984 9987
= 1 471
subst 9989 402 407 349 6024
+ 5858 500
+ 467 503
+ 9991 9992
+ 9993 9983
+ 458 5867
+ 9995 9992
+ 9996 9983
= 9994 9997
= 1 461
subst 9999 391 396 349 6459
+ 415 397
+ 418 408
+ 10001 10002
+ 422 412
+ 10003 10004
refl 10005
law 10006
subst 9998 396 391 10000 10007
subst 9988 407 402 9990 10008
subst 9978 363 360 9980 10009
mp 426 9973 10010
mp 335 387 10011
intro 10012
mp 386 349 10013
intro 10014
gen 10015
mp 366 349 10016
intro 10017
dne 10018
intro 10019
s 356
+ 10021 1
= 10022 352
imp 10023 89
all 10024
imp 10025 89
s 482
+ 10027 1
= 10028 478
imp 10029 89
all 10030
imp 10031 89
s 480
+ 10033 1
= 10034 5
imp 10035 89
all 10036
imp 10037 89
* 5 482
+ 486 10039
s 10040
+ 10041 1
* 5 478
+ 10043 483
= 10042 10044
imp 10045 89
all 10046
imp 10047 89
imp 10038 10048
imp 10032 10049
* 319 311
+ 481 10051
s 10052
+ 10053 1
* 322 311
+ 6137 10055
= 10054 10056
imp 10057 89
all 10058
imp 10059 89
* 17 10056
* 5 10052
+ 10061 10062
s 10063
+ 10064 1
* 5 10056
* 17 10052
+ 10066 10067
= 10065 10068
imp 10069 89
all 10070
imp 10071 89
imp 174 10072
imp 10060 10073
all 10074
* 370 311
* 319 315
+ 10076 10077
= 246 10078
imp 10079 89
all 10080
imp 10081 89
* 17 10078
+ 10083 232
s 10084
+ 10085 1
* 5 10078
+ 10087 255
= 10086 10088
imp 10089 89
all 10090
imp 10091 89
imp 174 10092
imp 10082 10093
all 10094
all 10095
* 311 127
+ 10097 354
* 311 318
+ 388 10099
spec 283 10100 349
spec 10096 10098 10101
spec 10075 113 10102
spec 10050 18 10103
s 321
+ 10105 1
= 10106 318
imp 10107 89
all 10108
imp 10109 89
s 315
+ 10111 1
= 10112 312
imp 10113 89
all 10114
imp 10115 89
s 312
+ 10117 1
= 10118 322
imp 10119 89
all 10120
imp 10121 89
= 7 321
imp 10123 89
all 10124
imp 10125 89
* 322 5
+ 355 10127
s 10128
+ 10129 1
* 312 5
+ 476 10131
= 10130 10132
imp 10133 89
all 10134
imp 10135 89
imp 10126 10136
imp 10122 10137
s 322
+ 10139 1
= 10140 319
imp 10141 89
all 10142
imp 10143 89
* 322 17
* 319 5
+ 10145 10146
s 10147
+ 10148 1
* 319 17
+ 10150 10127
= 10149 10151
imp 10152 89
all 10153
imp 10154 89
imp 294 10155
imp 10144 10156
all 10157
= 246 370
imp 10159 89
all 10160
imp 10161 89
* 370 5
+ 295 10163
s 10164
+ 10165 1
* 370 17
+ 10167 135
= 10166 10168
imp 10169 89
all 10170
imp 10171 89
imp 294 10172
imp 10162 10173
all 10174
all 10175
spec 309 315 349
spec 10176 311 10177
spec 10158 127 10178
spec 10138 318 10179
= 7 322
imp 10181 89
all 10182
imp 10183 89
+ 0 311
= 1 315
+ 0 315
= 1 10187
spec 3 311 349
refl 10185
law 10190
subst 10188 10185 311 10189 10191
refl 311
law 10193
subst 10186 311 10185 10192 10194
+ 0 312
s 10196
+ 10197 1
= 10198 5
imp 10199 89
all 10200
imp 10201 89
= 1 312
= 1 10196
spec 3 315 349
refl 10187
law 10206
subst 10204 10187 315 10205 10207
refl 315
law 10209
subst 10203 315 10187 10208 10210
subst 10202 10187 315 10211 349
subst 10184 10185 311 10195 10212
mp 10116 10180 10213
+ 318 0
= 1 321
+ 321 0
= 1 10217
add0 318
law 10219
refl 10215
law 10221
subst 10218 10215 318 10220 10222
refl 318
law 10224
subst 10216 318 10215 10223 10225
+ 314 0
s 10227
+ 10228 1
= 10229 5
imp 10230 89
all 10231
imp 10232 89
+ 127 0
= 1 318
= 1 10215
add0 127
law 10237
refl 10234
law 10239
subst 10236 10234 127 10238 10240
refl 127
law 10242
subst 10235 127 10234 10241 10243
subst 10233 10234 127 10244 349
subst 10126 10215 318 10226 10245
mp 10110 10214 10246
mp 10026 10104 10247
mp 346 10248 349
mp 367 10020 10249
intro 10250
mp 348 349 10251
intro 349
imp 10048 10038
imp 10032 10254
imp 10072 174
imp 10060 10256
all 10257
imp 10092 174
imp 10082 10259
all 10260
all 10261
spec 289 10100 349
spec 10262 10098 10263
spec 10258 113 10264
spec 10255 18 10265
mp 10026 10266 10247
mp 367 10267 349
mp 346 10253 10268
intro 10269
+ 489 1
= 10271 484
imp 10272 89
all 10273
imp 10274 89
spec 10273 1 349
+ 416 415
+ 419 418
+ 10277 10278
* 327 51
* 334 0
+ 10280 10281
+ 10279 10282
+ 397 392
+ 408 403
+ 10284 10285
* 334 51
* 327 0
+ 10287 10288
+ 10286 10289
= 10283 10290
+ 360 10290
+ 363 10290
= 10292 10293
+ 490 1
+ 484 1
= 10295 10296
= 490 484
imp 10297 10298
+ 321 112
* 10300 10056
+ 318 127
* 10302 10052
+ 10301 10303
s 10304
+ 10305 17
+ 10306 1
= 10307 8
= 10306 5
imp 10308 10309
all 10310
spec 40 360 349
spec 10311 363 10312
spec 10299 10290 10313
mp 10294 10314 349
intro 10315
+ 500 499
+ 503 502
+ 10317 10318
* 382 51
* 430 0
+ 10320 10321
+ 10319 10322
+ 490 10323
= 10324 1
+ 363 10283
+ 484 10323
= 10296 10327
+ 462 458
+ 472 467
+ 10329 10330
* 430 51
* 382 0
+ 10332 10333
+ 10331 10334
= 1 10335
refl 10283
law 10337
subst 10336 10283 10290 349 10338
refl 10293
law 10340
subst 10328 10290 10283 10339 10341
+ 484 10335
= 1 10343
= 10343 1
+ 535 543
+ 534 10346
+ 532 10347
+ 529 10348
+ 528 10349
+ 525 10350
+ 522 10351
+ 520 10352
+ 1 10353
+ 51 10354
+ 3767 10355
+ 331 652
+ 603 10357
+ 602 10358
+ 600 10359
+ 536 10360
+ 597 10361
+ 532 10362
+ 592 10363
+ 591 10364
+ 5 10365
+ 51 10366
+ 7661 10367
= 10368 1
+ 1 558
+ 51 10370
+ 518 10371
+ 604 10357
+ 603 10373
+ 602 10374
+ 601 10375
+ 600 10376
+ 599 10377
+ 598 10378
+ 536 10379
+ 597 10380
+ 596 10381
+ 595 10382
+ 532 10383
+ 594 10384
+ 592 10385
+ 591 10386
+ 5 10387
+ 51 10388
+ 528 10389
= 10390 1
+ 518 10370
+ 51 10392
+ 528 10388
+ 51 10394
= 10395 677
spec 2080 558 2086
refl 10393
law 10398
subst 10396 10392 560 10397 10399
spec 2093 10370 2094
subst 10391 10393 561 10400 10401
+ 3766 10355
+ 518 10403
+ 7660 10367
+ 528 10405
= 10406 690
= 10405 1
+ 522 555
+ 520 10409
+ 1 10410
+ 51 10411
+ 524 10412
+ 592 10384
+ 591 10414
+ 5 10415
+ 51 10416
+ 594 10417
= 10418 1
+ 524 10411
+ 51 10420
+ 594 10416
+ 51 10422
= 10423 677
= 10422 1
+ 524 10410
+ 1 10426
+ 594 10415
+ 5 10428
= 10429 8
= 10428 1
+ 524 10409
+ 520 10432
+ 594 10414
+ 591 10434
= 10435 697
spec 2133 555 2142
refl 10433
law 10438
subst 10436 10432 557 10437 10439
spec 2149 10409 2150
subst 10431 10433 558 10440 10441
refl 10427
law 10443
subst 10430 10426 558 10442 10444
spec 2158 10410 2159
subst 10425 10427 10370 10445 10446
refl 10421
law 10448
subst 10424 10420 10370 10447 10449
spec 2167 10411 2168
subst 10419 10421 10371 10450 10451
+ 3765 10355
+ 524 10453
+ 7659 10367
+ 594 10455
= 10456 711
= 10455 1
+ 525 553
+ 522 10459
+ 520 10460
+ 1 10461
+ 51 10462
+ 526 10463
+ 532 10382
+ 592 10465
+ 591 10466
+ 5 10467
+ 51 10468
+ 595 10469
= 10470 1
+ 526 10462
+ 51 10472
+ 595 10468
+ 51 10474
= 10475 677
= 10474 1
+ 526 10461
+ 1 10478
+ 595 10467
+ 5 10480
= 10481 8
= 10480 1
+ 526 10460
+ 520 10484
+ 595 10466
+ 591 10486
= 10487 697
= 10486 1
+ 526 10459
+ 522 10490
+ 595 10465
+ 592 10492
= 10493 704
spec 2215 553 2223
refl 10491
law 10496
subst 10494 10490 555 10495 10497
spec 2230 10459 2231
subst 10489 10491 10409 10498 10499
refl 10485
law 10501
subst 10488 10484 10409 10500 10502
spec 2239 10460 2240
subst 10483 10485 10410 10503 10504
refl 10479
law 10506
subst 10482 10478 10410 10505 10507
spec 2248 10461 2249
subst 10477 10479 10411 10508 10509
refl 10473
law 10511
subst 10476 10472 10411 10510 10512
spec 2257 10462 2258
subst 10471 10473 10412 10513 10514
+ 3764 10355
+ 526 10516
+ 3793 10367
+ 595 10518
= 10519 725
= 10518 1
+ 525 552
+ 522 10522
+ 520 10523
+ 1 10524
+ 51 10525
+ 527 10526
+ 532 10381
+ 592 10528
+ 591 10529
+ 5 10530
+ 51 10531
+ 596 10532
= 10533 1
+ 527 10525
+ 51 10535
+ 596 10531
+ 51 10537
= 10538 677
= 10537 1
+ 527 10524
+ 1 10541
+ 596 10530
+ 5 10543
= 10544 8
= 10543 1
+ 527 10523
+ 520 10547
+ 596 10529
+ 591 10549
= 10550 697
= 10549 1
+ 527 10522
+ 522 10553
+ 596 10528
+ 592 10555
= 10556 704
spec 2305 552 2313
refl 10554
law 10559
subst 10557 10553 10459 10558 10560
spec 2320 10522 2321
subst 10552 10554 10460 10561 10562
refl 10548
law 10564
subst 10551 10547 10460 10563 10565
spec 2329 10523 2330
subst 10546 10548 10461 10566 10567
refl 10542
law 10569
subst 10545 10541 10461 10568 10570
spec 2338 10524 2339
subst 10540 10542 10462 10571 10572
refl 10536
law 10574
subst 10539 10535 10462 10573 10575
spec 2347 10525 2348
subst 10534 10536 10463 10576 10577
+ 3763 10355
+ 527 10579
+ 3792 10367
+ 596 10581
= 10582 732
= 10581 1
+ 529 549
+ 528 10585
+ 525 10586
+ 522 10587
+ 520 10588
+ 1 10589
+ 51 10590
+ 530 10591
+ 536 10378
+ 597 10593
+ 532 10594
+ 592 10595
+ 591 10596
+ 5 10597
+ 51 10598
+ 598 10599
= 10600 1
+ 530 10590
+ 51 10602
+ 598 10598
+ 51 10604
= 10605 677
= 10604 1
+ 530 10589
+ 1 10608
+ 598 10597
+ 5 10610
= 10611 8
= 10610 1
+ 530 10588
+ 520 10614
+ 598 10596
+ 591 10616
= 10617 697
= 10616 1
+ 530 10587
+ 522 10620
+ 598 10595
+ 592 10622
= 10623 704
= 10622 1
+ 530 10586
+ 525 10626
+ 598 10594
+ 532 10628
= 10629 718
= 10628 1
+ 530 10585
+ 528 10632
+ 598 10593
+ 597 10634
= 10635 739
spec 2411 549 2419
refl 10633
law 10638
subst 10636 10632 551 10637 10639
spec 2426 10585 2427
subst 10631 10633 552 10640 10641
refl 10627
law 10643
subst 10630 10626 552 10642 10644
spec 2435 10586 2436
subst 10625 10627 10522 10645 10646
refl 10621
law 10648
subst 10624 10620 10522 10647 10649
spec 2444 10587 2445
subst 10619 10621 10523 10650 10651
refl 10615
law 10653
subst 10618 10614 10523 10652 10654
spec 2453 10588 2454
subst 10613 10615 10524 10655 10656
refl 10609
law 10658
subst 10612 10608 10524 10657 10659
spec 2462 10589 2463
subst 10607 10609 10525 10660 10661
refl 10603
law 10663
subst 10606 10602 10525 10662 10664
spec 2471 10590 2472
subst 10601 10603 10526 10665 10666
+ 3762 10355
+ 530 10668
+ 3791 10367
+ 598 10670
= 10671 753
= 10670 1
+ 529 548
+ 528 10674
+ 525 10675
+ 522 10676
+ 520 10677
+ 1 10678
+ 51 10679
+ 531 10680
+ 536 10377
+ 597 10682
+ 532 10683
+ 592 10684
+ 591 10685
+ 5 10686
+ 51 10687
+ 599 10688
= 10689 1
+ 531 10679
+ 51 10691
+ 599 10687
+ 51 10693
= 10694 677
= 10693 1
+ 531 10678
+ 1 10697
+ 599 10686
+ 5 10699
= 10700 8
= 10699 1
+ 531 10677
+ 520 10703
+ 599 10685
+ 591 10705
= 10706 697
= 10705 1
+ 531 10676
+ 522 10709
+ 599 10684
+ 592 10711
= 10712 704
= 10711 1
+ 531 10675
+ 525 10715
+ 599 10683
+ 532 10717
= 10718 718
= 10717 1
+ 531 10674
+ 528 10721
+ 599 10682
+ 597 10723
= 10724 739
spec 2535 548 2543
refl 10722
law 10727
subst 10725 10721 10585 10726 10728
spec 2550 10674 2551
subst 10720 10722 10586 10729 10730
refl 10716
law 10732
subst 10719 10715 10586 10731 10733
spec 2559 10675 2560
subst 10714 10716 10587 10734 10735
refl 10710
law 10737
subst 10713 10709 10587 10736 10738
spec 2568 10676 2569
subst 10708 10710 10588 10739 10740
refl 10704
law 10742
subst 10707 10703 10588 10741 10743
spec 2577 10677 2578
subst 10702 10704 10589 10744 10745
refl 10698
law 10747
subst 10701 10697 10589 10746 10748
spec 2586 10678 2587
subst 10696 10698 10590 10749 10750
refl 10692
law 10752
subst 10695 10691 10590 10751 10753
spec 2595 10679 2596
subst 10690 10692 10591 10754 10755
+ 3761 10355
+ 531 10757
+ 3783 10367
+ 599 10759
= 10760 760
= 10759 1
+ 532 546
+ 529 10763
+ 528 10764
+ 525 10765
+ 522 10766
+ 520 10767
+ 1 10768
+ 51 10769
+ 533 10770
+ 600 10375
+ 536 10772
+ 597 10773
+ 532 10774
+ 592 10775
+ 591 10776
+ 5 10777
+ 51 10778
+ 601 10779
= 10780 1
+ 533 10769
+ 51 10782
+ 601 10778
+ 51 10784
= 10785 677
= 10784 1
+ 533 10768
+ 1 10788
+ 601 10777
+ 5 10790
= 10791 8
= 10790 1
+ 533 10767
+ 520 10794
+ 601 10776
+ 591 10796
= 10797 697
= 10796 1
+ 533 10766
+ 522 10800
+ 601 10775
+ 592 10802
= 10803 704
= 10802 1
+ 533 10765
+ 525 10806
+ 601 10774
+ 532 10808
= 10809 718
= 10808 1
+ 533 10764
+ 528 10812
+ 601 10773
+ 597 10814
= 10815 739
= 10814 1
+ 533 10763
+ 529 10818
+ 601 10772
+ 536 10820
= 10821 746
spec 2667 546 2675
refl 10819
law 10824
subst 10822 10818 548 10823 10825
spec 2682 10763 2683
subst 10817 10819 10674 10826 10827
refl 10813
law 10829
subst 10816 10812 10674 10828 10830
spec 2691 10764 2692
subst 10811 10813 10675 10831 10832
refl 10807
law 10834
subst 10810 10806 10675 10833 10835
spec 2700 10765 2701
subst 10805 10807 10676 10836 10837
refl 10801
law 10839
subst 10804 10800 10676 10838 10840
spec 2709 10766 2710
subst 10799 10801 10677 10841 10842
refl 10795
law 10844
subst 10798 10794 10677 10843 10845
spec 2718 10767 2719
subst 10793 10795 10678 10846 10847
refl 10789
law 10849
subst 10792 10788 10678 10848 10850
spec 2727 10768 2728
subst 10787 10789 10679 10851 10852
refl 10783
law 10854
subst 10786 10782 10679 10853 10855
spec 2736 10769 2737
subst 10781 10783 10680 10856 10857
+ 536 10355
+ 533 10859
+ 604 10367
+ 601 10861
= 10862 774
= 10861 1
+ 536 10354
+ 51 10865
+ 604 10366
+ 51 10867
= 10868 677
= 10867 1
+ 536 10353
+ 1 10871
+ 604 10365
+ 5 10873
= 10874 8
= 10873 1
+ 536 10352
+ 520 10877
+ 604 10364
+ 591 10879
= 10880 697
= 10879 1
+ 536 10351
+ 522 10883
+ 604 10363
+ 592 10885
= 10886 704
= 10885 1
+ 536 10350
+ 525 10889
+ 604 10362
+ 532 10891
= 10892 718
= 10891 1
+ 536 10349
+ 528 10895
+ 604 10361
+ 597 10897
= 10898 739
= 10897 1
+ 536 10348
+ 529 10901
+ 604 10360
+ 536 10903
= 10904 746
= 10903 1
+ 536 10347
+ 532 10907
+ 604 10359
+ 600 10909
= 10910 767
= 10909 1
+ 536 10346
+ 534 10913
+ 604 10358
+ 602 10915
= 10916 781
spec 2824 543 2832
refl 10914
law 10919
subst 10917 10913 545 10918 10920
spec 2839 10346 2840
subst 10912 10914 546 10921 10922
refl 10908
law 10924
subst 10911 10907 546 10923 10925
spec 2848 10347 2849
subst 10906 10908 10763 10926 10927
refl 10902
law 10929
subst 10905 10901 10763 10928 10930
spec 2857 10348 2858
subst 10900 10902 10764 10931 10932
refl 10896
law 10934
subst 10899 10895 10764 10933 10935
spec 2866 10349 2867
subst 10894 10896 10765 10936 10937
refl 10890
law 10939
subst 10893 10889 10765 10938 10940
spec 2875 10350 2876
subst 10888 10890 10766 10941 10942
refl 10884
law 10944
subst 10887 10883 10766 10943 10945
spec 2884 10351 2885
subst 10882 10884 10767 10946 10947
refl 10878
law 10949
subst 10881 10877 10767 10948 10950
spec 2893 10352 2894
subst 10876 10878 10768 10951 10952
refl 10872
law 10954
subst 10875 10871 10768 10953 10955
spec 2902 10353 2903
subst 10870 10872 10769 10956 10957
refl 10866
law 10959
subst 10869 10865 10769 10958 10960
spec 2911 10354 2912
subst 10864 10866 10770 10961 10962
refl 10860
law 10964
subst 10863 10859 10770 10963 10965
+ 3783 1
+ 601 790
= 10967 10968
spec 3653 536 3654
spec 10969 10355 10970
subst 10762 10860 10771 10966 10971
subst 10762 10771 10680 10858 10972
refl 10758
law 10974
subst 10761 10757 10680 10973 10975
+ 3791 1
+ 599 10967
= 10977 10978
spec 3668 3761 3669
spec 10979 10355 10980
subst 10673 10758 10681 10976 10981
subst 10673 10681 10591 10756 10982
refl 10669
law 10984
subst 10672 10668 10591 10983 10985
+ 3792 1
+ 598 10977
= 10987 10988
spec 3683 3762 3684
spec 10989 10355 10990
subst 10584 10669 10592 10986 10991
subst 10584 10592 10526 10667 10992
refl 10580
law 10994
subst 10583 10579 10526 10993 10995
+ 3793 1
+ 596 10987
= 10997 10998
spec 3698 3763 3699
spec 10999 10355 11000
subst 10521 10580 10527 10996 11001
subst 10521 10527 10463 10578 11002
refl 10517
law 11004
subst 10520 10516 10463 11003 11005
+ 7659 1
+ 595 10997
= 11007 11008
spec 3713 3764 3714
spec 11009 10355 11010
subst 10458 10517 10464 11006 11011
subst 10458 10464 10412 10515 11012
refl 10454
law 11014
subst 10457 10453 10412 11013 11015
+ 7660 1
+ 594 11007
= 11017 11018
spec 3728 3765 3729
spec 11019 10355 11020
subst 10408 10454 10413 11016 11021
subst 10408 10413 10371 10452 11022
refl 10404
law 11024
subst 10407 10403 10371 11023 11025
+ 528 11017
= 8683 11027
spec 3743 3766 3744
spec 11028 10355 11029
subst 10369 10404 10372 11026 11030
subst 10369 10372 561 10402 11031
+ 3767 10283
+ 7661 10335
= 11034 8683
= 10335 1
+ 7649 6562
+ 7658 6581
= 11038 1
+ 1 10352
+ 51 11040
+ 520 11041
+ 5 10364
+ 51 11043
+ 591 11044
= 11045 1
+ 520 11040
+ 51 11047
+ 591 11043
+ 51 11049
= 11050 677
spec 4500 10352 4507
refl 11048
law 11053
subst 11051 11047 10354 11052 11054
spec 4742 11040 4743
subst 11046 11048 10355 11055 11056
+ 7648 6562
+ 520 11058
+ 7657 6581
+ 591 11060
= 11061 697
= 11060 1
+ 1 10351
+ 51 11064
+ 522 11065
+ 5 10363
+ 51 11067
+ 592 11068
= 11069 1
+ 522 11064
+ 51 11071
+ 592 11067
+ 51 11073
= 11074 677
spec 4519 10351 4526
refl 11072
law 11077
subst 11075 11071 11040 11076 11078
spec 4755 11064 4756
subst 11070 11072 11041 11079 11080
+ 7647 6562
+ 522 11082
+ 7656 6581
+ 592 11084
= 11085 704
= 11084 1
+ 1 10350
+ 51 11088
+ 525 11089
+ 5 10362
+ 51 11091
+ 532 11092
= 11093 1
+ 525 11088
+ 51 11095
+ 532 11091
+ 51 11097
= 11098 677
spec 4538 10350 4544
refl 11096
law 11101
subst 11099 11095 11064 11100 11102
spec 4768 11088 4769
subst 11094 11096 11065 11103 11104
+ 7646 6562
+ 525 11106
+ 7655 6581
+ 532 11108
= 11109 718
= 11108 1
+ 1 10349
+ 51 11112
+ 528 11113
+ 5 10361
+ 51 11115
+ 597 11116
= 11117 1
+ 528 11112
+ 51 11119
+ 597 11115
+ 51 11121
= 11122 677
spec 2083 10349 4560
refl 11120
law 11125
subst 11123 11119 11088 11124 11126
spec 4781 11112 4782
subst 11118 11120 11089 11127 11128
+ 7645 6562
+ 528 11130
+ 7654 6581
+ 597 11132
= 11133 739
= 11132 1
+ 1 10348
+ 51 11136
+ 529 11137
+ 5 10360
+ 51 11139
+ 536 11140
= 11141 1
+ 529 11136
+ 51 11143
+ 536 11139
+ 51 11145
= 11146 677
spec 4572 10348 4575
refl 11144
law 11149
subst 11147 11143 11112 11148 11150
spec 4794 11136 4795
subst 11142 11144 11113 11151 11152
+ 7644 6562
+ 529 11154
+ 7653 6581
+ 536 11156
= 11157 746
= 11156 1
+ 1 10347
+ 51 11160
+ 532 11161
+ 5 10359
+ 51 11163
+ 600 11164
= 11165 1
+ 532 11160
+ 51 11167
+ 600 11163
+ 51 11169
= 11170 677
spec 4541 10347 4591
refl 11168
law 11173
subst 11171 11167 11136 11172 11174
spec 4807 11160 4808
subst 11166 11168 11137 11175 11176
+ 7643 6562
+ 532 11178
+ 7652 6581
+ 600 11180
= 11181 767
= 11180 1
+ 1 10346
+ 51 11184
+ 534 11185
+ 5 10358
+ 51 11187
+ 602 11188
= 11189 1
+ 534 11184
+ 51 11191
+ 602 11187
+ 51 11193
= 11194 677
spec 4603 10346 4610
refl 11192
law 11197
subst 11195 11191 11160 11196 11198
spec 4820 11184 4821
subst 11190 11192 11161 11199 11200
+ 7642 6562
+ 534 11202
+ 7651 6581
+ 602 11204
= 11205 781
= 11204 1
+ 1 543
+ 51 11208
+ 535 11209
+ 5 10357
+ 51 11211
+ 603 11212
= 11213 1
+ 535 11208
+ 51 11215
+ 603 11211
+ 51 11217
= 11218 677
+ 603 8
+ 5 788
= 11220 11221
spec 5011 1 5012
spec 11222 543 11223
refl 11216
law 11225
subst 11219 11215 11184 11224 11226
+ 603 677
+ 51 788
= 11228 11229
spec 5011 51 5012
spec 11230 11208 11231
subst 11214 11216 11185 11227 11232
+ 566 6562
+ 535 11234
+ 590 6581
+ 603 11236
= 11237 788
= 11236 1
+ 1 542
+ 51 11240
+ 332 11241
+ 5 652
+ 51 11243
+ 331 11244
= 11245 1
+ 332 11240
+ 51 11247
+ 331 11243
+ 51 11249
= 11250 677
spec 943 542 944
refl 11248
law 11253
subst 11251 11247 11208 11252 11254
spec 952 11240 953
subst 11246 11248 11209 11255 11256
+ 565 6562
+ 332 11258
+ 589 6581
+ 331 11260
= 11261 792
= 11260 1
+ 1 963
+ 51 11264
+ 331 11265
+ 5 984
+ 51 11267
+ 380 11268
= 11269 1
+ 331 11264
+ 51 11271
+ 380 11267
+ 51 11273
= 11274 677
= 11273 1
+ 1 1107
+ 5 1109
= 11278 8
refl 11277
law 11280
subst 11279 1107 542 1140 11281
spec 798 963 1288
subst 11276 11277 11240 11282 11283
refl 11272
law 11285
subst 11275 11271 11240 11284 11286
spec 1296 11264 1297
subst 11270 11272 11241 11287 11288
+ 330 6562
+ 331 11290
+ 379 6581
+ 380 11292
= 11293 796
= 11292 1
+ 1 1308
+ 51 11296
+ 328 11297
+ 5 1330
+ 51 11299
+ 377 11300
= 11301 1
+ 328 11296
+ 51 11303
+ 377 11299
+ 51 11305
= 11306 677
= 11305 1
+ 1 1453
+ 5 1455
= 11310 8
refl 11309
law 11312
subst 11311 1453 963 1501 11313
spec 1651 1308 1652
subst 11308 11309 11264 11314 11315
refl 11304
law 11317
subst 11307 11303 11264 11316 11318
spec 1660 11296 1661
subst 11302 11304 11265 11319 11320
+ 329 6562
+ 328 11322
+ 378 6581
+ 377 11324
= 11325 1472
= 11324 1
+ 329 6561
+ 51 11328
+ 378 6580
+ 51 11330
= 11331 677
= 11330 1
+ 1 1772
+ 5 1774
= 11335 8
refl 11334
law 11337
subst 11336 1772 1308 1819 11338
spec 1969 569 1970
subst 11333 11334 11296 11339 11340
refl 11329
law 11342
subst 11332 11328 11296 11341 11343
spec 1978 6561 1979
subst 11327 11329 11297 11344 11345
refl 11323
law 11347
subst 11326 11322 11297 11346 11348
spec 1987 6562 1993
subst 11295 11323 11298 11349 11350
subst 11295 11298 11265 11321 11351
refl 11291
law 11353
subst 11294 11290 11265 11352 11354
spec 2002 6562 2008
subst 11263 11291 11266 11355 11356
subst 11263 11266 11241 11289 11357
refl 11259
law 11359
subst 11262 11258 11241 11358 11360
spec 2017 6562 2023
subst 11239 11259 11242 11361 11362
subst 11239 11242 11209 11257 11363
refl 11235
law 11365
subst 11238 11234 11209 11364 11366
spec 8594 6562 8600
subst 11207 11235 11210 11367 11368
subst 11207 11210 11185 11233 11369
refl 11203
law 11371
subst 11206 11202 11185 11370 11372
spec 8609 6562 8610
subst 11183 11203 11186 11373 11374
subst 11183 11186 11161 11201 11375
refl 11179
law 11377
subst 11182 11178 11161 11376 11378
spec 8619 6562 8620
subst 11159 11179 11162 11379 11380
subst 11159 11162 11137 11177 11381
refl 11155
law 11383
subst 11158 11154 11137 11382 11384
spec 8629 6562 8630
subst 11135 11155 11138 11385 11386
subst 11135 11138 11113 11153 11387
refl 11131
law 11389
subst 11134 11130 11113 11388 11390
spec 8639 6562 8640
subst 11111 11131 11114 11391 11392
subst 11111 11114 11089 11129 11393
refl 11107
law 11395
subst 11110 11106 11089 11394 11396
spec 8649 6562 8650
subst 11087 11107 11090 11397 11398
subst 11087 11090 11065 11105 11399
refl 11083
law 11401
subst 11086 11082 11065 11400 11402
spec 8659 6562 8660
subst 11063 11083 11066 11403 11404
subst 11063 11066 11041 11081 11405
refl 11059
law 11407
subst 11062 11058 11041 11406 11408
spec 8669 6562 8670
subst 11039 11059 11042 11409 11410
subst 11039 11042 10355 11057 11411
+ 7649 10282
+ 7658 10334
= 11414 8667
= 10334 1
+ 6562 0
add0 6562
law 11418
+ 6562 10281
+ 6581 10333
= 11421 7632
= 10333 1
* 566 0
mul0 566
law 11425
= 10333 3771
refl 10281
law 11428
subst 11427 334 566 6554 11429
subst 11423 11424 0 11426 11430
refl 11420
law 11432
subst 11422 10281 0 11431 11433
+ 1 10333
= 10334 11435
= 10332 1
* 6562 51
* 6581 51
= 11439 1
* 6561 51
+ 4175 11441
* 6580 51
+ 4175 11443
= 11444 1
+ 51 11441
+ 51 11443
= 11447 677
= 11443 1
* 569 51
+ 52 11450
* 607 51
+ 4187 11452
= 11453 1
+ 1 11450
+ 5 11452
= 11456 8
= 11452 1
* 320 51
* 568 51
+ 11459 11460
* 371 51
* 606 51
+ 11462 11463
= 11464 1
+ 320 11460
+ 371 11463
= 11467 1117
= 11463 1
* 323 51
* 567 51
+ 11470 11471
* 372 51
* 605 51
+ 11473 11474
= 11475 1
+ 323 11471
+ 372 11474
= 11478 1119
= 11474 1
* 316 51
* 313 51
+ 11481 11482
* 368 51
+ 11482 11484
= 11485 1
+ 316 11482
+ 313 11484
= 11488 1470
spec 53 313 349
refl 11487
law 11491
subst 11489 11482 313 11490 11492
+ 1 11484
= 11485 11494
spec 53 316 349
refl 11483
law 11497
subst 11495 11481 316 11496 11498
subst 11486 11487 567 11493 11499
* 605 1
* 313 1
* 368 1
+ 11502 11503
= 11501 11504
* 3590 1
+ 11503 59
= 11506 11507
all 11508
spec 80 316 349
spec 11509 313 11510
spec 11505 51 11511
subst 11480 11483 567 11500 11512
refl 11477
law 11514
subst 11479 11471 567 11513 11515
+ 1 11474
= 11475 11517
spec 53 323 349
refl 11472
law 11520
subst 11518 11470 323 11519 11521
subst 11476 11477 568 11516 11522
* 606 1
* 372 1
+ 11525 11501
= 11524 11526
* 3605 1
* 440 1
+ 11529 59
= 11528 11530
all 11531
spec 80 323 349
spec 11532 567 11533
spec 11527 51 11534
subst 11469 11472 568 11523 11535
refl 11466
law 11537
subst 11468 11460 568 11536 11538
+ 1 11463
= 11464 11540
spec 53 320 349
refl 11461
law 11543
subst 11541 11459 320 11542 11544
subst 11465 11466 569 11539 11545
* 607 1
* 371 1
+ 11548 11524
= 11547 11549
* 3620 1
* 439 1
+ 11552 59
= 11551 11553
all 11554
spec 80 320 349
spec 11555 568 11556
spec 11550 51 11557
subst 11458 11461 569 11546 11558
refl 11455
law 11560
subst 11457 11450 569 11559 11561
+ 1 11452
= 11453 11563
refl 11451
law 11565
subst 11564 52 1 4449 11566
subst 11454 11455 6561 11562 11567
* 6580 1
+ 59 11547
= 11569 11570
spec 79 569 4457
spec 11571 51 11572
subst 11449 11451 6561 11568 11573
refl 11446
law 11575
subst 11448 11441 6561 11574 11576
+ 1 11443
= 11444 11578
refl 11442
law 11580
subst 11579 4175 51 4466 11581
subst 11445 11446 6562 11577 11582
* 6581 1
+ 55 11569
= 11584 11585
spec 4478 6561 4479
spec 11586 51 11587
subst 11440 11442 6562 11583 11588
= 10332 52
refl 10280
law 11591
subst 11590 327 6562 9964 11592
subst 11437 11438 6562 11589 11593
refl 10282
law 11595
subst 11436 10280 6562 11594 11596
subst 11416 11420 11417 11434 11597
subst 11416 11417 6562 11419 11598
refl 11413
law 11600
subst 11415 10282 6562 11599 11601
+ 1 10334
= 10335 11603
= 10331 1
+ 8957 10278
+ 8966 10330
= 11607 9347
= 10330 1
+ 9361 9359
+ 9366 9364
= 11611 1
+ 520 8959
+ 522 11613
+ 592 697
= 11615 5130
spec 4524 520 4525
spec 11616 8959 11617
+ 9360 9359
+ 522 11619
+ 9365 9364
+ 592 11621
= 11622 704
= 11621 1
+ 520 8958
+ 525 11625
+ 532 697
+ 591 718
= 11627 11628
spec 4542 520 4543
spec 11629 8958 11630
+ 329 9359
+ 525 11632
+ 378 9364
+ 532 11634
= 11635 718
= 11634 1
+ 329 9358
+ 520 11638
+ 378 9363
+ 591 11640
= 11641 697
= 11640 1
+ 329 328
+ 528 11644
+ 378 377
+ 597 11646
= 11647 739
spec 6528 328 6529
refl 11645
law 11650
subst 11648 11644 330 11649 11651
spec 1897 328 1898
subst 11643 11645 8958 11652 11653
refl 11639
law 11655
subst 11642 11638 8958 11654 11656
spec 1951 9358 1952
subst 11637 11639 11625 11657 11658
refl 11633
law 11660
subst 11636 11632 11625 11659 11661
+ 9365 1
= 11663 1923
spec 4685 329 4686
spec 11664 9359 11665
subst 11624 11633 11626 11662 11666
subst 11624 11626 11613 11631 11667
refl 11620
law 11669
subst 11623 11619 11613 11668 11670
+ 9366 1
+ 592 11663
= 11672 11673
spec 4699 9360 4700
spec 11674 9359 11675
subst 11612 11620 11614 11671 11676
subst 11612 11614 8961 11618 11677
+ 9361 418
+ 9366 467
= 11680 11672
refl 11679
law 11682
subst 11681 418 9359 9528 11683
+ 1 467
= 10330 11685
refl 10278
law 11687
subst 11686 419 9361 9480 11688
subst 11609 11679 11610 11684 11689
subst 11609 11610 8961 11678 11690
refl 11606
law 11692
subst 11608 10278 8961 11691 11693
+ 1 10330
= 10331 11695
= 10329 1
+ 9543 9541
+ 9548 9546
= 11699 1
+ 529 8955
+ 532 11701
+ 600 746
+ 536 767
= 11703 11704
spec 4589 529 4590
spec 11705 8955 11706
+ 9542 9541
+ 532 11708
+ 9547 9546
+ 600 11710
= 11711 767
= 11710 1
+ 534 6485
+ 529 11714
+ 535 11715
+ 602 6487
+ 536 11717
+ 603 11718
= 11719 1
+ 535 11714
+ 529 11721
+ 603 11717
+ 536 11723
= 11724 746
+ 603 781
= 11726 4625
spec 5011 534 5012
spec 11727 6485 11728
refl 11722
law 11730
subst 11725 11721 8955 11729 11731
spec 5005 11714 5013
subst 11720 11722 11701 11732 11733
+ 331 9541
+ 535 11735
+ 380 9546
+ 603 11737
= 11738 788
= 11737 1
+ 331 9540
+ 529 11741
+ 380 9545
+ 536 11743
= 11744 746
= 11743 1
+ 534 333
+ 602 381
= 11748 781
refl 11747
law 11750
subst 11749 333 6485 6550 11751
spec 1164 332 1165
subst 11746 11747 11714 11752 11753
refl 11742
law 11755
subst 11745 11741 11714 11754 11756
spec 1209 9540 1210
subst 11740 11742 11715 11757 11758
refl 11736
law 11760
subst 11739 11735 11715 11759 11761
+ 9547 1
= 11763 1154
spec 8598 331 8599
spec 11764 9541 11765
subst 11713 11736 11716 11762 11766
subst 11713 11716 11701 11734 11767
refl 11709
law 11769
subst 11712 11708 11701 11768 11770
+ 9548 1
+ 600 11763
= 11772 11773
spec 4643 9542 4644
spec 11774 9541 11775
subst 11700 11709 11702 11771 11776
subst 11700 11702 8957 11707 11777
+ 9543 415
+ 9548 458
= 11780 11772
refl 11779
law 11782
subst 11781 415 9541 9740 11783
+ 1 458
= 10329 11785
refl 10277
law 11787
subst 11786 416 9543 9668 11788
subst 11697 11779 11698 11784 11789
subst 11697 11698 8957 11778 11790
refl 10279
law 11792
subst 11696 10277 8957 11791 11793
subst 11605 11606 8962 11694 11794
subst 11605 8962 7649 9353 11795
subst 11604 10279 7649 11796 10338
subst 11036 11413 11037 11602 11797
subst 11036 11037 10355 11412 11798
refl 11033
law 11800
subst 11035 10283 10355 11799 11801
+ 1 10335
= 10343 11803
refl 10326
law 11805
subst 11804 363 3767 4161 11806
subst 10345 11033 10356 11802 11807
subst 10345 10356 561 11032 11808
subst 10344 10326 561 11809 11806
+ 533 544
+ 531 11811
+ 530 11812
+ 527 11813
+ 526 11814
+ 524 11815
+ 518 11816
+ 2046 11817
+ 601 10373
+ 599 11819
+ 598 11820
+ 596 11821
+ 595 11822
+ 594 11823
+ 528 11824
+ 2063 11825
= 11826 1
+ 2045 11817
+ 51 11828
+ 2062 11825
+ 51 11830
= 11831 677
= 11830 1
+ 2044 11817
+ 1 11834
+ 2061 11825
+ 5 11836
= 11837 8
= 11836 1
+ 518 557
+ 520 11840
spec 7668 557 7669
+ 2043 11817
+ 520 11843
+ 2060 11825
+ 591 11845
= 11846 697
= 11845 1
+ 518 556
+ 522 11849
spec 7681 556 7682
+ 2042 11817
+ 522 11852
+ 2059 11825
+ 592 11854
= 11855 704
= 11854 1
+ 524 554
+ 518 11858
+ 525 11859
+ 594 10383
+ 528 11861
+ 532 11862
= 11863 1
+ 525 11858
+ 518 11865
+ 532 11861
+ 528 11867
= 11868 690
spec 7704 554 7705
refl 11866
law 11871
subst 11869 11865 556 11870 11872
spec 7712 11858 7713
subst 11864 11866 11849 11873 11874
+ 2041 11817
+ 525 11876
+ 2058 11825
+ 532 11878
= 11879 718
= 11878 1
+ 527 551
+ 526 11882
+ 524 11883
+ 518 11884
+ 528 11885
+ 596 10380
+ 595 11887
+ 594 11888
+ 528 11889
+ 597 11890
= 11891 1
+ 528 11884
+ 518 11893
+ 597 11889
+ 528 11895
= 11896 690
= 11895 1
+ 528 11883
+ 524 11899
+ 597 11888
+ 594 11901
= 11902 711
= 11901 1
+ 528 11882
+ 526 11905
+ 597 11887
+ 595 11907
= 11908 725
spec 7752 551 7753
refl 11906
law 11911
subst 11909 11905 553 11910 11912
spec 7760 11882 7761
subst 11904 11906 554 11913 11914
refl 11900
law 11916
subst 11903 11899 554 11915 11917
spec 7769 11883 7770
subst 11898 11900 11858 11918 11919
refl 11894
law 11921
subst 11897 11893 11858 11920 11922
spec 7778 11884 7779
subst 11892 11894 11859 11923 11924
+ 2040 11817
+ 528 11926
+ 2057 11825
+ 597 11928
= 11929 739
= 11928 1
+ 527 550
+ 526 11932
+ 524 11933
+ 518 11934
+ 529 11935
+ 596 10379
+ 595 11937
+ 594 11938
+ 528 11939
+ 536 11940
= 11941 1
+ 529 11934
+ 518 11943
+ 536 11939
+ 528 11945
= 11946 690
= 11945 1
+ 529 11933
+ 524 11949
+ 536 11938
+ 594 11951
= 11952 711
= 11951 1
+ 529 11932
+ 526 11955
+ 536 11937
+ 595 11957
= 11958 725
spec 7818 550 7819
refl 11956
law 11961
subst 11959 11955 11882 11960 11962
spec 7826 11932 7827
subst 11954 11956 11883 11963 11964
refl 11950
law 11966
subst 11953 11949 11883 11965 11967
spec 7835 11933 7836
subst 11948 11950 11884 11968 11969
refl 11944
law 11971
subst 11947 11943 11884 11970 11972
spec 7844 11934 7845
subst 11942 11944 11885 11973 11974
+ 2039 11817
+ 529 11976
+ 2056 11825
+ 536 11978
= 11979 746
= 11978 1
+ 531 547
+ 530 11982
+ 527 11983
+ 526 11984
+ 524 11985
+ 518 11986
+ 532 11987
+ 599 10376
+ 598 11989
+ 596 11990
+ 595 11991
+ 594 11992
+ 528 11993
+ 600 11994
= 11995 1
+ 532 11986
+ 518 11997
+ 600 11993
+ 528 11999
= 12000 690
= 11999 1
+ 532 11985
+ 524 12003
+ 600 11992
+ 594 12005
= 12006 711
= 12005 1
+ 532 11984
+ 526 12009
+ 600 11991
+ 595 12011
= 12012 725
= 12011 1
+ 532 11983
+ 527 12015
+ 600 11990
+ 596 12017
= 12018 732
= 12017 1
+ 532 11982
+ 530 12021
+ 600 11989
+ 598 12023
= 12024 753
spec 7900 547 7901
refl 12022
law 12027
subst 12025 12021 549 12026 12028
spec 7908 11982 7909
subst 12020 12022 550 12029 12030
refl 12016
law 12032
subst 12019 12015 550 12031 12033
spec 7917 11983 7918
subst 12014 12016 11932 12034 12035
refl 12010
law 12037
subst 12013 12009 11932 12036 12038
spec 7926 11984 7927
subst 12008 12010 11933 12039 12040
refl 12004
law 12042
subst 12007 12003 11933 12041 12043
spec 7935 11985 7936
subst 12002 12004 11934 12044 12045
refl 11998
law 12047
subst 12001 11997 11934 12046 12048
spec 7944 11986 7945
subst 11996 11998 11935 12049 12050
+ 2038 11817
+ 532 12052
+ 2055 11825
+ 600 12054
= 12055 767
= 12054 1
+ 533 545
+ 531 12058
+ 530 12059
+ 527 12060
+ 526 12061
+ 524 12062
+ 518 12063
+ 534 12064
+ 601 10374
+ 599 12066
+ 598 12067
+ 596 12068
+ 595 12069
+ 594 12070
+ 528 12071
+ 602 12072
= 12073 1
+ 534 12063
+ 518 12075
+ 602 12071
+ 528 12077
= 12078 690
= 12077 1
+ 534 12062
+ 524 12081
+ 602 12070
+ 594 12083
= 12084 711
= 12083 1
+ 534 12061
+ 526 12087
+ 602 12069
+ 595 12089
= 12090 725
= 12089 1
+ 534 12060
+ 527 12093
+ 602 12068
+ 596 12095
= 12096 732
= 12095 1
+ 534 12059
+ 530 12099
+ 602 12067
+ 598 12101
= 12102 753
= 12101 1
+ 534 12058
+ 531 12105
+ 602 12066
+ 599 12107
= 12108 760
spec 8008 545 8009
refl 12106
law 12111
subst 12109 12105 547 12110 12112
spec 8016 12058 8017
subst 12104 12106 11982 12113 12114
refl 12100
law 12116
subst 12103 12099 11982 12115 12117
spec 8025 12059 8026
subst 12098 12100 11983 12118 12119
refl 12094
law 12121
subst 12097 12093 11983 12120 12122
spec 8034 12060 8035
subst 12092 12094 11984 12123 12124
refl 12088
law 12126
subst 12091 12087 11984 12125 12127
spec 8043 12061 8044
subst 12086 12088 11985 12128 12129
refl 12082
law 12131
subst 12085 12081 11985 12130 12132
spec 8052 12062 8053
subst 12080 12082 11986 12133 12134
refl 12076
law 12136
subst 12079 12075 11986 12135 12137
spec 8061 12063 8062
subst 12074 12076 11987 12138 12139
+ 535 11817
+ 534 12141
+ 603 11825
+ 602 12143
= 12144 781
= 12143 1
+ 535 11816
+ 518 12147
+ 603 11824
+ 528 12149
= 12150 690
= 12149 1
+ 535 11815
+ 524 12153
+ 603 11823
+ 594 12155
= 12156 711
= 12155 1
+ 535 11814
+ 526 12159
+ 603 11822
+ 595 12161
= 12162 725
= 12161 1
+ 535 11813
+ 527 12165
+ 603 11821
+ 596 12167
= 12168 732
= 12167 1
+ 535 11812
+ 530 12171
+ 603 11820
+ 598 12173
= 12174 753
= 12173 1
+ 535 11811
+ 531 12177
+ 603 11819
+ 599 12179
= 12180 760
spec 8125 544 8126
refl 12178
law 12183
subst 12181 12177 12058 12182 12184
spec 8133 11811 8134
subst 12176 12178 12059 12185 12186
refl 12172
law 12188
subst 12175 12171 12059 12187 12189
spec 8142 11812 8143
subst 12170 12172 12060 12190 12191
refl 12166
law 12193
subst 12169 12165 12060 12192 12194
spec 8151 11813 8152
subst 12164 12166 12061 12195 12196
refl 12160
law 12198
subst 12163 12159 12061 12197 12199
spec 8160 11814 8161
subst 12158 12160 12062 12200 12201
refl 12154
law 12203
subst 12157 12153 12062 12202 12204
spec 8169 11815 8170
subst 12152 12154 12063 12205 12206
refl 12148
law 12208
subst 12151 12147 12063 12207 12209
spec 8178 11816 8179
subst 12146 12148 12064 12210 12211
refl 12142
law 12213
subst 12145 12141 12064 12212 12214
spec 4626 11817 4631
subst 12057 12142 12065 12215 12216
subst 12057 12065 11987 12140 12217
refl 12053
law 12219
subst 12056 12052 11987 12218 12220
spec 4640 11817 4645
subst 11981 12053 11988 12221 12222
subst 11981 11988 11935 12051 12223
refl 11977
law 12225
subst 11980 11976 11935 12224 12226
spec 4654 11817 4659
subst 11931 11977 11936 12227 12228
subst 11931 11936 11885 11975 12229
refl 11927
law 12231
subst 11930 11926 11885 12230 12232
spec 4668 11817 4673
subst 11881 11927 11886 12233 12234
subst 11881 11886 11859 11925 12235
refl 11877
law 12237
subst 11880 11876 11859 12236 12238
spec 4682 11817 4687
subst 11857 11877 11860 12239 12240
subst 11857 11860 11849 11875 12241
refl 11853
law 12243
subst 11856 11852 11849 12242 12244
spec 4696 11817 4701
subst 11848 11853 11850 12245 12246
subst 11848 11850 11840 11851 12247
refl 11844
law 12249
subst 11847 11843 11840 12248 12250
spec 4710 11817 4715
subst 11839 11844 11841 12251 12252
subst 11839 11841 559 11842 12253
refl 11835
law 12255
subst 11838 11834 559 12254 12256
+ 2062 1
+ 5 4708
= 12258 12259
spec 22 2044 7625
spec 12260 11817 12261
subst 11833 11835 560 12257 12262
refl 11829
law 12264
subst 11832 11828 560 12263 12265
+ 51 12258
= 3758 12267
spec 4728 2045 4729
spec 12268 11817 12269
subst 11827 11829 561 12266 12270
+ 2046 10290
+ 2063 10323
= 12273 3758
= 10323 1
+ 2037 566
+ 2054 590
= 12277 1
+ 2036 566
+ 518 12279
+ 2053 590
+ 528 12281
= 12282 690
= 12281 1
+ 2035 566
+ 524 12285
+ 2052 590
+ 594 12287
= 12288 711
= 12287 1
+ 2034 566
+ 526 12291
+ 2051 590
+ 595 12293
= 12294 725
= 12293 1
+ 2033 566
+ 527 12297
+ 2050 590
+ 596 12299
= 12300 732
= 12299 1
+ 2032 566
+ 530 12303
+ 2049 590
+ 598 12305
= 12306 753
= 12305 1
+ 2031 566
+ 531 12309
+ 2048 590
+ 599 12311
= 12312 760
= 12311 1
+ 570 566
+ 533 12315
+ 608 590
+ 601 12317
= 12318 774
= 12317 1
+ 569 566
+ 536 12321
+ 607 590
+ 604 12323
= 12324 790
= 12323 1
+ 568 566
+ 320 12327
+ 606 590
+ 371 12329
= 12330 1117
= 12329 1
+ 567 566
+ 323 12333
+ 605 590
+ 372 12335
= 12336 1119
= 12335 1
+ 316 7443
+ 313 7445
= 12340 1470
refl 12339
law 12342
subst 12341 7443 7082 7493 12343
spec 3589 566 3595
subst 12338 12339 7210 12344 12345
subst 12338 7210 6842 7234 12346
refl 12334
law 12348
subst 12337 12333 6842 12347 12349
spec 3604 566 3610
subst 12332 12334 6969 12350 12351
subst 12332 6969 6612 6978 12352
refl 12328
law 12354
subst 12331 12327 6612 12353 12355
spec 3619 566 3625
subst 12326 12328 6739 12356 12357
subst 12326 6739 543 6748 12358
refl 12322
law 12360
subst 12325 12321 543 12359 12361
spec 3634 566 3640
subst 12320 12322 544 12362 12363
refl 12316
law 12365
subst 12319 12315 544 12364 12366
spec 3649 566 3655
subst 12314 12316 11811 12367 12368
refl 12310
law 12370
subst 12313 12309 11811 12369 12371
spec 3664 566 3670
subst 12308 12310 11812 12372 12373
refl 12304
law 12375
subst 12307 12303 11812 12374 12376
spec 3679 566 3685
subst 12302 12304 11813 12377 12378
refl 12298
law 12380
subst 12301 12297 11813 12379 12381
spec 3694 566 3700
subst 12296 12298 11814 12382 12383
refl 12292
law 12385
subst 12295 12291 11814 12384 12386
spec 3709 566 3715
subst 12290 12292 11815 12387 12388
refl 12286
law 12390
subst 12289 12285 11815 12389 12391
spec 3724 566 3730
subst 12284 12286 11816 12392 12393
refl 12280
law 12395
subst 12283 12279 11816 12394 12396
spec 3739 566 3745
subst 12278 12280 11817 12397 12398
+ 2037 10289
+ 2054 10322
= 12401 3737
= 10322 1
+ 566 0
add0 566
law 12405
+ 566 10288
+ 590 10321
= 12408 2015
= 10321 1
* 6562 0
mul0 6562
law 12412
= 10321 3771
refl 10288
law 12415
subst 12414 327 6562 9964 12416
subst 12410 12411 0 12413 12417
refl 12407
law 12419
subst 12409 10288 0 12418 12420
+ 1 10321
= 10322 12422
= 10320 1
* 566 51
* 590 51
= 12426 1
* 332 51
* 565 51
+ 12428 12429
* 331 51
* 589 51
+ 12431 12432
= 12433 1
+ 332 12429
+ 331 12432
= 12436 792
= 12432 1
* 330 51
+ 12431 12439
* 380 51
* 379 51
+ 12441 12442
= 12443 1
+ 331 12439
+ 380 12442
= 12446 796
= 12442 1
* 328 51
* 329 51
+ 12449 12450
* 377 51
* 378 51
+ 12452 12453
= 12454 1
+ 328 12450
+ 377 12453
= 12457 1472
spec 53 329 349
refl 12456
law 12460
subst 12458 12450 329 12459 12461
+ 1 12453
= 12454 12463
spec 53 328 349
refl 12451
law 12466
subst 12464 12449 328 12465 12467
subst 12455 12456 330 12462 12468
* 379 1
* 377 1
* 378 1
+ 12471 12472
= 12470 12473
* 1988 1
* 1475 1
+ 12476 59
= 12475 12477
all 12478
spec 80 328 349
spec 12479 329 12480
spec 12474 51 12481
subst 12448 12451 330 12469 12482
refl 12445
law 12484
subst 12447 12439 330 12483 12485
+ 1 12442
= 12443 12487
spec 53 331 349
refl 12440
law 12490
subst 12488 12431 331 12489 12491
subst 12444 12445 565 12486 12492
* 589 1
* 380 1
+ 12495 12470
= 12494 12496
* 2003 1
* 1123 1
+ 12499 59
= 12498 12500
all 12501
spec 80 331 349
spec 12502 330 12503
spec 12497 51 12504
subst 12438 12440 565 12493 12505
refl 12435
law 12507
subst 12437 12429 565 12506 12508
+ 1 12432
= 12433 12510
spec 53 332 349
refl 12430
law 12513
subst 12511 12428 332 12512 12514
subst 12434 12435 566 12509 12515
* 590 1
+ 6180 12494
= 12517 12518
* 2018 1
+ 12495 59
= 12520 12521
all 12522
spec 80 332 349
spec 12523 565 12524
spec 12519 51 12525
subst 12427 12430 566 12516 12526
= 10320 52
refl 10287
law 12529
subst 12528 334 566 6554 12530
subst 12424 12425 566 12527 12531
refl 10289
law 12533
subst 12423 10287 566 12532 12534
subst 12403 12407 12404 12421 12535
subst 12403 12404 566 12406 12536
refl 12400
law 12538
subst 12402 10289 566 12537 12539
+ 1 10322
= 10323 12541
= 10319 1
+ 5210 10285
+ 5219 10318
= 12545 5632
= 10318 1
+ 5646 5644
+ 5651 5649
= 12549 1
+ 5645 5644
+ 518 12551
+ 5650 5649
+ 528 12553
= 12554 690
= 12553 1
+ 526 567
+ 524 12557
+ 527 12558
+ 595 605
+ 594 12560
+ 596 12561
= 12562 1
+ 527 12557
+ 524 12564
+ 596 12560
+ 594 12566
= 12567 711
+ 596 725
= 12569 4068
spec 2311 526 2312
spec 12570 567 12571
refl 12565
law 12573
subst 12568 12564 5212 12572 12574
spec 3837 12557 3838
subst 12563 12565 5213 12575 12576
+ 316 5644
+ 527 12578
+ 313 5649
+ 596 12580
= 12581 732
= 12580 1
+ 316 5643
+ 524 12584
+ 313 5648
+ 594 12586
= 12587 711
spec 7310 313 7311
refl 12585
law 12590
subst 12588 12584 12557 12589 12591
spec 7324 5643 7325
subst 12583 12585 12558 12592 12593
refl 12579
law 12595
subst 12582 12578 12558 12594 12596
+ 5650 1
= 12598 7300
spec 3698 316 3699
spec 12599 5644 12600
subst 12556 12579 12559 12597 12601
subst 12556 12559 5213 12577 12602
refl 12552
law 12604
subst 12555 12551 5213 12603 12605
+ 5651 1
+ 528 12598
= 12607 12608
spec 3743 5645 3744
spec 12609 5644 12610
subst 12550 12552 5214 12606 12611
+ 5646 403
+ 5651 502
= 12614 12607
refl 12613
law 12616
subst 12615 403 5644 6030 12617
+ 1 502
= 10318 12619
refl 10285
law 12621
subst 12620 408 5646 5883 12622
subst 12547 12613 12548 12618 12623
subst 12547 12548 5214 12612 12624
refl 12544
law 12626
subst 12546 10285 5214 12625 12627
+ 1 10318
= 10319 12629
= 10317 1
+ 6045 6043
+ 6050 6048
= 12633 1
+ 530 5208
+ 531 12635
+ 599 753
= 12637 3910
spec 2541 530 2542
spec 12638 5208 12639
+ 6044 6043
+ 531 12641
+ 6049 6048
+ 599 12643
= 12644 760
= 12643 1
+ 533 324
+ 530 12647
+ 536 12648
+ 601 373
+ 598 12650
+ 604 12651
= 12652 1
+ 536 12647
+ 530 12654
+ 604 12650
+ 598 12656
= 12657 753
+ 604 774
= 12659 10968
spec 2830 533 2831
spec 12660 324 12661
refl 12655
law 12663
subst 12658 12654 5208 12662 12664
+ 604 753
+ 598 790
= 12666 12667
spec 2830 530 2831
spec 12668 12647 12669
subst 12653 12655 12635 12665 12670
+ 323 6043
+ 536 12672
+ 372 6048
+ 604 12674
= 12675 790
= 12674 1
+ 323 6042
+ 530 12678
+ 372 6047
+ 598 12680
= 12681 753
= 12680 1
+ 323 320
+ 533 12684
+ 372 371
+ 601 12686
= 12687 774
+ 1 372
= 1119 12689
spec 15 323 349
spec 12690 320 12691
refl 12685
law 12693
subst 12688 12684 324 12692 12694
spec 7003 320 7004
subst 12683 12685 12647 12695 12696
refl 12679
law 12698
subst 12682 12678 12647 12697 12699
spec 7026 6042 7027
subst 12677 12679 12648 12700 12701
refl 12673
law 12703
subst 12676 12672 12648 12702 12704
+ 6049 1
= 12706 6983
spec 3638 323 3639
spec 12707 6043 12708
subst 12646 12673 12649 12705 12709
subst 12646 12649 12635 12671 12710
refl 12642
law 12712
subst 12645 12641 12635 12711 12713
+ 6050 1
+ 599 12706
= 12715 12716
spec 3668 6044 3669
spec 12717 6043 12718
subst 12634 12642 12636 12714 12719
subst 12634 12636 5210 12640 12720
+ 6045 392
+ 6050 499
= 12723 12715
refl 12722
law 12725
subst 12724 392 6043 6465 12726
+ 1 499
= 10317 12728
refl 10284
law 12730
subst 12729 397 6045 6290 12731
subst 12631 12722 12632 12727 12732
subst 12631 12632 5210 12721 12733
refl 10286
law 12735
subst 12630 10284 5210 12734 12736
subst 12543 12544 5215 12628 12737
subst 12543 5215 2037 5638 12738
refl 10290
law 12740
subst 12542 10286 2037 12739 12741
subst 12275 12400 12276 12540 12742
subst 12275 12276 11817 12399 12743
refl 12272
law 12745
subst 12274 10290 11817 12744 12746
+ 1 10323
= 10324 12748
refl 10292
law 12750
subst 12749 360 2046 5191 12751
subst 10325 12272 11818 12747 12752
subst 10325 11818 561 12271 12753
subst 10325 561 10326 11810 12754
subst 10325 10326 10293 10342 12755
mp 10294 10316 12756
intro 12757
+ 52 10333
+ 10331 12759
+ 10320 3771
+ 10319 12761
= 12760 12762
= 1 430
subst 12764 327 334 349 9962
+ 4028 467
+ 10329 12766
+ 10320 10333
+ 12767 12768
+ 503 4018
+ 10317 12770
+ 12771 12768
= 12769 12772
+ 5867 458
+ 503 467
+ 12774 12775
+ 12776 12768
+ 500 5858
+ 12778 12775
+ 12779 12768
= 12777 12780
+ 397 415
+ 408 418
+ 12782 12783
+ 10287 10281
+ 12784 12785
refl 12786
law 12787
subst 12781 396 391 10000 12788
subst 12773 407 402 9990 12789
subst 12763 334 327 12765 12790
mp 10291 12758 12791
mp 364 10276 12792
intro 12793
mp 10275 349 12794
intro 12795
gen 12796
mp 337 349 12797
intro 12798
dne 12799
mp 367 10270 12800
intro 12801
mp 347 10252 12802
intro 12803
intro 12804
intro 12805
intro 12806
intro 12807
gen 12808
gen 12809
gen 12810
gen 12811
gen 12812
gen 12813
gen 12814
gen 12815
gen 12816
gen 12817
gen 12818
gen 12819
intro 12820
* 127 112
+ 12822 399
s 12823
+ 12824 1
* 318 112
+ 12826 133
= 12825 12827
imp 12828 89
all 12829
imp 12830 89
= 157 112
imp 12832 89
all 12833
* 318 127
+ 12835 468
s 12836
+ 12837 1
* 321 127
+ 12839 12826
= 12838 12840
imp 12841 89
all 12842
imp 12843 89
+ 8 59
+ 12824 12845
= 12846 12827
spec 12842 12845 349
+ 12835 235
s 12849
+ 18 69
+ 12850 12851
* 1 127
+ 12853 12826
= 12852 12854
s 127
+ 12856 5
s 318
+ 12858 17
= 1 12859
refl 12857
law 12861
subst 12860 12857 318 349 12862
subst 10216 318 12857 12863 10225
* 12859 112
+ 3967 12865
s 12866
+ 12867 12851
* 12859 1
+ 12869 12826
= 12868 12870
= 1 127
+ 245 5
= 1 12873
refl 157
law 12875
subst 12874 157 112 349 12876
refl 112
law 12878
subst 12872 112 157 12877 12879
* 318 12873
+ 12881 12865
s 12882
+ 12883 12851
= 12884 1
+ 251 127
+ 251 12886
+ 17 12887
+ 236 12888
+ 5 12889
+ 12853 12890
+ 64 12891
+ 1 12892
+ 51 12893
* 12857 157
+ 12895 133
* 12859 12873
+ 12897 12826
= 1 12898
= 12898 1
+ 17 12886
+ 236 12901
+ 5 12902
+ 12853 12903
+ 64 12904
+ 1 12905
+ 51 12906
+ 12907 251
* 112 318
+ 12909 318
+ 112 12910
+ 255 12911
+ 17 12912
+ 5727 12913
+ 236 12914
+ 5 12915
+ 51 12916
+ 12917 12909
= 12918 1
+ 12906 251
+ 51 12920
+ 12916 12909
+ 51 12922
= 12923 677
= 12922 1
+ 12905 251
+ 1 12926
+ 12915 12909
+ 5 12928
= 12929 8
= 12928 1
+ 12904 251
+ 64 12932
+ 12914 12909
+ 236 12934
+ 236 1
= 12935 12936
= 12934 1
+ 12903 251
+ 12853 12939
+ 12913 12909
+ 5727 12941
+ 5727 1
= 12942 12943
= 12941 1
+ 12902 251
+ 5 12946
+ 12912 12909
+ 17 12948
= 12949 25
= 12948 1
+ 12901 251
+ 236 12952
+ 12911 12909
+ 255 12954
+ 255 1
= 12955 12956
= 12954 1
+ 12886 251
+ 17 12959
+ 12910 12909
+ 112 12961
= 12962 113
= 12961 1
+ 127 251
+ 251 12965
+ 318 12909
+ 12909 12967
+ 12909 1
= 12968 12969
spec 4043 251 4044
refl 12966
law 12972
subst 12970 12965 12886 12971 12973
+ 12910 1
+ 12909 4041
= 12975 12976
* 127 321
+ 12978 5
+ 12979 1
+ 12978 8
= 12980 12981
all 12982
spec 23 251 349
spec 12983 127 12984
spec 12977 251 12985
subst 12964 12966 12887 12974 12986
refl 12960
law 12988
subst 12963 12959 12887 12987 12989
+ 12911 1
+ 112 12975
= 12991 12992
+ 339 1
+ 127 8
= 12994 12995
all 12996
spec 23 17 349
spec 12997 12886 12998
spec 12993 251 12999
subst 12958 12960 12888 12990 13000
refl 12953
law 13002
subst 12957 12952 12888 13001 13003
+ 12912 1
+ 255 12991
= 13005 13006
* 112 127
+ 13008 5
+ 13009 1
+ 13008 8
= 13010 13011
all 13012
spec 23 236 349
spec 13013 12901 13014
spec 13007 251 13015
subst 12951 12953 12889 13004 13016
refl 12947
law 13018
subst 12950 12946 12889 13017 13019
+ 12913 1
+ 17 13005
= 13021 13022
+ 112 8
= 147 13024
all 13025
spec 23 5 349
spec 13026 12902 13027
spec 13023 251 13028
subst 12945 12947 12890 13020 13029
refl 12940
law 13031
subst 12944 12939 12890 13030 13032
+ 12914 1
+ 5727 13021
= 13034 13035
+ 5728 5
+ 13037 1
+ 5728 8
= 13038 13039
all 13040
spec 23 12853 349
spec 13041 12903 13042
spec 13036 251 13043
subst 12938 12940 12891 13033 13044
refl 12933
law 13046
subst 12937 12932 12891 13045 13047
+ 12915 1
+ 236 13034
= 13049 13050
+ 255 5
+ 13052 1
+ 255 8
= 13053 13054
all 13055
spec 23 64 349
spec 13056 12904 13057
spec 13051 251 13058
subst 12931 12933 12892 13048 13059
refl 12927
law 13061
subst 12930 12926 12892 13060 13062
+ 12916 1
+ 5 13049
= 13064 13065
spec 22 12905 7625
spec 13066 251 13067
subst 12925 12927 12893 13063 13068
refl 12921
law 13070
subst 12924 12920 12893 13069 13071
+ 12917 1
+ 51 13064
= 13073 13074
spec 4728 12906 4729
spec 13075 251 13076
subst 12919 12921 12894 13072 13077
+ 12907 133
+ 12917 12826
= 13080 13073
* 1 318
= 3967 13082
spec 66 127 349
spec 13083 17 13084
refl 13079
law 13086
subst 13081 133 251 13085 13087
+ 1 12826
= 12898 13089
= 12897 1
+ 51 3940
+ 51 42
* 13092 13093
+ 51 3943
+ 5 112
+ 51 13096
* 13095 13097
= 13098 1
+ 236 12886
+ 5 13100
+ 12853 13101
+ 64 13102
+ 13093 13103
+ 255 12910
+ 17 13105
+ 5727 13106
+ 236 13107
+ 13097 13108
= 13109 1
+ 42 13103
+ 51 13111
+ 13096 13108
+ 51 13113
= 13114 677
= 13113 1
+ 17 13103
+ 1 13117
+ 112 13108
+ 5 13119
= 13120 8
= 13119 1
+ 17 13102
+ 64 13123
+ 112 13107
+ 236 13125
= 13126 12936
= 13125 1
+ 17 13101
+ 12853 13129
+ 112 13106
+ 5727 13131
= 13132 12943
= 13131 1
+ 17 13100
+ 5 13135
+ 112 13105
+ 17 13137
= 13138 25
+ 112 12956
+ 255 113
= 13140 13141
+ 5 128
= 12995 13143
all 13144
spec 34 17 349
spec 13145 236 13146
spec 13142 12886 13147
refl 13136
law 13149
subst 13139 13135 12902 13148 13150
+ 112 25
+ 17 113
= 13152 13153
spec 13145 5 13146
spec 13154 13100 13155
subst 13134 13136 12903 13151 13156
refl 13130
law 13158
subst 13133 13129 12903 13157 13159
+ 112 12943
+ 5727 113
= 13161 13162
spec 13145 12853 13146
spec 13163 13101 13164
subst 13128 13130 12904 13160 13165
refl 13124
law 13167
subst 13127 13123 12904 13166 13168
+ 112 12936
+ 236 113
= 13170 13171
spec 13145 64 13146
spec 13172 13102 13173
subst 13122 13124 12905 13169 13174
refl 13118
law 13176
subst 13121 13117 12905 13175 13177
+ 13096 1
+ 5 113
= 13179 13180
spec 22 17 7625
spec 13181 13103 13182
subst 13116 13118 12906 13178 13183
refl 13112
law 13185
subst 13115 13111 12906 13184 13186
+ 13097 1
+ 51 13179
= 13188 13189
spec 4728 42 4729
spec 13190 13103 13191
subst 13110 13112 12907 13187 13192
* 51 13093
* 3940 13093
+ 13194 13195
* 51 13097
* 3943 13097
+ 13197 13198
= 13199 1
+ 13093 13195
+ 13097 13198
= 13202 13188
= 13198 1
+ 5 236
+ 64 13205
+ 12853 12886
+ 13206 13207
+ 17 255
+ 236 13209
+ 5727 12910
+ 13210 13211
= 13212 1
+ 13205 13207
+ 64 13214
+ 13209 13211
+ 236 13216
= 13217 12936
= 13216 1
+ 12853 13100
+ 5 13220
+ 17 12943
+ 5727 25
= 13222 13223
= 13024 13180
all 13225
spec 34 5 349
spec 13226 12853 13227
spec 13224 13100 13228
+ 236 13207
+ 5 13230
+ 255 13211
+ 17 13232
= 13233 25
+ 255 12943
+ 5727 12956
= 13235 13236
+ 13008 1
+ 5 13238
= 13011 13239
all 13240
spec 34 236 349
spec 13241 12853 13242
spec 13237 12886 13243
refl 13231
law 13245
subst 13234 13230 13220 13244 13246
+ 13209 1
+ 17 12956
= 13248 13249
spec 13026 236 13027
spec 13250 13207 13251
subst 13219 13231 13221 13247 13252
subst 13219 13221 13102 13229 13253
refl 13215
law 13255
subst 13218 13214 13102 13254 13256
+ 13210 1
+ 236 13248
= 13258 13259
spec 13056 13205 13057
spec 13260 13207 13261
subst 13213 13215 13103 13257 13262
* 5 13093
* 127 13093
+ 13264 13265
* 17 13097
* 318 13097
+ 13267 13268
= 13269 1
+ 13206 13265
+ 13210 13268
= 13272 13258
= 13268 1
+ 12853 251
+ 127 13275
+ 5727 12909
+ 318 13277
= 13278 1
+ 12853 12965
+ 5727 12967
= 13281 12943
refl 13280
law 13283
subst 13282 12965 12886 12971 13284
+ 318 12943
+ 5727 4041
= 13286 13287
+ 321 8
+ 321 1
+ 5 13290
= 13289 13291
all 13292
spec 34 127 349
spec 13293 12853 13294
spec 13288 251 13295
subst 13279 13280 13207 13285 13296
* 127 51
* 127 42
+ 13298 13299
* 318 51
* 318 13096
+ 13301 13302
= 13303 1
+ 127 13299
+ 318 13302
= 13306 4041
= 13302 1
+ 4084 133
+ 405 12826
= 13310 1
+ 12853 133
+ 5727 12826
= 13313 12943
refl 13312
law 13315
subst 13314 133 251 13085 13316
= 13310 13089
spec 13083 1 13084
refl 13309
law 13320
subst 13318 4084 12853 13319 13321
subst 13311 13312 13275 13317 13322
spec 3974 1 3975
spec 4089 17 13324
subst 13308 13309 13275 13323 13325
refl 13305
law 13327
subst 13307 13299 13275 13326 13328
+ 1 13302
= 13303 13330
spec 53 127 349
refl 13300
law 13333
subst 13331 13298 127 13332 13334
subst 13304 13305 13276 13329 13335
* 318 677
+ 13301 3967
= 13337 13338
spec 3974 51 3975
spec 13339 42 13340
subst 13274 13300 13276 13336 13341
subst 13274 13276 13207 13297 13342
refl 13271
law 13344
subst 13273 13265 13207 13343 13345
+ 1 13268
= 13269 13347
= 13267 1
+ 64 236
+ 5 13350
+ 17 12936
+ 236 25
= 13352 13353
spec 13226 64 13227
spec 13354 236 13355
* 5 42
+ 4187 13357
* 17 51
* 17 13096
+ 13359 13360
= 13361 1
+ 5 13357
+ 17 13360
= 13364 25
= 13360 1
+ 59 236
+ 69 255
+ 1 255
= 13368 13369
= 70 233
spec 66 5 349
spec 13371 1 13372
refl 13367
law 13374
subst 13370 59 64 13373 13375
spec 3990 1 3991
spec 72 17 13377
subst 13366 13367 13350 13376 13378
refl 13363
law 13380
subst 13365 13357 13350 13379 13381
+ 1 13360
= 13361 13383
spec 53 5 349
refl 13358
law 13386
subst 13384 4187 5 13385 13387
subst 13362 13363 13351 13382 13388
* 17 677
+ 13359 70
= 13390 13391
spec 3990 51 3991
spec 13392 42 13393
subst 13349 13358 13351 13389 13394
subst 13349 13351 13206 13356 13395
refl 13266
law 13397
subst 13348 13264 13206 13396 13398
subst 13270 13271 13208 13346 13399
spec 4000 13093 4006
subst 13204 13266 13208 13400 13401
subst 13204 13208 13103 13263 13402
refl 13201
law 13404
subst 13203 13195 13103 13403 13405
+ 1 13198
= 13199 13407
= 13197 1
* 51 42
+ 4175 13410
* 51 13096
+ 4175 13412
= 13413 1
+ 51 13410
+ 51 13412
= 13416 677
= 13412 1
* 51 17
+ 55 13419
* 51 5
* 51 112
+ 13421 13422
= 13423 1
+ 1 13419
+ 5 13422
= 13426 8
spec 56 17 349
refl 13425
law 13429
subst 13427 13419 17 13428 13430
+ 1 13422
= 13423 13432
spec 56 1 349
refl 13420
law 13435
subst 13433 55 1 13434 13436
subst 13424 13425 42 13431 13437
* 51 8
+ 13421 55
= 13439 13440
all 13441
spec 74 51 349
spec 13442 1 13443
spec 13441 17 13444
subst 13418 13420 42 13438 13445
refl 13415
law 13447
subst 13417 13410 42 13446 13448
+ 1 13412
= 13413 13450
refl 13411
law 13452
subst 13451 4175 51 4466 13453
subst 13414 13415 13093 13449 13454
* 51 677
+ 4175 55
= 13456 13457
spec 13442 51 13443
spec 13458 42 13459
subst 13409 13411 13093 13455 13460
refl 13196
law 13462
subst 13408 13194 13093 13461 13463
subst 13200 13201 13104 13406 13464
* 13095 1
+ 55 3998
= 13466 13467
spec 4478 3940 4479
spec 13468 13093 13469
subst 13099 13196 13104 13465 13470
subst 13099 13104 12907 13193 13471
* 13092 157
* 13095 12873
= 13474 13466
= 12873 1
+ 51 17
+ 13477 1
+ 51 112
+ 13479 5
= 13480 1
+ 51 25
+ 51 146
= 13483 677
+ 1 112
= 113 13485
spec 15 17 349
spec 13486 1 13487
refl 13482
law 13489
subst 13484 25 42 13488 13490
+ 13479 1
+ 51 113
= 13492 13493
spec 4728 17 4729
spec 13494 1 13495
subst 13481 13482 13093 13491 13496
= 12873 13
= 245 1
+ 17 51
spec 13486 51 13487
+ 112 51
= 1 13502
= 13502 1
+ 17 0
s 13505
+ 112 0
s 13507
= 13508 181
add0 17
law 13510
refl 13506
law 13512
subst 13509 13505 17 13511 13513
addS 17 0
law 13515
subst 13504 13506 156 13514 13516
refl 13500
law 13518
subst 13503 13500 156 13517 13519
subst 13499 13500 13477 13501 13520
subst 13498 156 13477 13521 12876
subst 13476 13478 13093 13497 13522
refl 13473
law 13524
subst 13475 157 13093 13523 13525
* 1 12873
= 12897 13527
= 12859 1
+ 51 127
+ 13530 5
+ 51 318
+ 13532 17
= 13533 1
+ 51 339
+ 51 480
= 13536 677
refl 13535
law 13538
subst 13537 339 3940 4045 13539
+ 13532 1
+ 51 4041
= 13541 13542
spec 4728 127 4729
spec 13543 5 13544
subst 13534 13535 13092 13540 13545
= 12859 42
= 12858 1
+ 127 51
spec 4043 51 4044
+ 318 51
= 1 13551
= 13551 1
s 10234
s 10215
= 13555 181
refl 13554
law 13557
subst 13556 10234 127 10238 13558
addS 127 0
law 13560
subst 13553 13554 12856 13559 13561
refl 13549
law 13563
subst 13552 13549 12856 13562 13564
subst 13548 13549 13530 13550 13565
subst 13547 12856 13530 13566 12862
subst 13529 13531 13092 13546 13567
refl 12895
law 13569
subst 13528 12857 13092 13568 13570
subst 13091 13473 13094 13526 13571
subst 13091 13094 12907 13472 13572
refl 12896
law 13574
subst 13090 12895 12907 13573 13575
subst 12900 13079 12908 13088 13576
subst 12900 12908 12894 13078 13577
subst 12899 12896 12894 13578 13575
+ 12853 12889
+ 51 13580
+ 64 5
+ 1 13582
+ 13581 13583
+ 12909 12910
+ 112 13585
+ 255 13586
+ 5727 13587
+ 51 13588
+ 236 17
+ 5 13590
+ 13589 13591
= 13592 1
+ 13580 13583
+ 51 13594
+ 13588 13591
+ 51 13596
= 13597 677
= 13596 1
+ 64 12890
+ 1 13600
+ 12853 13601
+ 17 13587
+ 236 13603
+ 5 13604
+ 5727 13605
= 13606 1
+ 12853 13600
+ 1 13608
+ 5727 13604
+ 5 13610
= 13611 8
+ 5727 12936
+ 236 12943
= 13613 13614
+ 5 5825
= 13039 13616
all 13617
spec 34 12853 349
spec 13618 64 13619
spec 13615 12890 13620
refl 13609
law 13622
subst 13612 13608 12892 13621 13623
+ 5727 8
+ 5 12943
= 13625 13626
spec 13618 1 13619
spec 13627 13600 13628
subst 13607 13609 12893 13624 13629
+ 12889 13583
+ 12853 13631
+ 13587 13591
+ 5727 13633
= 13634 12943
= 13633 1
+ 5 12888
+ 64 13637
+ 1 13638
+ 236 13639
+ 17 13586
+ 236 13641
+ 5 13642
+ 255 13643
= 13644 1
+ 236 13638
+ 1 13646
+ 255 13642
+ 5 13648
= 13649 8
= 13648 1
+ 236 13637
+ 64 13652
+ 255 13641
+ 236 13654
= 13655 12936
+ 255 25
= 13657 13249
spec 13241 5 13242
spec 13658 12888 13659
refl 13653
law 13661
subst 13656 13652 12890 13660 13662
+ 255 12936
+ 236 12956
= 13664 13665
spec 13241 64 13242
spec 13666 13637 13667
subst 13651 13653 13600 13663 13668
refl 13647
law 13670
subst 13650 13646 13600 13669 13671
+ 5 12956
= 13054 13673
spec 13241 1 13242
spec 13674 13638 13675
subst 13645 13647 13601 13672 13676
+ 12888 13583
+ 236 13678
+ 13586 13591
+ 255 13680
= 13681 12956
= 13680 1
+ 5 12887
+ 64 13684
+ 1 13685
+ 17 13686
+ 17 13585
+ 236 13688
+ 5 13689
+ 112 13690
= 13691 1
+ 17 13685
+ 1 13693
+ 112 13689
+ 5 13695
= 13696 8
= 13695 1
+ 17 13684
+ 64 13699
+ 112 13688
+ 236 13701
= 13702 12936
spec 13154 12887 13155
refl 13700
law 13705
subst 13703 13699 13637 13704 13706
spec 13172 13684 13173
subst 13698 13700 13638 13707 13708
refl 13694
law 13710
subst 13697 13693 13638 13709 13711
spec 13145 1 13146
spec 13225 13685 13713
subst 13692 13694 13639 13712 13714
+ 12887 13583
+ 17 13716
+ 13585 13591
+ 112 13718
= 13719 113
= 13718 1
+ 5 12886
+ 64 13722
+ 1 13723
+ 251 13724
+ 17 12910
+ 236 13726
+ 5 13727
+ 12909 13728
= 13729 1
+ 251 13723
+ 1 13731
+ 12909 13727
+ 5 13733
= 13734 8
= 13733 1
+ 251 13722
+ 64 13737
+ 12909 13726
+ 236 13739
= 13740 12936
+ 12909 25
+ 17 12969
= 13742 13743
+ 12978 1
+ 5 13745
= 12981 13746
all 13747
spec 34 251 349
spec 13748 5 13749
spec 13744 12886 13750
refl 13738
law 13752
subst 13741 13737 13684 13751 13753
+ 12909 12936
+ 236 12969
= 13755 13756
spec 13748 64 13749
spec 13757 13722 13758
subst 13736 13738 13685 13754 13759
refl 13732
law 13761
subst 13735 13731 13685 13760 13762
+ 12909 8
+ 5 12969
= 13764 13765
spec 13748 1 13749
spec 13766 13723 13767
subst 13730 13732 13686 13763 13768
+ 12886 13583
+ 251 13770
+ 12910 13591
+ 12909 13772
= 13773 12969
= 13772 1
+ 64 3940
+ 1 13776
+ 251 13777
+ 236 3943
+ 5 13779
+ 12909 13780
= 13781 1
+ 251 13776
+ 1 13783
+ 12909 13779
+ 5 13785
= 13786 8
= 13785 1
+ 251 3940
+ 64 13789
+ 12909 3943
+ 236 13791
= 13792 12936
spec 13744 127 13750
refl 13790
law 13795
subst 13793 13789 13722 13794 13796
spec 13757 3940 13758
subst 13788 13790 13723 13797 13798
refl 13784
law 13800
subst 13787 13783 13723 13799 13801
spec 13766 13776 13767
subst 13782 13784 13724 13802 13803
+ 127 13583
+ 251 13805
+ 318 13591
+ 12909 13807
= 13808 12969
= 13807 1
+ 127 13582
+ 1 13811
+ 318 13590
+ 5 13813
= 13814 8
= 13813 1
+ 64 339
+ 236 480
= 13818 12936
refl 13817
law 13820
subst 13819 339 3940 4045 13821
+ 318 12936
+ 236 4041
= 13823 13824
spec 13293 64 13294
spec 13825 5 13826
subst 13816 13817 13776 13822 13827
refl 13812
law 13829
subst 13815 13811 13776 13828 13830
+ 318 8
+ 5 4041
= 13832 13833
spec 13293 1 13294
spec 13834 13582 13835
subst 13810 13812 13777 13831 13836
refl 13806
law 13838
subst 13809 13805 13777 13837 13839
spec 12977 13583 12985
subst 13775 13806 13778 13840 13841
subst 13775 13778 13724 13804 13842
refl 13771
law 13844
subst 13774 13770 13724 13843 13845
+ 13585 1
+ 12909 12975
= 13847 13848
spec 12983 12886 12984
spec 13849 13583 13850
subst 13721 13771 13725 13846 13851
subst 13721 13725 13686 13769 13852
refl 13717
law 13854
subst 13720 13716 13686 13853 13855
+ 13586 1
+ 112 13847
= 13857 13858
spec 12997 12887 12998
spec 13859 13583 13860
subst 13683 13717 13687 13856 13861
subst 13683 13687 13639 13715 13862
refl 13679
law 13864
subst 13682 13678 13639 13863 13865
+ 13587 1
+ 255 13857
= 13867 13868
spec 13013 12888 13014
spec 13869 13583 13870
subst 13636 13679 13640 13866 13871
subst 13636 13640 13601 13677 13872
refl 13632
law 13874
subst 13635 13631 13601 13873 13875
+ 13588 1
+ 5727 13867
= 13877 13878
spec 13041 12889 13042
spec 13879 13583 13880
subst 13599 13632 13602 13876 13881
subst 13599 13602 12893 13630 13882
refl 13595
law 13884
subst 13598 13594 12893 13883 13885
+ 13589 1
+ 51 13877
= 13887 13888
spec 4728 13580 4729
spec 13889 13583 13890
subst 13593 13595 12894 13886 13891
+ 13581 12845
+ 13589 12851
= 13894 13887
= 12851 1
+ 13 64
+ 5 17
+ 13898 236
= 13899 1
+ 5 64
+ 1 13901
+ 17 236
+ 5 13903
= 13904 8
= 25 42
spec 15 5 349
spec 13906 64 13907
refl 13902
law 13909
subst 13905 13901 13582 13908 13910
+ 13898 1
= 13912 31
spec 22 5 7625
spec 13913 64 13914
subst 13900 13902 13583 13911 13915
+ 13 59
+ 13898 69
= 13918 13912
refl 13917
law 13920
subst 13919 59 64 13373 13921
+ 1 69
= 12851 13923
spec 13906 1 13907
refl 12845
law 13926
subst 13924 8 13 13925 13927
subst 13896 13917 13897 13922 13928
subst 13896 13897 13583 13916 13929
refl 13893
law 13931
subst 13895 12845 13583 13930 13932
+ 1 12851
= 12884 13934
* 127 157
* 12857 17
+ 13936 13937
s 13938
= 12883 1
+ 13580 51
+ 13588 51
= 13942 1
+ 51 12889
+ 12853 13944
+ 5727 677
+ 51 12943
= 13946 13947
spec 13618 51 13619
spec 13948 12889 13949
+ 12889 51
+ 12853 13951
+ 13587 51
+ 5727 13953
= 13954 12943
= 13953 1
+ 51 12888
+ 236 13957
+ 255 677
+ 51 12956
= 13959 13960
spec 13241 51 13242
spec 13961 12888 13962
+ 12888 51
+ 236 13964
+ 13586 51
+ 255 13966
= 13967 12956
= 13966 1
+ 51 12887
+ 17 13970
+ 112 677
= 13972 13493
spec 13145 51 13146
spec 13973 12887 13974
+ 12887 51
+ 17 13976
+ 13585 51
+ 112 13978
= 13979 113
= 13978 1
+ 51 12886
+ 251 13982
+ 12909 677
+ 51 12969
= 13984 13985
spec 13748 51 13749
spec 13986 12886 13987
+ 12886 51
+ 251 13989
+ 12910 51
+ 12909 13991
= 13992 12969
= 13991 1
+ 251 13530
spec 13986 127 13987
+ 251 13549
+ 12909 13551
= 13998 12969
refl 13997
law 14000
subst 13999 13549 13530 13550 14001
spec 12977 51 12985
subst 13994 13997 13995 14002 14003
subst 13994 13995 13982 13996 14004
refl 13990
law 14006
subst 13993 13989 13982 14005 14007
spec 13849 51 13850
subst 13981 13990 13983 14008 14009
subst 13981 13983 13970 13988 14010
refl 13977
law 14012
subst 13980 13976 13970 14011 14013
spec 13859 51 13860
subst 13969 13977 13971 14014 14015
subst 13969 13971 13957 13975 14016
refl 13965
law 14018
subst 13968 13964 13957 14017 14019
spec 13869 51 13870
subst 13956 13965 13958 14020 14021
subst 13956 13958 13944 13963 14022
refl 13952
law 14024
subst 13955 13951 13944 14023 14025
spec 13879 51 13880
subst 13943 13952 13945 14026 14027
subst 13943 13945 13581 13950 14028
s 13580
= 1 13942
+ 13580 0
s 14032
+ 13588 0
s 14034
= 14035 181
add0 13580
law 14037
refl 14033
law 14039
subst 14036 14032 13580 14038 14040
addS 13580 0
law 14042
subst 13943 14033 14030 14041 14043
refl 13941
law 14045
subst 14031 13941 14030 14044 14046
= 12883 181
= 12882 1
+ 17 251
+ 236 14050
+ 13207 14051
+ 112 12909
+ 255 14053
+ 13211 14054
= 14055 1
+ 12886 14051
+ 12853 14057
+ 12910 14054
+ 5727 14059
= 14060 12943
= 14059 1
+ 251 12902
+ 12909 12912
= 14064 1
+ 251 12901
+ 236 14066
+ 12909 12911
+ 255 14068
= 14069 12956
+ 12909 113
+ 112 12969
= 14071 14072
spec 13748 17 13749
spec 14073 12886 14074
refl 14067
law 14076
subst 14070 14066 12888 14075 14077
+ 12909 12956
+ 255 12969
= 14079 14080
spec 13748 236 13749
spec 14081 12901 14082
subst 14065 14067 12889 14078 14083
+ 127 14051
+ 251 14085
+ 318 14054
+ 12909 14087
= 14088 12969
= 14087 1
+ 127 14050
+ 236 14091
+ 318 14053
+ 255 14093
= 14094 12956
= 14093 1
+ 17 12965
+ 112 12967
= 14098 113
refl 14097
law 14100
subst 14099 12965 12886 12971 14101
+ 318 113
+ 112 4041
= 14103 14104
spec 13293 17 13294
spec 14105 251 14106
subst 14096 14097 12901 14102 14107
refl 14092
law 14109
subst 14095 14091 12901 14108 14110
+ 318 12956
+ 255 4041
= 14112 14113
spec 13293 236 13294
spec 14114 14050 14115
subst 14090 14092 12902 14111 14116
refl 14086
law 14118
subst 14089 14085 12902 14117 14119
spec 12977 14051 12985
subst 14062 14086 14063 14120 14121
subst 14062 14063 12889 14084 14122
refl 14058
law 14124
subst 14061 14057 12889 14123 14125
+ 13211 1
+ 5727 12975
= 14127 14128
spec 13041 12886 13042
spec 14129 14051 14130
subst 14056 14058 13580 14126 14131
+ 13207 13937
+ 13211 12865
= 14134 14127
= 12865 1
* 13092 17
* 13095 112
= 14138 1
+ 236 251
+ 17 14140
spec 13142 251 13147
* 3940 17
+ 13419 14143
* 3943 112
+ 13422 14145
= 14146 1
+ 17 14143
+ 112 14145
= 14149 113
= 14145 1
+ 236 133
+ 255 12826
= 14153 12956
refl 14152
law 14155
subst 14154 133 251 13085 14156
spec 4000 17 4006
subst 14151 14152 14140 14157 14158
refl 14148
law 14160
subst 14150 14143 14140 14159 14161
+ 1 14145
= 14146 14163
refl 14144
law 14165
subst 14164 13419 17 13428 14166
subst 14147 14148 14141 14162 14167
spec 13468 17 13469
subst 14139 14144 14141 14168 14169
subst 14139 14141 14051 14142 14170
= 12865 235
refl 13937
law 14173
subst 14172 12857 13092 13568 14174
subst 14136 14137 14051 14171 14175
refl 14133
law 14177
subst 14135 13937 14051 14176 14178
+ 1 12865
= 12882 14180
= 12881 1
= 12881 3967
refl 13936
law 14184
subst 14183 157 13093 13523 14185
subst 14182 13265 13207 13343 14186
refl 13938
law 14188
subst 14181 13936 13207 14187 14189
subst 14049 14133 14052 14179 14190
subst 14049 14052 13580 14132 14191
refl 13939
law 14193
subst 14048 13938 13580 14192 14194
subst 13940 14030 13941 14047 14195
subst 13940 13941 13581 14029 14196
+ 13939 12845
refl 14198
law 14199
subst 13935 13939 13581 14197 14200
subst 12885 13893 13584 13933 14201
subst 12885 13584 12894 13892 14202
subst 12885 12894 12896 13579 14203
subst 12871 157 112 12880 14204
subst 12855 12857 318 12864 14205
mp 12847 12848 14206
intro 14207
mp 12844 349 14208
intro 14209
gen 14210
mp 12834 349 14211
intro 14212
dne 14213
mp 12831 349 14214
intro 14215
gen 14216
mp 249 349 14217
intro 14218
dne 14219
intro 14220
intro 14221
gen 14222
gen 14223
gen 14224
gen 14225
mp 310 12821 14226
intro 14227
= 17 1
imp 14229 89
= 246 5
imp 14231 89
all 14232
imp 14233 89
imp 14230 14234
imp 121 14235
spec 198 5 349
spec 14236 1 14237
mp 108 14238 349
+ 12909 251
s 14240
+ 14241 1
= 14242 5
imp 14243 89
all 14244
imp 14245 89
= 252 1
imp 14247 89
imp 14246 14248
spec 177 234 349
spec 14249 237 14250
mp 278 14251 349
+ 12853 232
+ 254 235
= 14253 14254
= 1 17
refl 5
law 14257
subst 14256 5 1 349 14258
+ 235 233
refl 14260
law 14261
subst 14255 1 5 14259 14262
mp 238 14252 14263
intro 14264
mp 175 14239 14265
intro 14266
+ 12856 1
= 14268 318
imp 14269 89
all 14270
imp 14271 89
+ 12909 254
+ 14273 1
+ 5727 13008
= 14274 14275
imp 14276 89
all 14277
imp 14278 89
imp 14279 121
imp 14272 14280
+ 12858 1
= 14282 321
imp 14283 89
all 14284
imp 14285 89
+ 5849 1
= 14287 5970
imp 14288 89
all 14289
imp 14290 89
imp 14291 108
imp 14286 14292
all 14293
= 246 314
imp 14295 89
all 14296
imp 14297 89
+ 5895 232
+ 14299 1
* 5 314
+ 14301 255
= 14300 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 108
imp 14298 14307
all 14308
all 14309
spec 271 112 349
spec 14310 17 14311
spec 14294 5 14312
spec 14281 1 14313
mp 250 14314 349
= 253 273
imp 14316 89
all 14317
imp 14318 89
+ 14240 1
= 14320 14241
imp 14321 89
all 14322
imp 14323 89
= 14320 5
imp 14325 89
all 14326
imp 14327 89
imp 14246 14328
imp 14324 14329
+ 12978 12909
+ 14331 1
= 14332 17
imp 14333 89
all 14334
imp 14335 89
= 14332 5
imp 14337 89
all 14338
imp 14339 89
imp 108 14340
imp 14336 14341
all 14342
s 234
spec 125 234 349
spec 14343 14344 14345
spec 14330 237 14346
spec 102 234 349
mp 14319 14347 14348
mp 278 14349 349
mp 260 14315 14350
mp 108 14267 14351
intro 14352
intro 14353
gen 14354
gen 14355
gen 14356
gen 14357
mp 290 14228 14358
intro 14359
imp 238 89
imp 14248 14246
imp 14328 14362
spec 198 234 349
spec 14363 237 14364
mp 260 14365 349
imp 14234 14230
spec 177 5 349
spec 14367 1 14368
mp 174 14369 349
= 127 112
imp 14371 89
+ 251 235
+ 12853 255
= 14373 14374
imp 14375 14229
imp 14372 14376
= 318 127
imp 14378 89
+ 5727 12853
+ 13082 254
= 14380 14381
imp 14382 104
imp 14379 14383
all 14384
= 321 17
imp 14386 89
+ 5890 233
+ 5858 236
= 14388 14389
imp 14390 104
imp 14387 14391
all 14392
all 14393
spec 243 112 349
spec 14394 17 14395
spec 14385 5 14396
spec 14377 1 14397
mp 231 14398 349
mp 238 14399 349
mp 104 14370 14400
intro 14401
mp 14361 14366 14402
intro 14403
imp 121 14279
imp 14272 14405
imp 108 14291
imp 14286 14407
all 14408
imp 108 14306
imp 14298 14410
all 14411
all 14412
spec 265 112 349
spec 14413 17 14414
spec 14409 5 14415
spec 14406 1 14416
mp 250 14417 349
= 25 156
imp 14419 89
all 14420
imp 14421 89
= 113 245
imp 14423 89
all 14424
imp 14425 89
imp 14234 121
imp 14426 14427
= 128 17
imp 14429 89
all 14430
imp 14431 89
= 128 5
imp 14433 89
all 14434
imp 14435 89
imp 108 14436
imp 14432 14437
all 14438
spec 125 5 349
spec 14439 6 14440
spec 14428 1 14441
spec 102 5 349
mp 14422 14442 14443
mp 174 14444 349
mp 108 14418 14445
mp 260 14404 14446
intro 14447
= 17 112
= 14268 5
imp 14450 89
all 14451
imp 14452 89
= 112 1
imp 14454 89
imp 14453 14455
spec 177 17 349
spec 14456 112 14457
mp 250 14458 349
subst 12872 112 17 349 12879
mp 14449 14459 14460
intro 14461
mp 231 14448 14462
intro 14463
intro 14464
gen 14465
gen 14466
gen 14467
gen 14468
mp 284 14360 14469
intro 14470
+ 112 181
= 14472 127
+ 255 232
+ 208 14474
= 14475 252
+ 209 14474
= 14477 256
+ 13008 251
+ 219 14479
+ 14480 1
+ 221 14479
= 14481 14482
imp 14483 89
all 14484
imp 14485 89
* 127 6
+ 14487 1
= 14488 219
imp 14489 89
all 14490
imp 14491 89
imp 14492 132
* 318 6
+ 14494 1
= 14495 221
imp 14496 89
all 14497
imp 14498 89
= 4041 17
imp 14500 89
all 14501
imp 14502 89
imp 14499 14503
all 14504
spec 228 17 349
spec 14505 5 14506
spec 14493 1 14507
mp 225 14508 349
intro 14509
* 127 156
+ 14511 5
+ 14512 1
* 112 156
+ 14514 5
= 14513 14515
imp 14516 89
all 14517
imp 14518 89
+ 14511 1
= 14520 14514
imp 14521 89
all 14522
imp 14523 89
imp 14519 14524
* 318 245
+ 14526 5
+ 14527 1
= 14528 18
imp 14529 89
all 14530
imp 14531 89
+ 14526 1
= 14533 17
imp 14534 89
all 14535
imp 14536 89
imp 14532 14537
all 14538
spec 154 208 349
spec 14539 209 14540
spec 14525 14474 14541
mp 14486 14542 349
mp 225 14510 14543
intro 14544
* 127 318
+ 14546 12909
+ 14514 14547
= 8 14548
imp 14549 89
all 14550
imp 14551 89
= 1 14480
refl 14475
law 14554
subst 14553 14475 252 349 14555
= 1 14482
refl 14477
law 14558
subst 14557 14477 256 349 14559
subst 14340 256 14477 14560 349
subst 14552 252 14475 14556 14561
mp 14486 14545 14562
intro 14563
+ 70 13008
= 14482 14565
+ 127 6
= 1 14567
refl 14472
law 14569
subst 14568 14472 127 349 14570
subst 10235 127 14472 14571 10243
= 14482 1
+ 232 255
+ 5 14574
+ 64 14575
* 5 14472
+ 14577 255
* 17 14567
+ 14579 13008
= 1 14580
= 14580 1
+ 5 232
+ 64 14583
+ 14584 255
+ 14051 13008
= 14586 1
+ 14583 255
+ 64 14588
+ 14050 13008
+ 236 14590
= 14591 12936
+ 14050 1
+ 251 1
+ 17 14594
= 14593 14595
spec 13026 232 13027
spec 14596 255 14597
refl 14589
law 14599
subst 14592 14588 14575 14598 14600
+ 14051 1
+ 236 14593
= 14602 14603
spec 13056 14583 13057
spec 14604 255 14605
subst 14587 14589 14576 14601 14606
+ 1 13008
= 14580 14608
= 14579 1
+ 51 13485
* 5 14611
* 17 13092
= 14613 1
+ 64 232
+ 5 14615
spec 13354 232 13355
* 5 13485
+ 4187 14618
* 17 3940
+ 13359 14620
= 14621 1
+ 5 14618
+ 17 14620
= 14624 25
= 14620 1
+ 59 232
+ 69 251
+ 1 251
= 14628 14629
refl 14627
law 14631
subst 14630 59 64 13373 14632
spec 72 112 13377
subst 14626 14627 14615 14633 14634
refl 14623
law 14636
subst 14625 14618 14615 14635 14637
+ 1 14620
= 14621 14639
refl 14619
law 14641
subst 14640 4187 5 13385 14642
subst 14622 14623 14616 14638 14643
spec 13392 13485 13393
subst 14614 14619 14616 14644 14645
subst 14614 14616 14584 14617 14646
= 14579 70
= 14567 1
+ 127 4474
= 14650 1
= 13535 677
spec 4149 1 4150
refl 13493
law 14654
subst 14652 113 13485 14653 14655
+ 127 677
+ 51 128
= 14657 14658
all 13834
spec 34 112 349
spec 14660 51 14661
spec 14659 1 14662
subst 14651 13493 14611 14656 14663
= 14567 128
= 6 1
+ 1 51
spec 15 1 349
spec 14 51 14668
+ 5 51
= 1 14670
= 14670 1
+ 1 0
s 14673
+ 5 0
s 14675
= 14676 181
add0 1
law 14678
refl 14674
law 14680
subst 14677 14673 1 14679 14681
addS 1 0
law 14683
subst 14672 14674 181 14682 14684
refl 14667
law 14686
subst 14671 14667 181 14685 14687
subst 14666 14667 677 14669 14688
subst 14665 181 677 14689 14570
subst 14649 13972 14611 14664 14690
refl 14577
law 14692
subst 14648 14472 14611 14691 14693
subst 14610 14612 14584 14647 14694
refl 14578
law 14696
subst 14609 14577 14584 14695 14697
subst 14582 14585 14576 14607 14698
subst 14581 14578 14576 14699 14697
+ 13582 14574
+ 13590 1
= 14702 13353
spec 13056 5 13057
spec 14703 14574 14704
+ 13582 14474
+ 13590 14479
= 14707 14702
= 13238 14608
spec 15 255 349
spec 14709 232 14710
refl 14706
law 14712
subst 14708 14474 14574 14711 14713
+ 1 14479
= 14482 14715
= 221 1
* 5 677
* 17 4474
= 14719 1
+ 4187 59
+ 13359 69
= 14722 1
+ 5 59
+ 17 69
= 14725 25
refl 14724
law 14727
subst 14726 59 64 13373 14728
= 14722 13923
refl 14721
law 14731
subst 14730 4187 5 13385 14732
subst 14723 14724 13901 14729 14733
spec 13392 1 13393
subst 14720 14721 13901 14734 14735
subst 14720 13901 13582 13908 14736
= 221 70
refl 209
law 14739
subst 14738 181 677 14689 14740
subst 14717 14718 13582 14737 14741
subst 14716 209 13582 14742 14559
subst 14573 14706 14701 14714 14743
subst 14573 14701 14576 14705 14744
subst 14573 14576 14578 14700 14745
subst 14566 14472 127 14572 14746
mp 14478 14564 14747
intro 14748
+ 3987 251
= 14480 14750
= 14480 1
+ 232 13209
+ 233 14753
* 17 14472
+ 14755 232
* 112 14567
+ 14757 251
= 1 14758
= 14758 1
+ 233 13209
+ 14761 232
+ 112 13008
+ 232 14763
+ 14764 251
= 14765 1
+ 13209 232
+ 233 14767
+ 14763 251
+ 232 14769
+ 232 1
= 14770 14771
= 14769 1
+ 17 14574
+ 112 14594
+ 251 113
= 14775 14776
spec 13145 232 13146
spec 14777 255 14778
+ 17 14474
+ 112 14479
= 14781 113
refl 14780
law 14783
subst 14782 14474 14574 14711 14784
+ 14763 1
+ 112 13238
= 14786 14787
spec 12997 255 12998
spec 14788 232 14789
subst 14773 14780 14774 14785 14790
subst 14773 14774 14753 14779 14791
refl 14768
law 14793
subst 14772 14767 14753 14792 14794
+ 14764 1
+ 232 14786
= 14796 14797
+ 251 5
+ 14799 1
+ 251 8
= 14800 14801
all 14802
spec 23 233 349
spec 14803 13209 14804
spec 14798 232 14805
subst 14766 14768 14754 14795 14806
= 14758 14629
= 14757 1
* 17 14611
* 112 13092
= 14811 1
+ 233 255
+ 17 14813
+ 112 14771
+ 232 113
= 14815 14816
spec 13145 233 13146
spec 14817 255 14818
* 17 13485
+ 13359 14820
* 112 51
* 112 3940
+ 14822 14823
= 14824 1
+ 17 14820
+ 112 14823
= 14827 113
= 14823 1
+ 70 255
+ 135 13008
= 14831 14608
= 3987 235
spec 66 17 349
spec 14833 1 14834
refl 14830
law 14836
subst 14832 70 233 14835 14837
spec 4105 1 4106
spec 3989 112 14839
subst 14829 14830 14813 14838 14840
refl 14826
law 14842
subst 14828 14820 14813 14841 14843
+ 1 14823
= 14824 14845
spec 53 17 349
refl 14821
law 14848
subst 14846 13359 17 14847 14849
subst 14825 14826 14814 14844 14850
* 112 677
+ 14822 3987
= 14852 14853
spec 4105 51 4106
spec 14854 13485 14855
subst 14812 14821 14814 14851 14856
subst 14812 14814 14761 14819 14857
= 14757 3987
refl 14755
law 14860
subst 14859 14472 14611 14691 14861
subst 14809 14810 14761 14858 14862
refl 14756
law 14864
subst 14808 14755 14761 14863 14865
subst 14760 14762 14754 14807 14866
subst 14759 14756 14754 14867 14865
+ 233 17
+ 14869 14574
+ 232 112
+ 251 13008
+ 14871 14872
= 14873 1
+ 233 14774
+ 112 14872
+ 232 14876
= 14877 14771
refl 14875
law 14879
subst 14878 14774 14753 14779 14880
+ 14871 1
= 14882 14816
spec 14803 17 14804
spec 14883 14574 14884
subst 14874 14875 14754 14881 14885
+ 14869 14474
+ 14871 14479
= 14888 14882
refl 14887
law 14890
subst 14889 14474 14574 14711 14891
= 14480 14715
= 219 1
* 112 4474
= 14895 1
+ 17 233
spec 13486 233 13487
+ 14822 135
= 14899 1
+ 17 70
+ 112 135
= 14902 113
refl 14901
law 14904
subst 14903 70 233 14835 14905
+ 1 135
= 14899 14907
refl 13391
law 14909
subst 14908 13359 17 14847 14910
subst 14900 14901 14897 14906 14911
spec 14854 1 14855
subst 14896 13391 14897 14912 14913
subst 14896 14897 14869 14898 14914
= 219 3987
refl 208
law 14917
subst 14916 181 677 14689 14918
subst 14894 13390 14869 14915 14919
subst 14893 208 14869 14920 14555
subst 14752 14887 14870 14892 14921
subst 14752 14870 14754 14886 14922
subst 14752 14754 14756 14868 14923
subst 14751 14472 127 14572 14924
mp 14476 14749 14925
intro 14926
= 1 12857
= 12857 1
= 13531 1
+ 13530 1
= 14931 14658
spec 4728 112 4729
spec 14932 1 14933
subst 14930 13493 14611 14656 14934
= 12857 13
= 12856 1
spec 4149 51 4150
= 1 13549
= 13549 1
= 13554 181
add0 112
law 14942
refl 13508
law 14944
subst 14941 13507 112 14943 14945
addS 112 0
law 14947
subst 14940 13508 245 14946 14948
refl 13502
law 14950
subst 14939 13502 245 14949 14951
subst 14937 13502 13479 14938 14952
refl 246
law 14954
subst 14936 245 13479 14953 14955
subst 14929 13492 14611 14935 14956
subst 14928 246 14611 14957 14955
subst 14649 14611 246 14958 14691
subst 14649 246 127 349 14959
mp 14473 14927 14960
mp 117 349 14961
intro 14962
gen 14963
mp 249 349 14964
intro 14965
dne 14966
intro 14967
intro 14968
gen 14969
gen 14970
gen 14971
gen 14972
mp 272 14471 14973
intro 14974
+ 5891 13008
= 14320 14976
imp 14977 89
all 14978
imp 14979 89
+ 5896 14546
= 14332 14981
imp 14982 89
all 14983
imp 14984 89
* 1 6
+ 14240 14986
= 14987 14976
spec 14983 14986 349
+ 4084 12909
* 5 156
+ 14990 14991
+ 3987 14546
= 14992 14993
+ 318 156
= 1 14995
refl 14567
law 14997
subst 14996 14567 318 349 14998
subst 10216 318 14567 14999 10225
* 127 14995
+ 15001 13082
+ 15002 14991
* 1 14995
+ 15004 14546
= 15003 15005
= 1 112
= 1 339
refl 113
law 15009
subst 15008 113 17 349 15010
refl 17
law 15012
subst 15007 17 113 15011 15013
* 339 318
+ 15001 15015
+ 15016 14991
= 15017 1
+ 13008 13008
+ 112 15019
+ 232 15020
+ 12853 15021
+ 64 15022
+ 1 15023
* 113 14567
+ 15025 13008
* 339 14995
+ 15027 14546
= 1 15028
= 15028 1
+ 12853 14764
+ 64 15031
+ 1 15032
+ 15033 13008
+ 127 14546
+ 251 15035
+ 5727 15036
+ 236 15037
+ 5 15038
+ 15039 14546
= 15040 1
+ 15032 13008
+ 1 15042
+ 15038 14546
+ 5 15044
= 15045 8
= 15044 1
+ 15031 13008
+ 64 15048
+ 15037 14546
+ 236 15050
= 15051 12936
= 15050 1
+ 14764 13008
+ 12853 15054
+ 15036 14546
+ 5727 15056
= 15057 12943
= 15056 1
+ 14763 13008
+ 232 15060
+ 15035 14546
+ 251 15062
= 15063 14594
+ 15035 1
+ 14546 1
+ 127 15066
= 15065 15067
+ 318 5
+ 15069 1
= 15070 13832
all 15071
spec 23 112 349
spec 15072 13008 15073
spec 15068 13008 15074
refl 15061
law 15076
subst 15064 15060 15020 15075 15077
+ 15036 1
+ 251 15065
= 15079 15080
+ 12909 5
+ 15082 1
= 15083 13764
all 15084
spec 23 232 349
spec 15085 14763 15086
spec 15081 13008 15087
subst 15059 15061 15021 15078 15088
refl 15055
law 15090
subst 15058 15054 15021 15089 15091
+ 15037 1
+ 5727 15079
= 15093 15094
spec 13041 14764 13042
spec 15095 13008 15096
subst 15053 15055 15022 15092 15097
refl 15049
law 15099
subst 15052 15048 15022 15098 15100
+ 15038 1
+ 236 15093
= 15102 15103
spec 13056 15031 13057
spec 15104 13008 15105
subst 15047 15049 15023 15101 15106
refl 15043
law 15108
subst 15046 15042 15023 15107 15109
+ 15039 1
+ 5 15102
= 15111 15112
spec 22 15032 7625
spec 15113 13008 15114
subst 15041 15043 15024 15110 15115
+ 1 14546
= 15028 15117
= 15027 1
* 13485 13092
* 3940 13095
= 15121 1
+ 64 12853
+ 1 15123
+ 15124 14764
+ 236 5727
+ 5 15126
+ 15127 15036
= 15128 1
+ 15123 14764
+ 1 15130
+ 15126 15036
+ 5 15132
= 15133 8
+ 15126 1
= 15135 13614
spec 13056 12853 13057
spec 15136 14764 15137
refl 15131
law 15139
subst 15134 15130 15032 15138 15140
+ 15127 1
+ 5 15135
= 15142 15143
spec 22 15123 7625
spec 15144 14764 15145
subst 15129 15131 15033 15141 15146
* 1 13092
+ 15148 14811
* 5 13095
* 127 13095
+ 15150 15151
= 15152 1
+ 15124 14811
+ 15127 15151
= 15155 15142
= 15151 1
+ 232 13008
+ 112 15158
+ 127 14594
+ 251 128
= 15160 15161
spec 14660 232 14661
spec 15162 13008 15163
* 127 3943
+ 13298 15165
= 15166 1
+ 127 15165
= 15168 128
= 15165 1
+ 133 14546
= 15171 15117
= 4084 12853
spec 66 112 349
spec 15173 5 15174
refl 14831
law 15176
subst 15172 135 232 15175 15177
* 127 25
+ 133 4084
= 15179 15180
spec 4090 5 4091
spec 15181 127 15182
subst 15170 14831 15158 15178 15183
refl 14827
law 15185
subst 15169 14823 15158 15184 15186
+ 1 15165
= 15166 15188
spec 53 112 349
refl 14824
law 15191
subst 15189 14822 112 15190 15192
subst 15167 14827 15159 15187 15193
* 127 677
+ 13298 4084
= 15195 15196
spec 4090 51 4091
spec 15197 3940 15198
subst 15157 14824 15159 15194 15199
subst 15157 15159 14764 15164 15200
refl 15154
law 15202
subst 15156 14811 14764 15201 15203
+ 1 15151
= 15152 15205
= 15150 1
* 1 3940
+ 52 15208
* 5 3943
+ 4187 15210
= 15211 1
+ 1 15208
+ 5 15210
= 15214 8
* 5 25
+ 236 59
= 15216 15217
spec 74 1 349
spec 73 5 15219
spec 15218 127 15220
refl 15213
law 15222
subst 15215 15208 15123 15221 15223
+ 1 15210
= 15211 15225
refl 15209
law 15227
subst 15226 52 1 4449 15228
subst 15212 15213 15124 15224 15229
= 14718 14721
spec 73 51 15219
spec 15231 3940 15232
subst 15207 15209 15124 15230 15233
refl 15149
law 15235
subst 15206 15148 15124 15234 15236
subst 15153 15154 15125 15204 15237
* 3940 1
+ 59 4084
= 15239 15240
spec 79 112 4457
spec 15241 13092 15242
subst 15122 15149 15125 15238 15243
subst 15122 15125 15033 15147 15244
* 13485 14567
* 3940 14995
= 15247 15239
= 14995 1
+ 318 13477
= 15250 1
+ 318 677
= 15252 13542
spec 13293 51 13294
spec 15253 5 15254
subst 15251 13535 13092 13540 15255
= 14995 4041
= 156 1
spec 13906 51 13907
= 1 13500
= 13500 1
= 13506 181
add0 5
law 15263
refl 14676
law 15265
subst 15262 14675 5 15264 15266
addS 5 0
law 15268
subst 15261 14676 6 15267 15269
refl 14670
law 15271
subst 15260 14670 6 15270 15272
subst 15258 14670 4474 15259 15273
subst 15257 6 4474 15274 14998
subst 15249 14650 13092 15256 15275
refl 15246
law 15277
subst 15248 14567 13092 15276 15278
= 15027 15004
refl 15025
law 15281
subst 15280 113 13485 14653 15282
subst 15119 15246 15120 15279 15283
subst 15119 15120 15033 15245 15284
refl 15026
law 15286
subst 15118 15025 15033 15285 15287
subst 15030 15034 15024 15116 15288
subst 15029 15026 15024 15289 15287
+ 1 64
+ 15022 15291
+ 14546 14546
+ 127 15293
+ 251 15294
+ 5727 15295
+ 15296 13205
= 15297 1
+ 64 15021
+ 1 15299
+ 12853 15300
+ 236 15295
+ 5 15302
+ 5727 15303
= 15304 1
+ 12853 15299
+ 1 15306
+ 5727 15302
+ 5 15308
= 15309 8
spec 13615 15021 13620
refl 15307
law 15312
subst 15310 15306 15023 15311 15313
spec 13627 15299 13628
subst 15305 15307 15024 15314 15315
+ 15021 15291
+ 12853 15317
+ 15295 13205
+ 5727 15319
= 15320 12943
= 15319 1
+ 64 15020
+ 1 15323
+ 232 15324
+ 236 15294
+ 5 15326
+ 251 15327
= 15328 1
+ 232 15323
+ 1 15330
+ 251 15326
+ 5 15332
= 15333 8
+ 251 12936
+ 236 14594
= 15335 15336
all 13766
spec 34 232 349
spec 15338 64 15339
spec 15337 15020 15340
refl 15331
law 15342
subst 15334 15330 15299 15341 15343
+ 5 14594
= 14801 15345
spec 15338 1 15339
spec 15346 15323 15347
subst 15329 15331 15300 15344 15348
+ 15020 15291
+ 232 15350
+ 15294 13205
+ 251 15352
= 15353 14594
= 15352 1
+ 64 15019
+ 1 15356
+ 112 15357
+ 236 15293
+ 5 15359
+ 127 15360
= 15361 1
+ 112 15356
+ 1 15363
+ 127 15359
+ 5 15365
= 15366 8
+ 127 12936
+ 236 128
= 15368 15369
spec 14660 64 14661
spec 15370 15019 15371
refl 15364
law 15373
subst 15367 15363 15323 15372 15374
spec 14660 1 14661
spec 13144 15356 15376
subst 15362 15364 15324 15375 15377
+ 15019 15291
+ 112 15379
+ 15293 13205
+ 127 15381
= 15382 128
= 15381 1
+ 64 13008
+ 1 15385
+ 13008 15386
+ 236 14546
+ 5 15388
+ 14546 15389
= 15390 1
+ 13008 15385
+ 1 15392
+ 14546 15388
+ 5 15394
= 15395 8
+ 14546 12936
+ 236 15066
= 15397 15398
* 318 321
+ 15400 8
+ 15400 1
+ 5 15402
= 15401 15403
all 15404
spec 34 13008 349
spec 15405 64 15406
spec 15399 13008 15407
refl 15393
law 15409
subst 15396 15392 15356 15408 15410
+ 14546 8
+ 5 15066
= 15412 15413
spec 15405 1 15406
spec 15414 15385 15415
subst 15391 15393 15357 15411 15416
+ 13008 15291
+ 13008 15418
+ 14546 13205
+ 14546 15420
= 15421 15066
= 15420 1
+ 13008 64
+ 1 15424
+ 14546 236
+ 5 15426
= 15427 8
= 15066 15117
spec 15 13008 349
spec 15429 64 15430
refl 15425
law 15432
subst 15428 15424 15385 15431 15433
spec 15414 64 15415
subst 15423 15425 15386 15434 15435
refl 15419
law 15437
subst 15422 15418 15386 15436 15438
+ 15293 1
+ 14546 15066
= 15440 15441
+ 15400 5
+ 15443 1
= 15444 15401
all 15445
spec 23 13008 349
spec 15446 13008 15447
spec 15442 15291 15448
subst 15384 15419 15387 15439 15449
subst 15384 15387 15357 15417 15450
refl 15380
law 15452
subst 15383 15379 15357 15451 15453
+ 15294 1
+ 127 15440
= 15455 15456
spec 15072 15019 15073
spec 15457 15291 15458
subst 15355 15380 15358 15454 15459
subst 15355 15358 15324 15378 15460
refl 15351
law 15462
subst 15354 15350 15324 15461 15463
+ 15295 1
+ 251 15455
= 15465 15466
spec 15085 15020 15086
spec 15467 15291 15468
subst 15322 15351 15325 15464 15469
subst 15322 15325 15300 15349 15470
refl 15318
law 15472
subst 15321 15317 15300 15471 15473
+ 15296 1
+ 5727 15465
= 15475 15476
spec 13041 15021 13042
spec 15477 15291 15478
subst 15298 15318 15301 15474 15479
subst 15298 15301 15024 15316 15480
+ 15022 14986
+ 15296 14991
= 15483 15475
= 14991 1
* 1 4474
* 5 13477
= 15487 1
+ 52 64
+ 4187 236
+ 1 236
= 15490 15491
refl 15489
law 15493
subst 15492 52 1 4449 15494
spec 15231 5 15232
subst 15488 15489 15291 15495 15496
= 14991 59
refl 14986
law 15499
subst 15498 6 4474 15274 15500
subst 15485 15486 15291 15497 15501
refl 15482
law 15503
subst 15484 14986 15291 15502 15504
+ 1 14991
= 15017 15506
* 113 127
+ 14757 15508
= 15016 1
+ 12853 13008
+ 14764 15511
+ 5727 14546
+ 15036 15513
= 15514 1
+ 12853 15020
+ 232 15516
+ 251 12943
+ 5727 14594
= 15518 15519
spec 15338 12853 15339
spec 15520 15020 15521
+ 14763 15511
+ 232 15523
+ 15035 15513
+ 251 15525
= 15526 14594
= 15525 1
+ 12853 15019
+ 112 15529
+ 127 12943
+ 5727 128
= 15531 15532
spec 14660 12853 14661
spec 15533 15019 15534
+ 13008 15511
+ 112 15536
+ 14546 15513
+ 127 15538
= 15539 128
+ 14546 12943
+ 5727 15066
= 15541 15542
spec 15405 12853 15406
spec 15543 13008 15544
refl 15537
law 15546
subst 15540 15536 15529 15545 15547
spec 15068 15511 15074
subst 15528 15537 15530 15548 15549
subst 15528 15530 15516 15535 15550
refl 15524
law 15552
subst 15527 15523 15516 15551 15553
spec 15081 15511 15087
subst 15515 15524 15517 15554 15555
subst 15515 15517 15022 15522 15556
+ 14764 15508
+ 15036 15015
= 15559 15079
= 15015 1
* 13485 127
spec 15241 127 15242
= 15015 13082
refl 15508
law 15565
subst 15564 113 13485 14653 15566
subst 15561 15562 15511 15563 15567
refl 15558
law 15569
subst 15560 15508 15511 15568 15570
+ 1 15015
= 15016 15572
= 15001 1
= 15001 4084
refl 14757
law 15576
subst 15575 14567 13092 15276 15577
subst 15574 14811 14764 15201 15578
refl 15509
law 15580
subst 15573 14757 14764 15579 15581
subst 15510 15558 15512 15571 15582
subst 15510 15512 15022 15557 15583
+ 15509 14986
refl 15585
law 15586
subst 15507 15509 15022 15584 15587
subst 15018 15482 15292 15505 15588
subst 15018 15292 15024 15481 15589
subst 15018 15024 15026 15290 15590
subst 15006 113 17 15014 15591
subst 14994 14567 318 15000 15592
mp 14988 14989 15593
intro 15594
mp 14985 349 15595
intro 15596
gen 15597
mp 116 349 15598
intro 15599
dne 15600
intro 15601
mp 14473 15602 14960
mp 14980 349 15603
intro 15604
gen 15605
mp 249 349 15606
intro 15607
dne 15608
intro 15609
intro 15610
gen 15611
gen 15612
gen 15613
gen 15614
mp 266 14975 15615
intro 15616
imp 132 89
= 113 127
imp 15619 89
all 15620
imp 15621 89
imp 14449 89
+ 233 232
+ 236 235
= 15624 15625
spec 186 1 349
mp 180 15627 349
+ 127 181
= 15629 318
* 112 181
+ 15631 14872
+ 208 14872
= 15632 15633
= 15631 208
* 127 181
= 15636 15631
imp 15637 14371
* 318 181
= 15639 209
= 318 5
imp 15640 15641
all 15642
spec 217 112 349
spec 15643 17 15644
spec 15638 1 15645
= 14488 220
= 14487 219
imp 15647 15648
* 318 156
+ 15650 1
= 15651 8
= 15650 5
imp 15652 15653
all 15654
spec 40 15631 349
spec 15655 208 15656
spec 15649 14872 15657
mp 15634 15658 349
mp 15635 15646 15659
intro 15660
+ 12909 14546
+ 14487 15662
= 15663 1
* 112 15629
+ 251 15665
+ 318 6
* 127 15667
+ 12909 15668
= 15669 1
* 17 15629
+ 13008 15671
* 112 15667
+ 14546 15673
= 15674 1
+ 17 14872
+ 233 15676
+ 219 15662
= 1 15678
= 15678 1
+ 14869 14872
spec 14883 14872 14884
+ 1 15662
= 15678 15683
refl 15633
law 15685
subst 15684 208 14869 14920 15686
subst 15680 15681 15677 15682 15687
subst 15679 15633 15677 15688 15686
+ 233 14050
+ 13008 15690
+ 232 14053
+ 14546 15692
= 15693 1
+ 13008 14050
+ 233 15695
+ 14546 14053
+ 232 15697
= 15698 14771
= 15697 1
+ 17 14479
+ 112 14547
= 15702 113
spec 15429 251 15430
refl 15701
law 15705
subst 15703 14479 14872 15704 15706
+ 14546 113
+ 112 15066
= 15708 15709
spec 15405 17 15406
spec 15710 251 15711
subst 15700 15701 15676 15707 15712
refl 15696
law 15714
subst 15699 15695 15676 15713 15715
+ 14546 14771
+ 232 15066
= 15717 15718
spec 15405 233 15406
spec 15719 14050 15720
subst 15694 15696 15677 15716 15721
= 15674 15066
= 15673 1
+ 51 4148
* 17 15725
+ 5 318
+ 51 15727
* 112 15728
= 15729 1
+ 233 251
+ 17 15731
spec 14817 251 14818
* 17 4148
+ 13359 15734
* 112 15727
+ 14822 15736
= 15737 1
+ 17 15734
+ 112 15736
= 15740 113
= 15736 1
+ 70 251
+ 135 12909
+ 1 12909
= 15744 15745
refl 15743
law 15747
subst 15746 70 233 14835 15748
spec 3989 127 14839
subst 15742 15743 15731 15749 15750
refl 15739
law 15752
subst 15741 15734 15731 15751 15753
+ 1 15736
= 15737 15755
refl 15735
law 15757
subst 15756 13359 17 14847 15758
subst 15738 15739 15732 15754 15759
spec 14854 4148 14855
subst 15730 15735 15732 15760 15761
subst 15730 15732 15690 15733 15762
= 15673 3987
= 15667 1
+ 318 4474
= 15766 1
+ 51 15069
= 15768 677
spec 4043 1 4044
refl 14658
law 15771
subst 15769 128 4148 15770 15772
spec 15253 1 15254
subst 15767 14658 15725 15773 15774
= 15667 4041
refl 15629
law 15777
subst 15776 181 677 14689 15778
subst 15765 14657 15725 15775 15779
refl 15671
law 15781
subst 15764 15629 15725 15780 15782
subst 15724 15726 15690 15763 15783
refl 15672
law 15785
subst 15723 15671 15690 15784 15786
subst 15675 15691 15677 15722 15787
subst 15675 15677 15633 15689 15788
+ 12909 4084
+ 14546 3987
= 15790 15791
= 1 15667
subst 15793 15629 318 349 15778
subst 15792 318 15629 15794 349
subst 15670 15672 15633 15789 15795
+ 251 14763
+ 235 15797
= 1 15669
+ 235 14763
+ 251 15800
+ 254 1
+ 12909 15802
+ 254 12969
= 15803 15804
spec 13748 235 13749
spec 15805 14763 15806
= 15669 12969
= 15668 1
* 112 15725
* 127 15728
= 15811 1
+ 235 13008
+ 112 15813
+ 127 15802
+ 254 128
= 15815 15816
spec 14660 235 14661
spec 15817 13008 15818
* 112 4148
+ 14822 15820
* 127 15727
+ 13298 15822
= 15823 1
+ 112 15820
+ 127 15822
= 15826 128
= 15822 1
+ 3987 13008
+ 296 14546
= 15830 15117
spec 15173 1 15174
refl 15829
law 15833
subst 15831 3987 235 15832 15834
spec 4090 1 4091
spec 4104 127 15836
subst 15828 15829 15813 15835 15837
refl 15825
law 15839
subst 15827 15820 15813 15838 15840
+ 1 15822
= 15823 15842
refl 15821
law 15844
subst 15843 14822 112 15190 15845
subst 15824 15825 15814 15841 15846
spec 15197 4148 15198
subst 15812 15821 15814 15847 15848
subst 15812 15814 15800 15819 15849
= 15668 4084
refl 15665
law 15852
subst 15851 15629 15725 15780 15853
subst 15809 15810 15800 15850 15854
refl 15666
law 15856
subst 15808 15665 15800 15855 15857
subst 15670 15801 15798 15807 15858
subst 15799 15666 15798 15859 15857
+ 235 112
+ 15861 14872
+ 254 127
+ 15863 15662
= 15864 1
+ 235 14876
+ 127 15662
+ 254 15867
= 15868 15802
+ 127 12969
+ 12909 128
= 15870 15871
spec 14660 251 14661
spec 15872 13008 15873
refl 15866
law 15875
subst 15869 14876 15797 15874 15876
+ 15863 1
= 15878 15816
+ 5891 5
+ 15880 1
+ 5891 8
= 15881 15882
all 15883
spec 23 235 349
spec 15884 112 15885
spec 15879 14872 15886
subst 15865 15866 15798 15877 15887
= 15663 15683
= 14487 1
* 127 4474
= 15891 1
+ 112 235
spec 4149 235 4150
+ 13298 296
= 15895 1
+ 112 3987
+ 127 296
= 15898 128
refl 15897
law 15900
subst 15899 3987 235 15832 15901
+ 1 296
= 15895 15903
refl 14853
law 15905
subst 15904 14822 112 15190 15906
subst 15896 15897 15893 15902 15907
spec 15197 1 15198
subst 15892 14853 15893 15908 15909
subst 15892 15893 15861 15894 15910
= 14487 4084
refl 15631
law 15913
subst 15912 181 677 14689 15914
subst 15890 14852 15861 15911 15915
refl 15632
law 15917
subst 15889 15631 15861 15916 15918
subst 15664 15862 15798 15888 15919
subst 15664 15798 15666 15860 15920
subst 15664 15666 15633 15796 15921
mp 15634 15661 15922
intro 15923
= 4041 321
= 1 6
subst 14256 5 181 349 14258
refl 181
law 15928
subst 15926 181 5 15927 15929
subst 15925 5 181 15930 349
mp 15630 15924 15931
mp 230 349 15932
intro 15933
gen 15934
mp 184 15628 15935
intro 15936
dne 15937
intro 15938
= 112 127
= 127 1
= 127 128
= 1 5
refl 1
law 15944
subst 15943 1 0 349 15945
= 1 10234
refl 13507
law 15948
subst 15947 13507 112 14943 15949
subst 15942 0 1 15946 15950
subst 15941 113 127 349 15951
mp 15940 349 15952
intro 15953
mp 180 15939 15954
mp 37 349 15955
intro 15956
gen 15957
mp 15621 349 15958
intro 15959
dne 15960
intro 15961
+ 232 251
= 15963 1
+ 255 254
= 1 15965
= 12956 13369
spec 15 236 349
spec 15967 235 15968
refl 15625
law 15970
subst 15966 15625 237 15969 15971
subst 14247 237 15625 15972 349
= 1 252
= 14594 14629
spec 15 232 349
spec 15975 233 15976
refl 234
law 15978
subst 15974 234 15624 15977 15979
subst 15964 234 15625 15973 15980
mp 15626 15962 15981
intro 15982
subst 15007 17 112 349 15013
mp 230 349 15984
intro 15985
mp 15623 15983 15986
intro 15987
= 4041 5
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
= 8 318
imp 15994 89
all 15995
imp 15996 89
imp 15993 15997
spec 194 112 349
spec 15998 17 15999
mp 15618 16000 349
mp 15622 15988 16001
mp 104 349 16002
intro 16003
+ 318 181
= 16005 127
+ 12909 5891
+ 208 16007
+ 15631 16007
= 16008 16009
= 208 15631
= 15631 15636
imp 16012 15940
= 15636 209
= 127 5
imp 16014 16015
all 16016
spec 217 17 349
spec 16017 112 16018
spec 16013 1 16019
= 220 14488
= 219 14487
imp 16021 16022
= 14520 8
= 14511 5
imp 16024 16025
all 16026
spec 40 208 349
spec 16027 15631 16028
spec 16023 16007 16029
mp 16010 16030 349
mp 16011 16020 16031
subst 15007 17 112 16032 15013
intro 16033
+ 12978 5896
+ 219 16035
= 16036 1
* 17 16005
+ 12909 16038
+ 321 6
* 112 16040
+ 12978 16041
= 16042 1
* 112 16005
+ 5891 16044
* 127 16040
+ 5896 16046
= 16047 1
+ 5891 14053
+ 235 16049
+ 14487 16035
= 1 16051
= 16051 1
+ 5891 12909
+ 15861 16054
+ 5896 12978
+ 15863 16056
= 16057 1
+ 112 16054
+ 235 16059
+ 127 16056
+ 254 16061
= 16062 15802
+ 127 6003
+ 5896 128
= 16064 16065
spec 14660 5891 14661
spec 16066 12909 16067
refl 16060
law 16069
subst 16063 16059 16049 16068 16070
spec 15879 16054 15886
subst 16058 16060 16050 16071 16072
+ 15861 16007
+ 15863 16035
= 16075 15878
+ 1 12978
= 13745 16077
spec 15 12909 349
spec 16078 5891 16079
refl 16074
law 16081
subst 16076 16007 16054 16080 16082
+ 1 16035
= 16051 16084
refl 16009
law 16086
subst 16085 15631 15861 15916 16087
subst 16053 16074 16055 16083 16088
subst 16053 16055 16050 16073 16089
subst 16052 16009 16050 16090 16087
+ 235 14053
+ 5891 16092
+ 5896 15802
+ 254 6003
= 16094 16095
+ 5929 8
+ 5929 1
+ 5 16098
= 16097 16099
all 16100
spec 34 5891 349
spec 16101 235 16102
spec 16096 14053 16103
= 16047 6003
= 16046 1
+ 51 4042
* 112 16107
+ 5 321
+ 51 16109
* 127 16110
= 16111 1
+ 235 12909
+ 112 16113
spec 15817 12909 15818
* 112 4042
+ 14822 16116
* 127 16109
+ 13298 16118
= 16119 1
+ 112 16116
+ 127 16118
= 16122 128
= 16118 1
+ 3987 12909
+ 296 12978
= 16126 16077
refl 16125
law 16128
subst 16127 3987 235 15832 16129
spec 4104 318 15836
subst 16124 16125 16113 16130 16131
refl 16121
law 16133
subst 16123 16116 16113 16132 16134
+ 1 16118
= 16119 16136
refl 16117
law 16138
subst 16137 14822 112 15190 16139
subst 16120 16121 16114 16135 16140
spec 15197 4042 15198
subst 16112 16117 16114 16141 16142
subst 16112 16114 16092 16115 16143
= 16046 4084
= 16040 1
+ 321 4474
= 16147 1
+ 321 5
+ 51 16149
= 16150 677
+ 1 321
= 13290 16152
spec 15 318 349
spec 16153 1 16154
refl 13542
law 16156
subst 16151 4041 4042 16155 16157
+ 321 677
+ 51 13290
= 16159 16160
+ 314 8
+ 314 1
+ 5 16163
= 16162 16164
all 16165
spec 34 318 349
spec 16166 51 16167
spec 16161 1 16168
subst 16148 13542 16107 16158 16169
= 16040 13290
refl 16005
law 16172
subst 16171 181 677 14689 16173
subst 16146 15252 16107 16170 16174
refl 16044
law 16176
subst 16145 16005 16107 16175 16177
subst 16106 16108 16092 16144 16178
refl 16045
law 16180
subst 16105 16044 16092 16179 16181
subst 16048 16093 16050 16104 16182
subst 16048 16050 16009 16091 16183
+ 12978 3987
+ 5896 4084
= 16185 16186
= 1 16040
subst 16188 16005 127 349 16173
subst 16187 127 16005 16189 349
subst 16043 16045 16009 16184 16190
+ 17 16054
+ 233 16192
= 1 16042
+ 17 5891
+ 233 16195
+ 12909 16196
+ 112 5896
+ 232 16198
+ 12978 16199
= 16200 1
+ 12909 16195
+ 233 16202
+ 12978 16198
+ 232 16204
= 16205 14771
= 16204 1
+ 17 16007
+ 112 16035
= 16209 113
refl 16208
law 16211
subst 16210 16007 16054 16080 16212
+ 12978 113
+ 112 13745
= 16214 16215
* 318 314
+ 16217 8
+ 16217 1
+ 5 16219
= 16218 16220
all 16221
spec 34 12909 349
spec 16222 17 16223
spec 16216 5891 16224
subst 16207 16208 16192 16213 16225
refl 16203
law 16227
subst 16206 16202 16192 16226 16228
+ 12978 14771
+ 232 13745
= 16230 16231
spec 16222 233 16223
spec 16232 16195 16233
subst 16201 16203 16193 16229 16234
= 16042 13745
= 16041 1
* 17 16107
* 112 16110
= 16239 1
+ 233 5891
+ 17 16241
spec 14817 5891 14818
* 17 4042
+ 13359 16244
* 112 16109
+ 14822 16246
= 16247 1
+ 17 16244
+ 112 16246
= 16250 113
= 16246 1
+ 70 5891
+ 135 5896
= 16254 6004
refl 16253
law 16256
subst 16255 70 233 14835 16257
spec 3989 318 14839
subst 16252 16253 16241 16258 16259
refl 16249
law 16261
subst 16251 16244 16241 16260 16262
+ 1 16246
= 16247 16264
refl 16245
law 16266
subst 16265 13359 17 14847 16267
subst 16248 16249 16242 16263 16268
spec 14854 4042 14855
subst 16240 16245 16242 16269 16270
subst 16240 16242 16196 16243 16271
= 16041 3987
refl 16038
law 16274
subst 16273 16005 16107 16175 16275
subst 16237 16238 16196 16272 16276
refl 16039
law 16278
subst 16236 16038 16196 16277 16279
subst 16043 16197 16193 16235 16280
subst 16194 16039 16193 16281 16279
+ 14869 16054
spec 14883 16054 14884
+ 14869 16007
+ 14871 16035
= 16286 14882
refl 16285
law 16288
subst 16287 16007 16054 16080 16289
= 16036 16084
refl 16008
law 16292
subst 16291 208 14869 14920 16293
subst 16037 16285 16283 16290 16294
subst 16037 16283 16193 16284 16295
subst 16037 16193 16039 16282 16296
subst 16037 16039 16009 16191 16297
mp 16010 16034 16298
intro 16299
= 13290 318
subst 16301 5 181 15930 349
mp 16006 16300 16302
mp 230 349 16303
intro 16304
gen 16305
mp 184 15628 16306
intro 16307
dne 16308
intro 16309
= 318 1
= 318 4041
subst 16312 0 1 15946 10241
subst 16311 128 112 349 16313
mp 14371 349 16314
intro 16315
mp 180 16310 16316
mp 37 349 16317
intro 16318
gen 16319
mp 131 349 16320
intro 16321
dne 16322
mp 104 349 16323
intro 16324
mp 15618 16004 16325
intro 16326
dne 16327
intro 16328
intro 16329
gen 16330
gen 16331
gen 16332
gen 16333
mp 244 15617 16334
intro 16335
imp 117 89
imp 14454 14436
spec 110 17 349
spec 16338 5 16339
imp 15635 230
spec 16017 5 16018
spec 16341 1 16342
+ 221 1
= 16344 219
imp 16345 89
all 16346
imp 16347 89
= 14520 5
imp 16349 89
all 16350
imp 16351 89
= 8 14511
imp 16353 89
all 16354
imp 16355 89
imp 16356 14894
imp 16352 16357
spec 202 208 349
spec 16358 209 16359
mp 225 16360 349
= 7 6
imp 16362 89
all 16363
imp 16364 89
= 25 112
imp 16366 89
all 16367
imp 16368 89
+ 14514 1
= 16370 296
imp 16371 89
all 16372
imp 16373 89
imp 174 16374
imp 15622 16375
= 128 318
imp 16377 89
all 16378
imp 16379 89
= 134 405
imp 16381 89
all 16382
imp 16383 89
imp 108 16384
imp 16380 16385
all 16386
= 4041 112
imp 16388 89
all 16389
imp 16390 89
+ 399 1
= 16392 135
imp 16393 89
all 16394
imp 16395 89
imp 108 16396
imp 16391 16397
all 16398
all 16399
spec 144 5 349
spec 16400 17 16401
spec 16387 181 16402
spec 16376 181 16403
imp 14436 89
= 8 127
imp 16406 89
all 16407
imp 16408 89
imp 16405 16409
spec 194 17 349
spec 16410 5 16411
mp 16337 16412 349
mp 16369 16404 16413
spec 92 181 349
mp 16365 16414 16415
mp 16348 16361 16416
mp 210 16343 16417
mp 37 16340 16418
mp 117 349 16419
intro 16420
mp 117 349 349
intro 16422
mp 16337 16421 16423
intro 16424
dne 16425
intro 16426
gen 16427
gen 16428
gen 16429
mp 229 16336 16430
intro 16431
= 209 208
imp 16011 14449
imp 15622 16434
= 15631 209
= 112 5
imp 16436 16437
imp 14432 16438
all 16439
spec 214 5 349
spec 16440 17 16441
spec 16435 1 16442
mp 16369 16443 16413
= 1 219
subst 16445 208 209 349 14918
mp 16433 16444 16446
subst 14256 5 17 16447 14258
mp 37 349 16448
intro 16449
imp 132 16341
imp 14503 16016
all 16452
spec 214 17 349
spec 16453 5 16454
spec 16451 1 16455
mp 117 16456 349
mp 210 16457 349
mp 37 349 16458
intro 16459
mp 16337 16450 16460
intro 16461
dne 16462
intro 16463
gen 16464
gen 16465
gen 16466
mp 218 16432 16467
intro 16468
= 14986 0
subst 15941 113 17 349 15951
intro 16471
+ 64 1
= 16473 0
= 12936 0
imp 16475 179
spec 206 64 349
spec 16476 1 16477
+ 236 5
= 16479 1
= 1 14991
mulS 1 5
law 16482
subst 16481 14986 16473 16483 15500
subst 16480 14986 0 349 16484
mp 16474 16478 16485
mp 179 16472 16486
intro 16487
+ 219 14986
+ 219 0
= 16489 16490
= 15506 14673
= 14991 0
imp 16492 16493
* 17 245
+ 1 16495
= 16496 13
= 16495 5
imp 16497 16498
all 16499
spec 46 14986 349
spec 16500 0 16501
spec 16494 219 16502
+ 14511 14991
= 16504 1
* 113 6
* 339 156
= 16507 1
= 14514 1
+ 14511 0
= 1 16510
add0 219
law 16512
refl 16490
law 16514
subst 16511 16490 219 16513 16515
= 1 14511
refl 219
law 16518
subst 16517 219 221 349 16519
subst 16509 219 16490 16516 16520
* 1 156
= 16507 16522
refl 16506
law 16524
subst 16523 113 17 349 16525
subst 16508 221 16490 16521 16526
+ 64 14871
+ 1 16528
= 1 16507
* 13485 4474
* 3940 13477
= 16532 1
+ 15291 14871
+ 13205 1
+ 5 12936
= 16535 16536
spec 22 64 7625
spec 16537 14871 16538
+ 15486 14895
* 127 13477
+ 15487 16541
= 16542 1
+ 15291 14895
+ 13205 16541
= 16545 16535
= 16541 1
+ 112 232
spec 4149 232 4150
+ 13298 133
= 16550 1
+ 127 133
= 16552 128
refl 14902
law 16554
subst 16553 135 232 15175 16555
+ 1 133
= 16550 16557
refl 14899
law 16559
subst 16558 14822 112 15190 16560
subst 16551 14902 16548 16556 16561
spec 15197 5 15198
subst 16547 14899 16548 16562 16563
subst 16547 16548 14871 16549 16564
refl 16544
law 16566
subst 16546 14895 14871 16565 16567
+ 1 16541
= 16542 16569
refl 16540
law 16571
subst 16570 15486 15291 15497 16572
subst 16543 16544 16534 16568 16573
spec 15241 4474 15242
subst 16533 16540 16534 16574 16575
subst 16533 16534 16529 16539 16576
* 13485 6
* 3940 156
= 16579 15239
refl 16578
law 16581
subst 16580 6 4474 15274 16582
subst 16523 113 13485 14653 16525
subst 16508 16578 16531 16583 16584
subst 16508 16531 16529 16577 16585
subst 16530 16506 16529 16586 16525
+ 14871 15291
+ 12886 13205
= 16589 1
+ 64 112
+ 1 16591
+ 232 16592
+ 236 127
+ 5 16594
+ 251 16595
= 16596 1
+ 232 16591
+ 1 16598
+ 251 16594
+ 5 16600
= 16601 8
spec 15337 112 15340
refl 16599
law 16604
subst 16602 16598 16528 16603 16605
spec 15346 16591 15347
subst 16597 16599 16529 16606 16607
+ 112 15291
+ 232 16609
+ 127 13205
+ 251 16611
= 16612 14594
= 16611 1
+ 112 64
+ 1 16615
+ 127 236
+ 5 16617
= 16618 8
spec 4149 64 4150
refl 16616
law 16621
subst 16619 16615 16591 16620 16622
spec 13144 64 15376
subst 16614 16616 16592 16623 16624
refl 16610
law 16626
subst 16613 16609 16592 16625 16627
+ 12886 1
= 16629 15161
spec 15085 112 15086
spec 16630 15291 16631
subst 16590 16610 16593 16628 16632
subst 16590 16593 16529 16608 16633
+ 14871 14986
+ 12886 14991
= 16636 16629
refl 16635
law 16638
subst 16637 14986 15291 15502 16639
= 16504 15506
= 14511 1
= 14511 4084
subst 16643 6 4474 15274 16519
subst 16642 14895 14871 16565 16644
refl 16489
law 16646
subst 16641 219 14871 16645 16647
subst 16505 16635 16588 16640 16648
subst 16505 16588 16529 16634 16649
subst 16505 16529 16506 16587 16650
subst 16505 16506 16490 16527 16651
mp 16491 16503 16652
mp 16470 16488 16653
mp 230 349 16654
intro 16655
gen 16656
mp 116 349 16657
intro 16658
dne 16659
intro 16660
intro 16661
gen 16662
gen 16663
gen 16664
mp 215 16469 16665
intro 16666
+ 5 181
= 16668 0
= 181 0
imp 16669 16670
imp 205 16671
all 16672
= 14673 0
= 0 0
imp 16674 16675
ind 205
refl 0
law 16678
intro 16679
mp 16676 16677 16680
= 9 0
nz 8
law 16683
s 18
= 16685 1
+ 17 6
= 1 16687
addS 5 1
law 16689
refl 16668
law 16691
subst 16688 16668 9 16690 16692
subst 16686 16668 0 349 16693
mp 16682 16684 16694
intro 16695
dne 16696
intro 16697
intro 16698
gen 16699
mp 16673 16681 16700
gen 16701
mp 207 16667 16702
intro 16703
= 157 17
imp 16705 89
all 16706
imp 16707 89
spec 169 5 349
= 246 17
imp 16710 89
all 16711
imp 16712 89
imp 108 14234
imp 16713 16714
= 14268 17
imp 16716 89
all 16717
imp 16718 89
imp 108 14453
imp 16719 16720
all 16721
spec 125 6 349
spec 16722 1 16723
spec 16715 5 16724
mp 175 14239 349
mp 174 16725 16726
mp 192 16727 349
mp 16708 16709 16728
intro 16729
dne 16730
intro 16731
intro 16732
gen 16733
gen 16734
mp 203 16704 16735
intro 16736
= 14268 112
imp 16738 89
all 16739
imp 16740 89
spec 16739 1 349
+ 127 17
= 1 16743
refl 146
law 16745
subst 16744 146 17 349 16746
subst 15007 17 146 16747 15013
= 12857 128
subst 14568 14472 14611 14691 14570
subst 14929 14611 14472 16750 14957
subst 16749 181 5 15927 16751
subst 14929 146 17 16748 16752
mp 16710 16742 16753
intro 16754
mp 16741 349 16755
intro 16756
gen 16757
mp 184 15628 16758
intro 16759
dne 16760
mp 16713 349 16761
intro 16762
= 112 113
= 1 13507
refl 13505
law 16766
subst 16765 13505 17 13511 16767
subst 16764 0 1 15946 16768
subst 14454 25 5 349 16769
mp 37 349 16770
intro 16771
dne 16772
mp 16713 349 16773
intro 16774
mp 180 16763 16775
intro 16776
dne 16777
mp 16713 349 16778
intro 16779
gen 16780
mp 107 349 16781
intro 16782
dne 16783
intro 16784
intro 16785
gen 16786
gen 16787
mp 199 16737 16788
intro 16789
imp 174 89
= 8 156
imp 16792 89
all 16793
imp 16794 89
imp 16791 16795
all 16796
imp 194 16797
all 16798
imp 97 89
imp 204 89
all 16801
imp 16802 89
imp 16800 16803
all 16804
ind 194
spec 97 1 349
mp 97 349 16807
intro 16808
dne 16809
intro 16810
gen 16811
mp 16805 16806 16812
= 25 245
imp 16814 89
all 16815
imp 16816 89
= 8 12856
imp 16818 89
all 16819
imp 16820 89
= 8 112
imp 16822 89
all 16823
imp 16824 89
spec 163 1 349
spec 162 17 16826
imp 121 89
spec 16410 1 349
= 14268 6
imp 16830 89
all 16831
imp 16832 89
imp 14436 16833
spec 163 17 349
spec 16834 1 16835
mp 121 16836 349
subst 14453 181 5 15927 16837
mp 16713 349 16838
intro 16839
mp 16828 16829 16840
mp 16825 16827 16841
subst 16821 181 5 15927 16842
mp 16817 349 16843
intro 16844
gen 16845
mp 184 15628 16846
intro 16847
dne 16848
mp 16795 349 16849
intro 16850
= 8 245
imp 16852 89
all 16853
imp 16854 89
spec 97 6 349
subst 16855 0 1 15946 16856
mp 16795 349 16857
intro 16858
mp 180 16851 16859
intro 16860
dne 16861
intro 16862
gen 16863
intro 16864
gen 16865
mp 16799 16813 16866
mp 195 16790 16867
intro 16868
imp 16670 89
= 6 181
imp 16871 89
all 16872
imp 16873 89
imp 16870 16874
imp 186 16875
all 16876
imp 16675 89
= 0 181
imp 16879 89
all 16880
imp 16881 89
imp 16878 16882
ind 186
mp 16675 349 16679
intro 16885
dne 16886
intro 16887
mp 16883 16884 16888
= 181 181
spec 16872 1 349
mp 16890 16891 15929
intro 16892
intro 16893
intro 16894
gen 16895
mp 16877 16889 16896
mp 187 16869 16897
intro 16898
mp 174 16725 349
spec 110 1 349
spec 109 5 16901
mp 15943 16902 14259
mp 192 16900 16903
mp 16708 16709 16904
intro 16905
intro 16906
gen 16907
gen 16908
mp 178 16899 16909
intro 16910
nz 1
law 16912
= 16668 14675
+ 1 6
= 16915 14673
= 6 0
imp 16916 16917
+ 1 156
= 16919 13
= 156 5
imp 16920 16921
all 16922
spec 46 181 349
spec 16923 0 16924
spec 16918 5 16925
= 16687 1
+ 156 5
= 16928 1
= 1 13505
refl 14675
law 16931
subst 16930 14675 5 15264 16932
subst 16929 5 14675 16933 349
+ 51 13
= 1 16928
+ 13477 5
= 16937 1
+ 51 18
= 16939 677
refl 4726
law 16941
subst 16940 8 13 13925 16942
= 13478 13482
spec 4728 5 4729
spec 16944 1 16945
subst 16938 4726 16935 16943 16946
= 16928 13
refl 7
law 16949
subst 16948 6 4474 15274 16950
subst 16929 4725 16935 16947 16951
subst 16936 7 16935 16952 16950
+ 5 677
+ 17 4474
= 16955 1
+ 17 677
= 16957 13482
spec 13226 51 13227
spec 16958 1 16959
subst 16956 4726 16935 16943 16960
= 16687 25
subst 16962 181 677 14689 16692
subst 16927 16954 16935 16961 16963
subst 16927 16935 7 16953 16964
subst 16927 7 14675 16934 16965
mp 16914 16926 16966
mp 16670 16913 16967
mp 89 349 16968
intro 16969
gen 16970
mp 167 349 16971
intro 16972
dne 16973
intro 16974
gen 16975
mp 170 16911 16976
intro 16977
= 246 156
imp 16979 89
all 16980
imp 16981 89
spec 16980 1 349
= 12873 181
= 1 146
refl 25
law 16986
subst 16985 25 5 349 16987
subst 14256 5 25 16988 14258
s 25
s 146
= 1 16991
= 16991 1
+ 42 51
+ 13096 51
= 16995 1
+ 1 13477
= 16954 4726
spec 34 1 349
spec 33 51 16999
spec 16998 17 17000
+ 1 13500
+ 5 13502
= 17003 8
refl 17002
law 17005
subst 17004 13500 13477 13501 17006
spec 13181 51 13182
subst 16996 17002 16997 17007 17008
subst 16996 16997 13093 17001 17009
s 42
= 1 16995
+ 42 0
s 17013
+ 13096 0
s 17015
= 17016 181
add0 42
law 17018
refl 17014
law 17020
subst 17017 17013 42 17019 17021
addS 42 0
law 17023
subst 16996 17014 17011 17022 17024
refl 16994
law 17026
subst 17012 16994 17011 17025 17027
= 16991 181
refl 16990
law 17030
subst 17029 25 42 13488 17031
subst 16993 17011 16994 17028 17032
subst 16993 16994 13093 17010 17033
subst 16992 16990 13093 17034 17031
subst 13476 13093 16990 17035 13523
subst 16984 25 5 16989 17036
mp 158 16983 17037
intro 17038
mp 16982 349 17039
intro 17040
gen 17041
mp 107 349 17042
intro 17043
dne 17044
intro 17045
gen 17046
gen 17047
mp 164 16978 17048
intro 17049
spec 130 1 349
+ 113 5
= 17052 18
= 12994 113
= 339 112
imp 17054 17055
+ 480 1
= 17057 8
= 480 5
imp 17058 17059
all 17060
spec 40 113 349
spec 17061 17 17062
spec 17056 5 17063
+ 339 17
= 17065 1
+ 1 13096
+ 16743 5
= 1 17068
= 17068 1
+ 17 127
+ 17071 5
= 17072 1
+ 5 13485
spec 13226 1 13227
spec 32 112 17075
+ 17 339
= 17077 25
refl 13180
law 17079
subst 17078 113 13485 14653 17080
+ 17071 1
+ 17 128
= 17082 17083
spec 13026 112 13027
spec 17084 1 17085
subst 17073 13180 17074 17081 17086
subst 17073 17074 17067 17076 17087
= 17068 13
spec 4149 5 4150
refl 147
law 17091
subst 17089 146 13096 17090 17092
subst 17070 13179 17067 17088 17093
subst 17069 147 17067 17094 17092
+ 13485 5
+ 3940 17
= 17097 1
+ 1 146
+ 5 16743
= 17100 8
refl 17099
law 17102
subst 17101 146 13096 17090 17103
+ 3940 1
= 17105 13143
spec 22 112 7625
spec 17106 5 17107
subst 17098 17099 17067 17104 17108
= 17065 42
refl 17052
law 17111
subst 17110 113 13485 14653 17112
subst 17066 17096 17067 17109 17113
subst 17066 17067 147 17095 17114
subst 17066 147 18 349 17115
mp 17053 17064 17116
mp 114 17051 17117
intro 17118
mp 132 349 17119
intro 17120
gen 17121
mp 150 349 17122
intro 17123
dne 17124
intro 17125
gen 17126
gen 17127
gen 17128
mp 155 17050 17129
intro 17130
+ 12826 1
= 17132 133
imp 17133 89
all 17134
imp 17135 89
+ 12839 1
= 17137 12826
imp 17138 89
all 17139
imp 17140 89
+ 232 4084
+ 12826 17142
= 17143 133
spec 17139 17142 349
+ 251 64
+ 12839 17146
= 17147 235
+ 321 17
= 1 17149
refl 15069
law 17151
subst 17150 15069 127 349 17152
subst 10235 127 15069 17153 10243
* 17149 5
+ 251 17155
+ 12839 17156
* 17149 1
= 17157 17158
= 17157 1
+ 232 12909
+ 13082 17161
+ 64 17162
* 15069 113
* 17149 339
= 1 17165
= 17165 1
* 15727 13485
+ 17 321
* 17169 3940
= 17170 1
+ 13082 12909
+ 14615 17172
+ 5890 12978
+ 14140 17174
= 17175 1
+ 232 17172
+ 64 17177
+ 251 17174
+ 236 17179
= 17180 12936
+ 5890 1
+ 251 17182
+ 5890 14594
= 17183 17184
spec 15338 13082 15339
spec 17185 12909 17186
refl 17178
law 17188
subst 17181 17177 17162 17187 17189
+ 14140 1
= 17191 15336
spec 13056 232 13057
spec 17192 17172 17193
subst 17176 17178 17163 17190 17194
* 318 13485
+ 14618 17196
* 321 3940
+ 14620 17198
= 17199 1
+ 14615 17196
+ 14140 17198
= 17202 17191
= 17198 1
+ 3967 12826
+ 400 12839
= 17206 1
+ 13082 12826
+ 5890 12839
= 17209 17182
spec 5859 112 5860
refl 17208
law 17212
subst 17210 12826 12909 17211 17213
+ 1 12839
= 17206 17215
spec 5859 1 5860
refl 17205
law 17218
subst 17216 3967 13082 17217 17219
subst 17207 17208 17172 17214 17220
* 314 8
* 314 5
+ 17223 5755
= 17222 17224
all 17225
spec 74 318 349
spec 17226 1 17227
spec 3973 112 17228
subst 17204 17205 17172 17221 17229
refl 17201
law 17231
subst 17203 17196 17172 17230 17232
+ 1 17198
= 17199 17234
refl 17197
law 17236
subst 17235 14618 14615 14635 17237
subst 17200 17201 17173 17233 17238
* 17169 1
+ 70 3971
= 17240 17241
spec 4004 318 4005
spec 17242 13485 17243
subst 17171 17197 17173 17239 17244
subst 17171 17173 17163 17195 17245
* 15727 113
* 17169 339
= 17248 17240
refl 17247
law 17250
subst 17249 113 13485 14653 17251
* 1 339
= 17165 17253
spec 16153 5 16154
refl 17164
law 17256
subst 17254 15069 15727 17255 17257
subst 17167 17247 17168 17252 17258
subst 17167 17168 17163 17246 17259
subst 17166 17164 17163 17260 17257
+ 13082 232
+ 64 17262
+ 12909 17263
+ 5890 251
+ 236 17265
+ 12978 17266
= 17267 1
+ 12909 17262
+ 64 17269
+ 12978 17265
+ 236 17271
= 17272 12936
= 17271 1
+ 12909 232
+ 13082 17275
+ 12978 251
+ 5890 17277
= 17278 17182
spec 16078 232 16079
refl 17276
law 17281
subst 17279 17275 17161 17280 17282
+ 12978 17182
+ 5890 13745
= 17284 17285
spec 16222 13082 16223
spec 17286 232 17287
subst 17274 17276 17162 17283 17288
refl 17270
law 17290
subst 17273 17269 17162 17289 17291
+ 12978 12936
+ 236 13745
= 17293 17294
spec 16222 64 16223
spec 17295 17262 17296
subst 17268 17270 17163 17292 17297
* 15069 1
+ 232 17299
+ 12909 17300
+ 12978 17156
= 17302 13745
= 17156 1
+ 64 13082
+ 232 17305
+ 236 5890
+ 251 17307
= 17308 1
+ 232 13082
+ 64 17310
+ 251 5890
+ 236 17312
= 17313 12936
spec 15975 13082 15976
refl 17311
law 17316
subst 17314 17310 17262 17315 17317
spec 15337 13082 15340
subst 17309 17311 17263 17318 17319
= 17156 14594
= 17155 1
* 15727 1
* 17169 5
= 17324 1
+ 59 3967
+ 69 400
= 17327 1
+ 64 3967
+ 236 400
= 17330 12936
refl 17329
law 17332
subst 17331 3967 13082 17217 17333
+ 1 400
= 17327 17335
refl 17326
law 17337
subst 17336 59 64 13373 17338
subst 17328 17329 17305 17334 17339
spec 17242 1 17243
subst 17325 17326 17305 17340 17341
= 17155 64
refl 17299
law 17344
subst 17343 15069 15727 17255 17345
subst 17322 17323 17305 17342 17346
refl 17300
law 17348
subst 17321 17299 17305 17347 17349
subst 17304 17306 17263 17320 17350
refl 17301
law 17352
subst 17303 17300 17263 17351 17353
+ 1 17156
= 17157 17355
+ 12826 17300
refl 17357
law 17358
subst 17356 12826 12909 17211 17359
subst 17160 17301 17264 17354 17360
subst 17160 17264 17163 17298 17361
subst 17160 17163 17164 17261 17362
subst 17159 113 17 15014 17363
subst 17148 15069 127 17154 17364
mp 17144 17145 17365
intro 17366
mp 17141 349 17367
intro 17368
gen 17369
mp 116 349 17370
intro 17371
dne 17372
mp 17136 349 17373
intro 17374
gen 17375
mp 131 349 17376
intro 17377
dne 17378
intro 17379
intro 17380
gen 17381
gen 17382
gen 17383
gen 17384
mp 145 17131 17385
intro 17386
= 12995 17
spec 16389 8 349
+ 318 18
= 17390 1
= 17390 13
= 1 480
refl 339
law 17394
subst 17393 339 112 349 17395
subst 12872 112 339 17396 12879
+ 1 3940
+ 480 5
= 1 17399
= 17399 1
+ 3943 5
= 17402 1
+ 5 4148
spec 32 127 17075
+ 17 15069
= 17406 25
refl 13143
law 17408
subst 17407 128 4148 15770 17409
+ 3943 1
+ 17 4041
= 17411 17412
spec 13026 127 13027
spec 17413 1 17414
subst 17403 13143 17404 17410 17415
subst 17403 17404 17398 17405 17416
= 17399 13
refl 12994
law 17419
subst 17418 339 3940 4045 17420
subst 17401 17105 17398 17417 17421
subst 17400 12994 17398 17422 17420
+ 127 13
+ 318 13898
= 17425 1
+ 1 339
+ 5 480
= 17428 8
refl 17427
law 17430
subst 17429 339 3940 4045 17431
spec 13834 5 13835
subst 17426 17427 17398 17432 17433
= 17390 4041
refl 12995
law 17436
subst 17435 8 13 13925 17437
subst 17391 17424 17398 17434 17438
subst 17391 17398 12994 17423 17439
subst 17392 339 112 17397 17440
subst 17391 113 17 15014 17441
mp 17388 17389 17442
intro 17443
mp 16391 349 17444
intro 17445
gen 17446
mp 116 349 17447
intro 17448
dne 17449
mp 14432 349 17450
intro 17451
gen 17452
mp 116 349 17453
intro 17454
dne 17455
intro 17456
intro 17457
gen 17458
gen 17459
gen 17460
mp 126 17387 17461
intro 17462
= 14675 1
spec 106 0 349
= 13505 1
subst 17466 5 1 349 15264
mp 17464 17465 17467
intro 17468
intro 17469
gen 17470
gen 17471
mp 111 17463 17472
intro 17473
= 14667 181
spec 100 51 349
subst 15926 181 677 14689 15929
subst 14672 677 181 17477 14669
mp 17475 17476 17478
intro 17479
gen 17480
mp 103 17474 17481
intro 17482
spec 95 1 349
spec 3 1 349
mp 3 17484 17485
intro 17486
gen 17487
mp 98 17483 17488
intro 17489
= 14673 1
spec 90 0 349
mp 17491 17492 14679
intro 17493
gen 17494
mp 93 17490 17495
intro 17496
* 69 181
* 17 209
= 17498 17499
imp 84 17500
all 17501
* 59 0
* 5 3771
= 17503 17504
ind 84
* 69 0
= 17507 1
= 0 1
* 5 0
* 17 0
= 17511 70
= 1 17510
mul0 1
law 17514
refl 3771
law 17516
subst 17513 3771 0 17515 17517
refl 17510
law 17519
subst 17512 0 3771 17518 17520
= 1 17511
mul0 5
law 17523
subst 17522 17510 0 17524 17520
subst 17509 17510 17504 17521 17525
mul0 59
law 17527
subst 17508 0 17504 17526 17528
mp 17505 17506 17529
* 295 6
= 17531 1
+ 82 69
* 295 5
+ 17534 295
= 17535 1
+ 83 69
* 112 69
+ 17538 295
= 17539 1
+ 59 5
* 17 17541
+ 69 17
* 112 17543
= 17544 3987
= 1 221
mulS 5 1
law 17547
subst 17546 209 17541 17548 14740
refl 17542
law 17550
subst 17545 17541 209 17549 17551
= 1 17544
+ 69 1
* 112 17554
+ 17538 3987
= 17555 17556
spec 4105 59 4106
spec 17557 5 17558
subst 17553 17542 17537 17559 17551
subst 17540 17542 17499 17552 17560
+ 1 295
= 17535 17562
refl 17533
law 17564
subst 17563 82 83 349 17565
subst 17536 17537 17499 17561 17566
mulS 69 1
law 17568
subst 17532 17533 17499 17567 17569
intro 17570
gen 17571
mp 17502 17530 17572
gen 17573
gen 17574
mp 87 17497 17575
intro 17576
* 342 5
= 17578 1
* 1 18
* 5 342
= 17581 1
+ 233 64
+ 232 236
= 17584 1
+ 70 64
+ 135 236
+ 135 1
= 17587 17588
spec 66 1 349
spec 65 5 17590
refl 17586
law 17592
subst 17589 64 59 17591 17593
= 17584 15491
spec 65 17 17590
refl 17583
law 17597
subst 17595 233 70 17596 17598
subst 17585 17586 77 17594 17599
* 5 113
+ 232 59
= 17601 17602
spec 73 17 15219
spec 17603 5 17604
subst 17582 17583 77 17600 17605
* 342 1
* 1 342
= 17607 17608
spec 66 18 349
spec 17609 1 17610
subst 17579 17580 77 17606 17611
gen 17612
gen 17613
gen 17614
mp 81 17577 17615
intro 17616
* 17 16668
+ 69 208
= 17618 17619
imp 72 17620
all 17621
* 5 14673
+ 59 17510
= 17623 17624
ind 72
* 17 14675
= 17627 1
= 69 1
+ 59 0
+ 69 0
= 17631 17554
refl 17630
law 17633
subst 17632 0 17510 17525 17634
= 1 17631
add0 59
law 17637
subst 17636 17630 59 17638 17634
subst 17629 17630 17624 17635 17639
= 17627 70
refl 17623
law 17642
subst 17641 14673 1 14679 17643
subst 17628 59 17624 17640 17644
mp 17625 17626 17645
* 112 16687
= 17647 1
* 17 9
* 112 16685
= 17650 1
+ 68 17
* 112 18
+ 17653 112
= 17654 1
+ 71 17
+ 295 135
+ 17657 112
= 17658 1
+ 70 17
+ 69 17660
+ 135 112
+ 295 17662
+ 295 1
= 17663 17664
mulS 17 1
law 17666
subst 16445 208 17660 17667 14918
refl 17661
law 17669
subst 17665 17660 208 17668 17670
+ 17657 1
+ 295 17588
= 17672 17673
+ 12822 5
+ 17675 1
+ 12822 8
= 17676 17677
all 17678
spec 23 69 349
spec 17679 70 17680
spec 17674 17 17681
subst 17659 17661 17619 17671 17682
= 17654 13485
refl 17652
law 17685
subst 17684 68 71 349 17686
subst 17655 17656 17619 17683 17687
mulS 17 8
law 17689
subst 17651 17652 17619 17688 17690
= 17647 3987
refl 17618
law 17693
subst 17692 16668 9 16690 17694
subst 17648 17649 17619 17691 17695
intro 17696
gen 17697
mp 17622 17646 17698
gen 17699
gen 17700
mp 75 17617 17701
intro 17702
* 181 5
= 209 17704
imp 65 17705
all 17706
= 3771 48
ind 65
= 17510 1
* 0 5
= 1 17711
spec 49 1 349
refl 48
law 17714
subst 17712 48 0 17713 17715
subst 17710 0 48 17716 17515
mp 17708 17709 17717
= 17543 1
* 6 17
= 1 17720
spec 62 1 349
spec 61 5 17722
refl 17704
law 17724
subst 17721 17704 13582 17723 17725
= 17543 42
refl 17541
law 17728
subst 17727 59 64 349 17729
subst 17719 13582 17704 17726 17730
subst 14717 17541 17704 17731 17548
intro 17732
gen 17733
mp 17707 17718 17734
gen 17735
mp 67 17703 17736
intro 17737
* 6 181
+ 209 181
= 17739 17740
imp 61 17741
all 17742
* 181 0
+ 3771 0
= 17744 17745
ind 61
* 6 0
= 17748 1
+ 17510 0
= 1 17750
add0 3771
law 17752
refl 17745
law 17754
subst 17751 17745 3771 17753 17755
subst 17509 3771 17745 17756 17518
mul0 181
law 17758
subst 17749 0 17745 17757 17759
mp 17746 17747 17760
* 156 6
= 17762 1
+ 58 6
* 156 5
+ 17765 156
= 17766 1
+ 60 6
+ 69 5
+ 17769 156
= 17770 1
+ 60 5
s 17772
+ 17769 17
s 17774
= 17775 1
+ 17541 1
s 17777
+ 17543 5
s 17779
= 17780 1
+ 17541 181
+ 17543 6
= 17783 16915
refl 17782
law 17785
subst 17784 17541 209 17549 17786
= 1 17783
addS 17541 1
law 17789
subst 17788 17782 17778 17790 17786
subst 17781 17782 17740 17787 17791
= 17775 181
+ 17769 1
+ 17554 5
= 17794 17795
+ 295 5
+ 17797 1
+ 17664 5
= 17798 17799
all 17800
spec 29 59 349
spec 17801 1 17802
spec 17796 5 17803
refl 17773
law 17805
subst 17793 17772 17777 17804 17806
subst 17776 17778 17740 17792 17807
addS 60 5
law 17809
subst 17771 17773 17740 17808 17810
= 17766 16919
refl 17764
law 17813
subst 17812 58 60 349 17814
subst 17767 17768 17740 17811 17815
mulS 6 1
law 17817
subst 17763 17764 17740 17816 17818
intro 17819
gen 17820
mp 17743 17761 17821
gen 17822
mp 63 17738 17823
intro 17824
* 51 181
= 17826 181
imp 56 17827
all 17828
* 51 0
= 17830 0
ind 56
mul0 51
law 17833
mp 17831 17832 17834
* 51 6
= 17836 1
+ 55 51
+ 13421 51
= 17839 1
+ 55 0
s 17841
+ 13421 0
s 17843
= 17844 1
s 55
s 13421
= 17847 181
refl 17846
law 17849
subst 17848 55 1 349 17850
= 17844 181
add0 55
law 17853
refl 17842
law 17855
subst 17852 17841 55 17854 17856
subst 17845 17846 181 17851 17857
addS 55 0
law 17859
subst 17840 17842 181 17858 17860
mulS 51 1
law 17862
subst 17837 17838 181 17861 17863
intro 17864
gen 17865
mp 17829 17835 17866
mp 57 17825 17867
intro 17868
= 4187 1
+ 3771 1
+ 17510 5
= 17872 1
= 17872 13
refl 17871
law 17875
subst 17874 3771 0 17515 17876
subst 17873 2 1 17485 17877
mulS 1 0
law 17879
subst 17870 17871 1 17878 17880
gen 17881
mp 54 17869 17882
intro 17883
* 0 181
= 17885 0
imp 49 17886
all 17887
* 0 0
= 17889 0
ind 49
mul0 0
law 17892
mp 17890 17891 17893
* 0 6
= 17895 1
+ 48 0
+ 17711 0
= 17898 1
add0 48
law 17900
subst 17899 48 0 349 17901
mulS 0 1
law 17903
subst 17896 17897 0 17902 17904
intro 17905
gen 17906
mp 17888 17894 17907
mp 50 17884 17908
intro 17909
= 113 25
imp 17911 230
= 128 8
imp 17913 16015
all 17914
spec 40 17 349
spec 17915 5 17916
spec 17912 1 17917
= 146 1
= 13096 1
spec 14 5 14668
subst 17920 13 8 17921 349
subst 17919 42 8 17922 13488
mp 36 17918 17923
intro 17924
gen 17925
gen 17926
gen 17927
mp 47 17910 17928
intro 17929
+ 17 181
= 17931 16668
imp 17932 37
imp 38 17933
all 17934
= 14675 14673
imp 17936 104
ind 38
subst 17466 14673 1 14679 349
subst 14229 14675 1 17939 16933
intro 17940
mp 17937 17938 17941
= 16990 9
inj 25 8
law 17944
+ 112 6
= 17946 1
subst 17947 16668 9 16690 349
= 1 17946
addS 17 1
law 17950
refl 17931
law 17952
subst 17949 17931 16990 17951 17953
subst 16993 17931 9 17948 17954
mp 17943 17945 17955
mp 36 349 17956
intro 17957
intro 17958
gen 17959
mp 17935 17942 17960
gen 17961
gen 17962
mp 41 17930 17963
intro 17964
+ 112 18
= 17966 1
+ 342 5
= 17968 1
+ 4057 1
= 17970 13153
spec 13026 17 13027
spec 17971 1 17972
= 17968 13
spec 13486 5 13487
refl 19
law 17976
subst 17974 18 13898 17975 17977
subst 17969 13912 31 17973 17978
= 1 17968
+ 342 1
= 17981 13152
spec 12997 5 12998
spec 17982 1 17983
subst 17980 19 20 17984 17977
subst 17967 19 31 17979 17985
gen 17986
gen 17987
gen 17988
mp 35 17965 17989
intro 17990
+ 17 13
+ 146 17
= 1 17993
spec 12997 1 12998
spec 13025 5 17995
refl 26
law 17997
subst 17994 26 17992 17996 17998
= 17966 113
refl 20
law 18001
subst 18000 8 13 13925 18002
subst 17967 17992 26 17999 18003
subst 17969 20 26 18004 17984
gen 18005
gen 18006
gen 18007
mp 30 17991 18008
intro 18009
+ 18 181
+ 17 16668
= 18011 18012
imp 21 18013
all 18014
+ 8 0
+ 5 14673
= 18016 18017
ind 21
+ 18 0
= 18020 1
= 18 25
= 1 14675
refl 14673
law 18024
subst 18023 14673 1 14679 18025
refl 8
law 18027
subst 18022 1 14673 18026 18028
add0 8
law 18030
subst 18021 8 18017 18029 18031
mp 18018 18019 18032
+ 342 6
= 18034 1
s 19
s 17968
= 18037 1
s 20
s 17966
= 18040 1
+ 17 9
+ 112 16685
= 18043 113
refl 18042
law 18045
subst 18044 9 16668 16693 18046
= 1 18043
addS 17 8
law 18049
subst 18048 18042 18039 18050 18046
subst 18041 18042 18012 18047 18051
= 18037 181
refl 18036
law 18054
subst 18053 19 20 349 18055
subst 18038 18039 18012 18052 18056
addS 18 1
law 18058
subst 18035 18036 18012 18057 18059
intro 18060
gen 18061
mp 18015 18033 18062
gen 18063
gen 18064
mp 24 18010 18065
intro 18066
+ 181 5
= 16668 18068
imp 14 18069
all 18070
= 14673 2
ind 14
+ 0 5
= 1 18074
refl 2
law 18076
subst 18075 2 1 17485 18077
subst 17464 1 2 18078 14679
mp 18072 18073 18079
s 13
+ 6 17
= 1 18082
spec 11 1 349
spec 10 5 18084
refl 18068
law 18086
subst 18083 18068 18081 18085 18087
= 16685 181
refl 9
law 18090
subst 18089 8 13 349 18091
subst 16686 18081 18068 18088 18092
subst 16927 9 18068 18093 16690
intro 18094
gen 18095
mp 18071 18080 18096
gen 18097
mp 16 18067 18098
intro 18099
+ 6 181
s 16668
= 18101 18102
imp 10 18103
all 18104
+ 181 0
= 18106 14674
ind 10
+ 6 0
= 18109 1
subst 16871 1 14673 18026 15929
add0 181
law 18112
subst 18110 181 14674 18111 18113
mp 18107 18108 18114
+ 156 6
= 18116 1
s 7
s 16928
= 18119 1
s 9
s 16685
= 18122 181
refl 18121
law 18124
subst 18123 9 16668 16693 18125
= 18119 181
refl 18118
law 18128
subst 18127 7 9 349 18129
subst 18120 18121 18102 18126 18130
addS 6 1
law 18132
subst 18117 18118 18102 18131 18133
intro 18134
gen 18135
mp 18105 18115 18136
gen 18137
mp 12 18100 18138
intro 18139
+ 0 181
= 18141 181
imp 3 18142
all 18143
+ 0 0
= 18145 0
ind 3
add0 0
law 18148
mp 18146 18147 18149
+ 0 6
= 18151 1
s 2
s 18074
= 18154 181
refl 18153
law 18156
subst 18155 2 1 349 18157
addS 0 1
law 18159
subst 18152 18153 181 18158 18160
intro 18161
gen 18162
mp 18144 18150 18163
mp 4 18140 18164"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (0 + n3)) + n12) = (0 + n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n6 + 0)) + n12) = (n7 + 0)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False)) → ((((∀ n12 : Nat, ((((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (0 + n3)) + n12) = (0 + n2))) → ((∃ n12 : Nat, (((Nat.succ (n6 + 0)) + n12) = (n7 + 0))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1))))) → (∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))))))))))))))))))))) :=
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
